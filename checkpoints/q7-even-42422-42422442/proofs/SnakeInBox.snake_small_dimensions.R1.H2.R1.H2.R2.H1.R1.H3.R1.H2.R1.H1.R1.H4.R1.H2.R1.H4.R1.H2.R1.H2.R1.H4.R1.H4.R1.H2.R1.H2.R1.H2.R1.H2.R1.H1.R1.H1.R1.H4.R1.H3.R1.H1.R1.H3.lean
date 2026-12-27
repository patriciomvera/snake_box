import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def s35402 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244303) (lf 17181491270) (lf 57349)) (node (lf 119307280490633) (lf 963882481382768716) (lf 119307280490633) (lf 119307280490633)) (node (lf 1466539) (lf 100067101294636) (lf 1466539) (lf 1466539)) (node (lf 1827037) (lf 7969624018563054534664) (lf 1827037) (lf 1827037))) (node (node (lf 40133852209159) (lf 3178821) (lf 1153056755543883812) (lf 40133852209159)) (node (lf 10847144907794593103878) (lf 7379517363785671557136) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8412634141899923931268) (lf 8855301946572114755638) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990891) (lf 78074720927756) (lf 1990891) (lf 1990891))) (node (node (lf 7527046286980775231620) (lf 3449251) (lf 140750776565830) (lf 7527046286980775231620)) (node (lf 96218744414351) (lf 100065759117336) (lf 96218744414351) (lf 96218744414351)) (node (lf 1679437) (lf 1130512367651176462) (lf 1679437) (lf 1679437)) (node (lf 15772246187) (lf 9076897040647423164430) (lf 15772246187) (lf 15772246187))) (node (node (lf 99516339626131) (lf 13087506460) (lf 99516339626131) (lf 99516339626131)) (node (lf 31339772796951) (lf 7527172387765978988572) (lf 31339772796951) (lf 31339772796951)) (node (lf 65426915254343) (lf 1130533259848810532) (lf 65426915254343) (lf 65426915254343)) (node (lf 16443539636) (lf 9002758787979561713686) (lf 16443539636) (lf 16443539636)))) (node (node (node (lf 1597579) (lf 3391773) (lf 17181769832) (lf 1597579)) (node (lf 1269899) (lf 5756068777307456864272) (lf 1269899) (lf 1269899)) (node (lf 12685058221) (lf 8264952088618760306734) (lf 12685058221) (lf 12685058221)) (node (lf 6510321741) (lf 90169080578056) (lf 6510321741) (lf 6510321741))) (node (node (lf 110511187370117) (lf 3391821) (lf 9002893914660080746552) (lf 110511187370117)) (node (lf 15637880997) (lf 117657408552976) (lf 15637880997) (lf 15637880997)) (node (lf 1646665) (lf 7896125303430559924288) (lf 1646665) (lf 1646665)) (node (lf 15906709733) (lf 135249326424076) (lf 15906709733) (lf 15906709733))) (node (node (lf 10671497359) (lf 878288798419763216) (lf 1108013059601662032) (lf 10671497359)) (node (lf 1974445) (lf 117657945423896) (lf 1974445) (lf 1974445)) (node (lf 130306960629957) (lf 1130504671606538262) (lf 130306960629957) (lf 130306960629957)) (node (lf 1080994217999302828) (lf 17181081620) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 30238650327059) (lf 13087522846) (lf 30238650327059) (lf 30238650327059)) (node (lf 135802505322663) (lf 7084333437505344225310) (lf 135802505322663) (lf 135802505322663)) (node (lf 119311441649815) (lf 1130531062167699512) (lf 119311441649815) (lf 119311441649815)) (node (lf 1112522164304265398) (lf 1153049058022850582) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 10000343173) (lf 3211559) (lf 9002758795676143108132) (lf 10000343173)) (node (lf 10551960982613777399830) (lf 7084252365015470014480) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12953575583) (lf 8855355985369596788782) (lf 12953575583) (lf 12953575583)) (node (lf 1843423) (lf 8560117987306438590472) (lf 1843423) (lf 1843423))) (node (node (lf 1155085) (lf 3490139) (lf 9003074058645175894072) (lf 1155085)) (node (lf 1417261) (lf 7379409281792660979736) (lf 1417261) (lf 1417261)) (node (lf 57729259970569) (lf 123158993305676) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449927719) (lf 972854491232206860) (lf 7449927719) (lf 7449927719))) (node (node (lf 1225023080250851340) (lf 774708756306296856) (lf 1153052362060709992) (lf 1225023080250851340)) (node (lf 12282405043) (lf 7527046286976412385308) (lf 12282405043) (lf 12282405043)) (node (lf 130856783528078) (lf 16845930564) (lf 130856783528078) (lf 130856783528078)) (node (lf 62129856913489) (lf 8560181044298291658772) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 118208171532435) (lf 864790088797028387) (lf 118208171532435) (lf 118208171532435)) (node (lf 4362543157) (lf 7527136360068471586846) (lf 4362543157) (lf 4362543157)) (node (lf 6510288983) (lf 108862053679174) (lf 6510288983) (lf 6510288983)) (node (lf 2056427) (lf 11140726822) (lf 2056427) (lf 2056427)))) (node (node (node (lf 4764852231) (lf 3408183) (lf 8707755005684329529380) (lf 4764852231)) (node (lf 1466531) (lf 7379472327789397770256) (lf 1466531) (lf 1466531)) (node (lf 565315) (lf 8265006135112823734324) (lf 565315) (lf 565315)) (node (lf 140752589668572) (lf 1153030365385375752) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 95118293049483) (lf 3228009) (lf 140750642348100) (lf 95118293049483)) (node (lf 8707709974640019669132) (lf 7895990173451506008088) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 128106595131529) (lf 85221278613512) (lf 128106595131529) (lf 128106595131529)) (node (lf 7584161895) (lf 130851414065166) (lf 7584161895) (lf 7584161895))) (node (node (lf 14161207443) (lf 810737553593761820) (lf 14161207443) (lf 14161207443)) (node (lf 134702591025331) (lf 7527082315773431414812) (lf 134702591025331) (lf 134702591025331)) (node (lf 1728595) (lf 16846323828) (lf 1728595) (lf 1728595)) (node (lf 7986913395) (lf 118757322850326) (lf 7986913395) (lf 7986913395))) (node (node (lf 31337759301641) (lf 918839882200645667) (lf 31337759301641) (lf 31337759301641)) (node (lf 499755) (lf 7379481350381815316524) (lf 499755) (lf 499755)) (node (lf 119311441666201) (lf 17181139024) (lf 119311441666201) (lf 119311441666201)) (node (lf 3195139) (lf 17181376568) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457297) (lf 15972810832) (lf 77978150488493595035746308)) (node (lf 972861642219094152) (lf 13690830915) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 2056347) (lf 8855301941074556616748) (lf 2056347) (lf 2056347)) (node (lf 1810587) (lf 6789068426640514777096) (lf 1810587) (lf 1810587))) (node (node (lf 79791760533807327459983364) (lf 3342661) (lf 1153022670817132582) (lf 79791760533807327459983364)) (node (lf 8486322024707295297670) (lf 7379562399781945344016) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 56630687899719) (lf 7896125297933001785398) (lf 56630687899719) (lf 56630687899719)) (node (lf 1990819) (lf 675616915288408076) (lf 1990819) (lf 1990819))) (node (node (lf 25839664226315) (lf 3219847) (lf 9003056051943247773766) (lf 25839664226315)) (node (lf 1433773) (lf 8265006119719660945432) (lf 1433773) (lf 1433773)) (node (lf 59928820162629) (lf 1130493676355878932) (lf 59928820162629) (lf 59928820162629)) (node (lf 62129722466349) (lf 90169885884436) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 99516339626117) (lf 819744752982736926) (lf 99516339626117) (lf 99516339626117)) (node (lf 30239992635415) (lf 8855401011470265925660) (lf 30239992635415) (lf 30239992635415)) (node (lf 65426780905495) (lf 1130504672680280102) (lf 65426780905495) (lf 65426780905495)) (node (lf 974935) (lf 7305793441184017317910) (lf 974935) (lf 974935)))) (node (node (node (lf 1089541) (lf 3522845) (lf 134156391448686) (lf 1089541)) (node (lf 10478164998020038606868) (lf 6641512492847125954576) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4362592311) (lf 8264961095818015064110) (lf 4362592311) (lf 4362592311)) (node (lf 6241755165) (lf 108860778528776) (lf 6241755165) (lf 6241755165))) (node (node (lf 13490069641) (lf 3391829) (lf 972878680488017976) (lf 13490069641)) (node (lf 1908873) (lf 6346382606463792283672) (lf 1908873) (lf 1908873)) (node (lf 40136939708425) (lf 117660629778496) (lf 40136939708425) (lf 40136939708425)) (node (lf 16443613413) (lf 7231862344203410636812) (lf 16443613413) (lf 16443613413))) (node (node (lf 11745222795) (lf 918813493921341456) (lf 140753461166160) (lf 11745222795)) (node (lf 1581201) (lf 6346391615862070296604) (lf 1581201) (lf 1581201)) (node (lf 1062970472097464516) (lf 1130531059885998102) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 7584210991) (lf 8560027921910960783380) (lf 7584210991) (lf 7584210991))) (node (node (lf 84023517438318590189256710) (lf 963864889196724268) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 9076653869361651925142) (lf 95668115193886) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804116066455) (lf 1130538758749208632) (lf 135804116066455) (lf 135804116066455)) (node (lf 7986815065) (lf 101166076067876) (lf 7986815065) (lf 7986815065)))) (node (node (node (lf 11074117765) (lf 3326247) (lf 7969822192339821985828) (lf 11074117765)) (node (lf 855771350710796430) (lf 85771570872336) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1581121) (lf 8855446057362144362542) (lf 1581121) (lf 1581121)) (node (lf 1826975) (lf 7969876220142187741192) (lf 1826975) (lf 1826975))) (node (node (lf 42334217674763) (lf 3408225) (lf 1153056756886061112) (lf 42334217674763)) (node (lf 11068316684945203691532) (lf 8855148807692109463576) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 57730333745161) (lf 131956428636256) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040927463) (lf 8707836057283482812428) (lf 16040927463) (lf 16040927463))) (node (node (lf 9731956877) (lf 918823944382414872) (lf 1153052362329145452) (lf 9731956877)) (node (lf 16308953267) (lf 94568469331996) (lf 16308953267) (lf 16308953267)) (node (lf 62127843418185) (lf 1269840) (lf 62127843418185) (lf 62127843418185)) (node (lf 1657386792662138960) (lf 1098959680724140052) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 118209782210711) (lf 918833290969448500) (lf 118209782210711) (lf 118209782210711)) (node (lf 12416639157) (lf 105563719991326) (lf 12416639157) (lf 12416639157)) (node (lf 5973401625) (lf 1130531063107223622) (lf 5973401625) (lf 5973401625)) (node (lf 210014640521278) (lf 134151559610406) (lf 210014640521278) (lf 210014640521278)))) (node (node (node (lf 9597689991) (lf 3440955) (lf 8560262117887677497380) (lf 9597689991)) (node (lf 10773132750418740527108) (lf 7084333429808762830864) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1614019) (lf 8265060178308352278580) (lf 1614019) (lf 1614019)) (node (lf 876645) (lf 1098953083654373384) (lf 876645) (lf 876645))) (node (node (lf 95117487743109) (lf 3285391) (lf 1153040265016705092) (lf 95117487743109)) (node (lf 61026049777679) (lf 7084360455804573614104) (lf 61026049777679) (lf 61026049777679)) (node (lf 1044945627757707400) (lf 1130533257969762312) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 13282160193960349040712) (lf 6125057700878335901710) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 15944596496403) (lf 900809546141335580) (lf 15944596496403) (lf 15944596496403)) (node (lf 134702859493557) (lf 98966515908636) (lf 134702859493557) (lf 134702859493557)) (node (lf 16309182611) (lf 2097179) (lf 16309182611) (lf 16309182611)) (node (lf 16443662515) (lf 17181098006) (lf 16443662515) (lf 16443662515))) (node (node (lf 48932092846101) (lf 1008911876090257472) (lf 48932092846101) (lf 48932092846101)) (node (lf 516123) (lf 95669054717996) (lf 516123) (lf 516123)) (node (lf 119311374549144) (lf 1130533264412213352) (lf 119311374549144) (lf 119311374549144)) (node (lf 3293443) (lf 127556503011396) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1335429) (lf 3162391) (lf 127557845188696) (lf 1335429)) (node (lf 972878684850651272) (lf 14362001475) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 4362575917) (lf 112161729380396) (lf 4362575917) (lf 4362575917)) (node (lf 1728715) (lf 9002677715489687502856) (lf 1728715) (lf 1728715))) (node (node (lf 9740205143287027277828) (lf 3260743) (lf 1107976775717748774) (lf 9740205143287027277828)) (node (lf 1515687) (lf 105562780467216) (lf 1515687) (lf 1515687)) (node (lf 12027736542807803314182) (lf 117659958689846) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7852597349) (lf 101164465455116) (lf 7852597349) (lf 7852597349))) (node (node (lf 25840603750407) (lf 3408255) (lf 1153056757825585222) (lf 25840603750407)) (node (lf 1581231) (lf 8265042148516679974936) (lf 1581231) (lf 1581231)) (node (lf 100344827939109294114947140) (lf 85222083919892) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132507057823949) (lf 108861583835156) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 810733704834072708) (lf 900806791725080606) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 65424633159703) (lf 131951865233436) (lf 65424633159703) (lf 65424633159703)) (node (lf 103367511432038939215052822) (lf 1130531060959739942) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 7986896951) (lf 1153029266813255702) (lf 7986896951) (lf 7986896951)))) (node (node (node (lf 4630585349) (lf 3473695) (lf 17181868148) (lf 4630585349)) (node (lf 846763051944411276) (lf 7526956208386795044880) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4228309039) (lf 7896071250339426730030) (lf 4228309039) (lf 4228309039)) (node (lf 1826911) (lf 129751499767816) (lf 1826911) (lf 1826911))) (node (node (lf 80396297311661228071944203) (lf 3539285) (lf 1107986671322398776) (lf 80396297311661228071944203)) (node (lf 3154485291) (lf 7379400274593406222360) (lf 3154485291) (lf 3154485291)) (node (lf 57730333745223) (lf 112163608428616) (lf 57730333745223) (lf 57730333745223)) (node (lf 16443547813) (lf 8781388846397831544844) (lf 16443547813) (lf 16443547813))) (node (node (lf 11745353871) (lf 9663963152) (lf 9076843038133824847960) (lf 11745353871)) (node (lf 1080969475363537040) (lf 7526983236581629083676) (lf 1080969475363537040) (lf 1080969475363537040)) (node (lf 1062970472097415308) (lf 11007123492) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16175194347) (lf 828743700665794580) (lf 16175194347) (lf 16175194347))) (node (node (lf 118207768879251) (lf 13087637548) (lf 118207768879251) (lf 118207768879251)) (node (lf 1515577) (lf 7896017198347805163550) (lf 1515577) (lf 1515577)) (node (lf 9076770979996205891734) (lf 1130512371275055172) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7852597305) (lf 118758262374436) (lf 7852597305) (lf 7852597305)))) (node (node (node (lf 13221798021) (lf 3359023) (lf 9002839860469435924516) (lf 13221798021)) (node (lf 8191210140077751713934) (lf 7084261372214724771856) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 175926223028284) (lf 7379517383576880857140) (lf 175926223028284) (lf 175926223028284)) (node (lf 1585320401457348696) (lf 9076680864566774104072) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 42334217707533) (lf 3514795) (lf 9002902928456405270596) (lf 42334217707533)) (node (lf 11068532865973856010252) (lf 6715389545532692463640) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 119310502125765) (lf 1130485978969063432) (lf 119310502125765) (lf 119310502125765)) (node (lf 16577847527) (lf 90169483231246) (lf 16577847527) (lf 16577847527))) (node (node (lf 1204243) (lf 10200834072) (lf 1204243) (lf 1204243)) (node (lf 29140480991253) (lf 7527055294175667142684) (lf 29140480991253) (lf 29140480991253)) (node (lf 62127843418129) (lf 16846094424) (lf 62127843418129) (lf 62127843418129)) (node (lf 16175194349) (lf 8707908119275567382548) (lf 16175194349) (lf 16175194349))) (node (node (lf 7896026205551489900690) (lf 878307492667850806) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 12416639129) (lf 109961766567966) (lf 12416639129) (lf 12416639129)) (node (lf 729161) (lf 1130538759688732742) (lf 729161) (lf 729161)) (node (lf 17248944352) (lf 108863999754296) (lf 17248944352) (lf 17248944352)))) (node (node (node (lf 10134610055) (lf 3350935) (lf 9076770951952484466724) (lf 10134610055)) (node (lf 88255274414894044026257412) (lf 95667175669776) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1613893) (lf 117659824472116) (lf 1613893) (lf 1613893)) (node (lf 1925349) (lf 8707836055084459556872) (lf 1925349) (lf 1925349))) (node (node (lf 95118293049477) (lf 3408241) (lf 1153055658179723332) (lf 95118293049477)) (node (lf 11142328850567594852366) (lf 8264952076524132401176) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 7181279307) (lf 140747891343368) (lf 7181279307) (lf 7181279307)) (node (lf 16175145161) (lf 7969732108252646506510) (lf 16175145161) (lf 16175145161))) (node (node (lf 1946361877) (lf 918841536836894748) (lf 1946361877) (lf 1946361877)) (node (lf 6936804533563976614036) (lf 7896026204447548293148) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 7852466197) (lf 1130504672546062372) (lf 7852466197) (lf 7852466197)) (node (lf 958579) (lf 7305649325995941199894) (lf 958579) (lf 958579))) (node (node (lf 10330573028832560971784) (lf 13087801408) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1548467) (lf 7896017206044386557996) (lf 1548467) (lf 1548467)) (node (lf 761939) (lf 1130537662727225452) (lf 761939) (lf 761939)) (node (lf 3514795) (lf 17181474884) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1335431) (lf 3408153) (lf 17181638744) (lf 1335431)) (node (lf 221195) (lf 15033983072) (lf 221195) (lf 221195)) (node (lf 4094009373) (lf 123156845821996) (lf 4094009373) (lf 4094009373)) (node (lf 1663131) (lf 7305586267904576503816) (lf 1663131) (lf 1663131))) (node (node (lf 13490004103) (lf 3424585) (lf 1153049059096592422) (lf 13490004103)) (node (lf 15637880999) (lf 8855337954478412857360) (lf 15637880999) (lf 15637880999)) (node (lf 13490512007) (lf 7527172407557188288576) (lf 13490512007) (lf 13490512007)) (node (lf 7315693605) (lf 118756651761676) (lf 7315693605) (lf 7315693605))) (node (node (lf 9731956875) (lf 3539327) (lf 1108004263508508752) (lf 9731956875)) (node (lf 16174817455) (lf 8855355973274968883224) (lf 16174817455) (lf 16174817455)) (node (lf 100344827939109294114897932) (lf 1130537656821645332) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1080994218402152620) (lf 129752305074196) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 17044108140551) (lf 963877533244899358) (lf 17044108140551) (lf 17044108140551)) (node (lf 135802102669491) (lf 7527046288075924013086) (lf 135802102669491) (lf 135802102669491)) (node (lf 119311441748119) (lf 1130511270958104632) (lf 119311441748119) (lf 119311441748119)) (node (lf 135805928259766) (lf 1062931982679932950) (lf 135805928259766) (lf 135805928259766)))) (node (node (node (lf 2483200005) (lf 3195173) (lf 7305658340891777351716) (lf 2483200005)) (node (lf 8117414155484147122316) (lf 6346382602065745772560) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 516143) (lf 7527172397661583638574) (lf 516143) (lf 516143)) (node (lf 778327) (lf 7305658325498614562824) (lf 778327) (lf 778327))) (node (node (lf 11476787339) (lf 3490135) (lf 9076770962947600744504) (lf 11476787339)) (node (lf 15772000427) (lf 6346391613663047041048) (lf 15772000427) (lf 15772000427)) (node (lf 57729796874309) (lf 123158724870216) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047274567) (lf 8560172032700990390284) (lf 7047274567) (lf 7047274567))) (node (node (lf 44531361898509) (lf 734172511369134104) (lf 1153055659521900632) (lf 44531361898509)) (node (lf 7717953587) (lf 6420241642551826022428) (lf 7717953587) (lf 7717953587)) (node (lf 16040648847) (lf 12349300792) (lf 16040648847) (lf 16040648847)) (node (lf 1080995317913796782) (lf 882786896194338836) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 100615582834823) (lf 1080959579020197934) (lf 100615582834823) (lf 100615582834823)) (node (lf 35737953558553) (lf 7084369466302363254814) (lf 35737953558553) (lf 35737953558553)) (node (lf 6510288983) (lf 1130531062973005892) (lf 6510288983) (lf 6510288983)) (node (lf 1693418338862694456) (lf 135250937036836) (lf 1693418338862694456) (lf 1693418338862694456)))) (node (node (node (lf 2617319431) (lf 3277107) (lf 8560172045895129923620) (lf 2617319431)) (node (lf 417827) (lf 86871082516496) (lf 417827) (lf 417827)) (node (lf 17248559295) (lf 100067638165556) (lf 17248559295) (lf 17248559295)) (node (lf 141302345490649) (lf 8560181037701221892104) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 42334217805837) (lf 3260771) (lf 1044942872669454404) (lf 42334217805837)) (node (lf 12684992653) (lf 8264916047727113371672) (lf 12684992653) (lf 12684992653)) (node (lf 119310502125705) (lf 1130494775062216712) (lf 119310502125705) (lf 119310502125705)) (node (lf 16577781927) (lf 108861181181966) (lf 16577781927) (lf 16577781927))) (node (node (lf 10134659219) (lf 734173611149213724) (lf 10134659219) (lf 10134659219)) (node (lf 64324987297813) (lf 95667980976156) (lf 64324987297813) (lf 64324987297813)) (node (lf 62128917192721) (lf 16846258284) (lf 62128917192721) (lf 62128917192721)) (node (lf 141303419347177) (lf 90170020102166) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1253401) (lf 12215148598) (lf 1253401) (lf 1253401)) (node (lf 12953526425) (lf 8855401012569777553438) (lf 12953526425) (lf 12953526425)) (node (lf 53332287234073) (lf 127553751547984) (lf 53332287234073) (lf 53332287234073)) (node (lf 141303352131776) (lf 129754720993336) (lf 141303352131776) (lf 141303352131776)))) (node (node (node (lf 13355901063) (lf 3473729) (lf 9076861023945032040484) (lf 13355901063)) (node (lf 8412526040113556504708) (lf 8264952072126085890064) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 112713432342661) (lf 7379562420672666271798) (lf 112713432342661) (lf 112713432342661)) (node (lf 1925351) (lf 1153049057083326472) (lf 1925351) (lf 1925351))) (node (node (lf 6346382602072256233604) (lf 3252619) (lf 1062958370958999622) (lf 6346382602072256233604)) (node (lf 11745419407) (lf 7527091320773662916632) (lf 11745419407) (lf 11745419407)) (node (lf 15772262603) (lf 1130504670935449612) (lf 15772262603) (lf 15772262603)) (node (lf 7449960491) (lf 9076545759876487626766) (lf 7449960491) (lf 7449960491))) (node (node (lf 3557007381) (lf 1008892084880957468) (lf 3557007381) (lf 3557007381)) (node (lf 9002857884217955877012) (lf 7896071240443822080028) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12544308438262711205908) (lf 972867689868099620) (lf 12544308438262711205908) (lf 12544308438262711205908)) (node (lf 134706416615604) (lf 9002749780780306956310) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 101715094462601) (lf 963880284506996808) (lf 101715094462601) (lf 101715094462601)) (node (lf 1564851) (lf 7084369473998944649260) (lf 1564851) (lf 1564851)) (node (lf 778315) (lf 140753864188020) (lf 778315) (lf 778315)) (node (lf 3293449) (lf 129755660517446) (lf 3293449) (lf 3293449)))))) (node (node (node (node (node (lf 155653) (lf 3375377) (lf 14496235600) (lf 155653)) (node (lf 119309428007061) (lf 1080976068271767619) (lf 119309428007061) (lf 119309428007061)) (node (lf 1466523) (lf 7527136367765052981292) (lf 1466523) (lf 1466523)) (node (lf 1810643) (lf 8559919828922833928200) (lf 1810643) (lf 1810643))) (node (node (lf 13745036271621) (lf 3195205) (lf 828753596270444582) (lf 13745036271621)) (node (lf 10847144912192639614982) (lf 7527091316375616405520) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1026930679425286276) (lf 105565330604086) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1925315) (lf 81373255860236) (lf 1925315) (lf 1925315))) (node (node (lf 7527046286980976582788) (lf 3506553) (lf 8560262136579375169606) (lf 7527046286980976582788)) (node (lf 131403384971407) (lf 7379562404179991855128) (lf 131403384971407) (lf 131403384971407)) (node (lf 44535388921925) (lf 1130537656418992142) (lf 44535388921925) (lf 44535388921925)) (node (lf 1941613) (lf 82473304375316) (lf 1941613) (lf 1941613))) (node (node (lf 86321931657349) (lf 774708756708950046) (lf 86321931657349) (lf 86321931657349)) (node (lf 31339772698647) (lf 109961632350236) (lf 31339772698647) (lf 31339772698647)) (node (lf 48934106488855) (lf 1130534359360454692) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023543) (lf 1153012774138593302) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1335443) (lf 3440925) (lf 134156257230956) (lf 1335443)) (node (lf 1286173) (lf 5829855753602429288464) (lf 1286173) (lf 1286173)) (node (lf 12685058205) (lf 98967723868206) (lf 12685058205) (lf 12685058205)) (node (lf 6510321693) (lf 91268592222216) (lf 6510321693) (lf 6510321693))) (node (node (lf 13490004101) (lf 3457357) (lf 891813886658396216) (lf 13490004101)) (node (lf 15637717129) (lf 123154966773776) (lf 15637717129) (lf 15637717129)) (node (lf 44535120453701) (lf 112163071557696) (lf 44535120453701) (lf 44535120453701)) (node (lf 16443580645) (lf 17181016076) (lf 16443580645) (lf 16443580645))) (node (node (lf 11745239183) (lf 878297594512916496) (lf 140753058463824) (lf 11745239183)) (node (lf 12953428113) (lf 8855446045267516456984) (lf 12953428113) (lf 12953428113)) (node (lf 121509793800333) (lf 1130512368188047382) (lf 121509793800333) (lf 121509793800333)) (node (lf 1957999) (lf 6125057704176870785044) (lf 1957999) (lf 1957999))) (node (node (lf 47830836371475) (lf 783720904101576748) (lf 47830836371475) (lf 47830836371475)) (node (lf 135801968320663) (lf 7379481342685233922078) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804250415255) (lf 1130533261190987832) (lf 135804250415255) (lf 135804250415255)) (node (lf 7986913385) (lf 1153055655092715542) (lf 7986913385) (lf 7986913385)))) (node (node (node (lf 11074084997) (lf 3227943) (lf 9076545771971115532324) (lf 11074084997)) (node (lf 10551960982613777399822) (lf 7379400270195359711248) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12819292335) (lf 112161863598126) (lf 12819292335) (lf 12819292335)) (node (lf 15101321375) (lf 8707691939896383438856) (lf 15101321375) (lf 15101321375))) (node (node (lf 24740152582155) (lf 3539291) (lf 1153052358839484472) (lf 24740152582155)) (node (lf 59926403964965) (lf 7526983234382605828120) (lf 59926403964965) (lf 59926403964965)) (node (lf 57730333810761) (lf 131955086458956) (lf 57730333810761) (lf 57730333810761)) (node (lf 7986798663) (lf 1044912086343876620) (lf 7986798663) (lf 7986798663))) (node (node (lf 1225023080250851336) (lf 810737553325326360) (lf 9076897090125446414440) (lf 1225023080250851336)) (node (lf 12148170899) (lf 7895981168451274506268) (lf 12148170899) (lf 12148170899)) (node (lf 130856783495310) (lf 13288128539) (lf 130856783495310) (lf 130856783495310)) (node (lf 62129722695761) (lf 1153030366190682132) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 118209782145171) (lf 864790095440904244) (lf 118209782145171) (lf 118209782145171)) (node (lf 3825639449) (lf 7896071241543333707806) (lf 3825639449) (lf 3825639449)) (node (lf 53332287348761) (lf 138001997496390) (lf 53332287348761) (lf 53332287348761)) (node (lf 7986864191) (lf 127554489745446) (lf 7986864191) (lf 7986864191)))) (node (node (node (lf 2617434119) (lf 3424567) (lf 8781541981979301953572) (lf 2617434119)) (node (lf 1351717) (lf 7527046280379342618640) (lf 1351717) (lf 1351717)) (node (lf 581699) (lf 105565196386356) (lf 581699) (lf 581699)) (node (lf 140752589668568) (lf 972852292208951304) (lf 140752589668568) (lf 140752589668568))) (node (node (lf 112710479093899) (lf 3309929) (lf 8560262135479863541828) (lf 112710479093899)) (node (lf 1433647) (lf 8855220865286147522584) (lf 1433647) (lf 1433647)) (node (lf 128107668906121) (lf 137997836746760) (lf 128107668906121) (lf 128107668906121)) (node (lf 7584161893) (lf 134149948997646) (lf 7584161893) (lf 7584161893))) (node (node (lf 14161436819) (lf 819740898585133084) (lf 14161436819) (lf 14161436819)) (node (lf 99517816152213) (lf 7896017197248293535772) (lf 99517816152213) (lf 99517816152213)) (node (lf 712787) (lf 16509747227) (lf 712787) (lf 712787)) (node (lf 7986896947) (lf 127553416003606) (lf 7986896947) (lf 7986896947))) (node (node (lf 48929945346057) (lf 918839888039215168) (lf 48929945346057) (lf 48929945346057)) (node (lf 499739) (lf 7527055302971760164908) (lf 499739) (lf 499739)) (node (lf 123709622395033) (lf 1130531064315183192) (lf 123709622395033) (lf 123709622395033)) (node (lf 3219847) (lf 108864805060676) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1106053) (lf 3490065) (lf 16375513168) (lf 1106053)) (node (lf 972878684850667668) (lf 13691805772) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 9224227824150015983770) (lf 105564659515436) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1827027) (lf 7305577260705321746440) (lf 1827027) (lf 1827027))) (node (node (lf 9740205138888510980100) (lf 3162439) (lf 882796791798988838) (lf 9740205138888510980100)) (node (lf 1368229) (lf 7527136352371890192400) (lf 1368229) (lf 1368229)) (node (lf 47833655336967) (lf 112162400469046) (lf 47833655336967) (lf 47833655336967)) (node (lf 8929278100447367282850) (lf 9002686724887965515788) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 17043571204103) (lf 3416479) (lf 1153049061244076102) (lf 17043571204103)) (node (lf 12953444525) (lf 8855301930079440338968) (lf 12953444525) (lf 12953444525)) (node (lf 44535388872717) (lf 1130494775867523092) (lf 44535388872717) (lf 44535388872717)) (node (lf 59930162339885) (lf 91269397528596) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 702645114753925252) (lf 878301993499017246) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 65424633258023) (lf 117658213859356) (lf 65424633258023) (lf 65424633258023)) (node (lf 103367511432038939215151174) (lf 1130511269750145062) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 974903) (lf 882787995705966614) (lf 974903) (lf 974903)))) (node (node (node (lf 872488965) (lf 3359007) (lf 135255903092846) (lf 872488965)) (node (lf 10478164998020038606860) (lf 6715299469142098378768) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4362592303) (lf 100067235512366) (lf 4362592303) (lf 4362592303)) (node (lf 15101305037) (lf 9127460872) (lf 15101305037) (lf 15101305037))) (node (node (lf 13490135177) (lf 3424597) (lf 1044936275599687736) (lf 13490135177)) (node (lf 15637880969) (lf 6420169582758764707864) (lf 15637880969) (lf 15637880969)) (node (lf 48933703852103) (lf 123158187999296) (lf 48933703852103) (lf 48933703852103)) (node (lf 15906676933) (lf 7305649320498383061004) (lf 15906676933) (lf 15906676933))) (node (node (lf 96217938911367) (lf 918841536031588368) (lf 140753863868496) (lf 96217938911367)) (node (lf 1974465) (lf 6420178592157042720796) (lf 1974465) (lf 1974465)) (node (lf 990904631520952460) (lf 1130537656955863062) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7449960495) (lf 8560036929110215540756) (lf 7449960495) (lf 7449960495))) (node (node (lf 84023517546404981246148614) (lf 11543085091) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9076626847213796245654) (lf 7084360459103108497438) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076798002144061571270) (lf 140749836845083) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7986815033) (lf 107763145932836) (lf 7986815033) (lf 7986815033)))) (node (node (node (lf 13221601413) (lf 3375405) (lf 8560118002699601379364) (lf 13221601413)) (node (lf 999886538786652302) (lf 6346391609265000529936) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1441187619047702584) (lf 123156980039726) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1843297) (lf 8560172030501967134728) (lf 1843297) (lf 1843297))) (node (node (lf 24740152582149) (lf 3440993) (lf 891820483728162884) (lf 24740152582149)) (node (lf 11068532865973856059428) (lf 86871619387416) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 99135164195684672269221896) (lf 137997836312584) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16577798375) (lf 6124994650483552600078) (lf 16577798375) (lf 16577798375))) (node (node (lf 9731956873) (lf 918841536568459288) (lf 1153056760912593012) (lf 9731956873)) (node (lf 8929043885775664726162) (lf 6715398554930970476572) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 44535388905489) (lf 2056272) (lf 44535388905489) (lf 44535388905489)) (node (lf 1657386792527921232) (lf 140747421122580) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 118209782145159) (lf 963869287243235380) (lf 118209782145159) (lf 118209782145159)) (node (lf 101717107974297) (lf 7527172388865490616350) (lf 101717107974297) (lf 101717107974297)) (node (lf 6510288969) (lf 1130533262130511942) (lf 6510288969) (lf 6510288969)) (node (lf 210014103650366) (lf 135251071254566) (lf 210014103650366) (lf 210014103650366)))) (node (node (node (lf 10134560903) (lf 3473723) (lf 8707836070477622345764) (lf 10134560903)) (node (lf 10773348927599370608674) (lf 7527055287578597376016) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1630403) (lf 8855355988668131672116) (lf 1630403) (lf 1630403)) (node (lf 843843) (lf 1107960283043332104) (lf 843843) (lf 843843))) (node (node (lf 112709673787525) (lf 3309935) (lf 8707908145663846449220) (lf 112709673787525)) (node (lf 11142112669538808283150) (lf 7379508360984463310872) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1044953874296258696) (lf 1130534357481406472) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 16175145191) (lf 6789140487533087719438) (lf 16175145191) (lf 16175145191))) (node (node (lf 29139004465171) (lf 900805692213452828) (lf 29139004465171) (lf 29139004465171)) (node (lf 101716973625493) (lf 7084369465202851627036) (lf 101716973625493) (lf 101716973625493)) (node (lf 1089988771729391762) (lf 2097307) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16577880275) (lf 6125057705276382412822) (lf 16577880275) (lf 16577880275))) (node (node (lf 48932092846089) (lf 12885426211) (lf 48932092846089) (lf 48932092846089)) (node (lf 417835) (lf 7084360466799689891884) (lf 417835) (lf 417835)) (node (lf 1008925627905540248) (lf 1130537662458789992) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3350935) (lf 129755526299716) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1597573) (lf 3211543) (lf 129756868477016) (lf 1597573)) (node (lf 237595) (lf 14362894422) (lf 237595) (lf 237595)) (node (lf 4362575901) (lf 8855401020266358947884) (lf 4362575901) (lf 4362575901)) (node (lf 2056403) (lf 82472499068936) (lf 2056403) (lf 2056403))) (node (node (lf 84122371432583) (lf 3293511) (lf 140748629082150) (lf 84122371432583)) (node (lf 1368201) (lf 7527172381168909221904) (lf 1368201) (lf 1368201)) (node (lf 98531217821732469624815622) (lf 8855446061760190873654) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047258181) (lf 107761535320076) (lf 7047258181) (lf 7047258181))) (node (node (lf 9961376916589078724614) (lf 3441023) (lf 1044953867785797712) (lf 9961376916589078724614)) (node (lf 1433745) (lf 8855337958876459368472) (lf 1433745) (lf 1433745)) (node (lf 100344237589254090412032012) (lf 972862741596012564) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 132507057627309) (lf 9932767252) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 810733705035423876) (lf 900827138461597726) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 93694038668630720082395158) (lf 6641602572536254922782) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 103367511432038389123694614) (lf 1130534359494672422) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 7986798679) (lf 891795194960723990) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 1409392645) (lf 3490079) (lf 17181884534) (lf 1409392645)) (node (lf 990878240020267148) (lf 8855121781696298680336) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4228309023) (lf 8265006131814288850990) (lf 4228309023) (lf 4228309023)) (node (lf 6510338135) (lf 134149546344456) (lf 6510338135) (lf 6510338135))) (node (node (lf 9597722763) (lf 3359063) (lf 140749837041720) (lf 9597722763)) (node (lf 3020251147) (lf 7526974227183351070744) (lf 3020251147) (lf 3020251147)) (node (lf 48933166964745) (lf 8265105225299742343240) (lf 48933166964745) (lf 48933166964745)) (node (lf 15369543845) (lf 9076536751577721241612) (lf 15369543845) (lf 15369543845))) (node (node (lf 6420178585566483398790) (lf 10939924496) (lf 1153049062452035672) (lf 6420178585566483398790)) (node (lf 1466419) (lf 7895918118056491204636) (lf 1466419) (lf 1466419)) (node (lf 16040681671) (lf 16845668388) (lf 16040681671) (lf 16040681671)) (node (lf 16175194343) (lf 8560117993903508357140) (lf 16175194343) (lf 16175194343))) (node (node (lf 87421443301511) (lf 810743601377476654) (lf 87421443301511) (lf 87421443301511)) (node (lf 35737953558581) (lf 8264952079822667284510) (lf 35737953558581) (lf 35737953558581)) (node (lf 9076798002144061472918) (lf 107762542051396) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7852466233) (lf 127554355527716) (lf 7852466233) (lf 7852466233)))) (node (node (node (lf 1105927) (lf 3457327) (lf 9076626836764408348708) (lf 1105927)) (node (lf 303139) (lf 7526983229984559317008) (lf 303139) (lf 303139)) (node (lf 175926223028280) (lf 7527091336166825705524) (lf 175926223028280) (lf 175926223028280)) (node (lf 1585320401457348688) (lf 1153029265873731592) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 24740957888517) (lf 3539297) (lf 9076689904751377694788) (lf 24740957888517)) (node (lf 11611234445) (lf 7084324427007554584600) (lf 11611234445) (lf 11611234445)) (node (lf 128106595147973) (lf 10402988040) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040911047) (lf 91268994875406) (lf 16040911047) (lf 16040911047))) (node (node (lf 1543675923) (lf 10939990040) (lf 1543675923) (lf 1543675923)) (node (lf 31339638464533) (lf 7895990175650529263644) (lf 31339638464533) (lf 31339638464533)) (node (lf 62128917192777) (lf 15570526312) (lf 62128917192777) (lf 62128917192777)) (node (lf 141303419363561) (lf 9003056024455457079316) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 7896026202252887867526) (lf 900819991971561526) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12953526453) (lf 7896125284738862252062) (lf 12953526453) (lf 12953526453)) (node (lf 5973286937) (lf 140750777180230) (lf 5973286937) (lf 5973286937)) (node (lf 17248944320) (lf 12348686392) (lf 17248944320) (lf 17248944320)))) (node (node (node (lf 11208351879) (lf 3375425) (lf 8781695104366632828964) (lf 11208351879)) (node (lf 12148121765) (lf 6715425569931664982032) (lf 12148121765) (lf 12148121765)) (node (lf 5167980613) (lf 8855446060660679245876) (lf 5167980613) (lf 5167980613)) (node (lf 1990885) (lf 1153040260990173192) (lf 1990885) (lf 1990885))) (node (node (lf 112710479093893) (lf 3457393) (lf 1153056757691367492) (lf 112710479093893)) (node (lf 11142328850567594819598) (lf 8855247886883911794712) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 5167996939) (lf 9395462156) (lf 5167996939) (lf 5167996939)) (node (lf 1080992019110461640) (lf 8560027918612425900046) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 3556974613) (lf 963859940924637212) (lf 3556974613) (lf 3556974613)) (node (lf 9002857885867424759972) (lf 8264961085922410414108) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 7852302357) (lf 1130511269615927332) (lf 7852302357) (lf 7852302357)) (node (lf 958565) (lf 7969732112650693017622) (lf 958565) (lf 958565))) (node (node (lf 84122774184073) (lf 918844280247222339) (lf 84122774184073) (lf 84122774184073)) (node (lf 1548459) (lf 8264952087519248678956) (lf 1548459) (lf 1548459)) (node (lf 761931) (lf 1130537662861443182) (lf 761931) (lf 761931)) (node (lf 3547567) (lf 13288210502) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1597575) (lf 3424537) (lf 129757942218856) (lf 1597575)) (node (lf 1286299) (lf 16107462768) (lf 1286299) (lf 1286299)) (node (lf 12953559221) (lf 131952938975276) (lf 12953559221) (lf 12953559221)) (node (lf 9224371956932425629850) (lf 675614716265152520) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 84122371432581) (lf 3457353) (lf 1153055656166457382) (lf 84122371432581)) (node (lf 1515685) (lf 109960827043856) (lf 1515685) (lf 1515685)) (node (lf 15503909063) (lf 7896107289032050409536) (lf 15503909063) (lf 15503909063)) (node (lf 7852564549) (lf 127552744914956) (lf 7852564549) (lf 7852564549))) (node (node (lf 87420906365063) (lf 684626310546522128) (lf 140751984590928) (lf 87420906365063)) (node (lf 16174669969) (lf 112160387203096) (lf 16174669969) (lf 16174669969)) (node (lf 130305886871749) (lf 1130538756333289492) (lf 130305886871749) (lf 130305886871749)) (node (lf 8855504637150434525356) (lf 130851816718356) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 30238650343447) (lf 10603487262) (lf 30238650343447) (lf 30238650343447)) (node (lf 135802102669463) (lf 8264916051025648255006) (lf 135802102669463) (lf 135802102669463)) (node (lf 122610110881991) (lf 1130512370469748792) (lf 122610110881991) (lf 122610110881991)) (node (lf 135805928128694) (lf 1098960780235767830) (lf 135805928128694) (lf 135805928128694)))) (node (node (node (lf 4630683653) (lf 3309861) (lf 7969741127546529169444) (lf 4630683653)) (node (lf 1302559) (lf 6420169578360718196752) (lf 1302559) (lf 1302559)) (node (lf 516127) (lf 7896107279136445759534) (lf 516127) (lf 516127)) (node (lf 6376054815) (lf 747672310303211528) (lf 6376054815) (lf 6376054815))) (node (node (lf 13624270987) (lf 3359067) (lf 9003056044246666379320) (lf 13624270987)) (node (lf 11745452171) (lf 6420178589958019465240) (lf 11745452171) (lf 11745452171)) (node (lf 44535120437257) (lf 131954818023496) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047274535) (lf 9002893890470824935436) (lf 7047274535) (lf 7047274535))) (node (node (lf 44531361898505) (lf 702645109250031640) (lf 1153056759033544792) (lf 44531361898505)) (node (lf 3691405331) (lf 6641602571436743295004) (lf 3691405331) (lf 3691405331)) (node (lf 130856783528134) (lf 16845832248) (lf 130856783528134) (lf 130856783528134)) (node (lf 1974385) (lf 7969876226739257507860) (lf 1974385) (lf 1974385))) (node (node (lf 118207768879239) (lf 11678277678) (lf 118207768879239) (lf 118207768879239)) (node (lf 4362543159) (lf 7896026205547059920926) (lf 4362543159) (lf 4362543159)) (node (lf 5973401673) (lf 1130533261996294212) (lf 5973401673) (lf 5973401673)) (node (lf 1693418338057388088) (lf 17181212708) (lf 1693418338057388088) (lf 1693418338057388088)))) (node (node (node (lf 4764803079) (lf 3391797) (lf 9076680879959936892964) (lf 4764803079)) (node (lf 1351843) (lf 6641602564839673528336) (lf 1351843) (lf 1351843)) (node (lf 17248559293) (lf 7379562419573154644020) (lf 17248559293) (lf 17248559293)) (node (lf 141302345474265) (lf 8707754990291166740488) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 86321394720907) (lf 3309923) (lf 1062957271447371844) (lf 86321394720907)) (node (lf 15906349229) (lf 94568200896536) (lf 15906349229) (lf 15906349229)) (node (lf 128106595147913) (lf 1130504670667014152) (lf 128106595147913) (lf 128106595147913)) (node (lf 15503777959) (lf 9530114062) (lf 15503777959) (lf 15503777959))) (node (node (lf 12013707411) (lf 711654507528044572) (lf 12013707411) (lf 12013707411)) (node (lf 93091568025198314593337364) (lf 6715425576528734748700) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12396716473473078755400) (lf 15973179502) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 16175177961) (lf 101165136543766) (lf 16175177961) (lf 16175177961))) (node (node (lf 13745439023113) (lf 12214362166) (lf 13745439023113) (lf 13745439023113)) (node (lf 864792845495992472) (lf 117658348077086) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 6510288921) (lf 138004279394384) (lf 6510288921) (lf 6510288921)) (node (lf 141303352131776) (lf 130854232637496) (lf 141303352131776) (lf 141303352131776)))) (node (node (node (lf 13356032135) (lf 3506497) (lf 9076870031144286797860) (lf 13356032135)) (node (lf 1368103) (lf 8855247882485865283600) (lf 1368103) (lf 1368103)) (node (lf 125907571875973) (lf 7527136373262611120182) (lf 125907571875973) (lf 125907571875973)) (node (lf 1990887) (lf 9003074032256896827400) (lf 1990887) (lf 1990887))) (node (node (lf 7526974222789667537028) (lf 3375481) (lf 1071965570347958342) (lf 7526974222789667537028)) (node (lf 16040452263) (lf 7896026202248525037592) (lf 16040452263) (lf 16040452263)) (node (lf 13758980235) (lf 1130512367516958732) (lf 13758980235) (lf 13758980235)) (node (lf 16040960235) (lf 9076626824669780443150) (lf 16040960235) (lf 16040960235))) (node (node (lf 83417800140907063963435012) (lf 1080953531236483100) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 9002857885867424645268) (lf 8265006121918684200988) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12544308436063285182484) (lf 1130522264732368932) (lf 12544308436063285182484) (lf 12544308436063285182484)) (node (lf 16443654324) (lf 9076536757075279380502) (lf 16443654324) (lf 16443654324))) (node (node (lf 119307280507017) (lf 13423108168) (lf 119307280507017) (lf 119307280507017)) (node (lf 1564843) (lf 7527091331768779194412) (lf 1564843) (lf 1564843)) (node (lf 778267) (lf 140754334695542) (lf 778267) (lf 778267)) (node (lf 3326217) (lf 130855172161606) (lf 3326217) (lf 3326217)))))) (node (node (node (node (node (lf 548871) (lf 3408145) (lf 15570108496) (lf 548871)) (node (lf 119309428007049) (lf 1080976073842098252) (lf 119309428007049) (lf 119309428007049)) (node (lf 2056371) (lf 7896071249239915102252) (lf 2056371) (lf 2056371)) (node (lf 1810635) (lf 78074452492296) (lf 1810635) (lf 1810635))) (node (node (lf 40133852274697) (lf 3227973) (lf 7969822193439333613606) (lf 40133852274697)) (node (lf 12282355879) (lf 8264961079325340647440) (lf 12282355879) (lf 12282355879)) (node (lf 1026932878448541828) (lf 7896107283534492270646) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1925283) (lf 6051198665889813790732) (lf 1925283) (lf 1925283))) (node (node (lf 1171471) (lf 3539321) (lf 1153040265150922822) (lf 1171471)) (node (lf 131403384938639) (lf 7527136356769936703512) (lf 131403384938639) (lf 131403384938639)) (node (lf 59928820162635) (lf 10403086356) (lf 59928820162635) (lf 59928820162635)) (node (lf 62129722712109) (lf 675621313334919188) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 99516339658901) (lf 878297595452440606) (lf 99516339658901) (lf 99516339658901)) (node (lf 65424767508519) (lf 8855355975473992138780) (lf 65424767508519) (lf 65424767508519)) (node (lf 65426915254295) (lf 1130537657895387172) (lf 65426915254295) (lf 65426915254295)) (node (lf 974963) (lf 828744800177422358) (lf 974963) (lf 974963)))) (node (node (node (lf 1597587) (lf 3473693) (lf 135255768875116) (lf 1597587)) (node (lf 10478020865789331144716) (lf 6346364587667236257808) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12684992669) (lf 7084369475098456277038) (lf 12684992669) (lf 12684992669)) (node (lf 761933) (lf 101164197019656) (lf 761933) (lf 761933))) (node (node (lf 10268844169) (lf 3244369) (lf 8560181064089500958776) (lf 10268844169)) (node (lf 1515657) (lf 131951059927056) (lf 1515657) (lf 1515657)) (node (lf 48933166964805) (lf 8265105220901695832128) (lf 48933166964805) (lf 48933166964805)) (node (lf 15638241477) (lf 6125057699778824273932) (lf 15638241477) (lf 15638241477))) (node (node (lf 96217938911371) (lf 900799095143686160) (lf 1099008059235991632) (lf 96217938911371)) (node (lf 16174817453) (lf 123155503644696) (lf 16174817453) (lf 16174817453)) (node (lf 130305886822541) (lf 85222218137622) (lf 130305886822541) (lf 130305886822541)) (node (lf 7584211051) (lf 6789140490831622602772) (lf 7584211051) (lf 7584211051))) (node (node (lf 47832447049751) (lf 810742501865848876) (lf 47832447049751) (lf 47832447049751)) (node (lf 7010591510958326464662) (lf 7895990176750040891422) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804116164807) (lf 1130534360702631992) (lf 135804116164807) (lf 135804116164807)) (node (lf 7986913369) (lf 1153056754604359702) (lf 7986913369) (lf 7986913369)))) (node (node (node (lf 13221568645) (lf 3260711) (lf 7231952429390097743908) (lf 13221568645)) (node (lf 86441664369572064459407374) (lf 7526974222785304559632) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12819292319) (lf 8855401021365870575662) (lf 12819292319) (lf 12819292319)) (node (lf 1827031) (lf 7305793433487435923464) (lf 1827031) (lf 1827031))) (node (node (lf 24740957888523) (lf 3318163) (lf 9076897063737167347768) (lf 24740957888523)) (node (lf 59927477723173) (lf 7895918115857467949080) (lf 59927477723173) (lf 59927477723173)) (node (lf 48933703852041) (lf 123159664394326) (lf 48933703852041) (lf 48933703852041)) (node (lf 7986798631) (lf 140746884251660) (lf 7986798631) (lf 7986798631))) (node (node (lf 1225023080250834952) (lf 900803493190197272) (lf 1153055660595642472) (lf 1225023080250834952)) (node (lf 16308936883) (lf 8264916049926136627228) (lf 16308936883) (lf 16308936883)) (node (lf 1071978770662473870) (lf 13288824902) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 1657386792662171752) (lf 972858889278717972) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 100615985488007) (lf 900818886352986164) (lf 100615985488007) (lf 100615985488007)) (node (lf 4362543129) (lf 8265006123018195828766) (lf 4362543129) (lf 4362543129)) (node (lf 5973401673) (lf 1130522267014070342) (lf 5973401673) (lf 5973401673)) (node (lf 210014640652382) (lf 129753513033766) (lf 210014640652382) (lf 210014640652382)))) (node (node (node (lf 4764917767) (lf 3359035) (lf 9002902910864219226148) (lf 4764917767)) (node (lf 29140078338053) (lf 8855211853688846254096) (lf 29140078338053) (lf 29140078338053)) (node (lf 614467) (lf 8855337974269622157364) (lf 614467) (lf 614467)) (node (lf 140752589652184) (lf 1044909887320621064) (lf 140752589652184) (lf 140752589652184))) (node (node (lf 112711552835723) (lf 3342697) (lf 8707836088069808390212) (lf 112711552835723)) (node (lf 25841409253391) (lf 95667712540696) (lf 25841409253391) (lf 25841409253391)) (node (lf 1044953874296258756) (lf 1130522262853320712) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 7047258185) (lf 135249460641806) (lf 7047258185) (lf 7047258185))) (node (node (lf 7748434236364146507923) (lf 864776894657355804) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103916265447589) (lf 8264952078723155656732) (lf 103916265447589) (lf 103916265447589)) (node (lf 16309215443) (lf 16510050422) (lf 16309215443) (lf 16309215443)) (node (lf 16577896691) (lf 129752439291926) (lf 16577896691) (lf 16577896691))) (node (node (lf 31337759285257) (lf 918841539252813888) (lf 31337759285257) (lf 31337759285257)) (node (lf 516147) (lf 7895990184446622285868) (lf 516147) (lf 516147)) (node (lf 123159866687688) (lf 1130537661385048152) (lf 123159866687688) (lf 123159866687688)) (node (lf 3227907) (lf 13153992772) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1138821) (lf 3522833) (lf 16509747280) (lf 1138821)) (node (lf 7969822186296669536392) (lf 14362001443) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1548349) (lf 7527172396562072010796) (lf 1548349) (lf 1548349)) (node (lf 1827019) (lf 666607517010395144) (lf 1827019) (lf 1827019))) (node (node (lf 9740205143286557491204) (lf 3211591) (lf 891803991053746214) (lf 9740205143286557491204)) (node (lf 12416508069) (lf 8265006115321614434320) (lf 12416508069) (lf 12416508069)) (node (lf 12027736550504451858498) (lf 8265105215404137693238) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1876069) (lf 90169349013516) (lf 1876069) (lf 1876069))) (node (node (lf 25840603766799) (lf 3359103) (lf 1153051260267364422) (lf 25840603766799)) (node (lf 11745468561) (lf 105563317338136) (lf 11745468561) (lf 11745468561)) (node (lf 59928820162573) (lf 1130504671472320532) (lf 59928820162573) (lf 59928820162573)) (node (lf 132507057873101) (lf 101165002326036) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 810733705035423890) (lf 864780749256523806) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 65424633258007) (lf 8855446047466539712540) (lf 65424633258007) (lf 65424633258007)) (node (lf 103366625961301253300994070) (lf 1130512369261789222) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 7986667575) (lf 7969876227838769135638) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 1409359877) (lf 3408159) (lf 17181818990) (lf 1409359877)) (node (lf 85837127663780156267462668) (lf 7084234350616960499728) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4362592287) (lf 7379562416274619760686) (lf 4362592287) (lf 4362592287)) (node (lf 15101304989) (lf 118756383326216) (lf 15101304989) (lf 15101304989))) (node (node (lf 7379382255801213173892) (lf 3473749) (lf 1062950674377605176) (lf 7379382255801213173892)) (node (lf 1044936279761125512) (lf 6641530511643681980440) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 57729796874311) (lf 131954281152576) (lf 57729796874311) (lf 57729796874311)) (node (lf 15906676901) (lf 7969732107153134878732) (lf 15906676901) (lf 15906676901))) (node (node (lf 10671480967) (lf 963877532305375248) (lf 8707908156658962727000) (lf 10671480967)) (node (lf 1974417) (lf 6641539521041959993372) (lf 1974417) (lf 1974417)) (node (lf 1062962225558880396) (lf 1107970730551590934) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7449927727) (lf 7231952420594004721684) (lf 7449927727) (lf 7449927727))) (node (node (lf 87421443301523) (lf 11544059948) (lf 87421443301523) (lf 87421443301523)) (node (lf 9076653869361651826838) (lf 7379508364282998194206) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8191327264458147414166) (lf 140754334187576) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7986683961) (lf 108862657576996) (lf 7986683961) (lf 7986683961)))) (node (node (node (lf 11074183301) (lf 3391789) (lf 8707691955289546227748) (lf 11074183301)) (node (lf 999903581552459926) (lf 6420178585559972954128) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1441187619047702584) (lf 131953073193006) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 12986944728738600517712) (lf 8707745983091911983112) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 24740957921293) (lf 3473761) (lf 7969885260326791331908) (lf 24740957921293)) (node (lf 11068532857727317475340) (lf 6420241640352802766872) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 99135754527523827993837576) (lf 1130480481410842632) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 15638257863) (lf 6789077437138304417806) (lf 15638257863) (lf 15638257863))) (node (node (lf 9731940489) (lf 963853888912908312) (lf 9731940489) (lf 9731940489)) (node (lf 1482805) (lf 7084333436405832597532) (lf 1482805) (lf 1482805)) (node (lf 62128917192781) (lf 14496235547) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507192107241) (lf 8560262109091584475156) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 6715326495144419672198) (lf 12080930868) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12953526455) (lf 7896107270340352737310) (lf 12953526455) (lf 12953526455)) (node (lf 794713) (lf 1130534361642156102) (lf 794713) (lf 794713)) (node (lf 1720439936224313406) (lf 17181229094) (lf 1720439936224313406) (lf 1720439936224313406)))) (node (node (node (lf 11208302727) (lf 3506491) (lf 8781623046772594769956) (lf 11208302727)) (node (lf 10773348923200854310916) (lf 8264925050528321617936) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1663171) (lf 112162266251316) (lf 1663171) (lf 1663171)) (node (lf 106994141370981130044981282) (lf 140746615816200) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 95118293082253) (lf 3342703) (lf 1153049061109858372) (lf 95118293082253)) (node (lf 11142328850567594852390) (lf 7527082313574408159256) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1044953874296242312) (lf 1130537656016338952) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 16175145189) (lf 7231862345302922264590) (lf 16175145189) (lf 16175145189))) (node (node (lf 1946329107) (lf 900827138327379996) (lf 1946329107) (lf 1946329107)) (node (lf 103915996881045) (lf 7379517370382741323804) (lf 103915996881045) (lf 103915996881045)) (node (lf 7852466245) (lf 2097403) (lf 7852466245) (lf 7852466245)) (node (lf 16577880243) (lf 6789140491931134230550) (lf 16577880243) (lf 16577880243))) (node (node (lf 10330573028832560988180) (lf 12886237248) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 11584834534455200006170) (lf 7379508371979579588652) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 123159866572952) (lf 1130538761970434152) (lf 123159866572952) (lf 123159866572952)) (node (lf 3449251) (lf 134153572876356) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1138823) (lf 3277079) (lf 134154915053656) (lf 1138823)) (node (lf 253979) (lf 15033720928) (lf 253979) (lf 253979)) (node (lf 4094074925) (lf 117659287601196) (lf 4094074925) (lf 4094074925)) (node (lf 1728667) (lf 6124994647185017716744) (lf 1728667) (lf 1728667))) (node (node (lf 10268778631) (lf 3342663) (lf 9002983976757023670310) (lf 10268778631)) (node (lf 1908903) (lf 7896107262643771342864) (lf 1908903) (lf 1908903)) (node (lf 12027736550504384708614) (lf 123157516910646) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7047258149) (lf 108861046964236) (lf 7047258149) (lf 7047258149))) (node (node (lf 9961448974183116652550) (lf 3473791) (lf 1062968266563715152) (lf 9961448974183116652550)) (node (lf 1974447) (lf 109961363914776) (lf 1974447) (lf 1974447)) (node (lf 100344827885064449117683724) (lf 1130522263658627092) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 130307497500845) (lf 118757188632596) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1237015) (lf 918841536971112478) (lf 1237015) (lf 1237015)) (node (lf 93696104730989123407855654) (lf 7084324430306089467934) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 119311441748167) (lf 1130537658029604902) (lf 119311441748167) (lf 119311441748167)) (node (lf 7986667575) (lf 1153030366324899862) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 2483134469) (lf 3522847) (lf 6789149506826970382372) (lf 2483134469)) (node (lf 990895282651873428) (lf 83572547584016) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 516151) (lf 8855301942174068244526) (lf 516151) (lf 516151)) (node (lf 794719) (lf 135249057988616) (lf 794719) (lf 794719))) (node (node (lf 11476770955) (lf 3408215) (lf 8560262128882793775160) (lf 11476770955)) (node (lf 11745468587) (lf 7895909108658213191704) (lf 11745468587) (lf 11745468587)) (node (lf 57729259986953) (lf 8855401035659521736776) (lf 57729259986953) (lf 57729259986953)) (node (lf 1892455) (lf 882782498147827724) (lf 1892455) (lf 1892455))) (node (node (lf 1187857) (lf 9664225296) (lf 1153051261475323992) (lf 1187857)) (node (lf 3691421747) (lf 8855148809891132719132) (lf 3691421747) (lf 3691421747)) (node (lf 13624729743) (lf 16845684774) (lf 13624729743) (lf 13624729743)) (node (lf 16175194287) (lf 9002839851673342902292) (lf 16175194287) (lf 16175194287))) (node (node (lf 100615985504407) (lf 864786796906020910) (lf 100615985504407) (lf 100615985504407)) (node (lf 31339772813337) (lf 8855247890182446678046) (lf 31339772813337) (lf 31339772813337)) (node (lf 9076798001593970114710) (lf 138001863278660) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7047159865) (lf 130852890460196) (lf 7047159865) (lf 7047159865)))) (node (node (node (lf 1006706695) (lf 3506479) (lf 7305793448880598712356) (lf 1006706695)) (node (lf 319523) (lf 8264852992934283558928) (lf 319523) (lf 319523)) (node (lf 175926223011896) (lf 8264961099116549947444) (lf 175926223011896) (lf 175926223011896)) (node (lf 1585320401457315920) (lf 891787498379329544) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 42333143932933) (lf 3162467) (lf 1153030369411907652) (lf 42333143932933)) (node (lf 11611185293) (lf 7527046284777389129752) (lf 11611185293) (lf 11611185293)) (node (lf 110514274869385) (lf 16845438984) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040911015) (lf 101164599672846) (lf 16040911015) (lf 16040911015))) (node (node (lf 3422724115) (lf 10201096216) (lf 3422724115) (lf 3422724115)) (node (lf 64325255864357) (lf 8264925057125391384604) (lf 64325255864357) (lf 64325255864357)) (node (lf 53331750363153) (lf 16846225512) (lf 53331750363153) (lf 53331750363153)) (node (lf 16175194345) (lf 1153049057888632852) (lf 16175194345) (lf 16175194345))) (node (node (lf 7896026205551489900678) (lf 900819985864613942) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 106115288703129) (lf 8855355976573503766558) (lf 106115288703129) (lf 106115288703129)) (node (lf 729113) (lf 140754334302278) (lf 729113) (lf 729113)) (node (lf 17248813248) (lf 118759604551736) (lf 17248813248) (lf 17248813248)))) (node (node (node (lf 13355835527) (lf 3408193) (lf 9003056033251550101540) (lf 13355835527)) (node (lf 12148056197) (lf 7084360451406527102992) (lf 12148056197) (lf 12148056197)) (node (lf 97926681079912863791333380) (lf 123157382692916) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876163) (lf 8707908112678497615880) (lf 1876163) (lf 1876163))) (node (node (lf 112711552835717) (lf 3482023) (lf 972886377069412422) (lf 112711552835717)) (node (lf 11745452199) (lf 98966247473176) (lf 11745452199) (lf 11745452199)) (node (lf 12175328511995280900106) (lf 10403020812) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 7449976939) (lf 9002749776382260445198) (lf 7449976939) (lf 7449976939))) (node (node (lf 29139004465157) (lf 963856087936163868) (lf 29139004465157) (lf 29139004465157)) (node (lf 9002857885867424759956) (lf 100066027552796) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12544308438262711205956) (lf 891802896575283236) (lf 12544308438262711205956) (lf 12544308438262711205956)) (node (lf 958517) (lf 8560027923010472411158) (lf 958517) (lf 958517))) (node (node (lf 101715094462613) (lf 918844288233209928) (lf 101715094462613) (lf 101715094462613)) (node (lf 1548443) (lf 8855247897879028072492) (lf 1548443) (lf 1548443)) (node (lf 761883) (lf 1130538762373087342) (lf 761883) (lf 761883)) (node (lf 3178761) (lf 118760544075846) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1204363) (lf 3490073) (lf 134155988795496) (lf 1204363)) (node (lf 1302683) (lf 16107044931) (lf 1302683) (lf 1302683)) (node (lf 12953559213) (lf 7084360467899201519662) (lf 12953559213) (lf 12953559213)) (node (lf 1810525) (lf 9002686722688942260232) (lf 1810525) (lf 1810525))) (node (node (lf 110510650499205) (lf 3293515) (lf 882806687403638840) (lf 110510650499205)) (node (lf 1351817) (lf 8855355968876922372112) (lf 1351817) (lf 1351817)) (node (lf 14430036103) (lf 8265042170506912530496) (lf 14430036103) (lf 14430036103)) (node (lf 7852564517) (lf 129751768203276) (lf 7852564517) (lf 7852564517))) (node (node (lf 9731956871) (lf 684626312694005776) (lf 1062977062656868432) (lf 9731956871)) (node (lf 1581229) (lf 8265105198911463276568) (lf 1581229) (lf 1581229)) (node (lf 112713566560397) (lf 16845553686) (lf 112713566560397) (lf 112713566560397)) (node (lf 1080994218401956012) (lf 134150351650836) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 47830836387863) (lf 10940039198) (lf 47830836387863) (lf 47830836387863)) (node (lf 100617327796375) (lf 8855211861385427648542) (lf 100617327796375) (lf 100617327796375)) (node (lf 122610110881943) (lf 138001057972280) (lf 122610110881943) (lf 122610110881943)) (node (lf 1112522164304265398) (lf 140747555340310) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 4630814725) (lf 3326245) (lf 8560036937906308562980) (lf 4630814725)) (node (lf 10551816850382935736334) (lf 6641530507245635469328) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12953575607) (lf 109962840309806) (lf 12953575607) (lf 12953575607)) (node (lf 778271) (lf 7305739390291907379208) (lf 778271) (lf 778271))) (node (node (lf 13624500363) (lf 3391835) (lf 9076843020541638803512) (lf 13624500363)) (node (lf 15772016811) (lf 6641539518842936737816) (lf 15772016811) (lf 15772016811)) (node (lf 57730333745221) (lf 8855401037858544992332) (lf 57730333745221) (lf 57730333745221)) (node (lf 7986864231) (lf 9076680866765797359628) (lf 7986864231) (lf 7986864231))) (node (node (lf 44531361882121) (lf 878287699444989976) (lf 9003074085033454960744) (lf 44531361882121)) (node (lf 7717969971) (lf 6715389547731715719196) (lf 7717969971) (lf 7717969971)) (node (lf 122059348295822) (lf 13153894427) (lf 122059348295822) (lf 122059348295822)) (node (lf 62129856946281) (lf 8560172037099036901396) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 118209782161559) (lf 11677491246) (lf 118209782161559) (lf 118209782161559)) (node (lf 3825655833) (lf 100066161770526) (lf 3825655833) (lf 3825655833)) (node (lf 729175) (lf 1130537660042870852) (lf 729175) (lf 729175)) (node (lf 1693417238545760312) (lf 101166210285606) (lf 1693417238545760312) (lf 1693417238545760312)))) (node (node (node (lf 1543626759) (lf 3424565) (lf 7969885242734605287460) (lf 1543626759)) (node (lf 1368227) (lf 6715389541134645952528) (lf 1368227) (lf 1368227)) (node (lf 17248559289) (lf 7527136372163099492404) (lf 17248559289) (lf 17248559289)) (node (lf 1153045214564942040) (lf 9002902895471056437256) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 95117487743115) (lf 3178857) (lf 1098986069003206724) (lf 95117487743115)) (node (lf 15906218125) (lf 7084333434206809341976) (lf 15906218125) (lf 15906218125)) (node (lf 128107668906181) (lf 1130511267736879112) (lf 128107668906181) (lf 128107668906181)) (node (lf 9076870068535266164902) (lf 127552879132686) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 14161191059) (lf 878288799225069596) (lf 14161191059) (lf 14161191059)) (node (lf 93091568025198314593222676) (lf 7084360458003596869660) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 12396716465226405969936) (lf 16846274670) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 17248952557) (lf 108861718052886) (lf 17248952557) (lf 17248952557))) (node (node (lf 31337759301653) (lf 13087719478) (lf 31337759301653) (lf 31337759301653)) (node (lf 516157) (lf 123155906297886) (lf 516157) (lf 516157)) (node (lf 123709622509769) (lf 138005084799056) (lf 123709622509769) (lf 123709622509769)) (node (lf 3162371) (lf 134152767569976) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1122313) (lf 3522881) (lf 9076897052742051069988) (lf 1122313)) (node (lf 10846928735012479320070) (lf 98965710602256) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1026932878649893058) (lf 7896071254737473241142) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1892547) (lf 1153051256106614792) (lf 1892547) (lf 1892547))) (node (node (lf 7527046280383705464964) (lf 3408249) (lf 1098987168514834502) (lf 7527046280383705464964)) (node (lf 16040583343) (lf 8264961083723387158552) (lf 16040583343) (lf 16040583343)) (node (lf 1925323) (lf 1130537656284774412) (lf 1925323) (lf 1925323)) (node (lf 16040943819) (lf 140747018469390) (lf 16040943819) (lf 16040943819))) (node (node (lf 86321931657363) (lf 10940022812) (lf 86321931657363) (lf 86321931657363)) (node (lf 1499191) (lf 8855301932278463594524) (lf 1499191) (lf 1499191)) (node (lf 12544308438262711091220) (lf 1044925283906158628) (lf 12544308438262711091220) (lf 12544308438262711091220)) (node (lf 134706416615604) (lf 1153011674626949142) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 119309428007063) (lf 13422362691) (lf 119309428007063) (lf 119309428007063)) (node (lf 1564827) (lf 7896026213243641315372) (lf 1564827) (lf 1564827)) (node (lf 680011) (lf 76974940848136) (lf 680011) (lf 680011)) (node (lf 3457291) (lf 134153707094086) (lf 3457291) (lf 3457291)))))) (node (node (node (node (node (lf 155659) (lf 3440913) (lf 15838576720) (lf 155659)) (node (lf 828746454143238280) (lf 13691543628) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 2056363) (lf 8265006130714777223212) (lf 2056363) (lf 2056363)) (node (lf 2056413) (lf 81372987424776) (lf 2056413) (lf 2056413))) (node (node (lf 9739988966106397196292) (lf 3293509) (lf 9076626837863919976486) (lf 9739988966106397196292)) (node (lf 100617059360903) (lf 100065222246416) (lf 100617059360903) (lf 100617059360903)) (node (lf 1630279) (lf 109963377180726) (lf 1630279) (lf 1630279)) (node (lf 1990851) (lf 8559955859918876213260) (lf 1990851) (lf 1990851))) (node (node (lf 17043571204107) (lf 3187075) (lf 8707908146763358076998) (lf 17043571204107)) (node (lf 8781505959233624260750) (lf 7896071238244798824472) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 44535388921869) (lf 16845537300) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129722662957) (lf 8559964871516177481748) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 99516071190661) (lf 810737553727979550) (lf 99516071190661) (lf 99516071190661)) (node (lf 65424767508503) (lf 112160655638556) (lf 65424767508503) (lf 65424767508503)) (node (lf 65426781003799) (lf 1130538757407031332) (lf 65426781003799) (lf 65426781003799)) (node (lf 974951) (lf 9002839852772854530070) (lf 974951) (lf 974951)))) (node (node (node (lf 7158066364012550996100) (lf 3490077) (lf 17181802604) (lf 7158066364012550996100)) (node (lf 10478164980977407000588) (lf 6420151563962208682000) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1564735) (lf 7896026214343152943150) (lf 1564735) (lf 1564735)) (node (lf 761885) (lf 107761266884616) (lf 761885) (lf 761885))) (node (node (lf 110511187435657) (lf 3375445) (lf 1153030368606601272) (lf 110511187435657)) (node (lf 1908921) (lf 5829873772398985314328) (lf 1908921) (lf 1908921)) (node (lf 57729259987013) (lf 8855401031261475225664) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638241445) (lf 6789140486433576091660) (lf 15638241445) (lf 15638241445))) (node (node (lf 10671480971) (lf 900827137522073616) (lf 140753326932048) (lf 10671480971)) (node (lf 16174653585) (lf 131951596797976) (lf 16174653585) (lf 16174653585)) (node (lf 130306960629901) (lf 1044920335768289302) (lf 130306960629901) (lf 130306960629901)) (node (lf 7584211047) (lf 7969732111551181389844) (lf 7584211047) (lf 7584211047))) (node (node (lf 84022336846697872777953286) (lf 864785697394393132) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 9076653869361651925158) (lf 8855220868584682405918) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 118211661586583) (lf 1130537659237564472) (lf 118211661586583) (lf 118211661586583)) (node (lf 7986913337) (lf 91270471270436) (lf 7986913337) (lf 7986913337)))) (node (node (node (lf 10000375941) (lf 3309863) (lf 7305739405685070168100) (lf 10000375941)) (node (lf 105014031999119) (lf 8855139796094808195088) (lf 105014031999119) (lf 105014031999119)) (node (lf 12819226783) (lf 117659421818926) (lf 12819226783) (lf 12819226783)) (node (lf 14967038111) (lf 882780299124572168) (lf 14967038111) (lf 14967038111))) (node (node (lf 42333143932939) (lf 3375457) (lf 1153055657374416952) (lf 42333143932939)) (node (lf 59926403915789) (lf 8264852997332330070040) (lf 59926403915789) (lf 59926403915789)) (node (lf 57729796874249) (lf 131955757547606) (lf 57729796874249) (lf 57729796874249)) (node (lf 6912794663) (lf 8560262104693537964044) (lf 6912794663) (lf 6912794663))) (node (node (lf 79724190736521) (lf 900827138058944536) (lf 1153056760107286632) (lf 79724190736521)) (node (lf 12282388627) (lf 8855211860285916020764) (lf 12282388627) (lf 12282388627)) (node (lf 53331750395977) (lf 16845946950) (lf 53331750395977) (lf 53331750395977)) (node (lf 1657386792662171728) (lf 1044916484390387732) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 118208171532423) (lf 900827139937992756) (lf 118208171532423) (lf 118208171532423)) (node (lf 106115288719541) (lf 8855301933377975222302) (lf 106115288719541) (lf 106115288719541)) (node (lf 48934106505241) (lf 1044943975603830854) (lf 48934106505241) (lf 48934106505241)) (node (lf 210014640652350) (lf 130853024677926) (lf 210014640652350) (lf 210014640652350)))) (node (node (node (lf 4765048839) (lf 3391803) (lf 9076689887159191650340) (lf 4765048839)) (node (lf 55528894341157) (lf 94567664025616) (lf 55528894341157) (lf 55528894341157)) (node (lf 680003) (lf 109963242962996) (lf 680003) (lf 680003)) (node (lf 843877) (lf 1062924286098538504) (lf 843877) (lf 843877))) (node (node (lf 86321394720901) (lf 3244399) (lf 9076770969544670511172) (lf 86321394720901)) (node (lf 61026049810471) (lf 6715425574329711493144) (lf 61026049810471) (lf 61026049810471)) (node (lf 972888033719779464) (lf 1130531058946473992) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 7584161865) (lf 17181032462) (lf 7584161865) (lf 7584161865))) (node (node (lf 1220629) (lf 864780749122306076) (lf 1220629) (lf 1220629)) (node (lf 103916265447573) (lf 8855247889082935050268) (lf 103916265447573) (lf 103916265447573)) (node (lf 14430134419) (lf 16846340214) (lf 14430134419) (lf 14430134419)) (node (lf 16443662547) (lf 135249997512726) (lf 16443662547) (lf 16443662547))) (node (node (lf 48929945329673) (lf 963877535526600768) (lf 48929945329673) (lf 48929945329673)) (node (lf 516139) (lf 8264925065921484406828) (lf 516139) (lf 516139)) (node (lf 123159866687640) (lf 1130538760896692312) (lf 123159866687640) (lf 123159866687640)) (node (lf 3260675) (lf 118760409858116) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1204357) (lf 3195157) (lf 2097232) (lf 1204357)) (node (lf 972878684850667656) (lf 14362632278) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 4362575925) (lf 109962706092076) (lf 4362575925) (lf 4362575925)) (node (lf 2056415) (lf 8559955857719852957704) (lf 2056415) (lf 2056415))) (node (node (lf 9740205143287027277830) (lf 3227975) (lf 1098969576328790054) (lf 9740205143287027277830)) (node (lf 11208532105) (lf 8855301925681393827856) (lf 11208532105) (lf 11208532105)) (node (lf 12027664485213765386246) (lf 8855401025763917086774) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7315726437) (lf 91268860657676) (lf 7315726437) (lf 7315726437))) (node (node (lf 25840603750411) (lf 3383707) (lf 1153055658313941062) (lf 25840603750411)) (node (lf 16174669997) (lf 7527172385566955733016) (lf 16174669997) (lf 16174669997)) (node (lf 59928551661581) (lf 1130512368053829652) (lf 59928551661581) (lf 59928551661581)) (node (lf 130307900154029) (lf 107762072190996) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 810731505810817156) (lf 878307491057238046) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 65425170161703) (lf 123155772080156) (lf 65425170161703) (lf 65425170161703)) (node (lf 103367511432038939215151126) (lf 1130522264866586662) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986896983) (lf 9002893895968383074326) (lf 7986896983) (lf 7986896983)))) (node (node (node (lf 2483101701) (lf 3440927) (lf 135256305746036) (lf 2483101701)) (node (lf 103914386137229) (lf 7379382255796850196496) (lf 103914386137229) (lf 103914386137229)) (node (lf 532543) (lf 7527136368864564609070) (lf 532543) (lf 532543)) (node (lf 14832738461) (lf 127552476479496) (lf 14832738461) (lf 14832738461))) (node (node (lf 1006739467) (lf 3490133) (lf 1098979471933440056) (lf 1006739467)) (node (lf 1400875) (lf 7084252369413516525592) (lf 1400875) (lf 1400875)) (node (lf 44535120453641) (lf 8855355999663247949896) (lf 44535120453641) (lf 44535120453641)) (node (lf 16443547845) (lf 8560027917512914272268) (lf 16443547845) (lf 16443547845))) (node (node (lf 11745222791) (lf 1080971122617221136) (lf 9003056061838852423768) (lf 11745222791)) (node (lf 16174817425) (lf 7084261378811794538524) (lf 16174817425) (lf 16174817425)) (node (lf 1062970472097464460) (lf 1130538756467507222) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 13503521126143666995246) (lf 7305739396888977145876) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 100615582834835) (lf 11543273516) (lf 100615582834835) (lf 100615582834835)) (node (lf 9076653868811560468630) (lf 7527082316872943042590) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076798002144061571222) (lf 891820488761327684) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7852597337) (lf 11006509092) (lf 7852597337) (lf 7852597337)))) (node (node (node (lf 13221666949) (lf 3457325) (lf 8781478931584518651940) (lf 13221666949)) (node (lf 999903581552459918) (lf 6641539514444890226704) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1441187619047702584) (lf 7084369478396991160372) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 12986944728738600517712) (lf 9002893888271801679880) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 42333143965709) (lf 3490145) (lf 8707755023276515573828) (lf 42333143965709)) (node (lf 11068532865973856059404) (lf 6641602569237720039448) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 99135754527527676485861384) (lf 1130481580922486792) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15638257831) (lf 9076473702282449567758) (lf 15638257831) (lf 15638257831))) (node (node (lf 79724123619464) (lf 963877532842246168) (lf 79724123619464) (lf 79724123619464)) (node (lf 31339638579237) (lf 7379481341585722294300) (lf 31339638579237) (lf 31339638579237)) (node (lf 53331750395921) (lf 14496784472) (lf 53331750395921) (lf 53331750395921)) (node (lf 141303419363565) (lf 9002983966861419020308) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 7895918115861830975622) (lf 12080144436) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 106115288719513) (lf 8265042151815214858270) (lf 106115288719513) (lf 106115288719513)) (node (lf 6510288921) (lf 1130537660177088582) (lf 6510288921) (lf 6510288921)) (node (lf 141303419248833) (lf 107764488110136) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 13355786375) (lf 3522875) (lf 9002983975657512042532) (lf 13355786375)) (node (lf 10773348927598900822020) (lf 8855220860888101011472) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1728707) (lf 8855401024664405458996) (lf 1728707) (lf 1728707)) (node (lf 1892581) (lf 8560262102494514708488) (lf 1892581) (lf 1892581))) (node (node (lf 112710479126669) (lf 3375473) (lf 1153051260133146692) (lf 112710479126669)) (node (lf 11142328842320922066958) (lf 7896017195049270280216) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 1663051) (lf 1130538755527983112) (lf 1663051) (lf 1663051)) (node (lf 15638241481) (lf 7305649321597894688782) (lf 15638241481) (lf 15638241481))) (node (node (lf 29139004497941) (lf 918823944650850332) (lf 29139004497941) (lf 29139004497941)) (node (lf 134702322458773) (lf 7527091322972686172188) (lf 134702322458773) (lf 134702322458773)) (node (lf 5973254165) (lf 1130494776941264932) (lf 5973254165) (lf 5973254165)) (node (lf 2007157) (lf 7231862349700968775702) (lf 2007157) (lf 2007157))) (node (node (lf 10330573028832560988168) (lf 12885450816) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1564861) (lf 7527082324569524437036) (lf 1564861) (lf 1564861)) (node (lf 778333) (lf 140753058881640) (lf 778333) (lf 778333)) (node (lf 3482023) (lf 135253084520516) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1204359) (lf 3375385) (lf 135254426697816) (lf 1204359)) (node (lf 221203) (lf 15033172035) (lf 221203) (lf 221203)) (node (lf 4094074909) (lf 8855446056262632734764) (lf 4094074909) (lf 4094074909)) (node (lf 2056395) (lf 7231799291609604079624) (lf 2056395) (lf 2056395))) (node (node (lf 110511187370119) (lf 3375433) (lf 9076770953051996094502) (lf 110511187370119)) (node (lf 12416508041) (lf 8265042144118633463824) (lf 12416508041) (lf 12416508041)) (node (lf 14430052551) (lf 131953610063926) (lf 14430052551) (lf 14430052551)) (node (lf 7315693637) (lf 9395896332) (lf 7315693637) (lf 7315693637))) (node (node (lf 87420906365067) (lf 3506559) (lf 1098997064119550032) (lf 87420906365067)) (node (lf 12953444497) (lf 7896125281440327368728) (lf 12953444497) (lf 12953444497)) (node (lf 100344827939109294114947084) (lf 1044920335634071572) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1080994218402152652) (lf 127553281785876) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 17044108140563) (lf 963857187447791646) (lf 17044108140563) (lf 17044108140563)) (node (lf 93696104730989123407855638) (lf 7379472335485979164702) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804250415315) (lf 1130538757541249062) (lf 135804250415315) (lf 135804250415315)) (node (lf 135805928259798) (lf 1044917583902015510) (lf 135805928259798) (lf 135805928259798)))) (node (node (node (lf 4630618117) (lf 3178789) (lf 7231871364596804927524) (lf 4630618117)) (node (lf 990895282651873420) (lf 5829873768000938803216) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4228243487) (lf 105564793733166) (lf 4228243487) (lf 4228243487)) (node (lf 6510338079) (lf 17180983304) (lf 6510338079) (lf 6510338079))) (node (node (lf 13624254603) (lf 3424599) (lf 9002983986652628320312) (lf 13624254603)) (node (lf 11611234443) (lf 85772107743256) (lf 11611234443) (lf 11611234443)) (node (lf 48933703852101) (lf 117661166649416) (lf 48933703852101) (lf 48933703852101)) (node (lf 7449944167) (lf 7969876222341210996748) (lf 7449944167) (lf 7449944167))) (node (node (lf 9346855575561) (lf 13087408144) (lf 9076897081329353392216) (lf 9346855575561)) (node (lf 3557187603) (lf 86871887822876) (lf 3557187603) (lf 3557187603)) (node (lf 14966907023) (lf 12348489755) (lf 14966907023) (lf 14966907023)) (node (lf 16040911023) (lf 7305793440084505690132) (lf 16040911023) (lf 16040911023))) (node (node (lf 118208171548823) (lf 918841538044854318) (lf 118208171548823) (lf 118208171548823)) (node (lf 3825655861) (lf 98966650126366) (lf 3825655861) (lf 3825655861)) (node (lf 1777753) (lf 1044942876092203076) (lf 1777753) (lf 1777753)) (node (lf 1693418338862825560) (lf 134151425392676) (lf 1693418338862825560) (lf 1693418338862825560)))) (node (node (node (lf 1543577607) (lf 3195187) (lf 7969876235535350530084) (lf 1543577607)) (node (lf 352291) (lf 8855148803294062952464) (lf 352291) (lf 352291)) (node (lf 12953575609) (lf 8855256909476329340980) (lf 12953575609) (lf 12953575609)) (node (lf 1585320401323098192) (lf 7969885227341442498568) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 42334217674757) (lf 3195235) (lf 972885277557784644) (lf 42334217674757)) (node (lf 15906218149) (lf 7895981166252251250712) (lf 15906218149) (lf 15906218149)) (node (lf 128107668906183) (lf 1130493675550572552) (lf 128107668906183) (lf 128107668906183)) (node (lf 16577781959) (lf 107761669537806) (lf 16577781959) (lf 16577781959))) (node (node (lf 3422740499) (lf 13087473688) (lf 3422740499) (lf 3422740499)) (node (lf 64325255864341) (lf 8855220867485170778140) (lf 64325255864341) (lf 64325255864341)) (node (lf 62127843385361) (lf 15838961772) (lf 62127843385361) (lf 62127843385361)) (node (lf 17248952559) (lf 1153055654958497812) (lf 17248952559) (lf 17248952559))) (node (node (lf 7896026205551422750854) (lf 963870381587324982) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12416622745) (lf 112160789856286) (lf 12416622745) (lf 12416622745)) (node (lf 6510288969) (lf 138003205521488) (lf 6510288969) (lf 6510288969)) (node (lf 141303352131776) (lf 127555697705016) (lf 141303352131776) (lf 141303352131776)))) (node (node (node (lf 11208417415) (lf 3440961) (lf 9076843009546522525732) (lf 11208417415)) (node (lf 99517413499013) (lf 7527082309176361648144) (lf 99517413499013) (lf 99517413499013)) (node (lf 125907840344261) (lf 131953475846196) (lf 125907840344261) (lf 125907840344261)) (node (lf 1876131) (lf 9003056017858387312648) (lf 1876131) (lf 1876131))) (node (node (lf 112711552966797) (lf 3539313) (lf 1044943972181082182) (lf 112711552966797)) (node (lf 12819226791) (lf 7084369463003828371480) (lf 12819226791) (lf 12819226791)) (node (lf 1679563) (lf 1130494775330652172) (lf 1679563) (lf 1679563)) (node (lf 7449960523) (lf 6789149494732342476814) (lf 7449960523) (lf 7449960523))) (node (node (lf 1946329093) (lf 963877533110681628) (lf 1946329093) (lf 1946329093)) (node (lf 9002839869819446395028) (lf 7527136358968959959068) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12544200349672228290580) (lf 1130512369127571492) (lf 12544200349672228290580) (lf 12544200349672228290580)) (node (lf 16443654372) (lf 8781388851895389683734) (lf 16443654372) (lf 16443654372))) (node (node (lf 119307280507029) (lf 963880277192015939) (lf 119307280507029) (lf 119307280507029)) (node (lf 2056381) (lf 98967589650476) (lf 2056381) (lf 2056381)) (node (lf 778323) (lf 1130538762775740532) (lf 778323) (lf 778323)) (node (lf 3211529) (lf 127556637229126) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1335435) (lf 3375389) (lf 135255500439656) (lf 1335435)) (node (lf 1269907) (lf 16107724912) (lf 1269907) (lf 1269907)) (node (lf 12953559197) (lf 7896017207143898185774) (lf 12953559197) (lf 12953559197)) (node (lf 794717) (lf 1153003977105915912) (lf 794717) (lf 794717))) (node (node (lf 10268778629) (lf 3375437) (lf 8707746009480191049784) (lf 10268778629)) (node (lf 1908901) (lf 112159850332176) (lf 1908901) (lf 1908901)) (node (lf 8486466154191170060422) (lf 109964048269376) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 6778560549) (lf 134149814779916) (lf 6778560549) (lf 6778560549))) (node (node (lf 96217938927759) (lf 878285499884830736) (lf 1099005860212703312) (lf 96217938927759)) (node (lf 1417361) (lf 8855401009271242670104) (lf 1417361) (lf 1417361)) (node (lf 130305886871693) (lf 1130494776001740822) (lf 130305886871693) (lf 130305886871693)) (node (lf 1067481769849749676) (lf 135249863294996) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 47832447000599) (lf 10603749406) (lf 47832447000599) (lf 47832447000599)) (node (lf 135801968418983) (lf 94568603549726) (lf 135801968418983) (lf 135801968418983)) (node (lf 135804250415303) (lf 1130522266074546232) (lf 135804250415303) (lf 135804250415303)) (node (lf 135805122822326) (lf 8707908120375079010326) (lf 135805122822326) (lf 135805122822326)))) (node (node (node (lf 9463472261) (lf 3162407) (lf 8781397866791225835556) (lf 9463472261)) (node (lf 10551960965571011592206) (lf 6715317483540607893520) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12953575599) (lf 7896125293534955274286) (lf 12953575599) (lf 12953575599)) (node (lf 15101321431) (lf 828737103596027912) (lf 15101321431) (lf 15101321431))) (node (node (lf 7453250302387237781643) (lf 3440987) (lf 1153049060304551992) (lf 7453250302387237781643)) (node (lf 8633859947400709554314) (lf 7084261376612771282968) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 48933166948361) (lf 117661435084876) (lf 48933166948361) (lf 48933166948361)) (node (lf 7449927751) (lf 891789697402585100) (lf 7449927751) (lf 7449927751))) (node (node (lf 1224988445433233416) (lf 878288798956634136) (lf 1153051262549065832) (lf 1224988445433233416)) (node (lf 92487031301390908245950482) (lf 7084324429206577840156) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 130855441318030) (lf 13154607172) (lf 130855441318030) (lf 130855441318030)) (node (lf 62129856946257) (lf 891794095449096212) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 100615985488019) (lf 13087653934) (lf 100615985488019) (lf 100615985488019)) (node (lf 35737953542169) (lf 7379562407478526738462) (lf 35737953542169) (lf 35737953542169)) (node (lf 5973401625) (lf 1130538759554515012) (lf 5973401625) (lf 5973401625)) (node (lf 2056435) (lf 108862791794726) (lf 2056435) (lf 2056435)))) (node (node (node (lf 2617368583) (lf 3359031) (lf 8560181053094384680996) (lf 2617368583)) (node (lf 1400995) (lf 7084324422609508073488) (lf 1400995) (lf 1400995)) (node (lf 1153027620231151800) (lf 7896071253637961613364) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 123709958095064) (lf 9076689871766028861448) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 112709673787531) (lf 3211625) (lf 1107993268392165444) (lf 112709673787531)) (node (lf 130303739076749) (lf 7379481339386699038744) (lf 130303739076749) (lf 130303739076749)) (node (lf 119310502109321) (lf 1130512367248523272) (lf 119310502109321) (lf 119310502109321)) (node (lf 1908841) (lf 129751902421006) (lf 1908841) (lf 1908841))) (node (node (lf 12013723795) (lf 783715955829489692) (lf 12013723795) (lf 12013723795)) (node (lf 101716973740181) (lf 7379508363183486566428) (lf 101716973740181) (lf 101716973740181)) (node (lf 101553901350691461164236816) (lf 16375832692) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 17248952553) (lf 10066984982) (lf 17248952553) (lf 17248952553))) (node (node (lf 48929945346069) (lf 900827140743299136) (lf 48929945346069) (lf 48929945346069)) (node (lf 499763) (lf 131951999451166) (lf 499763) (lf 499763)) (node (lf 123709622509721) (lf 138005219033168) (lf 123709622509721) (lf 123709622509721)) (node (lf 3187075) (lf 135252279214136) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13745036271623) (lf 3547567) (lf 1153055656032239652) (lf 13745036271623)) (node (lf 10847144912193109418018) (lf 7084369458605781860368) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 918844288368394372) (lf 8265006136212335362102) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1892515) (lf 1153056753664835592) (lf 1892515) (lf 1892515))) (node (node (lf 7527046286980976582794) (lf 3424633) (lf 1107994367903793222) (lf 7527046286980976582794)) (node (lf 16040452239) (lf 8855256894083166552088) (lf 16040452239) (lf 16040452239)) (node (lf 1663115) (lf 1130538755796418572) (lf 1663115) (lf 1663115)) (node (lf 16040943787) (lf 9002983963562884136974) (lf 16040943787) (lf 16040943787))) (node (node (lf 99516071190675) (lf 10469531676) (lf 99516071190675) (lf 99516071190675)) (node (lf 31339772796967) (lf 105563585773596) (lf 31339772796967) (lf 31339772796967)) (node (lf 1761367) (lf 1130531060825522212) (lf 1761367) (lf 1761367)) (node (lf 134706416615604) (lf 7305658333195195957270) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 101715094446217) (lf 13423370312) (lf 101715094446217) (lf 101715094446217)) (node (lf 2056383) (lf 8264961094718503436332) (lf 2056383) (lf 2056383)) (node (lf 12765570287955020955674) (lf 7305541231908302716936) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3211535) (lf 135253218738246) (lf 3211535) (lf 3211535)))))))
set_option maxRecDepth 524288 in
private def p35402 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4a164628846a507183429447df8fbe2202940c6d1234a49fe3408738a4fb0b7429280fc8b3b167493dc5990c3523b642486f50e7a21c4476872ea4f3481446e52778e3216ce34087768b6316c430585b2a4eb17b424b85e6a4e71abc908517b88d245ea001c0570356000c04652638722498a938c6c30b12124a937c08d0ff323143fc43ad8dae01bc24f43ab87560fe41d6526d807e051c3cf51fb84a647ea931c25524c549ae0e981d1001e0484056480191f22002934c5a1093d499e007800b0399499600581cea4c71aec0318282902b09540a981dd07060a0c0d5884506f723a440a437786f60fc41bb52618c8a125c2d5525f8c82198292ecc6324b7103c2088bf683ab075478681e71fa907560f281eb1e2907460ea801703a149668188fbb06b23c8292bce071c660d647105255885a18dc8fb478189ee14f23bdc7810ce61dea390c01d01c6460a38ec7210ce21c72427c8f5109d494e15882f0a4a31acc13c524f816603e21fac7650ef1093e1fa83ef0c86093a926c127004d0a2622284470511492e23486b304f2060401380e30909492622183a4a48f05640e752458cde19c439c5173a2e60bc2472c87111c9445e35591aea15f1f7c46e50a9a152447c88987b3215509b61298035058e09b2854d0af222e1ec485450af8f6a1ebc857524382b2063a920c0b3026548fe322861a8f3f02cc07e479b8f3619ec3cf5195843a465430d523d8db20a2291dc62b23f948de3009236a473190432f92378c0a14ea332c4690c561212126c6490499198e33286010cc521be48c83ed10fe21ba91ac3972467244c431c90110c5471622391c4846f086c11b52318c86197a917c0b301f50ade12f82b7004d485e02d9216a45b0e14141488b8fea1f7e3ef888b092144de00c868aa18b1b1c248c463092111f6234847c85fb0bf439c50b9a18a1ec43d790b8a18b43143da9136a457118c0338492a4530d0420550b58f4e1e9485a5227809e062a912c283244720fc3fa522182c216642b5521f8c8214f290ec77514f920e641c921b92121fda90cc83f11b9485e23184910116485644589070fe92436486890f114d484e26384ad19bd34666d383531a3122ae48088aaa42311a426f80450905483e34587bf0ed6186a906c6a90e9e1c643e987770cf60c2c39c47698ed21dda905c3bd078a31e2904c42b0899481e464865091ff1ee43f6c7ed11fd11d62308474891b118c2465205920e222a901c25304d9480603580ac8ecf1efc3b351ff88c21a4c25c8474a3fb190432f47678ece186a8fdc3530d2a00e4137410382b2062a07fc0ff001a040a8fcc54f028145f6222917ca3ef47bc32851f5842a10cc0cd8240a3e71e243e251f18ca647be22891ed919e234443d4519843a093228ac5150be614628f5c61f0b9619328f4c58f032746e4417418d831a003c0c947e3809e11fa3f0c0090fc61f828f3c65323cb1f2c8f0d163118d206e480881a9ebb1a9423e42f980ae016402d805500a6478476c8f5d1f7e0be414a8ff723ca1b647ff87ab05223f428f2c2951fee097414882891fa20e8c3d58ffea3c71a5413651e1827a015c7af813d00b201540298edb1f820be414a91c3052240141d18fd30f5640328efc59f093d0c0605c8301026544861a4840aa2330d041d350b1a23242a485587a92161446688c91130f5a448288cc7b50f5644628eec6ab0a4211f2407c909101d476e3598051090147664848838a3af1d943ce51d5869a0f6a41ec59f0f391fae3f5883c817f088405f42f785ee0bd420551d38c56474627b852a8fe720d432987f311a5472e00e81d69057472c41551cf84ba0a220afc15f039947360ac81cca2b318b48ac51cb921e231a8e4c6810ef1471e29c8ff2a38b192410e8131049d46de10d91b6a387097436d8288a36b086c8da51c18eca1dda8dfc62b0a5546f648488829167243c45951bb90162322426c90b109922e646888b8a3731fb445b51b78c5e46d620f8236910f221c462883aa2b718bc8ad51b390ba240441151b19106242446f4c2d885e10e461651af8df61c62479c8f30e8d46b636586f2a35719bc3cc51a9a3521ebc3d88fd4a3533f5c3d99010a34f3f7480a87b520394696368879891e7243448788ee8fdf1fbc47951a3875e100418351a181e608da8cfc25f04c2102a8cec4fb0c35466e3d287a3202146663f788090281208643a880b921620823f8c87b02821fc440551978822303a8cac1610499464e43a885b9216216a8c8c46d08de186a8c7c5bd0ac615e28c6c5630b1d462e07a827705c1461e1a09186a313104c5c15187856a108420551858846061411a5183846e08cc211818ea3030cd41cb517f87a2083a8bec21d036a09328bdc6af090545e641b883f920e20fa8bbd15d08a545d648c844d10fb1fcc43e48d58fbe235433651738f962454429c8f510a521464878850a2e30564013516f843a093a8b6c275055945ae10a842d08a2090c8b4c87322cf243c4155165922e20ce4688832a2c7243c486516187e20e9a8afc45122bb24344878872a2b7086c07b9159884a08da8abc42b22ab104c1098451019a21ec11591538fe2209a22ac8211216201211ac21b0469114e22a83dd08a545461098623082608a28a7c2150c6e10b412046578156084232ac6570bde19528a6c3b90852114a27ec4fd0a75) (ReplayFast.packedGroup 6 0x4a9401f92ff1f5d4b7e03581f912124a94022800f1f5e46a40fd81cf03a6111496f916ea6331f7444041f983f223e603592a5001e46820fcc1f91f5e4a940078045007e23e497fc1fb01364bfc983ced102723a3297fca9512022a5c2dc8fb083f34a94007806b23424ae40fc81fb25ef4bdc98348f980d6416497f92b9121646840fc81fb11f2412298bd1b126214bfe97f905f0972415282cc4c3096e416298ac6410bd54c4e27f8540a6231a4c374530f8da6127a986c49f0cde4a9a952d2a5054a3ea2985cfb31f621ea47dc53099f66130c7d85307a0924c1682987a920954c0e942928ea603142c8ff52ff895a128c82c52fd8ade3eaa952c2a9254947ce8f990c4a54b4a9403592f703f602b497e806b0526053476891a11f5a3e9c746806102a205642318255218a02bc784888d00661f8297ed2b925f73ecc3d58fb8a5f31eb43da9076a5ef3ec43da8fb2a5eb05648d052a5a54a07ec2f452e18c16184429e52a5a54a3eba957cfb109563eb2952c2a90526243c95c88f909863eca945c0db004d49c632c861aa4d7190c8b7524b8c5a108c11b520d8c5a08ca487c90f20ba12b483451f3912a212414051e3a3fa190497451a9a35241742519056a35312dc2559054a34f19043c048f99de241a481d907100be23e404851a1839e074c8c1c445216b19248b748f98d76017c423889311f241742568490921f130c255905e92171b6c24f49098d9a127a483c10f0fc124068fe864125c123e695c87ab20e123d6368928a8ecf46443b348e980e249aa46dc25b2495236610d918291a31b4495243a18d7e0e82467c6fb241923168d491a69187019c93848c180ce4aba45fc7a3216922f612991e2917718e48f94229842608a211ec2150479090e10a824290ff18bc8d0426b84a609aa138c25304e109a6129826884df094c137422b842608aa116c213045908961098224844f084c1134245842a0912120c215048108fe10a823e84fb095413e449388c6124a140c255050109fe12a827e892b118c24a483590fe20d2414c87f1051203643f880c90d3234443448af91a2233a438c8d1115d2076468881c8ff721c43fd44f5918a13d23f4c8c50fd1224e4628892816323d405848a391ea228a44dc8f51135202647a88089133240444c485d92022172433c90b10cd1ff648587fc9143242c450486b921e21aa42fc90f10bd1f9e47487e6914b23e4452433f92120cfa3eec9070fb919b646d866c913b236433645ff918617fa436c8bf0bfd21ae45d85fe90d323042ff4867917a17fa27ac89d09e90fb643683ec90b321a41f6485790d60fb23fec86707d90cfe42b833e8fcf216419f40b18ffa02c2004c7e700111f963f280088fbb1f7400447e98fd2002293bc6a924ed4bce3408718a5e318b4918528f80ce4a3a1d6c46b07590a2612e8288a4a3096c928426d8d3209b2910c46f2441431603390c48fc711a43f151dd88d247727aec4691eb90c060398300a2b3086c8ac4165843e059215fc25f057d08c610d82308467086c1194239843608e213cc25b04f111fe234847e890b11a4242449f88d6127a1a5c261069515ae237856a849708741254251843a0942124c21d049112062348480a5731b5c95c51c380f6470a8edc46923b54bbe03080671dd14bb620083fb074d4bae0d68026a5d318142a052e7803a03e2972c4d908d6167c1d652e38c024b86302853ca5371aac94d52df8c8617aa8c3c443230d209e41383ed11a221b296ec34d031d21264388848a5b71d7417052d989ee14ba96bc6d10f2d486690c86e8a5ab1ae485751e78c6a479a969d2790dd14b4630885b4a59f19142d752cd8c924b2e27b853a8e4318bc39052c9919222a648588a8a58f208422547678ece186c0b0856aa58b057430d52a5a4fe1e5a141c25505054a2612a86bb25490e8612a83a105d24a22445c6b9111548f609b808a874701dc12e83a324794b0e35491c0a5831ae424846698cd21ba295fc02d03ce0232094c129004d4af62c588b78bfe22dc48088be91cb1fec47286e88a8718ac2a152bb82a6077c0d544d780f2135a29bc5370c354ae623580790b52127a40ac0631029150e27b861a8a7f14fc306854291cf23e4473528d8d4a4a32241c4690096120a432c90f10ca0fb294ac6cd25294ade2108378a56b190432e52b38eca1e5a958c6a10df61d3438d448f88c6123a957c383251d4ab610092ab808202b2943c067250e4a3a951c06725454aa60338091250f4a1c42452a788d2120a94bc6110c1a16aa441c8831212019c94b4811920e2042952c38305054a6e234804b25350d7e1b3835f08154a8e16c928501214a8627b854081230954048529f8afe1e6a126c24d248149a60a981aa89af1b3423584d724d14a7633e867f004d49c6231839124e24a3c942d28511254a6e2928480a533148c28e861aa52b1a9494a51df88d61b2c26b91de87431afc248439f873e0e8420548d79212235c3365297911a4312916c25500b20246362922c811f023c0008090a52b134c379528d88d24a32949c5b30e2d486e90d8882a5230954362839105054a36027928ca51f09543638282a51b1374241522584aa07841c19225011d4a2e363825508c646943cd86810afe1ce424982e32513224c9428280a50f21c444a90c485b3118c361858109250b4e16c82d30815)) (q (ReplayFast.packedGroup 6 0x5460a8853e87434b8c95a41519f721f947db410980c64a2201bc2a9029a12841528037021240f4825932b20be136483492f90f661b5c9599074821300dc152814d094205447748eeb07064a1c0848eee82a300dc152814d1f5e0e8481a86690d7240e426c81508cd30a9481a8669206e1a4c02e84a10f6a1eac3d8903b2086410426c876520724b5c81f86fd89221d04969466989be05421d0c2a509420e8433486fd208e230c943905306fa1e6a37ec4d920924be43d786d725664142334c6bb00ba12849448383108e20fc44988dd218a1ed433484d920aa4c443d5874120ce1ec47bb90628cd31f7c82b43a180ba0a9425084d509be19a4823904911860e849439053209e0df436887af23ae4142334c05d2512211c44990c50f6a417201bc2a5029a12847d780371dd23bcc77586bb02123bbc97787ab250e0df48578eed0e821ec448e456fa40a4312084c4d9266100de152814d09423ebc01b8f751ed63db402f86bb0ade3dc486292870cd248141be92a511ba042447a8f6e8213137c084456f9eea0a947b684d902131ed47b94037854a053404c80ab0152028c2508037021215bc4428d7f1afa417c81e904b00c243141d08c3b250e2254839837d070a21240e981d120ee0a0400e81610da21bf2442cfaf110a40e481a903700c21ae4248920511ba4c443a087ab0f6240fc82187e5208122167d78c3b110a411c82290c50d264a1c446920506fa46f446e81d3262200740ac87431e4a413401d82dd1af1221602f8faf110a0a0c140809106fa0ba44734d7988ea140407e48e78f62239c862920511ba2474988879b20b524767d787430f36420483d9079119e41f2473c79b20cd2216423883f11262374862905526221eac3a190670f62418496190648adf042401b82a5029a026405580a90146128426f856f1afe35f482f903d209641a403092a3218a0e8461d928720ee2254839837d0da221240e981d1050200740b086fd85c64b8c32487810c3603f437e83210e7115be1528099015602a405184a11f5e15bc82390350d724314943920506fa23740e9801d24fa1574826456f89be054426f8099015602a405184a11f5e30ec3da905d218a4a1c902837d11ba074c00e927d20d6157634787430dd1042601b82a5029a026405580a90146128426c84d502124bd482490450ade3c92084cfaf02123ecc7d3805f0f6a415c1de87de82133ebc0848fb28a4f18ac2944109821205463da903a8213095402f86bb0f6a415c23086930fbe0df40e981d1003a05440ac81610c923c9c01d88e708ea2204442883f0fba229429381090501149e6bd8d79146213dc30d85270aba1d0c83548e78a02142407e82dd20d51f7e3d590710d760a0c3d8883f20de23743b2931125ae1d048364037854a053404c80ab09423ebc4738eaf1d4e3ab448e803720721f7c81b403784aa3a1401b846120a924767558ea51d52018435c90c507424a1c9028eb10f560df446e8eb311eb4c4439d88f4806f02bc02f8c3b1d0a415401b891c9d5b12840558eaf09be1ed47564ea7a08e40d47428ea69d5b417481d8e851d593abe82f903d1d5e3a1602f80af02724314943888f06fa20040e8823b0225239e152814d013202ac0548faf09b21354473491da352220441f87dd050605441be81d291cf239c97a8f091f52246e0f48fb091cf4c1c8d0891b123a05440ac8fab11ce3c8c7428f2900be02bc01b931891cf3eac48d891d00764bf481d8ead20d2017c4734eed8dd24c4434887b51dda3bd49398ef0829b0a4c0a651a9806e4c027bbd0650fcb1d9496b414d855205320fcc19f092505363f2814d03f20a9499148e7815e4c623f2c2a5075a4bea334cf751ed63ddc02f82e90e820a04421883f11ce2374334872e822b1f9408a4f59808a243e3528480829b05342f4890e996718343304c3b8d761b1c82f4a958cde4842487cfaf255e01bc4849308829b05348d4890f03f20a4c10293229503107c11a414d9da246a44878a8103f205347d7853f12024b7c54a932d021a3d6461d8cb30e6a156465a53318f6a3bc2997c44504914cb67ac8bcca6570e0c94351a980de0eb448491a9040a4bee97d8fa8a653150427b9327816e03ea985c34302c946a60378909075a4c2a487cfaf121e46a2990c7530de54c1636592b2921f243c9828a81007e11fc3c086410bc9243e9828a81007e3ebc98d890ea60b2a0401f9304a0b318bc1194f7b9e1215cc7db4a819d1a3ebc9909059260e07e410291a915023eac2858f7aa6334c649804f7b9f5e4c1c97191d1014a2a4a540c06f075a242448583ab1ef63ea45408fa6a35346a47d684a31f5546a603789091f5612e47d947e590021f9282cc2a920b11f7e35c8061006e1f7c98050599f5e4c1c8d4932120b207e40528a94a5ef229444251a9a6420eb48d44a81870602945404f7b9eea3db43d58f7aa35346a40ff92f6a3533ec497e8f08a0b346a4037890920b2415c25c9068a64b190c1254a95952a3d667d68fb10b063d62990d30d26414c8e7d38fa926460e0c7ac5323a50e3eb2990c04525c64a9c23f86ab25b14c7e7d987b51f514c36022930580de4c3297cd2f926094c760378908a6371a9495352ff89f602fa6bacd751aee186a8d1c44323454b7e324824aa54b0e0c1c28f7a91f3142c23a41f991f24b7c03581f91212) (q (ReplayFast.packedGroup 6 0x160e0f1858320e94fd636388149b5f12b425c8daea7e711ac29d4db7894636da9f8ca931486036453052dd8c7a4b7213cc04d04f10dbe1b78190a7df087c10d818aa7db016c9f5c1eb01194a7610f822125394fa633c871ea7cf4a3c423889309294f9610f83fd080608740e781d703fa0e9a9f1c50f098211d29f0c4752436022a9efc637276949a60ed9268a7bb10b422753db8d72485a9ecc0d904551c3638687110d154f5e31192b4a7ab07040e3802684f30dbc13c53d388d211b429453d18c6a4d348f08650a79f111432381c90a311df633d866f0ef94f3622281b504914f2e32381b704954f2632381b70a314f1e22281c504914f1631193b0a787188c9d891bb0ca14f0631193b12376194a9dfc82b0ca94ef632a81412777203446953b981e608e29dbc6110c1a16ba9dac24305a320ac32842cd85a20f8416653b3a2c6459c21d938704861c8c0828544a5a319149688544a7631064066822aa75f047424e853ea75b410429e53ab8ac616fc2bc4245887609129d4c41126d109e635882788a0717f42818576a74f191424e8544a707108c9c1490d8c7610ec2b186250eea24329d2c3c1077631429d1c7c9254a0f0498e53a18f124d729cfc62d23094e763c58c78a73711349ccd15d0f914e5e0778232a72b0a4418353938ace05929c8c43705624e36086872927194e3e24e8780a71b0bc44298915270d4e2e20d83d508bd4e263949387887618f43e5538589fe02fa9c1c18504614e062a688f2a3931aa48e4871aa4ff19ec93f537f8c5a47f29bec2b10cd54dee3b5856aa6f3106c22f53778f724a943e44245a2ca091242ac83310a94dd6316925ea6e71ca43e353718b6e08429b7c41f08bd4db630f85cd0c994dae07791b6a6d30ac4167536789ee14a29b2c44d26c70f941ad53618e6a048c2a0535f832a4d762b185bd0b1d4d6e31f8660a67f13fc99f5359850e49229abc7e90cd94d563bd9138a65718e499553538f124d4621787c8a69f23ec3dd52fda2e2163a478c8f30e8e17e497e88f0a69b18d491e534b8ac624362de87890af224343e453498c56197a06ec0e901b94d1e09191e2a68b0d049a1c27306e14d0639487ca81bb0374013533f823202fa99ec34106e94cee3e98662a673140c2ba53378d564a9a99ac63d24794cce3168234a15f10948575331a2c61f2a996c8291161241643e8904a6571e243e450af8c5a42ba991c3d9012a083a990c18506e94c7e1398372a63b1dd43dc53198f16321298bc16706ed4c262ef91fca60f1ca447953018c5a4bea479c8f30f954bf64508516a5f71f3c92f52f98c8645f25d1c43908762e8a8ebc44723ad4bbe2e08654a5bb10ec3e492d3a2ca090a961d1630f914ad60b78228a55f1ee4952c7ed12254a264348916a4f318b4540526d8f2a1f2291ec4350f161f228ffc33510c946d68da8512a3f3105431280d902f208b28ebc11f24d546d64518824a2e322e448b50af81da08da840c80b103141f60ca8783075141ee31691b4a0f318b411b5077887a0f3c22f4f7f81a2043412191f91c7320244184e159efe38e403380651c2938e67bf8e3900c638627bfc05700b2016c7bf507580b212cc363808d242a124a839c1f3248d41c626d931ca0df011c0c7506d8c061d9a835c07122e1419e3638280860b01cc18250658d2a00bc3fb87f523b220fc45e826f1d4a10541588906a0c7023417c808e920f1aec02c8ea505060cd4218885785e2214c42b48838aa2220a408c4dd254d19ae432884b059d069e3fa8811107e1fdc12a8f250706054c335827d120e069a441c88308e93a9e34f8ea6a0c3191c8b7505f809611fa82ec4d1254d416e268847ea0ab1acc0288484a0a7158c2ff504f90ea113a826c2bf08151bfe37f82bea09700c404650498056015491e50478b421344485504580561adc09e874111cb239404550438d66014495350418b36165430d503f85d23a9246dc8db01f140f60ed808c8dfb1adc37e503b809e45ea81cc4d3254d14de29a85369eef0d547bb50378d461bca81ac69f08e93dde34e826e91f31a7c47c4f758d7e00ac09e92169ee70d041d44f7182b214627b7c6c100b204ec174808b24460a027b6c1fb24013dae23a91b10dd13c9e01d835304dd3c960318383050521b6455886c9e470d0422183a89deb18042d74ef383620592778c60b0cbd3bbe36493209ddb49e42494eeb808a11fa774c64525413ace8ec83b704dd3ac68ec826e9d5f192428c4ead830a3aae211862f04693aa601e86950dd2237c8de91d908ea480c28082c124d93a9e01e92dd04dd3a9635d828086a31fdc3fa91d9107e09bc9018281050610541a882b108621ff443083969d0b192c3ec453180b24afa296c52d0c0a14c2182c3050daa473a6bfc027037e04ca6bcd3172351247622283a8834f054c0ee81a691cf194443388c8857b0d041b84151857a1a2a0a6c60b0c22150201bc037052e239c2438037029a3ea448e84e31f621ecc3d68150923b3ea47d987ab0f623ee46bf8fb691cf00dc0a6891d1af2239c14b90470f561ec483390651aff1b649594d7d8dfe30ee05a82be923b247461d8fac9af335e482f84e320b935e626c84db20d1239e473814c9877053426d8fb2923b00dc36f8297263d23d62ed85c1163d239e26c8fb0910b110485a47df8c5e2a02334c50923fd) (ReplayFast.packedGroup 6 0x52548b29386aa2f112419094b2aa2b1e0c39187c6aa2718e49a0518d8b7e4632a88c1c90751543e0ca8518aa1b18f48fa40f781ee52c2a85d2e10b5952165928c4b17ba521464a5509868605641b855078faa35b2a82c5fb0f91540e4398452aa0351745cd54ff87f20d0ca7cd24d22dd539639194e4a9671f647f053738f164dca1cac3950f8d4d1620994e6923b24742118185268a3064a7c94b2860b0c1429d54b398321f541eb842f0822114443991632656331443a884d030a108ca598c95068206f41b8826305920ac4a318c4aa68b0f5c48e87d5084606147f083bb268a3252a7ec81f28b951f6210947d06e124765c78413085e2474a788c18a9a721d4405945c923b1f546b58b8f0826247462594fd29a63252a7ec42f07761e2c227887322c64caca328cc529ae2f7248ec413085e1144439916722c652549958bdd198a06dca7e87830f1632541a083cb123953f63e3872906423322a7dc709200d53e606080d1047218bc66054f7835a4932a50d4a10b594ea69fb93a8a9eb125c27354f381e24932a78d4bf28b953bea5f942ea9db09d41b854eb830e0dc2a74c413285d539e313822aa9cb041495054e380d201c410454e1892e14faa6fd46529bb4594120507da8ca41f412054d98c921cd4a6c54db84c60ddaa6cc131254152a613094a8a9af06dc7ac54d59ad6534e6b69186a9a318748c242b98f820ae420554958c7a52521c5c38b05d94bae0d992eaa94f03dca535199a33220c2926c12d24990e561f582e7072904ae21b8242825304bc094412582560492a67c277030e0dda9dcc189277153360868437290d532e4278824a9934904005879ea98f1ddc1b954c58eee0dd2a61c1810312009aa60d16904792bf61e283bb15f952fe4108450a97b06d47ac54bba2d21142a5cc6b10eed52de8b48242a96b4f5428c54b387763f82a58c62f25b152be20083f306e504960928026a95b05fc01354ab83da207640e887aa9530d0c01354a78c5e08e2a52c181004d528e2b0858ea943184429d44fb89f213ec15f54078c121864a03852ea93f08d4a4f823682a3467c0a8840aa93310aca4c549f808e03f2a4ec237046a011c3cf549b9042114aa4cc4291851525e234846b09c952560868242a927069411e479d8ce619bc3ce5491a8fa0de29f9c46d27e5523e00e81d28ed71dac345548d81720afaa45c3c51fc1522613791790505521e31d8242a90b04340cd823ca9070694a40c63b048151fe43e944ea4fb0d0493e547d88020b82a3dc7310e661a2aa3cc423046951de3228540a877125c2d841a780c6069a7bfc4371efd4c1e21c93069107155c441506d8c2241b2a0ec4a325a9236e02888daa83712b4a0d53fb8eba50422f9c6bb27f5140e2f98502a7d701649f553ed89664fb237ec4ad0df9489602c92248e430034390534188724d02a04c63328754c8634e941c9b6f1a94a044daf9b5e36da248c05b09214c7e2119320a56b105c95a50638056418a93ec421263d14c62648530a07f016481f48f9806a23e210cc04b24f902c610c80b08fcf09643f3433f84b20cfa27ac46509e951d620c93d8a8cb18f4a32526d886a49b2a39c64125415136320944ca8b318ac96c5035807a40d2833c06720cd41ce0359072a0bb013c82e504780f2411aa12c44124d542e685c87a30f561ea485b487f843621fa7acc64928b1242e357942489c313847ac407b80f6242a928c05124a151be21d916722c651baa38c441279151be31e946504821e0c0ca85aea8db18842a68652a7b318a49ec546b8c52113c41093d8a8d3188ca33c4170bb619448dd93d6a8cb10ec3e45463850a4922936c63924d9518631c842f0f124e64a27545f8822112aa2ec6272761516e31e916722c609041c387c8a85f18a4a175459888e04c412854578dae169424f54558c6a1942076c0ed2705514e4638650a8a318cc3118650a89f0f14229532f83924cbaa26c62b0cb947a68f482408717458c3e587c70bf60e2c432544b848638e40a154498c76067412054478242053aa22c6430f9e1982a21c649288304848b7543f8ca250f68f087c8a87716e48c65439836a11141d254378aa20502a16d42d0a8150d60279336a86718bc11b54318fe6090aa17c0cf045550b692080750a7550ae310865286ff10a4158844b07da0dfc17545218a36148430d542985121462752c0591d49509e8ec8ea6a84b013c242542380d605640f981d2a8434764136541f8b3e1e6a949c6a925254f9603c92b927c950761ac826ea837019c37e53e58b424f9290cd2190501370669f8d4f094a3512443c69f110d36be6d78dc1094e36ca8f9c06723e5221e01e8886a4df00f434f9202a26f006c89b488788ea221c9014f279e4e0794937883aa3e71b1c8f94f278d3e3c9aa0cd419145205c451e541982f205cc51054158d56012ca0a51d583b24752a0bc17304dd50562928484a8271a4c23a541188ba1f4a9f7c04f27dd503e355847c9b6f36dc6ec4dc7837a082a6dbcdb71b8d503641c91faa817296c06c8a76892312a4248540989a63bbaa03c6190436182411080ff01f2012c2945405820a14f2a01c1e1011d500636087411af312e46bc53ff8c7a090a9fed2f708e94fee34786e899eb04f467a53f9a2d2113a822c4c70d2a41129fbc84f10f141d631e933522ca47d27bac4af1ee9)))) (q (q (ReplayFast.packedGroup 6 0x105c10982b108622194a7e52ed879a0cf463a8b8f2ace110409a864922fa2c940b783c325d9576e1d395d984f60bb2aebc3eb069e0b22976d16f1d223c34023924ea46b10d43ca923524d90bd617a92ec85e7459c47b42ef85e60f9c17755d5882e189c0bc8228a90710cca4155d3901608a2ae8c6a30ef146ce8d9835aab9f0cf4a8b8c72ab9b01240238370ab9703fc7514c8d8f163232ae4d4f110e5571e20882caab8317540f6551bab2a546c07e55bf88220b3a9ccd39908a556f6005818aab4f0dd40268372ab2b005400580fca9d709d4a75545b886a516c40f53ff8c7a10ec120491d8876516a47bc43b27fd0cf619e91c5123a0f2447b491d867a23dc22183412b4e32ac48e8b2517ba41f4aca48f7ab4e32ac48e8b2517ba10b447b8c19082232541dc95c0ab4f106c19e843f2b4e0f1cade55a797ba325421995bf07aa2c9431e950d0f16569aae2c4a120692c462ea85d11621570e1dc945eab83113c8b4950cab7f0cf420d843f2b7b117caddc3190fa156e639a92a0ab6f040caa155b5853e0ddaad9c2bb01c64bfaad8c42908954c5e3b79316ab5f125ca85c6452a1556b640d882eab571aa438c55a9a2ea1f2aad3d1650f914b4e9c3843b0c7a4b4aad2c6ad0e31568e3ca87ccab4319e438c559f8e464e1a0e2c1c5037e009a1c6c4350c7a51941c682408dff011c0248376817302e437f52f7a5ee156a19ec8f7067a0d3409a959f06621cec3ea8291054e0a9414d8fcd204238dc7dd86bb0d2a00bc13791d911be1ba4263900eab3f0f4c19e53a9a752565a9dcc62f08464ee2acec80b276132963b291ab0eed2c2658485c91949566e8b8858aab33159c30d54ed88460624a76551186821114a8854f98c924644a7c559788221142acac873289d23c631288f0ab2709ec1d25591905e529640d81ec8e43108c10d862f1d5a21fc39094a528f10cf619e87d1067a0cac3ea558f8c7256363ca926d0b7e158c0cf92fca0fb18f421d916722c641f2ac5c3710d620dd2ac4c1350661561e3c185b4ab0b11141d354ff8c9253faac1c42303120ddc0248230aaeb01e40e951e989fe03f219ec33d23d255d2ac0d5812929555eaab8afca3d324746554b9b8c7616fc8f4433d86560cf4211955111ee2e6c6258bdd272233229c6c43927192e6e5cd8be6ab0320cc1f6557fa63e0fe49c5557d89f6102aabdc10d25b938e671c813eaaf301040c55501922e20cca2454f1a2c65192a73d4cb059d0cf619e8b8e871710e4428838aa9b7104ca788afca307202caac4b7b901621d457ec42f08a12b6603881cc93d327a416443958862458c42f839510c92b1e15882c893d3059ca6d48558096493a19ec85511ee0d344f48ad92af22b1c066841904260cf4a2e4ac793d21064082810d16f610ac5639183019a2bf4a734ac7958e5404410944e96f72c245bd8bc50baa556432492df104645bc0ca881b088a07b41de8c7eaaf3033420c8213069a2474a2e881f067a22cc082810d178a19248be93cb25be31fc65281950f16158c2de86390b1d2b6647b89e9180e2474209842b15b255de22894f1904255624f4cc3317ce213e209842f29e10dfe920800b249d0cf621c82b1103e2094405915310a22194404884f10ea0bc41758259027e0b3c164872d0e56016434c802f04de20dc41f8283067a0dfc4f488d4aaeb2c94a458caaaae7142481a557188721ca4178556b888245ba85ac557028921565c78c4b065655ac1588cc908721ca442a82f110a253f242ac855088242d2ab6d56d198955be36b8798aadb4cbc64a55698c9245f285ac105216955963c685630b7a06942c7554d86561f42a8ed153122d305e21c951d17b92e6e5cd9517182d215662584392aca55a421e956b05622f74aa6949504f62152ab5c8f7183155a66258c952aca54c45ee485590aa0baaab3cc19019a2e3aab2c10d17b9558e2fb88a90af15586aa9887291ff23fc43b54e78826113c43a880b29cd23c62a884390e5223c25bdcb0902e22deaaafc4550289420684081f0aab3189caac555d83664b7aaadc627082655660b88228aaaf45a4a4a535983724d62aaac78b0f71554e8b1937388624dca009c013004a062aaa8c44108bd553e36a82b90e71553631e843b06820e9caa194df8f060654a6f554b819e089a306c60d2a93038405f4ef7a49a4b7a765c78925b90e1e77b83871d95551e27b952ea3d3158c8f454dd887618f4a6e9386aa8b3f341c28fe0991b1e24646554386820e92aa0c81b03dd54fe8b3950caa7b1924a9dc51900e245baa9cc421031203c41185537a2c649b2a9ad24d049154ce03581ccaa631e2c96e552f892e191429d552d807e02b2a50c645294154ae3658798aa53003409955278dce1d22a92c63b087649b40d294dcaa4710e4995436386c6102aa90c85f103d53de324851929ee45baa8cc7392059545e21b9518a72b01ac0e948f7a72a32ac1e99516901b050c3a4880d11ed547e3c187cc86030c042055517aa2e2f749ca8cab0616312c21b83252a3b5464664551b801e074aa8bd3951956545c19287d0aa2f1104210845ea90b01041bb539588922474a8b83b107923254229842910e6459c9ca830929094e56a8b83b106423324229887322c60f2464a84290f164dcc3e38c4b0e460ad422381312729545e224891d164a0f14a8b55198e52) (ReplayFast.packedGroup 6 0x1aa42d9871ead071a8c3538372ad03187c9e8567f8b9e2c3ab35d66b08fd59f613a804f06ed59ee8b49596acf318d421791f6acef173c2dc8b06aceb173c2dc8b20ace70cacb36487190e221eaa48c051292159c63c58b70acdf18849e8546b883251aab36c64b0fa950fe31a943eacd7108c0c4804b046152a621194a906ea0dcc12d94c2acd318bc294566788764f7ab32c25b04ba0ab2a14c42923ed0e8e36c83a3285157360678b289de7573408040eb81d6009a1a1c3431de54fa633793e885a318dc168823eacc7104c92a56618c4618845c3565f8c422a7ab2ec00d001604cab2dc54f193152b602394acacb343d488984b51cc5595e4858372acab3ea41638fd8aca70d0c1bc5651882610445a4564f9daa3f4c09c8e90ac9b10acad14e059c0a592c74b81371c55592e09c813b1bf9592641582409c0b3b6c740813d1c09591e31b82d10481591606880cd1661590e21694b6ac83061c0bf924cac7f1abc3bb54918842012c0279490aa07459ca81563d893e19ec2b5563b836e17842d6563980e201ccaa15637819e2cfa4dac10d136958d63108bd6ac67188465156318aaa32c247fc8ff08a558be4578652ac5b19ec3378776a98f096c13094c681ef1c4c07b543381de50caa63c6890cee531ab11c637085a50c2b0ad3f9048557ee21b93de902b1b0440a53b58c6e10b49da55f786ea1d94a624a2b877628aaac5c41114cd5316ac594c4abbb18cc2c555cf877a29faa47c015291d56b609093ca847b10dc10a823cab4751d44109596a2eb10bc8ba932aa7b34f649b45589888a510a976c0d90e124bb2a20c4192ab14f669ec884aa36707b440b881910be202c1cb83df2ab10e4e3ba91b285cb19242209440847b459c42f8865047a0b941c95529865209ec55154f3866a5862a5ac3bd03dd529e3588778a92b1dd463a4f2780623c9a89bd593226e1a2aa25c0692a5202b29bcd1a315b14cd60789235830608c28d1c01d002e04ca3b5d1910ed6186a89bd137004204ca8b5c53909c9430e1db90c698ff18bc0c1962e860706bc1814c7390a624549b94c17834a48d25e2c3d326f1213e32394b48e8b56b411e439d88823aba1adc4352b450bbe086944a856710e4a4a427babba09ec17783092bba09ec177833d0566112463f835b0782573a1adc84f084a0e7462542ef85de0cf42248c7f050a496c8b591c5178a468a177c4492b110ace1e08c72855f103c1ad40c38566030c167427bac46213c861830908a621cc8b195f7067a31d4217845310e6458c66488790fde21d442d8851061210942078c1704f61c0c62587292bf61d143a387c7265e15443d1810519820bc4a5383eb2c2909ee217845310e6458c4288309084a111450a8a1918961ca4afd87c703924cbc3c1810505e20bbc157827b07560ebc14d834729e60b82861d623089204d4198845310e6458c86191c5192a4cd45ee50c3ac46112409a83311992430c229887322c60cf492d916b17ba10bc995962ca1870bec1488295218642fc3a090b2ac5f03cc119562d998a58ae0e48f58aa0b0b741984395a2c654141ca4c17982e312aaa7d1632a9e17ec91e56298aca186ab13d5952a5958962a5847321395576926955d004d483e36b920eac4757741958caaac431e2489d561f8ef640c2b0ec56308e615d2b0dc54b0289586615884150ff9585e082853eac2b059c1ad550188765404995560d876a0d6aaeec84f2c1a577465554df88860a1421d863d28c6537c1d355dd982e5772b09c43d079a117aae7c33d1766573c61055ffa35e1becaff560dac1a32aab08d1c50661583620f8441063a35b4b06871d204e583e6608c190e123322b06c6490436467c317887f09ee4654a7c51b3882e46ccaea5593803e006409943338f1a16f43dc42eb87d60cccac982eaa95752ac229560b876a0e5a8ffc43123fd534e1d995b098ff31fca698c6098ff0f041db8c7e86930d241d352e98c024ba2ad4c42f2b5130a600e80fa909f30a4184884eac1306547ac5605881e57caafcc41308a1568e31c95a2985330a462595f9067a31d2afccb8f08722f74a4a95e11059553e19a95f898530cf463a8b8f2c0a553c6148cab081e579ab03c49709d553be20994eeaa9f58146258b8f109e0c8421c8cab082611444399163279e57ea1cec44506fa0874394902d0c9214648b785392002403c2ab92871f9a0e74aa755db87d60cccaed5605863a213a8d9c1792365580e0c681711e19580601f80faabff19bc39c55fd868e0ea2afdccc92a263312afcc78b072957de6258c9526e63322afad5e3089d57ce2179566abe321ccaf7d1632655468e19e91a2860f459c8b188f7270e041418347f18fe2114a8d1cbb322d710bc31e916b08a20414439916722c60904a329387032a1e0c39191a2860f1c8c1834bc587822f12af6c10525b957ae488932aabd31d943cc55e7abc61142aabc4372aad5796366868aabc721d4af0c80b2ba9534e1dd8c54a7b3458c9a052eda6d2532c9ec477d8eca1df43cc4c29887210d4614484f909e2f749768cab085a3064a698b8eabbf0a148d152ed909e2f745c78c192bba0434179c2f329f9213e9768b8f109e3062a52d4a51045213e4278caaa9a7534cacb55678782113a181c34728c502e618180b8a5db4bb464a8b8f2ace57761888c4aaacf306419e8c75066a)) (q (ReplayFast.packedGroup 6 0x342c2f9455dae4e1cec358855d1b961cf46e686d12e511576b9386b308d21f0430b84090c1e181c12d920f0da61eac6fa873d2049124e2689042805700ac09e808a85af1b5c3cb4003853a1efc1ff8405074a0a7c0018cdb1b12368469080590d760b5c6d4855d1186366467388e309261fe46cd88450dae078c3d0859f1b3d339e3df93110e761ac48d28d1f1b45124e35d805911ba238c41f92050ff24a3c249819f1089230eb9386d11b4a183c12d84690c0e1f0430b84090d66483c6cd829f1b421efc6738da7118609cca534ce78d22506c6ce48c3a4a20fdc20282792bed157626084b51b32366c36b972685af0a740018cdb1b120164690829f1b42498c42387f905ae157425084c1208636622aec7a31b4e09e4686802d20790b5e14f80031b4236246909263107e237435d829d19b60b5c4618da3098e1572461c29f000636846c48d2124c621048de829d19b60b5c16a8da319f2339c6cc8d0b0d1e36246909263107e23743c186bb11861ba467f8d1f8e7a3692673c02b0d1e4f8a001c29f0006339c68f8d911a52016491681e1108e1fe46918db90062023425d8dda9a470a7c3df86b30f4e1ddc6f54d1f8f56000a358c7c10d6133fe36997271b69339e14f829d0f56339a36ec7c10e761cf467486b185ae5692001c29f080a0ffc1d2829d0f7e000c358956f19dd1ac623587c10c2e1efc204860f0c0e096c36e8d970dae483cb9387a10d62362c2cf8d950ada363a36ec0590dba1b5c6f68d2f0212078442387f9108a36fc67f8d0b8942410a422c4c120951b7623587c10f7e096cb93868b0d621b74b9887a10b3e1efc30786130f3216ba36ec7bf1bda36e46f587a10b3e15b46f14003853e10141ff83a5053a1b74b9380031b7a211467bc4b5098236c2422c29d2e6e337a001ce150f7e000c3cc8cee800721140018cf6908b1efc3cc8d2e80070e0c0f08003118204246e440038f7e2114423837b0ff2000c046857f00621e846df4cf78f7e5caa36ec29d1c2a0a7c20283ff074a1ad436e8d9119b2347c6c68d97096a33dc3fa9205253e124a67bc1e1096a418c0468cf7005a0b5468582792e491b7614e8e15053e1b743688ded19de34bc6e884b50212078442387f919ff418c04687b119fe00b46fb82d504f2346a36ec29d1c2a0a7c20283ff074a1b7469183831a5219bc3df87b10eee34aa691c6b5053e0a741418845108e0dec3fc88930f3615fcb9c8dc91a46337c0f08003094213048218db0ae730a7424984a12e6e12d48218dbcae6f128414e8ce7094e410c66e57358f12309a461cd891a42366c4618da8ae675ccc66e84b31b615cce25284bf19bd54ae3df952aa7fb4ff46d497318f6237da9fec7ab27f95cbe3d58d9c9bf71eac6cc4dad9b5a1eac6fd572dae5a12b425c8db0ae5b370c2538db4ae571e646cb57298f563742474c4d90b4207ec47457278f821efc12d84690d661a2ab92c7b11b295c8e3da87a91b514ff63d18da69b7b37246dc84a919cd1a5e34986911b79157e284869727fa157a97bd5730a124bdab90caa50e122a7ab8fc41f0461486635d9218ae3b12e471354a582e25294aac571b8c56497ab8cc5cd2e2f187ca2a571588a20f8417857138e52479ab88c42d0c6e47c2ad8c3bb2b615c3e32184410a315c360cd91f5076a5642138c0390d3a09c2b85c06901595c26017808aa4571b1c91557078d7e2352b82d20509295c0ea5f9150ae0316e4a28562fac5e4d42657c6370ca64784a324a9d8c16197254cccaf1532151c54e4caf8aaa153c6574b239646172c589543d8c6a50f2549c5530ab22a4aadec0172b795bfe2ed8654a5934b24327484f8882213ab7ec19b0866591a3a3c7470fde2332b7dc5d70ca9240e45c8902adf310ec9955567881e559a437c2b110de4d02b7bc6330b821942b7ac7890b215aeeb5d853eade710e4a1f55658c765592aa5c6292a9555fe1ea957ea7db00bc9f656d988265b62a49c43329250c0e1e88302aaa3107caa8532180724c829ebc41727ad5bc60178fae86a300e41a853ad8c8a4eb29d9c63d27654d2e31c934a9aff01c46bf53a3885e4e8ab77c5470ca95bb621a8c24ada3104cb6856eb91925152b74c61f23cb18d48f28650adcf1684b6056e59c9212e473756e386e640ec1b856e1a7a22dd2b6fc01d03155b762a084ff02015b6e20c822aaa3b54748a856d98832302ab6bc18704ee0dc2b6ac01500160402b69d47517f15b46963822aaa07540c47b434382fe0d0ab67c6370ca2231c8b19386abf70434afd56cd885a5122b65c077248d04ae086812a8bd713442f556c98c9617b2b63c7530a7d5b1632285acad87242ca5756c180f2127ab5fc015001603e2b24d6490ca55af60258480ad7751dc24f5491a92211fab5cc635085e104c8f856b78cde127ab5ac419045158beb178916a87b50f432956b38c6a4d42b58c3f907de0dcab57c635085e10448f856ad8c6a10bc8f856ab8caa5aa68f68452ad4f007400780fcad4b143c74b56a382ba062ab50d05509d15a7e21791e6ad3b183c30b853aad37130486b56999256151c4935697a98608d2b4ac46f0d0e19f43cc85b4ad27104c1155691901621d4b47c42f089d5a369e88c788dff1bfc3cf568b885e263a1a1c56706855a262088afcacf3104cb3c5687837a550ab42d1db08fa1f8c35783768b67) (q (ReplayFast.packedGroup 6 0x247e2ac9648804b5a2c33e86830e7228143918de30b6e19f433a846b08d2009448f8921270e18f44898917237222bc4ae8a190c8218ac2ef85e3125a1bcc49387890ac636bc373858b19f246424aec61f0ca1247e6f1846b08da11a409192e30a7a14ac322864101de28642db895d08765ba2012cde30b6e11ac2368469004a048c971853d0a56191432080ef1432257421d891f23ca188c49e495d92ba266445d91e128a1247e21d950123ca188c4bb402592424e1c48b8833124211ac23680250c8a14f408288f6804b247c490867d004a006c3438797125a073c3c4819d1a5a3e946978db10fa15a2e33e86830e7211ac236968b1a471904691568b8cfa1a0c39c8a050e461f4450c968b125e403ab45cde308d611b4091853d0c6216dc18b8a1929721944463916323ca4e1cb454dbd82e2552a67bccf71b795926b248654a5db10649765649918e458c9c389a0a07f11ac23496489bc711ac2368649026214f2502cd9b13fe0084235846909ce02a450c87d11bc6403a497d03f125e153c50256498156139aafcc42d2bf140fe2a6903e9533188c209971095272a642a68a92a10355640b89080ac77228c46655f392ae5b3450955e5a3da113aad2c5e51b3555be2f39018a973188450554a782e65c32415c82b0c9d525e1e3845e85df10dc17753f38bb617044a753e3888a06d47b953d388d6191c0db93cf2d294e960a38206a72f189c8c7c775231d4cb6b488228a6071dd478e52d7abaa4cb42bc52d58c5e03bc11c5213885e484a8d8c41b23614b363179396a5533f4471284b51fad4a7e2548e2ea427103caf895f2a41f1f6413d4c17866a0edc60b51b58c8e58ea410c821045146c61a083c706e9418e1a083c7087a0e92830d475209746ec32a503f8ab224aa81ec43923c93926217943e9beb153c3294dcba3c219326e4c46b08d23722010c0211bea372c33140219c921904235801b08da008429e8db9207a0bfc099503d8d0636e433e91c50e7139266fa867d0cea11ac23486f30152139a722c7091d3937d66cd949713fd37ce31f85ac9bdb11048304d9b8ba2366c1548ded202137c630082349bdb37b425384691fcd37b62358ff49b37366c23584691bda392472b84a31cc537b623584691bda12bc25d90cc9bdb11ac23490d7095243d26f5c637086659226f1ca1f0ab224da6eec44722dd372e3a98db89b8318ac9e94db98c824fca69fc6410c35321623584691a7e36e46428dc11a8a128c6e54db988d6351c25384a31bd63552642cdb91a7e11b42378c850cb2196c30d4c8588d6378c6f58c849b7334fc23590011bba12946e590189a7f36e423584691a823fc47f18d3f095636c47f34deba01e128433e86750ebe1bca6f1c4b709463fd26eec46b08d23fc425190009baf05c478a4d9b9b3611ac2348dd71c8a12ac7234dd7896e129472a4d9b897e366a6eac34108424d0a6e8c3cb2d0d373612b82590ff9372e6a48d4b1b62403a6e4c0a709cd371606791b49b87173432a4db988d23f926d8c65b0cb246426d2c46b08da19246d24dad904622ac2bb4da5824214f26d1c50d1fd536862e686509b3b24842a789949b3711ac23484c50966432a6ccd2cd226d364602a813b098e022a6c4c0571b1107e641f920503f20a0a6c5c6950dd1362601781e1011932166429011200612b47fa4c85990a40142588ff2990b130c2558ff68b03183c30985ab19b233bc66f8ce5070a160464246b599da1e8c3d78cef0d6a3392695c059243134a66ee87a30f5e377c35a8dd69a470bfc29e406180c24b02690c66923621ae43a193109a3f1b2c3584d0f80b600b40f2808c9a171e4446b4d01910233fe902849099ef33dc66f84a719b933f69098ce3096a370a67dcdc919f336e42518dda907b1efc36b883c99cf015c0f0884491b735843d88d3a918700c433440038516000a3f2c5a30f431efc36cc6d90f2d1ad63df86b48dbb1efcab740038536000a35ac6d70b3e1e5a359c4c11b691ac63df87970f3215fc1be82d68007000c14f8d548d2f4e9463c83b718b50916a32863d04890b5e981922a811f168c3cb40518f821efc23595e4800734ec001829d00a2023c66c82d719b9157602482d5092705243cf42d7853a157466f87b519ca168424987bf05ad157635d829d094e1eac677855d0f6a4c443d88ce50dba33b42d187e519d51576253806725a912160ac81f703a5023e0288d3b00061efc3da87ab0f6252e43df86971bca37dc6ca85a325ae01643cb8df30dae373c37e8ddc80a31acc69d87bf00a21ec43bb8d9480a3157404797270d6634ec3df86b10da21ddc3598051090a1ad43d88ddc8d6b12d42b788dd0f6237cc3a08f750be633f42928df08d63023c2ae8d3b0d625cc435987bf0eed1ac625a92a88abb1acc69d87bf0eee0a743d88cec86df01441b7408f8d6611a414e8d3b0f82185c204860f0c0e096c0478cdf241e124e3d58cee811f023c2498dcb0d621d746ea4493811e34ec35984690f82185c204860f0c0e096c90784930d621d746d644938f564092047cd3b011e124c30786b304b611a430387c10c2e102490787ab2e46379a047cd3b0aba5c9c35a80031b1a01643d58dd10da237343d088dd11c620fc3fc8283207e0df468080711186371426481eb0a62418c0478d0f19f604d416a80b311b5230e2d1879a8f43) (ReplayFast.packedGroup 6 0x362c46f91d9199a052405988e1114a237441f8ce305060df436e8cef24c6334422e860f0c0e1f4c3ea864b0cbe156c0fe85a10a020c84a8d4ccd8006335c3e086170c0e333401a826d117a33a4160875d01d61c62694c2e900be486235ac2a71aa91ace1538d55054a1ad46d286b3098e12e466e46b38d66338a35accfd0d6a131c6944da58f7e58fa6cec45d0eae1f4a67dd72d19f5366e35c8d8a9a5b1d3caff4d238d8e019c9f34cf7ae0a20da047c7bf07fe10141d383a50d96023a642c7bf0d461dda5a2c04100d607cc0564b098cde1e5a50cc77518cd27e60ae919507de08d24d0c21d0c5a4bc493d8518933310b42098623297e08aa4c9c171044d262e297943523a1255e2ac91f0925b126c96840eb8e3a1aac29540df8026037c075450f8026039c945446facee2c22236c00f24c90d263b2834888d711ac2368ec10a123ada236c50d0a1e435a235d1151d92142c8724025968a1c245c6401b830a4d0a009c0251432173400d8013004a2864235846d0c8a5c649d988c68037004c00d842f004a28644ab846b08de187ca1f8783131606f4496467d87963c8a009c999004a19f400995a51325004e4d0801325b926863c48025133256944fc4999934226624c5c67d0f16262a4f3c63526a5266600d842f004a286433e8957207e16dc2f0943f00264ed43c489988027004c235961693bf094c34f803d26ad274620995b0931f1e249d14021868241f200dc01b13a2263c21d80211432187c00d801308d617349ef9647287e04140ca87830f1233da4e8c01b12ae4f4c4f380211432187c2dc9455118e458c4e8402192ae006c01085e3190a277a4e8d26d2ad2274267bd2d113cd255e4ab8025143127c643993dc92af006c4ab89f097471564b55495792ae5c62509d47f11a5255e469887d289e255a505c42f0f12187ca1f49ff8c4651548f689b693cb0f142ac89e493eb0f144f2d6a92dfd277620783bf089d047e323811e938f1f4c92f49bfa30623224dbc4132d1d1a1eb3987d88ceb181c30786608037006c19186748d0710eca2485c3277d19d633a867d802611b423586490a7519d600d830b00261a0c33e867508d61a1c89b853e9343009430f8a18925f10f44974995878e44624c2c6352681260631a946892ef15644a7c4392e25252e2e693d0928f066c6f5493f8c6a37d249ec5db27a124de6e5934c925f0f1c7b9492d8c8a16d2495c43b2891249eace88c8924747849b648bb819a3a8a437c43910dd11a610a843b2b01006e00d832f08d1006e00d80130d0619f433a846b0d0e0c442afcd990a7d11a600d86830cea11b4234855f0e3214a22afc01308d648da0a5c5db0ca1006e0128a190296157c69194b90cfa006c23680132d760414235853b0c8a048c6d295a51746264c4fc85c127bd157e2af90070d0619d4195871a8abf0cac493414b8d0619d4195871b029624b2100c6352785052e009846b08da14ec32489a108d6004c29f8105029616dc0128a192972599a0a5c46b004a286400986830cfa19d423686870a7614fc324814b125e0c6489b414b802611ac29f84690296139a012cdb9002700944918a19002618b497d820112462864010855f13e2255c4ff842f0bba284c31c87892656244c48b91b910664634af98195033e26844ee8643088a14622afc923190a2862100c2010026248c50c939f0042178c2ef85b713be271c4fc87890c724e8a100c55f0026248c50c862d04360084012846b08d21d4c6d883f719ee080411a455f924628649ba801392462864009862b004a37043a7925e802700941958a0b002618a44c0401393e224ac45d8923143224dc49e893f002600942508923026a1cec2348ff11e4200ec2af8751204d24fe4918a19004216dc012846b08d21d4c642898113fe255c20984e9078a01f4840493d9246286401085e3126f32144ff48bb925624dc4918a1900421c8c49e88bb0bbe178c49f8c8513e924fe209842f0a9650bc4fc881f0c724cc245dc923143224f420980210e4624fc4a5854b285e251c40f85dd22c622ec4a7493f927a24fc4b649718ac605c4281886a92db10bc1e296d0927b248c50c802112e2152c4b685e30bba24f4a308976927f282c06789809247248c495c0250eae403a491c9231b4a26fc391892b127e27d44ca8d9b087616dcb74493f804a24ac39a86350e4611ac310854713262e8c9c391e5122e16dc41988af0486090408281952a165bdc4fc492b924626fc01287230e6a24ac4ca89850c4210e48f285b71b92176c49f492b924618d4391846b08da4e1c21d89171066090c082853d0c8a5ba42db8dc927e5248e3918635136e00944df892b0e6a248c21c87cb122e22bc31094551a4611ac23485b70de213924dbc635137e0094391846b08da153c39a89b708721f2c48a89171232214c419887d05663674324853d020a34b4b8a89e49a5b0cac0124d23ad32153c2aa89f4937f11b42348d23137e14a208fc11f1bb926fe30e80250e461cd44df84390b9a4792691c751004933e640596da943f142c2848e9c940b10b4acb49b1936228148a387a7217d28163d187b1219126c6863914b0f564512496d007124f287c4d88709141524862158450923f3f94b529006804b287c33e86830e7211ac2368d23004a19f434187391bc628142db8723123e28623a3c7470ca9))))) (q (q (q (ReplayFast.packedGroup 6 0xcd4b054df7850a44626fac07100f24b8a6f3d72114cd07860f08e1b1f0a079478241e19bce38340f08f309bcf07740ed8e3e81f7005400580fa9bcb191424b87809bc706941db878d086646026efd3f90481364e00a800b1b25377631480cf2da1373e7ef8fd50f523f5a6e4c42d297604aa6e0c5cf2d5225726dfc19d0b86591a6dcc12125bd36c63eb90269b5f234c6d4c87d2b2d369e2a7942a9b4b153c31097109b3f111c68f4d9daa1614fc0ca872329b9365e2bb816728f136563ba934a9b27190c47c811b0495363e35191c09b1b17344ae4d878bda40620a1d3bb028536162e186509b07107c31690791ae208d26c0c63312b935fe2a786549af71dd42bc4d778ace07042d74d758b8651426b9d1ed0ca135c6b878cf7284935be31b812a9a134eac68494489aab125cb624d51885e27726a5c6531a8f231c6a0d1632df134d6209932c903b07c440e844e9a431f4c3304d1f8c8649ac00985189a3b56441204d19882655da686d2c72ab1342e313817925ad2e6e0ce8b9a9a1322ac41740a18142025c0134cfda5c2498267dc031097601649f04cf78166011c0094cefa2de33b61f7823699d701a40a392ac99cb05bc1df949b0449337e01c86e911be05cc7584cdd8df61b4c3454cdba01a3b9409d8e3499b318f466b452b88f203cc2954cd78876459c8b188f70f960414391947299a3158c319858c999f18ac3304013802641aa427c013109d333600996969997004ca544c8580265902628c01329592a5600994c2838b004c0e249d38026557247cc01325d523a60098ef68e43004c39048e1802651ea46dc0132a69220e00994f6908f004ca7f4129802604a241ec01324990496009812482a3004c0a8483980264f52386c0130e19037600980dc856f004c15b468b80261a2a013c013004d1f9625d95728df3118cb8346db8d76016401786db05061be41de808c8df31a5475987f68db7016434a802f1082211c8ec87f904de0f0c04646d185ba124a358c05920ca19aa307c6bb1b1510163e8827a871f04ec90b43578d8e019c441941d1b15023e67f87f4800335b4000808f0df20d5c1c786df0006185c30783ff080a1ac436892b92dce0e9c369854111d20ab2368c6b107fe10141d2883d0da2369436d8ddf097236fa36dc6db09725cba36dcda51bf51b4635883ff080a0e9441e93fc8d63101467e86df19f649cc02283ff0da20e949fe87bf0d611b460fd86d08d632a543cc438f86ae1be404786df0002000c15680031a9634d46998d3b0d2a1eac6b392e51a8e506c1c786b086af0a4c00088db107235b404786f90db60d5c47087e527f92386001840507ee0dc41038d1d15d633540ed8d068db7000c20283f706e21b6c3df87791b4a238246dc8391ada000404786f90db6000c3df83f7080a0a4c46d837320761ddc470c6a90006351c6998cd51a82352c6ac802f1a41236e000808f0ef6236a41ccd6d0002023c37c86db052633f236dc40500f6167c1ff86db2dce0ea48e18311062a1f4a2c0c5811a65015e017805701191f0e34a8d288df3023c0008d510f6a34ea365c4490fa5023e6aa82a9011d160669d83551ac10b666368bf70e1231da047cd551ada000416c808f19ca336c3af80030f7e0fdc1ff8405052a1be467695d1206e0dc436586cd20760e9cb9985808df333943d98cda811f336c642829519da023ca9587a719dd0b666aa8001052a0b640478c852a5635846b387a71a750b666aa8001052a000c16c8d7b10721f0c37c8d849073000c2628fae8df3000c6b78d710c2e183c30386130ada35cc35286f91aea4a8c68f8d868df3000c6b78d7107fe10144708051074e361c1c289d285b335540008295005e1be43e182d911c223e46288de71b5220e46cb4c51805e0b6447088f9080a0ffc1d3800307ee0dcc6658d9f1b1e0d541c28c5099971eb469d48f99b4e37946ca8df727d6488c91648e187fe101495c83a52a550b666a88d3b005e0b646e78d8d10733ddc41c93ea85b300bc02d93ed0fee1fd48ec92051eee0b646ca8d1f1bed1f0e6428d548df31be46a884b31a8d1be66aa8d6d0ebe4a546a884bf1a810d5e00186f91ae236141ab8d088df334641aa83591a191b7647c921b00551b4603580ad0d6b0cb4359c3290fa519ae02c9708847302b40208238871f1b446ae42e7a40a1232002ccf7264100066b680030d6a000434a868f27f63602000c0011ada0a4435986b505ce34d402c837d00060e3c00288df11ba238c8ec92050ff2117436e866b1b0d1b7602c80030dba1e6c2bf922b1aee19ae017826f23aa0232002c6bb000a1ba21c7c78b05cf000435a86b31ada0a446ce800305ce360c6c9845d0d760164141883f0fa6237439d8d8a85cf000435a86b31ada000c35b838f00b20a0c173883f1f5e237422e87410be61f4c3ae8d80871f0a4469a42e78d6e0a0c41f88dd1b16001639d94108003004c15286b50d6635b41488d9d0762000c6718cd919d6335c665845d04aa1aec3a086951b16506c46f88dd19be46f48ec883f1a52333c03a8ccd018202cc0a488e1000a0004031826f117a334420a82c1257233bc1c7827f05ce19ac1719241066207243ae849f19d219fcab98d7f00963372335cc790f861cac22688d710e61d8c432438f882a001412a838f066a342c37c86f50cd523860018cd70d76) (ReplayFast.packedGroup 6 0x57d2065c7fd209d020e09a80110032007c065808304fa1dbc07e8137199603e474882a90f623a6a09bc9cd0eea09f207ec27d0ede020c12e826104b603f41d2924907561114b588783026e10f44d6841504fe27b209bc987069e4b7207ec25b04ba020c156827d019600641be80fd1d1a3a3c7488dfd0d3a0d54017826f106e20ec41f87f9251e48b474a8ea123be4ae474c84a127d503f609a808304fa1dbc0088019003e03e407e8ccb07ea273412d8011003e03e43b7815105f2160409b4151843619fc33b868904c2096c221831113da0f0469d8fa902a20d641178f0c87eb096c12e82ad026a19fc33b801904c21bcc18a875507ea0e9c222959309ee5aea234c7a71fc10fd609a86850cfe19dc34492b90abd0be612e825b055a1bc4198427d84fa19dc344877684fb007c0088083003204d40658e9f01f2332c6b081371fba09f417c84432b263b8c1a783c1136a26321a7c987021a26ca17cc01f002200646658d6104b63edc7ee8d5f04be0984205822f1e3a0d4c4e6427d803e004400c8ccb1ac204dc12d8fb71fba357c12e825f04c21114a1c840b045e3c741a989c3078a250a041c1350cee0974344837d07920f3417c87791f92020c15382a5203a38cc35d8059050620fc46e91c504ba3f2435d825b1f6e1a54198873b0dd2131c80540838cee1a241e4877905f20df406583d101060d3c221827d05c609747e486850cee0a9c152831505fe4074719871920521aec75288ed204509f612d8fb7026a004400f80f904be358410d8261081608bc78e803905c609747e48ee300be0a9c13e901d10821a548ec941712a50d3e09a95931dc60a94719813b20150c1e6b9845285f30f24764427f888a110c4ce95571375020e33b86890ef23a7c4a982f904fe020c1528dfc85f3096c746801100460d640c78e8284ff0974747825b1d1a0a9c1528e9b1bfa1a5435d8059291104de10d894081970be409a81370476564c06580c12c9e0be409b81350476564c06082a51c0904de09b80cb0d0a19dc12d899d279e19248be827f079a5954195871884ff04dc06680d101821f0c13f42f9826e033406880cb01824714188899d140e0be44b3826129be0f443bf42f9882210b4225887308860be213fc949140251844f14269ac86114a09bc0cb026e0f241e689a5134e103c134827f238a260c4f882f984ba097c183427f819604dc1e689a70792269420789a30856112c439916704fe4f3c90989a884ff268c159898284d31114221898313460434a814137819604d409b89a304d211144c19593021a3b52134c13704ba032c7de825b1f5234e469d81350cee09841be83a7074a467c134883723b220fc46f928f1fa24ae413f833108b63f8213fc4a10e761bc43078fd684d300d41349203069a1a741fa8fdc826f096c0658fa904ba3ef4342867704c20df4171844328c60e9c13f884123b209b409b8fd884ff4a3c13f827d1fa21aec17c92b91fae136c7124137862a1c62065c9ad07620304008825f0046098412d80d1019a0d3c09b80cb12b2257c4b082c71a66102c2348faf0a5a04f4710877f0316137c49c891b1e112586060801104be008c1308d59081611a4803852d027a38c43bf818b09be24e478c81e92025257e09a8011003202b44af82c71c6204f4803495f84b63bda4accd31058e355a3e1c97d0eff0044011895888d325bc4a48423083e27241df89e281970d3c23486850cee1f0c4af8719026a004400c80ad0d0a19fc33b825d0d12096c39d86f1062a1d443ae871f2042032c7d38ed10d7636646bc84d51f55032e25080cb0d2a258446f91d904de3ddc8fd834d0efd258637486b720591dfe33b801100461a240c7877f1e39257e1d886850cee1c643ad966492b318bc46c47c38d0a19dc38c875d201d11a606081350022006412d81050272256423487031c0a02b43e18fae92b304e434286770e3211a612d9007058e3eba09bc13507de10f42218469027204dc198825b1f5e0b1c12e80110032096c3e180ad12c20ab23e1c25d09421bc4803873b0ea23f0480287c3201111a622284432b2610f412e80110032096c7688ed3058e3b7c19889690ea2599476e8edb1dc202b434a940128363b5c26a8ed8869f03341d8825d04c250e47598959069e11a492483ab12be1e0cabd4469819a0974130943912b204d412d8195037a25cc31d846906e207cc1568f23058e258409b823f105e46e44b483a70f064d724b4c43d0886564c198875b1dbd258666a8cd31c62467c3ad843d08860cc2234c0cd0836259c216967b04810d3e75980cd07620974130943904b625844bd80ab12d20d3c0f981bd03f625cc2e28fb106a63c521a7c41512b20ec409a825d04c2096c924959312be04341588ed1069e11a24bdceb307620044011897b0322081a4bdceb3019a2584782825b04ba0ec41568261287225643428195037a25cc31d8f23058e25ec7198e310eb656aa4bdc6df12b204dc09e823f10621fbc4bd875b0ebe449a4bdc74b12f53c8e0668959026a006412d801f1c4204dc768823f0266459c1888873140a259a782c25b06aa3bde710813d1f5d3ace1d880c127063acc764c77513993ace06093830cee1a243bf868504ba098412d8fb7058e408c38f862f20b208dc80583ef027a0e940f98e32928310f420f919e927324e406689409bf7)) (q (ReplayFast.packedGroup 6 0x7ac7ff826d1fbe0d44043901f1e3e128426f8e3500b617ca0f5c35109a207ac40ad0431f7107ae1a8826d1fbe021c80f81eb1d9238d2333d6e70da60f968068741205507ae1368fdf010e407c0f58fcb0cce1b6a0f5c26d1fbe3c7c043901f23f620ec3fc8351208e3d9c0f58d8884db021c80f86b104da115a140c1eb1c6909b678f829b1f7220541528e3500b20a040258ea104da222c817426d8502012c750829b1f7220541528e3500b20d4c043901f0d2a3c7c01c87f70ff2476447188bd04da1ba416090250e7649da140c29b1f72021c80f8815054a38d402c8f1f00720d446b182811d42237481786af254e13447ff900d1eea0e3c1f2802a91bb016478f888ba64220ec3fc835380564032140c29b1f72021c80f8815054a38d402c86951e3e222c8179321106e20ec8ec883f0ff2237c140866b0dd20b8c09a873b20661174a8283532049222e043901f1e3e00e41a886af254e13448068fff10b307cc1c78ee4902b199c1528e348ccf021c0f5901e8a6319bc24043538e8640321a8c6671fbe1474043901f0cce3f7c358901706a638d478f802d1ac61a5440a8fcb00b214c41a887f70fea06548ec883f041209bc141834d06fa0f6c22e9032902b199c408c2911fbd1ac635d84568ccf021c710901e8be7222c687451d85363ee222bc2911f950d4e80b80871bee407a0f5c4c72019069e25a8d9a811317cc750408789a63c7c22b8089201a3b9409d802d00aa0a9c14f82951fbe3ee47e581eb06a6021c3fb81a723b23d9c13784d70cce3ffc1c7c4af071d022604484d3855238d2044d01708ae3b9478f807d00aa00b40f382a7053e3f7c1088fb906a6403466d84c5011214743fb8fff23b2134c1378a2f0d323a3c0a7451d80aa02243fa9205218a1ac222bc51d00e63f2c22b875a8a3b14743adc29f1f71147628e86b1852a3f2a2f9d41520491476161900c88af0aa471a802f0d4a002c03880751ece3ffc2c18811202d0b0e0f9901f055238d41538fdf0586128425784c51ffe405c4848539251a16842bf902b1e3e20547b342c383e6407c1548e35054e3f7c0f5802f00b202343fb87f523b23ddc81784571e3e40ec26982c288af07cc80f82a71fbe0aa471a802f00b207ac04687f50fee47641a9826f0d3240943ad9295058715bc7ff41eb83d6079480b928d1e3d07ce3588ea10166052410c90250e860b0c71a81f30986405c15292731d663f7a0f9c0690292012c35d86950dd2237c46e91d9107e15bc7ff84d5015a0a947ef91fb1e4a07ca161c6b11d4205240598219204a1d0c02586bb0d2a04146b18d651ace016401784c70db617cc6958fdf11be237447182e323b220fc3fc88bd04de0a0c04682c1058a0b0c19a84310f3e21643fe89070a3a148c4318875283637ec2258fff032a078c0cf8075049a405c22b84d12082326a358c1051ac61ed471a8059098e04f482286b08f6b0a947ef87b5202e3b269398eb38f6240ba0f9cf1f03e63d9a74fc5391dc93a3e94d90249d1b1adc3a084b92622237c8de869304fa40d40188fb9053a38d2710c7b5202d37de15287b51fbd375e36e8f271d42366667b8f1e9aef0f3c3cd4ced849609243008cec9ae7003c00581d29ac3104c8fb4d5f878233926aec7231dd1356e31c96f499a316e4668452b8c5e14aa4c9c627132535660bc93968c2b18dc7bf460b8c1618524cac6471aed0d6621e899480c312b4030427186b209c211fc63d047d0f9602c906485d70f941754d3b87ca576a69cc21d29f134ce21593a89a63503ca484ccd88463332686c3df2bad185630a906c908f0f5ca75426184c2211a67ec6452b7133ee6a392ee99cb57943284cd587de510a17ec2fd205a11643e942fd8d0a19fc17e4ccb8d3e33ea54cc6292da128062f1866293e345dc9c449e38b9a5a021cac78b072927661d98335055d2736208861f2d59272e1dd91772699272630f97109387104c21686371532114409c94b6936b18dc4d9cd6f0ab21fca4d4c559134f188cb5c49a588265c0a4d1c40f12ad26362088dc8931310bca774987882e50ba4c1c49719f925ee2ee91fc92e7488430d496f878a03f621780fc92d3104c6724967881e36924b0c10d04d1252620986290451209e50a882712a60f1421788ed12f9250631381711a69209e33b86890eee25044b3897d12d20f2c41383b10bbe18fc2098627089e21d4405822902ce25849a48948904f109c9e4882692d30ec420989cd2baa0e4c40583e5209d259e4b3897d085e104caf389cc92cf25044be841304ba531c1f796872792209c4ce845110e60be4a78425f84be09846ad8d5d08152586130825b256d257e1e48df692b321f49044949935a51ac50349438c8614624a0c97d128210bc344867f0f2e0974130894307620f041d583a7032a0fbc22294c7130e272c995916527fd250e2178942928325f42178941128726dc43991632656283a4a0c3bb13b124e63159230923704848d049058bba198a476c4131a19209e21684291311205e2ea94a48f8718d43e5477f85621ca41c54779819a0892307c5cf12b916066f2856a8abf066c0f6953f102d136e31193d087eb113c48287ba869f209c8fc42f98f16276213fc9ad14361c24503427d89723daa117c5cf1bad008e12e8019004609840e7958503a505463ca8dfa826f15842bb40fd881e) (q (ReplayFast.packedGroup 6 0x24cc0088a15003e1f54044900f0a9e155400c8a0713f61cd46f281e5279e564a00cc54f0aaa281caa389fa8023007c49986770022006432589ed104e18b408481150ebe022498485dd12a602b495389fb010a38acb8e8e2e83cb19fc344879905f2008a044c67f0d12022208ac9ed0c964dd441341098c96209c316867f0d12197c31f8089941e1e5c041c7890045007e50d801f0d0a19fc041899d238a26ec39c87290fa640b2041c0831266545c18489ba810f0654ac34083803e27b44998331135a47144ce8a050c7a020c439916305f24d4200fc01f083e0c44342867f13761ce439482fd04bd007e4998087063a25f4008801f135a03e445d40878d0a19fc22d8459062226ec39c872904bd01862f191fc80ab1e94011402b80ba02bc08a402380c23fbc043901f004612e4806402380c23fbc043901f021238d4018900d00461fdc8de9413118646a428090251d4240cc16e875d0e39008e0f98fdf010e0184084808909d240347f78e350062407c3498d9119ce3b947b3802300b23f2c12e8055051640ac7dc86b71d1a1d0428586e91d42237c67b91d923f63c7a011c0870112018408484e909da38d40f98fdf1fde407c6738f670b4200c48068d911dca023401581d903ca3a840118d9883e7021c0308109201a3fbc71a8031203e0a2416181f311be238c8de87f92826230c8d4808b0a02409475085510502336a0f9c1091c6a021c03082c3051240347f78031203e4c443a08743205640940f987f704f214720f9c0870112018408484e91fde38d4018808b0a72336a0f5cdf10a31015602a8e9e821301847f78087203e1a4c0f59025201a1d0c28481f304fa00f408441f3810e407c35d826c83d70a747dc829b20560a4c7e581eb010e407c04482fb205e1ebc80b84d903e50bee3a886fb00c23fbc35491af0e2e0b042808886853701847f7829d1f72021c80f86930d6e0a6c8068d791d423aa47728d2904d90a6e043829b203d0a060308fef010e407c34982c30aba1b444228fb9008e337c78f4089a066022471a80611fde021c80f8031050246f4a09900d0a163a84334902505f61404349835120561adc37488e30ff2364477282790aba3ee213cd1d900c23fbc043901f0d2609bc3ba8279205d0d460308fef011238d40188281237a021c80f900d0cd2409417d874f19750bee043901f00c23fbc0448e3500620a048de94130a024764349873b201a142c3a086691d4240ac812903305ba1bec467871b205e1ab43ba826f1f710b0e02c84568513021c358901e8503237c3fb80611fde021c80f869305021ba435c86b71ffe0a2481542818fee021c80f86e105023ffc14483e485371d04806428980c23fbc0448e350062021c80f85391dca36448064281911a01847f78089092238d213cd1bd23b240d49378501058216ca044c08904db0a4c7e540898112042614e8fb88113021c80f86bb01123ffc13688df00c23fbc9888841054a37dc7ef90170212199c7b3426d80c23fbc01e8087203e46f48ec9413117a1404160826d04f21c748124279810e407c0308fef007a46f413c426d810e407c0308fef007a46f4136902504f319a4806426d8e76021c80f86bb00c23fbc349875120564034a008d291d423aa477241eb80c23fbc01e8087203e1aec349888d112646f48ec88e3282622f413793110a020b04384834d0eea1cec81291c9205d02260308fef007a021c80f8693054a3f7c044888d112a4764424826f076e4a3a044c087203e019c960408789a6021c1538fde810f1d6c14a8fcb00b201847f780871e4e3c7c04487f7237a476493782c103d640320f9d0c51ffd07ae0308fef206a140414a8fcb00b200c436e87e51d42409402392b10da240ac7b78ee481130a547e5805900c23fbc0438f271e3e0ec4018807d27d63624046808b202e3d9c0ec815909ae3ffc8068cdb1bae004401194270afe2234915408780c23fbc25d900c80c3021c80f806109a5021e03087b51c6901860438fb900c20a7c80f4087810e018480f86a5009e022481c8ffe811302247e58061052a407a044d00d005e021c030901f251a405c2c186c71ece0e3c7728071058501860f58fcb05023ffc13684a100fa40340f98fb901120a3403980771fbe3b9466d8f6700c24854a0141f383d63f2c1408fff0d7200bc1c78ee500e602220f5c2790a3a40340f582890fea20fc75282e30ff2238c3fb91d904f21aec13684a100fa00bc45e8d8b03e60b0439d87432066409422e8525029e0cc20f5c26d010e242c81787af202e134482a8fff201a07ac7dc428984da128403e82891f7219ac80681f319b50a2614d827984da12840438fdf0db63ee417d82891d420b5413c8eb285f7021c3fa883f02121ec47b3902f02b2242c13c915b06dd0a2602c84a106a502261408fff0d72097413684a1010e3594044902b0daa0bec1458fb9005e40341c78ee506a204d409e8ea119ee0934144924086a300bc9ed408985023ffc02d900d0dfa3dd434780888503204413684d11c4109b6043903b205e1ec440a8fdf08ae3f7c1528281010e013c99b826d20490a06152828084db38d402c86bb005e021c81d902f0d2240340f9874319b623920f5c6bb005e2162043c26d1fbe021c80f8eb30be607ac7ff826d1fbe0d44043901f1e3e49cc71a9043096a343ca068fb88be7) (ReplayFast.packedGroup 6 0x48ec501468b8b8a213a266c593099a27f22ffc42522b2038411a80f10d151336266870d24621dac2ff84cd0c5a20d445e95ad142120d649a883512fd1dae2ff876b099a1c3497845ff899a17442ff8593124a230c2c9864322fa2754217870d07763774978896a8bff164c2e888c30b7a56b44fb44cd899a225c2ff48c38ba217544a2489788ca119c44b82150c4a18f443588730b2617442ea9605128a4e7c4e248978b26225a2ffc593112e17fc2e8896a912f17444c845ff8c4a1c3431e88c2899b164c4fe899f129a1894217846108ce118c23282150c7a21ac4338955112e229c48885750aee519426685fe929b22f4312870d129925b63ba9014929b28444cf93090c7a18b4461897e906b152c41a44cb88c2118c04284ca90db06546dc470d8e1a253443649538f36008a4a6c5b70bbe2534321917d0f36008c45e878b13ad253645e8996927f11fc23e800b2d6d2266042881c90db1c342db85010892164c23084630bd2267c4aa876b078a4f3c4ed878b0046507c7f18fd12cd60f6a413c86d0aed201e042846108c605142658899100d1c3631e8215085e16dc230846708ca1c34316862510d621cc453857702ce08d420684508e1b1894413863d042a119c232886b0e1a21cc453891128ca16dc2308467117a25342ef893f12e925362308467127624fe2ba87a7136d209e31e821508ce119449f894d0c5221ac4398826929b07642c988db12d524fe2c9863d042a10bc2db846108ce118c232893f0c4a21ac38685ff10e6225c453891113ba51944e285750aee13363d181db099924fe312863d08ca119c10a886b114e18b42db84611b2d24e67f39011252a3fd2499c04500de02b2483c17d0ab923e62c989fd0a92118423285110a261c240609159135d23a60b9881c91c3558422848dd8ba2400a46dc9550ba61daa461c413085a0854233846510d221ac2ff887b103e06549ee82292ab60ec40b3820b12a9227e2ee933a8ed71dac4bf4845877223b23b5c89f12a9164e422876b0242164c41ec5dd092e24022c9c83d085e1dac6dc8195142218e499591710b25221e316842522b2004411a476b8ed6221c461899f25e225fa461c76b133e24d441e8887118624e450448c3819e18a4a74880b10ea25b44e8895525f2276a45ec42f109d22de3ba8d0a913f1184233862702e236b4aad488b82ce05cca3c89ce85031e6c1404887907a10bc2ee85b71422213e2338463109d220e3c48859ab364caa427c789265618e4acd447b892e5b14a50950b0aca159c3a9916b08ae11ec1a8484990ce57aa41ec83d126a211417289ee908b1dac4cf483d8ed627bc4cf867f2e1e25fc0ca82130c4e20f43b5899f0c86119c23184650c564d244bd85b7142218e445b8d5a907b27bc3b5899f0cfe25fc31382132e1e04d450480cf107628244cf846108ce119450e85510a26227c8e2916310d626f49b9863913b60724508483b8f9e0c94ae548398c8618b4330483588c21194a7486291b89164e23384630f12164a413c3c5136d17fe10a846708ca17fc41a8240902b1ed4082824325ba20cc3c189172b3e1fe624b92972a5d1dae3fc876b0b7a28423b5c76b23fa180c24b926112021e0caf647f98fca28443b584630ff12046053814e8ff3125c7fa47b5892e367237dc7b50df51dae2db85dd0bc61dac4a687e58c76119c23187890f6a162a3b5c5dd142216dc31d876b0f6b46e448996f88f4b3364439476b88ce118c0ce858c8afb106c914457b8af617c42be475b867a2a8a065c42f056210440654739ac623302390c6d10e3746ec4c34719a56a54846fd470d88ca119c43346fd890e469a37dc5f10bde1e242c546e9915e183a36ec3bb077a0edc57446db9f9e3f5c2538fd083e701d448441c5ad62550a084c1f30211062e0238c290315023e32181c50a31015e363808f00ad004e32484f70c5e0d4436a83ff07ee146400982348dab086c4fc861a8da3188449f46bb884a08da35bc64125951ac62ac93c08d5b3c34349c69302e605e4558469396be05c45754011802233da348c0111b25028600880a08d1f004466e468b8022367a344c0111a3d1a160088d708cff00446c1450f8022143a06fc01101bd004e00880128cef0044427405180220142334c0111999199e008876a8be7004464245b3802231422c1c0111529071600881c48abb00444e9451d802223e2269c01111d11246008872088af004447043e58022236a1b7c01111050d4e0088d38825300440944351802220f2092c01102490bf6008883885f7004438640dd8022037217cc0110d15009e008802680c7018c9484233846208cc1f782dd8c021462161c43922e50a6e463860e851318b498442818f1a008a13ec5db23ed0976211943284b747d48b4914c83cb0ac4ab84109943e3a4a008c1e504fa5c6c0088109026a1a1433b825d04b60c7c18987191f9a3eec8079027142a286c3a1855320420aa471b82810cd605243fb94211d450a0633b86850e32409c807825d1f9a19fc77395190e7e0ba44dc427f81de18bc324812119dd09f60f2810900221a1433b8717204e0c7c13f42798b9a4f7a136c0ef29610796008832903c9097e8b1938883e7247c50f8da283cb04243e9411582a600cc0154109865a004200fd14d03365302008c01f06560042044c78b004500662a796ac8023)))) (q (q (ReplayFast.packedGroup 6 0x32fa4eac63513a927be4e18ca913de2e2a4f9c30f188d27be311842f0c6a104cb3a91f69387270c66249bd8c6a26f24ecc5e72005270e55089c30656331c4ec89eda38a311a4ecc5590872187cb8949c592aa32424e1ccc517b627146548b211542270c4ec89e593ca331a4ecc9d913b70c3c60a49d9995210b431b8b2113af565c374887a93a7153c4fa49c393a62a824ccc9c313312756217827c93a718d45ed8ca9188e37246b789bb082610448b38b8b182a231c07b86d1197d271666283111389273e2e693c2938b2c845508bdb0c6a311c1599167053526f62e793c293772f6c6239517198d26e63c58bba935f24bcb658358935b18b483c8235008e023e222808f016649aa16ed539230a4e0c0c2860301c2147416e83f902ca15724cfd5a30e120364a3a83e7299656fa4cec7230aa6549a4cbc42f22be4d024c8c62b288925fe509945492fb038c28e4975abaa202c4ba497982f226924bac8c91b1925ae43d88af1b19258e2078938871b10ec10a916722c60e34432495b86820f24a6f4115822a5a4a4aac79b0111253621d8945ab2e24ee43d88af2e3124e62e69254822b0f8c08a9150926b18a421d8a9928b65a4a47cc3fb20f9236e416891128ca4ffc3c18195125d1a2e287923488cf1abc23e44658b6e1f921f1c68b0c6a0f8c311846708ca084c2e688e6917b192409092a0915b10aca7743e387c61a2a44bc62f043613dc3228de50a56186c08c811d0ace009a445c4410c8e225c6f642518c8e0bf41284859a32627623fcc49d0ced1f969db94768cef038c079802687c717341f145eb81660824a71803f004d164e0c283432706143c0dd80930411132e3e487cb0f061c8c3fc446385620b0a009c1270025118632388c30496216467743e983120d421f1c5eb14220fa41f1868b0c6a11844cf861f0fc9118623084630c8e110433b8ded0a32059c00888ad236e34f46a688bd1a850f8e265868b0c6a0fa44f789550b26282431083e28b2718d4317888b0b250f8e1e283e2899717ac34584cb1422187c3f2899f28e227ba265c68b089218d4265846708ca187c47387d51ad1164e23084670b2519de323846108c637b4220971f0166146433b804b1fce16847f1457b881e1dd42bd844e917b13443f148978022146242cc0db05f91f962338465042a18dc47347b98ace07040c0930a87d3132c4bc861f099625e431a846708ca0fa42f58975099625e44ad93cf27a2258a2f5c7b90fca256c2f588592ad2258a3f2c7b90fca08ec44b47e58f72132c30f89788f7322f43f287b890b318e4233846310b11ee6265846108ce24d45048a170a9e18cc31087b902ce4b242bb47b98996285c31086330a9e118423287b90c9e2324450851301a226bc21282308f73132c50b86210c66153c230846501821ee2453c1af0372143a3f2c5eb0fca132c453861f142d229e265846108ce118c47c8167030605f44cf8a1711b615dc4ed88a711661e54aee4925918633b247cc99f124a039c06d88f8924b335411848f98a3a36e2461c11b1185236e9e688a31187045c01348bd8bd61a2c31987e5133e3ab430f915b139e26bc20a956913b622f4a1489ee917b31fc458c44106dd09262238125049122b6230846708ca187c41345938c3e164c2bb48a382364f1a1f4c21511cd0f8e23384650ca20fa446383e310d5213e2228eae87d3119c2328ce507d2239a3dcc64d2c76144a386c7890f7117ae2f5868b8996285a2f5c68b0afe17aa345c61f0e1917ae265846108c635346a185eb1a79164e4549206899b05cc46144cb899a132c2c9884f0c4e25fc508867f0d15213e2658a110b7a1c341f4884e912f256c10a870c90b310d43ca88588d1727f44cf843b0d151ee61e187b8900f1b9c3db470d88ce118c23286390f124af2265c4cb126a1c3426686270426119c23288bd114e21ac31e82e5133d1c364bf84cd100e1c349b58a08900f132c49a470d899a1c342db863f12fe18b4540866102ce1f3c23084670c4a15dc45688a311f22872265c8071412133438685b708c2119c31284cb115a15dc0b39279117a25fa265c8971162133438685df0b6e1184232889b1146132c28980c1019e41ec49d48b1900e225c2a58a08900f201c45e88b1105222b444d870d0bbe16dc2c989fd12aa132c2ab9441143a0c844d748bd8c4e1c342ef85b708c2119c2bb817112a9201e4bf862b099a18fc2c988070cc21f3c4fe85571439201e266907b01821c342ef85b70b2627f440389549133168c0114835820a51ca386c70d099b13344f7470d912e20d423085930e1a140445e87cf0dce174444c48bda0323fc47ae847f204201142648e368e1b198c3e7870d24761f3c2c989f30dce22642c985d113e522662308463127120d633187cf143913362668835112d133645e84cd112e48ec2ef88da899b133450488990e761124438c7d32e3515ee438857a913322f444c8a1c91871dd42bd48998c5a225c2c98925085e1a2c5089309118625541e288990eba251244cd15b135e1044a3c92cd139e24d40b98898928b18b444b842f0d1628449848955078a164c461915b135e10440b3889904da24d2492c62d112e198431f8835906a284245ec4cd1411225e2c989fc906b171445e476b85fa4c9239bc4f70c5608743208f59026251cc3c087372d82169c000861a8e1b) (q (ReplayFast.packedGroup 6 0x34a69a691e12dfd347e00b800b031d343e00e815b20992c762e685d5163934363248f7106a5215642a936686af00f434f83569a17174467bc7750f7933b600b849e99cf21346864217842e0cdc065457b877e17540b9857a99bf1734ab74cd78276540a4d9c4111365321622983c515ad31ce1e2896093e7176ca27887b115e25724f6c0f1004d26ee8e28c3084cb0994133866c92d725ac22849a78356248e1bd80088c2b10bc31191548c1b034438482ce88f310b447642af8eea05cc1574393ab9227421c5c78b18f9096e3c58c8e84930cd41db839283d7111c15a8425191207ac12481250a3a18348b741eb835a05f40f540219542008460a86150716096c3e7892317b64c045c584790632311a23cc10d11ee20b4405971b28ea32fa12dc38b0c2a008460a825b154232a44918bdb08f22e2c4c68cf7188d11e660a898d188e4e7c638862d00c232dc23c877b197e1dd42a5900a931b18f44c649238c2a269c12d438b8c2a008460a825b1542331c4918b8b071632a44dd8bdb0c7a27b466b94fc93db2a844918b8b0042305466380cd153232fa4ddc9ed056226ec9c68bda9377509497c8105192231cc0f2438b804230544918b8b0832185412d8aa1085e568cacb8cbf10e633b41c54923998e18540108c151542248c33f8bdb2722337a4a2c2b10e52043416149239952008460a825b0c2a4e7c63884150c5a331c550842f2b2e21cc43a887900c2228440487ef196e155c1c591c517b6336465f870901a21d2c28a84c102890e2e6638c4713760ac439492f90716324230ac02104b62a84662894513e6185418c8c1517164f1440f9167188e35bc6738bda9063153c4914615928a27cc18c894504b633140108c151542311c21c8ce717b6085430a810d1ade32fc41688311d5a18bc8db885318e22a04b0c817d066a19dc6428c9099cf55a44e249f3928a2a8412d8021182a331466389f319bf0c4462349f38c6a156439482b1130a4c1c16189110e1204344058cbf17b64f144be8b8a928b33140108c151952107621789448043096c01089f3083a337c3e79077138927ce010825b154232a466f8ce713e533de4c48479197d339e4d38bdb0c7a0acc8b3887319ce4e7cb028c7099bf0c2466f4ceda38a33645ed4cdf8042096c55089bb134f4be44e2402180420c94010830f198a2a846548c47134e2f6c31b8cdf19cf2e2c2098dc899bf2a846628ca9188e269c5ed8cdd22b632fa66ecd6f22ce231c31b8da6934f311c2158cc5134e32fc8ad8b8b143f188c2098635136717348fb49a7988e2a844d388ad1715269e6628aa1134e096a4b6c5cd12d9269e2a786212d5a103c16e8c708043269c1858cc5198e2a84010915b1716188c66e49a7804233145508cc70ab232a48ad89a7171500866628aa1198e32fc0108cdf17b6287c31b86211365337e8e28aa1197e33143108cc719bb15644a78c46804333143108cc70ab232a466e8bdb1b4a18dcb11840f28da043463888c711a6311c43e8453076224746488443004133764f6862112ed336e33992f299ab1e6c41d8022999b178c9a44c9ba85a247a644c4252669321621e83cf03720baa5ddc7150eed2bee1ec9550956319dc8db47e981c2180c2ae851d02c919b63f4866c93fb18dc6b789dba2ce26464638d8c92fb192463f862f00264b7c4be8cee84f310dc086827890771e2cb9a480d8f1632223f9c6370fe635ba3d2c18301e25c7a23cc42f0f4a565c4ed425b901a32a44e1847904b620ec5ed842d0c7a335c43995970612305241dd1c508f120361888479988e2a844068bdb021a11e457d8b20901b20ec62384791642270c2158839101920ee23c8c4704b6270c2158b210d9627f4406cd19171511e665489c304b611e4550971b0f9e26ea23cc9c304b62c84550971b284a04144c88cc70cfe2e2cb878c47138a1ca40df880d196e05c4a12862b06a211e49b391d30d0a03d46968f1a84b720ec6548ab117b610b45908aa1177618f412d8c9106123054acb887322ce458c47b93ff270e5194628c105032a1c8c614c7832bbd2eee5ed8c47021a2bee1e29502803f10b400f4ab19542270c5908cbf107632a44f68643115a2e2c97885b7078a513c43b881b138a11144d68519084606546388a9582e607b2517c7091a6520ee65f8aa113862c8441d8a95145d2a6607f871d1c892a5665f8319198e15441858c150e3a53ea517cbdb188e26ec159882d10164c046de8b8a943b0f84a17483b997e270c550867f284a2e2c08280cf1076331c50e8b20943f0c2c6234a1d819e50dc402880b132525564aa8afa94370ee46ee4a1788ee4d9a50ac7bf224117fe31685fe94271e9422849fd89ee20e44fe852b00261d5ca3943e388920cc2015c3e30055277e1f189de80130f8c00447dd87c61f72336c3e30cd9235e1f188d6913b0f8c44e48d587c623523f4c3e30fd11f861f187e0942304140ca9324941f10944d64a09a5ce073a48fd459266e474a084c109123d27e6a2c89f923a520362ab880c826f13dc9b3861b08e204da503c0852c35280e04290b4901b0214373880c93fb17a491d49fba33223da4fcd65d266d27be82f87e3241927963bd900a93a7108c4d649c3998a2a844f78b21138632a44e989e493ef13fcaa449d78e4656a24e9cca9164210bc31a89d313ae30524e9c0f713a6) (ReplayFast.packedGroup 6 0x16a62aa85a9193d006630f93cf00311c3e2a787f28b532f444cc8b828ae3192c2a787388adb3fcc80284a7096a3f940228e2a8a67459c8b1852d91ee53949c340978b9e2b0202ad1230e7a449a01dc03b00aa178404b405580aa187c2e6852d1b3e296431b86508a5b01542e6801b0076535c54d846910ea232432a855314f629bc54785238856559a234c80b1492575453e437b8a6641020faca412baa29d209cca93201d015601d80550b6e3a1430f877b206200e4724877b2062178423485b707622e8c0fa85550caa234c43e813883eb1dd463241b1836207d4253929e83eb3fdc2608e2883633f8c7f484b51c4d04e61d8845280ab3a1400d813900aa19142d685670076148c3bd9031203222441bd41398ff63a143bd80550076006c24b849b036240c40fa81390a47064410582a5041104e680c8497000213dc32288950272148c1bdc56d1fe107d68189019112207d433986f30f5d07d607a870f0a5906c624b849d0ff63a1401d94d7036207d44ca878306f6155480741b18076535c24b849b00aa1fec74281b10f060dec2aa85d722350dee30f8c2d0b9a50fa09ccea302723b9c18491a2827304e480741f586a203920d8c0f50c8a35942d785650e1e4b6202ac01b1d0a00ec2bf81bd036240643bd903100aa40041bd85d70d2e3f840fa85711e4101562d48054912b087cacc4891808a013c10447fb9d0a0b4424b803b003615fc4488d550ace1fea448c4970afe06c43fdd01920020dee25081d9015638dc02d848f112a1fec04692bf0052064479042d195263a14807403b8036192c0c6803b28321f64790403b9b46125c250801b031a192c2bf80970b6e1f646d38f2120020df49e78ae7111a22448de837b007638dc02d92691b7a3794082900f0c3e0b442ac8bde8077128426f84e31fe24084807803b0a9e504a6dec64b1b46025c3ec801b058212840c68f21092e4004573888d04e2587a573c57f091a123c361806515cd09c68ec857304e23fc482a8fba9b5b173c56440978c961f6404b4da38c9617b400d818d0c961f5c80c8da31e41369e1ed80f12965368e2e58692856f4aa402286da81cb0adc07280269b3f2964469887d152210b4ab38a7c945728ac5164d9d878a573a6c9c547201d361e31b9430824b1f8c82f823081e3049407847af8f5e4082029c8d310fa2ea4215805308a11b7601c9138824b1b740924ae78046168c7b44125878a0f0457340f18dba2bdc1e18c4e80731dd4631401b81e2192c3ea803922b6597c2e688310d0e04941e58341003520c62e6864b0faa361a078c03901e2086c8ad88309acb180c77a48318c961f54b2f8d3d2a0e1c548c381248e2b597c69e932f0b9a18d43288a59118e458c8b387150f06125c9ff9387032a20c269ec5cd0d0f4f4454340f181e2041432587d500721a1c09240f18b9a192c3ea8d87092e03c41b546878072456cb2f85cd1aca0fa2078c1050072456cb2f85b701e234f41f4c6350ca2231c8b388f714b103c6b6480f106d7192c34340f18c961f5401c80f1024b1dec1d740f1820a16dc01c861f07d2364c07880e10942192c3ea84250afe0dac11a81250c061804ac34d93807206546c98d9e824b1c540928d9c86d700442c190011ed201a40398e371f9a1b1c9159225112a3f843fd836b0cd63eea1f4c3e90ef6192c3ea8039075f487481843a9875e0a441d443e9884a08c401c861f0b6e041435d86030c020fa46ce87830b6a06546cfc2d114b1367631a8651118e4b0c21d8e4914a10fa60c083e88e2f0d041d747159c925bcc534470f8e2a1c3c17c42b7856e009a0a1c1430ca90ae615c871686c7000c1b14d9b885e366621c96ec9b2703846c94d9786a2159c29b96c4856f0adc97f4d9381e20bf26c8c5552cb502fe30280be9b074b846c1401980322bd42ed93d118b1362693a87e49b075b142da85b70f0639226b8c5370b6935a62e694549acf103ca694d5b91a621f4ab349ed8376356a0d4c0e113d900e60d480390876192c2e6861f287e4794b2393df0f061c8c0ca810525a249d4343c687012d06a601c86370c9632240d4918506864e0c3ea861f0c0218140708027093a025c9d985b728a506a630f81a890631c8c96841a9807206a421d86370c961f543bd9031012e16dc328943f11a621f43d384528353456c0d48d6f061230da0d4d167118e1b446514039835200e45e485cd0c3e5154469887d289e2b2a0d4c1a9007220c44fb93cf0c960f6c3ea948b15e920c60d493cf0072192c1a683db0faa3f841df83b3160106a601c93cf22b627dc32587d507b606a2407d3d1190506a63bd88308033187c207842f0c6a006458d817b877e173c6724019881e0062092c647088e45bc28c81c10249025e2e6901880a7103c5db40399a7a32240ec915b0446192c2bf8d67176e06141a193830faa3c84070802700a606ec7b481530352204c407817b005a00e401d8e371f763fc404b91da9acf2f2449dc93b2c09359630f93c9084e4f2c0db864719121ee48c281852706180c07085eb004e16dc03a9587287d358e2a391ea9ab706c40134d4d8eea350e9a6878b076e4aba4fbc7b92a72134c1a881c705fa0adc4fb4d3d991234e69e483f9279606dc093855d120e4e4a418cc830c6a34e49a6883118b934e63ba90c28037109400d4d338c6a273a695c6352781))) (q (ReplayFast.packedGroup 6 0x18d42e68651118e2f24722c43b1c891a5600c854f2c661a5409093cf1a791a562e69633265e538439186949da310e432596f323ca4f7cb238723020a06543c18d890a7d3b262ed89f49c8b125c322916722c6090c1208105032a538497087232a3e16d255cc5cd13eb4f7c8f281051c8927362ed91e48dd32614174c6e9122d006600c82e913ea2b92343c6230c422d42174c019186d014e23984cc803300644fa861f00a61fcc343832d1521014e1748bc88033187c4e682e9003210ac31b8653118e459c12081952c46041432586452d3e014c6c187230f06362200ccac30c4218d44a786531592234c43e968900322ae24e6c2e90c6a2c1455f86450c4210e48f386531b0e1c8c463810529c20534b64946e80330c9c00c42e985d2273461a8ec92cbe562cb5649cd939a27d417449cd8c3e0ba4090932f160218d432988d310fa5ab46b3841315ea249455b42e985d230da343c94f19590ba6b1982e9279e1a1c53f89cd14590ba6b19864b02424cbc3ea843923ce1c8c77e853f23860ba48494ec9a79e1a1a1a7c2b1069d3ace06c8a5e9d534f4463d4d99ada62daa694c3bb269a2b4e8ae8ad188224822492c6470f72249407380db11860bf412549258c8e1ee4503892505fa230c05f434f8832084c19a834e940f108c0c48230939b176c49bc635126d1a1e61a89cd15a22b4c0688d990c421b44a1e91e7119a1c8c4048141020a34a450394e10d0d34a63c58af695a7273463d8d2916092b465698bf91806176cb3749cd986a273475486d1118e458c4fa934d15a13aa64fa8ad49d4b3a94b578ea89d5f30d41984ea58c423a92754c9f515b53a964fa8b1a817f45bc1fd80bf19dd3a862f687e48d1f49143474e9fadb208aa747d2750b5d3a3651a9075150d3a1636685aa9c8b1c8ca704d718c2235c271ad0b9225d388621e94969bef10e439485db2dd137c6310836a9bdb1ca481e4dd7954a4e2452c4dc5a50a419a616ce6d1f3a076c7a549b1ac5a26c22d8cc2d0b610d2e4f6834a9b7b1b1c24a4da7887a28526d1c4970b69367e30092829b274154b614d318ce646aa632c64b0fa131063d58022986b0c7400c4c2d8aca1e625ddc49725c500160338004974705cc78e4afd8c8a14640e0835083ab07547038e2503d238b2573c621163520ae31b882b1add2a4e2e58ade951f4cdc8e84a7b8b424b8a4a5d1a32cba063a418c6172a5e000238ac5590a9e31021a5c5e11aa909de19a816f2c1904e626484bd1c8d006e0e0834a8033006c5488019061e59b400d81390c3e09dc80785550c6a173432888c722c6327caa38723270e479421c8ba084ef04e430f801b279e09dc2aa86872a8e1c8c2e686959b324792343c5cd2d1909deb36900e8273006c30f813904ee153c6178279178109de09c801b0b9a09da09cc61f2cda006c9e7900f0a9e252c63d401982721a1c2e6801b0c3e59b400c864b2a0e35ac9e8918714fd1a1eb36801b07d30fa4807413980362a4400d85cd027209dc1f4c559195909de32a88c722ce2f246b78c36827359b400d81390b9a406430f80190c9609dc2f683e92a8e1564391903d18690fa630f8cad129e30da1b5c54d129d0b4663d847318f104a6272804509d5006e0948019003635b46b5918705a104a600d830f1d09039644a8128803703941b585b70036187c00c86950e261a1c38a863507d2194408288c71dd2458c391938714b11c561a1842127924f2c1fd918b06a11a1e1b586950b6e006c30f864b0bda34f43438de48d2b0dacb3686950bc2006c54f8d9315351a561b585b70036187c4188d3d0e2a1a1e9e7810507d1039609c836b0b6e006c30f80190842191427b82d106824f3c31a83e90ca204144638de510620d0c52c93b3093a211c07242d186d616dc00d861f0d0d09de9e583d704ed04e61b581390bc20b4209cc01906d6192c7428139094249d48008ae7111a47641a682c104e63eec135926f0d2a3fc426e902093a311f43578d308ff7125ca5045f78bee36322d4c41315fa188c2d4887a8f5f104c57e4731a2c61f0a333c2fd2725006e00d8413085e47bc00d86231ad10d1636685b08037006c1a29719118e0064333830f0e622d62333c64b2a0e458c33387d91ad6461c30f85cd2dc11ce6aa382ff1bc90d16b8c88d310fa231c8b180190036187c2e6873884ef049c0968421068617cc013827701ea533c1b8947d068a2eea333c66717211ce6b59878308a60ec49e8951116e91cc646391671ade2cda333c98516b111de2e68ce488d32eac138d5d5165d014e31a962e8077175c54440198076006413884692a8e1cd46f281050c96187c3bd87d5206200e42e693b500a65152138c03b00321c4c27b86450c96087423484972a8e1cc439987d504e206dc2f091b50b62180c309866708ee14a2234c01b0e7211a239ec5cd2dd51ce63bd801b0c961f5439e80390e72327a39ec64b0faa1dec2e6873d0eea40c239ec61f2cf22da239cc555225516a64578d6884e34f3c1ed80f11fc100663bd966d20624874b36877b0036006481882c10b52128424b90010b9a40642f08ae7031a22341388f208b5316a4807401980360064234c4690ae32324b8c4019acda1dec39c85712cda173480c85e1003115c6b36877b0ae21ce601c90308ae3006c2e685710caa234c43e93cf085e559c5b489d118b1) (q (ReplayFast.packedGroup 6 0x84c4b84efdab12320a77bd689182936163198d849deb0f2499e4ed9878e0af2434d33910d13a8600c8cdf8c96337a2c8c4870b212be60b8817316c50aee15d8a5c913b1f9c44e4947928e00642ed844915f139262e187891c9132be20789d49787232c3f685c30f120f0c98e4af98c962be2587ca5f28ea29024ecd2432bfa063a4a7c75d0211251e4a3894e93771e5497e494f803200844a7854f0b86192c4ec494f8c42006401085c30bae296431a86210ca2231c8b191c52a4629c24a3cb0f0c42006431a8329129e251c5e1854d1376170c32688c722c626149368ea0937726ec2a686350c42192c4c28917115e11bc3264bc3992e56346534bb9922646e48c649478c6a188476c854d128e170c2eb864d177254dc46349479786251c63e494f86522c3c00c95890c6a188476c854d129e170c2eb864d118e458c4c283131741253e2a686350c422f0c21d8caf28da253c6c391e70f06231c61881050e46459c9ff81952bbd3b665e385d7194d1ffe3f087fe9d4b1e54a1f4ea1a38a3092587c64b00320cbc2ed8af98faa55ba4e5c79b0105175e21d8dbe83831e24b7940198c3e09f46b48ea5160a006461a8ad5082228c4217845110e6458c31a91f72d5e16dc2aa84cb161d0066750861f1d4a09f46b48b05085e006457c878b27a20eec9a6943d0bae59fc48c887d139626dc0e040199d4a09f400c8d69160a58ac1868ac3129a2b52764c5530ca93a967528ec904fa3b6276fc411081e2fba76ccc351db13b26752827d1d923b664838ea98c3e2752752cd6904fa328a55cc41108262d024e5c27d1586272c21d8ab8924f249c32a4a95876a2a526d6c411081e296a13ec019238a09f26c1c54f2d5d09f66c1827d159536265028ada9b0718dc310864b1b12231c6d0427d84fa360c7548dac9b0735a476c8d83186a3a926b4c311003109f66b48d83186a09f476f8ea594b2153c7528bc884fb231c8b191671b0630d431080190c6e47d476f8ef50a9e10ec9ff88f7270e5194628827c94bb110c914427d94ba09f453f4ef58c963b7c3ea900e9dcf49d40434ee5946e03645254ee3947e034459e4edf863200626b4c6211ad1360e6c18edf003218841868ee18c6a10bc13e8b9e9b073b7c6c18bc89dbf18dc310814b1db3231c3258d89a2c651943c193870e46459c9ff819511ee04146c480869daf104c59b4dad8c6a36b2764c30d003136b63108dac9d5318dc310814a9b5b51b46d686509d430c6c00c4dcb88222ca26c1c31700311f162a687c494c318dc5304d81a8d22eda6b8c5cd126d1f1631a8dcb0f8929be2a6854f14dd2f563848b909633066c1de8d1c960751d406c94e694c3173ca5349f58a8e153c5304517887253ca05cc0b909fa523200cc5171886187c28b8b1b0bb6145c00c95fb17ae4f3c9e88c8a8033145c00c8a9e8fe7183c464880b28811d1e0e4892e8033145c621861f087200641728d830a2e1d1c5ea897f15851d1e6c185170e8e2c644c2894f122e272c41988af16051d1e6c18517087225fc66145178e8e145c2a78a710e8e145c2a785470c4228d454d84970c8a10e42ed89cd2de627d49e887230f0629643f98a868e8f145c2a68d83189a360c28b854d0a8e188400c843905ca1d1a581c637086e090c1208651020a06546c047f390625384a979237043a07246b8474799762c9c7648bde8a2f3aa43f98b031d4203445728c4d0e12313431085db2dfe4ef44648747020a2284391851709de51da750c7f31d4229c2581c7f31d4230d45f447f380323a847548c350c4218d44a78aa50fe62f7c3238c1b0c42194c466880901a22c0a769d3d118013b4606895cc9d530cac00c4ea19b06192c3e8900e9bbf125c0434d83865e00626c0c5b72b5d025e2eb809699331c2456d4c798e122e7a617c70918012c8e32585cf16452a4e2ed8a92974f49147774b1386462b7a043d16322ce19149d993ff28ca18440434b03828228ce082956a88c310e455d401988c200645198b1a920f104460841c183822aca029c5d300a50abe1e282ae8d17003c345468f8306241a0fcc06503f10066280801886db49fc3474277882e09da1b1c36d06c52bfe2dc8d80899b1754266457d887a15f20a8c43502a12b8e316806095bf30d401044d589aa4c32499c4d51265257e221895e8c17184c305439588620e52564c42d1bbd268631f89a083f31b1c0fc4151833e0542519c3c52d525c624e5cb0f0aa62c624bfc7291399006600c84610bb618844bf4755885610b45d340198c4200642a3875513962b7c56085cd1da1272e00c84610a8e153c2a686210eaa272c1968a23085e2ae24e5cae3162610ac55c8ac88eab188400c854f0a8e11844e58a35162a125c21786450242538429e8d830e4613fc17e91e5013a16dc3aa84ea939700642a6854f146604849978aff13961182544cc3514c509f6208827c8d2b188c2098ce48bb30efc2078ce488c31a542308a89185e2f045828c990bb210dcb19864b27be591c0828195139a5bcc39187831d412a2600c86951511119631b8911105a2324a32938727fe23dc32887830e46065408284649513151c64f446180321a546c88461160a2a2c64c85d92c6604849978ea888c3006434a8d912c66151c5448121265e31e449e8b028383191c0908db9177633bc0e080e708c11a5665196330d2a) (ReplayFast.packedGroup 6 0x30647b8832d19922e3c10981e50a2e544c082956c9ee3103c5ee842d089a21cc8b1832d1ee20c4c6254f71a7123322541d33f1506053a7b7c44320f930a63178c289ed718bc44b4f67820a0baa510c329065a2882791c1391e45392e007800b03ad04e672581390a29392e25b84c3098a392a7acd0131c62079c78c41e39e2a3c0c0f18e069e4f3994b2c84b11ca93c8eb728e629e3f013c2404ea380f2073a724c31f1a170cb438e47ffa92a431a2d9c159244d0d6e685917106b5147602f87ff022510061fd840107a20e920b2d3cb0686230a08dc51d0c06180428c824b07f2046c46185b302c936c604d851c9b531064158968910e60e34313841910e621d48b3880b11ee4ffcb49822900ba034c06289a69abb21f4b444d3b90ea5a22685c6391e3d204e1eb90c883570294103415782ae10ec31e96f90f9206ac3c2833f1025035e38580d697f710645fd47198c521c6267bc5d519ed3266052917e905f458c4288865105e1f1a646c195122a418c42995d89853225c96a4bfb8336205e1de88169607578cb024ad58c8a2252383c7070cd92b262178ac895a704146ae4ad1885a2b26af89596934f05b44d3498b87ae081a44bc0ef09ee225c4c5425189fe094222ac41108a9064eab2819329252ace3c492af2a452aa63cd8c8d0045035e06b866c822f045c052817f040d288618f8a209507047401349b788324f6206ed4431b720fec0d681b30a3a037499f40d5842a104c21789b710ea373431e84130c5210bc4db96d1159234d443980d502a6459c015824291f3100447c4a2582924ba2510d60f0e3a36c250ec78d2aca16f4459934e841720442f2820a82ff05fc0c3802694231784ad749fb8ac616f445b49df84ae09644324461887611824c6c7890ac64a243e647e7892e48dc4bd40098fce002248ccdb9024237d4974930f25c50bf641c862d0c86510c6dc81212b120fbc677823501ce036c0ac82fd2aea1d5c29f43e18bba13921efc3bb26e6246443e891510a6244c431878b24120f841ef957114220e5a4c4c18109a5201eb7c87890b8a244c3f6880690d3085431d85bd0ac621a24acd37307762b4a22ac45526d12546080814e917718946ca40e1a712103c1e080e088ab4fdc56840e192b22462065c0e101960c9422a489983e61502424cb010f2a2c8222ac0cb164a03843e7845515aa0cbc5189301156603fc45d44558f9e0cbc98084548dcb1e2459040cb81c20c840708315019517e66d4891884d3108ca3c81810a1e08da10bc5631091032e59280cb16362b945868217146a22b455b4217842e2b6c51a862d01a210acb44887310ea47f48b188a12a4600849e785dd16022c54312878b0a9611cc3e485f90a25085e56d8a35131a2b2a065cb2501962c3456d8ae5163610acb4495a310e62adcac48db922c64bc458095230f16226459040cb964a2c6c0658b0d15b62b945658af5085a104431e84512b4621cc55b91630c5a108ca9187cb28f241e459087230312060406d93af004d032e1a68b0d15b62b944a88acb24b608541e092130c7a58140658935042e09a4ad48ac9164221cc43b833902221cb43958e450fda06ac58a88131a161b9446b493587660cd406548efa2e24d72470c5410a7e13fc24c858290071064581445581fe115475147918c525a4a3a4c2a90d771774a7a43938f160e4a28ad0d9222612fc73242cd955e05e457440e1964a0b34070445588aa03440678aa888ab288406c8a24859b2c6c59382cd0e3a32641948a350aa2401a166cb2716360c8c51a8455159619fca128ab7020a0b348e28ae5286e200c402885110162874ab84455946a545c1858ae4859b03040679159156d0506067943708aa261a070c8e1164e2c6c5868b25028203841668acb135a1094b0842cd946a1544217863d2a2e2b941668adb19320344acb88f313f621cc391810522ce458c9ff9465032a30a2166c9891469050658d90af0e3a326449a40e196022c3458d82cd1596584451a85510bfe2b9439495530c5a1aec07080c1100621cc47781450282359c229874900fa041457a83b10dbe4c94139866900ee0ab2166ca3516361544580842f0c7a262456d8c9901a2281447989fb10e621d439387250216041c8b39163109a22849ff9465059a14540d0879113bd2626a8b830915c924d63e9902691c323845938b1b161a2adc592842f082653bc51a95a315b6262456591d7279e2b9449a8b20931318f44cb830d15c924d631c899691c32c6c4708b0d146a262455b48e1926a2c9c5868ab7164a2c04217841323ae2384572493596362b2c49a843b161a28d4a778ab6926b2b2c5808b27161a2adc31e8413126a265c06c8ae5061a2b6a535ca0711851c5638a8a6a905f1e0c69d45f182e205cc5b043078bb60f1418345c38b8618d421a8795137617c4a1f458d8c3e16344a38a83003232fc6c288c722c6330c4c291c5188516364a38a830c6a00645fd85f12c6a330c65f819d1256170ca6e882f22ce1c8c39491b9118e310c2c68655090e156429f81232cbd2fee5fd85d7128e2f5a5fdc019128e32fa541c61f150526ee936819f13752a0e54189470032392465f4a83928e006465f8d85118e458ca918ca30632310a413ca83019a2fea283c50b0a0e209a4b8c81f12e2208a78fc19f0f2a46324b8c8ab12e13c1609092e892e3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb9408b864b065a1f64ad6879b05ba18d421c87c9122646e46dc819528860fbc1fc82f12b5a192c2e6913b0bca07dc0fe81fb06e21cc482a829f0496164427442dd8f120e2a125c439194e32841308c04838f046c07482dd049651c40e3424b85ba188c21c824b060b30d466f424b87ca10e431a82dd0c46084c52f84190562147401087890b82548c48889130ffa46e4324917d0f3629fc1eb86490ac64e8410b858b032a0e041c484ef090e092c18290868a3b0d0c0db93c909a60fe41f7884687cb0b7421c83e509b62b7a1f2c43905ba0f9401084db8c461fe21f2c2dd0872188c1a181b707ae136c22293cd27c60f942f98783013e4dc4a1f44db8c6a14742e684da8a3b273c5fc42dd85ba1104a38888a85bb2dfc0c294790c0245f416e89cb00410b7621193c91a720fe4423411b81d2046c16e82e50a3a163412e8b7e85bb046c07482dc8e8f0ef4aaa42dd8e8e2c343a38b7f05ba30d43a8474788361d1c49b8d690ff62ada49bc4411117008421c86352656244c8dc86491efe14623e2c7fb1ad11d1e3e296730e8d212622083c72c724f1a16ec2dd00411d1e2c6841b0c961d1caa887fb0b9a179c1e380210f3658823a3c64b05ba270c52485db0872163442484390c6a155427b861f23ca1944b798723118e1e0ca9791630e8e48f45b648498c8e16343258655118e458c3e18723259649d488d42dd88720b7430f8d848f8b192c3e887c48ff718bc540888b046d1f162208bc48c2f185cabe411b823603a43e2858d0ff51f1608d80e90f8a1fee1728b0c8f8b046c21c8623117a1c8c4e645a9946650da2aec55920964f1208dc11b038f00840e0c5c10c46070208dc0e9186a046c2e686232de64f443c18c0b0e8e300208dc6230c6a173432893c31192202ca208a3481d3046c0748c2282cb1c8c45e411b82ca03a40e3811b0f8a1fecad6855d036618845b385a916c51fee0e382f102351f160e3811b02ca03a417887fa8b5317043c487c482cb0cb40e3411b81d2071c08d81650b51046e0748623023600642c68aef0d1717040e0455d96c206ce0908649288636e41f781ad0366143c34580bf0ab91fee2098635132e31acb26831f17e91a1ea2183fb1b72511c99f8db08b5331b44a38af484c318d439487092701059613f8b68823710ac08d80e9038e048432492a10e46104c31181e923ca05562dc8aee8237191c20980e9038e04d411d812125421c8c0aa831f17ed03a60e380e90b5209843fd811b0d0e2d4408d8117169618d49a68917115e05945a985c1126e15341968b5682cb046c0b285e11ac62d3a3fdc5a90032163457086330f1221244f342618b52098408b95ad19a9098600c858d04c21fec57045a984ba16a45ac481382e22b92130c5cf0b722b82074c1c704c2204c06ec0dd013603a4a23481384c2046c08b8ec92b5a204a764c413065a098408b8635132e56b4750c79b1d42008a409c79b0892192c3ea8ec916862cf43c483bb10253b266948b74822f4f341e581b51146045a3e2c7290f893a863c4825a9093244c8dc935f1b71098618f84490c961f54750825d2ca20982408c5cb1d911cc6210944301ba0fe4b6b42f1ab5a04843248db9035a06cc178451d956e249459095891b722c0442481951f61046e8c2938301ce036c08d416582ca061c0b281b701360822178c78101be4a84408930e84c31924090842b09ee150439182f082ab188c21582b12d122694439887510a2055440592532d2602bc019826083d3188c31a91e52b521f0c0f4951c85e31144398887284c30bb417882550a390556109815510c9071e0e38c2304c2071c53847fb8ff651427bacfa710f509860e38fc104c1282e2e08a0a84c33dd45ac82611eea2d642248751004251845724f758c2a2fa2754c7fb2ded071e0e38a7d038e3aa456f8fa515fe234c43e8453078a2bd2754c1c71f963aa4224925d124221ec4578f749d53071c224925d1d522bd27e5c1c716d2188c8ab8bf69f8330d401086330c3e3e1432887fb8ff6231a7ddc61f1ac247dc2088a389f0b17040104f7f832a4e826c1c61f0ff134f601f924e99bf00843fcd6f705bb57bc46341c78ff2071c66f82dd15be18cc4f98a3499bf1fe40e38cdf1d5a55a4b2f8d3c99bf071c3fc84490c96299cb44875110f63e9c4e147f9838e10ac52487f91f0a2b7a3fcc41d14cd071e0e387f904c34614300917d1d5a187c9c184490c960b74aca87d507ae0984652962d0046473caa28c011b06322a3fcc1c70ff22b7c7bf83b108a621cc3fdd16313cd1fe60e3842b2ca2114443991630ff2279c01047f9836e10acb28845110f622bc43991630c6a1f2c391861f1ee2194c2db85550ff62e0c8ab8c0e838f071c7dd475180324ee43dc801906a20cc477487510ff1071e224864b0faa071c66f4fbb8892192c21587d51f7630d466f4fbb8c6a17347b84fb98f2a3ec693691712811098698f958304c13e9e4578afe92af188c20989569f4b10ac7c28b691eea55a4463953718b13e1631985b91ac13dfe319842b0c3e16e4b798d610f061e549f18b749eeb1b444be8c6c9ee3594430f91f69ac3188c6b041c780321ee49dc80190922071c26947f98c5e191c27b835125b21fe429e4a2194420cbc3e89528944332ac63a83c1063e3dc48e28f71144209fc2078c4b241221cc428916310ea) (ReplayFast.packedGroup 6 0x1ddcabf455d8aba03b22c9c4f70c8a4b2ca16849b05f70bec96c455d93e60062076c03301d203b41948bd71d5a270c61a8a59173e2cdc9e2880b0e790c1e5ef8a59173e157459b430197be25dc52c40ed8066092c0748301065e03b2180c0e9159603a412580190bb630d420d8a59173e18d49e18b370436187c49e96f3207a2ef43c18723087a0d041ac8ee910620c02076c61f0b9a37b45ef40338066008434a8307049603a42c9870f0ff62f6c190863701da3054b268b8a81db03b460a842b0c4226ca3fdc947158a18840108711064e2b5a388c41112711c3e0198ca88b2700cc34a8cbe8377163458b40338e2200cc1258695060e06ec2c987fb0c421c3c19685cd086e18dc7dd45938032252400c8343112e1884387958b127106ee388803304961a5418381bb0b260c9c30f8ab91271164e31b801903b230d455c8dc9148a2a244948da8837700644a48019030a10dc31b8343120e187c6e48a9f0b264e0c2db850f19ca024c0dd83b1040d00ce34a824b0e220c1c445861f00661fec31b8d8d16fe302c46480d919f100ce30f84370c6e00640ec89e116ee17346c695fb27be591c46493d1151604444058033063e300a4a4c0ed15bd222e30f8019086e0d0c2e695fb27be2a44082918527062524287471181d2092c34a888b0e21252624e92e291172f5cb1a89bd166e59345cf84210b9a51549e889ff11922ef41d8880b111625224decbd700321734505859301da17844de96ef17a1282e61a8a59137a35fa388c0e917911a565058711060e092c50f8a2f004210dc5068b8b1a321a5418f8c14945f18dc3258ead163a187c32888d310fa03dc77b4a1f941632a2136c62f04da03bc547482b8aaa20aa50bc61f2ca24952505c71113e7191431b861f1b42279e29988c6939b02cc0134711860e092c074871117b5270e3118b368e231fec2e687108ff70c9c56f47118e222f2431a842b1ee11c4675685cd13861fec13687bf10621c4422b49c389ee191431784230436192ca8382370c3650b43ea85650e66406422b82fb142e17b24dec8d310fa5a245cf498ba3ee35846e5491d8b1a2b123f9cc0b161a1fcc5bf47fb884630a238ad62d206d0c1e38a824b01d21fec48e8307137a262c5c488cd8b9a23324decb790b9a188c6f68ca6933b163458343078496247407487150ff626f418385cd172223363119662860f173421b83072cc237b2183c61f0c6e35849da83072c8e19440828ab7032a23345088ee90fde26745c149bd995a17341258b7f134f188c6f6498b8b9a2574125491d81d2092c38a87fb123a10ac47c8a1f1669257630f8dec923b03a41258bc711f3187c453c5cd1bd91fee18f87fa90d319149c747fb8ff621a465488a727063ab40608cc7182a28bc65f48a78b9a10dc31b861f12ba47dc469841110fa32123fdcbdb10d203b43fd486990d20d0c44bc1852706039c06d850f13da024c4c548698846006496a862f112e09b4aff88308ff7097400c47159d5e008234ac42d0c4618dc2e68d8d276a1a54b2388c900ba0eec40580328cab10b431b896a8c9f188c306424b8496308a306cd472ded170e2e585550c9d16460b387fa87bb29bc38a41ab830a4e0c45381aa822b188c2168637118e23248b3880b229e0454121424b849603a41ee85c287cf22a443443dd97520f7419785cd087629c431b859116b2188c9e187f907cd164631b83d504364614303861d0ca24f44463859118550f762e683dc87cf2b7c5f443dd86522ea4626863714e2156432a88c722c60f745ac93c311f22fa21eed1850c3a0f7421e93d118550f760c2971f01823ab462191850c3a181c10d85590caa233440488c9109a0f540a2807d040e0654b238deb07ce0f74615860d06820b4c5f448f9adf22b7a3fdc3d5048206540d545c38b9a1fea0d0c63722ce24748a782432da234d40d085c28ff7092c07487fb11f230dc623842d0ff21874311918516b125fe6a08937918e2bfa47ccba114162e923fdc24b01d22ea431b8c37085a1fec21686370686061447c938301da187c06d80e70a1e2fa44f680930822081c1d88ce491f330d408d8be880671064b6d80c5045200cc4d3488b84e6059c15e48499a8e5142423c55919f51fee6b08b588497092c61145c3806600aa125c0e90b86092a3a8d6cf15a64f7a2e1cae50b862ea2398c43d06821a2e1e3907c8b8718dc83a8c2b087a0d041e3907d0535164647c857c849703a461b8ae51752070631b89f28237104430f925481d3046c07481c104963074a388491aad23352125cc3708824e2c325954c8383092c17281c08497046c0e08c2304961634572424b8c96092c4e18ae50b8630ac2488b590c4635d43fc88c907ba460a248c8490921092e20d8c350ff629c45ac8ae5137a2fa20e0c11b01d230da08dc1c105ca046c0748c628383070456f824b186a55a44e541c18382046c53e41c18496046c2c894710d161cc401081c116d11cc6125864b0fa22bea345c32b0b21179606780cd17dd1646125811b01d218d4324859118ba18842a7917d1ae2313a2c8c97d0b9a2fac9e18b5c8497092c26dcadf07cb187c345438b89b62d721c4c43912fd092e08d824b14fa0e245678d3315590e262ed863507032da49e18bf68497046c57a80e90236318c2c681c78c92107c43f80132ad5046e074811b038e)) (q (ReplayFast.packedGroup 6 0x3a4217840f12d50d3e9368b5a836b49b48ae8d668137187c8e280e90a06575420b881f1016458c43a88c905e20d3c57f80e90c3e026c2a6917d036a18c432885b71931026e9e48427036e4f2c22783b10c6a4d44a2a87830b6e2654107809b118515366b3968917f9140e17291c50c3e0bc4ad695890a9a2de45a98b431a522dc21a7c2e5022a140c43591c5288656b4ac4842719423014618834f18f921ae07494d718bd140e10986330b72158c0d181792b1236e40ca8fb918f62fe48fc881f1046202c43588ab1192140c326454d834618cc2dc8121288636e42138195127221cc463864d1f722cf449b854d065a105464b8b7d12622d5a49cd16311661f0c6688723090e14fa49bc41516a22ddc5b7893187664822199c3b7066524a63ba83b715651eee72596d5239604023dbc78b0f75068e8e280e8801310dcb2381a327be043c00496f2822b0d3408a80328f1f0434765461991f61eda30bc6190c2d00263c780089023188c33ec4370ff10aee65481a51905055e21183d70576000c15e4115a38a055c1438115030a108c1eb867d177a47140ab88110b9a2e7c2148daf2e2d0aee1eb842306820c0c15d935929da009a408c157238a0c445e4480f8c6e194c3da89f48cfb0d04afb895e83570f2c0d541578b9a0454143867d0c6e0a1c30f865102ae2044463467d862219f4a6882848cfb18dc143861f0ca2231c8b3843b287e4ffc3c181950cfa203a48ec60d1809209e30f871684af153483041a18c46266421681a104ae0e32408c34107963dba3f9d6f915410a162089254822b47143f98b9f0fe60a1430f8b4914ce0c5c60581150636306a08ac9ab14ce0b8c08a812328aa5c0440885b7182a1ed460747f38fe61734142861f238a296418b8bc90e2f18d438b40098c6e194446488c7042a591c9ef8dcd10ca017400447f38b9a187c31b865111a621f414287f314920c5c5028b7e8fe7173430f86370ca2232440588c722ce0a1417196db2d6a034c3f9893112391fce18b86370ca2232440596db01a65ad4463916705c605b43f9841924a91fce4f58906887f281443986450c6e5abc2aa85331c8a2e02142c1350b9a209c3f989290c6e4f0c30f8651118e458c21f82872df20084b7082851ba124a630f87f312b6055a413c61f0fe618dc32888d310fa24a45028826925318dc4138999169124760b68907a7fe00ac47b482796fe4f0c60547f3a38a2cdc1008b9e8e2f10bc4c5468b9da259145cc42bb84420aea2c4cb0f1515160e067882687ab008c7af85891fe507060e08c35069a00cc32583d52a0e160c8c3864b0bce17346a745838382164456f43d583820d341858032850f07041a68033061e0704210834d00660ad432587d106160a1c56f95070b2235ac52e428783820d341868032838307042c683d50032173414344438032360c48e41c18b9a0702143c61f159610ec372943e8383070430f83d5069a00cc56586370ca2231c8b3916327fe23dca328195020a1e0c3458b0d142e3aacad98583050e187c9e88b008383176c4839075088607044834443920e1a2c3f9861f1d5606049dc843b069a00ccb2393df287e065408287832b66009c641828788860a1c38b47f3920e18dc34587f2920f187c34583d51dc22f22345c68b069a0c64019488b8c3e175a345c3d51116163457389072dee234c43e8acb0d163624586468b9116163457383d5120e5bdc46391671596520c5808341069a00cc221868a920f163400c8b2091f316444aa48f582064cf244bc1231bc9222e325888b0bce1734632901891170d34019864b0e7217b42e687d12031039632284f701c907a621781e88ff7574c464473d895e440a398d147221616247d046958c921e022d8c275290916462bf89ca851f0a3c1b945719f3a42cc0ee8f4a8abb1064311822887cf16c42d643d5869a4714019436b92220f9c48b427d8836388213ccb0504c318843fc403380660f9412540db878a3f52049d44922ce24da019c03301b6024c197802081b700cc589824b0126036c6f88cc681b703a412580330126098413e8cbf0602036c6098b430c46229a06dc301086e18dc47c8b890c4609e406d8d8c84f3188c13c8aa084fb03a41258033012609f41304301a6d6008213ec1bb04fa188c31b830111ea2c7c32896fd118e1cc464743018c46192c58e8dec84fb10dc010936b17122d0c55a82b120ea1ca44c28b71191a5372130cbd904c237c45e9426197b21734010936b134e2cca049c0330656024a0abc5cd1da503b637884ea8127092c049803301da18846f884370b9a591cb7993d1032a1e0c4978c96812700cc076824b01d2024c0ab83230c42098413e836b173909f6a3a880b0ae1055e61a815704c32ca459a843904c1055e0ab8a4b25da295a0abc62102ae25dc5ce41578a9e34aa049c03301da140413e83d50c42092c0748093060103b60198157065e157412580ed13e61a54b3085908d2b461430e859184f22a7a0abc0330652055a06dc8c91016231c8b384190b2208a2049c343030a4e0c06d80e70a1e27b4049820682af00cc076855d01d2092c34a81d90c3e30d421b8637042a229c39e827914ca17346c682b108324f449ef9647118e2194088916302ad1cf62e695fb148d1c3e52489b517211a5661a864b230a3ab43029383299251dc93f92450fa2) (q (ReplayFast.packedGroup 6 0x6f48bf403b825605ac01d41af8776316201dc12b0076012408a8bb708220f043bd85cd0eea3f7480a83d10bc22ef45e895b123da151cb7d416b8c421c42095c94d025502862e6861f014104ae0048049022a24ec5d740c590b2534a050c42d048100ee0248411022a195401d409b8b82495201dc6350c3e173432888d310fa3aa4b028bb080130124004803b0c6a026c6c680c50e7618d428088c71192459c8b18bc9042a04ac47b93ff28ca4e1c08281070e461af408d861f10ce161c050411b8dee1cbc27a88ea818b18d46c68a510876231c8b3916311ee4e1c99581050e4602867748020813700ec32587d9022a00e4b0f403bae321074024803b085a234c43e811524b6114201dc8d310fa00ea004c009005750cc1f992cd02fa31fc077933f150602841364009813600ac004811b020a031208dc02b0235031608a88f7105a202caea8c62813700ac5bf403b822a58145c9402b801200ac31b8105085a090c8b388c70c6e3632015c049127604545db400980920454004802b0136188c062803b172a297c6018beb0c6e153c281403b80920024015809b018a03fc0b58637007603349e08e811b2202acb25403b8c6e188c2c4881f1016458c46486510b6e00ecb7c87b5004105ae08a8bab14a21c845e040c58136188c0158049022a03145ca8beb02d605d6af0846482d7188c48e40c5809200ac31a809b0c460024062816b27624f0c40584651f0905ae02480090056026c0628623022a193c0108465101607d2062c63514a24f0c9e08555177e37947c2409b96fe00ae04d802b009218542178999022a25e45c9402b8136188c00481af0c6e05ac08a802b14b6095c32885b714c6203c1198aa0805700240b581af01360454015862314ee0314a3a416b835e026c00484130c4605aa062c637103e202c8b39163119211948a796b3018a19420b5c42d24aa1144439916722c614cc8a796b30c8a03162c28aa0805710b431b84130c46084c92a89a508a203140ba816b10e621d48b389df1016453c121802b2d2506be04d8009035d026e00480490456026c07f8271022a0e342088da50c3e0b2a1c6cb3b12ce2d02138cb310d16153c74b409b845600245228115009228dc6d689c90a8e290c04d80210bc21ed2115c2710c6e08ac004811508ee0e3459d840f1b922ce467e8264859718dc208842d23ee28144399167229e458cb59843f059511de138822b022a0e345a38b3b0ab2103c4e4438d929a09c2165c585004109c60248b29022a2cb40048635085e565c43991630f961c8c7748265a4260082115c049001228dc31b81151b5a28f404d80210782275c77441af809204541998a4e83430f0423b40d78c6e188c3288ded00b9034e0d7802680bb231c8b393ff1192202c31184190aba5b6c069815322ce085421d89df120d00262e680d70012045408d86370c3e1944464880b1186231c8b1916700ba10ec9ff9387287e065439187830fca4cac5bc400981ae046c31b861f0ca2232440581a12baa035c08d86370c3e1944464880b118e012400441a18c6e187c32888c722c610ec9c387230719046e024811510d5035e06b88cd023503160d084130c4610b431b82152d122dec43989a50456459c8b189df02ea05ac062914f04861f242c2811112464aea0d0c215126a104c6b381a110e5046e30f811b0b9a045438b8b3a848318dc6af411b8c6e046c12b8d8c8237046c216863704ca06544ed824084cb04545b0863704ca357446942659ac62bfc5af8a1116c5046e31b8d8d0236095e2168d5a823718dc08a899122ce458c08d85b90a5a19145b140d780921734413405d809204542db82710c3e18c402e871b0c6e1944464880b1185017631882710c3e16dc024811516ee2d7459f8965165e105410a86370ca223244268257169a0ac421b964727be0174087903d2c321cb43958339066e099416580d70591095e18d863104e2187c2db8049022a095c31b86511192202c32688c3918657545f548c3a8ea15740bc8c5c8c9b16dc30f863116fa0c4c6f68b4c84af2cbc5ca8bc104ae2f1a318c61f0b6e193431b842d0ca2234c43e95670b6e01246b0863090d72cbc38dc33317550e3630f8ee910d500268b191670c3e04d408a8bab16ba2fac4e0938711ee4ffc2ae96db08321c8c0a9817700563ba41588c5f071a00221c5c40f0c6a10bc6af411b822a046c59d42718b6e01241c5871b0c3e18d432888c9101609c4aea843b0c3e16dc3a8886b8ff22de238dc64d0b6e187c38bc40f24a919362db8049104d0e2e08a80490b6e19345d5861f087647943918ee90716317a326c5b7009218c4311841324aa1c5a318c1151676046c59645f78322087c962454d9b3231ea281c71b0ca508ce9098a5e836b2a440da8a86813728f49098a408093140c04d81150c9615348e280e90bee0084a3881b70ef61f5469c81830466012492c45eb801e060c2f582328bef03a42dc95690bee18c42a78c431252322a318c5b90c6a187c32688c722c649b4a918c2a8bef2a1c93689130fda068a2a6c97d0135140e0d9809a8667575440588c90b9a17dc45b41a38eea0cca04dc09b0c6a25d40d1409baad2140c04d947113c62daa04dc6490a06471430f809b0c6a153422085cd0a3219440ca88c711664e84010454d8c3e2dac0108d9b0b723a92281c635238a) (ReplayFast.packedGroup 6 0x58522a7c54f1bee31ba2a7c63708df0efc6e044438c6e157459385850e4108de36e82371bee32b211bc6dd0aba2c3204dc55d046e222c2ae809b081e2bd204dc61f013508de2bf864b08de222c4ae8b0a8143103c05040f7846e03dc5d4423787ba00cc11b80f70c6a2cdc6c08aca846f03dc1ee844307ca00842e6861f0c5e08dc21c821b23ca136e3918592888710e422143dd89b60022130d15b0481046e1208261146103de07b811b07ba2b7c01080090f2600621eec24b0e362d6208dc9fd14e210ec08d80090b121cbc1ee411b8c3e19f456f40f7846e03dc2a787670e1e140439d811b00421e4e31b8ae50c1e19144f3470f8e1e153a3b3c9fd01ed164e27b8645106258a42c940f7846e153c21d80f70b121cbe4f98aa08b13002430f8dbf1469153e30f80190c1a00821eec2411469020e9598082846f08dc1ee8bde860b187c18243dd87ba08dc30f897717510f7631a823714ae29349a08917115e0f7456f80090c1e288a1eec2370c6a295c1ee8a4c8997245c99543dd8a9e4d0211bc4cb046e313208dc43b0c6e085430f85b90ac650fc9ef91e511ce1e4c083811a846f132c2c483dd0e5e2b7c01085590c6e187c32988c910161d9c5ac8637049610ec30f89a3186e107c31785590ca6231c8f387231b0e041427b86451bbe4e9c0008895046d1d9e004824b27ae1ac4566472f908e1622265c61f099616222e0c2210265132eafd85b71ade20cc48b951722ce231c21b86370b822c8c57f860f09962c7a2e0c0090b822b7a2c4ca710c3e229c55243dd8e5e1d9c1ee80190b1233ec61f45898032162401047678032043466e951725ba1e2465e472f80322a8439783dd19f51cbe30f843700321fe455047218aba2bd238dc5b906d51c5e59b8a5912ae2f7a388cf6b259906a60d480088e1f456c00441a38f1a4d7448181a28033006461a80088df7466c01146f795be002236ed36b037507060e08a2886df02dc3b342318d9e0eaa0d4c23102fa1a3c05f8015035108c6644836f07f2109411887e9046902fe324818302fa1a3c1a880be846f19dc11b4655ac6e300a2f5d3cb1a7206dc2f5464d8f1259c2318d6bf2a5914b66ef881e80d701ac0e742cb8a5a0b2a310cc8314c22c322fec5630b8222da2f0c1710599172e3bd85e70db9170e1e18ab28b1b18cc5e1860e8b0f54045e44511ab121642230c27f03750cce1998ab68377144418b85870aba06ec2c384610aba006430687890b821bec96e8487020a008c468853e8b1318843064587865e14462ae8461048210ec288855d050e0064120858715da484c58b45878aba0a1c00c82410b12161c57745898c42258c23045878c4218342304585881e265a288cb0504c21442230c587062e15742c282411586188400c8ac508c21fe22c3c55d0b0a09041438abd157e00649098ac4837700641208ae1163e37c40dd45858aba0064120958911f1160e7ae90208697159c1a5455d863e00222a7cfa7122d151e2de898e8a5b04d42c145138c3e170a288c0191339140e1e18cf685db10ac17641858c7226ea0abc18502ad06ee00c81ba89eb107c3e244778c724e8209cc5b7027110fe2e68b10883b047443443f395ce032a1c6c24b18410c1e0ec828680670d34019424183b2163202bc4a900ad08ce10e8d968457087c68740098466002430f838d045609042e68a672bf60c645f4422b860e0024115841f0466192c2e687751a861f4483b8c00845708cc1154307871a18dc30f82330012090418383f30b9a1944464880b2baa28e44da831116710c1e119838d0482187c004811517ea0c1c52d43f386662d1a1b5c41706d50e360248233173d09c631b8d4a8467002419581150ef608cc004838d08ee09c42f0896d0c3e31dc183c9b50a0509c6119824112fe0082119c115001209c420f8049176e1734119427184e218dc18383f3066609c4120861f00121c3c21f43f3822a273c5b442718482012408a8bb7082a2cdc2e68270860f0904183838d0c6e3634463916307e61fca183c2410092045418343f39bbe231a1c6c61f0012012408a84f5071a0fcc2e68bd12bf60c6461e43f38ef6192c20e8c66871b13d4004861f022a172c2aa877b07e620ac288838d0eea402a288c64b0a2210763ba841c8a230024281c31104950fce004832b022a172c00483f300922edc20f82338c961f4483b823289eb002419584778482045490e877b0c9610763e8903087e7173402483f3083a2f4431b93c3170510761f9861f0aaa249c0048049083a20ac21fc31116b110762aa8927166d0fce1208049022a292420c8a5906d629f21c6c31904950dae30f8179048508061008b2c860f293c1998a368403080452742cb9dc62dba138c61f02f2090c18342579c96081a121c6370ff61942120c329001108ce6a68bbc807705640eb40098076302c2e6803b00920454325861f00121dec01c9015046617845e486370ca2232445088a9193e151c120423380760454004804904662f22004c03b0012328a120cc6308e61dd43bd85750bfa144c28882c70faa43c4928907e846732a463187750ef6188432587d522560dacb7c41f58eea58720b5c4c111c900ee0b5803b001204540fa822b0c4210b431b85cd022a496c6af422b822a2fda0facedf01422fba0b5c03b009200245cc86210b9a04541c58b928257)))) (q (q (ReplayFast.packedGroup 6 0x28400c8c6f061a2fc42ed80d680bb00242ae80a115e62af4004855d014203a43118635037604d400c82e3061a2b3c02e80d70ca6154c575889702a903a604980a116d1012621d800902ea06ea004c63500120124050809301d22bd42ed838081d3028453e400982860022024c049001318d407480090142173c2dc803315be2bcc0e086b1159d002607480a10126002408d814b01ee06343258201172608bc61a85e68297046c0498009031a03a431186350ca2231c05085d715be052c9e18bf1045e192c773414b81420064171805d14b5046e00480e90c6a028400c8af303821ac44d48acf06162ba2004c01900120c2c05080e90c4618d432888c722c600cc936811b1192202c0498019297a21245278bb5135211a208dcc4f14e626a462b40e98142024c5b380e90296024c050861f147a156461a8b3b2d5e046c5ae414b8142024c55686350c3e28f45b385590ca6231c8b38b63125603dc59640e98032024c05086350c3e28f45b385590ca6231c8b18033069e52f41388b2c8143173430f86350ca2232440595d50c3e0e2c049801906222dfa049c17b014203a436e8093060e187c0a5925d13a905ee07486dd012602841838c6281d303dc0508093060e2edc07480a104820064a80817a81d3024c0508241060e03a48ad8bb703422fda0d4c4f7247d068630f85cf050903a60d0809301420c1c63b8c63176e156434180e918e1068604980a1060e29f2049c093014218d4237417b8042026e10d8735013503a631a80a105361914050824109ee18bc6ef80870002127444a8ab08127173430f80a1048218bc10d84f702f60004074858d0602191430d85610c6a024a0bdc0e90142090400c858d0e720c020a5c261014103a600c831501d2192c3eb83e881d305ec0a580a1003206840d48635003229fc2e780e90c1d06860bd80a103b218845e4417b82960284183801902f607640d041a9823e32a20d0c64b0fb217340d0811f0b950686b158aa082f72f24050830703b209042e6864b0fb210ec2e581758c3e1d420a5c58d014103a6465881b2c122a52050c175029610bc31a80a101d204d456d959710e621ec8b188af26a21f2c36887231636370c2aa8b1509ee54bc01080a10afe1b920bac019061e02840a58175164e10bc31a80e90c3e268a0bac28715e9052e0508b0d02370c4400c40f7a38a0062050c11b01ee10bc0504143861e006207bc019001207ac07b8bc88237187c306803281ef0c2c00440e981d215741438af50dba157431a861f161a103c21781a081d328d400c800903d600cc4bf8a5881371914774812f0235012600c830f001100ce004855d15bd006601980e9009218d4a34817500322d62024c0190066052c04d82e515be0124572409b82ea0064019809b026a2b7c0a1409b803203dc04d414b829605d601981750482071c00c80e90c3e32bc61b4175803200cc0d48ae4812705cc30780931191052e00c80330afe124400c803301d217f4555414380922b34555861515b903de2ae8ae48137006437b8a26803300642ed80f7003200cc12081c70c3e192404d8135087218d4074865123ca2324391880b25424f5c0828d830042551c5c18555010a050a07bc01901ee18d401980e90c3e052c46488d3101621f49eb8d5116fd03de00c86350c1e18d421c88c722c61f2c391803300320904324809b026a087407b92a1025a046c1f2802082374b2c31784f71062225424d861b0cee159417d40f7918e458c01980e90032234c43e8d51130a32b204dc019048218d401980e90136071c172861f28ce292204dc019048210e431a8033013622f439182e90f85026e00c84390c6a00cc07485cd1522187c2ec40198032026c019833301d1006600c803305ca0f7200cc01901ee00cc074852310ea202c04d95d5156d03de58680198136006409a800915be00cc0749213026a002456f803301d217f45bf401981ee18d401980e900322c342078a35117a1c8c1e095a8803310e40dd801902362a8207bc4390143157418280088137026c09a803301ee028401084390352071c1f987f881ef03dc01981a9013604d421c863501d205ec0108175081e2484439887b22c622bc3e587232a8e144c58a417b806603a40ba840f1eea24820bac1a9161903de01981a9013603a409a8019004210e49098278814351c427a409b80661924230809b088255ac28c953b024e28d40d680270f4a002204dc03308c2026c56f80491469026e01980e90a2206d4ab48a34812722a46bd403381ee1574049803304962aec31a809b28d22caa04dc093006618d407b855d1576092c36e846f174100ce04d80930066028459b8981176d028604d809301ee00cc5db86dd087218d430f817b1791026e04980f70aba2b2a049c09b049618dc050946901ee026c050861f0876024c31b81bb02ea2d4c2e7875082eb092c36e817b186d028604d80f70aba0284555824b0aba1c6c1b595d515c214b454940a18496157436e80a115b9026e07b809b046e0cb4311855d006620440ba824308ca202c95a838918ed05d63118b2102ea2bd2121c62315f2090c1c48c6e8487188c20b85cf048508de07b832d013603dc11b861f07122e4211bc55d156d05ee207817a813703dc19686dd0c6e00cc04d82370886153c2c286e918ed161621b86370376103c1df95a915a6) (ReplayFast.packedGroup 6 0x320c1de915b194618b411a85dd13ee327c3f183db2c4903660048cab0c5611c43168b7f1946128423f905f1eba011418f8c0b01b23b1c70084c70359029e45c80a7161a067423b40a7801232ac45c80a70bc611dc21d86390afe065415d820f07960ec401c878901ed00ae0048cab0f1218ec2b185bd0056328c0bb80a70bc62b8c5bf94651222244c45491b91ab255942c78c63190606541e5820e8057002465585bd0ac61e2431d862b2e3600ac5bf94651222244c45491b91ab255942c7858b18c6320c0ca84870796469c35b811d02321d3c0bf93a525b105de64f85bd0f121894a3289111226458c45491b903ea55946318c83079606ba0b6c0090c4a16f42b1878913d632ac316923716fe1c8c3e6898d122213c427988a90aee15d40bb816d0ee21dcc33641b5801232ac2de856325f2320c3c68639036a244c8dc886d0b1d06d60048cab25f249b464141af8c4a11cc2b181af04c609cc0048cab273e2dfc4258c0b2db2036418d8ac7186d06be2bb93170ae906b686b905f1d8102363df87c105f1016e09a82ca80af01bc24f402f8a6a4102008ce251f5200bc7de86c700223f3c02b8ed5071e3f4a02bcfa91c4a3f4c00481050d8e00bc69b84af218a485c8f99287111a223c09a813d086247644528e91009602cc10c8fd90d32480c13782c105620b1419a879f10ae140439f855a80231b1c25480111a0240d2008c0571daa1b1c67f84a90d3e016c01787f5106e19ac046926f04de034416081731d220044786405789521a7c02d802f00ae11d428081ad0fea20dc335808d209249bc137813503b23a4416081732d4e3c340238ea6835b12a42b740578d8e3402008c0470952124c00885011eb640d402b81f9110105ee316947882eb48ec63640fd8e464d1a070c0e118e22c0c5c540e1959203f40bd8009085e484c6628c1501c24be48eb8c9107be311a070cbdb01c205d20bdc00902f6288207ec0fd0343002451040fd81fa05ee638817b16d2084c217932b122646e431c87890b7a2edc32085630c4e085c2c584ef25ba121ca02417b81ba2fda07ec0fd2426305207ec32701f905d61868c4681fb0f0490980fd1711047e38e8ca3023e327c2398fea82cb1dd45db415782ae38d485c90bb0f5a450a0abc76f117e42e489887b32179055680a901d0f52008a09ccf230272055428a84bb21c50556263969a829700243bd87fe822b025c31680c580924c24010409780121deca4a87d52061024e20780c4809301248e28097273e01240ab8092812f01241888115012e052c0aa925d02ca2edc97c81af22e905962168bf70bf25be20aac11518c5052e024830f012e050e3e99374824716ec64f411f995a302c3848ca2822b04541888048823715fc4a9411580920c543ba87d32c3d03de2de9376812f002404b80f700920c646308009012e01248e28bb3022a2b445f9411580920c3c07bc009012e29e4074c0090809025e04b857f00122aa204bc049012e107cadd907681c710bc9cd40978012484c65540498092025c9cf8c2301c615fc04b92f91395038e0718097273e01243c78bb681c7025c9cf804914f9035e004875a812f00240248097071a0284536409781ae002404b40d7809200243ad800914f21e3c5d940a180120cf2049c009067a2954a928a848093012404980a0816f0edcaa740a18012012404bc57f2ad22aa2049d2f90b210176004920e8093484c024832b0092017431791b718fe2a04071817d004e02840498c4d17521dd460b8807185630f40dc85e32645024e21c804900ba18bc5408167236e03048ad863901262f7c04b8b9e8127012402e91b70182456c10a8093021a085421c804900ba456cb7c89111226245448b886310a620cc6f1823f032a545c64b8c1b087a0f3c1759618812718e41a68aa514ce375c20a8911243a16f404940a1801201748ad8639154633245ee8c4b128a306204bd3410b7a1dd46ca841512222acc2fa8ce710dd024e4378ce715650176024805d24f2059c0498ba9121a310a049c04900ba49e40b38439012622ec5eb40938126012402e862d083e043404b9077083e0d342bf877b0f361e2418e8775293a3c0204bc093021a012402e927902fa41ec316841f04360c74a4f949d016e0d343bd857f0f1216f43ba8f011a063bfc9bd92708127012402e927902ce29644868a9e80bb0024024863919822a8c6648bdd18961ca42a8843b11e60c74b0740498c72012463f915b0066302c61b82b115222f2408682c30e4613dc5718641193501261a68a91001232ac6518ae3193e27bc2a584730ef600e486e4033801232aa00cc70d11f623f48b1885b26c61f22004c019238a002408a8019061e002408a828700320c2c049855d006618cc02e8049177a2f2421a87168093012400482870c9e00ca02ec0190012045415a830b0842192c3eb8d6b1ada2972024c0490012050c08a404981262cdc0048115050e006418580930c9600cca9287d729aa2dd2004c009065a002402482e500ba0124074800903760284631841302ca07a202ec0490012157405080190a22047c5774049814201245da805d01ae03a400481bb0aba028404980190c96048c44b8645031a2eb404b878102e2154c93a8f4481af03a4050801900120c345c98419176226fc6ba404980ba173c02480e90c4601742eb8009026a)) (q (ReplayFast.packedGroup 6 0xd4e188832b18990d3e5388b59019a2fa219ecc7917ad0cce5a38bd517090c9e68881db1a490c6e18d867f05ca086218dc67f2a9a19fc195827a8143090c1e283c304960c6c05082b486370f1400643079dda362a182cd31254d032e0ec82232c05002600480ca804b0024012430180124bda13dc00904f50bf6004949485f70024b0742f980125262175c00914d90ba60048be68597002462542c580123322161c00919810aee0048b8e856b0024546429b80122dca143c00918a90a160048c9484f30024662427380122f3a138c009193909b60048bf284c70024634426180122bc2125c00918c109160048c7484870024592424180122ffa11fc009183108de0048c06845f00245b2422d8012156a10cc0091545085e0048b548403002462441f5801230ca0f5c009171907a60048c92838f00245ee41c5801232e20e0c009152d06ee20c8778837334c48d641b587ce1ccca5041ad8c7a20520aac6fb02a9064e5bf80cf194505b67fe8fe30ae63c42091c171170d047e7898f17095a3c4207bc18d28323d5a05fce3703b63c8204ec7d324f21f42029c0b3028e5802015c62d230a0452006c31f0012027464f8cab005632a40068cad0dce1f4c31f8ccf0b06047a006c009195602fc0158ca90bbe2c3404e8c9f001a2dfc0298bc9279e36e41938c83032a5b6440b4053801202fc655802b1952027464f800d16fe084c2ef8b0d13d618f421d9075063630dc1938c0b2db25104158881f1046454c1f6916722c6336445593ff0f961f24651880300a6065c396872b0f0a1c2c44e40f38c7e36e40908a7b0cc1029e32189191a4100ae0158bc9036a15fc07980be8057029c656802b01ed029e004857f19561cec053812302da064c1e58871013a327c373873b017e328cb42854908e6432c86c807b09ae1b3437986a7206e07120c9c0a71906559445a884d101618ec04e8c9f0dce00345bf86270afe0aec3c681ad0ede064c0828123143a0ec418980a5063e30dc0a78c0b2db2030415889e9045905b6004809d193e122c24484871956190439d863b042a1f4c21d8ccf0cc2328c239816c835b158c05f85b70b1e22cc30c4123813a327c0068b7f13f6318a053c0a701b31cec3e940a780122c3404e8c9f19565c6c9ba8ca316fe029c2a484730fc63f9205fc0d9035a32a404e8123017d03660048195195619040d68ca90cbe36e40dc8bc9195a06740158b0c817f002404e8c9f001a2dfc6558641035a32a49a4865f194606e406c891908e632b45e490d71f1a00ac6fa8009161a05c45e48cab0c8232a492381cf1a2a344c0b080bf0a86328a0dcc009035a32a404e8c9f195618ac65181230a9211cc06c90d6835f1f8c027891e835b002465586630012027464f8cab0c7e4d24651865f035a174406c875d0eae289423541ad801232ac31f809d193e4d246518cad0a92237207ec5dd0c7e4d2204ec009195602740d7897a814f05c405f8f12813b027465480a70ac616dc0d68b0d030a3bf2053c0a7195102fe0b886270b7e158c31d821512e2141c4c940a7801202fc6568cab03722f2405389172a264e1c07e8c36837300240d68b0d017e32b465591d7186e1ca41ad8efc835b002405f8cab0307178c99d40bf830606bc65480bf1792562478281b519061c8c1ad8b0c817f00240c181af195232ac320860526c230dc05f8b7f086e00ac5868171035906be004860319562eec2ee8d5524c2041409081950f0609145e441ad8c3a18ec0ce85bf173634243d38d1c83070024655897b23fa0184079cca90b6e2c342b18185190656242c340bf801232ac316808f12f602765e4809d195100360048cab215e302c00684a101e6328c23f8473017e0cb465640f38942003413640bf8e761524384871d21b5027621d80a709950036004808f179232ac316800d001e002c05f8ca901e6327c0d68a910a1e0274334920d18c6013c0268183161a11b40ce80390ef60f0c7cd8e8b1f1e3e1c70e8f790a16332c1488f80835b02fc654808f179204d402480f7aa022c32079c0bf1952023c5e480f715220124586846d033a02140d680f3007e328c2a58e1a835b00245868085179232a40ce846d195648340048cab009e01048e98e1708e6328a07bc00901ee128405f800b001e32ac287920d030617a207bc00926fe32aa05fc009195618b431f865f001232ac05f818902f502fe0048cab0bba177c5868c6300721dec0b98009195618b478e8c9f009e010402380bf1c9e11cc8e88ca2817f402c25d8fec811f002465592f10c5a03dc65480130ac602fc073808f046a0fbc1fb842528865a9c1a9408f801232ac073808f01ee16dc0d68015003a121426941ad801232ac073808f190603dc654868f030a2c32073c6430c5a33bc9069079024e0fbc34440bf801203dc6548cab238a30dc97885b70c5a0034005866918c600e43bd80e7241a02fc2e18b0c81cf0024655862d001a002c3348c6301ce011c0248ba31619004e978897d0bd225f427b862d0a56004c992824f0d2a01e497a823481ef002465586430c5a086c4bd80f7247613dc00089a102ef1b549d683ef10fe0d4207bc009194632ac9e78c830c5a25ec64f864313de11cc32f93090cc22c341de87d30f160bf4548854b01ee021484e90df1c8e0f6c2d19627140e2624a3c40f780122c346558425135a) (q (ReplayFast.packedGroup 6 0x7fc0a081eb0a0204d407f8209169200940db822f082a47149e78cf3042e0a6c218833526f907ae06780d1169105061048233279e09dc0828131028201740ff414183fe05d428080090c8e11040a0950f03d5050614d814103d107ae0f58217086a1e2c38c41eb876a0cd40f58417130e0e5440f41eb886207ac9b9878b246637ea13bc20903fe191cab5805c846708249e781ff036e08bc067864704660c2c1438c77071a4dcc48a88090b5108ce0db8287045e05d4280800903fe471412582f9143508260ba8501001207fc0db8209045e08cc18793cf071a0a1c21c83251436092a119c1b704664f3c1434233836e08bc0ba8501001209b4a3a880b10ea10d419595c3049508260ba8501001207fc0db82bb082e50bc411885d279e0a1417e827683ff06dc0d08218836f035c49282e5026a0ad4090932f085e05d415d8285108a090a0dac62709e105d6a3881750bbe147404b4175836e0d0c97c81b502ea32941ba41b5868651c499d417583fe0b441a1823329ae06dc97c93cb27920fec1f785eb060a56b4a38864706ea06d4698849b0f321a040ba41ffa7920fe49e581b7041105d68fe861d24764be40b385f302ea083c0ff8c3d231213c45c141ff854e04e20bac05303fe05d415188c482eb198c39d92db0e3e0d2c1db8175143242848288301218105d627a877502e913d685084b7216d05d653e854b02e90ede34b83c1077629cc2a58c5286970aa485442d1868606dca38889f08f62412119c1b727964f241fc8233041308249c984f484670d0ca3881b70466083c18286bb054e04e464f423386864f2c09385f327920ffc2f5923b25f20c14ad681b728e2014c0ff804104660d446b2834b0efa00e41688fdd076e29d462d8c5d0a962372168cc7b05a22dac53f80cf1d750d0ea388097068606dc9e585f304110d0e9e5834309eb027c1a84305836e22449e5812706a20d2c9e783051329052e3ea814a841b1f8c23f8045041913c64108920856b003415a44ef89260ad439d805c89970f246ea44938e760b943eb8033085e0c7c11f841103420c4c16582b10e52256414284450792045c05092091b5620bc43940d593e20352248cfa11cf2076c7aa448b891212b4737448988d611bc26184ab1cb111be26384c50e7911ae7939659099212cc87b44698c063bc2232c97b254d110e7b284431c61118624e84990bd1110e0ed8f18880b3d8c0ed8f1687e70fb47db869b1f550fb634f869d1fd9079e820963c83c7002491d824283bf078c0ef81db03ce3d820efce2d03be384a16dd14922821d0c89442b985b60ae21dcc2dd00450e5e3028cb286eb3594984434f96fa2e240c2c34f06ea06141784375869e10b4209915f26550d3e5ef842f069d0dbe2de856311050d3e9958913237221b423b42f1858a18ec5938b91273e151c63b427fa73e09740044185830a09fa167c41122e909fea808bde83fb05cc63b41858b7e1e241f28185032a325c22289430589061e2b3818e82d717540b98775077e10b4207863d2c0a4e8c68e887510ee15ec40e87870332216c3f6803106ba140c34f816a814f068c39d80a7030d07de025890e830f0b94ac49443063e36e417895ad07f20fbc3eb82fb0e3a06840fb9135030e0f5c0fe4187830e508c23f8e7d097e43ba0fec0a5042107de0fb81fd03f60dc473e91db21de1304254913f09ae4432053d5ad05ca1cec05341b3869e4caa0d1c1c505ca1cec3e980f3014d0376172800d0346037439d87d301e703cc33140dd81ba475c3218ae1085e06cc5a9862d215e2f94208836f28be21cc43a9589024236e413f885f109a309c6778195187e030438482cf07d620ec1cb436f87720efc61389d3183d06ce8eb80dd15c223b41dc9589184d068e2bf91d72b1233520c2c563030903768eb8643043a1cec97c869105ca510c6dc82f12b5a037434381b307f20fbc1ff819507da24648fe848503fa0dbc0708c1d184a30c431c81a286df3bcc1b7837487db178c33182e50fa50fa621694bb290d0f7e21a83de87cf0f148ba43e58c722ee49a840eb8f1218e4b87819501d50f762ef934886a71e2c9cc434fa2e211da0d6c5dd0359058e1658163063203a2175c0230f1200820b1c2cb062e0862046c31106560ca404680e905d503ae477926c811b0bcc1ee835306520c74195831117520874b878643284a0c6c220953b16b20d3c315808d0d0a5c6c91d83cf08b6336c1c095ff0d6e168424f80210f2e01843c488131a36058a046c2f306222ea4194832b063a0d4c1ee834f09ee18ac321970f043a0f942978cdb070203ac046897287cb0c44195831d06520d4c1ee82f3175248ec1a7c31b069d0bce1ee835306520c74195831114e20bcc621871d0aa253ea179c23b05e641ec93c864109ee5c6c91d942d0e4634b492292d32cd2041482e91a685e718ac11d864109ee0bcca2c83cf280e4d9ca1691a70096491493f86d301f2023400e861b0b024a9a179ca7116b20db408282f2869f0d3c54c8c4286db13dc320836c87bb0c741888be886db469c1b68540879f18ac42a9458871f5afc98791a68717527455880750d6d0e263408c3b1b4d0e0633795a082c718ac4bd84f70c82186c1c095ff24fe4b642b58d7d02c6102a1c0c4f7247618ac35b947300ea134429491d319b64884126436b843a17021adc62b26cd) (ReplayFast.packedGroup 6 0x2e0a11bc32d197508ceb8d800882ef0ef43c5874726ee23f42f7956280274bc4320862d043608cc27b8177002508ce27b89a1002508be0b392790d2508b63018a9c844b28f40f58b60842f1794a0542138d163b945294209838a112409a842d29de2e0c0158009078a114c439916322ce18f4a86951711ee4ffc9a89387190e314461e41ffa0865b8a0e4c0ff0e3a072474e41f9a15e00aa0fac31f172d06e643995f8836b190c1ee815082db4c240a8c9530f124c620a5c41b1db10506316920d046a54b4034824e827b1f3c50041238eea31da08ac3911d9900ce09181350066090c093811501ae091208ac135050a0d3408a82490575049e19582c48247086419682c4817b02f42054033824e048c0e382850066009413c819f0f2a0f92093c123058a071c1428127048a0c6c15d8213064a08fc18c82cb0a2e21840a8802504f1049e19780d6824741d4142411f88d61224237848b1cad039e3398b08814318ac27b8d3e8023124c0e340058a7e0044014800b000a11142208447084e0fbc1fc8175004a1adc0048647048e1f9c07392370a7608d430885b5074634c423e80a12416047c7868f031e223c3c78583db03f20d3413a88371e121a7c137411f8d2609d4652837881431adc91b82350242002409386b7001248dc11a80a103ea152c09e8123023d04f691b875f24bd02860dc80a10ad9049e5488d191491039e01280050022011c0278041048e002c22084470c8e15fc29d86110b6a0e8c0a04011800a0fe407380110279039e01286470a8a13fc3b54011800a1114220844707de05d401286b70c8e0484093812d048e0d443f38567015a16d41d1814b0f72039c316949f07b603c47e882d50021052e3238005048e0d442b385b5004a04b422383a30fce1adc3f18175024202b4220857f245e050670a816d0fa606d43af873b02823efc7f98ffb1fee3f8c74a86c11af1050639d848f111e224c45288e3028240247f290050d7e4c420a0c73b129e08b2002c00515fa001432382510a8904f6093866706a101760f58655019a2dda00dc5e102e62d72002c01b02ea009435b86470afe4f3ca2185190fce48dc92f92390b4607fc3e78005084627bc3bd83db01e23f4c7ee8fd11f9e128c50c40058b6e0654014840d00120504210805d000a03fc0118e970f16016a02ecd9d294a2922002c421069a16dc0ca840d0012008c02e836906ce0d94148800480bb03fcb42805d273a482c217844f1d2221dc09e954080bb03fc0a5805d1d2a128c749414b8ebe1b6a0a0c009031a0f6c07886ad0282052c7e9420199621c2460741ff88b61f4a0e4c1eb27e106de1e983708037006c32384fd0a7e48dc0db8131291a04fe1908065863a1f4a02ac2db00aa1cfc3a0913e80375a7401286b70c8e510c9358519024e04fc032831d246e009435b944324d6191c28c8127027e019410e840b003611740dbd25f0049006e01286b7288649ac3238519024e04fc57e845f0f9e00943f381750d6e002400d81b703922a7c05081f5810a15b40f4c2a91c55072638e80ff021106de38e80ff021232c209fc62d110e527a032c02524d6191c28c8afd020a1f9ca9d9443279e087420581750d6e00242bf813f246e48e492f85a30fa61cec00d806524163f4c0118fdb1fa23f3c35e848d111a223c8ec88a5045a142c2848e911fb203fc16f82c124de3ea200dc47d2d0a19cc00d40658fa6019402181b480cb1f4c0da952d25b606dc03e80091b3a017403241b78fa61d7c15b41b58ebe06c20b7c0111fa104fe10e840b004a49ac57e80290fce191ca9d8519279e471435b8175043a15fc0b781b5246e0f6c8fe8275069a0d7c1b085a3004600148e78299052e19bc23e81b1027d00160db81c91ff63f1c8148fb50d8600120e4c6bd03923efc7fe8fad04aa1d8434e9321106e235437a87a31ff21d647fb41c983923edc3d182a71f65072635e81c91f92019c24a888d23b209bc346847d07d9072612986bd0ec21a749908837240a1be424a86f50f46019c7e287591f8506de78d8f111e3a3c2c78486bd00ce125434e8eb1111906d63e9816f804a05b691b925e8297152c04281231e5e382425180451e5905063bd818d2832487479a413f87e604fc7bd8faa827f05b413786c305ce20da050c54b0aae330a032c13f100a202c1e283bd0a9901761e283bd00b629fa00dc1c9003500960ff8025063601740ba80a1036e1f5417e877b02960f6c1be81c91f4601942f6843f0281019639d857f0942125c378910f228a019416b86b9060e426c146907e82831f5417e9354804b0aec0a0831d004905060ba93cf238a06dc0a08261071a0a1c125842b1089050620b91c502ea090c01982cb02de06d2012c1ff004a033411f4025847e00940ff8135036e05d40a0873b04f607a4004826301fe25a427783c308ba3a420f4c1ff028205d4121945d103e20944288809140607146f2810502620794165414182ea090c0a082c5036e0914a6c8419042605bc112881f1016214443a81e908820b2c158843910ca47fc142932f03920f347b341e9a79e0a146b3803282830b0c012c1ff026a1404104814101fe07ac01281750a0200240ff827b036e47149e781e9048209b417483b5115a3a4422e823683d3084c20c9475103e07d40f48201056247fc63b41f5a5da267c0b181f4804b))))) (q (q (q (ReplayFast.packedGroup 6 0x69480242e7a0323fc4166902085cb0b9413b82cd1fc50b967fa82631fcd0b7e331875723c5022e250808a85b7128423a4089899e022216bc4bf01110b462608088859b12f404442b78a96022215ac5d101110ace2ab8088853712ec044429989720222040c08101110a5e26280888523171c044428d8b8a0222143c4b5011109ee259808884ef12c40444275895e0222139c4ad011109c6255808884db12a40444263894e0222130c4a50111096e251808884a31324044424f898e0222126c4c30111092e3738088849310bc1b742458ea62e9a0c9c193042d006e00d82cc848312b41ab423789ba3d720dbc41b036d06ce21781b2811f0c6c04740f3828e34f2012c0f3004908be1798162844b04d40154217801a2a4206ec0dd092508261b5824c840318b4906804111b107063528f1e834b12dc0444115834a045476783831df504561c28114834b0e1c77c413b8ba60222097ce2f200a04ec76e4085810a0222077c2010e7607041be907b001203bc18d862d043648ec2db812f12f600840e8879b24da244c8dc8acb0f2a18f40d28d2f29460282097c4f72476456c83d80ef24f2011c316841f04360004050815d0bd22ac49d6838b025e57fc922846526cd0706004820903822c02104d07b001203bc316897b004248ec2db820122b60c6c3c486390c8200242b18acb15b65be448989152372214c2c584870f021adc08281e505fe2b92100d301164d07e638e82131d3a07d619e8bde839f1994232402f805e127a0e4c2170449071610881d5001106d62ea8f14827304e4276808883631524044418585ba061412d41a38016003c48d81ce82ef1aac908401b83b2006a0b6c42d103905463c48aa0824f3674515411f89d6047c04440e389d206c404440d588e60222068c6390f1217249bb4019878617243c486390031022604480d0816f10d40bb40898112035405b8b83162a510418e8c0e811302240a880e31016319c0da8bd08113071409380890cc5049e0e281512e1e0654411881b016e2e0c09393cf190e0ef40b895c0824f207c45981c50f9e049cb87819508ed02260e2970f01aa17a49e785a30112321a0a8c0d51629038e0e2834d01aa02dc117818d0ef6286478e40d5838a035407185df0cc5038e06a80e3069a1dec50c903081c70354633827d02a1035607180d50f9e03ae39d803281ab038c64380d528e2049c07581c4824f00840d18cb481ab038c06a81c5196218ac0b640d581c6321c0e28bd1197605442ef878b2a62008ca3281051222202c06a8a9b062e4a048f140d5816e2e0ca3a80d5181d038e07181c50f9e4be4658812717a2303c65d832306162a6ca8b8c3c824f0b0465d8201016e2e0c0e492ed062e30f2071c1c50c561f3c97c930901c60c5c65b8789004623445e8883525b9038e315930925f21f3c01087890046039c31580b717a22a6c65d92dd2a2e041461e9473061646bc10440b7816e18bc068936b01c6031409380d101c602dc0e0c001247617a40c3c63f087a107c43f92790c5e086c27b80a1112a4eb40c38ab1078e58e2093c0d106362f446438433016e034407181510c7e4d242ef85b724f2059c31e8b191629038e07182c501a20c6c05b936b038207d413940e38656034205bc0d1016e4c040718cba816f02dc13880e3024d07d6a8b816281c7038c0e241b5a0ea236c64340e381c606d41948a9a81c7038c0da831b20f6030418881f51796545c61c41f591e230f20dac0d926e9038e10090af01a20c6c54d8bd101ab545c1858c3c81a3327c05bc0d1197602dc18a8c3c816f03542178a9b016e465c228887322c64cac010916705662f44071878b279e321a071c0b701aa2a6c8cb842f08a221cc8b382b317a2458c99580210f8e038c391800481c703542178a9b016e303c8cb845110e6458c995802122ce0acc5e88175162a0f140e280e30bde45545c192f10b3e008a05bc23701a232ec05b8bd10c7a06d48c48244836b034465d8241038a11240fc8b15016e2f4431e8c73046d02de05b8c67084207140da8b83135a27dc0a841b583ea034465d81c50c56456c389830f1706462461e892110ea202c96c80c1268902de11b8449038a035405b802b170610bc1248bd125f2321c1d981b51bba32c2124c0d1197608dc2078248816f02dc207823701a232ec5e882498c7a09166e48241861e30f205bc40f085e071458a89dd10e625bc5c185ff141e30f405b8c8684130f3c96c838f28e50346068820917061ebc43a880b10e6458c120841301aa07145e88737187a265ca8985ef004208a40ba817116290906209842f14260712104c20901a1004e00080128413035454d842f038a08245e89517187a336418488732b2e303a104d1c522b61cec06a83e281a307d45c18237196211240e280d500560024104855117a20904643844513a626b49358c67084a04141df8c0f01a21fc2120d14d10e6458c8e29373187908de06a8a9a83eb03542178a9b29de32c206ac135046e0904122824903ea092c1278c0d01aa0e4c1e08c8712b62fb2127c30d049708dc120841303ea18f44cb8245063e2f820fac245046e068c0fa4249848a08dc0d181f5038a0904209842f1425091611b8241133e32c40e2862b046e10bcacb887322c64cac12081a319b22f349848d191581090612082370e761b2a120c1c526ea) (ReplayFast.packedGroup 6 0x9b4800417f992e30bc645417d801200442ef81218d6a198a089c1131ce239341668e748227044c872825121d5044e16882d7225902f605e861a8203390c14d909e81e307143f1813881bb053c11e96dc81b301d408c853502fe009c0be85f6815f11fc3f1825681533ebcb78803d1c8d029e05390d104ea393a053c29b050900ce3af811e804b0044194933a800f00cc0538009004a001c9e78329238a366c68c801e814f56b4003d589065a001c7504033865a00441948643006500960038329065a029c012834e814f0044359883880bf0a1c71540078022029c06e83df063e029cac4800700be36e40ca81b317f9017e39d8024800f004439d818328860ffc18c8009014e037411d8135078a104415887290856517c439887522c621443bf884d0f8e4d040f282ed0d8a17ec02f825505061ff442088430ec620040898007015e0cfc22a82c904ce1c1446b40a78e76029c012c6b30049029e06c80a9014e1cec008944307fe0c641f783f92b1204846dc83290202053c152829d28460dc416e879b01e23f7a054c73b0022510c1ff83192b1204846dc80a9107a053c0c18101863e068ca47810081b3004441c832901b10cce1998b490e122e1a1b3c2bb1c550d960b8817316590d860b88b6886a317c40ec940f06ca0214a0c831f06a20d8419694fb03f90d460ec808506a10d962f881d906ae0adc1a8c1b106a250621b0c17116910d5e7758e2a86a30cb40fe434ba22a43e4b738f9883df07bc73a433ba266093c88d432f9eba3cea179c2b70be10b9e17390e922360a6c73942e785ce438414b8e5285cf069416b8e6c83bf0cbc315820d0676077c32d82e705e63bac15a42f38792167c2d0806f255602b47b9804307de0af2173c34305cd077e197862b041a00241798f5d03bd0c1e71783071c590bce19782f308920d42179c32f0c560834004834b06ae0bcc32d836123ba1f8c82f8eeb1eb204ec65190030a1a3a621b0c13b1fcd0bce1a582f3065d0d5e197862b078e5a141ab434b865e11c41a5835786ae09f21afc3c708360d04b41832b235a0a541ac4357878e106c1a0865b0f9e084c38a829f06e50d2e197862b01aa328a19dc33b065e0ca4315820d0012198c1a5835703bf11f43f18eeb2d0a1abc0ef839b02a90d5e19d832f06520d46331821306971d7c3e9433b865e196c19d900f06860a6415490208687403c14d8e3686770cbc32d82f38c560b9e7f8900f1eba3bac810824f1c6d0ad67f8900f04b64002134cff120420a64807420d865e177c1e581bd041a0294107420d865e177c0de86030c0216bc31583cb0b5a0cec1078dc700de08340bf421385e609a2106c1bd0796177c10783430f06083497c82a90526100410983210fa60b9a109c0ff270a041496e80ff04260ad474c43438796418c149820e867b418c95c83588417082c19e8fe904b63fda19ec29904e63f8a19dc62d002218b406b4335a4c20e6c6aa432f8022035a192c011043102de2ea80b6848706347a7420b9fe63f9413190048357090c004971b06521f3c0d58b27041628d4a8b831115c9082eb878aca83570ca40d580e9043106ae188831d001218acb8d91fd01de2c9c59083290c7206aca1283cf0e0634b41c086b72d8213448e980c1156e2b6c4db8ae4835718ac0d5945904160db435b91a31d450c66320821d238a048418c92de86471904315878106da13449b34319a542028491d927f24410c5e0c7971e861b0584a994307859a389a182c06f234d0c0671482611c4d0bfe75a8ec3059a3b0217dd62d02ad0ba60118dcf0f5a1eac808404980920082165ce5104b6397a161d0df21fe09b473542bba00a0b447f242859cba096c73442798c8209e4987932884f319043c09327243d08b61168df284d33fa4174901084bf103c474418380221cec1948183014d08fe73b911f04ea442211ec6d30a72127c115d6d5029d082eaff92d883df39942868e02835711b4b5f8a0883430dfc4fc414d89f208aa08bc5dd092e0e82088c49707c103ae1598300810f1c2418240338fa6333a008c313022e0b0c00f84490022068418f803304d20bfa019c01f059610ac1058117058600440d081c72b465a2415d88730356459c8b180092d9a09e432288f727fe51949c38087020a06543c18723029a3a3a00fc3290019004600f80110065007e194811703420c7c09a820b060e10dc15880eb058a0bec38e800d0822097ca2f845510e621d443b80c1109a206cae38253006a0b0c142823f01924e0c004819b003e044411e833b0fb61f842ea87f7226a07bc04585ec84bf0ca400683bb050908fe4cf82ba84170c7c11f41178652068412f8117038e082c183c3130595045e24981170065082e18f823f0342097c75682bb0c4e0034b44887510165a4c06084190452059c439916708560c1c13c83e92902520c0828195050a068412f83cb04150c1e006831f047e5a2443986450a65097e0d0824304be09740068243063e08fc15d955b101634ea12fc31f047e058c197936b058a0aec249862702e2071cb5a825f103d0c160d8830184961d2a17fc00d059608fcb2682ba85fb081c10880e30f7648849f28537029d09a622288a304d2180428c916f037e052453542f98bbe03820fcc0ff03f10b961728ff7202209847f442f385e60a64166900285e73f9c1268fe485d3)) (q (ReplayFast.packedGroup 6 0xc4439482452011022e2699425048e3432033d4af0af9018e1638c1080b3016415380111fa5016600886a70d46022c3768007052a0aa437782a700221a9c35286a30d1a31dc3e9831d011a0c441af82451a6202447d780a900b209bc26b88370046019c41f8063245a386a048cc7708360dcc1bb8aa5058a48ec04886ff01fe5654342817f273e07d40af810d022902466618aa5058a41ec0f580d51d7a1eb475b408b9f5e0d548054015802a3f92033d083211e1e9c84840598d4e004415386a50d461bbc02c884123b20aa40644059854e004435286ef0552019c02c80c680cf022c71d4059813a019c72a90fb00b248b4360828305863c941be80d31f25019e04e806711824a3c048837d05861e742d18e1b04da3e2a069c5a30f3903267d780a900aa3ddc063d09d214609b471f40b186020b5c13d8fe2814f019c6de409d813a435c723827b2195027604e82d704da43d204ece5504c2398a018c03121b5022e845826d211901362cd9314806343e41368e66802b38ac1368ff280231bb43778011002a330c15b8007154900a671382751fc5007e14d8e30802b1a943768011058a1a841ad40118dde06c415986a50d42001c10c835b153d0036006825b04ea3932006d0cf0536396a003c329001a001c053801117b60054008804d003e00a406c845310e6458c0ec85e9270e1c8c0694029805200440538c7080530c4c00a8173009a16dc1df842d13ba21dc40d81ed0332065c0f888751152216c4268879013a10440148011014e076409a85e90eea1334157835d00621a7c1f5825901161fdc8de87e105b613cc06495bf01621c240878c44813b00a400a8011014e0c7c6098bf1077e0c4c4f88be4805300440538c71002a1cec09a816a803f007c06e8011014e00544a08b8a80230cb4008402582763a62008c02501ba03840088029018e09742ee8329013a000431581190c7e00540ec8007063e0c4c1e482a7054a04ac3aa9651089a21cc428841d09ee225406f81cd23a6053c0a481050202410435b872311da2d249298b5682572f1c6048b7d17f63202080ccd3064e093c68b81db1a4d038604e80290202031e00885dd000200a4388809d023200442ee801503b206340fe8f0d054e0a940be409d813a00a606e831f1a1600a2040c3670102389c14c8e2e80530cb401480110c7e18b435986608103093c07040298052020408c8007063e0424060832d0626007cb288755089621d440587911721020608c812a8053046409580110bba11f4a07816f20861f8c1a689ef0cde1a3423f802920be3bac7ae8119002a0c7c0c281431f5e0d5c04081db04de20dc8ec88df02d2069c76180c7223905a62db834b018e3a242d08ebe818f094c1638b49018e05a43ee41438022177400a8143049e09cc0d185a11bfa143422141a39bfe143472d41438022177400a814303dd061600885dd02f9060e70782731c1505f67898f17049e381a0b7c0110bba27bc23e86af0fc6410c7758f5d023200541968c7706a205bc78b824f24ad05be1a887e31e2504ae1968cc2824338940958fd2823300442ee873b01ba0484153829f052a0aa4125816f252a0464712812b85363f3a090c12b00221774090824b000218fc00a81d901c2050c91393ef0292159c94c87e2829306bc0084143a00a101413a85a11fed04ae00885dd0242092c00080e10e2227ba090c0110bba092c06e8fd7054a00442ee824b1c5d047606a90d882333f4c15390048203004431f831f0c5613dc20e81010bba000444a80df23a64b6448f92772cf9040691d801081c33fa414d82ba81bb0ca409a821701b30f1400a40a7865a029a069c0110c8205ec925814911c1029e0538015063e007c057c3c52ca245d2053c0110652050a052c26d1f25005600a8329002221c404ec4f700221904b8d875d0eae51640a485408127024c12d82751ca5024e730829b21a9015605390fd1cd209b486e4015802a00440048329065a02941e8805504fe01342f1968501261f4c0c140938022178c052807907a201ec049916d00f6004418f809d093e190406e86d70232034c1d5409d80ea08aa049c31f00222424320811c80f3177c09540558022002400a8055003e0be4316832d0652271a02ac01f014a0044095937f01c100560088009002a01342ef805500f21e6c19483b880f300442ef83d701c101560048015009a081400885e3000e09fc3bd82a71c92015403c8165224a44f41278e7a80f3015402680090022178c2ef8015065a0a9c00f8e490446406c125807880ab013400480110bbe0054101827f065a007c3168235081a088c1d88007063e05fc0fa82d900f210a4226887310be015203cc2f1198d01566f18c150e1232fa026c121002100ee3ba8b68802b00440048007063e02940be803b0bc6195c10781591c96075c00a807126fe254201dc17d0012029400881a30076013413f832d014a004401d8007009a01540b380af003e0c7c03c817f05b21dd40494079803e0c7c38e8079020242b203cc3bb0782316202ac09d26e900ee003820f038a01e401d404d814a0cb40088329063e1c740268641023a08f4484849f0dae008c02a8184809b001c00880a5015e000403d831f0cb2196c08e8909093e0ab433d82fd009a036406e411d8016047406e41a3800e00240be80a5015e1ad40c1ce371fe2) (q (ReplayFast.packedGroup 6 0x16aa04fc2b10156027c0c7813508fd0ae617495e911890ac60c780ab0552084a015c199044200ac0d4429f831e1d7c0ba429589ce02c20e7c6a5039d08860a8822123390a260cc80d7021e3a12142c0d7021e0d12141c2ab042509fe7f38ff504b6400a059c3ad05f6127a04bc097016509f61ad80b28223044405940c9819202ca116c22d016504f609e80b284f309e40594117822e02ca0d0c1a1016509be50080b2846708cc0594267941e02ca0c3c1870165004e00980b281fb03f405940ef81de02ca100c2010165098629380b284bb0a2405940a1814202ca0a0c141016506b60d680b284b3274c05941cf839e02ca12bc3970165095623480b284a70db4059417b82f602ca112c2250165091e4e380b2848b27bc059424187be02ca11ec5ff016508ee66680b28473247c0594235907202ca118c89f016508be39b80b284571adc0594219a34e02ca106d349016508264bd80b2840f5c6c05942038cea02ca0f7d279016507aea3980b283cb513405941cda0f202ca0e3d07b016506f68f180b28363483405941af920202ca0d3c6650165068e8fe80b2833b474c05941998c7e02ca0cbc6590165063e2ef80b2830b177405941818c8202ca0bfc5e3016505f63e780b282eb198c059416f8cc202ca0b4c65f0165058e32e80b282bf196c059415b8c5a02ca0a8c62b0165053e0a78ff304c23f920a7c271034a3f8a0a6cff3049a3fda0a4c27104ee40120a3c2972259050e3c480d8826b48ec0594133816618ac8e88147234d04aea2c80b282334ccc05940e9a4be02ca04ac059012a2a7a06bc0110de502c60588e2d1fea09b47f340c58f06368a060c9090016243a059c0b3064902e612d8e188167035c0744073806204d408c907b018201cc010814302560464062813524f241ec023832b00620c6c18e80b9016638aa05cc2b317bd01ce18e81190256031493c907b008e04d403980b3ac4e5c2c18280ac80e70c6c08c8311063a18fc09580c50c5a49e483d8135083e086c9ad80b308b211740999241234601cc03a838b0172022c1b182ac81670c4418e812b023218b4195803126b611640008e2b0c7e18b493c841f00b202cc558849d234d04ae18e812a82870534117412b84360c6c20f811920f649e431680c50286052421e83112c260f341c491fd0cb204ac4d7834101ce1e5c3bb867906e630ec1b1414d821a38e4a664149823218b48fe8143018a0c6c09a8021023203bc0a4831b02861e6c06281d1026a0084018814d1c3e0a4c14e84e309be13647c18f7d0e623e447ce82411f29053618d811902860c4406281d1026a49e483d8047065600c432c84591c26026426c8209064647a429e4149833e06745de4143823218b44bd40c5823218b409a80c4806300c408c4133863659748d183172992252c3ef4031826a18b401880c501dd00c6316808512f600c43cd813505d500c604281d920f649e43168135083e0c6c10d843d26fe17741e6845f0cb204ac1a08181135e039c9bd91c106e6000c1b182d50c3600c418884fa8257011c0c789d9248605740ad83a50f420e7c30d82f705a61c0461d4119865603a205dc173016d02ce0a68894812f02ec05991be812b06c402c8aa480f30884015c21f004d007604b85df003a06f421e8079013e0f446e3828923fa08340c8815b05260e9200ec09700f2027c2ef83d11b8e02540038175005647f499d820d03220074181813305bd025e04b800704320cac162816302ea545c0e34097800e025a08ac011021e08c43794113a51a081a087c01123590406ade92ac81c31e6c0a8802281bf066c09d94b481bb54b411c40d98c7210bc8af935081af04d4195809681a7103c40c881b10b621dc9b240c9800e17742f185b70356008447c80c90c86111428c819503662c32064c0210ac62b2c21d863900121e249958ecb122604148dc86fd0b1502262b98088812f035c04b40c7857e523498940bd80ea038a045c0111ddd0186030905506820f1c20d965702950186045821900c21d2410c80610222022e030832b06be0c7438e8de701160cf414981130b42167c497406180c202a68d883c708360af41a0843d298a0a2c1a44077878e106c14e82bc80c30cac1a083c7083601841af806700ee0c74045c71d1bce02a203bd1db2dc5019e03d833c80c3086405a827d018e0cac1a0843d078e106c06480610c12196c2058d9300ee034c14f806680ef10f41e38139008202ac14995b680c30c7420d80b5078e10f41a0832b0432031c064871d1bce355c03b95a700ce0a7c14e828b2a865a840ac806101163a8a03bc341083610f420583c71216034c03b867101ce24bc17a860b057e190405e40d3852a4c141ac4077868210f41e391c1125e0e9c3058077052613a429b806125e9032601084090f7e101c001837301921c746f38789204a039c3bb40c985c21aa415c40c7863a03fa05ac31b14b208649cf800926022a9493c907b063618b420d9501154225ec125800100620c7410c862d12f6527438e95951bce473480d8011235a1bcc364892c8063086c20d843d068215f416980b5293d00360068030815302a4063910704b64472063c29904c643e2054d0eb219e09cc86d405985660adc661401180b20044807409d80de4aaa02cc6a1002201648034091800e03fa02cc6ef0dda00443e98059011a) (ReplayFast.packedGroup 6 0x4d4003804901560252024c09f003e0f6405981bd035e41c402490b0816704d404f801f07b202ac0348eeb055202cc17240498622027c00588d0803f027c0038049003e04d406381a304de181c3048139023e117424c8211041e056402788b10322075c6c9857c818f031c04f8135003e24fc09c40c7823e007e063809f000e0bac04f800b021e039c6bb84e70422013c00f40c7813e002c366817501da1e6c3cb843d0d020c740c081a30c12116c1888a1511a2031a076c09f000e0baa064c45d02e9027e005818f013e0324144828501ae169c16240c987b202ac0c78256813f027c1ec818f026a063c078818f013e581a020c14100822d14b8592de816315942f4407580160024064820c80c75b6484040339d662902005c075001604f40768bc9016203b4005813d01e6328c03187890066033c3148143021a002c09e8c3728ca2444405830f1d3d050e765806281e7018c005813d006608945bf80ed801604f40318033044a03b40a18ecb0826043418a8b5881db002c09e80630066089403a8ed7028501d603a95691396018e03a8051800e0082019c033090e002c09e82170c720922019c00b02fe02ac076400b80a2002c0ba806300660aac07940638016014403a80fb054a018a07dc17503e6022c0de406380ea002c09c8135127d014603a806300a201ec05891db01820ab4022853100ad02c6005813480a3002c058805102a24b64115874f03c90146028806380ea002c05880fb000e00840ce814902720eb402b832127d20a740a6828d21621e2416680632049053617f82c9049a069475c4149a0e21d7c1734051801601d40a484e100a1052608f804509021abc073815681f7002c0a7405580aa4c6c11f40b1801602c2079c0f302920b82058c15501620b9409a905e81e705347fa40b1816200fc98d80f302a209fc6cf816881e702c401f8075000e012407d805304f102c603a81550162047c0798174816302c40fb811e82ab01d40038049026a001c07d849f121219bcb5e813900a600fc13c40758332063c106827700ea119c7ae818f003a11f4698815484ef063c14f809f0271095e1088205892e047c273804f039d01d6055817f0de2581a005c075031e001c024817f03b2002c00a80291eba017e0e283028053079c10c822b038a401402f91c6801700040c0802904e2002c1038d4919a6093c6a98db705f900a6040890903e600a410380f381160bf2014c081030203ec7028a9f021201943a682570a810056014801480eb063c003804902fe0004102815f00ea09dc02b806f09aa03cc8e8803f253909de03a82050eae08aa12ec1e7041503ce037930f09aa0bec8e881eb0e2603ca03ac26b02fe0974972807484bb001c0c782ea840b08140bf818f04ba4b9402b9071136109760bf820704d60ad20f3c207011608aa0edc25d009107160e28275049e3fda005c15104ee148499b81db001e002c0f343039fe6017c80243019ca6093c8764299a01e408414c824f1fe2135471b42fd89ee060444c822a85ef347c95642f582e22cb2099c1332a5a0672178d24504550bb6025804f036102e6b858218814b02e47c580a51c3502e605c827505363e2206ec15b03de107c68f80dc85d305cc1b042878f1227120a3c147050e428c12790a4850f0a1c13a90aa8307060c1748f4104ea3d1a174c18305da093c79f423f847e3ff41438e3284b705c452441db8a36503a05cc0b91c2d071671782731c5107060e282e9038209d473c41c5a24644041438e6c838309cc17441479c7e38f41398e40805300a412d814680c7143403141a79f9e096c7e84147853638a2091c77b0246384200fc1a7034500360a3801f05ea00320a3c01f028e396c73382731ce9051e0a3824f04ea441a0a3d11d050e43e2028c1c10389007e0288147003e399a0a3c0510536401a028cd5705e20bdc02881db025609f402582fb2636051a17dc27d09ee0544820827680a337a46dd86a500a1076e7f581db127d0be68bc932083b70bdc178849b05f25b9c3f182711eba3d440ed8f9e85f33d740a3c14722390bde1788e4d1cea0bd6352847d0d4a120c09542f185e2393417a8e71049a399a17ac2f50b420bdc3f1844304e10bde17a859519d2355c05042f599d2355c13b893e85e3093c80342cb8b2a028213bc12b0142012c95386730cde33b42b542718012063c49f426b89be3baa01ac48705520a4c14e82a51e523d1c7958f3304e20b2c3638f4d24e601147b68f532e163c1c34e83551e4a21048ec8f7704d600d41608e870432589a131c27704c609cc79c8f4524e60a947a487b11e610b2e165827305323cda165cf4104b63cf20c1c1831c1909b6879911104da39fa161c2c305960a6c13a90d285db0a1c1398e0c85d3442c1278e6085c34044139900284f70b8413d8e6104e239b213dc29704f64402170d11b1ce609d488242df8d9a035a166c2cd20d10b7636480d685ab0c1c16a82d104a23f9a16dc07d185a093c24842d797ae085c0b58c6c80cb1d74032402fa5be126c01740758552082a032c0650e3900be03a802e85ab0c1c80882d71fd10b3614c905685933adc14c8ec6858f05f48d6427f8eb205d20a7c14f04fd0b1616282a901610b16364866f054e0aa4108822b1e3d0afeb09843d22c10aee84b90950f4e4212158c19902d2095427281a71a62)))) (q (q (ReplayFast.packedGroup 6 0x1b2012c01300162c040c0800700ba01040098045041a03fc02d8024808b010402e801300c6026c15b80451915026e02080851c560f141528fd2808b06040a8816f008202140ce84f7047204ac02287590135018e0038041010a000400580ff0c62054466981a90b2a00a202ec01300162c040c0815b02d216dc0208013078a10bc02e8185010a097c62c817b02ce20742088321180101763cd8287004501060038013150e0cac10b80411492017452c8259279e099453e405d800e0104524815b001628d40098a870656085c1e2873b2a020084104816b14fa0f24211817b06823f4c0ff8121013a069a020c007001628d40098a870656085c1e28041279e11e452c4041800e0cac10b800b146a104c017c3c522ea0082009c32b0025005602f81250029004e003837d00260a0401040138302001c0318013077610a41be800b005e056c0b482090b6e1e2c83a80230b3e34c4652805d0dbe1bac09283f50f320054206840f0eda010415182ab06e62eda017c78b005d026e0c2800119a6410402f402f8302018c017801300460eec1be8d310136083405284970276021423e8fd5050638b2052c181041a029437881290561029623e814e8137018c011837d1a620eec21485b7030a507c02e86df07ea0c84b28405d80be484410540138302018c1dd842906fa002c004807502a2083400085b70f1601740098ab70826008c1fa8597283e1b7c0a481a880270604003800b00121e2c0a88075077610a410d915b15b61044226887322c61f1c009809b09b501760c0800b0012083403a80f2805f001c0058a35000e0df4070800700c60eec214878b11da292483a8a59005e487405d8a7c805f108c0bd87b903120604003800b02b60824020816904360004017801309a6001402e80be80c7085c0058b0d0f16001c05280210baa0ef421a811b16fe05c42af8bc9032e06541908063010a0614060419782e246ca08dc08f20ea2f22052c37d023501760ca800b0de2135c98d85e9014a168c1614033800e01740198a9e83230d34174877b003e0634981418f8b6e0214840417f81e604d20bec13502f30614014415782fa49120aac00701c105060c082530f02134413e411382260bd209ec0070012033c0b88ec503163d2a092c2ed039d03e6a7095151305030624b847b045902fe0c2837b024a038a05cc04b139902660518099004d02261e2845310f221dc44d881b0fda175404282b3049607c404487bc816310ec0d640a79c621424713406d8f12203202bc7bf0ad20282026cdc5014d00de0cc86130f7e46942da403580f608cc003804d006a3da40ba82b504d201bc15592ad1fc207747904035800e015c02682a5009a0114056806d12663da405880370afe0aa48bd80b9017e00d484c93f5217d02fe0268f6904e6098c85993f5212502e6853910f0f62442a01bc0b1009a0114056806d2e1624cc05c8f69006e05d49398021017e15c40cf80c11e8609cc01a40c183ba429c863813d211102feb85814081631f8c0268045016102e602691db008a015c058c9330171024e05f8f68809b030402686df038238dc03d86df00020b4412790e11bc2024c03d815481270b2c2f4404d81f239e40268f5d0686394a026c0f91cf203046788e6d0002013404986a501610136060815100f6013207cd00f01f2055c14d8ff082af09d406080010d4a3d740ab8dd3016301ec11580a105ba02c422b415780f63d740a8804d809a05ba07cc29b00f60c0407c815580121f8c16d40f9818201ec2f48def0382000416540c184f60b9c06080f902aa448c14b8e7882ab09441268e6c81f309ec17380c1067639ca060c0c10332058c0a88f5c8183079406040bd803e06aa034c0472dbe03e201fc0690179003e007803f0401053611a831b0fa500be2d0802e829335146a982731a91051e07982e482830864004411f8016047c2438141028717a415482e48283047c775811f000e121c00581810f0201a4b858133808a04ca08fc487023e079c243814101e60a520a0cf5d023f121c079811e827b0be4947411382e605e4553410f82ce05ea079c07b0bd103c608f8185028d032e0058009069a1dd42ea877b202a16dc0be800b00120f0c1a6877b0e761dd48058fdd07b6032c20783e701e24f3c02840f187860d34217825f17ae335c16b40cb82fa328a063cc63078a01ec57a40ab818e007c57a818d05d21dec78e8c77003e063457a82e901e22da40038a7d01560b8c790845d01963c4c39487a705663c6c011818511a103c600f8af505d206340da40edaa020142063c073000e29f2055c3111845005ea2b801726f5027e2a880cf2abe552a03dc01f00161f4c02bc007040e002c0ba817f012a403a00fc00b013e007c0bf805700f602cc1548299041501ee00f817f00ae076410380aa80af0f6400f817f013e002c063805700f603b40fd802881db002c04f801f02fe0f64063805700f60c4407682f1242103b6005809f003e05fc1ec805700f6044c02f407ba0864a5403d84d50559015e063801f032e001c188817f013e002c05981fb073a03b402b84f7033a1b4ca1640ed803e05fc12e80c7813e001c010801f07b205fc00581d9012a02ac05981fb018e0f54087820a818f3f4c83883ad18824012059c01505be0202055c23704d609c402f40498f1226e200fc01f0016) (q (ReplayFast.packedGroup 6 0x37488f82df00a901d60038087002a007c00b80350b42168c03a81ef083e02d40ac809c80eb002c0038aa50496005400b801f0012029406b8f5d0d9e01d454383bd0f164324155826c814b001c00a8017228e00dc3c5809b80c22a1a043c181000e002c00a8017003e0024552808702c604ec3018289049644ca043c0070016005c032857f002a007c0048a9f154a04ec06a80871bce092c04690e30022035c16f871521ce1b3c866878b054e348c15d408d802a005c1228f5d13a200da043c007002e2a7c06a8015003e002409d800d1dd6439200ac015042d01b6003825a804303547f2401580f6001c0108a59002a001c746405d8016001c1984015802e002402e83c5002a256c3bd405d8016001c00b8009078a11243e9801512b60eba00ac00b000e2a944f880148043008402e8181000e111428c93cf032a06cc550405d802e00248e2800b000e2a942178d19147e090451d4021800e0084533823d04ce002c0038aa514e20904543402180ba002c0038aa5002e2a7c004899f05820f1421780af28be0084439887922c621443f78087030a125c07c8005020a04c4391925314750176005814c802f005c224801b82a201ba00bc00b0302005c00d81510fa605ba00dc01b0269009e0038a588037001c013801b15420c74533800b000e18e4552808d06221ca423181050281009e079801b8016001c5528135030a00041258027003601060058185079a04541e68185006e106c1a0892f20c607fc2cf829301c500de003801f283200da013c181030a070c0e585a10b4616645588221004e001c00f831d008250640f380368083002c1e6843d08360d044af95a703fe185c93b8260806f001c00f921d0ef606347a9402b873a0874056401780f6001c00b8a2d14fe00ac83a8a508057002c0038017145a00ac09d8a7f154a08bc53480a5254a4dca015c007002e029c53f4017817e055400f802b002e08ac01b83110135005e005800702aa2a9400f849705be000412580b3002e354c02e4017800e002c552824b0b2a005c060813b226100ae9338041092e12742d38001005501060039267045608649bc8ad900da159c0208001234a0112060c007146902fe003821d073a02b407040b3800e1e2c54340ad81fa00040a884f70b3a04d2052c00b000e29fc0528aa4814f0604003815104760824516958f15410296093824b0f6d026e003818101fa13dc09a809b2cba5c2c11c942d0a7205e204dc1810016001c27b81510a7a094c9d6859508c24b64a0380f50055023e0718139011e376c6ec9040811f023c8208ce105a236ca047cce305a236d2040c00b016500ae0a8802a80eb0f3415f406f8016091a036c15101c901a600f89ae80c7002c118405d82a206a200bc5a5002d004600882c680b701ecabc4057830a3552022c18524c1010610f80568073007c077402f803e0892012c00703b5006e00f8186802b001c5384013800e01bca96400b802a0cac0098c83000e00bc00d80150656023c5e4950100420604003801b02b608240b7800b007209140208105004a003c056806f2d8e082a020c32b002a010402282b7194501160038041005e021400d800b1c563b6c007970a8073006c0ad805c805f060400d815b02d2005419580130016002457b807500ba17a200dc00b002a0cac586801506562dfc0b88007030200bc6838d050656005400980411906002c00d83c90996189c2ea8f0d2db2302c78a8229019a3c844118e8302be22ac07f80390a3e1d6430d8f170ac21ec42bc4039830204da017c013002a0cac641800b00360f24003800b005e0c84034402f802a0cac020802f019a0c84605402f800e175401786270082002c1138e91104622ac01c8085020237f201cc0070de2061474d80210f624eaa017c181000e0cac00a800b041a064c0c58e988037063400d877b00723c72012c75f010100560c0802500160054004807502a2083402e80f2802b018c3bd802f001600540ad803b031a0ba478e401583020104031809b0ef6009402293cf005e002c0b78169041216dc042806d014a029c2068425017e06c406380151c56030402d82b718d9031e003804504120094005805d2c4d030692b92510542020205fc0070b6e1dec0b382f702da02ee0b28e32814f001c0058119039a0bdc02380151c56016c3ae905b014e032c63640a596d210bc12f409d823241bc0e6406d8302001c0208045041202140b4806301361dec017800b1c4a01b47ee82f707e2046401d409b88920efc0634063804a01141e4834100c60f14036c209004a4f3c0208fd3056e01745eb863d29be2584621405d8302082402e816880c7077c0c285d501b5011600383c5004200942179213059e540406881b30ede06544278bb7173e0f2493e402f800e0604209804500ea018c0c2802e80c70604003804500ea104c0178181004a011403a83c50baa095419a8fd4808b060401280410446002c022806302d208340ef8009031a04ec78a82f32005018e20980410016018c00483c5031d018e012804500bb4f3c02d8181000e002c014821925961cd4a25405b82a200042ca859f0b4206a420183fd075101160038021051a03cc0c0811f041a3fd407d893f04250096009805d16ea060401294db00e9009619080070016009401088f9052203cc0c0879b004601041069003056e) (ReplayFast.packedGroup 6 0x6548c7857900a215840c292ce8043003c032800f078a1754229802510ea21dc426885b1152206c3f687bd13362edc37086e302e61334157840f06ba07c419b83392b8a00f403a888111121f7446a87eb24061c1405b401980420062012c0f5010a07a40164021803600440128029008200840318088805300440128b7e80430144010884f00521dec05784cb032a172401281d902ce033c2d98033078a52aa019c01102122dda014c84f004a07640148421079200be1a095a711e900a601281d9031a004401d8b871e3a038404689e480430084012c15b00dd0086008864d12a500668e2805c802f04340838004802b0614b034011a9b6006c013801504460764651808d00210056a6d802e801f006400780152a02056c00b401d82b6082200bc20900a1005600c8039004e0094119400f80320094007800902b600540bf400f803a03d400c8025010a00b408681070456003c2bf8e2b09c2050a007c01d005a035c367810d020e08ac04280f5003200840148017001d00a60428d23009a066c21980df01361d12010c10d1fe5005e01281c7002e388a00cc03301da02c4019801d00520214010802d021a041c1158019055238da00cc0f500320c7406e4021805a00d47ae80f5011200845bb4033803a00cc03d8009016200d6047802c806700a400e8033017a014403d8aaf0f1203641849650806702d403d8aaa803b00a40198101004a00740288035008e026c7654035803e0074028802500aa5494909806d12b6018200ec035003a01b201ac025003e015421683bb0c7a0d4a00ec0b1003900ce014804100e6056c007820901d9003e0428033001e009c01a4033804e38da016c24b01ea4012014c09f044602cc016802901e604d40164029826a000427b815115aa01ec01980810052043424e904101de334c6a480b9015900ce0a880f925b205dc0ce40078002054400381eb00f20334062803e800f0c44003402d8446024402c802d003e00240428037012a027431e80d506222f8a016c223012200b4019803780b23a5a016c43b00b2085420981b92bf202ac8b3916313be21d443c8037182223dc9ff938728ca202c40487ef013a03fc05380a502a61c943938785010e03ac01687068167027c11181050166006c04840b3820a018c0288105022a0414095863b2db2088c10a80b3018e00cc651808d1d2d02ce01b8629012a02cc74b8e9d1052141482940c7885a032c6088627018d045600d807e820b046405880bc813f045404f8105003e002408cc0b101d9041608a81050232328c0468027201d0466082802e813f045404f807b0011027e18e8105010a027a08bc08500b238aa082c449004e06e48b3916327fe23dcb7c8195020a014408b8034822b04fc10340ef843204d404080bf01de1494125811505f5023e08681e6807f13dc0a8818500f6067401f80f901c6023c82080f5022b334c0428100807f067427b815115aa086c33b803f2759033608681070a7d01e603d84f704fa4b6410c93ad0096118403c40ab885e032a009c0ab019a004a055c219025a04cc07d409f805e328c0b8809e8027004c0ce4011827a0042044c0890021002e00580aa813f027c008410d80160b7a085c00b0245041e00582dc806300c4008407380e6004206bc00b01ad01660058059002103ae07580108203002c5934007800e068207fc1bb002103ee003970a81f3001c31840f7800e002c0fc40f585660042077c12f00210216042801081cb001c0e440e1801607f206ec00b0665036e00581f481ab0bbc00840d1800e2d12067c007031503360038932819753bc00840c7a2aa0042062c00b222d030e00582d88183001cb2e40bf9c0a004205bc0c3002102d6a8b8010816750bc00840af80164a4a056ccf50021029e0838010814b042c008409d819a004204dc10d002102560678010811b15440084087828a004203fc00b0e3901d603f801080db002c64b406580162f7a030c00b18ed01560058b7c808f002c5ab404180162e4201bc00b198500be0058cac804f002c3e9400f8022001c017800f240100660329006802f001c18e9626802b0824000821b09ee04d482093ad003607bc0e38ceb02f9004600b8015003e00242ea800b000e060400a8011002e007c0048019063607bc20f80b5013a02ac52c921d02b205741e1843b0c7a54049bb80c5154100660038015002e007c004806d003200dc3b7877b016e026a00cc007001600545248017003e00240368011030a009c5508061243a02ac20b8018806f005400b801f001201b401b8007002a007c90e8242806f001c00a8017003e00240308a87077a3f5400a845d02ea001c00b80150022009c030843d030a2a84101801f0ef648743c48df9229600dc0e3841f26de02741cc82d32d4d00de0038015243a1dec00f80f6804f00440c281548023002c0038aa500222a8412580f3002e005400f800905222a7cac780d52a02009c5438061006e50640c6832e804f005418d80268023002c003857f002e025400a8a9f154a092c03a80650082011c00880d71eba1b3c06a90df2196422c3c58d22808f002c0038017012a2a7c88e8de7011a0472020c00b000e021c0238aa50496005c04a8015003e00242d082df073a01047cb8a5903362a1a023c00700162a941258017012a005400f81ef038e02d4023877b243a))) (q (ReplayFast.packedGroup 5 0xc12580f5000a39940458e6c8003003400b8003001e061404280010102334c02581cf282a045c17d805e801f0054009400d801e003400b80150016000c008830b0032117400980bf03c20614060823900b10066006800b0006024a007c00f002e0054008800b03de03dc0098185000d0036008831d002e004400a81d903a2061400581ef0006001c007807f01b6003200bc0110006002c06481d4802b005c008800b03de064400a4017802202a4005c00b010a000c00b8001010238ac669928d009e4cdc3f182fb0389005e00580850276000c716400b8006006400880170016004c03480e706820f1c00d841b03b256f48e0924706e60a2c831401b80e60042005c011001600c4007801700061dec05d40178022076418d818d00220e740ec8159110a01c400b81d3078e014420d831b005e58b40414017802e000c00cc1850409005e008839d02b22214038831b0006076400c85b30036005c07185a105a9006e00881d903a6019c1af81468033004418d800b83b20632001c00b0006007400c800b0006028c0ec81032d46015a00cc00b00060614008801900360f4c14e83768007003c00180110032008401281651e3a003c008800300320084012807306c9009620d8ef500250086008800300e600640ec9073054a063420d801306820a3c831401b801e00440f780030baa00640ec816502263d3a00cc0190016006c6c787652c7e044200dc01100321e6c3b2877b00361b64831401b802200643bd879b000641cc03b4019800600440ec8019002610f400d806b068e0f3414983a6803700440018019002624bc3bd40198032002c0c2943b0006002c0ec830d00890066008877b125e070c00883c7083601cc14e805b0579002e154802d0015004e4a9800f0091002e00780650007000c008831b03220042001c01903b2004c00c801b02a20044220953d073a08740ec813501d203f426c84df090a4e540b080a1045609f41fb8003119e594c005401b80220e7444281bf003604d404c84df012d006e0ec801280330044442831b00a6006c02c8019002222140ec80fb00860e74068844106222f141e981b702960aa42d887691ae632940ab80050b4242c200dc01106361104a9e839d03b2028c081801b08360f4c14e82a92a120af41bb81d32c5a061415c401b8022221418d805300330c74008831b00fe030c0728e9c802b002c008c00f0022006400d80210052019400785d5166e043c0078bd7011a0f142298877103600940f681f100fa3f4c1e482a7177a067c00a80508043003c00c81651792003c2ea83c5004218940328bb708a605cc01288ff10ea034c0f687831152) (q (ReplayFast.packedGroup 2 0xe418e80068007000400f81e28003005c000818500a200544e54001802e03cc042801100020e7400b800b00061684002800d0216003c0c1400d800a0044000839d002e16842d1800301c2003c011800d0f560f4c078400f8022002c06b83d32c5a56d2006c085000638ba002c01100020e7400b85a1010a) (ReplayFast.packedGroup 1 0x3d800300020022001c15101d2009c000801f017a00240158001017a000c0c2801f0012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35402 : (runProg 6 (evenMask 217) (s35402,get4 s35402 0) p35402).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [12] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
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
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [12] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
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
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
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
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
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
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h16 h42 h60 h62 h63 h64 h80 h84 h88 h103 h104 h106 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s35402 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3385,(R (R (R Z7460 u16 16) u64 64) u80 80),(R u1 Z3 1)⟩,⟨Z606,Z4598,Z606,Z606⟩,⟨(R u93 Z1493 93),(R (R Z5452 u62 62) u126 126),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2313 109),Z6724,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z150,Z3632,(R Z7566 u64 64),Z150⟩,⟨(R Z959 u20 20),Z4839,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1761,Z5659,Z1761,Z1761⟩,⟨(R u113 Z2515 113),(R (R Z6886 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z298,Z3861,(R (R Z7775 u64 64) u104 104),Z298⟩,⟨Z1186,(R (R Z5000 u62 62) u126 126),Z1186,Z1186⟩,⟨Z1924,Z6136,Z1924,Z1924⟩,⟨(R u113 Z2726 113),Z7170,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z491,(R (R Z4184 u62 62) u126 126),Z491,Z491⟩,⟨Z1363,Z5148,Z1363,Z1363⟩,⟨Z2197,Z6384,Z2197,Z2197⟩,⟨(R (R (R Z2998 u106 106) u124 124) u126 126),Z7329,(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3452,(R (R (R Z7478 u16 16) u64 64) u80 80),(R u65 Z30 65)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4733,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1531 93),Z5516,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2331 45),(R (R Z6779 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z182,Z3672,Z7694,Z182⟩,⟨(R u84 Z1030 84),(R (R Z4892 u62 62) u126 126),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1818,Z5719,Z1818,Z1818⟩,⟨(R u113 Z2549 113),(R (R Z6944 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u103 Z335 103),Z3984,(R Z7806 u104 104),(R u103 Z335 103)⟩,⟨(R u88 (R u84 Z1240 84) 88),(R (R Z5045 u62 62) u126 126),(R u88 (R u84 Z1240 84) 88),(R u88 (R u84 Z1240 84) 88)⟩,⟨Z1967,Z6252,Z1967,Z1967⟩,⟨(R Z2786 u126 126),(R (R (R Z7201 u16 16) u64 64) u80 80),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z524,(R (R Z4248 u62 62) u126 126),Z524,Z524⟩,⟨Z1404,Z5224,Z1404,Z1404⟩,⟨Z2224,Z6512,Z2224,Z2224⟩,⟨(R Z3051 u127 127),(R Z7387 u64 64),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3500,Z7498,(R u65 Z63 65)⟩,⟨(R Z747 u16 16),Z4757,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1582 93),Z5555,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6833,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨Z247,Z3739,Z7724,Z247⟩,⟨Z1095,Z4927,Z1095,Z1095⟩,⟨Z1834,(R (R Z5809 u62 62) u126 126),Z1834,Z1834⟩,⟨(R u49 Z2588 49),(R Z7009 u104 104),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4062,(R Z7839 u64 64),(R (R Z377 u16 16) u24 24)⟩,⟨(R u93 Z1281 93),Z5093,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R (R u103 Z2027 103) u104 104),(R (R Z6312 u16 16) u80 80),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2846,Z7259,Z2846,Z2846⟩⟩,⟨⟨Z551,Z4425,Z551,Z551⟩,⟨(R u60 Z1426 60),Z5259,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u60 Z2248 60),(R Z6570 u104 104),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R (R Z7415 u16 16) u80 80) u104 104),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3574,Z7534,(R u1 Z101 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4803,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5603,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2485 u80 80) u104 104),(R Z6855 u64 64),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩⟩,⟨⟨Z281,Z3795,(R (R Z7747 u64 64) u104 104),Z281⟩,⟨Z1146,Z4973,Z1146,Z1146⟩,⟨Z1860,(R Z5998 u104 104),Z1860,Z1860⟩,⟨(R u60 Z2633 60),(R (R Z7078 u16 16) u80 80),(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨(R u65 Z447 65),Z4138,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1337,Z5118,Z1337,Z1337⟩,⟨Z2083,(R (R Z6340 u16 16) u80 80),Z2083,Z2083⟩,⟨(R u49 Z2895 49),(R (R Z7300 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z573,Z4517,Z573,Z573⟩,⟨(R u29 Z1470 29),Z5421,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2277,(R (R Z6626 u64 64) u104 104),Z2277,Z2277⟩,⟨Z3319,(R (R (R Z7443 u16 16) u64 64) u80 80),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3395,(R (R (R Z7464 u16 16) u80 80) u104 104),(R u1 Z18 1)⟩,⟨(R Z613 u80 80),(R (R Z4615 u62 62) u126 126),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1498 93),Z5460,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2317 109),Z6753,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z163,Z3641,(R Z7587 u64 64),Z163⟩,⟨Z988,Z4849,Z988,Z988⟩,⟨Z1773,Z5674,Z1773,Z1773⟩,⟨(R u113 Z2519 113),(R Z6924 u104 104),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z303,Z3868,Z7784,Z303⟩,⟨(R u88 (R u84 Z1228 84) 88),Z5007,(R u88 (R u84 Z1228 84) 88),(R u88 (R u84 Z1228 84) 88)⟩,⟨Z1936,Z6180,Z1936,Z1936⟩,⟨Z2750,(R (R Z7188 u16 16) u80 80),Z2750,Z2750⟩⟩,⟨⟨Z502,Z4206,Z502,Z502⟩,⟨Z1374,Z5179,Z1374,Z1374⟩,⟨Z2209,Z6408,Z2209,Z2209⟩,⟨(R u63 (R u60 Z3005 60) 63),Z7353,(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩⟩,⟨⟨⟨Z35,Z3458,(R (R Z7483 u16 16) u80 80),Z35⟩,⟨(R Z694 u16 16),Z4738,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1554 29),Z5527,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2338 45),(R (R Z6784 u16 16) u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R u84 Z186 84),Z3708,(R Z7705 u104 104),(R u84 Z186 84)⟩,⟨(R u88 (R u84 Z1034 84) 88),Z4906,(R u88 (R u84 Z1034 84) 88),(R u88 (R u84 Z1034 84) 88)⟩,⟨Z1822,(R (R Z5741 u62 62) u126 126),Z1822,Z1822⟩,⟨(R u113 Z2553 113),Z6949,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u103 Z342 103),Z4013,(R (R Z7814 u64 64) u104 104),(R u103 Z342 103)⟩,⟨(R u88 (R u84 Z1244 84) 88),Z5058,(R u88 (R u84 Z1244 84) 88),(R u88 (R u84 Z1244 84) 88)⟩,⟨(R Z1971 u104 104),Z6272,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u63 Z2796 63),Z7209,(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨Z534,Z4346,Z534,Z534⟩,⟨Z1409,(R (R Z5233 u62 62) u126 126),Z1409,Z1409⟩,⟨Z2235,Z6528,Z2235,Z2235⟩,⟨(R u60 Z3060 60),(R (R Z7400 u16 16) u80 80),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3506,Z7515,(R u65 Z67 65)⟩,⟨(R Z771 u80 80),(R (R Z4766 u62 62) u126 126),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1606,Z5577,Z1606,Z1606⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6841,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨Z257,Z3759,(R Z7732 u64 64),Z257⟩,⟨(R Z1116 u24 24),Z4933,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1838,(R (R Z5864 u62 62) u126 126),Z1838,Z1838⟩,⟨(R u113 Z2602 113),Z7017,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u88 Z382 88),Z4086,(R Z7845 u64 64),(R u88 Z382 88)⟩,⟨(R u93 Z1293 93),(R (R Z5100 u62 62) u126 126),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2042,(R (R (R Z6318 u16 16) u80 80) u104 104),Z2042,Z2042⟩,⟨(R (R Z2865 u24 24) u64 64),(R Z7269 u104 104),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨Z557,Z4434,Z557,Z557⟩,⟨(R u84 Z1441 84),(R (R Z5266 u62 62) u126 126),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u60 Z2252 60),Z6580,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z7420 u16 16) u80 80),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3593,Z7546,(R u65 Z115 65)⟩,⟨(R Z904 u20 20),Z4815,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5620,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2491 49),(R Z6860 u104 104),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z285,Z3823,(R Z7753 u64 64),Z285⟩,⟨Z1167,Z4980,Z1167,Z1167⟩,⟨(R Z1867 u104 104),Z6012,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R Z2651 u20 20),Z7082,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z460,Z4150,Z460,Z460⟩,⟨Z1346,(R (R Z5125 u62 62) u126 126),Z1346,Z1346⟩,⟨(R u109 Z2128 109),(R (R (R Z6345 u16 16) u64 64) u80 80),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u113 Z2928 113),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z581,Z4535,Z581,Z581⟩,⟨(R u29 Z1475 29),(R (R Z5429 u62 62) u126 126),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R (R Z2292 u106 106) u124 124),Z6656,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨Z3325,(R (R Z7447 u16 16) u80 80),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3422,(R (R Z7468 u16 16) u80 80),(R u65 Z22 65)⟩,⟨(R Z617 u80 80),(R (R Z4687 u62 62) u126 126),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u29 Z1502 29),(R (R Z5479 u62 62) u126 126),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2322 109),Z6761,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R Z167 u20 20),Z3647,(R Z7610 u104 104),(R Z167 u20 20)⟩,⟨(R u88 (R u84 Z1020 84) 88),(R (R Z4857 u62 62) u126 126),(R u88 (R u84 Z1020 84) 88),(R u88 (R u84 Z1020 84) 88)⟩,⟨(R Z1788 u39 39),(R (R Z5696 u62 62) u126 126),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2524 49),(R (R Z6935 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z317,Z3882,(R Z7796 u64 64),Z317⟩,⟨(R u88 (R u84 Z1232 84) 88),Z5016,(R u88 (R u84 Z1232 84) 88),(R u88 (R u84 Z1232 84) 88)⟩,⟨Z1945,(R Z6202 u104 104),Z1945,Z1945⟩,⟨Z2772,(R (R Z7193 u16 16) u80 80),Z2772,Z2772⟩⟩,⟨⟨(R Z510 u106 106),Z4215,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1380,(R (R Z5188 u62 62) u126 126),Z1380,Z1380⟩,⟨Z2214,Z6428,Z2214,Z2214⟩,⟨(R u63 Z3012 63),(R Z7361 u64 64),(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3464,(R (R (R Z7487 u16 16) u64 64) u80 80),(R u1 Z39 1)⟩,⟨(R Z718 u80 80),Z4742,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1564 29),Z5536,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2382,(R (R Z6788 u16 16) u80 80),Z2382,Z2382⟩⟩,⟨⟨Z218,Z3715,(R Z7710 u104 104),Z218⟩,⟨(R u29 Z1044 29),Z4911,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1826,(R (R Z5759 u62 62) u126 126),Z1826,Z1826⟩,⟨(R u113 Z2557 113),Z6955,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u103 Z346 103),(R (R Z4041 u62 62) u126 126),Z7821,(R u103 Z346 103)⟩,⟨(R u88 Z1251 88),Z5064,(R u88 Z1251 88),(R u88 Z1251 88)⟩,⟨(R Z1976 u104 104),(R (R Z6294 u16 16) u80 80),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u103 Z2816 103),(R Z7240 u104 104),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z542,(R (R Z4364 u62 62) u126 126),Z542,Z542⟩,⟨Z1413,Z5241,Z1413,Z1413⟩,⟨Z2239,Z6536,Z2239,Z2239⟩,⟨(R u60 Z3067 60),(R (R Z7404 u16 16) u80 80),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3536,Z7519,(R u65 Z71 65)⟩,⟨Z776,Z4773,Z776,Z776⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5588,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6846,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z263,Z3763,Z7738,Z263⟩,⟨(R Z1121 u24 24),Z4954,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1846,Z5968,Z1846,Z1846⟩,⟨(R u113 Z2612 113),(R (R Z7068 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z406,(R (R Z4113 u62 62) u126 126),Z406,Z406⟩,⟨Z1315,Z5106,Z1315,Z1315⟩,⟨Z2046,(R (R Z6324 u16 16) u80 80),Z2046,Z2046⟩,⟨(R u88 Z2870 88),Z7278,(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨Z561,Z4472,Z561,Z561⟩,⟨(R u84 Z1447 84),(R (R Z5275 u62 62) u126 126),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u60 (R u42 Z2256 42) 60),Z6596,(R u60 (R u42 Z2256 42) 60),(R u60 (R u42 Z2256 42) 60)⟩,⟨(R (R (R Z3311 u124 124) u126 126) u127 127),(R (R Z7435 u16 16) u80 80),(R (R (R Z3311 u124 124) u126 126) u127 127),(R (R (R Z3311 u124 124) u126 126) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3613,Z7550,(R u65 Z125 65)⟩,⟨Z908,(R (R Z4824 u62 62) u126 126),Z908,Z908⟩,⟨Z1712,(R (R Z5641 u62 62) u126 126),Z1712,Z1712⟩,⟨(R u113 Z2507 113),Z6864,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z290,Z3827,(R Z7767 u64 64),Z290⟩,⟨(R Z1172 u24 24),Z4986,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u45 Z1879 45),(R Z6026 u64 64),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u84 Z2673 84),Z7088,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨(R u42 Z472 42),Z4156,(R u42 Z472 42),(R u42 Z472 42)⟩,⟨Z1354,Z5132,Z1354,Z1354⟩,⟨(R u42 Z2152 42),Z6360,(R u42 Z2152 42),(R u42 Z2152 42)⟩,⟨(R u60 (R u42 Z2949 42) 60),Z7311,(R u60 (R u42 Z2949 42) 60),(R u60 (R u42 Z2949 42) 60)⟩⟩,⟨⟨(R Z591 u16 16),(R (R Z4548 u62 62) u126 126),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u93 Z1485 93),Z5437,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2298 45),Z6680,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3337,(R (R (R Z7452 u16 16) u64 64) u80 80),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3433,(R (R (R Z7473 u16 16) u64 64) u80 80),(R u65 Z26 65)⟩,⟨(R u45 (R u29 Z638 29) 45),(R (R Z4704 u62 62) u126 126),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1508 29),(R (R Z5501 u62 62) u126 126),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2326 109),Z6770,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u84 Z177 84),Z3654,(R Z7622 u64 64),(R u84 Z177 84)⟩,⟨(R u84 Z1024 84),Z4864,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R u103 Z1798 103),Z5708,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u49 Z2529 49),(R (R Z6939 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u103 Z330 103),Z3886,(R Z7801 u104 104),(R u103 Z330 103)⟩,⟨(R u88 Z1236 88),Z5025,(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨Z1950,Z6224,Z1950,Z1950⟩,⟨(R Z2782 u126 126),(R (R Z7197 u16 16) u80 80),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z517,Z4232,Z517,Z517⟩,⟨Z1390,Z5213,Z1390,Z1390⟩,⟨Z2219,Z6496,Z2219,Z2219⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z7372 u104 104),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3489,Z7492,(R u1 Z43 1)⟩,⟨Z722,Z4753,Z722,Z722⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5542,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6809,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩⟩,⟨⟨(R u65 Z232 65),Z3722,Z7716,(R u65 Z232 65)⟩,⟨(R u93 Z1077 93),Z4922,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1830,(R (R Z5781 u62 62) u126 126),Z1830,Z1830⟩,⟨(R u49 Z2578 49),Z6995,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z357,Z4050,(R Z7831 u64 64),Z357⟩,⟨(R u29 Z1261 29),Z5088,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u103 Z2022 103),(R (R Z6306 u16 16) u80 80),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R Z2835 u127 127),(R Z7249 u104 104),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z546,Z4406,Z546,Z546⟩,⟨Z1419,Z5247,Z1419,Z1419⟩,⟨(R u42 Z2243 42),Z6548,(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R (R u60 Z3075 60) u64 64),(R (R Z7409 u16 16) u80 80),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3559,Z7525,(R u1 Z91 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z4782 u62 62) u126 126),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u88 Z1641 88),(R (R Z5596 u62 62) u126 126),(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨Z2467,Z6850,Z2467,Z2467⟩⟩,⟨⟨Z267,Z3771,(R Z7742 u104 104),Z267⟩,⟨(R u88 Z1135 88),Z4961,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1853,Z5980,Z1853,Z1853⟩,⟨(R u113 Z2616 113),(R (R Z7073 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4122,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1327,(R (R Z5113 u62 62) u126 126),Z1327,Z1327⟩,⟨Z2050,(R (R Z6332 u16 16) u80 80),Z2050,Z2050⟩,⟨Z2877,(R (R Z7293 u16 16) u80 80),Z2877,Z2877⟩⟩,⟨⟨Z565,(R (R Z4506 u62 62) u126 126),Z565,Z565⟩,⟨(R u84 Z1456 84),Z5299,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨Z2260,(R Z6606 u104 104),Z2260,Z2260⟩,⟨(R (R Z3315 u124 124) u127 127),(R (R Z7439 u16 16) u80 80),(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3617,Z7559,(R u65 Z129 65)⟩,⟨Z934,Z4833,Z934,Z934⟩,⟨Z1751,Z5653,Z1751,Z1751⟩,⟨(R u113 Z2511 113),(R Z6873 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z294,Z3854,(R Z7771 u104 104),Z294⟩,⟨(R u88 Z1180 88),Z4993,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R u109 Z1905 109),Z6060,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2694 49),Z7105,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u42 Z478 42),Z4171,(R u42 Z478 42),(R u42 Z478 42)⟩,⟨Z1358,Z5142,Z1358,Z1358⟩,⟨(R u42 Z2159 42),Z6374,(R u42 Z2159 42),(R u42 Z2159 42)⟩,⟨(R (R Z2994 u124 124) u126 126),Z7317,(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨Z599,Z4568,Z599,Z599⟩,⟨(R u93 Z1489 93),Z5443,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2303 45),(R Z6706 u64 64),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3357,(R (R Z7456 u16 16) u80 80),Z3357,Z3357⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3392,(R (R (R Z7461 u16 16) u80 80) u104 104),(R u1 Z5 1)⟩,⟨Z607,Z4607,Z607,Z607⟩,⟨(R u93 Z1494 93),Z5455,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2314 109),Z6725,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z152,Z3633,(R Z7580 u104 104),Z152⟩,⟨(R Z960 u20 20),Z4840,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R Z1762 u106 106),(R (R Z5661 u62 62) u126 126),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2516 113),(R (R Z6902 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z299,Z3863,Z7776,Z299⟩,⟨Z1190,Z5002,Z1190,Z1190⟩,⟨Z1925,Z6160,Z1925,Z1925⟩,⟨Z2734,(R (R Z7173 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z496,Z4194,Z496,Z496⟩,⟨Z1368,(R (R Z5155 u62 62) u126 126),Z1368,Z1368⟩,⟨Z2198,Z6388,Z2198,Z2198⟩,⟨Z2999,(R Z7331 u64 64),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3454,(R (R Z7480 u16 16) u80 80),(R u65 Z31 65)⟩,⟨Z671,Z4734,Z671,Z671⟩,⟨(R u93 Z1532 93),(R (R Z5519 u62 62) u126 126),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2333 45),(R (R Z6780 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R u84 Z183 84),Z3675,(R Z7697 u104 104),(R u84 Z183 84)⟩,⟨(R u84 Z1031 84),(R (R Z4896 u62 62) u126 126),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1819,(R (R Z5723 u62 62) u126 126),Z1819,Z1819⟩,⟨(R u113 Z2550 113),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u103 Z336 103),Z3996,(R (R Z7807 u64 64) u104 104),(R u103 Z336 103)⟩,⟨(R u88 Z1241 88),Z5047,(R u88 Z1241 88),(R u88 Z1241 88)⟩,⟨Z1968,Z6260,Z1968,Z1968⟩,⟨Z2787,Z7202,Z2787,Z2787⟩⟩,⟨⟨Z525,Z4314,Z525,Z525⟩,⟨Z1406,Z5225,Z1406,Z1406⟩,⟨Z2225,Z6516,Z2225,Z2225⟩,⟨(R u60 Z3054 60),(R Z7396 u64 64),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3501,Z7499,(R u65 Z64 65)⟩,⟨(R Z748 u16 16),Z4758,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1590 93),(R (R Z5557 u62 62) u126 126),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2412 109),Z6834,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z250,Z3741,(R Z7729 u64 64),Z250⟩,⟨Z1102,Z4928,Z1102,Z1102⟩,⟨Z1835,(R (R Z5812 u62 62) u126 126),Z1835,Z1835⟩,⟨(R u49 Z2589 49),(R Z7010 u104 104),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4070,Z7840,(R (R Z378 u16 16) u24 24)⟩,⟨(R u93 Z1286 93),Z5096,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R u103 Z2028 103) u104 104),(R (R Z6313 u16 16) u80 80),(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨Z2852,(R Z7264 u64 64),Z2852,Z2852⟩⟩,⟨⟨Z554,Z4426,Z554,Z554⟩,⟨(R u60 Z1429 60),Z5262,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2249,(R Z6572 u104 104),Z2249,Z2249⟩,⟨(R u63 Z3229 63),(R (R Z7417 u16 16) u80 80),(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3575,Z7535,(R u1 Z102 1)⟩,⟨Z883,Z4804,Z883,Z883⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5606 u62 62) u126 126),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2486 u80 80) u104 104),(R Z6856 u104 104),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩⟩,⟨⟨Z282,Z3799,Z7748,Z282⟩,⟨Z1148,Z4975,Z1148,Z1148⟩,⟨Z1864,(R Z6000 u104 104),Z1864,Z1864⟩,⟨(R u60 Z2639 60),(R (R Z7079 u16 16) u80 80),(R u60 Z2639 60),(R u60 Z2639 60)⟩⟩,⟨⟨(R u65 Z452 65),Z4143,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1341,Z5121,Z1341,Z1341⟩,⟨(R u45 (R u42 Z2084 42) 45),(R (R Z6341 u16 16) u80 80),(R u45 (R u42 Z2084 42) 45),(R u45 (R u42 Z2084 42) 45)⟩,⟨(R u49 Z2908 49),(R (R Z7301 u16 16) u80 80),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z574,Z4518,Z574,Z574⟩,⟨(R u29 Z1471 29),Z5422,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2286,Z6632,Z2286,Z2286⟩,⟨Z3320,(R (R Z7444 u16 16) u80 80),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3397,(R (R (R Z7465 u16 16) u80 80) u104 104),(R u65 Z19 65)⟩,⟨(R Z614 u80 80),(R (R Z4616 u62 62) u126 126),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1499 93),(R (R Z5462 u62 62) u126 126),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2318 109),Z6755,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨(R Z164 u20 20),Z3642,(R Z7589 u104 104),(R Z164 u20 20)⟩,⟨(R u88 (R u84 Z1016 84) 88),Z4850,(R u88 (R u84 Z1016 84) 88),(R u88 (R u84 Z1016 84) 88)⟩,⟨Z1774,(R (R Z5678 u62 62) u126 126),Z1774,Z1774⟩,⟨(R u113 Z2521 113),Z6929,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z305,Z3875,(R Z7786 u64 64),Z305⟩,⟨(R u88 Z1229 88),Z5008,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z1937,Z6184,Z1937,Z1937⟩,⟨Z2753,(R (R Z7189 u16 16) u80 80),Z2753,Z2753⟩⟩,⟨⟨(R Z507 u106 106),Z4208,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1375,(R (R Z5181 u62 62) u126 126),Z1375,Z1375⟩,⟨Z2210,Z6412,Z2210,Z2210⟩,⟨(R u63 (R u60 Z3006 60) 63),(R Z7354 u104 104),(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3460,(R (R Z7484 u16 16) u80 80),(R u1 Z36 1)⟩,⟨(R Z695 u16 16),Z4739,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1555 29),(R (R Z5530 u62 62) u126 126),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2357 109),(R (R (R Z6785 u16 16) u80 80) u104 104),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u84 Z187 84),Z3710,(R Z7706 u104 104),(R u84 Z187 84)⟩,⟨(R u84 Z1035 84),Z4907,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1823,(R (R Z5745 u62 62) u126 126),Z1823,Z1823⟩,⟨(R u113 Z2554 113),Z6950,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z343,Z4016,(R (R Z7816 u64 64) u104 104),Z343⟩,⟨(R u88 (R u84 Z1245 84) 88),Z5059,(R u88 (R u84 Z1245 84) 88),(R u88 (R u84 Z1245 84) 88)⟩,⟨(R Z1972 u104 104),Z6284,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u63 Z2802 63),Z7221,(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨Z536,(R (R Z4361 u62 62) u126 126),Z536,Z536⟩,⟨Z1410,Z5236,Z1410,Z1410⟩,⟨Z2236,(R Z6529 u64 64),Z2236,Z2236⟩,⟨(R u60 Z3061 60),(R (R Z7401 u16 16) u80 80),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3527,Z7516,(R u65 Z68 65)⟩,⟨(R Z772 u80 80),Z4769,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R Z5579 u62 62) u126 126),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨Z2435,Z6842,Z2435,Z2435⟩⟩,⟨⟨Z259,Z3760,(R Z7733 u104 104),Z259⟩,⟨(R Z1117 u24 24),(R (R Z4935 u62 62) u126 126),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1840,Z5874,Z1840,Z1840⟩,⟨(R u113 Z2603 113),Z7055,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u88 Z385 88),Z4088,(R Z7852 u64 64),(R u88 Z385 88)⟩,⟨Z1304,Z5103,Z1304,Z1304⟩,⟨Z2043,(R (R (R Z6320 u16 16) u80 80) u104 104),Z2043,Z2043⟩,⟨(R (R Z2866 u24 24) u64 64),(R (R Z7271 u64 64) u104 104),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨Z558,Z4446,Z558,Z558⟩,⟨Z1442,Z5268,Z1442,Z1442⟩,⟨(R u42 Z2253 42),Z6584,(R u42 Z2253 42),(R u42 Z2253 42)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R Z7421 u16 16) u80 80),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3594,Z7547,(R u65 Z116 65)⟩,⟨(R Z905 u20 20),Z4817,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5621,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2497 49),(R Z6861 u104 104),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z286,Z3824,Z7754,Z286⟩,⟨(R Z1169 u24 24),Z4981,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R Z1869 u104 104),Z6016,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u84 Z2661 84),Z7084,(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨Z465,Z4151,Z465,Z465⟩,⟨Z1347,Z5127,Z1347,Z1347⟩,⟨(R Z2133 u106 106),(R (R (R Z6346 u16 16) u64 64) u80 80),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u113 Z2933 113),Z7307,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z585,(R (R Z4545 u62 62) u126 126),Z585,Z585⟩,⟨(R u29 Z1477 29),Z5432,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R Z2293 u124 124),Z6664,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3328,(R (R Z7448 u16 16) u80 80),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3424,(R (R Z7469 u16 16) u80 80),(R u65 Z23 65)⟩,⟨(R u45 (R u29 Z628 29) 45),(R (R Z4688 u62 62) u126 126),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1503 29),Z5495,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2323 109),(R (R Z6764 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z172,Z3649,(R (R Z7611 u64 64) u104 104),Z172⟩,⟨(R u88 (R u84 Z1021 84) 88),Z4859,(R u88 (R u84 Z1021 84) 88),(R u88 (R u84 Z1021 84) 88)⟩,⟨Z1789,Z5698,Z1789,Z1789⟩,⟨(R u49 Z2525 49),(R (R Z6936 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z322 u39 39),Z3883,(R Z7797 u104 104),(R Z322 u39 39)⟩,⟨(R u88 (R u84 Z1233 84) 88),Z5017,(R u88 (R u84 Z1233 84) 88),(R u88 (R u84 Z1233 84) 88)⟩,⟨Z1946,Z6206,Z1946,Z1946⟩,⟨Z2776,(R (R (R Z7194 u16 16) u80 80) u104 104),Z2776,Z2776⟩⟩,⟨⟨(R Z511 u106 106),Z4216,(R Z511 u106 106),(R Z511 u106 106)⟩,⟨Z1381,Z5209,Z1381,Z1381⟩,⟨Z2215,Z6436,Z2215,Z2215⟩,⟨(R u63 Z3016 63),(R Z7362 u104 104),(R u63 Z3016 63),(R u63 Z3016 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3465,(R (R (R Z7488 u16 16) u64 64) u80 80),(R u1 Z40 1)⟩,⟨(R Z719 u80 80),Z4747,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1565 29),Z5537,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2383 45),(R (R Z6790 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3716,(R (R Z7711 u64 64) u104 104),(R u65 Z221 65)⟩,⟨(R u29 Z1050 29),Z4912,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1827,Z5774,Z1827,Z1827⟩,⟨(R u113 Z2558 113),Z6957,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z347,(R (R Z4042 u62 62) u126 126),(R Z7822 u64 64),Z347⟩,⟨Z1254,Z5067,Z1254,Z1254⟩,⟨(R u103 Z2015 103),(R (R Z6296 u16 16) u80 80),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u103 Z2819 103),Z7242,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z543,Z4370,Z543,Z543⟩,⟨Z1414,Z5242,Z1414,Z1414⟩,⟨Z2240,(R Z6538 u104 104),Z2240,Z2240⟩,⟨(R u60 Z3068 60),(R (R Z7405 u16 16) u80 80),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩⟩,⟨⟨⟨Z88,Z3540,Z7520,Z88⟩,⟨(R u49 (R u1 Z840 1) 49),Z4775,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5589,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6847 u64 64),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z264,Z3764,Z7739,Z264⟩,⟨(R u88 Z1124 88),Z4955,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1847,(R (R Z5970 u16 16) u80 80),Z1847,Z1847⟩,⟨(R u113 Z2613 113),(R (R Z7069 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4114 u62 62) u126 126),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1321,Z5109,Z1321,Z1321⟩,⟨Z2047,(R (R Z6326 u16 16) u80 80),Z2047,Z2047⟩,⟨Z2871,Z7280,Z2871,Z2871⟩⟩,⟨⟨Z562,Z4474,Z562,Z562⟩,⟨(R u84 Z1450 84),Z5279,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u42 Z2257 42),(R Z6598 u64 64),(R u42 Z2257 42),(R u42 Z2257 42)⟩,⟨(R (R (R Z3312 u124 124) u126 126) u127 127),(R (R (R Z7436 u16 16) u80 80) u104 104),(R (R (R Z3312 u124 124) u126 126) u127 127),(R (R (R Z3312 u124 124) u126 126) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3614,Z7553,(R u65 Z126 65)⟩,⟨(R u84 Z920 84),Z4826,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u42 Z1723 42),Z5643,(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨(R u113 Z2508 113),(R Z6868 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z291,Z3829,(R Z7768 u64 64),Z291⟩,⟨(R Z1173 u24 24),Z4987,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u45 Z1880 45),(R (R Z6041 u16 16) u80 80),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R Z2675 u124 124),Z7089,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u42 Z475 42),Z4166,(R u42 Z475 42),(R u42 Z475 42)⟩,⟨Z1355,Z5133,Z1355,Z1355⟩,⟨(R u42 Z2156 42),Z6364,(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨(R u60 (R u42 Z2960 42) 60),Z7313,(R u60 (R u42 Z2960 42) 60),(R u60 (R u42 Z2960 42) 60)⟩⟩,⟨⟨Z593,Z4555,Z593,Z593⟩,⟨(R u93 Z1486 93),Z5438,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2299 45),Z6692,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3339,(R (R (R Z7453 u16 16) u80 80) u104 104),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3434,(R (R Z7474 u16 16) u80 80),(R u65 Z27 65)⟩,⟨(R u109 (R u93 Z654 93) 109),(R (R Z4714 u62 62) u126 126),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1527 93),(R (R Z5504 u62 62) u126 126),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2328 109),(R Z6771 u104 104),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z178,Z3656,(R Z7631 u64 64),Z178⟩,⟨(R u88 (R u84 Z1026 84) 88),(R (R Z4866 u62 62) u126 126),(R u88 (R u84 Z1026 84) 88),(R u88 (R u84 Z1026 84) 88)⟩,⟨(R u103 Z1808 103),Z5711,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2530 49),(R (R Z6940 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z331,Z3973,(R (R Z7802 u64 64) u104 104),Z331⟩,⟨(R u88 Z1237 88),(R (R Z5027 u62 62) u126 126),(R u88 Z1237 88),(R u88 Z1237 88)⟩,⟨Z1956,Z6228,Z1956,Z1956⟩,⟨Z2783,(R (R Z7198 u16 16) u80 80),Z2783,Z2783⟩⟩,⟨⟨Z518,(R (R Z4245 u62 62) u126 126),Z518,Z518⟩,⟨Z1396,Z5217,Z1396,Z1396⟩,⟨Z2220,Z6500,Z2220,Z2220⟩,⟨(R (R Z3048 u124 124) u127 127),(R Z7374 u104 104),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3495,Z7494,(R u1 Z44 1)⟩,⟨Z724,Z4754,Z724,Z724⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5545,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u45 Z2395 45),(R Z6810 u104 104),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3733,Z7720,(R u65 Z233 65)⟩,⟨(R u93 Z1082 93),Z4923,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1831,(R (R Z5784 u62 62) u126 126),Z1831,Z1831⟩,⟨(R u49 Z2579 49),Z6998,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z360,Z4051,(R Z7832 u64 64),Z360⟩,⟨(R u29 Z1266 29),Z5089,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R (R u103 Z2024 103) u104 104),(R (R Z6308 u16 16) u80 80),(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨Z2840,Z7250,Z2840,Z2840⟩⟩,⟨⟨Z547,(R (R Z4414 u62 62) u126 126),Z547,Z547⟩,⟨(R u60 Z1420 60),Z5252,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u42 Z2244 42),Z6552,(R u42 Z2244 42),(R u42 Z2244 42)⟩,⟨(R (R u60 Z3077 60) u64 64),(R (R (R Z7410 u16 16) u64 64) u80 80),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3564,Z7529,(R u1 Z92 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4800,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u88 Z1647 88),Z5598,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨Z2473,Z6851,Z2473,Z2473⟩⟩,⟨⟨Z275,Z3773,(R Z7743 u104 104),Z275⟩,⟨(R u88 Z1136 88),(R (R Z4964 u62 62) u126 126),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z1854,Z5988,Z1854,Z1854⟩,⟨(R u113 Z2617 113),(R (R (R Z7074 u16 16) u80 80) u104 104),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4123,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1330,Z5115,Z1330,Z1330⟩,⟨(R Z2051 u39 39),(R (R Z6334 u16 16) u80 80),(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨(R u88 Z2879 88),(R (R Z7296 u16 16) u80 80),(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨Z567,(R (R Z4507 u62 62) u126 126),Z567,Z567⟩,⟨(R Z1462 u124 124),(R (R Z5301 u62 62) u126 126),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u60 Z2261 60),(R Z6608 u104 104),(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨(R (R Z3316 u124 124) u126 126),(R (R Z7440 u16 16) u80 80),(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3618,Z7562,(R u65 Z130 65)⟩,⟨Z936,Z4834,Z936,Z936⟩,⟨Z1754,Z5654,Z1754,Z1754⟩,⟨(R u113 Z2512 113),Z6875,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z295,Z3858,(R Z7772 u104 104),Z295⟩,⟨(R u88 Z1181 88),Z4996,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R u109 Z1906 109),Z6068,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2708 113),Z7126,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z480,Z4174,Z480,Z480⟩,⟨Z1359,Z5143,Z1359,Z1359⟩,⟨(R u42 Z2160 42),Z6376,(R u42 Z2160 42),(R u42 Z2160 42)⟩,⟨(R (R (R Z2995 u106 106) u124 124) u126 126),Z7318,(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R (R Z2995 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z600,(R (R Z4582 u62 62) u126 126),Z600,Z600⟩,⟨(R u93 Z1490 93),Z5445,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2305 45),(R Z6712 u64 64),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3359,(R (R Z7457 u16 16) u80 80),Z3359,Z3359⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3393,(R (R (R Z7462 u16 16) u80 80) u104 104),(R u1 Z11 1)⟩,⟨Z611,Z4608,Z611,Z611⟩,⟨(R u93 Z1495 93),Z5458,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2315 109),(R (R Z6733 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z159,Z3635,Z7581,Z159⟩,⟨(R u84 Z967 84),Z4844,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R Z1763 u106 106),Z5666,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2517 113),Z6903,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z300,Z3864,(R Z7781 u64 64),Z300⟩,⟨Z1193,Z5003,Z1193,Z1193⟩,⟨Z1927,(R (R Z6174 u16 16) u80 80),Z1927,Z1927⟩,⟨Z2738,(R Z7180 u104 104),Z2738,Z2738⟩⟩,⟨⟨Z497,Z4200,Z497,Z497⟩,⟨Z1369,Z5161,Z1369,Z1369⟩,⟨Z2199,Z6392,Z2199,Z2199⟩,⟨(R u63 (R u60 Z3000 60) 63),(R Z7345 u104 104),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3455,(R (R Z7481 u16 16) u80 80),(R u65 Z32 65)⟩,⟨(R Z692 u16 16),Z4736,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1534 93),Z5521,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 (R u42 Z2334 42) 45),(R (R Z6782 u16 16) u80 80),(R u45 (R u42 Z2334 42) 45),(R u45 (R u42 Z2334 42) 45)⟩⟩,⟨⟨(R u84 Z184 84),Z3691,Z7699,(R u84 Z184 84)⟩,⟨(R u88 (R u84 Z1032 84) 88),(R (R Z4899 u62 62) u126 126),(R u88 (R u84 Z1032 84) 88),(R u88 (R u84 Z1032 84) 88)⟩,⟨Z1820,Z5738,Z1820,Z1820⟩,⟨(R u113 Z2551 113),Z6946,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z340,Z4011,(R Z7809 u104 104),Z340⟩,⟨(R u88 Z1242 88),(R (R Z5049 u62 62) u126 126),(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨Z1969,(R Z6262 u104 104),Z1969,Z1969⟩,⟨(R u63 Z2789 63),Z7204,(R u63 Z2789 63),(R u63 Z2789 63)⟩⟩,⟨⟨Z531,Z4318,Z531,Z531⟩,⟨Z1407,Z5229,Z1407,Z1407⟩,⟨Z2229,Z6520,Z2229,Z2229⟩,⟨(R u60 Z3055 60),(R Z7397 u64 64),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3503,Z7512,(R u65 Z65 65)⟩,⟨Z750,Z4759,Z750,Z750⟩,⟨(R u93 Z1591 93),Z5573,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6839,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨Z255,Z3756,Z7730,Z255⟩,⟨Z1113,Z4931,Z1113,Z1113⟩,⟨Z1836,(R (R Z5855 u62 62) u126 126),Z1836,Z1836⟩,⟨(R u49 Z2590 49),(R (R Z7015 u64 64) u104 104),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4083,(R Z7841 u64 64),(R (R Z379 u16 16) u24 24)⟩,⟨(R u93 Z1287 93),Z5097,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u103 Z2029 103),(R (R Z6314 u16 16) u80 80),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R (R Z2862 u24 24) u64 64),(R Z7265 u104 104),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨Z555,Z4431,Z555,Z555⟩,⟨(R u60 Z1432 60),Z5263,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u60 Z2250 60),Z6576,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z7418 u16 16) u80 80),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3589,Z7536,(R u1 Z103 1)⟩,⟨Z900,Z4809,Z900,Z900⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5613,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2487 u80 80) u104 104),(R Z6857 u104 104),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩⟩,⟨⟨Z283,Z3800,Z7749,Z283⟩,⟨Z1160,(R (R Z4977 u62 62) u126 126),Z1160,Z1160⟩,⟨(R Z1865 u104 104),Z6004,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u60 Z2642 60),(R (R Z7080 u16 16) u80 80),(R u60 Z2642 60),(R u60 Z2642 60)⟩⟩,⟨⟨Z455,Z4145,Z455,Z455⟩,⟨Z1344,Z5122,Z1344,Z1344⟩,⟨(R u109 Z2121 109),(R (R Z6342 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u113 Z2921 113),(R (R Z7302 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z579,Z4520,Z579,Z579⟩,⟨(R u29 Z1473 29),Z5425,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R (R Z2289 u106 106) u124 124),Z6644,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨Z3321,(R (R (R Z7445 u16 16) u80 80) u104 104),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3399,(R (R (R Z7466 u16 16) u80 80) u104 104),(R u65 Z20 65)⟩,⟨Z615,(R (R Z4685 u62 62) u126 126),Z615,Z615⟩,⟨Z1500,Z5464,Z1500,Z1500⟩,⟨(R u109 Z2319 109),(R Z6756 u104 104),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R Z165 u20 20),Z3644,(R Z7597 u104 104),(R Z165 u20 20)⟩,⟨(R u84 Z1017 84),Z4854,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1786 u39 39),Z5693,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨Z2522,(R (R Z6932 u16 16) u80 80),Z2522,Z2522⟩⟩,⟨⟨Z308,Z3880,(R Z7790 u64 64),Z308⟩,⟨(R u88 Z1230 88),(R (R Z5010 u62 62) u126 126),(R u88 Z1230 88),(R u88 Z1230 88)⟩,⟨Z1940,Z6192,Z1940,Z1940⟩,⟨Z2763,(R (R Z7191 u16 16) u80 80),Z2763,Z2763⟩⟩,⟨⟨(R Z508 u106 106),Z4210,(R Z508 u106 106),(R Z508 u106 106)⟩,⟨Z1376,Z5183,Z1376,Z1376⟩,⟨Z2211,Z6416,Z2211,Z2211⟩,⟨(R u60 Z3009 60),Z7355,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3462,(R (R (R Z7485 u16 16) u64 64) u80 80),(R u1 Z37 1)⟩,⟨Z696,Z4740,Z696,Z696⟩,⟨(R u29 Z1556 29),Z5532,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2359 109),(R (R Z6786 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z189,Z3712,(R Z7707 u104 104),Z189⟩,⟨(R u84 Z1039 84),Z4908,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1824,(R (R Z5748 u62 62) u126 126),Z1824,Z1824⟩,⟨(R u113 Z2555 113),Z6952,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u103 Z344 103),Z4028,Z7818,(R u103 Z344 103)⟩,⟨(R u88 (R u84 Z1246 84) 88),Z5060,(R u88 (R u84 Z1246 84) 88),(R u88 (R u84 Z1246 84) 88)⟩,⟨(R Z1973 u104 104),Z6286,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u63 Z2805 63),Z7238,(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨Z539,(R (R Z4362 u62 62) u126 126),Z539,Z539⟩,⟨Z1411,Z5237,Z1411,Z1411⟩,⟨Z2237,(R Z6532 u64 64),Z2237,Z2237⟩,⟨(R u60 Z3062 60),(R (R Z7402 u16 16) u80 80),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3528,Z7517,(R u65 Z69 65)⟩,⟨(R Z773 u80 80),Z4770,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R Z5582 u62 62) u126 126),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R Z2456 u64 64),Z6843,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z261,Z3761,Z7734,Z261⟩,⟨(R Z1118 u24 24),Z4952,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1842,Z5956,Z1842,Z1842⟩,⟨(R u113 Z2604 113),Z7057,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u88 Z391 88),Z4099,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1307,Z5104,Z1307,Z1307⟩,⟨Z2044,(R (R Z6321 u16 16) u80 80),Z2044,Z2044⟩,⟨Z2867,Z7272,Z2867,Z2867⟩⟩,⟨⟨Z559,(R (R Z4462 u62 62) u126 126),Z559,Z559⟩,⟨(R u84 Z1444 84),Z5271,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u60 (R u42 Z2254 42) 60),Z6588,(R u60 (R u42 Z2254 42) 60),(R u60 (R u42 Z2254 42) 60)⟩,⟨(R u63 (R Z3237 u61 61) 63),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3595,Z7548,(R u65 Z117 65)⟩,⟨(R Z906 u20 20),Z4821,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5623 u62 62) u126 126),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2505 49),(R (R Z6862 u64 64) u104 104),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z287,Z3825,(R Z7758 u64 64),Z287⟩,⟨(R Z1170 u24 24),Z4982,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R Z1870 u104 104),Z6020,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u84 Z2667 84),Z7085,(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨(R u42 Z466 42),Z4152,(R u42 Z466 42),(R u42 Z466 42)⟩,⟨Z1350,Z5128,Z1350,Z1350⟩,⟨(R u42 Z2150 42),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u42 Z2150 42),(R u42 Z2150 42)⟩,⟨(R u113 Z2934 113),Z7309,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4546 u62 62) u126 126),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R (R u29 Z1483 29) u61 61),Z5433,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R (R Z2294 u106 106) u124 124),Z6668,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨Z3333,(R (R Z7450 u16 16) u80 80),Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3427,(R (R Z7471 u16 16) u80 80),(R u65 Z24 65)⟩,⟨(R u45 (R u29 Z634 29) 45),(R (R Z4702 u62 62) u126 126),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1505 29),(R (R Z5497 u62 62) u126 126),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2324 109),Z6766,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R u84 Z175 84),Z3651,Z7615,(R u84 Z175 84)⟩,⟨(R u88 (R u84 Z1022 84) 88),Z4862,(R u88 (R u84 Z1022 84) 88),(R u88 (R u84 Z1022 84) 88)⟩,⟨(R Z1791 u39 39),(R (R Z5700 u62 62) u126 126),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2526 49),(R (R Z6937 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z323 u39 39),Z3884,(R Z7798 u104 104),(R Z323 u39 39)⟩,⟨(R u88 (R u84 Z1234 84) 88),(R (R Z5019 u62 62) u126 126),(R u88 (R u84 Z1234 84) 88),(R u88 (R u84 Z1234 84) 88)⟩,⟨Z1947,Z6208,Z1947,Z1947⟩,⟨Z2779,(R (R Z7195 u16 16) u80 80),Z2779,Z2779⟩⟩,⟨⟨Z512,Z4220,Z512,Z512⟩,⟨Z1382,Z5211,Z1382,Z1382⟩,⟨Z2217,Z6440,Z2217,Z2217⟩,⟨(R u63 Z3018 63),(R Z7369 u64 64),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3467,Z7490,(R u1 Z41 1)⟩,⟨(R Z720 u80 80),(R (R Z4749 u62 62) u126 126),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5538,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u63 (R u45 Z2385 45) 63),(R (R Z6791 u16 16) u80 80),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩⟩,⟨⟨(R u65 Z226 65),Z3718,Z7712,(R u65 Z226 65)⟩,⟨(R u93 Z1070 93),Z4915,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1828,Z5775,Z1828,Z1828⟩,⟨Z2575,(R Z6993 u104 104),Z2575,Z2575⟩⟩,⟨⟨Z353,(R (R Z4043 u62 62) u126 126),(R Z7826 u64 64),Z353⟩,⟨(R u29 Z1255 29),Z5069,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u103 Z2016 103),(R (R Z6300 u16 16) u80 80),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u103 Z2823 103),Z7245,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z544,Z4378,Z544,Z544⟩,⟨Z1416,Z5243,Z1416,Z1416⟩,⟨Z2241,(R Z6540 u104 104),Z2241,Z2241⟩,⟨(R u60 Z3072 60),(R (R Z7407 u16 16) u80 80),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3542,Z7522,(R u1 Z89 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4779,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5593,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6848 u104 104),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z265,Z3765,(R Z7740 u64 64),Z265⟩,⟨(R u88 Z1133 88),Z4957,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1848,(R (R Z5972 u16 16) u80 80),Z1848,Z1848⟩,⟨(R u113 Z2614 113),(R (R Z7071 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4115 u62 62) u126 126),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1322,Z5110,Z1322,Z1322⟩,⟨Z2048,(R (R Z6328 u16 16) u80 80),Z2048,Z2048⟩,⟨(R u88 Z2873 88),(R Z7282 u64 64),(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨Z563,Z4475,Z563,Z563⟩,⟨Z1451,Z5281,Z1451,Z1451⟩,⟨(R u60 (R u42 Z2258 42) 60),(R Z6600 u64 64),(R u60 (R u42 Z2258 42) 60),(R u60 (R u42 Z2258 42) 60)⟩,⟨(R (R (R Z3313 u124 124) u126 126) u127 127),(R (R Z7437 u16 16) u80 80),(R (R (R Z3313 u124 124) u126 126) u127 127),(R (R (R Z3313 u124 124) u126 126) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3615,Z7554,(R u65 Z127 65)⟩,⟨(R u84 Z923 84),Z4827,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1735,(R (R Z5645 u62 62) u126 126),Z1735,Z1735⟩,⟨(R u113 Z2509 113),Z6869,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z292,Z3830,(R Z7769 u104 104),Z292⟩,⟨(R u88 Z1175 88),(R (R Z4989 u62 62) u126 126),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨(R Z1894 u39 39),(R (R Z6042 u16 16) u80 80),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u49 Z2682 49),Z7092,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z476,Z4167,Z476,Z476⟩,⟨Z1356,(R (R Z5136 u62 62) u126 126),Z1356,Z1356⟩,⟨(R u42 Z2157 42),Z6366,(R u42 Z2157 42),(R u42 Z2157 42)⟩,⟨(R u60 (R u42 Z2962 42) 60),Z7314,(R u60 (R u42 Z2962 42) 60),(R u60 (R u42 Z2962 42) 60)⟩⟩,⟨⟨Z594,Z4556,Z594,Z594⟩,⟨(R u93 Z1487 93),Z5439,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2301 45),Z6696,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3351,(R (R Z7454 u16 16) u80 80),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3437,(R (R Z7476 u16 16) u80 80),(R u65 Z28 65)⟩,⟨(R u109 (R u93 Z660 93) 109),(R (R Z4715 u62 62) u126 126),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1528 93),Z5510,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2329,Z6776,Z2329,Z2329⟩⟩,⟨⟨Z180,Z3668,(R Z7689 u104 104),Z180⟩,⟨(R u88 (R u84 Z1027 84) 88),Z4872,(R u88 (R u84 Z1027 84) 88),(R u88 (R u84 Z1027 84) 88)⟩,⟨(R u103 Z1809 103),Z5712,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2531 49),(R (R Z6941 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u103 Z333 103),Z3975,(R Z7803 u104 104),(R u103 Z333 103)⟩,⟨(R u88 (R u84 Z1238 84) 88),Z5042,(R u88 (R u84 Z1238 84) 88),(R u88 (R u84 Z1238 84) 88)⟩,⟨Z1957,(R (R Z6236 u16 16) u80 80),Z1957,Z1957⟩,⟨(R Z2784 u126 126),(R (R Z7199 u16 16) u80 80),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z519,(R (R Z4246 u62 62) u126 126),Z519,Z519⟩,⟨Z1400,Z5218,Z1400,Z1400⟩,⟨Z2222,(R Z6504 u104 104),Z2222,Z2222⟩,⟨(R Z3049 u124 124),(R (R Z7376 u64 64) u104 104),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3496,Z7495,(R u1 Z45 1)⟩,⟨(R Z745 u16 16),Z4755,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1580 93),(R (R Z5549 u62 62) u126 126),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6830,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩⟩,⟨⟨(R u65 Z239 65),Z3735,Z7721,(R u65 Z239 65)⟩,⟨(R u93 Z1083 93),Z4924,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1832,Z5803,Z1832,Z1832⟩,⟨(R u49 Z2586 49),Z6999,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z366,Z4052,Z7834,Z366⟩,⟨(R u29 Z1267 29),Z5090,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R (R u103 Z2025 103) u104 104),(R (R Z6309 u16 16) u80 80),(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨Z2841,Z7251,Z2841,Z2841⟩⟩,⟨⟨Z548,(R (R Z4415 u62 62) u126 126),Z548,Z548⟩,⟨(R u60 Z1423 60),(R (R Z5256 u62 62) u126 126),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u60 (R u42 Z2245 42) 60),Z6560,(R u60 (R u42 Z2245 42) 60),(R u60 (R u42 Z2245 42) 60)⟩,⟨(R (R u60 Z3078 60) u64 64),(R (R Z7412 u16 16) u80 80),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3566,Z7532,(R u1 Z99 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4801,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u88 Z1650 88),Z5599,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R Z2482 u104 104),Z6853,(R Z2482 u104 104),(R Z2482 u104 104)⟩⟩,⟨⟨Z276,Z3793,(R Z7745 u104 104),Z276⟩,⟨(R u88 Z1137 88),Z4968,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1858,Z5992,Z1858,Z1858⟩,⟨Z2626,(R (R Z7076 u16 16) u80 80),Z2626,Z2626⟩⟩,⟨⟨(R u65 Z441 65),Z4124,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1333,Z5116,Z1333,Z1333⟩,⟨(R Z2053 u39 39),(R (R Z6336 u16 16) u80 80),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u88 Z2881 88),(R (R Z7298 u16 16) u80 80),(R u88 Z2881 88),(R u88 Z2881 88)⟩⟩,⟨⟨Z568,(R (R Z4508 u62 62) u126 126),Z568,Z568⟩,⟨(R u29 Z1468 29),(R (R Z5305 u62 62) u126 126),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2273,(R Z6620 u104 104),Z2273,Z2273⟩,⟨Z3317,(R (R Z7441 u16 16) u80 80),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z141,Z3619,Z7564,Z141⟩,⟨(R Z957 u20 20),(R (R Z4836 u62 62) u126 126),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R Z1759 u106 106),Z5657,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2513 113),(R Z6877 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z296,Z3859,(R Z7773 u104 104),Z296⟩,⟨(R u88 Z1183 88),Z4997,(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6092,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u113 Z2719 113),(R (R Z7151 u64 64) u104 104),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z486,(R (R Z4182 u62 62) u126 126),Z486,Z486⟩,⟨Z1360,Z5144,Z1360,Z1360⟩,⟨(R u42 Z2162 42),Z6378,(R u42 Z2162 42),(R u42 Z2162 42)⟩,⟨(R (R Z2996 u106 106) u124 124),(R Z7319 u64 64),(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨Z601,(R (R Z4583 u62 62) u126 126),Z601,Z601⟩,⟨(R u93 Z1491 93),Z5448,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2306 45),(R (R Z6716 u16 16) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3366,(R (R Z7458 u16 16) u80 80),Z3366,Z3366⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3394,(R (R (R Z7463 u16 16) u80 80) u104 104),(R u1 Z12 1)⟩,⟨(R Z612 u80 80),(R (R Z4614 u62 62) u126 126),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1497 93),Z5459,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2316 109),(R (R Z6749 u16 16) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨(R Z162 u20 20),Z3639,Z7586,(R Z162 u20 20)⟩,⟨Z979,(R (R Z4847 u62 62) u126 126),Z979,Z979⟩,⟨Z1765,(R (R Z5670 u62 62) u126 126),Z1765,Z1765⟩,⟨(R u113 Z2518 113),Z6911,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z302,Z3866,Z7782,Z302⟩,⟨Z1200,Z5006,Z1200,Z1200⟩,⟨Z1928,(R (R Z6176 u16 16) u80 80),Z1928,Z1928⟩,⟨Z2747,Z7182,Z2747,Z2747⟩⟩,⟨⟨Z499,Z4202,Z499,Z499⟩,⟨Z1370,(R (R Z5163 u62 62) u126 126),Z1370,Z1370⟩,⟨Z2205,Z6396,Z2205,Z2205⟩,⟨(R u63 (R u60 Z3004 60) 63),Z7350,(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3456,(R (R (R Z7482 u16 16) u64 64) u80 80),(R u65 Z34 65)⟩,⟨(R Z693 u16 16),Z4737,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1553,Z5526,Z1553,Z1553⟩,⟨(R u45 (R u42 Z2336 42) 45),(R (R Z6783 u16 16) u80 80),(R u45 (R u42 Z2336 42) 45),(R u45 (R u42 Z2336 42) 45)⟩⟩,⟨⟨Z185,Z3707,(R Z7704 u64 64),Z185⟩,⟨(R u88 (R u84 Z1033 84) 88),Z4904,(R u88 (R u84 Z1033 84) 88),(R u88 (R u84 Z1033 84) 88)⟩,⟨Z1821,Z5739,Z1821,Z1821⟩,⟨(R u113 Z2552 113),Z6948,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u103 Z341 103),Z4012,(R (R Z7811 u64 64) u104 104),(R u103 Z341 103)⟩,⟨(R u88 Z1243 88),(R (R Z5052 u62 62) u126 126),(R u88 Z1243 88),(R u88 Z1243 88)⟩,⟨Z1970,Z6270,Z1970,Z1970⟩,⟨(R u63 Z2792 63),Z7208,(R u63 Z2792 63),(R u63 Z2792 63)⟩⟩,⟨⟨Z533,Z4326,Z533,Z533⟩,⟨Z1408,Z5231,Z1408,Z1408⟩,⟨Z2230,Z6524,Z2230,Z2230⟩,⟨(R u60 Z3056 60),(R (R Z7398 u16 16) u80 80),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3505,Z7513,(R u65 Z66 65)⟩,⟨Z767,Z4764,Z767,Z767⟩,⟨(R u93 Z1593 93),(R (R Z5575 u62 62) u126 126),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2421 109),(R Z6840 u104 104),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z256,Z3758,(R Z7731 u64 64),Z256⟩,⟨Z1114,Z4932,Z1114,Z1114⟩,⟨Z1837,(R (R Z5858 u62 62) u126 126),Z1837,Z1837⟩,⟨(R u49 Z2591 49),Z7016,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z380,Z4084,(R Z7842 u64 64),Z380⟩,⟨(R u93 Z1292 93),Z5098,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2041,(R (R Z6316 u16 16) u80 80),Z2041,Z2041⟩,⟨(R (R Z2864 u24 24) u64 64),(R Z7266 u104 104),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨Z556,Z4432,Z556,Z556⟩,⟨Z1440,Z5264,Z1440,Z1440⟩,⟨Z2251,Z6578,Z2251,Z2251⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z7419 u16 16) u80 80),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3591,Z7537,(R u1 Z104 1)⟩,⟨Z901,(R (R Z4811 u62 62) u126 126),Z901,Z901⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5615 u62 62) u126 126),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2490 49),(R Z6858 u104 104),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z284,Z3821,Z7752,Z284⟩,⟨Z1161,Z4979,Z1161,Z1161⟩,⟨(R Z1866 u104 104),Z6008,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u60 Z2645 60),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨Z459,Z4146,Z459,Z459⟩,⟨Z1345,Z5123,Z1345,Z1345⟩,⟨(R u109 Z2122 109),(R (R Z6344 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u113 Z2927 113),(R (R Z7305 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z580,Z4532,Z580,Z580⟩,⟨(R u29 Z1474 29),Z5426,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R (R Z2291 u106 106) u124 124),Z6648,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨Z3323,(R (R Z7446 u16 16) u80 80),Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3413,(R (R (R (R Z7467 u16 16) u64 64) u80 80) u104 104),(R u65 Z21 65)⟩,⟨(R Z616 u80 80),(R (R Z4686 u62 62) u126 126),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u29 Z1501 29),(R (R Z5471 u62 62) u126 126),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2320 109),Z6758,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨(R Z166 u20 20),Z3645,(R Z7609 u104 104),(R Z166 u20 20)⟩,⟨(R u84 Z1018 84),Z4855,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R Z1787 u39 39),Z5694,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2523 49),(R (R Z6933 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z314,Z3881,(R Z7795 u64 64),Z314⟩,⟨(R u88 Z1231 88),Z5012,(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨Z1943,Z6200,Z1943,Z1943⟩,⟨Z2770,(R (R Z7192 u16 16) u80 80),Z2770,Z2770⟩⟩,⟨⟨(R Z509 u106 106),Z4212,(R Z509 u106 106),(R Z509 u106 106)⟩,⟨Z1378,(R (R Z5185 u62 62) u126 126),Z1378,Z1378⟩,⟨Z2212,Z6424,Z2212,Z2212⟩,⟨(R u63 Z3011 63),Z7359,(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3463,(R (R Z7486 u16 16) u80 80),(R u1 Z38 1)⟩,⟨Z714,Z4741,Z714,Z714⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5533,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u109 Z2364 109),(R (R Z6787 u16 16) u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3713,(R Z7709 u104 104),(R u1 Z195 1)⟩,⟨Z1042,Z4910,Z1042,Z1042⟩,⟨Z1825,Z5757,Z1825,Z1825⟩,⟨(R u113 Z2556 113),Z6953,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u103 Z345 103),Z4036,Z7820,(R u103 Z345 103)⟩,⟨(R u88 Z1247 88),Z5062,(R u88 Z1247 88),(R u88 Z1247 88)⟩,⟨(R Z1974 u104 104),Z6288,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R Z2810 u39 39),Z7239,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z541,(R (R Z4363 u62 62) u126 126),Z541,Z541⟩,⟨Z1412,Z5238,Z1412,Z1412⟩,⟨Z2238,Z6534,Z2238,Z2238⟩,⟨(R u60 Z3066 60),(R (R (R Z7403 u16 16) u80 80) u104 104),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3531,Z7518,(R u65 Z70 65)⟩,⟨(R Z774 u80 80),Z4771,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5587,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R Z2457 u16 16),Z6845,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z262,Z3762,Z7736,Z262⟩,⟨(R Z1119 u24 24),Z4953,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1844,Z5960,Z1844,Z1844⟩,⟨(R u113 Z2605 113),Z7066,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4100,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1309,Z5105,Z1309,Z1309⟩,⟨Z2045,(R (R Z6322 u16 16) u80 80),Z2045,Z2045⟩,⟨Z2868,Z7275,Z2868,Z2868⟩⟩,⟨⟨Z560,(R (R Z4463 u62 62) u126 126),Z560,Z560⟩,⟨Z1445,Z5272,Z1445,Z1445⟩,⟨(R u42 Z2255 42),Z6592,(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨Z3310,(R (R Z7434 u16 16) u80 80),Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3596,Z7549,(R u65 Z118 65)⟩,⟨(R Z907 u20 20),Z4822,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5639,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2506 113),Z6863,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z288,Z3826,(R Z7762 u64 64),Z288⟩,⟨(R Z1171 u24 24),Z4985,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1871,Z6024,Z1871,Z1871⟩,⟨(R u84 Z2670 84),Z7086,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨Z471,Z4154,Z471,Z471⟩,⟨Z1353,Z5129,Z1353,Z1353⟩,⟨(R u42 Z2151 42),Z6352,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨Z2946,Z7310,Z2946,Z2946⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z4547 u62 62) u126 126),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u93 Z1484 93),Z5434,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2297 45),(R Z6670 u64 64),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3335,(R (R Z7451 u16 16) u80 80),Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3432,(R (R Z7472 u16 16) u80 80),(R u65 Z25 65)⟩,⟨(R u45 (R u29 Z637 29) 45),(R (R Z4703 u62 62) u126 126),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1506 29),Z5499,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2325 109),Z6769,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z176,Z3652,Z7616,Z176⟩,⟨(R u84 Z1023 84),Z4863,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R u103 Z1796 103),(R (R Z5703 u62 62) u126 126),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2528 49),(R (R (R Z6938 u16 16) u80 80) u104 104),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z328,Z3885,(R Z7800 u104 104),Z328⟩,⟨(R u88 Z1235 88),Z5023,(R u88 Z1235 88),(R u88 Z1235 88)⟩,⟨Z1948,Z6210,Z1948,Z1948⟩,⟨(R Z2781 u126 126),(R (R Z7196 u16 16) u80 80),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z513,Z4231,Z513,Z513⟩,⟨Z1383,Z5212,Z1383,Z1383⟩,⟨Z2218,Z6444,Z2218,Z2218⟩,⟨(R (R Z3046 u124 124) u127 127),(R Z7371 u104 104),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3488,Z7491,(R u1 Z42 1)⟩,⟨(R Z721 u80 80),Z4751,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1567 29),(R (R Z5540 u62 62) u126 126),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2386 45),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3719,Z7715,(R u65 Z227 65)⟩,⟨(R u93 Z1076 93),(R (R Z4919 u62 62) u126 126),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1829,(R (R Z5777 u62 62) u126 126),Z1829,Z1829⟩,⟨(R u49 Z2576 49),Z6994,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z354,(R (R Z4044 u62 62) u126 126),Z7830,Z354⟩,⟨(R u29 Z1260 29),(R (R Z5071 u62 62) u126 126),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u103 Z2021 103),(R (R Z6305 u16 16) u80 80),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u103 Z2832 103),Z7248,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z545,Z4388,Z545,Z545⟩,⟨(R u60 Z1417 60),(R (R Z5245 u62 62) u126 126),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2242,Z6546,Z2242,Z2242⟩,⟨(R (R u60 Z3073 60) u64 64),(R (R Z7408 u16 16) u80 80),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3555,Z7524,(R u1 Z90 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4780,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u88 Z1637 88),Z5594,(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R (R Z2461 u16 16) u64 64),Z6849,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩⟩,⟨⟨Z266,Z3767,(R Z7741 u104 104),Z266⟩,⟨(R u88 Z1134 88),Z4960,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1852,Z5976,Z1852,Z1852⟩,⟨(R u113 Z2615 113),(R (R Z7072 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4116 u62 62) u126 126),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1323,Z5111,Z1323,Z1323⟩,⟨Z2049,(R (R Z6330 u16 16) u80 80),Z2049,Z2049⟩,⟨(R u88 Z2875 88),(R Z7291 u64 64),(R u88 Z2875 88),(R u88 Z2875 88)⟩⟩,⟨⟨Z564,Z4491,Z564,Z564⟩,⟨(R u84 Z1453 84),(R (R Z5283 u62 62) u126 126),(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u60 Z2259 60),(R Z6604 u104 104),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R (R Z3314 u126 126) u127 127),(R (R Z7438 u16 16) u80 80),(R (R Z3314 u126 126) u127 127),(R (R Z3314 u126 126) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3616,Z7555,(R u65 Z128 65)⟩,⟨Z926,Z4829,Z926,Z926⟩,⟨Z1750,(R (R Z5648 u62 62) u126 126),Z1750,Z1750⟩,⟨(R u113 Z2510 113),Z6871,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z293,Z3832,(R Z7770 u104 104),Z293⟩,⟨(R u88 Z1179 88),Z4991,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6052,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u49 Z2693 49),Z7096,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u42 Z477 42),Z4168,(R u42 Z477 42),(R u42 Z477 42)⟩,⟨Z1357,Z5139,Z1357,Z1357⟩,⟨(R u42 Z2158 42),Z6368,(R u42 Z2158 42),(R u42 Z2158 42)⟩,⟨(R (R (R Z2993 u106 106) u124 124) u126 126),Z7316,(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R (R Z2993 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z595,Z4567,Z595,Z595⟩,⟨(R u93 Z1488 93),(R (R Z5441 u62 62) u126 126),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2302 45),Z6704,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3352,(R (R Z7455 u16 16) u80 80),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3451,(R (R Z7477 u16 16) u80 80),(R u65 Z29 65)⟩,⟨(R u109 (R u93 Z663 93) 109),(R (R Z4716 u62 62) u126 126),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1529 93),Z5515,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 (R u42 Z2330 42) 45),(R Z6778 u64 64),(R u45 (R u42 Z2330 42) 45),(R u45 (R u42 Z2330 42) 45)⟩⟩,⟨⟨(R u84 Z181 84),Z3671,Z7692,(R u84 Z181 84)⟩,⟨(R u88 (R u84 Z1028 84) 88),(R (R Z4874 u62 62) u126 126),(R u88 (R u84 Z1028 84) 88),(R u88 (R u84 Z1028 84) 88)⟩,⟨Z1815,(R (R Z5715 u62 62) u126 126),Z1815,Z1815⟩,⟨(R u49 Z2532 49),(R (R Z6943 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z334,Z3976,(R Z7805 u104 104),Z334⟩,⟨(R u88 (R u84 Z1239 84) 88),Z5043,(R u88 (R u84 Z1239 84) 88),(R u88 (R u84 Z1239 84) 88)⟩,⟨Z1960,Z6244,Z1960,Z1960⟩,⟨(R Z2785 u126 126),(R (R Z7200 u16 16) u80 80),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z522,(R (R Z4247 u62 62) u126 126),Z522,Z522⟩,⟨Z1401,(R (R Z5220 u62 62) u126 126),Z1401,Z1401⟩,⟨Z2223,Z6508,Z2223,Z2223⟩,⟨(R (R Z3050 u124 124) u127 127),Z7383,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3498,Z7497,(R u65 Z62 65)⟩,⟨(R Z746 u16 16),Z4756,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1581 93),Z5553,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2409 109),(R Z6831 u104 104),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z244,Z3737,(R Z7722 u64 64),Z244⟩,⟨Z1091,Z4926,Z1091,Z1091⟩,⟨Z1833,(R (R Z5805 u62 62) u126 126),Z1833,Z1833⟩,⟨(R u49 Z2587 49),(R Z7001 u104 104),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4056,(R Z7836 u64 64),(R (R Z374 u16 16) u24 24)⟩,⟨Z1278,Z5091,Z1278,Z1278⟩,⟨(R (R u103 Z2026 103) u104 104),(R (R Z6310 u16 16) u80 80),(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨Z2843,(R Z7257 u104 104),Z2843,Z2843⟩⟩,⟨⟨Z550,(R (R Z4416 u62 62) u126 126),Z550,Z550⟩,⟨Z1425,Z5258,Z1425,Z1425⟩,⟨(R u42 Z2246 42),Z6564,(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7414 u16 16) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3572,Z7533,(R u1 Z100 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4802,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1655 u80 80),Z5602,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R (R Z2483 u80 80) u104 104),Z6854,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩⟩,⟨⟨Z277,Z3794,(R Z7746 u104 104),Z277⟩,⟨Z1140,Z4969,Z1140,Z1140⟩,⟨Z1859,Z5996,Z1859,Z1859⟩,⟨Z2628,(R (R Z7077 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨(R u65 Z446 65),Z4134,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1336,Z5117,Z1336,Z1336⟩,⟨Z2056,(R (R Z6338 u16 16) u80 80),Z2056,Z2056⟩,⟨(R u88 Z2884 88),(R (R (R Z7299 u16 16) u80 80) u104 104),(R u88 Z2884 88),(R u88 Z2884 88)⟩⟩,⟨⟨Z569,Z4516,Z569,Z569⟩,⟨(R u29 Z1469 29),(R (R Z5308 u62 62) u126 126),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2275,(R Z6624 u104 104),Z2275,Z2275⟩,⟨Z3318,(R (R Z7442 u16 16) u80 80),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z146,Z3620,(R Z7565 u64 64),Z146⟩,⟨(R Z958 u20 20),Z4838,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R Z1760 u106 106),Z5658,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2514 113),(R Z6883 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z297,Z3860,(R Z7774 u104 104),Z297⟩,⟨(R u88 Z1184 88),Z4998,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6096,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u113 Z2720 113),Z7155,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z488,(R (R Z4183 u62 62) u126 126),Z488,Z488⟩,⟨Z1362,(R (R Z5146 u62 62) u126 126),Z1362,Z1362⟩,⟨Z2189,Z6380,Z2189,Z2189⟩,⟨(R (R Z2997 u106 106) u126 126),Z7323,(R (R Z2997 u106 106) u126 126),(R (R Z2997 u106 106) u126 126)⟩⟩,⟨⟨Z605,(R (R Z4584 u62 62) u126 126),Z605,Z605⟩,⟨(R u93 Z1492 93),Z5449,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R (R u45 Z2312 45) u61 61),Z6722,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3384,(R (R Z7459 u16 16) u80 80),Z3384,Z3384⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35402 ok35402)
