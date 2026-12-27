import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s26245 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 954857684640227372) (lf 57349) (lf 57349)) (node (lf 128104447402149) (lf 954862088324022324) (lf 128104447402149) (lf 128104447402149)) (node (lf 1098999269653364884) (lf 1130533259848810532) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2056427) (lf 5906153528) (lf 2056427) (lf 2056427))) (node (node (lf 747680011046158471) (lf 1144037459110920259) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 1482805) (lf 123156980039726) (lf 1482805) (lf 1482805)) (node (lf 942181) (lf 138002668585030) (lf 942181) (lf 942181)) (lf 3359007)) (node (node (lf 1140957193) (lf 9150485859658302554128) (lf 1140957193) (lf 1140957193)) (node (lf 8389107765) (lf 139654620758136) (lf 8389107765) (lf 8389107765)) (node (lf 1621361843598311496) (lf 6124994647185017716744) (lf 1621361843598311496) (lf 1621361843598311496)) (lf 3375457)) (node (node (lf 1302559) (lf 1135017067730141256) (lf 1302559) (lf 1302559)) (node (lf 44535120437257) (lf 85221681184782) (lf 44535120437257) (lf 44535120437257)) (node (lf 139104933028069) (lf 140747421040660) (lf 139104933028069) (lf 139104933028069)) (lf 117660831580176))) (node (node (node (lf 1138823) (lf 12080144436) (lf 1138823) (lf 1138823)) (node (lf 15772016811) (lf 1753256) (lf 15772016811) (lf 15772016811)) (node (lf 1827037) (lf 91269867700262) (lf 1827037) (lf 1827037)) (node (lf 140204310388927) (lf 1044942872669519940) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 11342585993) (lf 756691608480759824) (lf 11342585993) (lf 11342585993)) (node (lf 31339772698647) (lf 105565330604086) (lf 31339772698647) (lf 31339772698647)) (node (lf 1990891) (lf 114359611883600) (lf 1990891) (lf 1990891)) (lf 3326247)) (node (node (lf 3422740499) (lf 92369581211678) (lf 3422740499) (lf 3422740499)) (node (lf 12819292335) (lf 936833943771676680) (lf 12819292335) (lf 12819292335)) (node (lf 16040960235) (lf 1044909887320539144) (lf 16040960235) (lf 16040960235)) (lf 3211631)) (node (node (lf 1581213) (lf 774711505488019486) (lf 1581213) (lf 1581213)) (node (lf 127557309112456) (lf 1130511268542185492) (lf 127557309112456) (lf 127557309112456)) (node (lf 69827109511223) (lf 9002947939163911618582) (lf 69827109511223) (lf 69827109511223)) (lf 116561320050772))) (node (node (node (lf 4630618117) (lf 13087801408) (lf 4630618117) (lf 4630618117)) (node (lf 1433647) (lf 7084369473998944649260) (lf 1433647) (lf 1433647)) (node (lf 16980386013) (lf 114359611818040) (lf 16980386013) (lf 16980386013)) (node (lf 1157564758855778496) (lf 140753863868486) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 10537246859) (lf 11275468816) (lf 10537246859) (lf 10537246859)) (node (lf 1107989974220062870) (lf 9150485886046581620800) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 15906709733) (lf 138004682096728) (lf 15906709733) (lf 15906709733)) (lf 3350935)) (node (node (lf 14295474325) (lf 136350717411448) (lf 14295474325) (lf 14295474325)) (node (lf 1613893) (lf 140746616168456) (lf 1613893) (lf 1613893)) (node (lf 69826438291503) (lf 1153012773467504652) (lf 69826438291503) (lf 69826438291503)) (lf 3391869)) (node (node (lf 10773348927599370608674) (lf 7822284265248361283614) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 16040845455) (lf 85222217941014) (lf 16040845455) (lf 16040845455)) (node (lf 140204310192311) (lf 1153029267752779812) (lf 140204310192311) (lf 140204310192311)) (lf 117658347659294))) (node (node (node (lf 1006706695) (lf 117661971939395) (lf 1006706695) (lf 1006706695)) (node (lf 3154485265) (lf 136350985551916) (lf 3154485265) (lf 3154485265)) (node (lf 17114587351) (lf 138001863196740) (lf 17114587351) (lf 17114587351)) (lf 3211529)) (node (node (lf 9731956875) (lf 9150395787665754980368) (lf 9731956875) (lf 9731956875)) (node (lf 94905178124558540946620442) (lf 9298113886230101524552) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 7449927751) (lf 1099008061853302892) (lf 7449927751) (lf 7449927751)) (lf 3260743)) (node (node (lf 12282159239) (lf 117659825045556) (lf 12282159239) (lf 12282159239)) (node (lf 12027736542807803314182) (lf 1044920335097200652) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16577880243) (lf 8560027918612425900046) (lf 16577880243) (lf 16577880243)) (lf 107213659176976)) (node (node (lf 10847144907794593103878) (lf 810742502201393196) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14430150867) (lf 1130538756467507222) (lf 14430150867) (lf 14430150867)) (node (lf 66528305946681) (lf 9076861023945032040484) (lf 66528305946681) (lf 66528305946681)) (lf 107214598897718)))) (node (node (node (node (lf 90119) (lf 13087637548) (lf 90119) (lf 90119)) (node (lf 127554691580068) (lf 12215189558) (lf 127554691580068) (lf 127554691580068)) (node (lf 135254830145746) (lf 1107975678689460260) (lf 135254830145746) (lf 135254830145746)) (node (lf 14020088513050675216444) (lf 1108015258624950328) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 9740205138888510980100) (lf 17047249022) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 64324987297813) (lf 7379517383576880857140) (lf 64324987297813) (lf 64324987297813)) (node (lf 843811) (lf 138004279394374) (lf 843811) (lf 843811)) (lf 3522847)) (node (node (lf 79724190736521) (lf 9150539902853831098384) (lf 79724190736521) (lf 79724190736521)) (node (lf 4362592303) (lf 698139315229851656) (lf 4362592303) (lf 4362592303)) (node (lf 128108608430249) (lf 1153011673687425032) (lf 128108608430249) (lf 128108608430249)) (lf 3514795)) (node (node (lf 10551960982613777399822) (lf 1135023664799907924) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 57730333810761) (lf 1044920335231418382) (lf 57730333810761) (lf 57730333810761)) (node (lf 136905641074869) (lf 738672806958759958) (lf 136905641074869) (lf 136905641074869)) (lf 13087408144))) (node (node (node (lf 1204363) (lf 117660831891510) (lf 1204363) (lf 1204363)) (node (lf 3020201997) (lf 16912810108) (lf 3020201997) (lf 3020201997)) (node (lf 1827027) (lf 1062940781927301158) (lf 1827027) (lf 1827027)) (node (lf 9408965512754617893054) (lf 9076861041537218084932) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 7379454313395251101828) (lf 7379409277394614468624) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 65424633159703) (lf 963880283634466870) (lf 65424633159703) (lf 65424633159703)) (node (lf 8929278100447367282850) (lf 1062963871671484496) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3309873)) (node (node (lf 12013723795) (lf 10604478494) (lf 12013723795) (lf 12013723795)) (node (lf 9371810785588483047582) (lf 1044920334828765192) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 68726792478765) (lf 8560226073697495678984) (lf 68726792478765) (lf 68726792478765)) (lf 3195253)) (node (node (lf 1843393) (lf 11275583518) (lf 1843393) (lf 1843393)) (node (lf 14027366541) (lf 81372115566612) (lf 14027366541) (lf 14027366541)) (node (lf 136905775538391) (lf 1153055655092715542) (lf 136905775538391) (lf 136905775538391)) (lf 1278019))) (node (node (node (lf 9463472261) (lf 954873085252239432) (lf 9463472261) (lf 9463472261)) (node (lf 96218744414351) (lf 7379562415175108132908) (lf 96218744414351) (lf 96218744414351)) (node (lf 14832803997) (lf 138004279394360) (lf 14832803997) (lf 14832803997)) (node (lf 3195139) (lf 1153055658985029712) (lf 3195139) (lf 3195139))) (node (node (lf 10537279629) (lf 6420241635954756255760) (lf 10537279629) (lf 10537279629)) (node (lf 66524816023605) (lf 9150539929242110165056) (lf 66524816023605) (lf 66524816023605)) (node (lf 16443613413) (lf 17181925464) (lf 16443613413) (lf 16443613413)) (lf 3506497)) (node (node (lf 99516339626117) (lf 864785696924631084) (lf 99516339626117) (lf 99516339626117)) (node (lf 11953940559313576148996) (lf 698140415009931276) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16040943791) (lf 9076861010750892507148) (lf 16040943791) (lf 16040943791)) (lf 3539325)) (node (node (lf 95119098552453) (lf 9371810767442782191646) (lf 95119098552453) (lf 95119098552453)) (node (lf 130856783577230) (lf 85222218055702) (lf 130856783577230) (lf 130856783577230)) (node (lf 9372063017957968232630) (lf 1107975676206039076) (lf 9372063017957968232630) (lf 9372063017957968232630)) (lf 13087522846))) (node (node (node (lf 1543626759) (lf 1135023662652096579) (lf 1543626759) (lf 1543626759)) (node (lf 167128854790160) (lf 9372080991117006307372) (lf 167128854790160) (lf 167128854790160)) (node (lf 1843297) (lf 138001863344196) (lf 1843297) (lf 1843297)) (lf 3326217)) (node (node (lf 10671480971) (lf 963870385479532560) (lf 10671480971) (lf 10671480971)) (node (lf 2056383) (lf 139651399532616) (lf 2056383) (lf 2056383)) (node (lf 6912794663) (lf 140754334613612) (lf 6912794663) (lf 6912794663)) (lf 3244369)) (node (node (lf 1237141) (lf 117659959263286) (lf 1237141) (lf 1237141)) (node (lf 44535120453701) (lf 1071941932861472780) (lf 44535120453701) (lf 44535120453701)) (node (lf 68727329415253) (lf 7674728318260832927758) (lf 68727329415253) (lf 68727329415253)) (lf 783715955024183312)) (node (node (lf 127005338443943) (lf 11544100908) (lf 127005338443943) (lf 127005338443943)) (node (lf 14430134419) (lf 137999715598372) (lf 14430134419) (lf 14430134419)) (node (lf 136905775554793) (lf 882796792335859750) (lf 136905775554793) (lf 136905775554793)) (lf 123158389915744)))) (node (node (node (node (lf 286739) (lf 117659421663278) (lf 286739) (lf 286739)) (node (lf 127554691563656) (lf 954873083440300104) (lf 127554691563656) (lf 127554691563656)) (node (lf 135254830145686) (lf 91269867438118) (lf 135254830145686) (lf 135254830145686)) (node (lf 1153060609606975724) (lf 936856480001867844) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 1188989885118226436) (lf 1144052852273938499) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 134702322458773) (lf 963880283500249140) (lf 134702322458773) (lf 134702322458773)) (node (lf 1925349) (lf 138004682096710) (lf 1925349) (lf 1925349)) (lf 3260709)) (node (node (lf 114908697059465) (lf 123154966773776) (lf 114908697059465) (lf 114908697059465)) (node (lf 8523341879) (lf 747682759421771784) (lf 8523341879) (lf 8523341879)) (node (lf 1117020816129425608) (lf 140746615619592) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3178857)) (node (node (lf 1302685) (lf 139652339302526) (lf 1302685) (lf 1302685)) (node (lf 128107132035269) (lf 1130534357884059662) (lf 128107132035269) (lf 128107132035269)) (node (lf 134705544077493) (lf 747680006213517334) (lf 134705544077493) (lf 134705544077493)) (lf 107212988186654))) (node (node (node (lf 7158066364012550996100) (lf 1144014369366499382) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 95119232770189) (lf 95669054717996) (lf 95119232770189) (lf 95119232770189)) (node (lf 1728667) (lf 1107976778201088038) (lf 1728667) (lf 1728667)) (node (lf 141304358969569) (lf 140751447654470) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 11476787339) (lf 9150296708473952649232) (lf 11476787339) (lf 11476787339)) (node (lf 135801968418983) (lf 14362787894) (lf 135801968418983) (lf 135801968418983)) (node (lf 7047258181) (lf 1107999867945271376) (lf 7047258181) (lf 7047258181)) (lf 3408183)) (node (node (lf 10182981059645083369476) (lf 94569275555884) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 17248559295) (lf 1071941932593037320) (lf 17248559295) (lf 17248559295)) (node (lf 139104127639725) (lf 9076861008551869251592) (lf 139104127639725) (lf 139104127639725)) (lf 3277175)) (node (node (lf 352291) (lf 94568603549726) (lf 352291) (lf 352291)) (node (lf 14832672909) (lf 1062934734143586324) (lf 14832672909) (lf 14832672909)) (node (lf 140204444672183) (lf 1153012775078117412) (lf 140204444672183) (lf 140204444672183)) (lf 139648916750462))) (node (node (node (lf 10000375941) (lf 1008916280780783688) (lf 10000375941) (lf 10000375941)) (node (lf 131404458746023) (lf 109962706092076) (lf 131404458746023) (lf 131404458746023)) (node (lf 1826911) (lf 134150821412920) (lf 1826911) (lf 1826911)) (node (lf 3293443) (lf 140753863868504) (lf 3293443) (lf 3293443))) (node (node (lf 11610988677) (lf 9150359758868735950864) (lf 11610988677) (lf 11610988677)) (node (lf 1405189058732695604) (lf 1117010368217940032) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 16443547813) (lf 1130534363923857512) (lf 16443547813) (lf 16443547813)) (lf 3195205)) (node (node (lf 7822230220957683957892) (lf 11544002604) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 15369576645) (lf 85221546852364) (lf 15369576645) (lf 15369576645)) (node (lf 17114718383) (lf 7674512145478718750734) (lf 17114718383) (lf 17114718383)) (lf 3441023)) (node (node (lf 99517413499013) (lf 9371900839435329765406) (lf 99517413499013) (lf 99517413499013)) (node (lf 184723389874192) (lf 137998776336406) (lf 184723389874192) (lf 184723389874192)) (node (lf 2039929) (lf 8707800041680603316260) (lf 2039929) (lf 2039929)) (lf 1135014319085289502))) (node (node (node (lf 4764917767) (lf 1753155) (lf 4764917767) (lf 4764917767)) (node (lf 92487031301390908245950482) (lf 9371765740242601426990) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1585320401457348688) (lf 1130533261996294212) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3162383)) (node (node (lf 11745353871) (lf 7379562399781945344016) (lf 11745353871) (lf 11745353871)) (node (lf 1400987) (lf 139652204838996) (lf 1400987) (lf 1400987)) (node (lf 16577847527) (lf 1130538762775740532) (lf 16577847527) (lf 16577847527)) (lf 3277145)) (node (node (lf 10067542152) (lf 954868684588482624) (lf 10067542152) (lf 10067542152)) (node (lf 48933703852103) (lf 140754333827084) (lf 48933703852103) (lf 48933703852103)) (node (lf 68727329169461) (lf 140747018534926) (lf 68727329169461) (lf 68727329169461)) (lf 819734301515366416)) (node (node (lf 127005875364007) (lf 819750800967778350) (lf 127005875364007) (lf 127005875364007)) (node (lf 64327403610133) (lf 137999715713060) (lf 64327403610133) (lf 64327403610133)) (node (lf 136905708437736) (lf 1153035864956862502) (lf 136905708437736) (lf 136905708437736)) (lf 139649252048963)))) (node (node (node (node (lf 1138821) (lf 1144009971319988270) (lf 1138821) (lf 1138821)) (node (lf 11745468587) (lf 1135017068535447624) (lf 11745468587) (lf 11745468587)) (node (lf 66526963769417) (lf 91269867552806) (lf 66526963769417) (lf 66526963769417)) (node (lf 2089087) (lf 1107993268392083524) (lf 2089087) (lf 2089087))) (node (node (lf 11342520455) (lf 10470162448) (lf 11342520455) (lf 11342520455)) (node (lf 1098977826827436180) (lf 123157382692916) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1925351) (lf 138005219033158) (lf 1925351) (lf 1925351)) (lf 3211559)) (node (node (lf 14026940557) (lf 138548129792016) (lf 14026940557) (lf 14026940557)) (node (lf 12953575607) (lf 882790748243132424) (lf 12953575607) (lf 12953575607)) (node (lf 1117020816129196200) (lf 8560172030501967134728) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3342697)) (node (node (lf 1581215) (lf 17046929534) (lf 1581215) (lf 1581215)) (node (lf 127557309112516) (lf 747682760227078164) (lf 127557309112516) (lf 127557309112516)) (node (lf 9150688575524852891828) (lf 1153029266813255702) (lf 9150688575524852891828) (lf 9150688575524852891828)) (lf 95668451639342))) (node (node (node (lf 2483101701) (lf 1008911876090257472) (lf 2483101701) (lf 2483101701)) (node (lf 129753983303844) (lf 98967589650476) (lf 129753983303844) (lf 129753983303844)) (node (lf 8389402717) (lf 107762541953080) (lf 8389402717) (lf 8389402717)) (node (lf 1157564759124410592) (lf 17180590150) (lf 1157564759124410592) (lf 1157564759124410592))) (node (node (lf 1206988890263601156) (lf 819747500822282256) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 855784546461073558) (lf 138550679928886) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 7315693605) (lf 138004279394392) (lf 7315693605) (lf 7315693605)) (lf 3277113)) (node (node (lf 99516339626131) (lf 109962438344776) (lf 99516339626131) (lf 99516339626131)) (node (lf 614467) (lf 1107970729612066824) (lf 614467) (lf 614467)) (node (lf 15906676909) (lf 1152999579327774732) (lf 15906676909) (lf 15906676909)) (lf 3449251)) (node (node (lf 1400995) (lf 7084360459103108497438) (lf 1400995) (lf 1400995)) (node (lf 129756332327052) (lf 140754333892628) (lf 129756332327052) (lf 129756332327052)) (node (lf 140204310421719) (lf 140748494667812) (lf 140204310421719) (lf 140204310421719)) (lf 900806791725080606))) (node (node (node (lf 13221666949) (lf 1117002671837872200) (lf 13221666949) (lf 13221666949)) (node (lf 1071952929991475342) (lf 9371900847131911159852) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 15101321431) (lf 17181925432) (lf 15101321431) (lf 15101321431)) (node (lf 3449251) (lf 9076897092324469669996) (lf 3449251) (lf 3449251))) (node (node (lf 17043571204103) (lf 9150368766067990708240) (lf 17043571204103) (lf 17043571204103)) (node (lf 1007677) (lf 139650862661696) (lf 1007677) (lf 1007677)) (node (lf 7986815079) (lf 1130538761970434152) (lf 7986815079) (lf 7986815079)) (lf 3342661)) (node (node (lf 1252030384766599174) (lf 11678220334) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 15369543813) (lf 137998105100300) (lf 15369543813) (lf 15369543813)) (node (lf 16577896691) (lf 7231862345302922264590) (lf 16577896691) (lf 16577896691)) (lf 711647910458277904)) (node (node (lf 8412526037914533249156) (lf 138549069316126) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15101206729) (lf 1130534358420930582) (lf 15101206729) (lf 15101206729)) (node (lf 66528440295481) (lf 1153035864822644772) (lf 66528440295481) (lf 66528440295481)) (lf 94569274826796))) (node (node (node (lf 11208302727) (lf 138552827412547) (lf 11208302727) (lf 11208302727)) (node (lf 12282388627) (lf 109962840309806) (lf 12282388627) (lf 12282388627)) (node (lf 15101305041) (lf 1107993270875504708) (lf 15101305041) (lf 15101305041)) (lf 3162391)) (node (node (lf 1140973581) (lf 9150449830861283524624) (lf 1140973581) (lf 1140973581)) (node (lf 4362575925) (lf 17047404670) (lf 4362575925) (lf 4362575925)) (node (lf 1908841) (lf 1152998479547695112) (lf 1908841) (lf 1908841)) (lf 3391835)) (node (node (lf 1269907) (lf 1144019868938387520) (lf 1269907) (lf 1269907)) (node (lf 48933166964745) (lf 747682759824424974) (lf 48933166964745) (lf 48933166964745)) (node (lf 136905641320661) (lf 738671708655091732) (lf 136905641320661) (lf 136905641320661)) (lf 900827137522073616)) (node (node (lf 8486285992611741450374) (lf 1116988376374771758) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 121510330671253) (lf 137999715860516) (lf 121510330671253) (lf 121510330671253)) (node (lf 1040507) (lf 1153055656166457382) (lf 1040507) (lf 1040507)) (lf 819749701120606252))))) (node (node (node (node (node (lf 90117) (lf 954870334929666092) (lf 90117) (lf 90117)) (node (lf 128104447402121) (lf 12080971828) (lf 128104447402121) (lf 128104447402121)) (node (lf 1098995421161226388) (lf 1071946881670430756) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2072701) (lf 17180442680) (lf 2072701) (lf 2072701))) (node (node (lf 1122313) (lf 16643981379) (lf 1122313) (lf 1122313)) (node (lf 31339638464533) (lf 136351119769646) (lf 31339638464533) (lf 31339638464533)) (node (lf 827459) (lf 10402594886) (lf 827459) (lf 827459)) (lf 3408159)) (node (node (lf 44531361882121) (lf 9371846788543219826704) (lf 44531361882121) (lf 44531361882121)) (node (lf 8389107757) (lf 139654889193596) (lf 8389107757) (lf 8389107757)) (node (lf 1621361843598295112) (lf 675614715594063880) (lf 1621361843598295112) (lf 1621361843598295112)) (lf 3408225)) (node (node (lf 34636696838159) (lf 1144024266984898632) (lf 34636696838159) (lf 34636696838159)) (node (lf 57730333745221) (lf 137998239318030) (lf 57730333745221) (lf 57730333745221)) (node (lf 139104933028053) (lf 140747421188116) (lf 139104933028053) (lf 139104933028053)) (lf 1008885487811190800))) (node (node (node (lf 1204359) (lf 13087703092) (lf 1204359) (lf 1204359)) (node (lf 8633859947400709554314) (lf 136353804517496) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1810643) (lf 137999850078246) (lf 1810643) (lf 1810643)) (node (lf 9445881521099734106334) (lf 1098986069003272260) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 13490069641) (lf 6641539514444890226704) (lf 13490069641) (lf 13490069641)) (node (lf 65424767508519) (lf 9150449851752004452406) (lf 65424767508519) (lf 65424767508519)) (node (lf 1925315) (lf 138002668650576) (lf 1925315) (lf 1925315)) (lf 3162411)) (node (node (lf 10134659219) (lf 864778000343236638) (lf 10134659219) (lf 10134659219)) (node (lf 17114325175) (lf 1130517864806744072) (lf 17114325175) (lf 17114325175)) (node (lf 16040943787) (lf 1098953083654291464) (lf 16040943787) (lf 16040943787)) (lf 3260783)) (node (node (lf 1843357) (lf 810740302507048990) (lf 1843357) (lf 1843357)) (node (lf 1044949476249731208) (lf 85222083837972) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 113039213253971786519593014) (lf 1153035863883120662) (lf 113039213253971786519593014) (lf 113039213253971786519593014)) (lf 14362894492))) (node (node (node (lf 2483200005) (lf 1116998268757762112) (lf 2483200005) (lf 2483200005)) (node (lf 3154436111) (lf 7379517379178834346028) (lf 3154436111) (lf 3154436111)) (node (lf 15101304989) (lf 138002668585016) (lf 15101304989) (lf 15101304989)) (node (lf 1157563659344150720) (lf 1044949469739286608) (lf 1157563659344150720) (lf 1157563659344150720))) (node (node (lf 11610988683) (lf 1116985076229275664) (lf 11610988683) (lf 11610988683)) (node (lf 35737953558581) (lf 9371846814931498893376) (lf 35737953558581) (lf 35737953558581)) (node (lf 16443580645) (lf 138005084799064) (lf 16443580645) (lf 16443580645)) (lf 3375425)) (node (node (lf 12147925125) (lf 138549740667004) (lf 12147925125) (lf 12147925125)) (node (lf 46734143692805) (lf 140754333794312) (lf 46734143692805) (lf 46734143692805)) (node (lf 1648378493627318318) (lf 140746884055052) (lf 1648378493627318318) (lf 1648378493627318318)) (lf 3416479)) (node (node (lf 10773348923200854310916) (lf 105563719991326) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15973728464) (lf 137998776074262) (lf 15973728464) (lf 15973728464)) (node (lf 135805189939383) (lf 936838887815823396) (lf 135805189939383) (lf 135805189939383)) (lf 117658347921438))) (node (node (node (lf 1543577607) (lf 117661972848724) (lf 1543577607) (lf 1543577607)) (node (lf 4362461201) (lf 138550008840236) (lf 4362461201) (lf 4362461201)) (node (lf 14967038111) (lf 936856485035114564) (lf 14967038111) (lf 14967038111)) (lf 3227913)) (node (node (lf 96216999387271) (lf 9297969740255699828752) (lf 96216999387271) (lf 96216999387271)) (node (lf 1564851) (lf 14362935368) (lf 1564851) (lf 1564851)) (node (lf 7449927719) (lf 1130537662727225452) (lf 7449927719) (lf 7449927719)) (lf 3293511)) (node (node (lf 14429642887) (lf 12080873524) (lf 14429642887) (lf 14429642887)) (node (lf 12027736542807803314182) (lf 1130531059214909452) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16309182643) (lf 8781388847497343172622) (lf 16309182643) (lf 16309182643)) (lf 774708755769425936)) (node (node (lf 10847144912192639614982) (lf 900814494748966956) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 16309199059) (lf 140754333909014) (lf 16309199059) (lf 16309199059)) (node (lf 66527500640313) (lf 1153051257985663012) (lf 66527500640313) (lf 66527500640313)) (lf 109962438402120)))) (node (node (node (node (lf 155655) (lf 1144008874291871788) (lf 155655) (lf 155655)) (node (lf 1044928033423917192) (lf 1116992774421282870) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 122060220809366) (lf 1130538757407031332) (lf 122060220809366) (lf 122060220809366)) (node (lf 14020088513050138345532) (lf 140753326932024) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 9740205138888510980100) (lf 1135043453861691459) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 93089501971846011145191444) (lf 963870387895451700) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 942187) (lf 129752774836294) (lf 942187) (lf 942187)) (lf 3178789)) (node (node (lf 9731956877) (lf 9298113855443775946768) (lf 9731956877) (lf 9731956877)) (node (lf 4362592287) (lf 698140414741495816) (lf 4362592287) (lf 4362592287)) (node (lf 136904835899593) (lf 747672309632122888) (lf 136904835899593) (lf 136904835899593)) (lf 3539297)) (node (node (lf 10671546511) (lf 1144030864054665300) (lf 10671546511) (lf 10671546511)) (node (lf 48933703852041) (lf 1130531059349127182) (lf 48933703852041) (lf 48933703852041)) (node (lf 139104664461525) (lf 7674584207470803320854) (lf 139104664461525) (lf 139104664461525)) (lf 1144003925214478352))) (node (node (node (lf 1335435) (lf 12215148598) (lf 1335435) (lf 1335435)) (node (lf 7315234853) (lf 6641611587432091074604) (lf 7315234853) (lf 7315234853)) (node (lf 2056415) (lf 1130533259983028262) (lf 2056415) (lf 2056415)) (node (lf 141304359002361) (lf 1153055658179723332) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 1138699) (lf 7822131135164449013776) (lf 1138699) (lf 1138699)) (node (lf 93696104730989123407855654) (lf 9150485880549023481910) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1876069) (lf 1130533262801600592) (lf 1876069) (lf 1876069)) (lf 3195187)) (node (node (lf 7748434236364146507923) (lf 1116979579476443166) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1581121) (lf 1130531058946473992) (lf 1581121) (lf 1581121)) (node (lf 68726792429613) (lf 1153035862943596552) (lf 68726792429613) (lf 68726792429613)) (lf 3277173)) (node (node (lf 1008911880251736208) (lf 1116985077168799774) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 14832771213) (lf 137998642118676) (lf 14832771213) (lf 14832771213)) (node (lf 136905775538359) (lf 747687702794911780) (lf 136905775538359) (lf 136905775538359)) (lf 1597596))) (node (node (node (lf 10000343173) (lf 117661167280200) (lf 10000343173) (lf 10000343173)) (node (lf 131403384971431) (lf 105564659515436) (lf 131403384971431) (lf 131403384971431)) (node (lf 2072797) (lf 129752774836280) (lf 2072797) (lf 2072797)) (node (lf 3219847) (lf 1108015258624950360) (lf 3219847) (lf 3219847))) (node (node (lf 11611021453) (lf 6641602564839673528336) (lf 11611021453) (lf 11611021453)) (node (lf 1405158271937331252) (lf 9298113881832055013440) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 15906676933) (lf 1062977065811017832) (lf 15906676933) (lf 15906676933)) (lf 3522881)) (node (node (lf 117108525670533) (lf 900814493943660588) (lf 117108525670533) (lf 117108525670533)) (node (lf 97926681115941660810297348) (lf 738675560435449868) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 17114718439) (lf 1153051256375050252) (lf 17114718439) (lf 17114718439)) (lf 3359103)) (node (node (lf 125905692598437) (lf 963880282023854110) (lf 125905692598437) (lf 125905692598437)) (node (lf 15973728398) (lf 137998776188950) (lf 15973728398) (lf 15973728398)) (node (lf 9150697582724241866934) (lf 140748494782500) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 1116979577060089886))) (node (node (node (lf 2617368583) (lf 1135023667417153620) (lf 2617368583) (lf 2617368583)) (node (lf 1466419) (lf 7822230230848925761582) (lf 1466419) (lf 1466419)) (node (lf 12986944728738600517712) (lf 1044942876092203076) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3178765)) (node (node (lf 11745222795) (lf 8264961079325340647440) (lf 11745222795) (lf 11745222795)) (node (lf 1466539) (lf 14363033684) (lf 1466539) (lf 1466539)) (node (lf 16040927463) (lf 1130538762373087342) (lf 16040927463) (lf 16040927463)) (lf 3424597)) (node (node (lf 10134659209) (lf 12215091254) (lf 10134659209) (lf 10134659209)) (node (lf 48933166964805) (lf 1098963530625744908) (lf 48933166964805) (lf 48933166964805)) (node (lf 68727597867093) (lf 140747018387470) (lf 68727597867093) (lf 68727597867093)) (lf 878297594512916496)) (node (node (lf 100616656707719) (lf 1116987276863143980) (lf 100616656707719) (lf 100616656707719)) (node (lf 1744981) (lf 882795697320525860) (lf 1744981) (lf 1744981)) (node (lf 141303956300009) (lf 1153029267886997542) (lf 141303956300009) (lf 141303956300009)) (lf 1376419)))) (node (node (node (node (lf 548883) (lf 11677491246) (lf 548883) (lf 548883)) (node (lf 1400875) (lf 117661167321160) (lf 1400875) (lf 1400875)) (node (lf 1108007568553951382) (lf 137999849816102) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1153060609606975708) (lf 107758045675588) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 9731907719) (lf 711654512695427088) (lf 9731907719) (lf 9731907719)) (node (lf 99517749035156) (lf 9150485879449511854132) (lf 99517749035156) (lf 99517749035156)) (node (lf 1990885) (lf 134150821412934) (lf 1990885) (lf 1990885)) (lf 3309861)) (node (node (lf 14026940559) (lf 9298167898639304491024) (lf 14026940559) (lf 14026940559)) (node (lf 4228243487) (lf 1130494775062216712) (lf 4228243487) (lf 4228243487)) (node (lf 1117020816129425576) (lf 882780298453483528) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3211625)) (node (node (lf 10671595665) (lf 15033663584) (lf 10671595665) (lf 10671595665)) (node (lf 114912455598217) (lf 1130485979774369812) (lf 114912455598217) (lf 114912455598217)) (node (lf 9298276040563618513108) (lf 140747555143702) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 11275624604))) (node (node (node (lf 1089541) (lf 954868679756505152) (lf 1089541) (lf 1089541)) (node (lf 130303739125925) (lf 7379508371979579588652) (lf 130303739125925) (lf 130303739125925)) (node (lf 1126021967398977690) (lf 1130538757541249062) (lf 1126021967398977690) (lf 1126021967398977690)) (node (lf 141304358969537) (lf 127550328864838) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 765696608578928779) (lf 9297870661063897497616) (lf 765696608578928779) (lf 765696608578928779)) (node (lf 135801968418967) (lf 1117010367546851382) (lf 135801968418967) (lf 135801968418967)) (node (lf 7047258149) (lf 1130538760359821392) (lf 7047258149) (lf 7047258149)) (lf 3424567)) (node (node (lf 10537312403) (lf 95668787183662) (lf 10537312403) (lf 10537312403)) (node (lf 17181450430) (lf 1130534357481406472) (lf 17181450430) (lf 17181450430)) (node (lf 15906726061) (lf 1153051256106614792) (lf 15906726061) (lf 15906726061)) (lf 3309943)) (node (node (lf 417827) (lf 6641611579735509680158) (lf 417827) (lf 417827)) (node (lf 15906414733) (lf 1130533258775068692) (lf 15906414733) (lf 15906414733)) (node (lf 136905775440087) (lf 90164651556900) (lf 136905775440087) (lf 136905775440087)) (lf 878300893987373086))) (node (node (node (lf 11074117765) (lf 13423108168) (lf 11074117765) (lf 11074117765)) (node (lf 131403384938639) (lf 963886880033243180) (lf 131403384938639) (lf 131403384938639)) (node (lf 8523620447) (lf 138005084799032) (lf 8523620447) (lf 8523620447)) (node (lf 3326211) (lf 140753998102616) (lf 3326211) (lf 3326211))) (node (node (lf 11611119757) (lf 7084333429808762830864) (lf 11611119757) (lf 11611119757)) (node (lf 516157) (lf 123158187999296) (lf 516157) (lf 516157)) (node (lf 15369543845) (lf 1099005862830047336) (lf 15369543845) (lf 15369543845)) (lf 3227973)) (node (node (lf 1237015) (lf 1116987276057837612) (lf 1237015) (lf 1237015)) (node (lf 13490495621) (lf 882790748511567884) (lf 13490495621) (lf 13490495621)) (node (lf 1144045712696983726) (lf 6051207674188580175886) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 3506559)) (node (node (lf 125906229502117) (lf 14362591262) (lf 125906229502117) (lf 125906229502117)) (node (lf 1712329) (lf 1044920335768289302) (lf 1712329) (lf 1712329)) (node (lf 66528440393817) (lf 8781587017975575740452) (lf 66528440393817) (lf 66528440393817)) (lf 1144001175226966046))) (node (node (node (lf 4765048839) (lf 1753283) (lf 4765048839) (lf 4765048839)) (node (lf 12282405043) (lf 105564793733166) (lf 12282405043) (lf 12282405043)) (node (lf 1585320401457315920) (lf 1071964473856475204) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3244303)) (node (node (lf 6420178585566483398790) (lf 7822284257551779889168) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 2056363) (lf 15034138720) (lf 2056363) (lf 2056363)) (node (lf 16040911015) (lf 140754334679156) (lf 16040911015) (lf 16040911015)) (lf 3293529)) (node (node (lf 253979) (lf 12886179904) (lf 253979) (lf 253979)) (node (lf 57729796874311) (lf 698139315632504846) (lf 57729796874311) (lf 57729796874311)) (node (lf 112434676557187077582389300) (lf 9076861011850404134926) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (lf 864770297789153296)) (node (node (lf 127005338427527) (lf 900815594260594734) (lf 127005338427527) (lf 127005338427527)) (node (lf 64327135043605) (lf 936838892849070116) (lf 64327135043605) (lf 64327135043605)) (node (lf 140754200477928) (lf 140748629147686) (lf 140754200477928) (lf 140754200477928)) (lf 139651064332414)))) (node (node (node (node (lf 1204357) (lf 878307492533633076) (lf 1204357) (lf 1204357)) (node (lf 11611234443) (lf 117661972627540) (lf 11611234443) (lf 11611234443)) (node (lf 1549304248486494280) (lf 137999849930790) (lf 1549304248486494280) (lf 1549304248486494280)) (node (lf 14093884496544902398014) (lf 140750642266180) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 13490004103) (lf 1116978479159509008) (lf 13490004103) (lf 13490004103)) (node (lf 134152566636692) (lf 139650057355316) (lf 134152566636692) (lf 134152566636692)) (node (lf 1990887) (lf 17180442651) (lf 1990887) (lf 1990887)) (lf 3227943)) (node (node (lf 14026940553) (lf 139647641436176) (lf 14026940553) (lf 14026940553)) (node (lf 12953575599) (lf 1130511267736879112) (lf 12953575599) (lf 12953575599)) (node (lf 1117020815994978472) (lf 1153029265873731592) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3195245)) (node (node (lf 1843359) (lf 1135043456009207928) (lf 1843359) (lf 1843359)) (node (lf 114362699776136) (lf 1130494775867523092) (lf 114362699776136) (lf 114362699776136)) (node (lf 9298262528114529304756) (lf 82469278236694) (lf 9298262528114529304756) (lf 9298262528114529304756)) (lf 107214464581684))) (node (node (node (lf 4630585349) (lf 12885426211) (lf 4630585349) (lf 4630585349)) (node (lf 129753983303820) (lf 9150395803058917769260) (lf 129753983303820) (lf 129753983303820)) (node (lf 8389369941) (lf 138001863180344) (lf 8389369941) (lf 8389369941)) (node (lf 1157564759124410560) (lf 1108015258624950342) (lf 1157564759124410560) (lf 1157564759124410560))) (node (node (lf 1206988890464952324) (lf 900812294115098640) (lf 1206988890464952324) (lf 1206988890464952324)) (node (lf 1107989974220161190) (lf 139650191573046) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 7852564549) (lf 129752774836312) (lf 7852564549) (lf 7852564549)) (lf 3309881)) (node (node (lf 117110136283283) (lf 116559508111444) (lf 117110136283283) (lf 117110136283283)) (node (lf 680003) (lf 1130538755527983112) (lf 680003) (lf 680003)) (node (lf 16980484269) (lf 1153003977374351372) (lf 16980484269) (lf 16980484269)) (lf 3187075)) (node (node (lf 1466531) (lf 98966650126366) (lf 1466531) (lf 1466531)) (node (lf 129757137731724) (lf 1130493676490096662) (lf 129757137731724) (lf 129757137731724)) (node (lf 140204310421687) (lf 882795691616272420) (lf 140204310421687) (lf 140204310421687)) (lf 900827138461597726))) (node (node (node (lf 13221798021) (lf 1135017065582231619) (lf 13221798021) (lf 13221798021)) (node (lf 1071961176664260750) (lf 14362705964) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1843423) (lf 107756837699611) (lf 1843423) (lf 1843423)) (node (lf 3547567) (lf 1153055660864077932) (lf 3547567) (lf 3547567))) (node (node (lf 25840603766799) (lf 7822230214356251344912) (lf 25840603766799) (lf 25840603766799)) (node (lf 516147) (lf 9298276011418640646208) (lf 516147) (lf 516147)) (node (lf 7047274567) (lf 140754334580840) (lf 7047274567) (lf 7047274567)) (lf 3162439)) (node (node (lf 12282159251) (lf 1144009973333737518) (lf 12282159251) (lf 12282159251)) (node (lf 8412670170696942895236) (lf 936833944040112140) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443662547) (lf 738668408912248846) (lf 16443662547) (lf 16443662547)) (lf 92368640696336)) (node (node (lf 8412526040113556504708) (lf 139648580960286) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14027399313) (lf 1098963531296833558) (lf 14027399313) (lf 14027399313)) (node (lf 66528440164409) (lf 1044925280483475492) (lf 66528440164409) (lf 66528440164409)) (lf 107213927809068))) (node (node (node (lf 10134610055) (lf 15033720928) (lf 10134610055) (lf 10134610055)) (node (lf 16308953267) (lf 963886880167460910) (lf 16308953267) (lf 16308953267)) (node (lf 17248821457) (lf 1130538759554515012) (lf 17248821457) (lf 17248821457)) (lf 3211543)) (node (node (lf 1140973577) (lf 7822320286348798918672) (lf 1140973577) (lf 1140973577)) (node (lf 4362575917) (lf 138553498501216) (lf 4362575917) (lf 4362575917)) (node (lf 1621361843598311524) (lf 639585919782993928) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3490139)) (node (node (lf 1269899) (lf 954873082634993736) (lf 1269899) (lf 1269899)) (node (lf 57729259986953) (lf 85221681070094) (lf 57729259986953) (lf 57729259986953)) (node (lf 136905641320629) (lf 140747420925972) (lf 136905641320629) (lf 136905641320629)) (lf 954842291477438480)) (node (node (lf 8486322021408760414342) (lf 1135002774884286510) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 134704470204565) (lf 1044925283906158628) (lf 134704470204565) (lf 134704470204565)) (node (lf 2072827) (lf 107756837699640) (lf 2072827) (lf 2072827)) (lf 900814494413422636))))) (node (node (node (node (node (lf 155653) (lf 117659287445548) (lf 155653) (lf 155653)) (node (lf 128104447385737) (lf 900819992307105846) (lf 128104447385737) (lf 128104447385737)) (node (lf 9003002017000365523092) (lf 1130534359360454692) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 14020088513050675347548) (lf 140751447654456) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 40133315338245) (lf 16912449603) (lf 40133315338245) (lf 40133315338245)) (node (lf 64325255864357) (lf 138550143057966) (lf 64325255864357) (lf 64325255864357)) (node (lf 827427) (lf 16845045830) (lf 827427) (lf 827427)) (lf 3440927)) (node (node (lf 5435957261) (lf 8265096187314162008080) (lf 5435957261) (lf 5435957261)) (node (lf 1564735) (lf 698134917183275016) (lf 1564735) (lf 1564735)) (node (lf 136904835915977) (lf 1153003977105915912) (lf 136904835915977) (lf 136904835915977)) (lf 3440993)) (node (node (lf 10551960965571011592206) (lf 14228357204) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 48933166948361) (lf 936833944174329870) (lf 48933166948361) (lf 48933166948361)) (node (lf 139104933028021) (lf 9076861015148939018260) (lf 139104933028021) (lf 139104933028021)) (lf 10939924496))) (node (node (node (lf 1335431) (lf 900819991971561526) (lf 1335431) (lf 1335431)) (node (lf 1417261) (lf 15033761888) (lf 1417261) (lf 1417261)) (node (lf 2056413) (lf 1044926383417786406) (lf 2056413) (lf 2056413)) (node (lf 9445881521099733975230) (lf 1107993268392230980) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 110512261177481) (lf 6715326490739862650896) (lf 110512261177481) (lf 110512261177481)) (node (lf 65424767508503) (lf 9298023804341949300790) (lf 65424767508503) (lf 65424767508503)) (node (lf 1925283) (lf 1044949473161969744) (lf 1925283) (lf 1925283)) (lf 3211569)) (node (node (lf 12013707411) (lf 900806797362266142) (lf 12013707411) (lf 12013707411)) (node (lf 12819226783) (lf 85221278679048) (lf 12819226783) (lf 12819226783)) (node (lf 1126030764565946538) (lf 140746615734280) (lf 1126030764565946538) (lf 1126030764565946538)) (lf 3285391)) (node (node (lf 1581201) (lf 864783498035593246) (lf 1581201) (lf 1581201)) (node (lf 14832771269) (lf 137998641971220) (lf 14832771269) (lf 14832771269)) (node (lf 13798705064518622167094) (lf 140747555405846) (lf 13798705064518622167094) (lf 13798705064518622167094)) (lf 1277987))) (node (node (node (lf 4630683653) (lf 1135012667535679552) (lf 4630683653) (lf 4630683653)) (node (lf 7449468967) (lf 7822239236948668891180) (lf 7449468967) (lf 7449468967)) (node (lf 1810645) (lf 10402594872) (lf 1810645) (lf 1810645)) (node (lf 3162371) (lf 140751447720016) (lf 3162371) (lf 3162371))) (node (node (lf 95117487743109) (lf 1134999474738790416) (lf 95117487743109) (lf 95117487743109)) (node (lf 66524279136309) (lf 963886881375420480) (lf 66524279136309) (lf 66524279136309)) (node (lf 15638241477) (lf 135250333057112) (lf 15638241477) (lf 15638241477)) (lf 3408193)) (node (node (lf 14295408773) (lf 139649252294782) (lf 14295408773) (lf 14295408773)) (node (lf 11953940565910847266882) (lf 698136016963354636) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 17114718443) (lf 140746884169740) (lf 17114718443) (lf 17114718443)) (lf 3441021)) (node (node (lf 10773348927598900822020) (lf 9150449838557864919070) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 14899871886) (lf 882790749182656534) (lf 14899871886) (lf 14899871886)) (node (lf 9372063017957968363734) (lf 90165859631140) (lf 9372063017957968363734) (lf 9372063017957968363734)) (lf 117660831694878))) (node (node (node (lf 2617319431) (lf 14227767363) (lf 2617319431) (lf 2617319431)) (node (lf 4362444817) (lf 139649520484396) (lf 4362444817) (lf 4362444817)) (node (lf 2089183) (lf 1130517868833275972) (lf 2089183) (lf 2089183)) (lf 3260681)) (node (node (lf 9731956871) (lf 7379517363785671557136) (lf 9731956871) (lf 9731956871)) (node (lf 1564843) (lf 1117010368754810952) (lf 1564843) (lf 1564843)) (node (lf 7986798663) (lf 1108015261108060268) (lf 7986798663) (lf 7986798663)) (lf 3342663)) (node (node (lf 14429905047) (lf 864791194482769974) (lf 14429905047) (lf 14429905047)) (node (lf 1468229558381068294) (lf 1062934733606715404) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 9224480056519836713138) (lf 9076536752677232869390) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 774698305241579536)) (node (node (lf 100617059377319) (lf 954857690277511212) (lf 100617059377319) (lf 100617059377319)) (node (lf 14295916691) (lf 747687708499165220) (lf 14295916691) (lf 14295916691)) (node (lf 13872496543863466033208) (lf 140748628885542) (lf 13872496543863466033208) (lf 13872496543863466033208)) (lf 109964250382408)))) (node (node (node (node (lf 548871) (lf 900827139535339566) (lf 548871) (lf 548871)) (node (lf 1044928033423917192) (lf 12886278208) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1108007568553951382) (lf 140748495478820) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 141304224719085) (lf 140753461166136) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1188989884648439812) (lf 1144050653250650179) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 93091568025198314593337364) (lf 7379562419573154644020) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 106994141370981130044981282) (lf 138004547862598) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3195173)) (node (node (lf 114908697059469) (lf 9371900831738748370960) (lf 114908697059469) (lf 114908697059469)) (node (lf 8523358271) (lf 738675560167014408) (lf 8523358271) (lf 8523358271)) (node (lf 136904835899561) (lf 1153012773199069192) (lf 136904835899561) (lf 136904835899561)) (lf 3162467)) (node (node (lf 14966579343) (lf 1753244) (lf 14966579343) (lf 14966579343)) (node (lf 57729796874249) (lf 1062934733740933134) (lf 57729796874249) (lf 57729796874249)) (node (lf 139104664461493) (lf 738672808166719510) (lf 139104664461493) (lf 139104664461493)) (lf 1143993478645571600))) (node (node (node (lf 1597579) (lf 13087719478) (lf 1597579) (lf 1597579)) (node (lf 7315234829) (lf 7379481350381815316524) (lf 7315234829) (lf 7315234829)) (node (lf 1826971) (lf 1071947981182058534) (lf 1826971) (lf 1826971)) (node (lf 141304359002337) (lf 114355115524166) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 1006739467) (lf 8264852992934283558928) (lf 1006739467) (lf 1006739467)) (node (lf 93696104730989123407855638) (lf 9150539923744552026166) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 7315726437) (lf 1130534362313244752) (lf 7315726437) (lf 7315726437)) (lf 3391797)) (node (node (lf 1220629) (lf 1134993977985957918) (lf 1220629) (lf 1220629)) (node (lf 4362575929) (lf 1062934733338279944) (lf 4362575929) (lf 4362575929)) (node (lf 1639370194860933164) (lf 1044909887320686600) (lf 1639370194860933164) (lf 1639370194860933164)) (lf 3211639)) (node (node (lf 303139) (lf 1134999475678314526) (lf 303139) (lf 303139)) (node (lf 15906513037) (lf 1044920335634071572) (lf 15906513037) (lf 15906513037)) (node (lf 140204444672231) (lf 7674593222366639472676) (lf 140204444672231) (lf 140204444672231)) (lf 136352529350776))) (node (node (node (lf 11074084997) (lf 117661166534723) (lf 11074084997) (lf 11074084997)) (node (lf 131403384971407) (lf 9150449846254446313516) (lf 131403384971407) (lf 131403384971407)) (node (lf 1810589) (lf 138004547862584) (lf 1810589) (lf 1810589)) (node (lf 3260675) (lf 140753326932056) (lf 3260675) (lf 3260675))) (node (node (lf 95118293049477) (lf 7379472327789397770256) (lf 95118293049477) (lf 95118293049477)) (node (lf 1405189058262908980) (lf 9371900858127027437632) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 15906676901) (lf 1130533264412213352) (lf 15906676901) (lf 15906676901)) (lf 3547567)) (node (node (lf 117110136348821) (lf 954857689472204844) (lf 117110136348821) (lf 117110136348821)) (node (lf 11953940565910645915652) (lf 1130493675819008012) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 140203773452463) (lf 1153055654421626892) (lf 140203773452463) (lf 140203773452463)) (lf 3383707)) (node (node (lf 99517145063557) (lf 109961766567966) (lf 99517145063557) (lf 99517145063557)) (node (lf 1712209) (lf 936833944711200790) (lf 1712209) (lf 1712209)) (node (lf 9372063017957162926262) (lf 936838888352776228) (lf 9372063017957162926262) (lf 9372063017957162926262)) (lf 1116999920575774750))) (node (node (node (lf 4764852231) (lf 123159664394307) (lf 4764852231) (lf 4764852231)) (node (lf 3691421747) (lf 963870387492798510) (lf 3691421747) (lf 3691421747)) (node (lf 12986944728738600517712) (lf 1130531062973005892) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3195149)) (node (node (lf 10671480967) (lf 100065222246416) (lf 10671480967) (lf 10671480967)) (node (lf 1466523) (lf 136353669906516) (lf 1466523) (lf 1466523)) (node (lf 16577798375) (lf 140753461534830) (lf 16577798375) (lf 16577798375)) (lf 3178841)) (node (node (lf 1237129) (lf 1116992773615976502) (lf 1237129) (lf 1237129)) (node (lf 57729259987013) (lf 1107970729880502284) (lf 57729259987013) (lf 57729259987013)) (node (lf 68727597867061) (lf 936826793724870670) (lf 68727597867061) (lf 68727597867061)) (lf 810737552788455440)) (node (node (lf 127004935774343) (lf 1135001675372658732) (lf 127004935774343) (lf 127004935774343)) (node (lf 64327403610181) (lf 1130511269615927332) (lf 64327403610181) (lf 64327403610181)) (node (lf 141303956283625) (lf 91265371258918) (lf 141303956283625) (lf 141303956283625)) (lf 1597608)))) (node (node (node (node (lf 77978150488493595035746308) (lf 13087653934) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3154485291) (lf 13423149128) (lf 3154485291) (lf 3154485291)) (node (lf 53332287332425) (lf 882796796832153638) (lf 53332287332425) (lf 53332287332425)) (node (lf 1153060609606910172) (lf 1044942872669372484) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 92918464454791) (lf 774704907478728720) (lf 92918464454791) (lf 92918464454791)) (node (lf 134152566751396) (lf 9150539922645040398388) (lf 134152566751396) (lf 134152566751396)) (node (lf 1876163) (lf 138005084799046) (lf 1876163) (lf 1876163)) (lf 3326245)) (node (node (lf 9731940489) (lf 9371954874934276915216) (lf 9731940489) (lf 9731940489)) (node (lf 8523341871) (lf 85221278416904) (lf 8523341871) (lf 8523341871)) (node (lf 1049465172316979368) (lf 7674728314962298044424) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3260777)) (node (node (lf 12953313437) (lf 16644276344) (lf 12953313437) (lf 12953313437)) (node (lf 128106595131529) (lf 738675560972320788) (lf 128106595131529) (lf 128106595131529)) (node (lf 9298276040563618513076) (lf 7674728322658879438870) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 13087604892))) (node (node (node (lf 872488965) (lf 954870336271843392) (lf 872488965) (lf 872488965)) (node (lf 130303739076749) (lf 7822230229749414133804) (lf 130303739076749) (lf 130303739076749)) (node (lf 1810525) (lf 140748629696550) (lf 1810525) (lf 1810525)) (node (lf 141304224751841) (lf 134148203937862) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 1155085) (lf 9371657637358869921808) (lf 1155085) (lf 1155085)) (node (lf 135802505322663) (lf 123157516910646) (lf 135802505322663) (lf 135802505322663)) (node (lf 7852630117) (lf 140754334384208) (lf 7852630117) (lf 7852630117)) (lf 3178809)) (node (node (lf 12147925139) (lf 100066833694774) (lf 12147925139) (lf 12147925139)) (node (lf 565315) (lf 1098963530357309448) (lf 565315) (lf 565315)) (node (lf 16980484325) (lf 1153055654153191432) (lf 16980484325) (lf 16980484325)) (lf 3342711)) (node (node (lf 1351843) (lf 7084333437505344225310) (lf 1351843) (lf 1351843)) (node (lf 129757137731780) (lf 1130537656821645332) (lf 129757137731780) (lf 129757137731780)) (node (lf 136905775440055) (lf 936838887815708708) (lf 136905775440055) (lf 136905775440055)) (lf 819741998096760862))) (node (node (node (lf 13221601413) (lf 13422362691) (lf 13221601413) (lf 13221601413)) (node (lf 855780147877691534) (lf 116559775957036) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 6510338079) (lf 135250333057080) (lf 6510338079) (lf 6510338079)) (node (lf 3350935) (lf 9076861061328427384936) (lf 3350935) (lf 3350935))) (node (node (lf 6346382602072256233604) (lf 963865987432955920) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 499763) (lf 136352327729216) (lf 499763) (lf 499763)) (node (lf 1892455) (lf 1130537662458789992) (lf 1892455) (lf 1892455)) (lf 3260741)) (node (node (lf 30238650327059) (lf 1135001674567352364) (lf 30238650327059) (lf 30238650327059)) (node (lf 117111478853765) (lf 1130511268005314572) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990771) (lf 6125057700878335901710) (lf 1990771) (lf 1990771)) (lf 3539327)) (node (node (lf 8412526040113757855906) (lf 123155906297886) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1843409) (lf 1130531059885998102) (lf 1843409) (lf 1843409)) (node (lf 66528440393785) (lf 9002947946860493013028) (lf 66528440393785) (lf 66528440393785)) (lf 1144021518340046878))) (node (node (node (lf 9597689991) (lf 136353804124227) (lf 9597689991) (lf 9597689991)) (node (lf 12148170899) (lf 7822320302841473335342) (lf 12148170899) (lf 12148170899)) (node (lf 1585320401323098192) (lf 1098986071620747332) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3195157)) (node (node (lf 1187857) (lf 8265006115321614434320) (lf 1187857) (lf 1187857)) (node (lf 2056347) (lf 16644751480) (lf 2056347) (lf 2056347)) (node (lf 16577781927) (lf 140754334695542) (lf 16577781927) (lf 16577781927)) (lf 3342681)) (node (node (lf 1286299) (lf 1116998271174115392) (lf 1286299) (lf 1286299)) (node (lf 44535120453641) (lf 698140415144149006) (lf 44535120453641) (lf 44535120453641)) (node (lf 112434528969722038816768052) (lf 738671707447132180) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 900799095143424016)) (node (node (lf 6715398561535624495238) (lf 954858789789138990) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 102762974726248130400632900) (lf 1130517866685792292) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 140754200461544) (lf 9076861025044543668262) (lf 140754200461544) (lf 140754200461544)) (lf 810742501865848876)))) (node (node (node (node (lf 1335429) (lf 900818892459933748) (lf 1335429) (lf 1335429)) (node (lf 15772000427) (lf 14228455508) (lf 15772000427) (lf 15772000427)) (node (lf 778333) (lf 936839992360697894) (lf 778333) (lf 778333)) (node (lf 14093884496544365527102) (lf 936856480538820676) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 11342520453) (lf 1134992877669023760) (lf 11342520453) (lf 11342520453)) (node (lf 1499191) (lf 7379562420672666271798) (lf 1499191) (lf 1499191)) (node (lf 1892547) (lf 17181139014) (lf 1892547) (lf 1892547)) (lf 3260711)) (node (node (lf 1204243) (lf 9298275985030361579536) (lf 1204243) (lf 1204243)) (node (lf 12953575583) (lf 85221278531592) (lf 12953575583) (lf 12953575583)) (node (lf 1925227) (lf 936823494653034504) (lf 1925227) (lf 1925227)) (lf 3244397)) (node (node (lf 15101075615) (lf 1144050655263965304) (lf 15101075615) (lf 15101075615)) (node (lf 1044949476249731208) (lf 137998641856532) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 9298276040562678857908) (lf 140747555258390) (lf 9298276040562678857908) (lf 9298276040562678857908)) (lf 107214598799414))) (node (node (node (lf 1409392645) (lf 12886237248) (lf 1409392645) (lf 1409392645)) (node (lf 1062944631225090188) (lf 9297969755648862617644) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 15101305045) (lf 10402447416) (lf 15101305045) (lf 15101305045)) (node (lf 9482770506747171569856) (lf 140753326932038) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 9731940491) (lf 954855489643642896) (lf 9731940491) (lf 9731940491)) (node (lf 1107989974220161174) (lf 7822320312737077985344) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 7852564517) (lf 138004547862616) (lf 7852564517) (lf 7852564517)) (lf 3359035)) (node (node (lf 10537312389) (lf 14362673308) (lf 10537312389) (lf 10537312389)) (node (lf 1614019) (lf 140746615382024) (lf 1614019) (lf 1614019)) (node (lf 1135037413930598572) (lf 7674584201973245181964) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3219847)) (node (node (lf 1351717) (lf 7084369466302363254814) (lf 1351717) (lf 1351717)) (node (lf 129757137633420) (lf 747682760361295894) (lf 129757137633420) (lf 129757137633420)) (node (lf 140204310323415) (lf 7674728330355460833316) (lf 140204310323415) (lf 140204310323415)) (lf 954849988058832926))) (node (node (node (lf 7231862348606289805445) (lf 1144024264971190339) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1071961176664227982) (lf 1117010366875762732) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 17114603743) (lf 107762541969476) (lf 17114603743) (lf 17114603743)) (node (lf 3383707) (lf 1153056760375722092) (lf 3383707) (lf 3383707))) (node (node (lf 9961448974183116652550) (lf 8264952072126085890064) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 516123) (lf 9372062987713613070400) (lf 516123) (lf 516123)) (node (lf 7047274535) (lf 1071986464089030764) (lf 7047274535) (lf 7047274535)) (lf 3211591)) (node (node (lf 14429642899) (lf 900818891990171700) (lf 14429642899) (lf 14429642899)) (node (lf 1468229558448218178) (lf 85221547114508) (lf 1468229558448218178) (lf 1468229558448218178)) (node (lf 16443662515) (lf 7674584203072756809742) (lf 16443662515) (lf 16443662515)) (lf 92369916657680)) (node (node (lf 1368103) (lf 9372062969021915398174) (lf 1368103) (lf 1368103)) (node (lf 15101206729) (lf 1130537656955863062) (lf 15101206729) (lf 15101206729)) (node (lf 66528306077785) (lf 1107975676206186532) (lf 66528306077785) (lf 66528306077785)) (lf 95668787241006))) (node (node (node (lf 11208351879) (lf 15033172035) (lf 11208351879) (lf 11208351879)) (node (lf 16308920467) (lf 116559910174766) (lf 16308920467) (lf 16308920467)) (node (lf 1153045214564942032) (lf 140754334285892) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3277079)) (node (node (lf 44531361898505) (lf 963880281084330000) (lf 44531361898505) (lf 44531361898505)) (node (lf 8389140541) (lf 139653010145376) (lf 8389140541) (lf 8389140541)) (node (lf 1621353597059760200) (lf 1152999579059339272) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3539291)) (node (node (lf 10537312397) (lf 13423050824) (lf 10537312397) (lf 10537312397)) (node (lf 48933703852101) (lf 137998239203342) (lf 48933703852101) (lf 48933703852101)) (node (lf 139104664576181) (lf 882786896731209748) (lf 139104664576181) (lf 139104664576181)) (lf 954870333050617872)) (node (node (lf 8486322024707295297670) (lf 1144009974139043886) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1098999269653364932) (lf 1130531060825522212) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2089211) (lf 107758045659192) (lf 2089211) (lf 2089211)) (lf 900827139401121836))))) (node (node (node (node (node (lf 548869) (lf 11544059948) (lf 548869) (lf 548869)) (node (lf 92919873962120) (lf 117659959361590) (lf 92919873962120) (lf 92919873962120)) (node (lf 1098999269653250196) (lf 1130537657895387172) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 14020088513050675347516) (lf 17180590136) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1188959098322862084) (lf 17046683715) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 64325255864341) (lf 139649654702126) (lf 64325255864341) (lf 64325255864341)) (node (lf 942183) (lf 127553751547974) (lf 942183) (lf 942183)) (lf 3490079)) (node (node (lf 5435957257) (lf 116557896908816) (lf 5435957257) (lf 5435957257)) (node (lf 4362592311) (lf 698136016694919176) (lf 4362592311) (lf 4362592311)) (node (lf 136904835915945) (lf 7674584199774221926408) (lf 136904835915945) (lf 136904835915945)) (lf 3490145)) (node (node (lf 10551960982613777399830) (lf 1117009266290393172) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 57729259970569) (lf 85221681332238) (lf 57729259970569) (lf 57729259970569)) (node (lf 136905641205941) (lf 1153055654958497812) (lf 136905641205941) (lf 136905641205941)) (lf 9664225296))) (node (node (node (lf 1597575) (lf 900827140072210486) (lf 1597575) (lf 1597575)) (node (lf 7315234859) (lf 16644374648) (lf 7315234859) (lf 7315234859)) (node (lf 1810587) (lf 1130531060959739942) (lf 1810587) (lf 1810587)) (node (lf 9445881521099197104318) (lf 140750642413636) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 13490266249) (lf 7084261372214724771856) (lf 13490266249) (lf 13490266249)) (node (lf 65424633258007) (lf 9371810780636921724982) (lf 65424633258007) (lf 65424633258007)) (node (lf 1990851) (lf 1130531063778312272) (lf 1990851) (lf 1990851)) (lf 3244337)) (node (node (lf 14161191059) (lf 954849992890810398) (lf 14161191059) (lf 14161191059)) (node (lf 17114325167) (lf 137997836812296) (lf 17114325167) (lf 17114325167)) (node (lf 1941613) (lf 936823495189987336) (lf 1941613) (lf 1941613)) (lf 3309935)) (node (node (lf 1843345) (lf 954855490583167006) (lf 1843345) (lf 1843345)) (node (lf 15906513093) (lf 85222083985428) (lf 15906513093) (lf 15906513093)) (node (lf 140204444672243) (lf 9076861016248450646038) (lf 140204444672243) (lf 140204444672243)) (lf 1335452))) (node (node (node (lf 4630814725) (lf 1135014321366990912) (lf 4630814725) (lf 4630814725)) (node (lf 7449468943) (lf 100067101294636) (lf 7449468943) (lf 7449468943)) (node (lf 16980353237) (lf 16845045816) (lf 16980353237) (lf 16980353237)) (node (lf 3187075) (lf 9076861048134287851600) (lf 3187075) (lf 3187075))) (node (node (lf 9731940485) (lf 1144006673993547792) (lf 9731940485) (lf 9731940485)) (node (lf 66524816023607) (lf 116561118134336) (lf 66524816023607) (lf 66524816023607)) (node (lf 15638241445) (lf 138005219033176) (lf 15638241445) (lf 15638241445)) (lf 3440961)) (node (node (lf 14295670933) (lf 819749700650844204) (lf 14295670933) (lf 14295670933)) (node (lf 11953868501719538221060) (lf 698139315498287116) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 140203773485231) (lf 140746884317196) (lf 140203773485231) (lf 140203773485231)) (lf 3506557)) (node (node (lf 99517413531813) (lf 9298023791147809767454) (lf 99517413531813) (lf 99517413531813)) (node (lf 15973613710) (lf 1130511268676403222) (lf 15973613710) (lf 15973613710)) (node (lf 9372063017957968363702) (lf 1044925280483328036) (lf 9372063017957968363702) (lf 9372063017957968363702)) (lf 10603749406))) (node (node (node (lf 4764803079) (lf 14228676692) (lf 4764803079) (lf 4764803079)) (node (lf 1369129474180087824) (lf 9372062976718496792620) (lf 1369129474180087824) (lf 1369129474180087824)) (node (lf 1826975) (lf 107762542116932) (lf 1826975) (lf 1826975)) (lf 3293449)) (node (node (lf 11745239183) (lf 7822239221555506102288) (lf 11745239183) (lf 11745239183)) (node (lf 1564827) (lf 136352864600136) (lf 1564827) (lf 1564827)) (node (lf 7986798631) (lf 1130538762238869612) (lf 7986798631) (lf 7986798631)) (lf 3178833)) (node (node (lf 7896026205551422750854) (lf 954863187030343734) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1646665) (lf 1130533258238197772) (lf 1646665) (lf 1646665)) (node (lf 2007157) (lf 140747018272782) (lf 2007157) (lf 2007157)) (lf 878296495001272336)) (node (node (lf 96218610196615) (lf 117659288272940) (lf 96218610196615) (lf 96218610196615)) (node (lf 16309215443) (lf 1130494776941264932) (lf 16309215443) (lf 16309215443)) (node (lf 141303956300021) (lf 882796791127900198) (lf 141303956300021) (lf 141303956300021)) (lf 14362894504)))) (node (node (node (node (lf 155659) (lf 954858784151855150) (lf 155659) (lf 155659)) (node (lf 127554691580040) (lf 1135012670488936512) (lf 127554691580040) (lf 127554691580040)) (node (lf 135254360342678) (lf 140754334023716) (lf 135254360342678) (lf 135254360342678)) (node (lf 9445872513900345131228) (lf 140753863868472) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1188989885118226438) (lf 1144050657881211000) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 99517816152213) (lf 105565196386356) (lf 99517816152213) (lf 99517816152213)) (node (lf 1892581) (lf 130852286480454) (lf 1892581) (lf 1892581)) (lf 3227941)) (node (node (lf 9731956873) (lf 14362476560) (lf 9731956873) (lf 9731956873)) (node (lf 4228309023) (lf 1130493675550572552) (lf 4228309023) (lf 4228309023)) (node (lf 136904835670185) (lf 74771488768008) (lf 136904835670185) (lf 136904835670185)) (lf 3195235)) (node (node (lf 8191210140077751713934) (lf 138552827674748) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 57730333745161) (lf 1071941932995690510) (lf 57730333745161) (lf 57730333745161)) (node (lf 139104664330421) (lf 1153011674626949142) (lf 139104664330421) (lf 139104664330421)) (lf 89620802142238))) (node (node (node (lf 1597587) (lf 1135007169977540662) (lf 1597587) (lf 1597587)) (node (lf 59926403915789) (lf 7822203208151649861676) (lf 59926403915789) (lf 59926403915789)) (node (lf 2056403) (lf 1130537658029604902) (lf 2056403) (lf 2056403)) (node (lf 141304359002305) (lf 1044949469739221062) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 9597722763) (lf 86871082516496) (lf 9597722763) (lf 9597722763)) (node (lf 93696104730988573316399126) (lf 9371900852629469298742) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 7852597349) (lf 1098992668690514000) (lf 7852597349) (lf 7852597349)) (lf 3424565)) (node (node (lf 1243022085866012676) (lf 1144001177240715294) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 1441187619047702584) (lf 1130533257969762312) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16980484331) (lf 140746615881736) (lf 16980484331) (lf 16980484331)) (lf 3252619)) (node (node (lf 319523) (lf 1144006674933071902) (lf 319523) (lf 319523)) (node (lf 15906611397) (lf 1130531059751780372) (lf 15906611397) (lf 15906611397)) (node (lf 140204444672215) (lf 747687704002871332) (lf 140204444672215) (lf 140204444672215)) (lf 138551552606332))) (node (node (node (lf 13221568645) (lf 117661167542344) (lf 13221568645) (lf 13221568645)) (node (lf 105015105872015) (lf 9371810775139363586092) (lf 105015105872015) (lf 105015105872015)) (node (lf 16980353181) (lf 138004682096696) (lf 16980353181) (lf 16980353181)) (node (lf 3285391) (lf 140753461166168) (lf 3285391) (lf 3285391))) (node (node (lf 10537246853) (lf 94567664025616) (lf 10537246853) (lf 10537246853)) (node (lf 1405189058732695606) (lf 14362869824) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 16443547845) (lf 1071984265065775208) (lf 16443547845) (lf 16443547845)) (lf 3178821)) (node (node (lf 117110136283269) (lf 117659288174636) (lf 117110136283269) (lf 117110136283269)) (node (lf 14295834821) (lf 747682759690207244) (lf 14295834821) (lf 14295834821)) (node (lf 16040911023) (lf 6051198666989325418510) (lf 16040911023) (lf 16040911023)) (lf 3408255)) (node (node (lf 125906229469349) (lf 116558836432926) (lf 125906229469349) (lf 125906229469349)) (node (lf 53331750363153) (lf 85222218203158) (lf 53331750363153) (lf 53331750363153)) (node (lf 9372058511608756486326) (lf 8560226089090658467876) (lf 9372058511608756486326) (lf 9372058511608756486326)) (lf 1134993975838007326))) (node (node (node (lf 2617434119) (lf 123159665205344) (lf 2617434119) (lf 2617434119)) (node (lf 3691405331) (lf 100067235512366) (lf 3691405331) (lf 3691405331)) (node (lf 1585320401457348696) (lf 1062957274601717828) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3244301)) (node (node (lf 11745222791) (lf 9150404794865009737744) (lf 11745222791) (lf 11745222791)) (node (lf 2056371) (lf 138552693194836) (lf 2056371) (lf 2056371)) (node (lf 15638257831) (lf 1108019659154571380) (lf 15638257831) (lf 15638257831)) (lf 3211609)) (node (node (lf 1220745) (lf 1135007172125491254) (lf 1220745) (lf 1220745)) (node (lf 40136939708425) (lf 140747891376140) (lf 40136939708425) (lf 40136939708425)) (node (lf 66528305913909) (lf 8560226076996030562318) (lf 66528305913909) (lf 66528305913909)) (lf 819744752043212816)) (node (node (lf 100617059360903) (lf 810743601713020974) (lf 100617059360903) (lf 100617059360903)) (node (lf 48933972254741) (lf 90170355925028) (lf 48933972254741) (lf 48933972254741)) (node (lf 140754200477940) (lf 140748629000230) (lf 140754200477940) (lf 140754200477940)) (lf 139649252352126)))) (node (node (node (node (lf 1106053) (lf 1144009973803499566) (lf 1106053) (lf 1106053)) (node (lf 90068884478223274941366282) (lf 1117002670025932872) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 66526963769429) (lf 1130511269750145062) (lf 66526963769429) (lf 66526963769429)) (node (lf 1139548161054703836) (lf 1098986069003124804) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 110510650499207) (lf 954848892573876240) (lf 110510650499207) (lf 110510650499207)) (node (lf 134152566751380) (lf 14362771508) (lf 134152566751380) (lf 134152566751380)) (node (lf 1876131) (lf 135250333057094) (lf 1876131) (lf 1876131)) (lf 3162407)) (node (node (lf 114908697043081) (lf 136349106503696) (lf 114908697043081) (lf 114908697043081)) (node (lf 8523341855) (lf 137997836550152) (lf 8523341855) (lf 8523341855)) (node (lf 9150634525732254580904) (lf 882780299661443080) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3309929)) (node (node (lf 1302673) (lf 16912711804) (lf 1302673) (lf 1302673)) (node (lf 128107132035209) (lf 1130493676355878932) (lf 128107132035209) (lf 128107132035209)) (node (lf 9298276040563618382004) (lf 882787996242837526) (lf 9298276040563618382004) (lf 9298276040563618382004)) (lf 94568940011564))) (node (node (node (lf 1409359877) (lf 117660629622848) (lf 1409359877) (lf 1409359877)) (node (lf 95119165653132) (lf 8264952087519248678956) (lf 95119165653132) (lf 95119165653132)) (node (lf 6510321749) (lf 140754334040102) (lf 6510321749) (lf 6510321749)) (node (lf 141304224751809) (lf 135247849783366) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 9887652990688889487364) (lf 783718703803252752) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 135801968320663) (lf 136351656640566) (lf 135801968320663) (lf 135801968320663)) (node (lf 7315693637) (lf 127553751547992) (lf 7315693637) (lf 7315693637)) (lf 3211577)) (node (node (lf 14295408787) (lf 105564391833664) (lf 14295408787) (lf 14295408787)) (node (lf 581699) (lf 1130537656016338952) (lf 581699) (lf 581699)) (node (lf 139104127590573) (lf 639588118806249484) (lf 139104127590573) (lf 139104127590573)) (lf 3424633)) (node (node (lf 1368227) (lf 7822203200455068467230) (lf 1368227) (lf 1368227)) (node (lf 120960239304844) (lf 1130538756333289492) (lf 120960239304844) (lf 120960239304844)) (node (lf 136905775308983) (lf 90165859516452) (lf 136905775308983) (lf 136905775308983)) (lf 864777994370547742))) (node (node (node (lf 11074183301) (lf 13423370312) (lf 11074183301) (lf 11074183301)) (node (lf 1071961176664260774) (lf 9298113870836938735660) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8523603999) (lf 138005219033144) (lf 8523603999) (lf 8523603999)) (node (lf 3416479) (lf 9076870070726705397868) (lf 3416479) (lf 3416479))) (node (node (lf 1171471) (lf 95667175669776) (lf 1171471) (lf 1171471)) (node (lf 499739) (lf 138551351017536) (lf 499739) (lf 499739)) (node (lf 7449944167) (lf 1108013062084804712) (lf 7449944167) (lf 7449944167)) (lf 3293509)) (node (node (lf 10256632915856606773254) (lf 1144008873822109740) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 14295801989) (lf 85221546967052) (lf 14295801989) (lf 14295801989)) (node (lf 7986913395) (lf 738668407972724750) (lf 7986913395) (lf 7986913395)) (lf 89620667826192)) (node (node (lf 8412490009117514285188) (lf 136350046027806) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1712273) (lf 1062934734277804054) (lf 1712273) (lf 1712273)) (node (lf 66528440295513) (lf 9076734923155465437220) (lf 66528440295513) (lf 66528440295513)) (lf 94569275613228))) (node (node (node (lf 10134560903) (lf 136353804738680) (lf 10134560903) (lf 10134560903)) (node (lf 16308936883) (lf 963880283097595950) (lf 16308936883) (lf 16308936883)) (node (lf 15101321425) (lf 1130537660042870852) (lf 15101321425) (lf 15101321425)) (lf 3277077)) (node (node (lf 9346855575561) (lf 105562780467216) (lf 9346855575561) (lf 9346855575561)) (node (lf 1126004372394033306) (lf 16913186940) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 1108016365787996326) (lf 630578720528236552) (lf 1108016365787996326) (lf 1108016365787996326)) (lf 3359067)) (node (node (lf 1302683) (lf 1135012669683630144) (lf 1302683) (lf 1302683)) (node (lf 57730333745223) (lf 738675560569667598) (lf 57730333745223) (lf 57730333745223)) (node (lf 139104933028083) (lf 7674584206371291693076) (lf 139104933028083) (lf 139104933028083)) (lf 900809545336029200)) (node (node (lf 8486322024707362447522) (lf 11678318638) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 117112149942421) (lf 90170356072484) (lf 117112149942421) (lf 117112149942421)) (node (lf 1024123) (lf 1153051258119880742) (lf 1024123) (lf 1024123)) (lf 810742495423397932)))) (node (node (node (node (lf 1597573) (lf 900827139937992756) (lf 1597573) (lf 1597573)) (node (lf 11745452171) (lf 1135023665605214292) (lf 11745452171) (lf 11745452171)) (node (lf 104576584825608356753915930) (lf 1130517866820010022) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 141304358953199) (lf 1153035866970128452) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 13490004101) (lf 1144000076923781136) (lf 13490004101) (lf 13490004101)) (node (lf 31339772796951) (lf 7822284278442500816950) (lf 31339772796951) (lf 31339772796951)) (node (lf 1892515) (lf 17181925446) (lf 1892515) (lf 1892515)) (lf 3309863)) (node (node (lf 1543675923) (lf 9372062961325334003728) (lf 1543675923) (lf 1543675923)) (node (lf 17114341567) (lf 137997836664840) (lf 17114341567) (lf 17114341567)) (node (lf 7449976939) (lf 74772696842248) (lf 7449976939) (lf 7449976939)) (lf 3162479)) (node (node (lf 1286289) (lf 1144052854287220860) (lf 1286289) (lf 1286289)) (node (lf 127556839309448) (lf 882790749048438804) (lf 127556839309448) (lf 127556839309448)) (node (lf 2023543) (lf 936831191771381782) (lf 2023543) (lf 2023543)) (lf 109964250284104))) (node (node (node (lf 2483134469) (lf 12885450816) (lf 2483134469) (lf 2483134469)) (node (lf 129753983254668) (lf 9371756731943835041836) (lf 129753983254668) (lf 129753983254668)) (node (lf 1843421) (lf 16844898360) (lf 1843421) (lf 1843421)) (node (lf 1157564759124213952) (lf 140753461166150) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 95118293049483) (lf 117659019640848) (lf 95118293049483) (lf 95118293049483)) (node (lf 1107986125593821334) (lf 109964048269376) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 6778560549) (lf 130852286480472) (lf 6778560549) (lf 6778560549)) (lf 3391803)) (node (node (lf 12147990677) (lf 1376412) (lf 12147990677) (lf 12147990677)) (node (lf 1728707) (lf 140747891343368) (lf 1728707) (lf 1728707)) (node (lf 1957999) (lf 1153011673955860492) (lf 1957999) (lf 1957999)) (lf 3375485)) (node (node (lf 10773132750418740527108) (lf 100066161770526) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 16040730767) (lf 1130494776001740822) (lf 16040730767) (lf 16040730767)) (node (lf 140204310323383) (lf 882795692824231972) (lf 140204310323383) (lf 140204310323383)) (lf 954870333990141982))) (node (node (node (lf 1105927) (lf 1144024269602144328) (lf 1105927) (lf 1105927)) (node (lf 4362461229) (lf 123156845821996) (lf 4362461229) (lf 4362461229)) (node (lf 1827031) (lf 107760394485828) (lf 1827031) (lf 1827031)) (lf 3178761)) (node (node (lf 96216999387275) (lf 98965710602256) (lf 96216999387275) (lf 96216999387275)) (node (lf 1007679) (lf 9372081002112122585152) (lf 1007679) (lf 1007679)) (node (lf 7986864231) (lf 1130534364192292972) (lf 7986864231) (lf 7986864231)) (lf 3227975)) (node (node (lf 14429708439) (lf 954862087518715956) (lf 14429708439) (lf 14429708439)) (node (lf 1468213065706651654) (lf 137998105247756) (lf 1468213065706651654) (lf 1468213065706651654)) (node (lf 16577880275) (lf 738668410120208398) (lf 16577880275) (lf 16577880275)) (lf 92368640958480)) (node (node (lf 10846928735012479320070) (lf 783720904437121068) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 14027399313) (lf 1107970730551590934) (lf 14027399313) (lf 14027399313)) (node (lf 66528306077753) (lf 140748494929956) (lf 66528306077753) (lf 66528306077753)) (lf 107214464679988))) (node (node (node (lf 11208417415) (lf 15033983072) (lf 11208417415) (lf 11208417415)) (node (lf 8929043885775664726162) (lf 14362722350) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 843877) (lf 114359611818054) (lf 843877) (lf 843877)) (lf 3326231)) (node (node (lf 5435957263) (lf 109960827043856) (lf 5435957263) (lf 5435957263)) (node (lf 4094074925) (lf 138555109113976) (lf 4094074925) (lf 4094074925)) (node (lf 13282196222757368004680) (lf 1153002877594271752) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3318163)) (node (node (lf 990878240020267148) (lf 1117002669220626504) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 57729796874309) (lf 882790748645785614) (lf 57729796874309) (lf 57729796874309)) (node (lf 134706483601589) (lf 81369766608916) (lf 134706483601589) (lf 134706483601589)) (lf 117657408397328)) (node (node (lf 92919941079177) (lf 900818892795478068) (lf 92919941079177) (lf 92919941079177)) (node (lf 990909030104334484) (lf 1062939682415673380) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 2056435) (lf 140750642249784) (lf 2056435) (lf 2056435)) (lf 954857689941966892))))))
set_option maxRecDepth 524288 in
private def p26245 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x23426186611baa1cf43688f6082af02bc19b81b709da0cf426280550a2200c46e9811d03fa173414e82b70302362c0ab835f0cfd3efe27785129f7b1a5c39d865f011d3eee0338f20856b019c7cb42b185620ad417b4fb988fe3c2a7dbc6c10e693ed639e870f09193ece37f87329f6306dc0fd4faf898a145a7d6c6dd1e453eae0338f99011137666ea85ed1bb13c9e0d780650123139c793408f811e00040484fa9866a00ec1a54fa785461bfc34f8f9e9eeb3dd430682191cf2165a7d2c5590c1a164a7d1c22105ed3c4678886d09f4300ec7b04f9f835e13a40f14f19835e0a8478c808e9f3b090c0f0435f8d821b941af4f9b80ce023c7ccc6690d821b947914f97866e3d727cac5eb1bb13e4e6e180671ee51c6638c86a09f233ddc0464f8f8e763e3632f808c9f173a7436e4f898dfe1a7a7c3c4f10c3e3cbc7c2c4a10aa53e0e7be84fe9f0313fc7bfcf211efb3c143884f7b806e05a46bb4f79848a07827bac60d0a7a12842c94f61866a12ec1f6834a9ba70e6c68383671b863dd46e98dc309c2019c19b83630db61cec32f808d011e00cc01b8f611aee05f41244f778cd21b043728f209eeb341c03382531aba03ec7b9c08f1ee319a436086e51edf0cdc1af424981ea03ec6ae82491e820ecc11c4411866e1b841af440f881e10a42084f6d8202021a7b5c3e108193da62ac84cf09513d9e0b78d769ecb0fbc1a54f5f9eba3d7c0ac4e6b867a39aa7b1c03b01193d4e1548f528e331b0438c84fa9ec300e401a8d3c9ebf3d343704f5d89ca0d8a7adcf4500ce1c5c7acc08d05831bfc33342bf857e0b8c1604f5780d202b400a4ef7835a3bda7a9c1af1ea53d560d782a303c63c34280469b8d3619ce39786729ea7137403781e29ea306bc08f82a103c63d3e0ac869d1e9b1c9433e4f4b839a053c14d4f4982e617e422983170c361d2c0c34f4788be1022752c3271d49167617e82f905f628f22cbc59d0926165a7a2c4db09fd3d0e26981da87ef0fdc2194f41815e035279fc559099e165279ec2851de53cee19082b89e73123c24885529e6f1b0438c41c3835a00fc11781c29e6b15647974f33829a0a5a2e6c0af01e517262e4849b0b993cc60db8ea989ea07f239cc31b1d511ace39c86b29e5f13c430f85c69e5b171c2e282b708153cae36e87298e7a1ca210dc1b9043600c2794c61f0aa53c2e0338f0a9e4f0a8c0f14f25804a12a2791c4e91e430cdc1b04f1f8d221cae392872a9e3b09cc17b4f1b836e13cc2544f1983c63c5e365865e9e2b01d477748e39e2a238c2b588da9e2b15b42b7890a9e27022c346c68d1e231cf433046a78e5e1a9a787c1e11e1b1b2c38846e79e0a1b9a785c33706c2022c36d873b0cbd1d1610c82548dd7314c1418bb487eb0fd43a287390dd53c262a880f307891d0627585128e6f0054345873b0c89195e3a086570e0611ba32cc6590e6d0d2619a83489e0f0cdc1ae4f058e761b6a781c427076d3c061518a049dff06b40e146078bee181a302c5f70c093be62ff8ef89dfb0cd4258837f06913bee337868e9df3156c2194ef7850612cc02181c49deb12c41c184fe9de706bc03782a103c23bc616686970e761ad2777c219016203ca776c58f0c253bae222834f076d3ba62fe84610b821892364c7070e121b22773c437082a11aa772c5fb088e160c30b4ee3863e189a30ac44b0c293b8630084650a8a189c17285249dbf17ec30986150ab21324254464b802a192c3244edd88e2187476dc4750e013a4e00680011d253b6619386289daf131c10085149dab135c2804ed38966070a768c46903553b3e27781fa9d9b02c412480f29d9709ec17b4ec9888a0eea763c27305751bc675d86b68c9f193c378841a82ff05d40bf46298bfa18a235cc7250d713b0619e8ec09d8b0cf40da805b00613b0e1f084329d830f4c1ad4ebf888a10ca748c00b00023a4233ac73d0ce91c7e39d871e97232e445c784329d7b3aec38946d78dfe1b5a748c1311d22106a75dc73d0d191a5609282f68cab195434a40b382f602ca749c41b1d260d2a75cc7250de11a060db86809d6f10fc1ea83b69d6b0724018468183f613bc1cf4145828a1a02759c53f04b51976340865d0e0211c2758c5fd03fa13cc27a86289d5f13d40fd4ead836e07f20a2c74d0e0104de09b814500613aae0788ea98432096a753c44507fd3a962fe84650aa2189a1eec43f07ba0eda751c6d30cdf1cbc33746778e4a19da38ec72f0e393a862ac85929d233a4433a4e9f8bf6185274ec73d0da13a6e73187029d331b5c37f86929d2f112c1de4e9588363a4e3688e918e7a1bba747c2191cf13a36368873d0e253a2e2b683010c113a26290853c8d5f1abc39c87449d0f086412b4e8589da1442741c2190a72072c11c451b891e171a28cc519091e146a740c4750e7d39fe0dc81bb05ed39f610c823a9cf723fc1328a509cdb17ec29d86168d470c1c73646479cde0cba10bc6470d46085a73cc1c7046d1ab63a186ac9cef0cfc21947778ef21ddc0184e7586ae00c2739c2731ce3086417b4e6f9cc61b12736c26d055939ae267835a9cd31a2c365c73b0d2d196e32d86ca8e1b191c386848c9ccf048c0184e6587c21002731c7430e8139863a686808e971d4c343c7090d0d11d63a6874a88e705cc22a830b030d107623a841d08e5397e29282f10865) (q (ReplayFast.packedGroup 6 0x3aba6dec4651f2936d61918ee89b5b112c7364d8b80da01cc6aa4d7785d60b9415d435d89b60cdc7c1835c8deb0f8420446ed87063f3a0abc36102da055a0f1c4dd035e3c340f141579b16055c0388dc287f30e0c1fc46db815a0372350c04507f119f61908e7286c71b04350415786c205bc0ab435b835e3b541228f0e83f714841e141579aee055c6e184db1b6a07ec6d68fd31ea107ee6e181571b6a37342f183771aee136c19b8361036e01e47e98d8b023e1bd41b18dd70db61b8427a873b0e4a1bb433e841b1ef60fac1f883ef053a37546de81fb099e0cf402780a706b53f4e0b683609ea33d446c54fcf808a3bd474683f89e1b3c3427f4eaf836e0adc75746f5866e1bd27b2cf7f09f90fe619a84b11ec90fde1fc83f686970cd41a54fcd835e078a7aec1af09ba3d727e5c0f701153aa603f81b7056e3aa27d2c4c91f493f2626d8f209f8f12bc2ee8f449f8300dc0464fb781d600c27bcc1af1ef13e9e26e8bf49ba312c426b84fc86c30d846e14d0789b63dfa1b0cd0700ce055c1bd84db066e37441b04f378cd23cdc27e4f9d9e6e19a27cac5511db137460ab837b09b61b8c36d86ff0e761c5c32f808d011e3f046e88edd895a13f2767cf110119199e043822d0cce09a437f86a88d2f1a5c39d865f010d1c3e07d8086891b150c24687210e7a1c3a6ecc06f1ea1373e22284008de7019427385d50de51cd62298edc8023137c008471b850e17547b346bd8e7a1c6a0abc6bd1b86373c0ab8dcd06f2341c6da873509de3b3c6d6473582ae37341b58dbd1b9e0d9c1bc8d071b6a17447c98dad00e613a47ca8dd70546024435086c10e6a16942ab8dd89f2b3e546e74f93898a080c28a4f6785463bc40484f5f81ba19c639d86709eaf08b425b8fc69e9f0aa47a78f9e8d7b370c0ab8dcd1b6a1af46d683791a0e3b3e7e484e900e63d447b3472d8156037235ecdcd02ae373c1bc836b1a0e3e4c6de467f8e9a1af417040118a3e169439687350e7a1b04387867f091a00440ac435f8a1a12a20efc1af01f6090c0478f1703bd055e1af81569a7b047c1f7804502612fd60d78f9c942f15642e2435f9b860d7c03c807700be36b42748db51b160cdc5fa464988fe3c821afcd071b86017c1af807f1b5a05a46bb80371ba50d7e6da8dc300be362c324873306be36b2399c3371f990d7e1af8d068deb0a947af464980be370c7b98d0686bf01f41af448985423e7a240c3350901101e03784e71ea1055e0ab8d071b9e101c0b68dc30c920e546de8dcd014e36d46c5807109121bd42e88d3c8deb36d46e18649014e362c2448dcd00e20e546de83370dea3d9a244c29d0542122237ac6f50cf212ac7ec46499f9236d407a80710e6602a400e804f009636f46bb8a170ba219246e68dad09de07ec14e86f4942f03d439980a9009635dc0278dbd003a01c419b8dcd142e36b42748f50942f13bc0fd8517053a12ac33c473380e23f4a379c0910aae16947db86a08da316dc15f440782ae341c6e78407142d12266d681b71d9d101e0b684888807100c211840689030fbc022841b0dde1bcc39e86ff0da21ccc1a584810b4935760398fa68913370c6c584891b9a36d41ca8dbd00e217446ae8dad054234f26aec4891b86362c6e683951b7a141428780710ba206dc0fd829d1a7b3d9c37ac11f07de056420d867f0d821bd2244cd8b1b8612246d686499b6a0a842748071066e0d8c37087250cfa056408f8f66891313bc10181b703f6370c32488fd1b1613bc10181b703f60a7424446498b6e103a244c071066e05bc08a810f1aee34f46ae811f007a056433d867d0e7a1c9432486e11eae12241b14a179b9e055c50b8d068ca713a403981af066e3d5c7e586529f5f0cf41ad4a179b6a370c7e784ab1faa285c6e68fd91f5d3f767908fdb81ba19cc36f4fd98bb63f446eb4a17942e36d27eacfd51f913f3e7e78fc89fa313b42894fcf9b6a370c19b80711f9e3f425fac2a117ea0d8a7ebc2eb04a93f3e6e18fd500e20cdc0db84ef1f2607ec6de829d1f9e37327eac0711b6a3f4e19b82031fa336b47e6c1af09d20a847e681e29f5b1b4439e80731f593f3e33c8f669f9305b46c54a179f92285c6e68dd70bc213b46ea84c30a2d3f363508fcb8d821b941b14fc9942e176c6e64faf8146230a7c9c4ef04060e547d74679808a0fbc08f834b02b21b3c39d867882af373c0ab8f92890b121423f8f5d8542078a241c483090211fc7ae82a51f671b8c7d985a49f4f3e5c5f98090831b0fc42ba4091835e02420abcdc302ae3e546eb8db500ce06347cb8dad1f4e1b8a7e3c51f0a593f1626285129ef7047c0ac415782ae370a1afc0fb1ab9092624e849f0061055e03381571bae09246d68f891b163dec1af4f89866e0aa47ae8bf59f3e2fce7c486e286bf055c6eb806706be3e5a124c1571bae06360db806701ea2fd45f980fb0202357469e80af1f2e1b6c39d865f1f8600cc01d80371b7a35dc19e817d00620ec40938433031a09242e64fc380ce02327e0c1011a7a00ec1d98dbc9f333dc40464411876210ca0abcdc302ae36b40328f991b6a01942084f8f88be10ca208c08d000a10447bd8d8a8823019415081590cfa1c942084dd39e460d7e7c786da82af055c6e141fd89c23c820abc0f501f604046ae8d3d1b9a019c276808302ae36f41cd803b0a22) (ReplayFast.packedGroup 6 0x378403a84f9096608246a78e5709ae13ec3898ebb0ca33bdc6b04645859a0a0c6b043f9815e01d40ff82051c1237d472a806f09ba3d7415085e30d3a1b2c7a687111dea38a4762811d823a05620f1cda71c9619146b983f90ca61d940f180b51bc208fc01f8229119a19447148e09009e05bc6f08d85023e0a0c46581bf05361a4426786771f5e0fac09841e38ca6078c714804f02de38246c2811f007a1d7c3b28de1050606fc348867702620fac1f88faf099e39623b2c1ff1abd1d7e0278225045209846f081ff040a39cc6fa8e55050213742f18ef283c7194c02086510ebe08a46f081ff040a078c704475f82de38246c283ef0eb637840ff820503c737d40f18e548eb712fc77f8e990695194e03a80b50152013c0268e291bc208fc11489e30ca30dac71d43f99c96369c3228d7300ea029c1fc840f117d0fe61b381051c8e37741cb816f1c7638a472a8d8500e2010426d8f8b07f119163288da71c9605bc6c2811f007a05bc6c28e090136029c04f836701f202b40348ce719ca1d946f086451caa3ba471d86531be919162f1875f1f061d6c3224f8386ce3e0a774c4ef098e3ec40fc81d90cfa075a766c4d303b119466b0803d1b4e047c07c80ad00d238243b28de1009a194405480791abf38ec6af8df48ca338246d381ff040a37d415f8e55054213743284765807a02d40de81ad04520a0c11f87650e6f1cdc0df4ddd809e0e4c0544d6589a6075a00ac11f002a05626b1cfd90c9f193c3704d3d808a0cd408f8ecd1a7935860b78d849abf13a40b6816f1c12369c6ec8d8483c701bc15081e29ab705b46d34d5789ca0a942404d5589d201cc1228f0c9aa71ba41e84d4f84a613cc756467984a63ba2203cddd1ab637746aa840706ce029c33c8d6309c205b46a980711fb21b847a6807902de353c6ab8f7b053a0a947d884f51ac935667c98f068cf3357c053833700f20d9c2798fb1053a05bc0b68d4f1aa601c47bd8f4d0dc23f6423f84db0cf235841ca8d589fb301c47904f9f8aee12a2240c5db09011e062ab8f610b4a1bdc36a472d80da3dbc3c086df1bb619cc3968f9e9fab11bc32687029fa701b40fe82471fb53f3e13982929f8f08842544fa788520f22373c6e71e413e0621683c49b17136c2588f809aab37740b68d531aaa101c6ad84e91b160d9c79086e506c612246ab4ea3896e02b4020822d016e3a8c1a44ddd880e055c6ee80a301fe22fa7d2c4eb0982144a7c9ceb90dc13b8e0378f5c9bbb029c2034dc98e2236ce7828e6c9b5f148438341e38962178c0f146e78dce0f426d5c4af0bbe13fa6c6c0411df9362625d834a9af33f345f98f208d37090c34d4ae38bc6140a2bccf211efa140a203cae302ae3b8c2bc804902ae05bc6e384c5080e3eba6bac20300f202a250bc4ed0bd2285a203c44502ae371c6c6816d1b120f1c6ed84eb08023e4c6d98d7906e235d46d584071b9135e66bc8ddd1b5e37127cfc1b709e63ec4018827902553e2e7c58f208af3055c2bc8ee315c53e561f788fa9f1313a46ec4f838e22140e281847f0a0115e62bc8ae29eeb132c1dd4f6987f639aa3a6c5d90e9936de27585148ee305bc20045798ee2013c2628faf067a05bc2bc4db389d613142f485109b5f36bc39dc11f0e7515e622283c71bb613ac20083bb0a4214442bc8583095214f40dc82369b1b36cc1b88db69b1336341b88d889eb72fbc5f88432802b3d3400a47719b8e055a328c1af0ee23f34328869e8c9319241a44f55898214527a8c06b1f4d3d3e26e81e09e8712c427e4f2d9cda2fcc7574f238bea15642f94f0d9e1a39b26edc42907891a6e06e869b03c1371e6e38dc506e6376a787c06d1cda13a41218f0d8dca3bb61b181e09dd313cc0fc4ee39dc637141b48dbe9dc70df41b88dba9daf12b427d4ed388b60f12766c6770029371e1c483711b8d3ac62f186ec9d1713247ba4e5f89ea3cb23a6c4dd1ea91d0e1bd8f5a86b713741ad473d80ca3d9a39dc0731e9d120e03884828e6701cc3994731836e3ac2397c6011cbd1c961bb8fc68de70a8c379471b80ca1c6a384c06517e9121603784848e0f0cf47b446ff80e63e22244c07309111bf60d68ed28df717ec776418982e606220e0c1ad038106fe0d681be838b06b40e24345866a0d121a3c335068d0d3619a834c8d470b0c351418782e6061a0c2c173030907860d781e08c3717e430d46f98bee3a2a304c5f70c110d9619b83648c1717dc305461d8bf21872350c3830d411b362f38fa48d131b3434446ab8e121aaa360c7090e0d19a636086688ca31bfc32846e38dfe1b8a326c7430c990b863a182e08d7f1d3435f46f78e4a1cc2374c72f0dd109c639e82708cdb1cf433646458e76191220fc6fd083d1afe37b841e8d571bec20f464d8df2107a170c6bf05c109c63558270802b193400a46458c8a0052328c651002907f603681fc9d5f01cc7cf42b586f20ad2739c1b51e85070e25c81c29cdb01cc79146158bf618526ebc5fd1dc537562778ed69b9b01f4766412b82f204aa2b2c5ff0ac9088e0dc82228c4717f431146258bfa1892313c5fd0c4d07e60db81f883ef06dc0fb41db836a076a0ecc1b503b107560da81d483af06d40eb41f5836e07d2292c6010a49184e2fd86128c2317ec308460f8bf6183a13fc1bb04fd063e0bb818e8c2f17ec30b4dc380fe))) (q (ReplayFast.packedGroup 6 0x77c03d8e3b012e34c46b98e5506f6369e00181df0cf237d46d387331c1135ce00181df0cf237d471d807b1b4e005c26381d90502382424482a10d3a1ae416685d10e8119e603e86789ab713742f18ef483bf382472580971a6235cc0308d5b1bea3f346d382a103bd3f360b48ff29c97392c7e68e289fbf19a40474e4b9c9635246b980971a620ea472380fd1fbe3ff432f8f051c9635246ad8df50752391c7ef90009c97392c04b8d311c760de46ad8df509d235cc0308f770dcd403601b838507f1400e02981d6a00339b471d41bf850606fa7f9cd85012e34c46ad8df5006e35cc03080fb010e197c3658bf509d238ea7f0c4d32005397625e8289010e1a340e24d5b9ab6395404b8d311ae603ec00184f300c23f847148e091cba37846ea8367011e3dc471d4e5d812e34c426280fb00c200e472e82831fe60a146c2865f1cb20fec02c8f051f5e0d9c7b78e3a9fc3356c72a80971a6235cc07d80611fc2396470480971a6200ec7f986611d3a3aec7f88de11baa0d9c7b08e4a9fc3025c698803b1ae6018407d8d5b1caa3f3404486611d3a3f841008feb1bc13f8600184c31fc13fe610081d89f9b025c7e68d308abb157413f4e5d812e34c401c80fb00c2021c3308ebb1fe2396432f8f05038a11fc7fc8ff51cb93fe604b8d3100c20d9c8004fe19fc21d026adcd731ff2025c69880fb011e0b046ad500b8582021a804c05709a20a440ec500781f63c2a7fbc0fb1fed3ff604b808f1a613f6e2598f829f970b0438b85028a47136c1bd803909663ffa111c5230445395e04b8d3106ce0dbc7ed85148ebf12cc26b87d91f051b9e01a80611f95000e0018e4a8a0301947bc40038dce0b0438b8ffd1cae000c72a84d70ebe1402373cffd0dce352404b8d31200b0404047500380b63eba800cf211c753ffe79b808a9d1b3a341a44ff9812e3fe46984ffd812e34c40018ff91ca91b9e0018e55012e34c43738ff9871e392a373c6e71c751cb638b82c1011d1b9e04b8d3100ce395c0018e5509ae1cb401d8e290752391c08386e68e5b000c72a80971a62019c72b84d71f21000e04b8d310006041c72381011a920ea4714803b1c761cb472b84e100ce3e42001c0971a6238ec00183791c95000e72b8e3b000635546fa40039ff238a472b8e3b09c2025c698800319ce339403e8ffd1bc200e47854ffd80b63ba27fdc0591ed13fe672b8e3b09c2025c6988ff780763c2a774c2011dd13de62718f789f2705f40858f408007000c6b94f5f811607f61e886e90cc5000e04b8d3101f6395c7c98d4903fa000c01d8e291c963d7c32f808f07160ea47234f5f812e34c407d824700c23d7a0fecf931a92025c69880fb1cae01847f9865f1e0a38ec39681fc9fe30a147f84ff5898617b42884f93812e34c407d8e57048e018401a80ad1f263fce04b80871a613fc625e81c49fdf13847f6c36f1e413fae25f83489fd3138401a81031e153f9e0a382969fcb09cc15e46f18de20b327f1cdb30cbd3f862f68e5c9fbf025c698838b1c953f6e2628e289f9b0e147254f939ebe197a396c0971a620dd41b7872c9f1f0dcc27e4e7380d639ca7c5cdb31be93e0e01f82291dfd3df6022828303893d7635c82d09de701bc1508fcc9ce702b407c869a9b170db40388d8a9bbb13440ec4d61808e0db40e28ebd1e89357e139832105791cde210840c8ca7051c732411d82ba04aa04bc7371bc204747258e3b1abe39541bb8653012e07fc6ee4653822a047204bc6531cfa08ec7258e3b1abe39541bb80970e6e3784026811d1de637d47398d609de70b94175807903ea07e415e849d02b6086a739c24313e5357e71d811d1c96357c1b883d71c8d357e08e8d610e6e378410284c7012e38ec08e80f5022a35240568fd31b6e395a329ce3b0e6e3784026811d01ea392c087811b1ae6391c03683710ca6395410284c703ad194e26d86e6812f04743298e3b1abe0474052809706ce1cdc6f0804d19ce33941e683991dd237766fa8f0f1ac3043c6b94d5f86ce0e5472a84db1abe35cc0368f210dc6356e38b8d5a9abf043c08e4d5b9c961d7c28147d99d761c4c27e4737823a043c39b8d5a8ecb0f847c74737823a04546b98069035a06f408e8d49047e00fc11480ad02de361408f80a11c120a0c3ec87368e2b011c25f83f905061b6432a81c48ca7046c72343f987de0d2a08ec16d0239078e37882d0823b38ec6d3811d1ae601a40f18d490092392c20786530e2a37d403c8d75015239540ff84db06ee38246f08f210bc612cc1fc471580d213a438a8f210ca20dac396ce47075238a2329c3671b4e35cc03486531caa136c79086dd1d3a1cb472383931c521a846b0475f8bc63822396cd7301fe243a329c3671b4e35cc03483971c8e03fc7b786e5078e0d8c27586531bea080c03c83c703f205bc120872c8e2b1b941b186538912382208ec11d081e288208ec0a702390fe67be8f44823b392c0f18d491c1201d402480af1b4e0fe42e885e30bc2395472c8203098637d403782a10ebe1a747a6811d0a2119461b88f20823b127424f811d00611916275851087f301246d383f91bc2191435b86b50d723aec36587150ca6194472a82031bea1d7e7578e3a8ca319446f0465380ea0a741508df51aea353c72a8e570966135c27d46459bc2191414e8653054239541018df48ca7) (q (ReplayFast.packedGroup 6 0x13c5864555963201345f542698a02090440480330cce41dc2aa84b91dfe1a2c347871f0d4e09a4120810116d2147c3fb85428ccf1404120880902f205ec762866702022da47ab851f16ae138403385431e421b8c393466780ae05ec0bc8ec5048200cc352872f0cce3d5e5a9836f16ad1cbe0bd81791d8a1cbc04546a582f605e476286a48e5f19843318e9d0d4e09a411686bd96a62d1c25b900d16b91a960338b57191e08b413486a50d7a3d5c62e4555806610b4213843120ee2d2c08082690d520b043974501a11a42542aa8501161a20248479077084e05ec0bb8a2b0cc61a9c8498b7701e6044c1dd4b6b88aa416a515c101006610b421384310e5f021c0338f5a8aab12e42808809211a423c28f9077212e070a2a0c42d0795140684a82f104762024846908f20ee109c21684310e5e00cc5a58b0509723bfc34586cb0a8214045a745418a3e2d2c25c80331dfe3aec389868b035a007400f82ed21322d842778ead16a215045a983350fee1c342aa84a909862dac14a828514711fde2708b568a832d445a581ad003a007c1768059098a2d1c14984a9050615543fb8a2b0e1a137c2a08b6d0b7628fa84cc4d709fa0e3c5ae50978d1e1c74296411182f605dc0885095884e42444045093848e03e4134508fa0ee109c601908f1662424602783bca11f2da401981c30d1e1a4c33782c116d204045b48009816e0024043508d82f2109c0bd9082a1170e3c633480982f205ec4048ec5084e0ef2844c06701163e767ce8f4290130bc411d907702f205ec4045077a11241dc5b25089845208b45ff4b919722091c1218c2c972310b4213843116f209145c8508782f605dc1eb80f2a1073b141de48099012420a840c17902f64202842c3bf0775420e4038030a103075c0da8495006141fe185832ea0fb109c1a083bc82230444079507b89f2083a83cc4db1e151f663ec86fca0ef08ac5a550758e2e0b04839c08d00ce2d5a37dc4470df5193e3278f96a0e3051c0b84901882a105c480506f920e105c48b506d867e102a835c4390c8e182a363c6b30d8d41a61f083fea09f0a448275067843e096a832c57d0b1a12a2831c4531b223b6c23750618936123c2cc4d918622364282fc4cf1ff63ebc82ec0cf02fd416e0c49059828a11ba82bc4751cc20c5c81981890a7e035c1e5505587c23d2622f8f470816167c0a98f489393114c22a89c8a0a7113c74f5051827e0a6a827c4d103b541360f38206a09707ac103504988be0f2a823c55104b109762d784610c49096612e82e504b1411622f815d0819410e2d78dbca06b079415f4aab8b8240d2544caab15260b1c5444aab85920b0c555504182820ffa81fcd7704ad40f61938626a07713d40fb503988721be281bc3e9025540d60b282bca0670c5c22b861ca0630c0c4c04f8589363e12092c56102493ace06b8eb29b23114c6c8502f8b0a184a816c1ef1e7540ae186861aa0530c042b88608a04b086407385512049409e10c9025864e096a811c1c7040d40861398296a03f132c7d74de188ae378280ec14708010a36180828d0c11406e27981f6a03311d430e5017827e0a5a80ac3e10815404e1718296a02301f40184ff382c6103a7b4c7470d8211aa740c3170c361d2c0c44e679df21662357c52704750a36357828c9cb31d3c73186f89caf0bac11c4e4787c20ff271dc2e5047138a621d856b0c11382674086088d571aac3a94df58636096a6f0c3111b23168430d4d8582a6167c15e4d0b83ca0952681c4c703a934066c28d0300e601c46804d039b0a342c0378d029b0b018c03280671b21352603283791ba534c625f8f8299cf0fbc0228e9506951c3e26386f1809a075a1d8cff1050a1bc20efc4c31cad049e030870e8247011c7f88e991ec1025e03d8e6680073fcc09381df0006025c6988ce719ca0f040918033007200ec01b8de11c52361426383f71f5d048e091800303be38ec04b8d31077e391c1ba83b12021048e00181df1fe638ec04b8d31077e391c1ba83b1024e048c330865f1d3a3aec7828e6d1e4237d423f82011bc238247c180391fe207146a48e59050636140288f69069238a27f9c3b106ce38ec7b88ff2a023041c0454ff3824e3fcc1c88e4706ce025c698900f820e023a800c4e903c13ff678e85989fe7025c6988e2900760d9c1d881df00060efc7238e3b1f9b041c7c5c08b1e16198423f8ecf9d3a0d2272acf8302023c4a1d8c097076234c2093c0971a62049c1d8c0671c75049e0938e3a824b049413f4127812e34c472a8033007638a401b8d85006a35247678de10246077c001809719ce3394107807d015e0cf40da8031024e0ec41e084329cab025c6988e5506f6136c7bb8f8a9a9f01f46a74f8b812e02346984ecf812e34c472a8e3b06f6136c03380391f21392e01c81011e263f6a6d3c4dd096613f2091cda7012e34c40918de10072000c0ef86791bea01947c68e4b1c75395e27585ed0a25392e7c58da7812e34c471d837b1caa000c2758e568247000c04b8d3102460d9c71d837b1caa13ac26385148247048c71d4d8980763b3c7b04123812e34c40918d85006e000c0ef86791bea01946e94d7387e63622091c0031ae6025c69881df0cf237d40328da702463e2c32f8e4b011935e614e8d789f17000c0ef86791f15392e01d80351c5235240578ec49ae7) (ReplayFast.packedGroup 6 0x5e40bd881500610f761768d0307ba4202393c2ed09de08042898d03210216141eec057052d075658684bf1f0612fc02086930dae0d243af8b1c80db09a4290806d074e0f74260853d1eca07543bc8b05161a2c641148d31007e1c9a3bcc269074e1c7c3bc4e75807200d45a5477987a609a429084c10a7a3d940db84eb084e0bb421885111f96184c2f5856509520efc1eb8e750ef13f2e29e857710ae12a20eac4eb040207527b2c4eb085a0b9c2138c0907a6144431586130bd218921eec269074e14045b08b2918d600d408083dd17f612fc5b78f651ca92dbe1b78c8687bb2ca45b783dd1ecb019c64343dd874e31ac04586611d3a0d2423f8f0b190d07560da82ed2102075400f805720ca0a5a036c50105e208dc03683dd16c22dbc0808c87006a019c35ecf7101150f7627582690a420bc411b8b6f085a0b9c1ee8fcb0d7a189460483d31ba91af621884eb05e208dc13484cd036a148417685ed0aca12a400f84eb04d20bc411b84cd1eca39e435e4fcb89d613341e985109f3b05440b84c0985e20b9c2a983bf04a90f76275806d04d20bc411b84cd02f605e40da83dd0a2614440e48031077e0f6c73a878887bb13ac13482f1046e13345b7817b02f23b140da817505ce05dc2f58333181200c47b28e790a2a0f741ef81aa9ecb05d40ec850f0f3d302627581c90d7901b628082690a420bc411b84cd16de05ec0bc8ec5036a2c1458c8b2909d62c745928c09006212a402b81c91612144c1f785d100da2c440398ecf164a2c743278b3880db17445928b1d1f6219e42d58b07167201b43274c0989d613346048b110402144c7518ecf8bd62cfa751c42d086233b2604cc09163933b62048872981313a458a8d5d1672302459f4b6f82f605e4762871f163a2c643afc36b16491c7e38f836f070a320a38fcc5d06f2319a280c5010e3e0e3c1bd8c828e3f140458e837716491a961c3908a8a0314046768b6f0d4a1c7c0bd81791d8a40141608717197e3744633450199da1404352871f006a05ec0bc8ec50ebe317425883bf17021b9c76786608ebf33b4352871f02023a8a38fc17b02f23b145a9875f0e3e2da23afc17b02f23b145a984d71ba21c445ab8f051f751c7e01d8b5720f21c7c73a46a599da2dbc35281010ebe148c5fb46a5969612cc5ab84db00ce3d92280cb6f16ba33b42808ced0d4a2dbc5fb4e4b84a62f923afc4f9085a109c2188f5b1c961d7c0328061191e30645c082110cf13d5e62e852317d5140601a8f3702f205ec76285011b1b41e462e4501806a140463f84db211114062808d8c9e6f041c0808b5a9d4700d483c452380ce148a73ac0fb02022d12676cb6f164930d621683c2981b02b407c8fd298131484278861f077e154c5838241015a03e40368fdc96df09a4178817902f633b45b78b051632132c7628237161a3f6c3af8ebb16621c4c29085030bba2cd459f860d0a792dbe5b78c0d18122d4a606c17902f63b146048b4b007241d42814c099f9640125b7c26905e205e40bd85e30bba175c61c8ec5046e30245b78c5098132db46048e4b00ce325a5b7c17b02f23b1419e8e750d9a2dbc6068e4b0ebe019461a4e7582f605e47628e7516de1a946064e758c1a132c19e817902f614f42528e7499db33b42f18b1504d233b42f18ea30bae17743308e9d1f3a136c01d84b1069628ae1f58a2a9d4700ec5a881010116019c61e4ced896205e40ba8ea309fe1bb438987171d3a3aec1608ced160a2c240208d3106963d8458683eb166a015c14881509d47136c281871705822c74676c03b200a41ca61ac4c90ab21b346768c3518e7148478d4a2b992e32743668c92909705e40bd884b109e00c2404c4d90bae13fa3fbc1d1046d09260bc817b04911af61e985148a031b64334900484d3202421382690a020ef2331c36b197514065b2803300b6013c02c907717fe2cb45d88501197640141bc8c8a8a03198475d81bf189509a640484272122198c13488090d7a1404116803320fa15540e187278d1e19bc393872f815a03e405b4727877e2c1a35ec42721222c12331c66316ae198c13488090e5e2d1435e837916b91af601980fb00ce022c3308e9d1d761af45a584b90e4d1af60bc817b1d8a015c35e472f80661c7c3978b61077e2d6c1ba806701163c2c330847f09d23aec5a7867904021c9e83b8eff16951c7e08383bf16b5198e13488090066040433185010e3e1c9c39783bf17111cbe03384ad06f6136c7ff472780ce040401987270e5e31ac02d8bfb0386402c349472f82020dbc7514727895a0dec26d8f370dcd1c7e0198c870e3e19841df812717011c7e2568179085a109c218817b1d3a3aec0e18f5b1d8a31741c383488d530b0435446a7871a321a352cfdb0d260b0480246638cc6202425c8f830d260b04347866f020208b401980088ccf199c63f838b1905199e1ba83791941198e0bc842702f6198c33390830106081a333c22d05e208ec4f4466384d220240bc842702f6198c841867916ee02b4352466384d2040411688090066080433381011456198c1df86e902ae2fbc1ba83d08ccf2ddc05686670066049a352c101045a00cc51586678cc219b405b4501884e0eea134c501101200cc134907d0aaa08ac25c8eff0d161c7c3338b31009e31ca333c2410a3e150c2708b1d009e31722aac55500b6)))) (q (q (ReplayFast.packedGroup 6 0x2d1a24cc55509320db41c18c828aab3174635837718cd12663938c8680db01b40ba879280db0bc402e8679009a08dc24c8555009600cc3408b47173e2e9c7ed838300d91a06218842700960ffc0268681090208a45ae838307de027c508468182ea24c22aac04b009a020c0ba8427086215545ca8bf707fe0fbc49d467982f205ec3f680308933017424c86970d01126633c8b6105e206d400e823717f608a424c472786d632da340c67918d6043c02e84270862321c0b78cb707fe2eb41b583ef07a6284233cc10f00ba09a4178842d05ce13041cb851509d613bc12b81110795043e02e810f036e1a5c78144a1813a00c2240c67916a5043e08782f10d0208dc24084a116ae1c3408288ce8e1b10b4213843116ae08a47ad46d79712090c61246a997ca090c5bb469782f205ec19e804f0061043e21683c50d2e1a04240805d084e1aa41db817902f6013c0188105021e1e12354c17902f62d3c5a58f03009e00c43548b61072a214c1b88b5c8d530dcc6e48da68d2f109c19e83b68cf308a45f54481890231fa280c1b5009a00c2240cc1d16b6017413482f1085a05ec0bb807309d2120407a80f9170a03cc1e1854f04821484280823702ae078434c869f1d761b8c7ed8d311f0639b46528c63095612f41b38511009e407c29e8583195d1406274807302f205ec762804d18c6078434f86e31cda0d9c1b680a9040a3292240c48109430174216810f078912660bc817b0fae1f6c0184481983a01740bc817b02ee12040798241093206d4026878900611266274807316b60174178817902f608dc0ab82290ec61d9c0f080310d32013c75d8d3118c5120660e8b5b00ba0bc40bc82e702f609545c282430ed61da4018804d046e055c11488c8816f0a144f0405d80ba02dc5908c7f00ce128479b8b5b0a02126421683c3078a1a5c7d58c1d0cf212040ab469780ba02dc3338b2089c73eac60a44a182f205ec73a8ec503f102de02e8179084e05ec27180b709422c3233cc2010cf102de17881bd046e138c582822904d2140402e8499098205e40bd8697161230d4290853d1e0602dc19e80590062081c3eb469780ba10b41e182f1037a08dc582822904d2140402e8499098205e40bd852109d614f478180b7067a14747758353164a00c43ff83f1167e183459a451d840e1452271c05d0cce017479b84e316ae019c0bc817b0a3a2d2c76281f91f162d4a28ec06700723d7a271c05d084e0edc271851d067a0bc40de823700ba3cdc1348501093213040bc817b0d5200c40db84a50a7a1a5c01a8c19193a01943068e55097a324a354c2f1037a08dc0ba835312951a5e01a80670901147602e8501093209a4178842d084e10c428e82371eb6019c01a8f3709823fa40458c030cbe148478286968a3b017434043478116198432f8e9d0d960d241a38091097628aa271c4e30cbe3c14114822500ba09a42808499098214747f486811806148434bc53d1e0602dc7368be4816f0cf42758179084e0bb4218817b036e3c6c0188353016e1442340c179084e05ec250451d845205e4213817b09422fba271c05d1e6e023a24ccb61165232946438f3702f2109c0bd849917f6128676283b68933019c1ba803509033ee472a440588fa0ccc0d543dd88ae3a02133c08b1e2e3de2089c0650d2e3de205bc5770aca17ac309406d9d323faa02ec50100ba2ca45b08101006a01b46678c8709c232dc1bc8f0a80bb01b413482f102f20b9c0bd84c100ba08dc0da8ec502262c145988b1904ce2c741ee81c9040200c45888257048a1d7c606880d016e2c1a1eecb3109c205ec0bc8ec51632010417882e70a2a144c1b38c0d164a2c1c05b82571f620a741ee8ecf16710f7628985d10a2a0d9c3c08b3520122c542408b0884cf2cc40bd81791d8a0bc417384ef09da0924588825700ae09145848b19085a109c2188b2508120ffc1f78a7a8227044c0368540822705ec0bc82f100ba08dc762871f022507e601a803b16a5044e0bd817905e2017411b8ec5044a09a4260806d02ea0b9c1768177022603cc120825709de375410083d90a261a040d585d106560ccc2f582bd02d207e408090050d52099a0fccb5316ae2d745b68b4700ce0fbc327405d84d201b41d3805d03f204045a98b6900762d5c033836f09c23c84372866920e507e60368269074e01741e984c105e20b9c0fc825704b613bc28883dd02261c7c73d88f087bb10b41738431066617ac089871f081223f20fcc06d210e15020eac8d711ee053e12f88ce816f05ec0bb83db01e501760368b31160a0bc4173805d1622095c27190871ce62c1a02ec06d04d2130458281d50a7a147424c817b02f21294251803107ba2c6405b83d30a2a05ec0bc8269098214f425284a300621284100805d167e17b4745814f0b2902de02081f9210e08045838b0d015a03e411484bf1f063bec05b43dd96322cc42028b1d09c21b5c10083dc8daf2c5459a84bb00820cd41768b0d052a06b411482851f0628f434586930e1a1b5c2b4834c880b2c6459a84bb16620bc4173842705da10c45888257048a421c583806b0e4e015c5848405052e205458a472796222c347c18e691ef1075658c8b3109820bc417381d50e4e095c26087271622091459f860d162a06d458c842708622cd41ee877900ae07345848405102b0fcc1438a6a8ef3) (q (ReplayFast.packedGroup 6 0x136c033808518de00ec00a83671f1a019c042812718dd021605a8ca90d9e02d4654801507262cb401a8c8b00ce0e4466584db06ce3e4200ac0fd02aa00545c680750c9500560aa80fd002a2f5c03b864a802b140463780b5195200540428b2d006a1b3a042c0150a0231bc07e8017016a32a41788085012a045c5b2823b007e19aa042c015035e05542808c6f016a32a404283a9165a2d9401e8662802b005407e809902a6035c33c808101f906be33c8153185210b417382ed0862102c62582b9054223a200ac0fd0d362cb464583370cf230a40d7850118de017c05a8ca907522d94056816f18962ec415080148d37140463780b519521a6c07b86cf87522d9234dc0d70cf230a42808c6f01fa005c05a8ca905e20b9c12a8243116e046411d8d6520ee277a33cc15501fa01e4325cc8b165a0de465d415581fa02d46548679165a1a6c03e8b8d1916055408c8b650dce197c782805f1edd055607e869b19160cdc03f8bd700fa2e3433c8b2d0a0231bc02f80b5195205dc1d48b65006a03dc37380ad11521dd445d866103d6192c0aa88e48d3719e4596850118de02d465483a916ca00d434d467982ee03f402f80b5195210b4218807500f201dc08d8b8d1852322c5eb840b09d23f644e588fd0dca036c776450181fa19e403c8b2d007601f45c680fb0a02017c04586611d3a1b3c23f83488d9f03f433c8c8b00fa2e3428080791fee2cb233cc679165a00ec34dcc29165a322c6a48cba8cf330a428080fd05e210b4173843100ea01dc5c682550816090c53b466382de2ec2280c663191503f613480b51952046464580fd199602d465483a918de0db405a8ca9075231bc07e8ccb05e205d4216843102f619e4596804901aa05b411c840b109e140233cc4b109b600ec1a480670d9e049e7828fec81fb02d46548269024e2cb407e8678824f049c05a8ca904d20ea46378c8b06de2852093c0b5195209a41d48c6f00761a6c5d8875f17fe12fc6258f7d0d161a4c78282c1024e2e341df8c8b19ba019c7f7475f816a32a41d48c6f00761d7a34dc0b519520ea4637803b05e2014434d82390ebf0804614806519160dbc6e9469b82ea05ec1eb80d48d2f3eb47f54679822e128602480a881fb0bc40ba817b040a017411c81170092035205ac0fd016a2d9425083cd05e208e408a867881fb1a6c5c68b2d00c203f42508bff00721a5c045865f1e0a3dbc6454727847219e2353c4bf008e3c4c77f469b894202d45b283cd05e208e4085867982ea109c0bd80d500aa0ed2250c3cd02f2109c0bd84a1079a10b41e28075165a19e46148c8b0d36041c7cd469b99160dc465d4679879a10b433c807d078919e60bd83cd084e05e4250cec5076902d605a869b171a1a9c33c8b2d02061a6c5c683cd016a09a403281dd00f61282353cc2900fa017233cc69b171a02d433c450182f205ec280469b81ae0f347c04697871632ea340c457031119e603a82688ce70dd4353466b9aca2ffa324cc8f185a352465f455582ea05dc0d544a198522f5c6458c4b195213a41ba8f1889070914537404180ba0104583807b00da10b4218840b01ca243a020c0411639120615c82a113e1010659280d7085a0f1402e8481162201fc216843108162c1417884a10482091c598855500ba2c1402f864909062ca41008b0d04520102241c52100fe2c2c02f802706ee136c7b786dd0dc63aec38b8fdb0e4a2c3459a84cd1e362c542ac85e31672120c27f464989e614842a9807f1616017c01382ed0862406c14e86491ede1b743708ebb1e9a3dec584866b16523f6c58684cd20123c6c2dd85648cd7148417382ed09823e9478d85ab057919261b383770cd5128602e8481162201fc216843108162c14056806d00be12840f381f30c92037433986df06ca3dbc26d83670cd73d545944649960a0bc42aac23b165a08b452d4041874e2c64020836b0e5e19ac3378f050da61922250c42d0862017403f840b00da0f5c46a448180ba13a458280ad00da017c34d410f8b5e1022036c06d021e03e407d8b04821f01b402e810f160a2d1403e807b16ae2d3c5a48b5116ba04461bc8732821f01b40808b0700ba01f403d842d0862102c080806d16162c440ba82e705da2c5415c82a112d101b602e807700f201d4036810f02de044407c8b7b16f23e245b9411196a22d3c7c48b46821f2d5c07c8b8080db2d2407c8b7480bb043c02e811104d20e9c053806c822309a402e810f074e01b41788111046e0724240411184d2017408783a700da04440268481840a10b4218816d0932102c425411184d2017408783a700da05e40bd81110aaa120408d87630ece12822aac555008201740878269074e044434086971a6208a4347866f0e5e19e234bc42d084e10c45fb836b1eb51a060bc843102f6046c3bb88cd009612041148ea7172a3e545fb41118aaa09a402e810f074e01b40bc817b01f21a0408882290ff61ff4250411185e205e4173817b16ee04441df8257036e027442b80308d03155407c867980ba043c13483a700da1a045c38b7f02da05bc33c468185e20b9c08883bf04ae080c24c467984d2043c1d384311d4e0dac5d183ef093209a402e810f074e01b417382ed04060ae45e4870d187a30641508a448aab09a402e810f074e2d4c5a58b5d0aaa0dac5ab455596ba2d4c0b78b510e2a) (ReplayFast.packedGroup 6 0x3f2041c673000602b4260842d0a42046429e83ad0766089411a80cb01060f141b084e3020e307434b839089c7019c35384e286c305ec0bb825300fa03ca041c06701060d847e68bea823300cc33980030d3610b408c86628d3705d40bd853b01a919e60138f248ce7019c03686bc8b4f10b409341ed804a009c26082f105ce148427584a90a2a14442d3855303da0efc335c1e704a9169e21682e705da10c42d386251fea15920f6c42d03da154a331c10b078914761a48e991dfd07b607783c481bb07b47ac86928067000c019801701ba0172086c3ad078500ce00180ad006613bc216801700ba198c12983ad078900ce28e801700ba014c02a8033000602b460a8be51832019c1b7810d0cd6307408384e18116198474e8fea821b005c02e8055182a30641b78033185a0434270900716f1147600b805d00aa02b400181dd00ca1c7c28e866b021a2e44339865f0d963de40f084e9191d19ce019808c8cd7005c02e852109d630242a886628a3b005c02e80550e3e07740298003015a1304041866b073613ac28e467189d23c32335c1dd0066005c086866b170235545c7466b80ca03ec045865f0d963c147bc8e6d191d043617882e704ae01740bd8177186a04340794663803a007c26084270a4212a42a986630c97034429e41ed897e3df2056c003015a07b41d986a503da02b400183b316de31aa291c1b500a600c20f6c1ed015a19c4635803b0006321c0338f8b020e0eb465242699fbe1b620f6c0ad000607b41348001006600ec01b81f709b6148c08383b31eae2e7c11a904f18ea30e4324cf7f1b55148e1c8800284d3020c001817502f6148c335864901ea0eb406a8269044a08d436c864b06c1192633590790c9109a613483908cd7041c33986610116017c033806180c219ac0858b808ce7041c74e86711dfa3632338c3b30005148e001801700aa014c06386711d3a09a462e839117d6041c29146718cd6198436e808b01f6041c7e48b81077e31fa335c17b02ee019c032806118322e0412980f28c97195437e464980060eb463f45018e5a37421c8c3ad0766318a0fbc3b318b907b6056800301bb0eb461a40ad80ba01b402f80ad00fa01ec06e839103da07dc5a78c19177a00d426d808b0cbe099e7828fd883ef0174056807d01ba0e440f6807b00be01b426e81f7006a2d2478c8b5083ef017402f806d0116197c3658f4f048a017403e864883db017402f806d16c23094667803504cd037605683bf00ba02b403e806d01ba07b46438b61184a00d47d541ed81ba01b47de80dd00ba017c03681ed09b63c2c79080350dbe354c5ad41ed815a03740f6800300ba01ec03e8c1917923d4c64b84f107f232720f6c05d01c601b404183a111fd03763398ca506f631fa056c05d00be009c036800303da13340fb8c8717022d5c056864b0dce197c36586711ea2306403f80dd0482091c647852109e63c6c2168431078a140420983d707a623f2331c66307f23b7a331c42d05ce0bb421885650c1a1892325c38d18fe0e1c1d38c5c83ef017402f806d03ee136c1bd8f77011d09a6258834883ef017402f806d16c22e2401a82690116197c36581f717a601fc61284e90e1107de0018b8916c201741348c0d199e1484036805f006a022c32f8f0503da1334013808302a63e5c0408cd709e63c6c0fb82410a0314842168553078a0f4c2dc83d711f90fe62908f2883ef09a402f80350116197c33886da83db017402f806d1cea0e4404586611d7607b4643870d0dfa2fba0f6c1f700da39d41c8907900ba020c10581ed00da017c73a80030722022c32f8f050cc23aec0128bfb16c22e246988e55181a3e5c63584bd199e335c6d78cd2872309a4643838f190509a61bd8379196d07de7c0806d07ae23020d7c5c10825055660e82431709049e1e983c482130bc4173807d04b607da07ec053099a08d40eb40b5822a024c02e4095802e012402e40858212017200ac42d00ea0f12001c015016a32a404a8b2d19160e5c6658cbb010a31bc0018bff097e0d9c07e8e9d0e263d142f18c4a81fb005405a8ca9012a2cb46458397199632ec0428c6f00062ffc25f804706ce05e40ba834b07f20fac5d8804b02a20a0462585e31ac1025665d8c8b00ce0214637800317fe011c00a8367085a10c404a8bd70816023400a8083010a0e7c6458c6f00062ffc25f804706ce109c330865f1d3a3c147d0834b056a3f6467083eb19ca138426185590bd2285c66e85930c3e3a7a04acc8b00ce0214637800317fe12fc023801506ce05a45d883f91e223f02001c003002e014c1344003810a31bc00a8367016a32a404a8ccb072e2cb4645803b00ce03f400190090402049c0464003816a32a400a809519960e5c5968c8b00ce0d9c5d8800304023f04093cfe31851000e00a8367012a332c05a8ca91976322c1cb8b2d00ce03f45d8808518de0fbc00184c71896045c7e88ce4822f176c32740038ba217a4327800281fb02546658015016a32a465d8397165a0d9c0428c6f19c23e8436a8eb907da312c2f0841a812b06d40428c6f002a05e42168427086205ec04a8b2d197603f467083fd07da045c04d816b006241b44314117997603f467085dd010a31bc64584db0dda2ec207ec015012a2cb465d808518de12c41b38c4b0bc603f46738bb081fb029c80440959916))) (q (q (ReplayFast.packedGroup 6 0xbac12b49df85361af420149cb85d60a3c11b40e981d200c24b4c2631501159613b856491fb0a5414b805703ad21ee43d887f095123c61938eaa91d309d401848e59ce239fc13b84a8901b11340bf45bf8b7e203246bc25711ae096a2ddc3270bfa16fc2dd8e7f1f8e0bda46bc07d1f61235613b82f6919b036c0c448c98926123c2e548bb85ee39fc10e84a88e6301fc398455f8abe12a245bc26514bd214e1318a251502071c3b4484b829a05fa40ac54d095120362dd84a88eef11143bb45b18b6236f23ffc3070c8d1ff632d832e8ff70f4c1dd47db81a608ea3c9c5470a491e060698e7c8ef308742924777869e0ed22dac147080516ae1a7840283e312a42d581f1057516ae2d585b509511dd60e382108ed7117c1e44769843208e23b3c0431cb91cd62fc8734812b0db404a4085808602123b0c2fd20d51d7e032808c8eb70de47e144bf897e35823a1c4db1f1d00ce25e8032829f098c0a7470f80ce3fb2386c32315551c261f490448dff026482546fd87c241020dfc043037d09c6023875a80d701ac5fa41b3836609c210bc1b1042d19c622b86708ca3116c328440588b610120fec46503f907de21f81f68dcf011c7f543f989e20fe236fc07320011b6e21d90288daf0e147d04045808a35ca367c0711f2d063e233818e816b133405a46bd80b63592354c44f0c251a9e102870e8d4b17ec0ba86170a6a14bc21983e709511a6e193854d03d23a1a34bcffb077919ce0a5817e848f115c39f8e6108ea062412390328ce30c5c30d4667828e163c14b466383ca3cea328c3d5079116b6226905e8b4f115c7308475030e0a9430d418f864a03c40c7454188a611ba291c589080114767ba83b689fb09d41a344e3a08613863218ea4880f2d7c5ae8432880b10fc1ea847c87ef112c6d6853b1d2e0eec11f84cf00b63b042c781d8875f11bc76d861a87230c8468543638b1240721b0c2eb038e08e21a3c25704b602bc80842539cae0a52124c2fd1c5107f62a585ad0c4507de1ea83ba83db01f4798415580b20fdc80f41198a761852084c65d031102d6029823503b502b61d78432812b00ec26d8f90811700e42598742810b0fc4144813080c311143b2404182f205ec29140338512071200ac5830c25000e0428f81006600540208003075a00cc00a8061163a2c9403d8b0b00fa2c44274805f00062c841b88d550ca21bfc59886e516720d8c278900104820fe459f406180660054592804102ee01842e68241010a2c840458b11163a0dc40fc408b810a01841b08c34810b00cc00a81190081018601980150216010200ac0b5012a000c0bc817502f600541b3806100ba0eb406a84e10766089405681b70062094c042820301161d82056c09502f605d4030805d01aa089400183b309c200541b38177015a173412081fd03ee0d1a056c06100ba025400184e1002a0d9c1d9817b02ea035411283ad05e205e41738255011602b435487690ed600c2056c01506ce000c04a806100ba0ecc084408b815a07dc04540618136005600a805d00da0b9c03c82f100ea09540f6806100061b5c0aa80991175055624c83a702aa0dcc1c48c8283db026445b4061802a017400181ed00c1005604a8003085a10c41d684e107660054124807900ea01dc2058407021212642758540821305ec0ba80d5044a07dc1c84015800602541d983ad02120054129c00302f605d406a822509c212641298bfb18d607de25f81f6802b000c1d680148213000c1d6810903da30d2084c003012a0eb40bd817501aa14e42888d7502f2042401884050bd63a8a202c175085a0b9c2138177080904260ba842d05ce109c0bb8405000605ec0ba80d50a7214442e883b309c205e421682e7084e0bb421881770bda17ac1fe829508120aec0a881671f02173412081091056138c5e48bc5177a2f7c5e78bc106d63572271c4e305420aa462a44e39832308460a8c1118622e641b88d56810b10b40428361078513860ba817b046a03521c8cc5d182a3c3c5bf425382ea05ec06a822502f210b4213843102ee0e440188253096207dc7ad815709b63e3c3888789011617346d98e4b0785094e216817718ba2fac26d84b309fa1e2438880ad1b66173460a825307850e460bb81b71f02173412081fd096607dc1a3cc5d03f230520fec42d084e10c47ad8be503f301cc33841f7808e1472084cc1d02ae32c46208bcd18fe32bc2728f3c815b318c07f8b7e8117055c07f8b768107011c25f8efe80c310b403a83ca8067000c019871f074e199a019c00300c207e4041811900ba01b402f808b0cbe1b2c019807d18323de41df8c8e806710b404184270862000c056803300c20e9c62e811916ae07e4036805d00be022c3308ebb1a623d6c33286b90cbe1b2c2608391191e3de460c84ef04023fe4084851305020a742e882cd187904661d6800280c310b41e18083000602b40fe834702322fbc0fb8c7f020e138402f8060868f020c63f810703fa000c60c806503ee00ec1a38c3c89c300e427041fd810607f463f439180ba169c0f641fd80ba017c036808316ae00d47af40838006020c01a81f9072201b45ad81fd011d0e460018083007200ec1c883b317d50e4600180ad0066020c01d817502f608d408c80d507663054787810b16fd07e61d383ad03f1020e0018673075a020c61a41198402) (ReplayFast.packedGroup 6 0xbda47dc9011212106447d4ecf80f601d40b8464784920bf43234ac988aa0c2c0844abd957a2b2420a8ac085570c1c1554ecd86262daa089c10102252af620c841715793b2622a830b20b53b1614b8559148b2ffc5224b4588ea398410c83211689008e011801702a13b0e06583d71d9107f60fe8d529b4f049417b41bd837a3a946d38eb9863e0cca73ac4d10b291bf622486fc81bb00ec06e42b19b9a0ac2346c08d0d1a3bfa33cce750cf212a26abc5070be50ace22483fe82530acc0944b5d96ba359a014c029004603ca2afce770abe10ca33cc679005a03ca13fc27f05ed30a629b85810c2104a60948ab495fb073404e8206956b158413f424d888e0ff20adc15b049927562c48fe6919b05a40bf46738892033433946ad862a23320deca2515fa275461483611aae06f2145c057046d06f661489d51d72264c1b08a99156a0be4657826d0d8a1ab41b08a9905f222dc10c80d3101a08dc09681bd051531560ba806093ab3ae46148993064207941958c550e9627526abcd5715313b06755859a9d7325a461449d583222752759c2fd0c153aae2d483e708113a9e1f4812b05de10ca751c21505fe0b825fbc48f099a2fda614cc2915a53a2e0a0880c9d03080c2f94b4b8642079418b84570cc62d2c15d4d8d9d1214846c646c784da0c1c65786c7055539a60e48e688c2715dc3094e7b818608f273ac02b004a03ca2d1c6f70b4516fe23284a90b7e152c3144e738b823daa734c0d1046d397631983328ac7158c1f4827e9caf0b0c6574c938a76324c6d64bef8b422fba725c27b057538ee0f283210e95377621083c889f73af427d4dd38bfe09f417b4dd19cc211d45a24d8585f236126e4cb57047936ce0e4809d042136be0da81b70411369e4b48ad2802b111c00a423f8392034411f4d8d891e154a6c2c30d1ae70b241974d6580a20542307c44b0c1d3586028804902e1355e1618ab48c1f14d42c0860e96db0c8c5b64d5388961854309852f0a6a3e7a698c4ed057d092e0f2839104b20bac1254d0b8a1e083a672c32103ca339434387530ce240cc2cf853f207d339618b84570d02061c06b815319c333841c84a17830a054c81a86630c3e285a670c2eb0cc5093613c8662816309340584cdd8c663a9265fc4cd197d07be0f7825499af131c0ec4cd38aa2409a667c16f0745332e18c8332997f01340ec4cbb8b6e05942074caf860e0cba5a2c317168932a602d8ecc993b130c2ca4c9786360cca649c23b0472014c6ee4c8f867e0cf41fe4c8b80a601441494bef97de1b0a40ac547102913f660c84fc990f05f46014c838c5e3a925a8c1cd16a131d622b8317030d31be2c784470c2d31ae18b85a698cf05bc6314681862e1a02631cc21009a0a4a5bac45f16e9315645b8ad2989714fc06b8258987b0f841a7c34f1d4d30d6264853c86c330a41b0424b8c3e092a618c21f016530b60dc81b704ad30a60d08992984b1184314414d909605346014c2185262ffc0eb4c1d8c023e8a125c24b057530662a4854f095130561f08445069e0ff2109c475177a17e418781731cc211d434082a701ae19fc109825a854f0c4422b8671054e061a46ac5ff11a9304612d825509e63ec2111c4451d8502c6058822294d711345354c0d87d210ca604c5891e652fee2c4844917f5300e5ff900305252d1e22b83171cc211d45a34bff8526134414b4bfb829a39925fbc209042201e47564bf581b60f725f7c4750ce12fae2e680171e812f96139870c97af10bc21283fe973313ac5cc4bc18a8a2f025e9c07500f209520b0c16120592f3671d833296f307445bc4bc98c5e0cca5e0c54b20c92d2e2cf815316952ef629f903297630f9c2d4857b0ac92eb62f6863886c30d845694b49862e115c5a49032974f15446de84f511ad2e8e218842d08151d2e18b874a973f09cc15c4b9989da18a25caceef0b9a08ea1fcc3f9081d2e4622f83c296bb2d746a14b8f89da171a5c6c075015200640794b89809208da5c3c07b1ddd1d2e10c82551d0e035c29f874b0d012e1612d825509e601e47d84b8182de0a4a5bfc211041201e4798436186560d823a5c74b20652dee1f68dfe96f3033411b484b8892212a5bbc44d07752dd66ed840a83eb40ec0fa8b1180fe103a0f8c273162219f42ff81f096e73c7c2ba4b6f85fa18225b6c5c10c510d861b088b696d3167c1ee48538b3e19c21b0c3610a76214a5b2c153081d07c6139867d064218040f84b618b122d7e0a3829a96bb03dc6884b5b8c563a925abc3bd0ff63f825a9c2210a492bee6de88d709ea095a1b0c36115f516ae2c785aa96a3050c149436186c222da5a7c50f0be91d563fe875489fb0b8c17584fc969719c45a4c74b030d2d1e3388d85030d23c60dd88e886c30bf44788993027e28940e3836103220a4c4ea8273156a2c361868b0c968b40cc7598680831f057c0c748f195fa2cc407a81ab12d215444784b31827e2032596c601043a0bda588c1d30b0e0a52466c45711992c3639f87491613169c3fe4b0780ea02a21b0c1c706c12036069880c8c0f05bc14d40ed8ace405a074c0ed01d10d86149829b06c2159c2938606960b071c10445b18b621382555c31303112a060778fb694f705e413a8e7094ef07440a1829a94d7052482e4a5f869e41a2522c593052d28f609c8149006128ae23283c2942f)) (q (ReplayFast.packedGroup 6 0x78c0448d0900120ea42768d251a1a33e459f8b4306ce17441038f19074e3f8469983a5045a0014682816919fe373c732828708520f8c2af800f053a3b842e7400f9de23aba002c07309120a8434c869d0cda3d340ac8005001e02e2004c3a906ce080c6ea8a031a1e00cc02c8faf074e0fac04280391fe21a3c349866f058200241bc80671eda351a004c0391a8a04041148008810b0a1425e8cf91a6600f60e182290d1e1a4438e872b0aea122c29640338dd2085c1378cff19f200f401983b10d2202147ae426f80721d9c7f842179a5e38e46c18d4700ce2dea042c3070d221cac33b868b097a07742cf8767167a2d0467f8cf9065a0fc404282290aea003c08f826f091634141578ea90d62090410b82e08ecf1a4c16086910cee1d6c6c08d45010a040400587669a1f394469a83791c8134261b381e309da14525bdc1010ecd044e6f78d45022638fa512ca2516f638e41ba8e4496f70de41c58e30944b34bc69583711a49280e6848ddf06f2372a138c2711c62386c1be8e388dd30a0c1428d868da739046f78f0d1b391a9e70d83851c71195601c83b087a30f44697836f1c4d0f461b583791a3509c61388e2706d23912138c37116f502260f184ed01120d9c28a808904e217ac70383d11a220de470143d1840a080c7018db91bca0dc403984e91c0a0e9c1d48e0b1a86070c34586cb00d63de46b383bf1c1902262f580891a220f440b68d9287a317ac13880891a22380c0f18e070bd2383c1ca865509da174428a82031bca13a46b140898bd60f446c980630d4e350c01a86d302020222369c5eb07a2364c70180631ee11a9e2f583d11b26380c0318f730bd609c41d481071c0919561f583f11f5e01646bd43d18bd6380c2f580670caa0f446f2465584e217a42f58e0f1b86143c1008db9097a00e472a8d4307520ecc7028e0b020e08ac47f80cb14a10f462f58fe300ce0f42138c5e90bd6383c70385d11bfe280c72382711a223a5436b43d182d23f046bd42719c8e17a42f58e0f1bfe12ec7038a031a1e38141388d43068a1b4c374810507a109c62f58e470bd237fc703804904e2382c70786a71b72011c7b086d90caa12ec0e28e0f0d4e28946dc46a7840a03f2138c5eb1c8e17a47078dff0976381c50185d1068a1b4c36a871d0e561a9c296848b0aea0a041388db9040a335a138c5eb0bd2381c5018dff1c8e09c4353c22504561a9c6dc4d0f83c613b41cb85151c8e17ac2f48e07140637fc1028db904e208ac1148e0b075a350a5bdce1f06d638c2308c575090e3bca303ce011bf60e1468741e38a1a142c50a85eb0bd2131c26281e30c22181c7138d1b06f2386a308cb7b0bd2131c0f1829b0bd6184474c8d2f06de38e274cc5e9098e181c0f14611870a0fb43084b7b83c614342638b611439280e5bd8e0e83c714340f18a029c8f17ac72341e38a1614340f18a148eab1d5481541e383c617ac2628e99050a391e7038e471bfd3a6626284c71b8337046ef41e38a1a078c5068e99058628242db8a209d3317ac2f48e0e9c8f0dac7014deb9bde0dac6f544a186de36fa21ec43d07fa10a423e402180421282512c28902de35ea308c16f1a690d0e22283fc82af055c72482851c09078e2f584050bd617a428584c7098a1434308832b0956174450a8a251c8e389c74c8a1d0686377c7288e070ae2078a74cca15144a391c71383eb1bbe3944703834d808e3fc474c834c9c8f105450e8e471441078e0f18ff08c2314342f484c10bd618445144e47888a391a6e0cdcb06d637027c7c43d1cc93e3617e8541075e1c0c3858e630cb62dbc2ea832e89fb09dc27e4f8b8b0a185a0fec62b03f93dfe31b80149457152c51545258a5e14922c5c5350b16185a6b9c2f91ae50c5618a83ae8b57051c2d54f358892410204ac06701291d6e01c875a9863179c79a479384421e4a019c043006530b60758c3096a715245a946af85e21abc00146a5889e1a921a3cc2d068d3df622b90569ba705e46e942478612091a7afc4531ebe11ba1bfc9a51c86345c1bf8d2c9eef0a544cfcffb052525be4b79063133d3dd618186089edf10e43d749af88a611544d7411d826a047202ac4c500a93b3606d8ecc9ed7114c22a88b49557036c55545179e32145a7b2c45f08153c4e21483ca8043008400b80d49a6f3c4c2384cfb831203fc2384cf799ee33ec0808d369e9f269468b8f4f1a5933de07c80fb19ed3d7e80c87009eb3114c8154f53836a3d4a7abc44f0c2d3d5618687349c4310ac1e149fd862e27f202ac0551f5d26964d28e2106de38ca7a9c1b904713d464d28d171e9f0db468f49a586f60e1c70949a193422692435c439086e21aa4d0c9a1114104761f4811c8f5b1e7c20c87ac9e7b08ac0ab4b9f82ca2e7a79bc4c3098e0a52799c439086e2b2a568c5a115a13cc68328616875f114c1d74f2991e20a5c14a81b514793c9622683b485330b8c14c4f19836a3c620c2c4550cba0612063c0c700611bc626686f0823b09d408e4f1f8032005c0794989887210dc4c44f19836e081a721ce2d1c860dec6934f1785f60bf44aa4f13828a061a788c45520b2061a786c2a107613c2e0268b069e07074c2618252958b2b4420b8ac49dff04d40a18a809dfb133414d415f82be102a77dc07b00fa2e7a4d0c26513413bb621c8b6e920305d4474ce7f11d2) (ReplayFast.packedGroup 6 0xb3434f86e3056a311a256c0b9041e02e458b8c3f06de304c26984eb0959134e60981f9095b355462741f98c0217f42a9824103f1120e05c907a869b0e1c7b142a986f60e1c630422f99720dec593411185de0ba415c80b9085610bc0da820f098e08bc1a684d509d6104c1548b3b18ae30cc5f08c990222331a154cd0105d20bbc15c82a90906121617982e904ae306c64882a30959120e17982e904ae120c5df82a51561120e04882a30d3e1b8c04384ad17b10aa617982e904ae0bbc15c8c131786313c15484ac87a331f41b78b42869b06d417782e9057202e410784c7045e18042ff822509520bbc17482b9069a2c5c6098c47187e0f4461d434d885610bc209834d177e30cc1528828869b0cb4215842f0826120c1a68be089070a8441443d180763522196c32d164e32141b78c68865b0cb458d837918c10cb61b58385163d08be30085ff085617f427685cf20da12a205cc1ff01720cb40b6848505de0ba415c82f30bfe10ac2fe842f045e102c1d285c90b9e1744278825709ba0f4460d8bcb19220a8424143d186ee0dcc611821707a2134a26ecc4706ee30fa166cc13189e0b347bc44d380e612247bc8bd8890b05b419680b903fe0814215842f082608bc17782e905720d9c1d28485190a3f8461f8c1b1796121c1508dd915662e941fd85f0895b0914536448b98b2176467a44878bae178c62b448586ee0dcc6118c47198e085c03985d901220f462568718874b0e941b6837718d10e96642838318c10cb60b6820503fe309c6248bd5191213a40b78dd9175d02e610281ff065a02e43658c49184e0e940b68bd4874b1224644432d81723c1436581ff05d20bbc0b682b9065a13741d28ef31fb230fa1d2c5ff085617f42178bc3069a2f845e5840b00e6173c7bc84f117b10d366ae8bca865b07fc0b680b91e0a2efc1178fd918350b3661f807318250abe60f80731901044e2ec85d7188d02e638881ff040a02e46248c271912357410281ff0e2202e46138c8903f2081466c81ff184e18042fe8241048a044c66842258c0217fc0da833d09a612a20f0c5030bc6176466340b985e60ba40f08225045e02e41208255055e306c60b84b10e860efc60f42af83f23d0c63040b9817230fc6098c3b09621d0c62183bf1e1e2df2117c4db09ba306a05cc6010bfa02e4089c4f10aa502e608980b918f6356c66340b98bb20a8c05c84b11e5a3182089cc1b182e30cc2ec8112844b18042ff81b5067a134c25484f1044a304c61985d90a0508961128ae3045d09be64683a7190108be62b85d70a0508966428073188e1d3466341e183c230fc6488ed50bc632120f0c1e1189e2b8c66041e19daa35540f04217997a0e9c65141e19826178c611418d991231b41b78b2a831712c42578c7682af01e402681ff0151044e258836d1e8902ee27584f3041502e626e84fe810f01c41b24085861a10e47c6406b882e10dc2a04065858e32ba01ec22b0d19003e6b18487083615d439486ee800b17ac6848005001e00f41018deb1be500f62f5800500670f443538d24801f17442f585e90112342400280331c56386c1e882051b820a140b6800f05423662019c5eb0bd202246848005006600f41c2836b1a4a390410284bb07da0d346e0403d9c4e3944722803d07a238e201ec2051bbe011c7f8868b0d9638e4274807300d63de41374033879a09c2002cd090bd600140198065007a37ca032c06506e228941018dee80cb37c401ec203144900ce0028d0906ce02240f185e90bd6289402782051f5e00f40ab8e4907d61744019816d1b4500f62f58005144a342410280890bd200f47288e391bbe0a1425e80650d161b2c244816d1b4901960e08f830456351c1d98e4c807b00142f58a2503c6342410280890bd217441b883671b96390414284bd007a1a2c3658a25009e3ebc1f586910e5615d42438ef302da367201ec1c11f0608ac6a283b31c7900ce15082cd0d6a00cc365848480671adc35a87290d961842004c059009e05c2002c3a91a1202240f185e90bd617440048033040a0e9c0028d4d1a8a34fc6a58d41050a12f411581c10d161b2c244816d1a7500160f183670066013c7d783eb074e342410285d10bd617a40448009000a37e46d88df7050a12f401e400580660e9c6848205011217ac002803f00c900160f183670066013c7d783a71a1217442f585e90112002404280871c82396c117800502da36a2043c3eb0ba20a147f886910d721cac347866f0d161b2c043816d0da5021e16880730dbe098c05d4085874e342410280890bd601966e58de3045a00140b68d8e806717442f585e903c602246848009075200cc0428065017200d4043869f05823db2043c0330bd60ea405c85d10bd2078c0448d090012044c01a808500ca343c1b38faf1fc201645018217050a12f47f883b10d221a4c150872b0582021c07a80f7031609040f086df090e063471c418b844a0de4369818b1ad508966d28d710317062c78f4113806617ac1d480b9006a17442f481e301123424004808500ca343c1f583570202021c33086650cda3aec39486b91fe2280c7bc80bb0502076c112872f02260de4137cd71077e393a089c113077e35aa05dc0bb03c211fc2438574842f360c1bc8d8081770b4412f80ba8173351c1bc8d44810b37cc1bc8dee806717ac2f48d0f0ba2))))) (q (q (q (ReplayFast.packedGroup 6 0x5b45ea8d6308fe339a08bce91022d09a60b78bae82370fb4749864e808b015c005826906da046c6348c470bbe331c26d8dab0e261c4474e86cb1e0a01141cb8bab164e0aa46118dc31b162f42154cee305510e5e26d870e86f73c1430085ff0fca12a427a8e6d182d0db61348cc7198613440f085e719910d3650c8a110ae227fa1a4cc490b3e10ac17482ef085e2f5420982bd059b0a9450342cb85763c02154c16b17a109a6215859f045f10bc204800b1441046e65c80778236131c005842b085e08bc2cf840904d2078403b8cc3188e17545114077823608bc03b8269085610bc2cf840900160ad436e8e9d05520b2c36b8c3a8597002c117842b023610bc2cf840904d2131c0f08c530553176c5114269898e18042ff81b50a0a12a4215842f0b3e33b2117c11b098e002c30085ff036a08bc28282438fda12a2117c057045e17fc21585fd085e31ec2768e5f0222305a117c4c700163f442178425098e07841fe800b198e33c40fcc3ed1439078600585ff0bf640245eb85928237002c02b8a1480ef078408d800b03c20e5c785807683c30f4c263805700160bcc1748db71baa2ccc58980fd84ae02e612289f280ef10ac00584c71b6e0f2a02bc07706ce015c7f0832c80c7002c21283b701fa0ed202bc0b900c6002c02b814719ad076e0ed8b1f19020e2c64240b980c60d9c00580b90a31076e0ed8b2306e22c9a0edc37506f2328a05cc077001602e4654832c81731094217852280c7018c03b8093965632241bc822e80c701dc01bc03706f6018a01bc037163d02361548b1f06da2c6a03bc00b009a01dc66b8ca9011a0e94644408d801601dc654804d19ae02341d28c6c811b0db40484077811a01d421580270c0217fc0da809300ee322426381e1095101de0468077179601e460d800b05d20bbc26e82a105722822049c08d01260a04174807500ee01e400582f305de02e41bb84dd0572308c5e8848905421a7445c86b904aa0b2c13189f08173023403a842b00ee01e400580b903b6078627583ca83b70ba417982551716309c1218bd5184e0ba41778481189102e604680270c0217fc0da82250952131c636809186d632e2046c00b009a0d9c054811b06ce002c02680a9084a10bc04686bd19523f840658363077614642938091016a32041bb8ca6816b0e241b88c888123321465c8373042d02360468091190a0da4651409186fa0dac640408d98c231941b88c68806b0a8c505400b801600d4048820101722c7c6448063871e3212005c035012208040468c3f1912002c03184d103c23252031c00b03f202441008035191202d4640808d00c6140464840638c0217fc78d878907b6215a005c035012202341008c89187e07e405c85ff0bf609a4005877503b6140c38987171d3a0b04166806307d62f2c2cd8169192a0fcc5d241db8bfe17ec2e885df1cea3252005c035011a02440808b5900a603ec5c180f503f2080464484b10076076c7a0828102fa2e941a486d50db219dc334812f00160d32134c035011a02440fc8201191212c461f803b09a232542ef8e8d0a05018e031834c83f307e401a8c6083f302d404680350122080411284f5187e32246408c990bb2140c38b82c1200a0ea45ac40b5811a00d40488201187e322408381f918c2089427a8c990bb202d20fcc091006a0804644808d020e12c401d8269069107862ef80b58e5a140a046c03501722c7a01ac091040202e401a8b2b162e136c0468b270bc6140c3888f051e0d02360488201017200d4595803786ee2c9a01ac091040200dc0fc8091040200dc03380b503c21b94334808d006a2d8c04781070752329a0f0c0b5044a13547dd40b580ce00dc048820118da00ec7cc403781220dec01b822509ea02d426981e0816b024401b822509ea0dec26d806718ae044c2bc4037812a120c63b837b09b6019c79086e50dc619a438b808d200a3b7401b8b5518e22e8414880b4890b17fc2fe84f5056e173a241c37b09b6019c04a8649187501161b68044870f31dc2ee8c68859b12c41c38fa883f30de465c40918172024410741118bfe17f42e3829d1e59024604882cd08560ba4177842f0222141c276850909d60aec0fc840905d2120c1998ae5155217f41638ac315a233d2241c5fb06cb17f431c81a90c750d065448a9d151a0b1456041f985de0ba415d842b085e07e464c8409090907e61bc8375199217ec2fe863908f6328a088c1b5098e02441668111017218042ff8225095207e4630803b065a17fc2fe834106ca17ac64f434198363264793869f05821d7a0fcc42b085e0d041b7848303f213a42878409109d13a66ae85fd09d214b444785db184514b6215842f0b42102443b44e985de0ba415d842b085e102441441f9986607e46aa8cea89070d041b78425085e120c2f585e90a1e0ff44248cc907da33ca241c5ff0bfa0d962e281650b8d0d062ff85fd182e13a41a08c7b06ca171c14e832d1d5e2fcc7dd43658bd631f21a0cc171e4e1a7c37182b518d1024624182cd01722cac58f8091044a0d0458d4091962613a403984ed1676024434f86e306c90d061a08b1f162614b459d832d09d201cc2ff85fd0a8235e42e345418bd62d0a296cb1f16260a8c79683410659134e1bd80671a0d12b62f185df19850b3661f84ad1876089405c8b170906312427684eb18ae) (q (ReplayFast.packedGroup 6 0x1174316847c868b0cf415782cf87b20e62157c02f10ad092e2cd85f4844b1164205420186361d12043c31b1d0d00be017833f02da015e7b2887280770c8c125402f86ce127424a833d055e0e1c28a8225067a0abc1c38367093a125428885d107de0df47fa85eb005e186401d820100ae021c1428e3506de388a043c225055e0cf42508dc480af0e5c19e82af070e125424e83670a2217441f7837d1fea17ac01786190076015c1e682250c6618ac1008087104604fc3d54087867a100c0b8829b02a6107438087031cc2398c1678087103611cc3cd81910f650b3e41a84730f4206443df40878db6211c3d7847303221f4201dc225055e0cf40438e371c6a37b42ab8f270546139c01d408786de38947118de909ca155c79382a30077168c34e402f867a0abc1c3849d06ce0df47fa8345067a0abc1c38495093a0d9c288837d0bd63fd41f785d1044a1c7c1b4832d004e007c017863f0c0600ec167836f1c6e38d42ab80871b8a3ba46f682a310590b3e112833d055e0e1c38f832d004e007c7128e230aae021c6df8ee90de637a2043c0391fe212f414286910e5615ca01dc33d055e0e1c24a849d06ce14441be85eb1fea0fbc2e882250e3e0cb414e803b1c46021c32a8dbe810f0cf47118495093a14442e88027003e3ba415f83f3050e05a46be403b853a0cf41578387092a12741b3851106fa17ac7fa83ef0ba2089438f832d004e007c01d836f1c6e38d41d88dc51dd20afc6f6871b02d235fa017c33d055e0e1c24a849d06ce14441be85eb1fea0fbc2e88225065600bc14e82cf0d6e1ad475d86cb010e00ec1b78e371c6a3c9c7f88ded04023712043c33d1c26388c7578de9040236fc01c8ff0805f125419e82af070e12741b3851106fa0cac2f583ef0ba208940178027003e06640d0836d02ce0fc40b8815105020b4435a8f050842384c71284e5010d1086157822506de38dc152879c87e7389439e8de887e30894157833d1b360dbc6cb43ef844a0abc19e8e0106de37f21cbc4a706d2125424e84a310f5089619e82af070e0da41b3849d092a0de41c285110a2a17443038033000a3fd470c8e17044a155c1c28379067a10543798de7040236ec01c84bd1fe20a145b94387934a0de41c783851c290df619e803286970dac1bb8d18849b160c126405780ae0d2a157c367093a0cf41c382af1ea20df469642af867a0e1c24e8367055e0dac1c1837d1a41093619e833f04990e1e4398387067a3d446968495093a0d9c288833f08be0e5a1c3c873092a12741b382af06d60e0c69085111a460cf419f838707fa10841cbc00508110e1e15783ed10cd0df67fa803286db0cfc7a342af867a345c1b383690066125424e8d1306ee346428880051fea0abc20a887310ce103c0b48402855f0cfc157410f88ca043a1b4c33d065a0db402b837d06d60de458c836887030e0c690437d86da015c19e832d06fa2c741b4437d86da015c19e832d0e3e0da21b6c33d065a0df41a58369867e0db21a5c33d0696345c68f83691a4d0d2e19e834b067a38741b78e2c86fb0cf438f8b2486f711541878d3686db11e423b843280af015c19e835b1a260dc468a435b86fa0dac68e434b87020dd47094057870a015a087c33f021d0aa619f82a8868b111464742bb867a143c053839e855f3d1c43742a98f8a043c3ea422f87a6215a112c4a3093a1254253887a83c3105c43b4063814e144a02bc33d07160de4708403d897200f201ac0470695002e217842b0016015c01a822503c208bc1548c4300c6329c15784f508122882157cc1f19020abc6ae835b196613c46564063845e018c01a42a983c208bc6518035044a310c2ed85e3196613b465342678b661022121cc590bc6336a117c00b006a1af417983a9074e08ea0fccfd91785044e0898487198d07861e68e21006a0894278842b045d062e2ab8f971e5615d2031c0630449011620585c8806b062c0228c89008a002c17482ef187e32140f081f909da13bc2828c9918360aec2ed803483f3131c00586010bfe06d412141e1898e015c00586010bfe06d40f087e50951078661f82e905de13b42778c990596306a0c5c04518c2011402b800b084a10bc61f8c850bc6140c3898e9d0d422e948048c9507fa07e203bc5dd0bc6314a038c16f1749018e2758e20808b018c02b80450552136c0c581e10ba201c477a87111e0a136c7834071831613442ff800b20120aa426d80570c0210ac21781b5174230ec03b840b178e01c47ec87330fce1b8460b84a91e9a13d47bd82a518f501de0c584d1008a002c80481b500ae01dc5d0816d073e2c6c0338fc10cbe3c141bd82b518f5062e15484db008a01dc02b818b04ce0e1c63b84ff0e223c147ec8bc7068a0fc45d0816b1f762c6a1a2cc77085e10941fe805700160bbc508839f02d62e841b68c3a84cf0aa4022809509b6015c1a283ed07de314c59b8bb50bc605ac77a8bdd04ce1c421a2c2a903160114217842507fa136c03b8057001628441cf839702d60d146298eb117690d1639287131d3a0d121cbc42b085e0fca154c04500ee015c005842b084a10bc63682a907fa33541f68a11073e0e5c0b583f38816286a1cbcc4919aa0bbc5d7836d852e0a1c50042a980ee31b40228057001640240f08bd7175e0fbc50882a9073d078626881e0855317446368baf07de) (ReplayFast.packedGroup 6 0x27fc046803d80162ff40eb89e1045608a410b403980162ff459582111892322404980670fc603f408b8c6d01ba2ebc01c8cd902d20d2201cc01f00162ff401c86010bfe13d425484c9007a333207ecc4905e60ba4613810f19b2179c08884f101fa334208bc01f036e002c5fe8c490c0217fc2fd82ef1ff6133c1498baf095216542cd828309ea17441f58cd9022e32e210bcb6307663332101c00b17f208ac10b83a4816b078411580b5197907be0058b0f04562cba0f0c481195506be00581e1035e30020f0c22b04522d9a0ebc00b05e608dc1d98476838712dc023822b0fb106be1168b4c8173278c0d7822b017230aa0d7c42f084a0ff40058be7090e091453a415f801630141158cde8117075c66d81af0386057c5a1800b181e022c64f41d7835e070c62c800b181e057c5a182ef1992075c0f08cf3052a17bc1428a9306f2327a0f0c01f02be2d0c664800b181e00e430085ff0986078425484ef193e352461b41e183ae33d40af8b4318b233240d781c30016303c0db8c3705461cf44128283070a2ee47fd8c7c83af007c0d78c590016303c30085ff05de13b40c681e30bd200142548cf3052a0a1440e41c398b217440e1818d19ea176c66441c3848633220d7cc9f003e06bc0db815f18b2002c607860105e617fc17781c319b613bc25484c3098a130479b8cf307a233a411c8285045628ca0e1c1af0016303c0af8b430bfe10ac17485fd05de10bc0e182bd0116174472f41c38016303c0af8b43035e0adc245808a835f0a740058c0f02be2d0c61b8c9f1d5e1a7c160875b199106362ff85fd171d057e0af8c37003e06dc664800b181e316417483330c020bcc2ff842b0bfa10bc64f818d035e070c20484f51b86397c15b84a9040617442fa84c9099e336c674823918fa08ac25f8a43058629220e1ccc9193e06340d78c59090a33d42ed8ae51d02284a0d7cc590016303c21582ef085e102c0b78bb905260a0c548418d803e06dc30085ff06ee0dac66d8c7d09de1314254415f999231640b68be3193e122439986991d76002c607837106d632d463e83a9074e2dc40e18ce8821f0ba4177859f0595031e00f823b047202bc75a40bd803e0c8410c82730cfa29ec0bd86af191600c477d81ee80c70c7c612405783c61452017c01f017a031a016c01f099a31ca013c01f0082017200fc15f0f9200b4157887f003e057c183830b08aa075c013841d0e02398402b402d855e21fc00f810f02be0cf401687cd082e1f143df86fd0f2100b6157887f003e043c01681e105661e8a016c2af10fe115400f810f060e0cfc230840b02a611cc7308701005e06340d78063079a11c47b785ab005906be157887f003e043c3d6418d803e1184157887f067a1bf41f8886b094211c2017c2af10fe0c1c19f801f08c2102c0a984730d0a1acc204859f035e17f416d83070f361a8c3ce401f855e21fc19e801f031a21cc117802f10b2105c42486fd0f5908be439836d049a22241ee80d7045d09360c6815f005e1eea117c889055e21fc183815f08f240ac3a986c1045e10741e683c6831b007c1e98062803f12f4157887f094e10dc00f818d005a1df4251880307a6119a00fc01f067a0cfc79a824c894f129c38082af10fe057c23c84b8897b129c380802f055e21fc0af84790f3e0acc4248437097311c42508872894f0c1c157887f111211d47ac859f1cc2129c2398153081e21ca253c15f0f91128e1328306849b09343d7415f82be21ca0c6c02d07be0632250c22f079a2e4224ec3191fc90d161a28d90892b18bc6eb448780162fe45f683ed180d120e32b860a8903002c79e447f879a14fc7aa446386221cd20c6c33d08c5042e085805c811b02340c641e183c2218a154c31f179108be154802f045d11e622984550fa911de00582f304710aa6154802f00c6215a233c33d089a034c1db4063867a018a154c53f09461274087855308ce22243e490330ea61a1c18b82af10fe0aa402bc33f030e054c02b446788ce03c41e24463889a118a031c39b093a125419e80630731043e0878872804f0f34013402d886e1e82013c465004e00b478483c288d71b2419741af88c20cfc0b281ae828b051423642db82ea113473b42b382820aca0afc33f02bd0a36164856d05fa1be4146874905b61ff2231c0c9076d1086139842088a339bc83f4443889a03240bf42b3867a0cfc15944218b0a0a5a1f9c6410379057e231815e87e317ec0ba844f1ced0fbe18683ae8763054c1cbc59f081d007e00f8307908206843d542bb9cc61b6a00fc01f005e213c15d87e68553114422984550551075e0cf87aa803f00bc65d801f104e0aec3f0401f821e00bc0eb801f07dd075e157802f10a20aec3f4401f805e007c0eb82c3103e0aec3ef41d788a60bf41d8401f88a610e408782fd0656180c157839716de159c00f8caf0d8611d4815859f0c7e17ba00fc43905fa0e5c305852716de159c2298307005e0cf400f82bb0f3e06443dd85a70e0211c41e68f24803f125400f8795027e414440681d6872f043c017873f072e0fbe42f82bb0fe50e5e23a8453072d0ec665786c308ea0e5e815836d8b3e0db21bec5890b690dbe2cf8f58868b3b6c23541d9840a0762157c2af07b2116c1a2847d08861eaa1a2c2af07b2127419e839b068a12540d180630bd60db43d143698882))) (q (q (ReplayFast.packedGroup 6 0x7c10d4043803e3c6a01fc01f1dbd00f600f84a88063007c0184039809a076201bc43908a6120a01ac0511f25000600f803f006a00f401b81b7007213e400586010bfe10ac212842f008e00047ad84db00860a0402284f509521c1c25580911e8a1c447828fd91f762eec0b58b0e808b10bc005842b084a3d6c2ff85fb08122b942f884cf0b360fac6ac841a808700dc217800b085600e40238035007a13e417780430b3e10245728a91133e17c2021c01f006e0004217800b085610947ad8039008e00f40db86010bfe302c27a84a909560d72000c01f006e00d401e81b7001618042ff842b05de10bc00084cf1ff612a414984f508122a4401c84b3006e011c01e803500023fec1ae8c3f05062e92000c01f007200dc0238035007a06dc27c86010bfe10ac2178001099612a427a84090be22b92000c039096600dc023803d008631346468ce309b63d1414287130e223aec78281c500023c82021c039096600dc023803f007a0114021809109b63d1438887171e0a0b047ec806702d22f0a033c2850eb62f740b58b36808b002c1778295007a08ac23b8a32807f00d401e80370072002c2158425085e2fe462384b3190a011c7a287131d763bdc5d58ffb1986019c7f881c1007e101c1d9806e806b00f401b8039008a31a40058bf9096617fc2fd8c85008e12fc7a2828100ce1c4c74e8ebb006a020c1f5859b099201be1158cbc808b00f401b8039011601bc2598047008a30ec63084db1e8a1c4c38887171d763c141608ef71fb21d6c5d08bc702d62c6a022c047008a30fc26d84b3012a3d143768b170e222e740b58f0503f1011e2ff842b0bfa10bc2e88e5f0225011625985ff085617f421785e3024601140388095192a01cc02384b30bfe17ec74e8ebb006a020c0e283eb0502166c264822b191901c62598b1f1e8a1c4c74e86e6808b011403840738e26202464c85e71cbd01c638a8070808b1c5409185e3096617fc21285fb085e12fc7a282810e263a7401a83eb02de2ed4039859b09920112037c00b085610942178bed1eb6136c0058be90bc602543768b0f02de2e5a022cbb3176e13640e1403d80720e9401c8037007a159c022800b095e01bc5fc8067190a136c27d8c8506e6002c5fc8203038101be01e856700160bbc14a837707122fc40378c81074e32340058bf103ae08ac51c403d89ba00f41bb838900f201dc13783a480f30ddc00f86010bfe0e9464a8c91099e3c6a03bc03d0bc60ddc00584d7074a32545f88ffb174a3b5c75e8ef6807b330c1d2801f00162fe425981b70c0217fc2678ffb09522eac26a84f51dee044c27d4037807200f401b803909f2002c01e820d142901162568077188d00f601c84f90116002c1048079142a0ba4177816d0572002c27c8209085610bc046804508160bbc02782e9057217fc21285fd085e173c247803c811b13e4089808d0be2289a046c42f085610340eb84f9001618042fd8c3513ce06bc1d481e1016a371a03cc2e905de022c01c816d0572002c27c820900f201141d2808c808b10ac2fe842f0bce0112046c42b085e1034509407985d20bbc01c816d0572002c27c8209084a17ec217829507fa01e4502834d18a630bc1508bdc80f30e9401c40738bce165c79f83fe80df019c1bb804280cf311c1428cc2808732541428c3e807b1dc47d74039807200f42fd85ff0116010c037800b0c020bcc03c8067011a13142608239085e10941fe800b0bf6024c03980ab17f2301c5f68385069901ce217842507fa17ec6298073069902ae055822b197a31c46718385024502ae4f189e1050a31dc1c28cc28127002c58b8b0f03de02dc59b408d8bfe1804033808d093e1452046c01f0bfe180403385fb095213bc04981d7011a075c2ff860100ce02ac0ed83a9035e27a2055c5ff0c02019c50a409385e636dc2fd85ff008601bc005860108560cb4049853d021a08da049c2f305d2095c005823913c602e40af4067803e3c6403340798bf60d940454073988e30ec1c28b168087007c00586010bfe0bbc14a8f370bda010c25484ef040e1462021c49f0a2d00f601c808b001617fc17485fb05de05b40b7829300f2012408a8d750572010c01e809100df17b464e403d885e10ac206800b05de0a4c0378073007a32145e88c230e76331a039cbc31826315c39d8c3e807b0ba417782b901262f2c5df8be100e600f2049c09318663e2464c4093854a2a2a037cb9d17562e6c5c98bb700de00f203cc00b0116180417984250bf617f42178237011a01e2048c00b01222fa46038287172d0246375828505122e72046c4c10a7901e61de83bb098a013c7d7847b175a1002033c50706bd010e2f5818c807b176c7b340398116002c1778c49007200f46d7820900f2019c0468293003e002c5fe8baf00860bcc177842f02da028404e8bd5025632e408f803101222d8c11b8229037e28cc4658691020a19dc653813108f6105451b4091815632e45d7800b17fa06b40578b8b00d234f463681d7076633341d4822b194e03fc465408d82de00e2033c03900162ff40468c48807b00e40058bfd189200f4636809100ce02344ff406780ce00e201ec00b18920bbc0498f770079024e0058bfd050a0a0c66a8ffb175d02460488c88811b0a0c134406780160bbc5c0403980162ff462482ef042200e414a8cd5050a) (ReplayFast.packedGroup 6 0x11840dd428985f20a2208bc5ff022d06b600581ac8263113409842a386f20d2a0ddc1651ce506360dd818c85430c64763429f8896162a148c0f112d500e62638038851f14cc3bc428985861b1a143c327174d02d619180b4850b13045fb426f89823c0a136c93f045a067c460426987ae3e04030425d88c23b6410b81f0849b11840f88624848b0c7c0fc4243879e285211ac3e11ec907e631781f9092908ce2fd8c54802b18ac00a422d886e2874116822f834224fa116c22b1d1624fa115ca0d04ca27a2114c58302823b9420183b30049074621c81d1118a10dc50f894303420504507880d04ca27b2104c31f0c6609720e8c439033e250a0dccb610d7a0df20dbc46b08dd06d631681b6835f1e9c0dc81b5033b034c11b418b858605f617e87ff0c1105de21c82fd0592114437c41398d02312c819411b882e04da089ce632071035621c846e805717f40304025889e05fa00ec01d022620f408d8784803b06ec0da8025052600ac00e831b034a1f743eb82610eb900ae0b78f18804b007418e802503421e3a012c01d06360c7c012880b102e1fbc08982610f1500960d2802b003a0c640d080d5004a1fe4130876e81ab1fd4130876c804b06942fc8173003a0c1413680d50d061ab4012876281ab00741828ea30f2d00ae00e831b03421e62012c26d02e617e475186830d5a06943ab401d804a201c0d281a1092e17ec252801d0056035429e81ae804b06e40dd82f7034a0074012802b02ea035402e411b84ca201a089c0a11e3103a60b286d08177190474f408f8b8236f2020c5bd038500d62c78652801f01043578035063629ec10c82ed191601cc199800f052e0a4c0e381b5017a1544618853f02ea10b42188177011d025e21684310811023e4a289211692054c209893c8107096c03882548083010418d80351ce239fc10c80830472074c02981108107010418d8219006a003c53d82350536132406980c301a20ecc1d6853301d201cc0418bd309d602ec1ce81491271010601a867d063639c410c8e79046e074402080ff01d6304202fc53b0c71010610c8237063600d473e84cd11aa39fc04a873900fa021a007c219006a0c6c00789cb0d5e0bda007c035063629ec10c833305020cac0288073027208e47a981d3038e0a3c14880bd05ee10c4216804100be2f4c065817d1b6e0d9c3a085d10bd610240b4800f0752046c0478b151882041c487408f811e2cd458e8b0b02262ce2047c2d10d6a1aec78282c1011e062c15a80971961062e0838c7e823731146508b25179e331408382a51171003e218842d0812046c0078c45179e0b34662400f801e33bc62882cd17b5003e00184b5001e362462e400f801e0fb463c8c39178a044e2728557054a044a007c00f03162f7a08dcb35164a2c7458c8b390976046a0bec31b043204e411c8035051e0bdc0208bd3038e05f40ce83a9073e126449c419d843204e411c831b006a0a3c17b8041084e0ed45e981d300a20e840a38fae827314e409c4149870e0dfc1ad813b8696344a09cc31b006a149c0018e711cfe0144088403586360ccc17785fb0bfe0bcc0058001052a0a4c01a8477046e132409c8593076617b41d68cce82730bbc005829306360bcc01a823702fa322c14a847709920ccc00086010bfe17ec2fe858907f604ec03980430c72067423d81390f1e1d2c3d84139807a13ac1cc403583520bbc0058293052a180417985ff0bf617f418d8333027200d412d82550086161c31c413985de002c14a82930c0217ec2fe831b066618e45d68c350b0e06bc1048931029204e43eb82f30452023412a42298c0217fc1798043011a096a104c00b0c0217fc1048daf03d200f210dc45f024d085e1108524837f0f5c1dd40f18436085c0d08aa11056098c1328a6f148e282410c8c2d037e08dc55d81c901e226fc114808d0062079c12c853f1692054c04c8080845304cc40641c1889e04cc0bf40f1843208dc0e48c2d01e20c9412d802d1ba6070210bc1a11542085c52382650437067c476421782fa2032101cb75078e054c29f8b4883fb154439c41f9807e18920f8c5bd0b7200f20f7c4551555052e227814b20b90786227853b1b5a034c3fd85ad1d2d076e29d878083b3114c21b86570db5075e2d785770366070a016c21904aa39f40168236838b086405f80eb016506fe10c8551064e17f412d80ef01d60714193821902ea06fc40641c596f203720e1c4610c450706018808d0cd506fe2fe8da71b7906de22e84410c4a00fc31341b38a96151401e41ad84660bda0c6c4ed0ac200f20b5c09f013600c200fc0af00a2007a0afc61318523a7c298803c807f13c474f8521007d0486090829f036619ec0ac4137886e11ba091c457024504c61a980cf076d048e18b8e6108ea1a0430e80d70a7e194208fce071ca60a8c6f9411785de17ec00582930b3504562ac85e70b95044e7d986ce812f0dd4807401f803e025a088c01f09f9043e00f8f28821b007c45d4105803e3cc207fc01f11e103f600f8efe81d3007c47440dd803e240205cc01f147902de00f81fc816b007c2df40ab803e354a04ac01f1831024e00f88148123007c5e0408d803e2a02045c01f01d1020e00f88e480f3007c0f84077803e16ea039c01f068d010600f804080e3007c639406f803e1a92033c01f026d011e00f9064808b)) (q (ReplayFast.packedGroup 6 0x151412641d78b6616a401e41c187ae0f220dec3e70ac906562e9860880cf1114033415987a62e42098c6430379001e00382de819f11341ef817508be086c098843301c203941f48030802b16bc2074007800e1ea2006c3e104360d3c00f8eea800f21c400382c9002a033c00681c102b210dc0d081d7106505660038015019e003422985f902b2064412282af02e60652157c7bd082a1ee2122c3cf10a905660038015019e09140c8815908a617e40b9831706960c640a9874f10a6103a122c3d3032232ec06784530bf20cec19c82910f8e0c440b986ab046507064348437082e222c43c81c1079a114c30c85f9032a0abc19b817319361f3c0cc863e8383114c2fc833b067232ec417831104661d3c0e0864c8467187429f8b90838305cc1af400d8382068400641c1819e00540e0819f0efd070618684530bf2067c0c8877b0eb210dc0b9834b0632054c3a7836f081d033e4438007059200540678884832b11c418c8702825f00940e0813d0061004e09785ad002600920a5c16305ae036e0b48024819f113c2fd817508ca02dc06d843307ce0fa406783d302962e4401f840e819f119405b80db0bf605d4227843307d209140ca819102b20c2c22a82d90192033c16b88fb02c6103c2de803f00de3c4c2d6808d0466098c21b880e85b30cd419b802502d204bc2078e1b1d2e16f4366806e85af0304067803084670cd419d83370672316c62f864d0d06062406b8f13007e2d941a5403f8c3e00fa0acc1590f79065642184171065052e22683d3043604c45c8807b006206cc057851c802b0b240a58195110a0054443419582960b24114835f20aa21e20a5c2c9000e0b5c0a5823303220652119c007059208cc0a542d785ae052e43c88750282067c20c884d0efe0d3c4068429100a09840a5881085af0b5c224814114bd0b5e16b8419111600ac44642d790b600ac42e42c9833e068416e883f08aa17dc21c817306321a0c19c833b0d7e1c043c382a588aa10e4124c30b19f5056620b87ca81b721d420b8860800f1ea400382df01b610e42fc837d05b904be02c8ffb203e3d5a06dc0db000e0b7c3d485f90342064441b87b706fa10dc82a883281b70b7c00387a90322067c06d8159025e0504434877b03af09940f0880082b31dfc4308e8b04ca2012097c12f02b2065682a87ce832717ec03041598bf605d4030812f8ef62034132880081b7114c2fc843705b21f1a009c3b31ead001e16f81931106001c21b886510e21ea40038193032a08cc009402b8bf60a940a08024802710dc0ba8891005621a2003c7a90342001c41f400d833e1dca003c8710f52075c06d800705ae115416e4007858e0a043d48191027e001c5f287b4800f004c006800706760ce40b9845506163c447ea81590cf619d40978ba881b7092416388310fe209cc0c8819f02ca1f4c3c686631d92036c40c424985ae11541b241d783ae0b5c22a87c703221ea20ebc2c91041065643882df06d60b7c1ae8195032206843db419582ea17f430180610491064e3d482af03ae0db40c9837f032a21b41048838832b17dc21c8385106e0df40ca4385841220fa1bfc879041221120c9c885055e0dfc0c9819f0f05064e1ae87c703261e1a1bfc8710b5e36f4131881286db1ea40eb836d11210df619d833902e611547ea436d855e22041b5c35d06cb06443e941d786ca221c43886a903ae414a1b2c62b110d075e26481d686bb11541ae435f83221f3a1aec17306720cec2fb84390c9a1c0c06a42df855e21f216ec1910f8d0b6619d833902e63f5216bc33b067211bc16e870105b20b5c35f42dd86760ce40db82dd05be3f521abc63f037906560ca87c280cf1d941f0817b02f2019c0b1901480cf019c018835707fd09a6000810b80c209a4072810a86b718c42024249910621941248884836b0c9c0da433f867e182a1a6c39b098a0e821a5c17306760ce420f8689030d0d2610180d703121a1c3a98bbd07b22e421a3c2fd20fd0cfe2938776867b16bc7a3432d9cc21a1c361875320fe176c81543259722187c7a343238b82103a124c335067615ac21d83f504910abe0d187a8853f0c840f2825705d62d2a0a5c29f029605d422385fb08660abc04a83e5011a0f2a18ec1c716fd0c6619c833b0c9909be1ea8ed284a7141c0e3823904de094c10e857b00790c1e21c8e591b210bce18682fd010a10e419785db0bc238247ac42ed88a611544e842db883a11c4229845513ba105c4e841f9863e112c0fc42b788b60f541e1401d803a0ada0fcc01d03f1091600e8244849b0074126425d803a097200fc01d003d05ae00e816a836700740d941f1803a07c201fc01d007d057e00e815e83af00740eb41b5803a06d205ec01d0179031e00e80c6805f00740174111803a0442082c01d02090b4600e855e81fb007407e40b9803a02e205bc01d016d02d600e80b4815700740554095803a0252049c01d0125024600e8090811b0074046408b803a022a03cc01d00f101be00e806e80cf00740334047803a011a166c01d0e0d00f600e803c8063007401841af803a148427883c10abd00763f581af00390b2e1eb80c916ed0b0621c8f690db50af61f0826788be099a15cc1e701de096215bc63701550ad62258616856709e481b42af87c63afa152c17508c20f8420886fc800b17bc00285f48377) (ReplayFast.packedGroup 6 0x36a020c005008216bc07b840e8213115408440f7800a01042d7870902c603347a380db88462332069c175089a034c0aa404185b2010205fc16302ba033406d4041800a118402084490ce605040bf80bf01b24052020c0f708d2190c0028db508c217f40ba844d01a62034598813d026605a40b7843307ce01042a5824f210a1fec5ae820d157a0d042078081083210542cf81dd155a0a2454a404188c2189c17281c3008216e4127823a8207098c54140f7800a11a43218461089a034c406816f1a8e34bc07b81031ae239141df81c30082189c2dc824f05ca37220afc44f0b660e140af432991de105c4734307813605c2166c30d0e022c2438542b1915622941af88a283c7105c479890b02ee236a019c0331239067609f811d06c9049621187368067238436d8908800b0b640698033101a11a40c8813d026608340b4816f1662103c04084f5000a32ec2d4824f033a39f431f84f50b52093c598880d024a034c226817506522cb401e81e30d2e17d20cec80d02d2103c27a85a9049e32ec092816f027a034c158863f03390ac610c81e7078e08f2127c5390a6600f20ceccbb09ea05d419481f5165a2d3c28782cd073d00164068469032205a4207859f000a3a2c0c68b311ed618f42cb819d11f611bc728870111c611d448f8671116108361cb8030833b00cc10d418d887210dc485403385b211a440681691662035c002818d00020644745816f081e167c127863f033a3f84019890307ba22a20ceccbb101a05a4207819d03da2cc44068169081e32ec09285b302de035c2268175033a0ecc194820d08be2cb428682d0849f11a431e88fb0b2e394447188f9123a22c421c8ec8831b20340b48b3101ae00140ba81911d1604f40b7840f076208640ce800b078e072c3ed853303ae0634158824f1b4d063629381cb0b3e3dac107818d035a3cec1828307078210dc380873f023623e4759891c833b08640ce43c799ae32a41cf43c19cc211d40c4861b11690ece002840f11422da446343b181a611341e981590ff614747c284f10a6619e21d6c5851b5905561db81550775043613985c302190e9e1f48f64874b1414285803c870b16a42f38384873b15742f84397808a02ca025c04b00490e161538f5686ff16cc2074005966200121becf131ec90dbe730847518ea0ec4338436d82ca357a16dc0d9081d076e0e380992099001618a800515b200140ed828d84c62a1a0edc28d000a076c54d8af116060a9636d873f0e8e398436082a4851b00140c889da838b059481a418187ce3d1a002c005086a07140028437087207845774005862a0012096c0d91ec90016002818105b600140c8880d03c204b44eb89bb051a27621a5c2f91cad00160028315889207160a0867302fe02fc11a80d982c60d2a002c19102ea11a406c8435087210dc069880d027a05a409981e108be071431f800115c210cc00283e70b3639ac26483bc81b30b6c0c88315101a04f40b4813301b20234824847f040503664068133027a034c22685d103c2071406c836384c62a1206cc26301b20f3c53c431585b6064422680d3101a04f40b4813306c6076c0e2831513750d8e4068133027a034c22681e1038a0d8c18ac9cf13b2273420a81d885b70b6c18a905506da10e421b82d915950db616d831503033d240c0842307d2058c0b4836582fe033605f80cc862b3a2c0c889b9138a11a44e08365086e076483189c7137a05941b689b5072e0c521b6c17504320c8400886410d52414c29b859885b70b6c82a836d05b60dbc18b8f5f0a7e2dac06b904886df10dc563436d901a04cc0b4813d01a611340c881c5158e105455f42db8322270a0e2c45f02b2086c1e987fb081e3aac046851d0a4216cc33c412f8e120714066812e8303117c0c0840f0b3e0f747be80d70e022dd41e682da81b311547aa847115921c04381870b01b2398c32d84750ce239842398eed1d660d1c2ab84b518d6001a1b5c219046d0d964e0841713890d8e13189b286bf0b0c2b8817c86bb17040b2849c869f0f8422283628697057401843079212243448588db060e239a19dc199021d0cd64c6832f8342043a12dc41714a5033606680308363023412d410f931a243c0d8807103b6043a153c5370a6200f2038c07115ed06c619d8a5a80e301c40d1898c821f0cd44874071931a06841a581ab0696243c15383350676296c56782fd15e6274c5108439061611540878af900e238ec54b8291058605f419781b70ec206c4361410f838a0c9c34d8cd30b6215447528dbd01de0a4408a8e870c86167c2f581dd1b660a240878a96869706444c6433b84ca2b3a19aca7f054f098c56741b188ea12d47ac861d0ba6155c26f851f0a861c8439183350dee06c43e082a70b490ce618182de866f115432e81ee802317fc7654007800e004219ac0071f6907de0fb901f1d6d0c660fb8eb71e3e407a188c00706060c5c21c84710e6a1c0438184751cc619c47ba860b0aae137c25a8529091900ee0f2803b01ae285a16fce291d36046a16ec6c30e021cfc19780d50bc23bb216cc44f0a7636b40f080d3101a0fec1de42a7862e17e40b98e6108ea0a9c33f407384e62d2a038c1c70ed208645bc8e79027e0a6c14982e304ea09dc264874b00e201ca164c4c50365093681986810a7e0932157c5891829093606b876a848b)))) (q (q (ReplayFast.packedGroup 6 0x36b431c409b9d5a015a044c16f056604ca02bc20f0592081a029c20f040e131c3224039808a031a011c41307ce158c1d98b2d1b9a082c27b81cb0cf1007e0028023192e008c08c8023000a0ccc174845f00ce007c1e98023000a332c00f803903ea117c75583670332086c0298505049e07245ca814100f602240be81071a0a34943998d0c80a717cc1d085b30136093c5ca40398a1e014a00fc023000a0ccc17482e7077a007c1e6806100720664074403986660ba4173806108be0b946658e6900a61434283805700723aac0e3824f0471015e22f83bf051e3aac01e403986660ba4173806108be08241e58eab01a6093c06183ab179a03640f180391f39014e2f9831d01f5007e22f8023000a0ccc17480670046001419982e5003e015c2f98f230b66093c5e6823b1fc2014c06183b501b208f200fc023000a0ccc17282e3016607845d881c71cf208e4149801f03d507860028023077a0664059802901ae0ccc1728e6908be332c07d81510a1a141c7678faf0b9a2e541db824f084616a4125840c81f717cc2fa80fb09a22dfa0c2c5ff049e11da02bc0570309072610d8f4707be108c3fd40578b66015a0c2c5ef098614542758b9082830e5403a85cd077103ce305830112c500b603e8075041d008e011802d08be05641e98eab0a9202541d28351073102a66e9803c805b00b4028845f1d5602a403a8b95049e05b41bf40a9804600b40288005041205641e983a10bd614141ef80d280a30664002402d8436008e00283bd000200b4079831b0152008c028814082af10c41d94051843216dc0b2870902e20234028828a828300141de8001005a03cc18d80a90046090c31b81990636003c10c845f0282021c46b848f0b660af427783848283117c06b82190a9e1524755803d078205040b89015073a35920a0c1d102a6061449040a984322f4c054804d1711008e18d800f0432117c65d80671822008c0b1817081e700b40028637041203cc06b819904860744095c9a9066e27f408440f3800a0ef431b802d033202cc1e6800108be019c074c98913520cdc49940b388be0f12016c00501d2086418d802d1d0602cc06880c301b202341f4845f1ba6103404a828f03ad02ce7418e7d06d614cc0e481d70e120232016c31b0432000439c820109e6079c01680d1018604cc06c839d1ba605c412781570ed100b610c836b005a02cc0e48dd3006103a6002800103c204ac03a819900523c545ca80f30b9a0f0473c82370a6605ec10281ff03ae03a42f8855d06620bda095c1e1013a0264099812b0bd61c22095c23103c2027404c8133000a066431b83bd041205bc0ae83e9025609e40bc80010ba2117c38480671d4e10442cf85e70756377429f8141079e2ba44e68bf514f105064c481411252060c6a88d691ade35b41c184b119cd060e19b81830e6a256a0a0cd9f1b4236541f68140846307840b781e1013a0264099815d07d204ac175827d047607ae1bf824e83c300140008637077a07ac06b81991e3e117c03382310bd6143428383df1f5e0784125c15304960bb61e7897c849726240c289288463066478f80290eea0844107815100fa37340b880270662092c17b41eb800a0ef410481eb0bd608c406880c305b508c628380d3209107ae00087750422083c6d981cb05da030c11880d902e20cc41ce813302a207ac80a840f085a0e5a1cec1790d290bb61088775000218dc104806d00c2117c1d883cb0b66034a125c1651d520e720a2c1450202269c4d186db135905164fa89fb0db627ba080c455028a07ba07dcf23049503e607c8cfd020234e207cc0fb01f233e20a0c2ed02822d244db43df8b9a0f7603d840e87a3075c2f943c793ee0cdc4d443c18476133411b40d39f0a154c12780d2877b068400243b3885e158c17b40cd8062033405943b18be213441c2439783ae2ad459643859d8217c2176c2ed08e21c0473081ef139d0d962b5897486bf29cc0f789c2869b2b5420b8ac6800b00141a68972843b2b3420b8adc806b111c01a410d83c60232021c2e505e2087408680431aed0d660a38c3c869b001444c800508d206ac002818f06790d062258104867b098c4ac43298652105420c8986865325ec20b897e862b024c12e4307887225da16cc43712e10b1616285e48593131c2884271944a013c13842b1922e040c56a428982ba058c06c80451cf508f62118f64841b034429d8dad08963a5c5ab8359047a16641788ef883c705e460641e1824a10341de83e7049d06762ad8408831b0f0c28e81b282fb368c71887331be10506557837b13a104f62c0803c82670834019c0c30061001618a80050066059419140d3843a08ea020c031019a04f2019c03301a604fc0208f6508460c1c0ce40f797220e6c16483a08083010407b906f0281034e0198005032205d40698f65081e0fa455a83d3026504f609e817e82673d941f3840f0bfa2dd45c8862103660bdc78a834c81a703dc0c88041017e05040c681330652078c47c890911c20d7c48e40339662010407b88fb08d2034c1e6841d03c21c0c32185971cc600cc72840d3800a11842fe80d3101900ce4718032828303dc0028191008211a40a980bf031a138c0a088ab114e22c445988a50ad60b1c0be41419e220c2c18988d28267229c15888b281ef00142d787091fe6103c19e80db819a) (q (ReplayFast.packedGroup 6 0xf5c05d80e501c219040f1802f00620edc1a9825f04e229420eac995082e00d44c241d1886e26120e1c129033e25ca0e0cb6b01ae04220dfc155025206f60cf89288377018417a81ca8177016405d40c987ae113406482cb0bfa36345c840b98172270a0d6cac702362b520cac1a500d9054620a8150806f0284811400786160bf422a843901aa3b24788803707de3d7c38182cd00d214ac73180070ad23bb20c9c3530061061605180f68307060c4ac819f0251060e0d0895882f30bf416f409b8896026a0aec3031c5226120aac197033204a609480b482a30f3c236406180c20004006c3d3001a08d20a5c25f12a102ee225853b017504a6002810e81030bf4040401b889a04a200bc01b002e059a0a2cd291c860ddc68e4141819614ec22581be8277037c833413384e63cdc2898fbf09da0a82095c2170a422d4a094c0c9088504660cf899281773e2c05d410988be0422048c0910a5e14d418a81f10afa06f2048c44b0c2e1e4c1a0858d0a9a097202cc461089617ec1eb811903c60384072802f00620eec1db851d00b214bc02d809103e2070c314860d05310466230810987ae0f12067c46501ce0422064c45f019205d41eb80cf02a9043629a8340821315440e041078142094c3ba40fb826a050c01840e9812640f2048c545012206cc0f881bc81a32d4401840cd97de3612063cf4f070e04ea05ec21f006102e612f89b0816b00e40ea403b863e00ec64b40b3843e025a054c2fb05f228fa053c2eb052d029623484e280f301e417a80bc810b0bf41868453010a0bcc16e86c508ea398c0ca8f58813718dc817409786423c72045c0df0113038c018408783ca0294685408185f629a203ec753046501461ed8b74808b0114066403980a203d401c407b82ba052a036c0050669019e21c82fd036d015e3a786830499014e229834480a329cc1308a4a80972ec42c3803c8073053c1328a30805302e401240238092012a00fc45f0326399a008c3cd08c5003e65d81f4800b001400781a11131003e0028011001e325a008c029001e046400f800500720664028805700ea3c540ac83d300462e542e683c11dd632fc0088f850666164c0b79012807300a400f806702b20f4c0294029800a003c665845f00a206640d08f1f00520ccc17382e9063e088c0338159014e353c107814100be01ec01c4067801e001419982e708be0ba411183050342066402880d702320bb44c481091251014622f83cb00a2086c0008005001e3ae422f8ccb0232019c0d08333060a02cc1e689890a7e1cd449483370212060c1bd8a7080bf1484275855280473bbc2e6823680230c7c122400f88d2001400f80110046003c18d805f010e0a3c10c845f00da324c31c8b6d050d01b610c8e831cd207a4054808c80bf11a4002801f0022008c007821900be18e42fd844b192639a422f810c80bf154400840238e7208042798185001e086422f81fd00ce18e4106844b1926078c0f3813280230044002819900460f3411683c680a70e841cd84c50e81008e002802308be02cc03a819902da0f0c1fc8b948047014c0118011003e11a431c81591b5a077c1d04053800a0cc40118011003e117c1d0839b17323f12011c0050022008c06b800108be01b41e680530c5e0fdc22580d103c6022c02f406d88be004400080530a760fdc6d6844b076a03440338e6a80bf08b409540538022090c0088005033207441e340438926146a011c0110046117c000805f00ce007c28c816d000a0cc423480530c7236b41fb83a9142a412420784991f0a3ce47c3859900863ff2029c02308be05b400f832300a60f2a02fc02302da2dd2011c0050662117c0008011003e11a4011863907ee36b422580d10186019c0f180d900be07d48248f851e7216640218ba31e39008e008801f000a18bc059805108be000403383cd03a2008c50e8417083a1c0c731814506ba04740fa8cf700bf0344061813301b2020202bc1991719014e7c3840e804727e419b89aa8023001400f8469066202240118075033205b478a8b950b9a01b473c823703fe014c00882bf0646170c153863880a70ecc7b240238112001401183e102fa066478f83e1066200b47b28f4700f603645c38b950b9a03ec0bd8e79025206b2016c45f0002019a011c089000a0cc400f8469034206640148f1f004605640298165005a05c477d815080a7117c0148f1f0282353c7c38b872046025c0744023804605940bc802d972a173429d80b50c71008e0298023012e421c0f681070059008e02f8053077e000422f8023013601f402b902317324184063409b8052026c2e68eef093639e413f402388be083c3ba81ed004505060b8840f02a207b4811405f80f6050402f8b9482f301f40168d3100ad02d622f8b6d0e1a1514175827b078202d2029c45f02f201f402983c282f3026c1e184f300a5041e27680568113041c0538001020e022404e8099026605e403041078112007c2348107037618e42fd81cb88be019a0e4c3e102fb05947b2414188c21cc41078b9900ad02260a0817d02ca0274044417d84360504002801f08d20684000845f02ca05c41918639089614ec0f1823f026605440e386fe8283041c04e809902da0e9c09941078436007c22f83cb00a63e1c2798b11013503ee10882070a123ab2044c099011103a61d98408818f) (ReplayFast.packedGroup 6 0x11bc3818e63002e09940638976802f11544a48f1712aa253416f89528023041c0088453017224ba008c927125624b40bc89228017005c0058011028e31bc2c786f10535004600b800b0bf603ac0118011002e03e457a841715d5004600b800b0bf603ac0088023827e009460182e305d62e14011802880232654031845500fe002c008870108ea005c2fd80eb05223644046cc83133101fe4a080631442005c00585fb01d6042405982d912ca418c048897880c7041c490401183a211ba005c00b028e025c00b400b801601fc00b80fd01de06845628f33157a018c08e809f0172117c046821d07960f1429f801081fb005c005807101f30474194809b88be027c0468126812f318c17780bc8093115404d400b802e002c0a38049001601fc00b8937009a025c4a140bd839601c204bc455028e10e423787031cc6025c05e8f74812f10e40a38c6304e60bac18d8947061e2dac06b8b84809b041c494400b80fe005c00580ef03423ccc0268aa515b6418c05c8ade809b025c22a843908de1c0c731870108ea005c00580ef00fe02e407c8f750ace0cbc08e80ef027e318c82880a705c601340468b8481f329045268de1149d03be09f827318c5002e005899681d709cc03b8c628017025c22a898908de1c0c731807f002e002c06340dd82ba2652005c00b18ce26241878b6b01ae0a7418d82eb1709002e18d8455131211bc3818e630e0203747ba856701c209cc8108295001601da070c0ff12cd03764a38273168e318c4ab85fd00ed031e4a48f7506ca25c204bc01700e2041c4d0831b066605b40b78c6305d609cc13b8bd3012e095c797840e80ff005c063813f009201fc08080dc80ff01fc063813f002e01264ef85911096321c024811080ff01fc22a826513da27ac0bc89e481bb01fc063813f002e09b476480d718c60b8c17582731709031e19581071da102f62b389de80ff0cac03f40b388aa0c2c01a81d1036e0bec498407f820e2682031ca9f082e2a8a00bc07f0bf6041c0318017028e04fc03b80bc802f041c03f81710166005c03d807f00c605c408380b3002e00d405ec10d1282105c50e4017820e005a059c46904e63f3c60186bd004a06ac09980b280ff11a4031807f0636042a04bc0ef1f6101fe2348107035604fc0b88097002e058c05e814d00fd02f617182eb05de304407580dc80ff117c09f90171d8a06745224017802e3084171827500fd025e04b832108d2018c08540b3818e0e7c49c409784e60c84234810700c615540d5863d027e405c643814d02e22ffc08b85931d8a059404b8e4b1b9a03e445f407784e6058405980fa80c7041c234807700c6320c19381ab027e00942278c8705d609dc082406380ee0c9c05c8063026a050c0b48ea50aa236f407e8df5017a096417581f306fa232408a88fc80c702e403b8107064e05c42a88dbd1b86038412b82eb05e22ffc6108063002d01fe00b816718423b3c03f8fd680ef09cc0b085fd016603ec5ff8fcf1b7a009c03b410595f615342a38093008e3bf4082410d935e24ec09b870108ea250449a8d911289042e31c8332816705ec0594107832e041a084c935058e24da083c199031e043a080c8c3082e22f207fc56b12d903be27a840e81a7039c10d40b1891e12440864063864e17f40698c1d05ee07c40588062805303ac0778028818f3d3c063838705460e02076c3751c65039621183ba817b02f460840dd94d60372070cdbd1b86411a014c02901fe321a069c2eb04ee024c12b40cb9cc6032c7ba894712a6418c4ab40cb92de266a05dc2190fed02e623484e0801f17f42328432800b003c0ca8183001e001452d8261034a243a04dc89d0176225a002c00f034a0012016c417082a2b9a002c183001e02e40d08005013600b44c4831308aa22644cc8aab066e1a1c03ec3cd00f9026e00780b90306068404d803503a207547668898800b00140c185fd041211840fc81cb1312265c4c2845501763b34064c417132902ee44a8339113502e60078155034224a202dc5fd021501661e78100801f003c025c10f033e263201bc1210cfd00be4c2801b882a25f2007c155030601640708bb108d202e400d802f017601b406580c9023a012c02d863f025a00dc069800f197628745048a150b66105408f40bb861204741a78989029e097c02d8a5501ca2942017c469005e06aa01bc0a1020e00dc3ba84ef049d006e0aa818300b2038405d801b01d902e649480b900360384076c005029d02e61d680b881c303844b940e5882a0702070c9c301762b5c00d85f717f62b1c21b831308aa05cc00288f714962aac10a83030d060b84731826b01da182205dc585056a14d429781d7089a29ac09f817f01820b6a02dc3d7017500be08e83d70b0a112c08480e501c203ec01780310536016c1db40c9855e09a200dcbb108860b2c00d80c9049e10bc133404b976204b42a585450366012c12781d314ee0a2400a412d87ae2e42094c3db0309028e4ba841712e10166094819f131a060c0df8129033e01644b980a3025900b61ac802c814711544cb899505fa0b7c20c8985014625f2096c31308aa265c4ca843900ce0214163899917ca0a42051c3e108be0f6c051839b06aa04b407083c48327018417a810a8177028c10d839b01ca03840c94059830604a423481c308be17ec225810900b2))) (q (q (ReplayFast.packedGroup 6 0x14d400f406b85f202a451a806b147500e6185803900c5007e005801f021d00e66b98a6080270094003806700e626c400580130b3a020c73086870d861d4c01c408388aa011c1244013804a001c03389b10016004c73086870d861d4c01c82f9147100e683f80390586018a009c011004a00a4003806700e626c418584551556062406b810f089a086c03b80130a5e0ed45a983cd145a3b9c517407380ce001c01287010e16196c4d88007001601cc1a58a3880e711d40038039807227a45328073148d019e0038029119d001e132800680cb05d4040403f889a103c01f837c809b11340ba8137083a0f3453e85511f4e003a003c01102ea019c00380650052013422a89170236241a026c30b08aa002c380870b1cc2196c239818902a6035c0268d7311bd019e0308016809b002c47088c30696002c47088ef19c2019a003c265000e005c23085af0dea001c00b85af0052020c02684390052004400588df120e15c40c580b51182071407840178052043a003c029002205d40408087010617440328029009a043c22a800b11be241c00386db082a1cfc23a8016810f00a448d4083802200a4087807b08be0dfc03780ab0bce103a040c061021d0196014802500c901de2fd844d02ea117c03d837f086601bc1f3813c8053067c008c973004a3b4401480e7002101ce819853f053d00a60128469005206aa028c1631ec900a60148193131900a64b9807f00ee00a44a68415129e086c4a540298052033c0084029930a01fc03b808100e6115421b8471079a004420a830b08aa03d401480830d86398423a847302a6014430e853f0ed62632041c34b127e00bc043829080e71c043858e610cb611cc1a5815300e50206005895f082a258410d895c80ef01dc034407f804a24a203bc1d10616115417c8f11036e054c1618073802224fc670829080d3002c4b1406791b20c2412f8d7311a1018e0058a38806b09944a84025832e0cec0c781548023052c4ac400b800a041c008800b03722d840e781cd004a019c494400b804a041c0de800a804b00440318025037201cc01a8069020e0d3c0b3827513a901ce0a38589014e038c0f3825505c6275201ac0a120e10096031819f127e0044031819f034a11540a384690142009401a8acf06163c5c4cb817102a611cc730807280d309cc0f2815b02c22bf401880df043e0e4201ac1a5028e163c37d8c6f0cce3d2c5af80a70c820b8c13b8275039e024c041813b0111009603180a10022067c22a8147006a00940b8815300d20c2c78b84731cc2265c039c2dd132901a603181a50022067c01a84690c860f8422a8147060e292c56b83031b9e159c2c8857f0c121cfc730818718ea0c3c553846101d1018e008800b0b122d840dc8f4b039e018c033c84b02223022031c469020e004400581b903562d840e781470b12029c7a5831b13aa09dc13a8066809b099448c400b8016018c026832e80c701a400880630bfa02f2031c06300d30044039822900d101ce008810708d201a47bf81aa80d300442c7814700163d2c3338b5f014e0b8c13b8275039e019e04a81b080cb099445740118022067c008832f00ca0474008813f14d61134610817f05c60bac06082d701b22f4c0b840658022013608e813f14d611340bf80c105ae036404c8170808f10e421b8a56806f29645348a6701020b7a011c25b14b900464a88107125200440118047130a00dc03282fb08aa266414882cd026e2634026802e80a3227c4c88051130501962fd80770841011e4c28011008e25cc31b8c96808f10dc0118455002201940d2831b001626544cc811b0e0211d47308dd10272087c11081e903ce011c07d80a680cb25e40518975062e0ebc8318f110b3e25940a98d5e809b2ec42c280b1056a14bc0eb83a50be100961908024804700445ad8023006f2614014c43701920c2c17d845508de3b24788870b01ae054c32d8995127e33840328290804700440838469004603d464181aa8047004401181a512e5008e048890e802325440838929132e008c4c4845508de1c0c73187011cc205cc00882810bee0c0c7ba860b113226140d2856912e60c2c764806708e6089c03480368047004444c802f01a6263200bc91b11fe0f4c18b82328023005c0268455131200a4237870101ea0044011895700770dbc038402381ea041c01d8070802f03d403880730052013407a8011002e008c4c48291132e0c6c22a846f0e020c0c109899880e70c9c014826501ea004472e8972807711a410481aa805300ec07a802900c7041c2348639192e06aa01dc0f5005201c4194855102b100a64a880f5005201c410480a4805303d4038804d176204744cb8455048200bc4cc87a506220f3404d815907360e842628094804709944b940178b6e0db2008c9890016004418d804d08aa11bc3808023002e00a44ce899b00e60c0c109896c8053002c008804d0046005c22a898908de1c0423a8703063601c4012896f019603842b58de1131500960f28b9e802f11544c4846f0e06398c3808e61063600ec06e8291131e0c3c08e801680472624026845508de1c0c731800b00220c6c4aa894d12a615ac3028e290a4e0b4c7888b6b02a6035c5a98ce1019636f42a8807103e20ae46fa9067039e0bac07d8292802f2dac06b8551057237d483382eb01a100464c4801108aa) (ReplayFast.packedGroup 6 0x130426283cd00b300a400240459942011465b405785f62542015c22b0055005603a801480a70f54002404d84de0012024cbeb0631001e1c58006808f0e3c0034045871a001a020c389000d006e00d82d0807f0d6c002403d867a25ca01dc43f000900e622d8004806f05241d18006802b0e8400a8006805f06a4002401f8aa20ada003c0070009005e008802a8027066c0024011834e0012007c1a30009001e0d1897c800b005c002800f0022001c0098005005500460d08010800f001c0d54015805e00e401b803b1a3d003e0cd8199031e003c00f8014801f066c0cb800e807700e41b98d2c807300bc01b838906e2348201bc38d071603b2017c1451c860e3c1bc8e2e805b0c343aa402b801e068c44c402387b2008a014c43f0769009e02e802705e2000c2938726804b00944b14005800a0462012c00503462a62011c45706910076220863508f9006e2ff86010079005e0028af2802300144c94007803a00140d18ad30346005c0d08005065e006c0d18011000a006c0118007004a068c1ab8910804b410c1974007865e001c1ee812f004700140d1801b065e008c008c5af02be0042011c32f000e06441ef845f004605a40bf84230811008e207832e800f0014003802303460cbc012801a800f0cbc00d84610b5e00a40038169101900a6197801b0b5e3fca012c025002316dc1ab80050322068c46e88f5122a22b447582f9161a3a2c0084025804a0cba008c00511ba00444894007881a04941f48006804b3fcc7a3840f0e12036a011c32f003602fc0af840e8037068c011801b001d008e007800507e6008c19780bf04320c9c04781571ec9008e00a800f003f00144b4401d8346003a00dc005026100661328a60802f001445b4015800a2b4a009c00506c1004636d8904801f00144884007808200640224005800a001a006c3631231001e0368006801701844c24005834a067c4b98005032e24a40088997001605dc4ca8455001a016c4c6400d930a1b6c4c68747001e1b0401780d48017065c49480050022265c21c8281000e26640058959048e03cc36d85271d862612005c43908aa0be4003800b08e20f3407382031319002e38082cd168a0a42002c963000a00444cb8439000e002c4ca8085204a2662005c007204a001c4b180790522002c0068011132e0bf421c845513320b344c68471023a0f34045820280230504003400d832e24a2005c0c50175001e005800703422542005c007002a002c0d0800d1319002e00381a112fa005c21c80070026006c22a81a1001600444b14017800e06844be8007003a004c00d81a1002e007c4cb8419034222641e7841d0e02398423a81ef12b20aa44cc8d9119ca0a4200fc1a11329004644c87a5079e004400f847113321c0c66e8113132900761178006802f001c00a81a11efe265a00ac01712a2001c0d08014802f06840034015930a001c0d0801500fe115400b806905fe265c16f8994802f00540098007002e004c00a807f00d2266400e86db00761cfa00ec015132d005e1048070802b001c0d08017002a001c21b8025125211544ca841702363b343808959011a0dbc4c64017800e068400b4015802a001c0d0801d1319007e19b8958803b18dc00e860f0c2a14bc28283d08037001c0d0807e802b001c0d08015005a0054012801b003e25fc818892508aa0b7c4c0401f803e006c1e78025001624a422a89630582265a00fc01b002a004c01280491125006e4be8007002e0aa421b83cf002a00944948059133226544ac80530522339449f40178026226200ac0070342006c00381a1000e01a400a8017041226640ec8996802f00540098070802b01a4003800b0c6e381c00e898d0b6617cc6ab8d031bbe103c14181691b05004e0d280068023115419b8310801f11847558128800f00440ba801700c200940088029000e007c00b801511ee118400985fd089a05d400783e70046078c1e980f7031a03040b540239e66270c22a8ac702a22afa00ac01f002e004c0038011004a00ac03d8015138611540d640138e02398400f8007004a11a400b80130046138c1af40238026005c38286590e02398400f800700220094005802b00f60054547835f158e2b541a68dbd011e15bc2cf82c51541007e0038a4b004a001c4e48029002205d40058023003e2b545478ad705fe0b7c0408ac6803f004423480230c82414c29a86a9005211340ba801e8047008c0128007139200a40088175001600dc01c8a8f15ae2b6421c8471079a043c030805705762b1a01cc0370046004c01280071392002c38087031cc2398c5558ad9151e20ec56b831105fe10e436d83cd079e2b1c19f8abe806f004c0128007139200a40088229006e2b1c21b8151157e043c03d845f06fe056465d840f015630c403740378022008c0098025000e272401487011cc22aac539810f025601da011c025000e270a009c007005223da003c011000e00a40324007800e004401280670026011c4d8806308aa098c18580390d861b147308e6308e606240a980d7006e013401f802280c726c405b806314aa0a9453140478e061c2c731865b136200dc05b8038806f002c51c8a630db62952009c067000e0094005807313621154185801300d6021c0238083006e11bc2388687065a01f452e4087802600a4008844d02ea11a432090530d52)) (q (ReplayFast.packedGroup 5 0xc007802f12e60c2c16380111332115c2d080cd000e186c01680250ea20b5402b86b3055a0aac0a981dd127e017458240118002003c0178973061617f403489970c8e072c4c24003801e00bc001400b800e2662002c5d10003004c0004003807a005a000c0330016003c029803f0006000449f4003867a005a000c001006a005a000c039003a265c008832b001a26640328e3b0d860a441a382c3021e009400081bb00060054747877500aa001200ac0390a1e001c0ac80151d560d4404a801e801b003c494400b802e00cc4eb800d04c62a0c00c8b010656016c0328a270c761b0c71d853b156e1da41a5800a8033006400b400d802200cc195801b001a2bfa00dc0330656016c00d861f00cd007e14680168037005c301863b1b7a040a006c0690561002e0e38024800f0c5c01140058076014c1da400182da0044003800b074e00bc000800b0022001c0278b07009900061c9816b00020014061802a8017014c0008058800f014c04c809d02da00047b283a701ca00c4057804c8003011c001800b001a0f8460a834300c2000400d80ad02de001a006c01f0a6a14ec03185fb0076004c008800f001a10c41f38ddb00ce06bc04a805f081e0104024401f808e00ec0228003005e0044007863b004e13042658539006e147400a801f004200241424027805e011c01d8045000618ec013800d07ce28ac12740279d122e4200dc04700521022006c03b0022011c028800d0002009c219400d80a2016c01d80030022011c0ac8f471eca0c940fd802709e20594021801a80171324001805b0c1a06ec75081810b25000e009800f1252003401982fd002e09942938003005e003c035893f12a200f471d8291161a3acc21d800a80d700fc0078998806700bc0078972801b011c00e802f15ae005c023801d002200341328a2914c60864023801d0026276401f8b031c762ae403582190d860d2c01285330a72047473c81db0c9600ca035ce6108ea3744340813901ae09441e4405d8052103a002c05d000901260248004803f007c00240238046001200ec01d000901a60da800480cf0adc002406582460012031c369000901867c7800480b71014002404788b20012022c47d000901060b683a0802b0b3c0024009800a0f540b280151ac200140b2801500123ada00ac16500823fcc2db8b9116ea016c00a4041839205f41f48031000a07dc057826e805314640148e84800f01140038ca5008e2c82003c00700822ca2022c04516490176072822480b71464322802980a600a402d8e050a1a130c02d8029000a131470f8e491c8a10f41f685e115d900a6002847b000a1304262802880b7) (ReplayFast.packedGroup 0 0x13001a00bc025800f000600041488009011e002a000c001000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26245 : (runProg 6 (evenMask 217) (s26245,get4 s26245 0) p26245).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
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
  have Z6025 := (m.poolC false [3, 63] [12] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [60] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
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
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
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
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 63] [12] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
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
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h14 h20 h24 h43 h56 h64 h76 h80 h92 h94 h99 h102 h103 h108 h120
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u101 := (R u109 (R u103 (R u102 Z1899 102) 103) 109)
  have good : Claims4 f s26245 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4343,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1019,(R Z5345 u20 20),Z1019,Z1019⟩,⟨(R Z2185 u108 108),Z6384,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R (R Z7698 u92 92) u99 99) u108 108),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z139 u99 99),Z4707,(R Z139 u99 99),(R Z139 u99 99)⟩,⟨Z1307,(R (R Z5577 u56 56) u120 120),Z1307,Z1307⟩,⟨(R u49 Z2492 49),(R Z6572 u99 99),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3460⟩,⟨⟨(R u24 Z365 24),Z4865,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u29 Z1507 29),(R (R Z5870 u56 56) u120 120),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R (R Z2653 u20 20) u56 56),Z6766,(R (R Z2653 u20 20) u56 56),(R (R Z2653 u20 20) u56 56)⟩,Z3758⟩,⟨⟨Z724,(R Z5155 u14 14),Z724,Z724⟩,⟨Z1831,(R Z6134 u99 99),Z1831,Z1831⟩,⟨Z2983,(R (R Z7264 u64 64) u99 99),Z2983,Z2983⟩,(R Z4028 u43 43)⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z4455 u56 56) u120 120),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u93 Z1083 93),(R (R (R (R Z5404 u20 20) u43 43) u56 56) u120 120),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 Z2313 109),(R Z6422 u108 108),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3255,(R Z7748 u108 108),Z3255,Z3255⟩⟩,⟨⟨(R u76 Z184 76),(R Z4768 u20 20),(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1368,(R (R Z5659 u56 56) u120 120),Z1368,Z1368⟩,⟨(R u113 Z2515 113),(R Z6602 u108 108),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3506⟩,⟨⟨(R u1 Z420 1),(R (R Z5057 u14 14) u20 20),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u93 Z1590 93),Z5998,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2708 113),(R Z6850 u99 99),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3820⟩,⟨⟨(R u80 (R u76 Z815 76) 80),(R Z5193 u20 20),(R u80 (R u76 Z815 76) 80),(R u80 (R u76 Z815 76) 80)⟩,⟨(R (R Z1869 u99 99) u108 108),Z6196,(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,⟨Z3006,Z7374,Z3006,Z3006⟩,(R Z4164 u14 14)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4540 u56 56) u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1148,Z5443,Z1148,Z1148⟩,⟨(R u109 Z2358 109),(R Z6502 u92 92),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3315 u120 120),(R (R Z7795 u64 64) u99 99),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨(R u102 Z282 102),(R (R (R Z4795 u20 20) u56 56) u120 120),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R Z1411 u92 92),Z5714,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u113 Z2549 113),(R Z6640 u108 108),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3613⟩,⟨⟨(R u76 Z498 76),(R (R Z5085 u14 14) u20 20),(R u76 Z498 76),(R u76 Z498 76)⟩,⟨Z1712,(R Z6027 u64 64),Z1712,Z1712⟩,⟨Z2805,(R Z6970 u64 64),Z2805,Z2805⟩,Z3874⟩,⟨⟨(R Z905 u20 20),Z5261,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u103 Z2023 103),(R Z6250 u92 92),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z3044,(R Z7530 u64 64),Z3044,Z3044⟩,(R Z4229 u43 43)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4651 u43 43),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u24 Z1204 24),(R (R Z5503 u56 56) u120 120),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R u109 Z2420 109),(R Z6536 u99 99),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3352⟩,⟨⟨(R u103 Z330 103),Z4835,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R u29 Z1483 29),Z5772,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u49 Z2587 49),Z6678,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3647⟩,⟨⟨(R u76 Z546 76),(R (R Z5121 u14 14) u43 43),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R Z1788 u39 39),Z6078,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2934 113),Z7089,(R u113 Z2934 113),(R u113 Z2934 113)⟩,(R Z3988 u20 20)⟩,⟨⟨(R Z959 u20 20),(R Z5314 u20 20),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u109 Z2110 109),Z6288,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z3068,Z7559,Z3068,Z3068⟩,(R Z4268 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4356 u56 56) u120 120),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z1037 u88 88) u92 92),(R (R (R Z5359 u20 20) u56 56) u120 120),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨(R (R Z2236 u99 99) u108 108),Z6394,(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,⟨(R Z3181 u64 64),(R Z7725 u92 92),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R Z163 u12 12),(R (R Z4720 u56 56) u120 120),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1327,Z5588,Z1327,Z1327⟩,⟨(R u49 Z2498 49),(R Z6580 u99 99),(R u49 Z2498 49),(R u49 Z2498 49)⟩,Z3467⟩,⟨⟨Z380,Z4886,Z380,Z380⟩,⟨(R u29 Z1555 29),Z5962,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2664,(R Z6805 u64 64),Z2664,Z2664⟩,Z3763⟩,⟨⟨(R Z748 u16 16),(R Z5176 u14 14),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1835,Z6146,Z1835,Z1835⟩,⟨Z2988,(R Z7311 u99 99),Z2988,Z2988⟩,(R (R Z4036 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4492 u43 43),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u24 Z1107 24),(R (R (R Z5413 u20 20) u56 56) u120 120),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u109 Z2318 109),Z6430,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3263,Z7761,Z3263,Z3263⟩⟩,⟨⟨Z190,Z4774,Z190,Z190⟩,⟨Z1380,(R Z5666 u43 43),Z1380,Z1380⟩,⟨(R u113 Z2521 113),Z6610,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3550⟩,⟨⟨(R u65 Z446 65),(R (R (R Z5069 u14 14) u56 56) u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1604,Z6006,Z1604,Z1604⟩,⟨Z2743,Z6857,Z2743,Z2743⟩,Z3843⟩,⟨⟨(R u80 (R u76 Z822 76) 80),(R (R (R Z5204 u20 20) u56 56) u120 120),(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u102 Z1963 102),(R Z6207 u108 108),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨Z3028,(R Z7396 u64 64),Z3028,Z3028⟩,(R (R (R Z4175 u14 14) u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4564,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1186,Z5454,Z1186,Z1186⟩,⟨(R u109 Z2362 109),(R Z6512 u92 92),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3319,(R Z7816 u64 64),Z3319,Z3319⟩⟩,⟨⟨(R u102 Z288 102),Z4799,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1426,Z5735,Z1426,Z1426⟩,⟨(R u113 Z2553 113),(R (R Z6652 u64 64) u108 108),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3618⟩,⟨⟨Z502,(R Z5091 u14 14),Z502,Z502⟩,⟨(R Z1735 u38 38),Z6038,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u103 Z2829 103),Z7029,(R u103 Z2829 103),(R u103 Z2829 103)⟩,Z3879⟩,⟨⟨Z921,Z5267,Z921,Z921⟩,⟨(R u103 (R Z2027 u101 101) 103),(R Z6258 u99 99),(R u103 (R Z2027 u101 101) 103),(R u103 (R Z2027 u101 101) 103)⟩,⟨Z3048,(R Z7537 u99 99),Z3048,Z3048⟩,(R (R Z4240 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4667,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R (R u24 (R Z1224 u20 20) 24) u56 56),Z5508,(R (R u24 (R Z1224 u20 20) 24) u56 56),(R (R u24 (R Z1224 u20 20) 24) u56 56)⟩,⟨Z2435,(R Z6544 u108 108),Z2435,Z2435⟩,Z3359⟩,⟨⟨(R u103 Z341 103),(R Z4843 u43 43),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u93 Z1492 93),(R (R Z5785 u56 56) u120 120),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2591 49),(R Z6688 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3691⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R (R Z5132 u14 14) u43 43),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨Z1819,Z6086,Z1819,Z1819⟩,⟨Z2952,Z7129,Z2952,Z2952⟩,Z3994⟩,⟨⟨Z969,(R (R (R Z5323 u20 20) u56 56) u120 120),Z969,Z969⟩,⟨(R u109 Z2122 109),(R Z6360 u92 92),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3080,(R Z7590 u108 108),Z3080,Z3080⟩,(R Z4296 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4399 u43 43),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z1041 u88 88) u92 92),(R Z5375 u20 20),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨(R (R Z2240 u99 99) u108 108),(R Z6406 u92 92),(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,⟨(R Z3206 u94 94),(R Z7733 u99 99),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨(R (R Z167 u12 12) u20 20),Z4731,(R (R Z167 u12 12) u20 20),(R (R Z167 u12 12) u20 20)⟩,⟨Z1353,(R Z5611 u43 43),Z1353,Z1353⟩,⟨(R u113 Z2507 113),(R Z6588 u99 99),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3493⟩,⟨⟨Z386,(R (R Z4894 u56 56) u120 120),Z386,Z386⟩,⟨(R u29 Z1566 29),Z5978,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R Z2675 u120 120),(R (R Z6838 u64 64) u92 92),(R Z2675 u120 120),(R Z2675 u120 120)⟩,Z3793⟩,⟨⟨(R u80 (R u76 Z804 76) 80),(R (R Z5182 u14 14) u43 43),(R u80 (R u76 Z804 76) 80),(R u80 (R u76 Z804 76) 80)⟩,⟨Z1856,Z6156,Z1856,Z1856⟩,⟨Z2992,(R Z7323 u99 99),Z2992,Z2992⟩,(R Z4124 u14 14)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4511,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1127,(R (R Z5427 u56 56) u120 120),Z1127,Z1127⟩,⟨(R u109 Z2324 109),Z6442,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3296,(R (R Z7775 u64 64) u99 99),Z3296,Z3296⟩⟩,⟨⟨(R u65 Z232 65),Z4781,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1401,(R (R (R Z5694 u43 43) u56 56) u120 120),Z1401,Z1401⟩,⟨(R u49 Z2525 49),Z6622,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3574⟩,⟨⟨(R Z483 u12 12),(R (R Z5073 u14 14) u20 20),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u80 Z1642 80),Z6014,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2769,Z6876,Z2769,Z2769⟩,Z3855⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5218 u56 56) u120 120),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u102 Z1968 102),Z6214,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z3032,(R Z7500 u64 64),Z3032,Z3032⟩,(R Z4186 u14 14)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4572,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1192,(R (R Z5469 u56 56) u120 120),Z1192,Z1192⟩,⟨Z2382,(R Z6522 u92 92),Z2382,Z2382⟩,⟨Z3325,(R (R Z7831 u64 64) u108 108),Z3325,Z3325⟩⟩,⟨⟨(R u102 Z292 102),Z4810,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R (R Z1439 u12 12) u20 20),(R Z5740 u43 43),(R (R Z1439 u12 12) u20 20),(R (R Z1439 u12 12) u20 20)⟩,⟨(R u113 Z2557 113),Z6660,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3633⟩,⟨⟨Z510,(R (R (R Z5098 u14 14) u56 56) u120 120),Z510,Z510⟩,⟨(R u102 Z1750 102),(R Z6058 u92 92),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u103 Z2833 103),Z7045,(R u103 Z2833 103),(R u103 Z2833 103)⟩,Z3883⟩,⟨⟨Z926,Z5297,Z926,Z926⟩,⟨(R (R (R Z2053 u38 38) u39 39) u56 56),(R Z6268 u108 108),(R (R (R Z2053 u38 38) u39 39) u56 56),(R (R (R Z2053 u38 38) u39 39) u56 56)⟩,⟨Z3052,Z7541,Z3052,Z3052⟩,Z4248⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R (R Z4679 u43 43) u56 56) u120 120),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1278,Z5531,Z1278,Z1278⟩,⟨(R (R Z2459 u16 16) u64 64),Z6552,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3382⟩,⟨⟨(R u103 Z346 103),Z4849,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u93 Z1496 93),(R (R Z5849 u56 56) u120 120),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2612 113),Z6704,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3729⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),(R Z5141 u14 14),(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨Z1823,(R Z6100 u64 64),Z1823,Z1823⟩,⟨Z2965,(R (R Z7157 u64 64) u108 108),Z2965,Z2965⟩,Z4003⟩,⟨⟨Z980,(R Z5328 u20 20),Z980,Z980⟩,⟨Z2152,(R Z6368 u99 99),Z2152,Z2152⟩,⟨(R (R Z3102 u92 92) u108 108),(R Z7611 u64 64),(R (R Z3102 u92 92) u108 108),(R (R Z3102 u92 92) u108 108)⟩,(R Z4311 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4419,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u93 Z1070 93),(R Z5380 u20 20),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2259,(R Z6414 u99 99),Z2259,Z2259⟩,⟨Z3211,(R Z7739 u99 99),Z3211,Z3211⟩⟩,⟨⟨(R u76 Z175 76),(R (R (R Z4764 u14 14) u56 56) u120 120),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R Z1358 u94 94),(R (R Z5643 u56 56) u120 120),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u113 Z2511 113),(R Z6596 u99 99),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3500⟩,⟨⟨(R u80 Z394 80),(R (R Z4899 u56 56) u120 120),(R u80 Z394 80),(R u80 Z394 80)⟩,⟨(R u93 Z1580 93),Z5990,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R Z2679 u120 120),Z6842,(R Z2679 u120 120),(R Z2679 u120 120)⟩,Z3800⟩,⟨⟨(R u80 (R u76 Z809 76) 80),(R (R (R Z5189 u14 14) u56 56) u120 120),(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R (R Z1865 u99 99) u108 108),Z6182,(R (R Z1865 u99 99) u108 108),(R (R Z1865 u99 99) u108 108)⟩,⟨Z2996,(R Z7361 u64 64),Z2996,Z2996⟩,(R Z4134 u14 14)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4535,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1143 u88 88) u94 94),(R (R Z5439 u56 56) u120 120),(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨(R u45 Z2332 45),(R Z6494 u92 92),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3311 u120 120),(R (R (R Z7781 u64 64) u99 99) u108 108),(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩,⟨⟨(R (R Z272 u14 14) u38 38),(R Z4787 u20 20),(R (R Z272 u14 14) u38 38),(R (R Z272 u14 14) u38 38)⟩,⟨(R Z1407 u92 92),(R (R Z5703 u56 56) u120 120),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u49 Z2529 49),(R Z6632 u108 108),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3585⟩,⟨⟨Z491,(R (R Z5078 u14 14) u20 20),Z491,Z491⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6022,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u102 Z2779 102),(R Z6900 u64 64),(R u102 Z2779 102),(R u102 Z2779 102)⟩,Z3861⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5236,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u102 (R Z1973 u101 101) 102),(R Z6232 u64 64),(R u102 (R Z1973 u101 101) 102),(R u102 (R Z1973 u101 101) 102)⟩,⟨Z3037,(R (R Z7521 u64 64) u92 92),Z3037,Z3037⟩,Z4215⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4580,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1197 u88 88),Z5493,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u109 Z2409 109),(R (R Z6532 u64 64) u92 92),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3333,Z7846,Z3333,Z3333⟩⟩,⟨⟨Z305,Z4823,Z305,Z305⟩,⟨(R u29 Z1472 29),(R (R Z5749 u56 56) u120 120),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u49 Z2577 49),Z6668,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3641⟩,⟨⟨(R (R Z536 u12 12) u43 43),(R (R (R Z5111 u14 14) u56 56) u120 120),(R (R Z536 u12 12) u43 43),(R (R Z536 u12 12) u43 43)⟩,⟨(R u102 Z1757 102),(R Z6068 u99 99),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u113 Z2921 113),Z7085,(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3983⟩,⟨⟨Z933,(R (R Z5308 u56 56) u120 120),Z933,Z933⟩,⟨(R u103 Z2061 103),Z6280,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z3061,(R Z7545 u64 64),Z3061,Z3061⟩,(R Z4255 u20 20)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4687 u43 43),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u93 Z1292 93),(R (R Z5547 u56 56) u120 120),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u80 Z2476 80),Z6562,(R u80 Z2476 80),(R u80 Z2476 80)⟩,Z3422⟩,⟨⟨(R u24 Z356 24),Z4856,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u29 Z1501 29),(R (R (R Z5859 u43 43) u56 56) u120 120),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2628,(R Z6730 u64 64),Z2628,Z2628⟩,Z3735⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5147 u14 14),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1827,Z6118,Z1827,Z1827⟩,⟨Z2975,(R Z7208 u108 108),Z2975,Z2975⟩,Z4012⟩,⟨⟨Z985,(R Z5337 u20 20),Z985,Z985⟩,⟨Z2180,(R Z6376 u108 108),Z2180,Z2180⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7631 u64 64),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩,Z4322⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4344,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1025,(R (R (R Z5348 u20 20) u56 56) u120 120),Z1025,Z1025⟩,⟨(R Z2186 u108 108),Z6386,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3158,(R (R (R Z7704 u64 64) u92 92) u99 99),Z3158,Z3158⟩⟩,⟨⟨Z141,(R (R Z4711 u56 56) u120 120),Z141,Z141⟩,⟨Z1321,(R (R Z5581 u56 56) u120 120),Z1321,Z1321⟩,⟨(R u49 Z2493 49),(R (R Z6574 u99 99) u108 108),(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3462⟩,⟨⟨Z366,Z4867,Z366,Z366⟩,⟨(R u29 Z1509 29),(R (R Z5871 u56 56) u120 120),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R (R Z2654 u20 20) u56 56),(R Z6770 u99 99),(R (R Z2654 u20 20) u56 56),(R (R Z2654 u20 20) u56 56)⟩,Z3759⟩,⟨⟨Z741,(R Z5156 u14 14),Z741,Z741⟩,⟨Z1832,(R Z6136 u99 99),Z1832,Z1832⟩,⟨Z2984,(R (R Z7277 u64 64) u108 108),Z2984,Z2984⟩,Z4031⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4456 u56 56) u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1091,(R (R Z5405 u20 20) u43 43),Z1091,Z1091⟩,⟨(R u109 Z2314 109),(R Z6424 u108 108),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3258,(R Z7751 u108 108),Z3258,Z3258⟩⟩,⟨⟨(R u76 Z185 76),Z4771,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1369,Z5660,Z1369,Z1369⟩,⟨(R u113 Z2516 113),(R Z6604 u108 108),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3517⟩,⟨⟨(R u65 Z434 65),(R Z5062 u14 14),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1592 93),Z6000,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2720 113),(R Z6853 u99 99),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3822⟩,⟨⟨(R u80 (R u76 Z816 76) 80),(R Z5195 u20 20),(R u80 (R u76 Z816 76) 80),(R u80 (R u76 Z816 76) 80)⟩,⟨(R Z1870 u108 108),(R Z6198 u99 99),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z3021,(R Z7376 u64 64),Z3021,Z3021⟩,(R (R Z4168 u14 14) u43 43)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4543,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u24 Z1154 24),Z5444,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u109 Z2359 109),(R Z6504 u92 92),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R Z3316 u120 120),(R Z7797 u108 108),(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩,⟨⟨(R u102 Z283 102),(R Z4796 u20 20),(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1414,Z5716,Z1414,Z1414⟩,⟨(R u113 Z2550 113),(R Z6644 u108 108),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3614⟩,⟨⟨(R u76 Z499 76),(R (R Z5086 u14 14) u20 20),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1727,(R Z6028 u64 64),Z1727,Z1727⟩,⟨(R (R Z2810 u39 39) u56 56),(R (R Z6991 u64 64) u92 92),(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩,Z3875⟩,⟨⟨(R Z906 u20 20),(R (R Z5264 u56 56) u120 120),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u103 (R (R Z2024 u99 99) u101 101) 103),(R Z6252 u92 92),(R u103 (R (R Z2024 u99 99) u101 101) 103),(R u103 (R (R Z2024 u99 99) u101 101) 103)⟩,⟨Z3045,(R Z7531 u99 99),Z3045,Z3045⟩,(R Z4231 u43 43)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4652 u43 43),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u24 Z1209 24),(R (R Z5504 u56 56) u120 120),(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨(R u109 Z2421 109),Z6538,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3353⟩,⟨⟨Z332,Z4836,Z332,Z332⟩,⟨(R u93 Z1489 93),(R (R (R Z5775 u43 43) u56 56) u120 120),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2588 49),Z6680,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3649⟩,⟨⟨(R u76 Z547 76),(R (R (R Z5123 u14 14) u56 56) u120 120),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R Z1789 u43 43),Z6080,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u113 Z2939 113),Z7091,(R u113 Z2939 113),(R u113 Z2939 113)⟩,Z3990⟩,⟨⟨(R Z960 u20 20),(R Z5317 u20 20),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u109 Z2115 109),(R Z6292 u64 64),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z3072,(R Z7560 u64 64),Z3072,Z3072⟩,(R Z4274 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4366,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1038 u88 88),(R Z5360 u20 20),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R (R Z2237 u99 99) u108 108),Z6396,(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,⟨(R Z3182 u64 64),(R (R Z7726 u64 64) u92 92),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R Z164 u20 20),Z4723,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1328,(R Z5592 u43 43),Z1328,Z1328⟩,⟨(R u49 Z2499 49),(R Z6582 u99 99),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3488⟩,⟨⟨(R u80 Z381 80),Z4887,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R u29 Z1556 29),Z5966,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2668,(R Z6809 u99 99),Z2668,Z2668⟩,Z3764⟩,⟨⟨(R u80 Z755 80),(R Z5177 u14 14),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1836,Z6148,Z1836,Z1836⟩,⟨Z2989,Z7312,Z2989,Z2989⟩,Z4046⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4498 u56 56) u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u24 Z1108 24),Z5418,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u109 Z2320 109),Z6432,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3291,(R Z7767 u64 64),Z3291,Z3291⟩⟩,⟨⟨Z194,Z4777,Z194,Z194⟩,⟨Z1382,Z5669,Z1382,Z1382⟩,⟨Z2522,Z6612,Z2522,Z2522⟩,Z3555⟩,⟨⟨Z455,(R Z5070 u14 14),Z455,Z455⟩,⟨Z1606,Z6008,Z1606,Z1606⟩,⟨Z2752,(R Z6862 u64 64),Z2752,Z2752⟩,Z3847⟩,⟨⟨(R u80 Z827 80),(R Z5205 u20 20),(R u80 Z827 80),(R u80 Z827 80)⟩,⟨(R u102 Z1965 102),(R Z6208 u108 108),(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨Z3029,(R Z7492 u99 99),Z3029,Z3029⟩,(R (R (R Z4176 u14 14) u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4566 u43 43),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1187,(R (R Z5460 u56 56) u120 120),Z1187,Z1187⟩,⟨(R u109 (R u102 Z2363 102) 109),(R Z6514 u92 92),(R u109 (R u102 Z2363 102) 109),(R u109 (R u102 Z2363 102) 109)⟩,⟨Z3320,(R Z7825 u108 108),Z3320,Z3320⟩⟩,⟨⟨(R u102 Z289 102),Z4800,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R (R Z1434 u12 12) u20 20),Z5736,(R (R Z1434 u12 12) u20 20),(R (R Z1434 u12 12) u20 20)⟩,⟨(R u113 Z2554 113),Z6654,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3619⟩,⟨⟨Z503,(R Z5092 u14 14),Z503,Z503⟩,⟨Z1736,Z6046,Z1736,Z1736⟩,⟨(R u103 Z2830 103),(R Z7030 u64 64),(R u103 Z2830 103),(R u103 Z2830 103)⟩,Z3880⟩,⟨⟨Z922,(R Z5271 u43 43),Z922,Z922⟩,⟨(R u103 (R (R Z2029 u99 99) u101 101) 103),(R Z6260 u99 99),(R u103 (R (R Z2029 u99 99) u101 101) 103),(R u103 (R (R Z2029 u99 99) u101 101) 103)⟩,⟨Z3049,(R (R Z7538 u64 64) u99 99),Z3049,Z3049⟩,Z4243⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4668,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1254,Z5514,Z1254,Z1254⟩,⟨(R Z2456 u64 64),Z6546,(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3372⟩,⟨⟨(R u103 Z342 103),Z4844,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u93 Z1493 93),(R (R (R Z5839 u43 43) u56 56) u120 120),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2602 113),Z6696,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3710⟩,⟨⟨(R u76 Z593 76),(R (R (R Z5134 u14 14) u56 56) u120 120),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1820,Z6090,Z1820,Z1820⟩,⟨Z2958,(R (R Z7144 u64 64) u99 99),Z2958,Z2958⟩,Z3996⟩,⟨⟨Z970,(R Z5324 u20 20),Z970,Z970⟩,⟨Z2136,Z6362,Z2136,Z2136⟩,⟨Z3083,(R Z7596 u64 64),Z3083,Z3083⟩,(R (R (R Z4298 u20 20) u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4407 u56 56) u120 120),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1042,(R (R Z5376 u20 20) u43 43),Z1042,Z1042⟩,⟨(R Z2241 u99 99),(R Z6408 u92 92),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R Z3207 u94 94),(R (R Z7734 u99 99) u108 108),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨(R u76 Z172 76),(R Z4751 u14 14),(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R (R Z1354 u92 92) u94 94),Z5614,(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨(R u113 Z2508 113),(R Z6590 u99 99),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3495⟩,⟨⟨(R u80 Z388 80),Z4896,(R u80 Z388 80),(R u80 Z388 80)⟩,⟨(R u29 Z1567 29),Z5980,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R Z2676 u120 120),(R Z6839 u99 99),(R Z2676 u120 120),(R Z2676 u120 120)⟩,Z3794⟩,⟨⟨(R u80 Z805 80),(R (R (R Z5183 u14 14) u56 56) u120 120),(R u80 Z805 80),(R u80 Z805 80)⟩,⟨Z1857,Z6172,Z1857,Z1857⟩,⟨Z2993,(R (R Z7352 u64 64) u92 92),Z2993,Z2993⟩,(R (R Z4126 u14 14) u20 20)⟩⟩,⟨⟨⟨Z35,Z4527,Z35,Z35⟩,⟨Z1128,Z5433,Z1128,Z1128⟩,⟨(R u109 (R Z2328 u101 101) 109),Z6444,(R u109 (R Z2328 u101 101) 109),(R u109 (R Z2328 u101 101) 109)⟩,⟨Z3297,(R (R Z7776 u99 99) u108 108),Z3297,Z3297⟩⟩,⟨⟨(R Z244 u101 101),Z4782,(R Z244 u101 101),(R Z244 u101 101)⟩,⟨Z1402,(R Z5695 u43 43),Z1402,Z1402⟩,⟨(R u49 Z2526 49),Z6624,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3575⟩,⟨⟨(R u76 Z486 76),(R (R Z5074 u14 14) u20 20),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R (R (R Z1654 u88 88) u92 92) u94 94),Z6016,(R (R (R Z1654 u88 88) u92 92) u94 94),(R (R (R Z1654 u88 88) u92 92) u94 94)⟩,⟨(R u102 Z2770 102),(R Z6877 u64 64),(R u102 Z2770 102),(R u102 Z2770 102)⟩,Z3856⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5222,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u102 Z1969 102),Z6216,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z3033,(R (R Z7513 u92 92) u99 99),Z3033,Z3033⟩,Z4204⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4574 u56 56) u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1193,(R Z5488 u43 43),Z1193,Z1193⟩,⟨(R u45 Z2385 45),(R Z6524 u92 92),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3327,(R (R Z7832 u64 64) u108 108),Z3327,Z3327⟩⟩,⟨⟨(R u102 Z293 102),Z4815,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u29 Z1468 29),(R (R Z5743 u56 56) u120 120),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u113 Z2558 113),Z6662,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3635⟩,⟨⟨Z512,(R Z5099 u14 14),Z512,Z512⟩,⟨(R u102 Z1751 102),Z6062,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R Z2835 u120 120),Z7054,(R Z2835 u120 120),(R Z2835 u120 120)⟩,Z3885⟩,⟨⟨Z927,(R (R (R Z5299 u43 43) u56 56) u120 120),Z927,Z927⟩,⟨(R u103 (R u102 Z2057 102) 103),Z6270,(R u103 (R u102 Z2057 102) 103),(R u103 (R u102 Z2057 102) 103)⟩,⟨Z3055,Z7542,Z3055,Z3055⟩,Z4251⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z4680 u43 43) u56 56) u120 120),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1281 93),(R (R Z5538 u56 56) u120 120),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6554,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3385⟩,⟨⟨Z347,Z4852,Z347,Z347⟩,⟨(R u93 Z1497 93),(R (R (R Z5853 u43 43) u56 56) u120 120),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2614 113),(R Z6708 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3730⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R (R Z5144 u14 14) u56 56) u120 120),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1824,Z6102,Z1824,Z1824⟩,⟨Z2968,Z7165,Z2968,Z2968⟩,Z4007⟩,⟨⟨Z981,(R Z5330 u20 20),Z981,Z981⟩,⟨Z2156,Z6370,Z2156,Z2156⟩,⟨(R (R Z3103 u92 92) u108 108),(R (R Z7617 u64 64) u108 108),(R (R Z3103 u92 92) u108 108),(R (R Z3103 u92 92) u108 108)⟩,(R Z4312 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4428,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u93 Z1076 93),(R (R Z5397 u20 20) u43 43),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R (R Z2266 u12 12) u43 43),(R Z6416 u99 99),(R (R Z2266 u12 12) u43 43),(R (R Z2266 u12 12) u43 43)⟩,⟨(R Z3234 u64 64),(R (R Z7740 u64 64) u99 99),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u76 Z176 76),(R Z4765 u14 14),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R (R Z1359 u92 92) u94 94),(R (R Z5649 u56 56) u120 120),(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨(R u113 Z2512 113),(R (R Z6597 u64 64) u99 99),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3501⟩,⟨⟨(R u80 Z397 80),(R (R Z4900 u56 56) u120 120),(R u80 Z397 80),(R u80 Z397 80)⟩,⟨(R u93 Z1581 93),Z5992,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R Z2680 u120 120),(R Z6847 u64 64),(R Z2680 u120 120),(R Z2680 u120 120)⟩,Z3811⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R Z5190 u14 14),(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R (R Z1866 u99 99) u108 108),Z6184,(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,⟨Z2997,(R (R Z7363 u99 99) u108 108),Z2997,Z2997⟩,(R Z4140 u14 14)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4537 u56 56) u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1145 u88 88) u94 94),Z5440,(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨(R u45 Z2335 45),(R Z6496 u92 92),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3312 u120 120),(R Z7789 u99 99),(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩,⟨⟨(R (R Z273 u14 14) u38 38),(R Z4789 u20 20),(R (R Z273 u14 14) u38 38),(R (R Z273 u14 14) u38 38)⟩,⟨(R Z1408 u92 92),(R (R Z5704 u56 56) u120 120),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u49 Z2530 49),(R Z6634 u108 108),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3586⟩,⟨⟨Z495,(R (R Z5081 u14 14) u20 20),Z495,Z495⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6024,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u102 Z2780 102),(R Z6931 u64 64),(R u102 Z2780 102),(R u102 Z2780 102)⟩,Z3866⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5243 u56 56) u120 120),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u102 (R Z1974 u101 101) 102),Z6240,(R u102 (R Z1974 u101 101) 102),(R u102 (R Z1974 u101 101) 102)⟩,⟨Z3038,(R Z7522 u99 99),Z3038,Z3038⟩,Z4216⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4583,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1198 u88 88),(R (R (R Z5495 u43 43) u56 56) u120 120),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z6533 u99 99),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3339,(R Z7847 u64 64),Z3339,Z3339⟩⟩,⟨⟨Z308,Z4831,Z308,Z308⟩,⟨(R u29 Z1473 29),Z5750,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u49 Z2578 49),(R Z6672 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3642⟩,⟨⟨(R u76 Z541 76),(R Z5114 u14 14),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨Z1762,Z6070,Z1762,Z1762⟩,⟨(R u113 Z2927 113),(R Z7086 u99 99),(R u113 Z2927 113),(R u113 Z2927 113)⟩,(R Z3985 u20 20)⟩,⟨⟨Z934,(R (R Z5309 u56 56) u120 120),Z934,Z934⟩,⟨(R u103 Z2063 103),Z6282,(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨Z3062,(R Z7546 u108 108),Z3062,Z3062⟩,(R Z4256 u20 20)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4694 u56 56) u120 120),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u93 Z1293 93),(R Z5566 u43 43),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u80 Z2481 80),Z6564,(R u80 Z2481 80),(R u80 Z2481 80)⟩,Z3424⟩,⟨⟨(R u24 Z359 24),Z4861,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u29 Z1502 29),(R (R Z5864 u56 56) u120 120),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R Z2650 u20 20) u56 56),(R Z6741 u108 108),(R (R Z2650 u20 20) u56 56),(R (R Z2650 u20 20) u56 56)⟩,Z3739⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5150 u14 14),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1828,(R Z6126 u92 92),Z1828,Z1828⟩,⟨Z2976,(R (R Z7247 u64 64) u92 92),Z2976,Z2976⟩,Z4023⟩,⟨⟨Z986,(R Z5338 u20 20),Z986,Z986⟩,⟨Z2182,Z6378,Z2182,Z2182⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7688 u92 92) u99 99),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩,Z4330⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4347 u43 43),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1031,(R Z5353 u20 20),Z1031,Z1031⟩,⟨Z2187,Z6388,Z2187,Z2187⟩,⟨(R Z3179 u64 64),(R (R Z7711 u64 64) u92 92),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z154,(R (R Z4715 u56 56) u120 120),Z154,Z154⟩,⟨Z1322,(R (R Z5582 u56 56) u120 120),Z1322,Z1322⟩,⟨(R u49 Z2494 49),(R (R Z6576 u99 99) u108 108),(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3463⟩,⟨⟨(R u24 Z369 24),Z4884,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1553,Z5954,Z1553,Z1553⟩,⟨Z2662,(R Z6778 u64 64),Z2662,Z2662⟩,Z3760⟩,⟨⟨(R Z746 u16 16),(R (R (R Z5174 u14 14) u56 56) u120 120),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1833,Z6138,Z1833,Z1833⟩,⟨Z2985,Z7285,Z2985,Z2985⟩,(R (R Z4034 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4474,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1095,(R (R (R Z5408 u20 20) u56 56) u120 120),Z1095,Z1095⟩,⟨(R u109 Z2316 109),Z6426,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3260,(R Z7752 u108 108),Z3260,Z3260⟩⟩,⟨⟨Z186,Z4772,Z186,Z186⟩,⟨Z1370,Z5661,Z1370,Z1370⟩,⟨(R u113 Z2517 113),Z6606,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3546⟩,⟨⟨(R u65 Z440 65),(R Z5063 u14 14),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1593 93),(R Z6002 u108 108),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R Z2731 u101 101),(R (R Z6855 u64 64) u99 99),(R Z2731 u101 101),(R Z2731 u101 101)⟩,Z3823⟩,⟨⟨(R u80 (R u76 Z820 76) 80),(R Z5197 u20 20),(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨(R u102 Z1961 102),(R Z6200 u99 99),(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R Z3023 u43 43),(R (R Z7382 u64 64) u108 108),(R Z3023 u43 43),(R Z3023 u43 43)⟩,(R (R (R Z4173 u14 14) u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4547,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u24 Z1155 24),Z5447,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u109 (R u102 Z2360 102) 109),(R (R Z6506 u92 92) u108 108),(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,⟨Z3317,(R (R Z7802 u64 64) u108 108),Z3317,Z3317⟩⟩,⟨⟨Z285,(R Z4797 u20 20),Z285,Z285⟩,⟨Z1417,(R Z5732 u43 43),Z1417,Z1417⟩,⟨(R u113 Z2551 113),(R Z6646 u108 108),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3615⟩,⟨⟨(R u76 Z500 76),(R (R Z5087 u14 14) u20 20),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R Z1733 u38 38),Z6030,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u103 Z2827 103),(R (R Z7008 u64 64) u99 99),(R u103 Z2827 103),(R u103 Z2827 103)⟩,Z3876⟩,⟨⟨(R Z907 u20 20),Z5265,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u103 (R (R Z2025 u99 99) u101 101) 103),Z6254,(R u103 (R (R Z2025 u99 99) u101 101) 103),(R u103 (R (R Z2025 u99 99) u101 101) 103)⟩,⟨Z3046,(R (R Z7532 u99 99) u108 108),Z3046,Z3046⟩,(R Z4232 u43 43)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4659 u56 56) u120 120),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u24 Z1215 24),(R (R Z5505 u56 56) u120 120),(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6540,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3355⟩,⟨⟨(R u103 Z333 103),Z4839,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R u93 Z1490 93),(R Z5776 u43 43),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2589 49),Z6682,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3651⟩,⟨⟨(R u76 Z548 76),(R Z5127 u14 14),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R (R Z1791 u39 39) u43 43),Z6082,(R (R Z1791 u39 39) u43 43),(R (R Z1791 u39 39) u43 43)⟩,⟨Z2942,Z7093,Z2942,Z2942⟩,Z3991⟩,⟨⟨Z967,(R Z5320 u20 20),Z967,Z967⟩,⟨(R u109 Z2116 109),Z6350,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z3075 u64 64),(R (R Z7587 u64 64) u92 92),(R Z3075 u64 64),(R Z3075 u64 64)⟩,(R Z4276 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4384,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z1039 u92 92),(R (R (R Z5369 u20 20) u56 56) u120 120),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R Z2238 u108 108),(R Z6398 u64 64),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3195,(R (R Z7729 u64 64) u92 92),Z3195,Z3195⟩⟩,⟨⟨(R (R Z165 u12 12) u20 20),Z4727,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1330,Z5598,Z1330,Z1330⟩,⟨(R u49 Z2505 49),(R Z6584 u99 99),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3489⟩,⟨⟨Z383,Z4888,Z383,Z383⟩,⟨(R u29 Z1557 29),Z5974,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2669,(R Z6817 u64 64),Z2669,Z2669⟩,Z3765⟩,⟨⟨(R u80 Z759 80),(R (R (R (R Z5179 u14 14) u43 43) u56 56) u120 120),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨Z1837,Z6150,Z1837,Z1837⟩,⟨Z2990,(R Z7313 u108 108),Z2990,Z2990⟩,Z4047⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4500 u56 56) u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u24 Z1111 24),Z5421,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u109 Z2321 109),Z6434,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3293,(R (R Z7769 u99 99) u108 108),Z3293,Z3293⟩⟩,⟨⟨(R u1 Z195 1),Z4779,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1383,Z5690,Z1383,Z1383⟩,⟨(R u49 Z2523 49),Z6616,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3564⟩,⟨⟨Z459,(R Z5071 u14 14),Z459,Z459⟩,⟨(R u24 Z1617 24),Z6010,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R (R Z2757 u38 38) u56 56),(R Z6863 u108 108),(R (R Z2757 u38 38) u56 56),(R (R Z2757 u38 38) u56 56)⟩,Z3852⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5206 u20 20),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u102 Z1966 102),Z6210,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨Z3030,Z7493,Z3030,Z3030⟩,(R Z4180 u14 14)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4567 u43 43),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1190,Z5461,Z1190,Z1190⟩,⟨(R u109 (R u102 Z2364 102) 109),(R Z6516 u92 92),(R u109 (R u102 Z2364 102) 109),(R u109 (R u102 Z2364 102) 109)⟩,⟨Z3323,(R (R Z7826 u64 64) u108 108),Z3323,Z3323⟩⟩,⟨⟨Z290,Z4803,Z290,Z290⟩,⟨(R (R Z1437 u12 12) u20 20),Z5737,(R (R Z1437 u12 12) u20 20),(R (R Z1437 u12 12) u20 20)⟩,⟨(R u113 Z2555 113),Z6656,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3620⟩,⟨⟨Z504,(R Z5095 u14 14),Z504,Z504⟩,⟨(R Z1737 u38 38),Z6048,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2831,(R Z7035 u64 64),Z2831,Z2831⟩,Z3881⟩,⟨⟨Z923,(R (R Z5273 u56 56) u120 120),Z923,Z923⟩,⟨Z2030,Z6262,Z2030,Z2030⟩,⟨Z3050,(R Z7539 u108 108),Z3050,Z3050⟩,Z4244⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4675 u43 43),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u29 Z1255 29),(R Z5526 u43 43),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2457 u16 16),Z6548,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3373⟩,⟨⟨(R u103 Z344 103),(R (R Z4845 u56 56) u120 120),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u93 Z1494 93),(R (R Z5847 u56 56) u120 120),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2603 113),(R Z6698 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3725⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R Z5135 u14 14),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨Z1821,Z6094,Z1821,Z1821⟩,⟨Z2959,(R Z7145 u108 108),Z2959,Z2959⟩,Z3998⟩,⟨⟨Z972,(R Z5325 u20 20),Z972,Z972⟩,⟨Z2150,Z6364,Z2150,Z2150⟩,⟨Z3089,(R (R Z7598 u99 99) u108 108),Z3089,Z3089⟩,(R (R (R Z4300 u20 20) u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4408 u56 56) u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u29 Z1044 29),(R (R (R Z5378 u20 20) u56 56) u120 120),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z2253,Z6410,Z2253,Z2253⟩,⟨(R Z3208 u94 94),(R Z7735 u99 99),(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨Z173,(R Z4753 u14 14),Z173,Z173⟩,⟨(R (R Z1355 u92 92) u94 94),Z5635,(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨(R u113 Z2509 113),(R Z6592 u99 99),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3496⟩,⟨⟨(R u80 Z390 80),Z4897,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨(R u29 Z1568 29),(R Z5986 u92 92),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R Z2677 u120 120),Z6840,(R Z2677 u120 120),(R Z2677 u120 120)⟩,Z3797⟩,⟨⟨(R u80 Z806 80),(R (R (R Z5187 u14 14) u56 56) u120 120),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1860,Z6178,Z1860,Z1860⟩,⟨Z2994,Z7354,Z2994,Z2994⟩,(R (R Z4128 u14 14) u20 20)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4528,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1140,Z5436,Z1140,Z1140⟩,⟨Z2329,(R Z6446 u64 64),Z2329,Z2329⟩,⟨Z3302,(R (R Z7779 u99 99) u108 108),Z3302,Z3302⟩⟩,⟨⟨Z247,Z4783,Z247,Z247⟩,⟨Z1404,(R (R Z5698 u56 56) u120 120),Z1404,Z1404⟩,⟨(R u49 Z2527 49),(R Z6628 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3581⟩,⟨⟨(R u76 Z488 76),(R (R Z5076 u14 14) u20 20),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6018,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u102 Z2777 102),(R Z6882 u64 64),(R u102 Z2777 102),(R u102 Z2777 102)⟩,Z3857⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5224,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u102 (R Z1971 u101 101) 102),Z6224,(R u102 (R Z1971 u101 101) 102),(R u102 (R Z1971 u101 101) 102)⟩,⟨Z3034,(R Z7514 u92 92),Z3034,Z3034⟩,Z4207⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4575 u56 56) u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1195 u88 88),(R (R Z5490 u56 56) u120 120),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u45 Z2386 45),(R Z6526 u92 92),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3328,Z7835,Z3328,Z3328⟩⟩,⟨⟨Z294,(R Z4820 u43 43),Z294,Z294⟩,⟨(R u29 Z1469 29),(R (R Z5747 u56 56) u120 120),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2575,Z6664,Z2575,Z2575⟩,Z3637⟩,⟨⟨Z524,(R Z5100 u14 14),Z524,Z524⟩,⟨Z1753,Z6064,Z1753,Z1753⟩,⟨Z2893,Z7082,Z2893,Z2893⟩,Z3886⟩,⟨⟨Z931,(R (R Z5303 u56 56) u120 120),Z931,Z931⟩,⟨(R u103 (R u102 Z2058 102) 103),Z6272,(R u103 (R u102 Z2058 102) 103),(R u103 (R u102 Z2058 102) 103)⟩,⟨Z3056,Z7543,Z3056,Z3056⟩,Z4252⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4683 u43 43),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u93 Z1286 93),Z5544,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R Z2461 u16 16) u64 64),Z6558,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,Z3413⟩,⟨⟨Z353,Z4854,Z353,Z353⟩,⟨(R u93 Z1498 93),(R (R (R Z5857 u43 43) u56 56) u120 120),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2616 113),(R Z6712 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3732⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z5145 u14 14),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1825,Z6106,Z1825,Z1825⟩,⟨Z2970,(R Z7206 u99 99),Z2970,Z2970⟩,Z4009⟩,⟨⟨Z983,(R Z5333 u20 20),Z983,Z983⟩,⟨Z2157,Z6372,Z2157,Z2157⟩,⟨(R (R Z3104 u92 92) u108 108),Z7625,(R (R Z3104 u92 92) u108 108),(R (R Z3104 u92 92) u108 108)⟩,Z4318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4430,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u93 Z1077 93),(R (R (R Z5399 u20 20) u56 56) u120 120),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u45 Z2297 45),Z6418,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z3235 u64 64),(R Z7741 u108 108),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u76 Z181 76),(R Z4766 u14 14),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1360,Z5653,Z1360,Z1360⟩,⟨(R u113 Z2513 113),(R (R Z6598 u64 64) u99 99),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3503⟩,⟨⟨Z406,Z4901,Z406,Z406⟩,⟨(R u93 Z1582 93),(R Z5994 u99 99),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2681,(R Z6848 u99 99),Z2681,Z2681⟩,Z3813⟩,⟨⟨(R u80 Z813 80),(R Z5191 u14 14),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R Z1867 u99 99),(R Z6192 u92 92),(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨Z2998,(R (R Z7369 u64 64) u99 99),Z2998,Z2998⟩,(R Z4144 u14 14)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4538 u56 56) u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1146 u94 94),Z5441,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R u109 Z2356 109),(R (R Z6498 u92 92) u99 99),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3313,(R (R Z7790 u64 64) u99 99),Z3313,Z3313⟩⟩,⟨⟨(R u102 Z277 102),(R Z4792 u20 20),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R Z1409 u92 92),Z5710,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u49 Z2531 49),(R Z6636 u108 108),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3589⟩,⟨⟨(R u76 Z496 76),(R (R (R Z5082 u14 14) u20 20) u43 43),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6025 u64 64),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2782 u120 120),Z6951,(R Z2782 u120 120),(R Z2782 u120 120)⟩,Z3868⟩,⟨⟨Z883,Z5247,Z883,Z883⟩,⟨(R u102 (R Z1975 u101 101) 102),Z6242,(R u102 (R Z1975 u101 101) 102),(R u102 (R Z1975 u101 101) 102)⟩,⟨Z3042,Z7523,Z3042,Z3042⟩,Z4227⟩⟩,⟨⟨⟨Z87,Z4587,Z87,Z87⟩,⟨(R Z1199 u88 88),(R Z5496 u43 43),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u109 Z2411 109),(R Z6534 u99 99),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3341,(R Z7848 u64 64),Z3341,Z3341⟩⟩,⟨⟨(R Z323 u39 39),Z4833,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u29 Z1475 29),Z5751,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u49 Z2579 49),Z6674,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3644⟩,⟨⟨(R u76 Z542 76),(R Z5117 u14 14),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R (R Z1786 u39 39) u43 43),(R Z6074 u108 108),(R (R Z1786 u39 39) u43 43),(R (R Z1786 u39 39) u43 43)⟩,⟨(R u113 Z2928 113),Z7087,(R u113 Z2928 113),(R u113 Z2928 113)⟩,(R Z3986 u20 20)⟩,⟨⟨Z936,Z5311,Z936,Z936⟩,⟨(R u102 Z2067 102),Z6284,(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨Z3066,(R Z7550 u108 108),Z3066,Z3066⟩,(R Z4258 u20 20)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4695 u56 56) u120 120),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1299 93),(R (R Z5568 u56 56) u120 120),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z2482 u108 108),(R Z6568 u64 64),(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3427⟩,⟨⟨Z360,(R Z4862 u43 43),Z360,Z360⟩,⟨(R u29 Z1504 29),(R (R Z5865 u56 56) u120 120),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R (R Z2651 u20 20) u56 56),(R Z6747 u64 64),(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩,Z3741⟩,⟨⟨(R u80 Z708 80),(R (R (R Z5153 u14 14) u56 56) u120 120),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨Z1829,(R Z6128 u92 92),Z1829,Z1829⟩,⟨Z2979,(R Z7250 u108 108),Z2979,Z2979⟩,Z4024⟩,⟨⟨Z988,(R Z5339 u20 20),Z988,Z988⟩,⟨(R Z2183 u108 108),Z6380,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7690 u92 92) u108 108),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩,Z4332⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4354 u56 56) u120 120),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z1036 u88 88) u92 92),(R (R Z5357 u20 20) u43 43),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨(R Z2188 u108 108),Z6392,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R Z3180 u64 64),(R (R (R Z7717 u64 64) u92 92) u108 108),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R (R Z162 u12 12) u20 20),(R (R Z4719 u56 56) u120 120),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1323,(R (R Z5583 u56 56) u120 120),Z1323,Z1323⟩,⟨(R u49 Z2496 49),(R Z6578 u99 99),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3465⟩,⟨⟨(R u24 Z372 24),(R (R Z4885 u56 56) u120 120),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R u29 Z1554 29),Z5958,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2663,Z6798,Z2663,Z2663⟩,Z3762⟩,⟨⟨(R Z747 u16 16),(R Z5175 u14 14),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1834,(R Z6142 u108 108),Z1834,Z1834⟩,⟨Z2987,(R Z7291 u64 64),Z2987,Z2987⟩,(R (R Z4035 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4476,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u24 Z1099 24),(R (R (R Z5412 u20 20) u56 56) u120 120),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨(R u109 Z2317 109),Z6428,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3261,(R (R Z7753 u64 64) u108 108),Z3261,Z3261⟩⟩,⟨⟨(R u76 Z187 76),Z4773,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨Z1376,Z5662,Z1376,Z1376⟩,⟨(R u113 Z2518 113),Z6608,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3547⟩,⟨⟨(R u65 Z441 65),(R Z5066 u14 14),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1594 93),(R Z6004 u108 108),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2734,(R Z6856 u108 108),Z2734,Z2734⟩,Z3824⟩,⟨⟨(R u80 (R u76 Z821 76) 80),(R Z5201 u20 20),(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨(R u102 Z1962 102),(R Z6206 u108 108),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨Z3026,Z7390,Z3026,Z3026⟩,(R (R (R Z4174 u14 14) u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4548,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u24 Z1158 24),(R (R Z5450 u56 56) u120 120),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u109 Z2361 109),(R (R Z6508 u92 92) u108 108),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3318,Z7810,Z3318,Z3318⟩⟩,⟨⟨(R u102 Z286 102),(R Z4798 u20 20),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1420,(R (R Z5734 u56 56) u120 120),Z1420,Z1420⟩,⟨(R u113 Z2552 113),(R Z6648 u108 108),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3616⟩,⟨⟨(R u76 Z501 76),(R Z5090 u14 14),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R Z1734 u38 38),Z6034,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2828,(R (R Z7021 u64 64) u108 108),Z2828,Z2828⟩,Z3878⟩,⟨⟨Z920,Z5266,Z920,Z920⟩,⟨(R u103 (R (R Z2026 u99 99) u101 101) 103),Z6256,(R u103 (R (R Z2026 u99 99) u101 101) 103),(R u103 (R (R Z2026 u99 99) u101 101) 103)⟩,⟨Z3047,(R Z7533 u99 99),Z3047,Z3047⟩,(R (R Z4239 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4660 u56 56) u120 120),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u24 (R Z1222 u20 20) 24),Z5507,(R u24 (R Z1222 u20 20) 24),(R u24 (R Z1222 u20 20) 24)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z6542 u108 108),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3357⟩,⟨⟨(R u103 Z336 103),Z4842,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u93 Z1491 93),(R (R Z5783 u56 56) u120 120),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2590 49),Z6684,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3689⟩,⟨⟨Z564,(R Z5131 u14 14),Z564,Z564⟩,⟨Z1818,Z6084,Z1818,Z1818⟩,⟨Z2946,(R (R Z7127 u64 64) u92 92),Z2946,Z2946⟩,Z3992⟩,⟨⟨Z968,(R (R Z5321 u20 20) u43 43),Z968,Z968⟩,⟨(R u109 Z2121 109),Z6352,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3079,(R Z7588 u99 99),Z3079,Z3079⟩,(R (R Z4292 u20 20) u43 43)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4395,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z1040 u88 88) u92 92),(R Z5371 u20 20),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨(R (R Z2239 u99 99) u108 108),(R Z6400 u64 64),(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,⟨Z3205,(R (R Z7731 u64 64) u92 92),Z3205,Z3205⟩⟩,⟨⟨(R (R Z166 u12 12) u20 20),Z4728,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z1341,(R (R Z5604 u56 56) u120 120),Z1341,Z1341⟩,⟨(R u113 Z2506 113),(R Z6586 u99 99),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3491⟩,⟨⟨(R u80 Z384 80),(R (R (R Z4890 u43 43) u56 56) u120 120),(R u80 Z384 80),(R u80 Z384 80)⟩,⟨(R u29 Z1565 29),Z5976,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2674,(R (R Z6830 u92 92) u99 99),Z2674,Z2674⟩,Z3767⟩,⟨⟨Z776,(R (R Z5181 u14 14) u43 43),Z776,Z776⟩,⟨Z1838,Z6154,Z1838,Z1838⟩,⟨Z2991,(R Z7319 u64 64),Z2991,Z2991⟩,(R Z4122 u14 14)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4507,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1114,Z5424,Z1114,Z1114⟩,⟨(R u109 Z2323 109),Z6440,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3294,(R Z7770 u99 99),Z3294,Z3294⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4780 u56 56) u120 120),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1386,Z5692,Z1386,Z1386⟩,⟨(R u49 Z2524 49),Z6618,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3566⟩,⟨⟨(R (R Z480 u12 12) u14 14),(R Z5072 u14 14),(R (R Z480 u12 12) u14 14),(R (R Z480 u12 12) u14 14)⟩,⟨(R (R Z1629 u16 16) u64 64),Z6012,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u102 Z2768 102),(R (R Z6868 u64 64) u108 108),(R u102 Z2768 102),(R u102 Z2768 102)⟩,Z3854⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5207 u20 20),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u102 Z1967 102),Z6212,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨Z3031,(R Z7494 u108 108),Z3031,Z3031⟩,(R Z4184 u14 14)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4568 u43 43),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1191,Z5463,Z1191,Z1191⟩,⟨(R u109 Z2365 109),(R Z6520 u92 92),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3324,(R (R Z7829 u64 64) u108 108),Z3324,Z3324⟩⟩,⟨⟨(R u102 Z291 102),(R (R Z4809 u56 56) u120 120),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R (R Z1438 u12 12) u20 20),(R (R (R Z5739 u43 43) u56 56) u120 120),(R (R Z1438 u12 12) u20 20),(R (R Z1438 u12 12) u20 20)⟩,⟨(R u113 Z2556 113),Z6658,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3632⟩,⟨⟨Z505,(R (R Z5096 u14 14) u43 43),Z505,Z505⟩,⟨(R u102 Z1749 102),Z6050,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R u103 Z2832 103),Z7039,(R u103 Z2832 103),(R u103 Z2832 103)⟩,Z3882⟩,⟨⟨Z924,(R (R Z5294 u56 56) u120 120),Z924,Z924⟩,⟨Z2048,(R Z6266 u108 108),Z2048,Z2048⟩,⟨Z3051,Z7540,Z3051,Z3051⟩,Z4247⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4676 u43 43),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u29 Z1266 29),(R (R Z5528 u56 56) u120 120),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6550,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3375⟩,⟨⟨(R u103 Z345 103),Z4846,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u93 Z1495 93),(R (R Z5848 u56 56) u120 120),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2605 113),Z6702,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3726⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R Z5136 u14 14),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨Z1822,(R Z6098 u64 64),Z1822,Z1822⟩,⟨Z2962,Z7146,Z2962,Z2962⟩,Z4002⟩,⟨⟨Z979,(R Z5327 u20 20),Z979,Z979⟩,⟨Z2151,(R Z6366 u99 99),Z2151,Z2151⟩,⟨(R (R Z3101 u92 92) u108 108),(R (R Z7604 u64 64) u99 99),(R (R Z3101 u92 92) u108 108),(R (R Z3101 u92 92) u108 108)⟩,(R Z4310 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4418,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1065,(R Z5379 u20 20),Z1065,Z1065⟩,⟨Z2254,Z6412,Z2254,Z2254⟩,⟨(R Z3209 u94 94),(R Z7738 u99 99),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨Z174,(R Z4761 u14 14),Z174,Z174⟩,⟨(R (R Z1356 u92 92) u94 94),(R (R (R Z5639 u43 43) u56 56) u120 120),(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨(R u113 Z2510 113),(R Z6594 u99 99),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3498⟩,⟨⟨Z392,(R (R Z4898 u56 56) u120 120),Z392,Z392⟩,⟨(R u29 Z1569 29),(R Z5988 u92 92),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨Z2678,(R Z6841 u108 108),Z2678,Z2678⟩,Z3799⟩,⟨⟨(R u80 (R u76 Z808 76) 80),(R (R (R Z5188 u14 14) u56 56) u120 120),(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨Z1863,Z6180,Z1863,Z1863⟩,⟨Z2995,(R Z7355 u108 108),Z2995,Z2995⟩,(R Z4130 u14 14)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4531 u43 43),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1142 u88 88) u94 94),Z5438,(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨(R u45 Z2330 45),(R Z6448 u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3303,(R (R Z7780 u99 99) u108 108),Z3303,Z3303⟩⟩,⟨⟨(R Z270 u38 38),(R Z4785 u20 20),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1406,(R (R Z5702 u56 56) u120 120),Z1406,Z1406⟩,⟨(R u49 Z2528 49),(R Z6630 u108 108),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3582⟩,⟨⟨(R u76 Z489 76),(R (R Z5077 u14 14) u20 20),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6020,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2778,(R Z6894 u108 108),Z2778,Z2778⟩,Z3860⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5228,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u102 (R Z1972 u101 101) 102),Z6228,(R u102 (R Z1972 u101 101) 102),(R u102 (R Z1972 u101 101) 102)⟩,⟨Z3035,(R (R Z7515 u92 92) u108 108),Z3035,Z3035⟩,Z4211⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4576 u56 56) u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1196 u88 88),Z5492,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u45 Z2398 45),(R Z6528 u92 92),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3331,Z7844,Z3331,Z3331⟩⟩,⟨⟨Z300,(R (R Z4822 u56 56) u120 120),Z300,Z300⟩,⟨(R u29 Z1471 29),(R (R Z5748 u56 56) u120 120),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u49 Z2576 49),Z6666,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3639⟩,⟨⟨(R Z533 u12 12),(R Z5101 u14 14),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u102 Z1756 102),(R Z6066 u99 99),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u49 Z2895 49),(R Z7084 u92 92),(R u49 Z2895 49),(R u49 Z2895 49)⟩,(R Z3978 u14 14)⟩,⟨⟨Z932,(R (R Z5307 u56 56) u120 120),Z932,Z932⟩,⟨(R u103 (R u102 Z2060 102) 103),Z6274,(R u103 (R u102 Z2060 102) 103),(R u103 (R u102 Z2060 102) 103)⟩,⟨Z3060,Z7544,Z3060,Z3060⟩,(R Z4254 u20 20)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4684 u43 43),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u93 Z1287 93),(R Z5545 u43 43),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u80 Z2470 80),Z6560,(R u80 Z2470 80),(R u80 Z2470 80)⟩,Z3417⟩,⟨⟨Z354,(R (R Z4855 u56 56) u120 120),Z354,Z354⟩,⟨(R (R u93 Z1499 93) u94 94),(R (R (R Z5858 u43 43) u56 56) u120 120),(R (R u93 Z1499 93) u94 94),(R (R u93 Z1499 93) u94 94)⟩,⟨(R Z2626 u99 99),(R Z6724 u108 108),(R Z2626 u99 99),(R Z2626 u99 99)⟩,Z3733⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z5146 u14 14),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1826,Z6114,Z1826,Z1826⟩,⟨Z2973,Z7207,Z2973,Z2973⟩,Z4010⟩,⟨⟨Z984,(R (R (R Z5336 u20 20) u56 56) u120 120),Z984,Z984⟩,⟨Z2171,(R Z6374 u108 108),Z2171,Z2171⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7626 u64 64),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩,Z4319⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4432,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u93 Z1082 93),(R Z5401 u20 20),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u45 Z2312 45),Z6420,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3242,(R Z7747 u64 64),Z3242,Z3242⟩⟩,⟨⟨(R u76 Z182 76),(R Z4767 u14 14),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1363,Z5656,Z1363,Z1363⟩,⟨(R u113 Z2514 113),(R (R Z6600 u64 64) u99 99),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3505⟩,⟨⟨(R u1 Z408 1),Z4902,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1583 93),(R Z5996 u99 99),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2682 49),(R (R Z6849 u99 99) u108 108),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3818⟩,⟨⟨(R u80 (R u76 Z814 76) 80),(R Z5192 u14 14),(R u80 (R u76 Z814 76) 80),(R u80 (R u76 Z814 76) 80)⟩,⟨(R (R Z1868 u99 99) u108 108),Z6194,(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨Z2999,(R Z7370 u108 108),Z2999,Z2999⟩,(R Z4152 u14 14)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4539 u56 56) u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1147 u88 88) u94 94),Z5442,(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨(R u109 (R u102 Z2357 102) 109),(R (R Z6500 u92 92) u99 99),(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,⟨(R Z3314 u120 120),(R (R Z7793 u64 64) u99 99),(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩,⟨⟨Z281,(R (R Z4793 u20 20) u43 43),Z281,Z281⟩,⟨(R Z1410 u92 92),(R (R Z5713 u56 56) u120 120),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u49 Z2532 49),(R Z6638 u108 108),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3591⟩,⟨⟨(R u76 Z497 76),(R (R (R (R Z5084 u14 14) u20 20) u56 56) u120 120),(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6026 u64 64),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2787,(R Z6958 u64 64),Z2787,Z2787⟩,Z3873⟩,⟨⟨(R Z904 u20 20),(R (R Z5254 u56 56) u120 120),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u103 Z2013 103),Z6244,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z3043,(R Z7524 u108 108),Z3043,Z3043⟩,Z4228⟩⟩,⟨⟨⟨Z88,Z4588,Z88,Z88⟩,⟨(R u24 Z1203 24),(R (R Z5499 u56 56) u120 120),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z6535 u99 99),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3351⟩,⟨⟨Z329,(R (R Z4834 u56 56) u120 120),Z329,Z329⟩,⟨(R u29 Z1476 29),Z5752,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u49 Z2586 49),Z6676,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3645⟩,⟨⟨(R u76 Z545 76),(R Z5120 u14 14),(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R (R Z1787 u39 39) u43 43),(R Z6076 u108 108),(R (R Z1787 u39 39) u43 43),(R (R Z1787 u39 39) u43 43)⟩,⟨(R u113 Z2933 113),(R Z7088 u108 108),(R u113 Z2933 113),(R u113 Z2933 113)⟩,(R Z3987 u20 20)⟩,⟨⟨(R Z957 u20 20),(R Z5313 u20 20),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u102 Z2069 102),Z6286,(R u102 Z2069 102),(R u102 Z2069 102)⟩,⟨Z3067,(R (R Z7551 u64 64) u108 108),Z3067,Z3067⟩,(R Z4264 u20 20)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4696 u56 56) u120 120),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1304,(R (R (R Z5573 u43 43) u56 56) u120 120),Z1304,Z1304⟩,⟨(R u49 Z2490 49),(R Z6570 u99 99),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3430⟩,⟨⟨(R u24 Z363 24),(R (R Z4864 u56 56) u120 120),(R u24 Z363 24),(R u24 Z363 24)⟩,⟨(R u29 Z1505 29),(R (R Z5869 u56 56) u120 120),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R Z2652 u20 20),(R Z6763 u64 64),(R Z2652 u20 20),(R Z2652 u20 20)⟩,Z3756⟩,⟨⟨(R Z722 u94 94),(R Z5154 u14 14),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1830,Z6130,Z1830,Z1830⟩,⟨Z2982,(R (R Z7258 u99 99) u108 108),Z2982,Z2982⟩,(R Z4027 u43 43)⟩,⟨⟨Z1018,(R Z5342 u20 20),Z1018,Z1018⟩,⟨(R Z2184 u108 108),Z6382,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7696 u64 64) u92 92),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩,Z4342⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26245 ok26245)
