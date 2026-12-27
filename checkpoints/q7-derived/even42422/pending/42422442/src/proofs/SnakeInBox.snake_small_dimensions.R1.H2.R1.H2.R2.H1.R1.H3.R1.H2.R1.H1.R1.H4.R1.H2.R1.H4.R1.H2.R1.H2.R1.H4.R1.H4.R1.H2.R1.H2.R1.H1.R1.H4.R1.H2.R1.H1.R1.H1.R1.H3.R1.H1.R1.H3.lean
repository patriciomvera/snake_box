import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s26469 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375485) (lf 57349) (lf 57349)) (node (lf 100617059360903) (lf 8265105209906579554348) (lf 100617059360903) (lf 100617059360903)) (node (lf 97926681115941660810297348) (lf 140754334302278) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1941613) (lf 1153030368069730352) (lf 1941613) (lf 1941613))) (node (node (lf 9740205143286557491204) (lf 13423370312) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 61026184060943) (lf 1062934733338279944) (lf 61026184060943) (lf 61026184060943)) (node (lf 7449747471) (lf 8707691939896383438856) (lf 7449747471) (lf 7449747471)) (node (lf 13798732086116386390070) (lf 129756331606096) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 14161191059) (lf 123151745384515) (lf 14161191059) (lf 14161191059)) (node (lf 65424767508519) (lf 1130500273559961622) (lf 65424767508519) (lf 65424767508519)) (node (lf 761883) (lf 101165002326036) (lf 761883) (lf 761883)) (lf 3449251)) (node (node (lf 84122774184073) (lf 139649520484396) (lf 84122774184073) (lf 84122774184073)) (node (lf 2056363) (lf 140748629696550) (lf 2056363) (lf 2056363)) (node (lf 1990885) (lf 1071964470836232224) (lf 1990885) (lf 1990885)) (lf 3522881))) (node (node (node (lf 1335443) (lf 10201096216) (lf 1335443) (lf 1335443)) (node (lf 12416491657) (lf 819754093328646196) (lf 12416491657) (lf 12416491657)) (node (lf 1035945575462789314) (lf 15973179502) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 8523735087) (lf 1153052358302613552) (lf 8523735087) (lf 8523735087))) (node (node (lf 1646729) (lf 819749701120606252) (lf 1646729) (lf 1646729)) (node (lf 1450033) (lf 16845471756) (lf 1450033) (lf 1450033)) (node (lf 15101206729) (lf 135249057988616) (lf 15101206729) (lf 15101206729)) (node (lf 17249001717) (lf 135255903092846) (lf 17249001717) (lf 17249001717))) (node (node (lf 117108257235091) (lf 116558433779736) (lf 117108257235091) (lf 117108257235091)) (node (lf 1515577) (lf 91269867290656) (lf 1515577) (lf 1515577)) (node (lf 2056395) (lf 6494001593950499291158) (lf 2056395) (lf 2056395)) (lf 3424537)) (node (node (lf 85837127663781805736280084) (lf 123157382692916) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12953559197) (lf 1130534360165761072) (lf 12953559197) (lf 12953559197)) (node (lf 7047258149) (lf 140753058463776) (lf 7047258149) (lf 7047258149)) (lf 3408207))) (node (node (node (lf 13221568645) (lf 774708756574732316) (lf 13221568645) (lf 13221568645)) (node (lf 11611234443) (lf 8265042170506912530496) (lf 11611234443) (lf 11611234443)) (node (lf 12101424440460528091144) (lf 1071986461069115419) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 7449747505) (lf 9003074058645175894072) (lf 7449747505) (lf 7449747505))) (node (node (lf 9887797121270128132100) (lf 900827139535339566) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 3691421747) (lf 1130504671069667342) (lf 3691421747) (lf 3691421747)) (node (lf 12544200348022960848916) (lf 114358605185036) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 2056435)) (node (node (lf 7822230218758660702340) (lf 100066027552796) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1515703) (lf 17181925408) (lf 1515703) (lf 1515703)) (node (lf 14832803997) (lf 17181098006) (lf 14832803997) (lf 14832803997)) (lf 3211559)) (node (node (lf 303139) (lf 117661166649416) (lf 303139) (lf 303139)) (node (lf 17114325175) (lf 1130534360702631992) (lf 17114325175) (lf 17114325175)) (node (lf 1892455) (lf 129753378816036) (lf 1892455) (lf 1892455)) (lf 3490139))) (node (node (node (lf 4764917767) (lf 11543273516) (lf 4764917767) (lf 4764917767)) (node (lf 130303739125925) (lf 138005084799003) (lf 130303739125925) (lf 130303739125925)) (node (lf 630859) (lf 936823494652723208) (lf 630859) (lf 630859)) (node (lf 9224480056519836713138) (lf 8781695121958818873412) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 11879440521) (lf 105558217089088) (lf 11879440521) (lf 11879440521)) (node (lf 93089501971846011145191444) (lf 882790749048438804) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 47834326425623) (lf 8781695092272004923406) (lf 47834326425623) (lf 47834326425623)) (lf 9445881521099734106334)) (node (node (lf 963870386017198226) (lf 8265006121918684200988) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 516139) (lf 891803996086911014) (lf 516139) (lf 516139)) (node (lf 12986944728738600452128) (lf 1071947978161569824) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3506485)) (node (node (lf 99517413499013) (lf 810742496027377708) (lf 99517413499013) (lf 99517413499013)) (node (lf 1153027620231151800) (lf 1107993270875504708) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16040911015) (lf 127554489745446) (lf 16040911015) (lf 16040911015)) (lf 3309929)))) (node (node (node (node (lf 1106053) (lf 3473789) (lf 1106053) (lf 1106053)) (node (lf 12416508069) (lf 7379517380278345973806) (lf 12416508069) (lf 12416508069)) (node (lf 1026937276696404162) (lf 1044949473161969744) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 892973) (lf 8781587024572645507120) (lf 892973) (lf 892973))) (node (node (lf 1122439) (lf 14227767363) (lf 1122439) (lf 1122439)) (node (lf 91277957943850287122169894) (lf 1130538755527983112) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 12322920488879407054862) (lf 1153029265873731592) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 16577880247) (lf 17181573200) (lf 16577880247) (lf 16577880247))) (node (node (lf 1220629) (lf 139651063988300) (lf 1220629) (lf 1220629)) (node (lf 65424633159703) (lf 10066550806) (lf 65424633159703) (lf 65424633159703)) (node (lf 1827037) (lf 129752305074196) (lf 1827037) (lf 1827037)) (lf 3178761)) (node (node (lf 101165338640532) (lf 109962840309806) (lf 101165338640532) (lf 101165338640532)) (node (lf 4362575925) (lf 891809493645049904) (lf 4362575925) (lf 4362575925)) (node (lf 1990887) (lf 1044949469739221024) (lf 1990887) (lf 1990887)) (lf 3293509))) (node (node (node (lf 872488965) (lf 819744752580083736) (lf 872488965) (lf 872488965)) (node (lf 15637881009) (lf 7896071253637961613364) (lf 15637881009) (lf 15637881009)) (node (lf 1035945575395639430) (lf 16510050422) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 140203773452463) (lf 8707755016679445807160) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 5033271307) (lf 900827139401121836) (lf 5033271307) (lf 5033271307)) (node (lf 4362477613) (lf 1071941932861472780) (lf 4362477613) (lf 4362477613)) (node (lf 14430150867) (lf 9003074032256896827400) (lf 14430150867) (lf 14430150867)) (node (lf 17249001657) (lf 1153051262549065832) (lf 17249001657) (lf 17249001657))) (node (node (lf 86321931657349) (lf 8264916047727113371672) (lf 86321931657349) (lf 86321931657349)) (node (lf 35737953542169) (lf 138000520839200) (lf 35737953542169) (lf 35737953542169)) (node (lf 6510321749) (lf 96767089967126) (lf 6510321749) (lf 6510321749)) (lf 3473693)) (node (node (lf 846763051944411276) (lf 12214435894) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 864795044384964764) (lf 140749299908635) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 7852564517) (lf 91270471270436) (lf 7852564517) (lf 7852564517)) (lf 3391829))) (node (node (node (lf 11074183301) (lf 810737553593761820) (lf 11074183301) (lf 11074183301)) (node (lf 15771984011) (lf 8265096213702441074752) (lf 15771984011) (lf 15771984011)) (node (lf 128107132035271) (lf 1130537662727225452) (lf 128107132035271) (lf 128107132035271)) (node (lf 7047094321) (lf 108864805060676) (lf 7047094321) (lf 7047094321))) (node (node (lf 10537246853) (lf 1144021519413788718) (lf 10537246853) (lf 10537246853)) (node (lf 12282388627) (lf 936833944174329870) (lf 12282388627) (lf 12282388627)) (node (lf 134704470319253) (lf 1153049057351761932) (lf 134704470319253) (lf 134704470319253)) (lf 208914994659388)) (node (node (lf 47832447000599) (lf 116558702215196) (lf 47832447000599) (lf 47832447000599)) (node (lf 12953526453) (lf 891802896575283236) (lf 12953526453) (lf 12953526453)) (node (lf 794719) (lf 1153051257046138902) (lf 794719) (lf 794719)) (lf 3326247)) (node (node (lf 1400995) (lf 14362001484) (lf 1400995) (lf 1400995)) (node (lf 35738221944865) (lf 936856485035114564) (lf 35738221944865) (lf 35738221944865)) (node (lf 7986864231) (lf 17181212708) (lf 7986864231) (lf 7986864231)) (lf 3408225))) (node (node (node (lf 11208302727) (lf 13087653934) (lf 11208302727) (lf 11208302727)) (node (lf 130303739076749) (lf 1130493675550572552) (lf 130303739076749) (lf 130303739076749)) (node (lf 42336231399437) (lf 1071931485487104008) (lf 42336231399437) (lf 42336231399437)) (node (lf 7852564533) (lf 114362497499206) (lf 7852564533) (lf 7852564533))) (node (node (lf 14026907785) (lf 1144019869408149568) (lf 14026907785) (lf 14026907785)) (node (lf 101716973625493) (lf 10403086356) (lf 101716973625493) (lf 101716973625493)) (node (lf 12618104422856248672278) (lf 738671705165398036) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 17249067233)) (node (node (lf 1253401) (lf 8265096193911231774748) (lf 1253401) (lf 1253401)) (node (lf 1548467) (lf 11141341222) (lf 1548467) (lf 1548467)) (node (lf 1585320401323032608) (lf 1044931877552914464) (lf 1585320401323032608) (lf 1585320401323032608)) (lf 3522871)) (node (node (lf 1368103) (lf 9371756731943835041836) (lf 1368103) (lf 1368103)) (node (lf 1597507) (lf 1130517868967493702) (lf 1597507) (lf 1597507)) (node (lf 9076870068535266164902) (lf 17181229094) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3457393)))) (node (node (node (node (lf 1597573) (lf 3383707) (lf 1597573) (lf 1597573)) (node (lf 11879637129) (lf 9371810776238875213870) (lf 11879637129) (lf 11879637129)) (node (lf 1026937276495052932) (lf 1098992668690514000) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 130307833233580) (lf 134152230699056) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 10268778629) (lf 15033172035) (lf 10268778629) (lf 10268778629)) (node (lf 105015105872015) (lf 85221546655756) (lf 105015105872015) (lf 105015105872015)) (node (lf 6510223437) (lf 1153030365385375752) (lf 6510223437) (lf 6510223437)) (node (lf 16577781943) (lf 9003074071839315427408) (lf 16577781943) (lf 16577781943))) (node (node (lf 29139004497941) (lf 85772107743256) (lf 29139004497941) (lf 29139004497941)) (node (lf 101717107859607) (lf 1130531059885998102) (lf 101717107859607) (lf 101717107859607)) (node (lf 1810587) (lf 936831191234117654) (lf 1810587) (lf 1810587)) (lf 3326217)) (node (node (lf 237595) (lf 123156980039726) (lf 237595) (lf 237595)) (node (lf 4094074925) (lf 11812429872) (lf 4094074925) (lf 4094074925)) (node (lf 1925315) (lf 15570108448) (lf 1925315) (lf 1925315)) (lf 3408201))) (node (node (node (lf 2483134469) (lf 954852741401444376) (lf 2483134469) (lf 2483134469)) (node (lf 1044936280432230564) (lf 9371909858729212428340) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 40136939708425) (lf 1062977065811017832) (lf 40136939708425) (lf 40136939708425)) (node (lf 139654017663150) (lf 8781587028970692018232) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 13624270987) (lf 1008900885470511148) (lf 13624270987) (lf 13624270987)) (node (lf 11879702701) (lf 140747891376140) (lf 11879702701) (lf 11879702701)) (node (lf 14430134419) (lf 891789696731185164) (lf 14430134419) (lf 14430134419)) (lf 16443580601)) (node (node (lf 117108257235077) (lf 8264961083723387158552) (lf 117108257235077) (lf 117108257235077)) (node (lf 106115288719541) (lf 138001997414432) (lf 106115288719541) (lf 106115288719541)) (node (lf 6241820749) (lf 7674674279463350894614) (lf 6241820749) (lf 6241820749)) (lf 3244321)) (node (node (lf 8117414155484147122316) (lf 109964048269376) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8523358271) (lf 891813891691561016) (lf 8523358271) (lf 8523358271)) (node (lf 15638241477) (lf 8707691955289546227748) (lf 15638241477) (lf 15638241477)) (lf 3408215))) (node (node (node (lf 1105927) (lf 107212853313564) (lf 1105927) (lf 1105927)) (node (lf 26941055082509) (lf 9371954901322555981888) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912455598217) (lf 140754334629998) (lf 114912455598217) (lf 114912455598217)) (node (lf 1657384043480219696) (lf 8560226106682844512324) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 774704907278172292) (lf 954862087988478004) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 31339638579237) (lf 1062934733740933134) (lf 31339638579237) (lf 31339638579237)) (node (lf 1098999269653364932) (lf 8781388847497343172622) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 1720444884563640414)) (node (node (lf 118207768879251) (lf 6641602571436743295004) (lf 118207768879251) (lf 118207768879251)) (node (lf 12953526425) (lf 1044925283906158628) (lf 12953526425) (lf 12953526425)) (node (lf 1040479) (lf 828752495148040224) (lf 1040479) (lf 1040479)) (lf 3506477)) (node (node (lf 10773348923200854310916) (lf 123159530176596) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 11806208975238779568160) (lf 1044942876092203076) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7986798631) (lf 9076590809066900946982) (lf 7986798631) (lf 7986798631)) (lf 3539297))) (node (node (node (lf 13355835527) (lf 12215148598) (lf 13355835527) (lf 13355835527)) (node (lf 8707709976289488486540) (lf 1130504670667014152) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 59928551661581) (lf 1153011673687425032) (lf 59928551661581) (lf 59928551661581)) (node (lf 16443662517) (lf 129755660517446) (lf 16443662517) (lf 16443662517))) (node (node (lf 114358739894408) (lf 963880284506996808) (lf 114358739894408) (lf 114358739894408)) (node (lf 6936804533563976614036) (lf 1062934734143586324) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804116066455) (lf 9932374036) (lf 135804116066455) (lf 135804116066455)) (lf 141304291655872)) (node (node (lf 18143619768329) (lf 98967589650476) (lf 18143619768329) (lf 18143619768329)) (node (lf 1564851) (lf 1062940781927301158) (lf 1564851) (lf 1564851)) (node (lf 140752589668572) (lf 1107982273275625504) (lf 140752589668572) (lf 140752589668572)) (lf 3359035)) (node (node (lf 10847144912193109418018) (lf 8265006130714777223212) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 680003) (lf 1044943975603830854) (lf 680003) (lf 680003)) (node (lf 1908965) (lf 9002839867066505691184) (lf 1908965) (lf 1908965)) (lf 3162487)))) (node (node (node (node (lf 1597575) (lf 3506559) (lf 1597575) (lf 1597575)) (node (lf 15637733513) (lf 8265096203806836424750) (lf 15637733513) (lf 15637733513)) (node (lf 5839052807) (lf 15570526312) (lf 5839052807) (lf 5839052807)) (node (lf 15906668716) (lf 8781695110963702595632) (lf 15906668716) (lf 15906668716))) (node (node (lf 110511187370117) (lf 17047249022) (lf 110511187370117) (lf 110511187370117)) (node (lf 8781442908838841073806) (lf 882790748511567884) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 794705) (lf 127552476479496) (lf 794705) (lf 794705)) (node (lf 140204310323415) (lf 130857722298476) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 46731190509573) (lf 100065759117336) (lf 46731190509573) (lf 46731190509573)) (node (lf 9076653869361651925142) (lf 1130537656955863062) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1826971) (lf 6125057705276382412822) (lf 1826971) (lf 1826971)) (lf 3244301)) (node (node (lf 1269907) (lf 109963242962996) (lf 1269907) (lf 1269907)) (node (lf 499757) (lf 1062946276330831899) (lf 499757) (lf 499757)) (node (lf 1876069) (lf 16509747232) (lf 1876069) (lf 1876069)) (lf 3457357))) (node (node (node (lf 4630814725) (lf 1144003925751349272) (lf 4630814725) (lf 4630814725)) (node (lf 1044936280432214152) (lf 7896161326730020814902) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 57729796874309) (lf 1099005862830047336) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449976913) (lf 17181376568) (lf 7449976913) (lf 7449976913))) (node (node (lf 42333143932939) (lf 810743601377476654) (lf 42333143932939) (lf 42333143932939)) (node (lf 12953460909) (lf 747682759824424974) (lf 12953460909) (lf 12953460909)) (node (lf 46734814781461) (lf 90169349013516) (lf 46734814781461) (lf 46734814781461)) (lf 135256306679992)) (node (node (lf 117110136348821) (lf 8265096191712208519192) (lf 117110136348821) (lf 117110136348821)) (node (lf 12953526455) (lf 2056224) (lf 12953526455) (lf 12953526455)) (node (lf 6241755165) (lf 114359276273686) (lf 6241755165) (lf 6241755165)) (lf 3260709)) (node (node (lf 53330676293657) (lf 123158187999296) (lf 53330676293657) (lf 53330676293657)) (node (lf 12953575607) (lf 16845832248) (lf 12953575607) (lf 12953575607)) (node (lf 15906676901) (lf 1153029267752779812) (lf 15906676901) (lf 15906676901)) (lf 3359067))) (node (node (node (lf 4764803079) (lf 1144000075715338268) (lf 4764803079) (lf 4764803079)) (node (lf 90673421238059478307651620) (lf 9371954913417183887446) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8560226109437932765320) (lf 7305586267904576503816) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16443662547) (lf 130855037943876) (lf 16443662547) (lf 16443662547))) (node (node (lf 11745222791) (lf 864791194952532022) (lf 11745222791) (lf 11745222791)) (node (lf 31339638464533) (lf 738675560972320788) (lf 31339638464533) (lf 31339638464533)) (node (lf 9003002017000365523092) (lf 114358739402766) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 14093884494345342271550)) (node (node (lf 118209782145171) (lf 9371756723147742019612) (lf 118209782145171) (lf 118209782145171)) (node (lf 516157) (lf 140748495478820) (lf 516157) (lf 516157)) (node (lf 1843297) (lf 1071946878649925664) (lf 1843297) (lf 1843297)) (lf 3211569)) (node (node (lf 15369347237) (lf 139653010145376) (lf 15369347237) (lf 15369347237)) (node (lf 141300197728441) (lf 1071964473856475204) (lf 141300197728441) (lf 141300197728441)) (node (lf 15638257863) (lf 1153029267886997542) (lf 15638257863) (lf 15638257863)) (lf 3342691))) (node (node (node (lf 7305658333200028598407) (lf 12885450816) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 26941189349415) (lf 9127026696) (lf 26941189349415) (lf 26941189349415)) (node (lf 100344827939107644646129676) (lf 96766150443016) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1103514964915290292) (lf 17181491270) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 114361021595784) (lf 116553870311491) (lf 114361021595784) (lf 114361021595784)) (node (lf 9002857884217955877012) (lf 1130538756333289492) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1108003719927611542) (lf 1098959680723746836) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3219847)) (node (node (lf 31338296188949) (lf 11543347244) (lf 31338296188949) (lf 31338296188949)) (node (lf 1466539) (lf 1130537658029604902) (lf 1466539) (lf 1466539)) (node (lf 843877) (lf 1062950674377408544) (lf 843877) (lf 843877)) (lf 3350935)) (node (node (lf 11745419399) (lf 954857684640301100) (lf 11745419399) (lf 11745419399)) (node (lf 1728707) (lf 1130534361642156102) (lf 1728707) (lf 1728707)) (node (lf 15906726091) (lf 8707746005082144538672) (lf 15906726091) (lf 15906726091)) (lf 3342711))))) (node (node (node (node (node (lf 155653) (lf 3391869) (lf 155653) (lf 155653)) (node (lf 127005875364007) (lf 9371909854331165917228) (lf 127005875364007) (lf 127005875364007)) (node (lf 97926681115943859833552900) (lf 13959299099) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 893035) (lf 114361021104176) (lf 893035) (lf 893035))) (node (node (lf 1188989885655097350) (lf 622659) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 25841409253391) (lf 1130533257969762312) (lf 25841409253391) (lf 25841409253391)) (node (lf 7449862215) (lf 7674728314962298044424) (lf 7449862215) (lf 7449862215)) (node (lf 13798700558169410289718) (lf 130855843250256) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 12013723795) (lf 123158389325900) (lf 12013723795) (lf 12013723795)) (node (lf 65424767508503) (lf 1130511268676403222) (lf 65424767508503) (lf 65424767508503)) (node (lf 778315) (lf 8707691946493453205524) (lf 778315) (lf 778315)) (lf 3482023)) (node (node (lf 101715094462613) (lf 98967723868206) (lf 101715094462613) (lf 101715094462613)) (node (lf 2056347) (lf 1130504673351368752) (lf 2056347) (lf 2056347)) (node (lf 1876163) (lf 13288128544) (lf 1876163) (lf 1876163)) (lf 3547567))) (node (node (node (lf 1597587) (lf 13087473688) (lf 1597587) (lf 1597587)) (node (lf 15637880997) (lf 8264961099116549947444) (lf 15637880997) (lf 15637880997)) (node (lf 963880284776317062) (lf 16846274670) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 909359) (lf 107764488110136) (lf 909359) (lf 909359))) (node (node (lf 13490135177) (lf 864785697394393132) (lf 13490135177) (lf 13490135177)) (node (lf 35737416622125) (lf 1044920335097200652) (lf 35737416622125) (lf 35737416622125)) (node (lf 15034097864) (lf 17180983304) (lf 15034097864) (lf 15034097864)) (node (lf 16577896681) (lf 17181818990) (lf 16577896681) (lf 16577896681))) (node (node (lf 99516339626131) (lf 117657945423896) (lf 99516339626131) (lf 99516339626131)) (node (lf 35737953558581) (lf 137999849668640) (lf 35737953558581) (lf 35737953558581)) (node (lf 1663131) (lf 7305658333195195957270) (lf 1663131) (lf 1663131)) (lf 3375389)) (node (node (lf 85837127663781805736280076) (lf 139650057355316) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12685058221) (lf 1130537658700693552) (lf 12685058221) (lf 12685058221)) (node (lf 7315693637) (lf 1071986461069115424) (lf 7315693637) (lf 7315693637)) (lf 3457359))) (node (node (node (lf 10000375941) (lf 878296495806578716) (lf 10000375941) (lf 10000375941)) (node (lf 15772000427) (lf 9371846814931498893376) (lf 15772000427) (lf 15772000427)) (node (lf 114912455614661) (lf 1071986464089030764) (lf 114912455614661) (lf 114912455614661)) (node (lf 7315726417) (lf 1153051259327840312) (lf 7315726417) (lf 7315726417))) (node (node (lf 10537246859) (lf 95668450983982) (lf 10537246859) (lf 10537246859)) (node (lf 12282405043) (lf 882790748645785614) (lf 12282405043) (lf 12282405043)) (node (lf 12544308438262509879316) (lf 127552744914956) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 2056427)) (node (node (lf 7822230220957683957892) (lf 105563585773596) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12416639129) (lf 747687708499165220) (lf 12416639129) (lf 12416639129)) (node (lf 123160135106716) (lf 8707908120375079010326) (lf 123160135106716) (lf 123160135106716)) (lf 3227943)) (node (node (lf 319523) (lf 123158724870216) (lf 319523) (lf 319523)) (node (lf 17114325167) (lf 1130538758749208632) (lf 17114325167) (lf 17114325167)) (node (lf 7986815079) (lf 130852890460196) (lf 7986815079) (lf 7986815079)) (lf 3539291))) (node (node (node (lf 4765048839) (lf 13087637548) (lf 4765048839) (lf 4765048839)) (node (lf 97318390243469) (lf 698134917183275016) (lf 97318390243469) (lf 97318390243469)) (node (lf 614411) (lf 9127067656) (lf 614411) (lf 614411)) (node (lf 2007157) (lf 1153049061109858372) (lf 2007157) (lf 2007157))) (node (node (lf 14026924169) (lf 954868685058244672) (lf 14026924169) (lf 14026924169)) (node (lf 93091568025198314593337364) (lf 1130511268542185492) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 65426780905495) (lf 1153049057485979662) (lf 65426780905495) (lf 65426780905495)) (lf 9445881521099733975230)) (node (node (lf 7896026202252887867526) (lf 963856087936237596) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 516123) (lf 1130512369261789222) (lf 516123) (lf 516123)) (node (lf 1585320401457348640) (lf 828759092217905184) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3359031)) (node (node (lf 125906229502117) (lf 7822230229749414133804) (lf 125906229502117) (lf 125906229502117)) (node (lf 1153027620231151792) (lf 1130538759554515012) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 16577781959) (lf 129753513033766) (lf 16577781959) (lf 16577781959)) (lf 3285391)))) (node (node (node (node (lf 1138821) (lf 3506557) (lf 1138821) (lf 1138821)) (node (lf 11208532105) (lf 8264961095818015064110) (lf 11208532105) (lf 11208532105)) (node (lf 954873085387358340) (lf 1062963871671484496) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 7315497005) (lf 127555160834096) (lf 7315497005) (lf 7315497005))) (node (node (lf 13490004103) (lf 14362632278) (lf 13490004103) (lf 13490004103)) (node (lf 91277957943850287122169870) (lf 698136016963354636) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12322920488879407022094) (lf 7674737322161552801800) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 17114783975) (lf 8707908152260916215888) (lf 17114783975) (lf 17114783975))) (node (node (lf 15944596496403) (lf 963886874261880899) (lf 15944596496403) (lf 15944596496403)) (node (lf 93694038668630720082395158) (lf 10403102742) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1810643) (lf 130851816718356) (lf 1810643) (lf 1810643)) (lf 3211529)) (node (node (lf 101165338640520) (lf 11677564974) (lf 101165338640520) (lf 101165338640520)) (node (lf 4362575917) (lf 1130512369932877872) (lf 4362575917) (lf 4362575917)) (node (lf 1892547) (lf 1062963868517138464) (lf 1892547) (lf 1892547)) (lf 3342661))) (node (node (node (lf 1409359877) (lf 864780748853870616) (lf 1409359877) (lf 1409359877)) (node (lf 15637815433) (lf 8265006135112823734324) (lf 15637815433) (lf 15637815433)) (node (lf 1646665) (lf 16846340214) (lf 1646665) (lf 1646665)) (node (lf 139654017663206) (lf 114361557975096) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 80396297311661228071944203) (lf 94568939356204) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 1369129474381430828) (lf 1098963530625744908) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 16309199059) (lf 1153055654153191432) (lf 16309199059) (lf 16309199059)) (node (lf 16577798329) (lf 1153052362060709992) (lf 16577798329) (lf 16577798329))) (node (node (lf 99516339658901) (lf 8264925054926368129048) (lf 99516339658901) (lf 99516339658901)) (node (lf 1405158271937331252) (lf 107762541953056) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 6510321741) (lf 8707655918795945803798) (lf 6510321741) (lf 6510321741)) (lf 3490077)) (node (node (lf 990878240020267148) (lf 117659958689846) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1564735) (lf 140749300785200) (lf 1564735) (lf 1564735)) (node (lf 6778560549) (lf 6789194542823244169252) (lf 6778560549) (lf 6778560549)) (lf 3424597))) (node (node (node (lf 13221666949) (lf 864780749122306076) (lf 13221666949) (lf 13221666949)) (node (lf 1417261) (lf 9371900858127027437632) (lf 1417261) (lf 1417261)) (node (lf 114912455614601) (lf 140753326931995) (lf 114912455614601) (lf 114912455614601)) (node (lf 1657385143260479568) (lf 8707755023276515573828) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 11610988677) (lf 819754099167117364) (lf 11610988677) (lf 11610988677)) (node (lf 16308953267) (lf 10403037198) (lf 16308953267) (lf 16308953267)) (node (lf 134705007206597) (lf 9529720846) (lf 134705007206597) (lf 134705007206597)) (lf 208914457788476)) (node (node (lf 47832446984211) (lf 117658213859356) (lf 47832446984211) (lf 47832446984211)) (node (lf 12416622745) (lf 1130512369127571492) (lf 12416622745) (lf 12416622745)) (node (lf 8523620447) (lf 1153052356557783062) (lf 8523620447) (lf 8523620447)) (lf 3375405)) (node (node (lf 1466531) (lf 15033172044) (lf 1466531) (lf 1466531)) (node (lf 35737953509409) (lf 13153894427) (lf 35737953509409) (lf 35737953509409)) (node (lf 7449927751) (lf 9003074047650059616292) (lf 7449927751) (lf 7449927751)) (lf 3473761))) (node (node (node (lf 13355786375) (lf 12080930868) (lf 13355786375) (lf 13355786375)) (node (lf 6936768500368374268044) (lf 1130494775062216712) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 59928820162629) (lf 140746615422984) (lf 59928820162629) (lf 59928820162629)) (node (lf 7852433461) (lf 8560226107782356140102) (lf 7852433461) (lf 7852433461))) (node (node (lf 14027202701) (lf 1144019866924638272) (lf 14027202701) (lf 14027202701)) (node (lf 134702591025317) (lf 16845537300) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804116164807) (lf 792714901499150356) (lf 135804116164807) (lf 135804116164807)) (lf 17249067201)) (node (node (lf 18143619768341) (lf 9371909845535072895004) (lf 18143619768341) (lf 18143619768341)) (node (lf 1548459) (lf 16845684774) (lf 1548459) (lf 1548459)) (node (lf 141302345490641) (lf 1062946276330831904) (lf 141302345490641) (lf 141302345490641)) (lf 3178809)) (node (node (lf 30239724199943) (lf 819749695282135084) (lf 30239724199943) (lf 30239724199943)) (node (lf 565315) (lf 13288128539) (lf 565315) (lf 565315)) (node (lf 1908841) (lf 8781695105466144456742) (lf 1908841) (lf 1908841)) (lf 3482023)))) (node (node (node (node (lf 1138823) (lf 3408255) (lf 1138823) (lf 1138823)) (node (lf 15637815463) (lf 8265042160611307880494) (lf 15637815463) (lf 15637815463)) (node (lf 1630279) (lf 1130537660848177232) (lf 1630279) (lf 1630279)) (node (lf 130307833233580) (lf 135251742343216) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 1122437) (lf 15033983072) (lf 1122437) (lf 1122437)) (node (lf 131403384938639) (lf 738675560435449868) (lf 131403384938639) (lf 131403384938639)) (node (lf 663629) (lf 114358336749576) (lf 663629) (lf 663629)) (node (lf 16577650871) (lf 129757942218856) (lf 16577650871) (lf 16577650871))) (node (node (lf 46731190542357) (lf 94568200896536) (lf 46731190542357) (lf 46731190542357)) (node (lf 135801968320663) (lf 1130533258909286422) (lf 135801968320663) (lf 135801968320663)) (node (lf 1827027) (lf 10066591766) (lf 1827027) (lf 1827027)) (lf 3490059)) (node (node (lf 221203) (lf 139649654702126) (lf 221203) (lf 221203)) (node (lf 4094074909) (lf 16845766704) (lf 4094074909) (lf 4094074909)) (node (lf 1925283) (lf 15838576672) (lf 1925283) (lf 1925283)) (lf 3375437))) (node (node (node (lf 4630618117) (lf 963859940656201752) (lf 4630618117) (lf 4630618117)) (node (lf 1044931881714614408) (lf 9371954894725486215220) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 57729796874311) (lf 1130533264412213352) (lf 57729796874311) (lf 57729796874311)) (node (lf 139654017630382) (lf 127555697705016) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 13624500363) (lf 1008913530458210348) (lf 13624500363) (lf 13624500363)) (node (lf 12953460911) (lf 698139315632504846) (lf 12953460911) (lf 12953460911)) (node (lf 8929188018558074372242) (lf 1062926485121400844) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 17248886969)) (node (node (lf 117110136316053) (lf 7379562404179991855128) (lf 117110136316053) (lf 117110136316053)) (node (lf 12416639157) (lf 114359611818016) (lf 12416639157) (lf 12416639157)) (node (lf 761941) (lf 101165136543766) (lf 761941) (lf 761941)) (lf 3178789)) (node (node (lf 35736342732825) (lf 12885524544) (lf 35736342732825) (lf 35736342732825)) (node (lf 4228309039) (lf 1130512370469748792) (lf 4228309039) (lf 4228309039)) (node (lf 15638241445) (lf 9076626836764408348708) (lf 15638241445) (lf 15638241445)) (lf 3424599))) (node (node (node (lf 1006706695) (lf 954852741669879836) (lf 1006706695) (lf 1006706695)) (node (lf 59926672416805) (lf 1008916274136842312) (lf 59926672416805) (lf 59926672416805)) (node (lf 128106595131529) (lf 81372987424776) (lf 128106595131529) (lf 128106595131529)) (node (lf 7986913395) (lf 8707800059272789360708) (lf 7986913395) (lf 7986913395))) (node (node (lf 1171471) (lf 1008905279020490804) (lf 1171471) (lf 1171471)) (node (lf 64325255864371) (lf 1071941932995690510) (lf 64325255864371) (lf 64325255864371)) (node (lf 990909030104334484) (lf 107761669537806) (lf 990909030104334484) (lf 990909030104334484)) (lf 1720444884563640382)) (node (node (lf 100615582834823) (lf 774704902915325980) (lf 100615582834823) (lf 100615582834823)) (node (lf 1581241) (lf 1062939682415673380) (lf 1581241) (lf 1581241)) (node (lf 15101321431) (lf 891802890870751264) (lf 15101321431) (lf 15101321431)) (lf 3359023)) (node (node (lf 10773348927598900822020) (lf 139652204838996) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 11806208975238779502624) (lf 1130531062973005892) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 6912794663) (lf 1153018272770555942) (lf 6912794663) (lf 6912794663)) (lf 3162467))) (node (node (node (lf 11208417415) (lf 12214362166) (lf 11208417415) (lf 11208417415)) (node (lf 8707709974640019669132) (lf 882790748243132424) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100344827939109294114947140) (lf 7305658325498614562824) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16443547861) (lf 130855172161606) (lf 16443547861) (lf 16443547861))) (node (node (lf 936845489046913160) (lf 1008916280780783688) (lf 936845489046913160) (lf 936845489046913160)) (node (lf 9002857885867424759972) (lf 1071941933398343700) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1108007568553951430) (lf 1044916484389994516) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3162371)) (node (node (lf 31338296188951) (lf 100067101294636) (lf 31338296188951) (lf 31338296188951)) (node (lf 1564843) (lf 1130533259983028262) (lf 1564843) (lf 1564843)) (node (lf 1153045214564942032) (lf 140749299908640) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3391803)) (node (node (lf 10847144907794593103878) (lf 9371810775139363586092) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1614019) (lf 1130531063107223622) (lf 1614019) (lf 1614019)) (node (lf 1908937) (lf 9076626843361478115376) (lf 1908937) (lf 1908937)) (lf 3211639)))) (node (node (node (node (lf 1204363) (lf 3539327) (lf 1204363) (lf 1204363)) (node (lf 12416589989) (lf 9371909855430677545006) (lf 12416589989) (lf 12416589989)) (node (lf 98531217821732469624815622) (lf 16846225512) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1957999) (lf 1153049059767681072) (lf 1957999) (lf 1957999))) (node (node (lf 13490004101) (lf 783720904101576748) (lf 13490004101) (lf 13490004101)) (node (lf 8781505959783715651726) (lf 891797947766325260) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 5436448841) (lf 129751499767816) (lf 5436448841) (lf 5436448841)) (node (lf 140204310323383) (lf 134156257230956) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 46732801187861) (lf 105563317338136) (lf 46732801187861) (lf 46732801187861)) (node (lf 9076626847213796245654) (lf 1130538756467507222) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1728715) (lf 6789140491931134230550) (lf 1728715) (lf 1728715)) (lf 3162383)) (node (node (lf 1269899) (lf 12080218164) (lf 1269899) (lf 1269899)) (node (lf 499741) (lf 1062946279485440048) (lf 499741) (lf 499741)) (node (lf 7315726437) (lf 2097184) (lf 7315726437) (lf 7315726437)) (lf 3490125))) (node (node (node (lf 9463472261) (lf 10940022812) (lf 9463472261) (lf 9463472261)) (node (lf 3154485291) (lf 8265096208204882935862) (lf 3154485291) (lf 3154485291)) (node (lf 44535120437257) (lf 1130537662458789992) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449976881) (lf 8707908139066776682552) (lf 7449976881) (lf 7449976881))) (node (node (lf 42333143932933) (lf 819750800632234030) (lf 42333143932933) (lf 42333143932933)) (node (lf 1450157) (lf 1130494775464869902) (lf 1450157) (lf 1450157)) (node (lf 64327135158293) (lf 96766418878476) (lf 64327135158293) (lf 64327135158293)) (lf 140753999036600)) (node (node (lf 6641530511650192507012) (lf 94568469331996) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 106115288719513) (lf 138004547862560) (lf 106115288719513) (lf 106115288719513)) (node (lf 761885) (lf 8707800033984021921814) (lf 761885) (lf 761885)) (lf 3309861)) (node (node (lf 1297071879269613592) (lf 139650862661696) (lf 1297071879269613592) (lf 1297071879269613592)) (node (lf 12953575599) (lf 1130531062167699512) (lf 12953575599) (lf 12953575599)) (node (lf 16443547845) (lf 108862657576996) (lf 16443547845) (lf 16443547845)) (lf 3391835))) (node (node (node (lf 1543626759) (lf 1144021518205829148) (lf 1543626759) (lf 1543626759)) (node (lf 90673421184014633310388236) (lf 137998641618964) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1044945627757707400) (lf 82472499068936) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16443662515) (lf 134153572876356) (lf 16443662515) (lf 16443662515))) (node (node (lf 95667109314694) (lf 900827140072210486) (lf 95667109314694) (lf 95667109314694)) (node (lf 64325255864357) (lf 1130494775867523092) (lf 64325255864357) (lf 64325255864357)) (node (lf 1098999269653250196) (lf 127552879132686) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 141304358953199)) (node (node (lf 118209782145159) (lf 8264961085922410414108) (lf 118209782145159) (lf 118209782145159)) (node (lf 499755) (lf 792724804284579878) (lf 499755) (lf 499755)) (node (lf 53332689952801) (lf 140748494503968) (lf 53332689952801) (lf 53332689952801)) (lf 3244337)) (node (node (lf 12148056197) (lf 8264925065921484406828) (lf 12148056197) (lf 12148056197)) (node (lf 141300197695665) (lf 1130534361507938372) (lf 141300197695665) (lf 141300197695665)) (node (lf 15638257831) (lf 108862791794726) (lf 15638257831) (lf 15638257831)) (lf 3178857))) (node (node (node (lf 1122313) (lf 13087801408) (lf 1122313) (lf 1122313)) (node (lf 34637904994343) (lf 10402988040) (lf 34637904994343) (lf 34637904994343)) (node (lf 6376005703) (lf 8707655911099364409352) (lf 6376005703) (lf 6376005703)) (node (lf 2023543) (lf 1153049061244076102) (lf 2023543) (lf 2023543))) (node (node (lf 1543675923) (lf 116561319460940) (lf 1543675923) (lf 1543675923)) (node (lf 9002857885867424645268) (lf 747682760361295894) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1108007568553853078) (lf 140747420729364) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3293443)) (node (node (lf 31337759285257) (lf 116559775957036) (lf 31337759285257) (lf 31337759285257)) (node (lf 1466523) (lf 1107976778201088038) (lf 1466523) (lf 1466523)) (node (lf 106994141370981130044981282) (lf 1098979471933243424) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3375425)) (node (node (lf 12282290311) (lf 1008900880974053420) (lf 12282290311) (lf 12282290311)) (node (lf 1613893) (lf 1130537660177088582) (lf 1613893) (lf 1613893)) (node (lf 15906726059) (lf 1153029268558086192) (lf 15906726059) (lf 15906726059)) (lf 3449251))))) (node (node (node (node (node (lf 90119) (lf 3416479) (lf 90119) (lf 90119)) (node (lf 8486322024707295297670) (lf 9371954890327439704108) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 125908377215173) (lf 13959913552) (lf 125908377215173) (lf 125908377215173)) (node (lf 893029) (lf 8560226095687728234544) (lf 893029) (lf 893029))) (node (node (lf 1188989885655097348) (lf 1597516) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 34637770711055) (lf 1130534357481406472) (lf 34637770711055) (lf 34637770711055)) (node (lf 7449665551) (lf 107761266884616) (lf 7449665551) (lf 7449665551)) (node (lf 17114783987) (lf 134154378182736) (lf 17114783987) (lf 17114783987))) (node (node (lf 14161207443) (lf 139648916504652) (lf 14161207443) (lf 14161207443)) (node (lf 30239992635415) (lf 891797948437413910) (lf 30239992635415) (lf 30239992635415)) (node (lf 778267) (lf 114359142055956) (lf 778267) (lf 778267)) (lf 3514795)) (node (node (lf 828746454143238280) (lf 100067235512366) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 9224227824150015983770) (lf 882802294390292528) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1876131) (lf 1062958370958917664) (lf 1876131) (lf 1876131)) (lf 3195205))) (node (node (node (lf 7158066364012550996100) (lf 774708756306296856) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15637717129) (lf 9371765743541136310324) (lf 15637717129) (lf 15637717129)) (node (lf 1035937878814244998) (lf 16375832692) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 8523735087) (lf 8707746009480191049784) (lf 8523735087) (lf 8523735087))) (node (node (lf 1006739467) (lf 864785690951942188) (lf 1006739467) (lf 1006739467)) (node (lf 3288719405) (lf 1062934733606715404) (lf 3288719405) (lf 3288719405)) (node (lf 1728595) (lf 1153049057083326472) (lf 1728595) (lf 1728595)) (node (lf 16577896633) (lf 17181868148) (lf 16577896633) (lf 16577896633))) (node (node (lf 117108525670547) (lf 123155503644696) (lf 117108525670547) (lf 117108525670547)) (node (lf 31339772813337) (lf 96760244731931) (lf 31339772813337) (lf 31339772813337)) (node (lf 9224371956932425629850) (lf 8707610882799672016918) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3391773)) (node (node (lf 85837127663780156267462668) (lf 105565330604086) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12685058205) (lf 1107982275759226928) (lf 12685058205) (lf 12685058205)) (node (lf 7315693605) (lf 1099008059235991584) (lf 7315693605) (lf 7315693605)) (lf 3539279))) (node (node (node (lf 11074117765) (lf 783715955829489692) (lf 11074117765) (lf 11074117765)) (node (lf 11745452171) (lf 954868679756578880) (lf 11745452171) (lf 11745452171)) (node (lf 128106595147973) (lf 1130534364192292972) (lf 128106595147973) (lf 128106595147973)) (node (lf 7315726385) (lf 1153052358839484472) (lf 7315726385) (lf 7315726385))) (node (node (lf 11610988683) (lf 107214061273134) (lf 11610988683) (lf 11610988683)) (node (lf 12148170899) (lf 1130511268139532302) (lf 12148170899) (lf 12148170899)) (node (lf 134704470319301) (lf 129751768203276) (lf 134704470319301) (lf 134704470319301)) (lf 208914994790492)) (node (node (lf 7822230220957885309060) (lf 109961632350236) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12953526453) (lf 792723704772952100) (lf 12953526453) (lf 12953526453)) (node (lf 1826911) (lf 8781713111068560949270) (lf 1826911) (lf 1826911)) (lf 3260711)) (node (node (lf 1351843) (lf 139651399532616) (lf 1351843) (lf 1351843)) (node (lf 1144019871287656622) (lf 891820488761327684) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 7047274567) (lf 134151425392676) (lf 7047274567) (lf 7047274567)) (lf 3318163))) (node (node (node (lf 9597689991) (lf 11678277678) (lf 9597689991) (lf 9597689991)) (node (lf 130304007577765) (lf 1130485978969063432) (lf 130304007577765) (lf 130304007577765)) (node (lf 15772246155) (lf 1044909887320227848) (lf 15772246155) (lf 15772246155)) (node (lf 7852679253) (lf 1153052359644790852) (lf 7852679253) (lf 7852679253))) (node (node (lf 14027202703) (lf 954868679756505152) (lf 14027202703) (lf 14027202703)) (node (lf 93091568025196665124454420) (lf 891797948303196180) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 12618104422856248672326) (lf 82473304375316) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 9445881521099197104318)) (node (node (lf 963870386017198214) (lf 1008892084881031196) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 11584834534455200006170) (lf 936839992360697894) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 12986944728738600452128) (lf 936845484885409824) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3424567)) (node (node (lf 125906229436549) (lf 7896017206044386557996) (lf 125906229436549) (lf 125906229436549)) (node (lf 1153027620231119024) (lf 140754334285892) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 16577781927) (lf 134151559610406) (lf 16577781927) (lf 16577781927)) (lf 3375473)))) (node (node (node (node (lf 1204357) (lf 3539325) (lf 1204357) (lf 1204357)) (node (lf 15637733541) (lf 9371765740242601426990) (lf 15637733541) (lf 15637733541)) (node (lf 1026930679425286276) (lf 1071971070926241872) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7315497005) (lf 129754184122416) (lf 7315497005) (lf 7315497005))) (node (node (lf 10268778631) (lf 14362001475) (lf 10268778631) (lf 10268778631)) (node (lf 131403519221927) (lf 698139315498287116) (lf 131403519221927) (lf 131403519221927)) (node (lf 1712209) (lf 108860778528776) (lf 1712209) (lf 1712209)) (node (lf 17114783959) (lf 8781695128555888640080) (lf 17114783959) (lf 17114783959))) (node (node (lf 29139004465171) (lf 1008922871206674499) (lf 29139004465171) (lf 29139004465171)) (node (lf 93696104730989123407855638) (lf 16845553686) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1810635) (lf 17181081620) (lf 1810635) (lf 1810635)) (lf 3227913)) (node (node (lf 101165338624136) (lf 116559910174766) (lf 101165338624136) (lf 101165338624136)) (node (lf 4362575901) (lf 936845489918836784) (lf 4362575901) (lf 4362575901)) (node (lf 1892515) (lf 1071971067906097184) (lf 1892515) (lf 1892515)) (lf 3162439))) (node (node (node (lf 2483101701) (lf 900809545872900120) (lf 2483101701) (lf 2483101701)) (node (lf 15637880969) (lf 9371810779537410097204) (lf 15637880969) (lf 15637880969)) (node (lf 44535120453701) (lf 2097307) (lf 44535120453701) (lf 44535120453701)) (node (lf 1144045712696983726) (lf 8560226100085774745656) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 9597722763) (lf 107213927055404) (lf 9597722763) (lf 9597722763)) (node (lf 11879702701) (lf 1130537656284774412) (lf 11879702701) (lf 11879702701)) (node (lf 14295916691) (lf 738667307118886924) (lf 14295916691) (lf 14295916691)) (node (lf 17248985321) (lf 1153052362329145452) (lf 17248985321) (lf 17248985321))) (node (node (lf 117108525703317) (lf 7379508360984463310872) (lf 117108525703317) (lf 117108525703317)) (node (lf 1405154423445291032) (lf 138001863180320) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 794717) (lf 9076590800270807924758) (lf 794717) (lf 794717)) (lf 3522845)) (node (node (lf 990895282651873428) (lf 123157516910646) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4362592311) (lf 882806692436803640) (lf 4362592311) (lf 4362592311)) (node (lf 15906709733) (lf 96768029491236) (lf 15906709733) (lf 15906709733)) (lf 3539285))) (node (node (node (lf 13221798021) (lf 900827138327379996) (lf 13221798021) (lf 13221798021)) (node (lf 24741897609229) (lf 8265105220901695832128) (lf 24741897609229) (lf 24741897609229)) (node (lf 128106595147913) (lf 1108016360619688046) (lf 128106595147913) (lf 128106595147913)) (node (lf 1657385143260479536) (lf 1153030369411907652) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 11611119757) (lf 864790095440904244) (lf 11611119757) (lf 11611119757)) (node (lf 8929043885775664726162) (lf 16845488142) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 121510330671253) (lf 1062927584633028622) (lf 121510330671253) (lf 121510330671253)) (lf 1711431637323710524)) (node (node (lf 84023517546404981246148614) (lf 123155772080156) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1515701) (lf 11007123492) (lf 1515701) (lf 1515701)) (node (lf 778327) (lf 747687700647411744) (lf 778327) (lf 778327)) (lf 3391789)) (node (node (lf 1351717) (lf 17046683724) (lf 1351717) (lf 1351717)) (node (lf 96716463925156082222497824) (lf 13154607172) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 7449927719) (lf 6789194543922755797030) (lf 7449927719) (lf 7449927719)) (lf 3490145))) (node (node (node (lf 10134610055) (lf 12080144436) (lf 10134610055) (lf 10134610055)) (node (lf 8707709976289488486564) (lf 792718755695558664) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 44535388872717) (lf 90169080578056) (lf 44535388872717) (lf 44535388872717)) (node (lf 13724904574675183108148) (lf 8707800060372300988486) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 14027202697) (lf 109964249628744) (lf 14027202697) (lf 14027202697)) (node (lf 103915996881045) (lf 1044920335634071572) (lf 103915996881045) (lf 103915996881045)) (node (lf 118211661586583) (lf 828743699054985236) (lf 118211661586583) (lf 118211661586583)) (lf 141304358772929)) (node (node (lf 13745439023113) (lf 9371954881531346681884) (lf 13745439023113) (lf 13745439023113)) (node (lf 1548443) (lf 1044926383417786406) (lf 1548443) (lf 1548443)) (node (lf 141302345474257) (lf 1071953475719790624) (lf 141302345474257) (lf 141302345474257)) (lf 3211577)) (node (node (lf 56628540203047) (lf 8264961094718503436332) (lf 56628540203047) (lf 56628540203047)) (node (lf 581699) (lf 13288824902) (lf 581699) (lf 581699)) (node (lf 1621353597059760200) (lf 101166881374256) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3277173)))) (node (node (node (node (lf 1204359) (lf 3441023) (lf 1204359) (lf 1204359)) (node (lf 12416508041) (lf 1008901980485681198) (lf 12416508041) (lf 12416508041)) (node (lf 5839069255) (lf 1130538760359821392) (lf 5839069255) (lf 5839069255)) (node (lf 15906717868) (lf 17181311024) (lf 15906717868) (lf 15906717868))) (node (node (lf 13490004101) (lf 17046986878) (lf 13490004101) (lf 13490004101)) (node (lf 7010555477762724118670) (lf 747682759690207244) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 6510223433) (lf 8560226073697495678984) (lf 6510223433) (lf 6510223433)) (node (lf 140204310421719) (lf 130857453863016) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 46732801155093) (lf 95667712540696) (lf 46732801155093) (lf 46732801155093)) (node (lf 7010591510958326464662) (lf 1071941933532561430) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1827019) (lf 1062931982679539734) (lf 1827019) (lf 1827019)) (lf 3522827)) (node (node (lf 221195) (lf 100067638165556) (lf 221195) (lf 221195)) (node (lf 499765) (lf 1044931880975925296) (lf 499765) (lf 499765)) (node (lf 1990819) (lf 15972810784) (lf 1990819) (lf 1990819)) (lf 3391821))) (node (node (node (lf 2483200005) (lf 1008895936929988632) (lf 2483200005) (lf 2483200005)) (node (lf 1044936279761125512) (lf 8265006136212335362102) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 44535120453641) (lf 1071984265065775208) (lf 44535120453641) (lf 44535120453641)) (node (lf 1144045712696983726) (lf 129754720993336) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 7453250302387237781643) (lf 1144008874291871788) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1450159) (lf 85221680873486) (lf 1450159) (lf 1450159)) (node (lf 1744981) (lf 1071933684510359564) (lf 1744981) (lf 1744981)) (lf 140753999134952)) (node (node (lf 99516339626117) (lf 8265006119719660945432) (lf 99516339626117) (lf 99516339626117)) (node (lf 101717107974297) (lf 262171) (lf 101717107974297) (lf 101717107974297)) (node (lf 6241820701) (lf 8707691947592964833302) (lf 6241820701) (lf 6241820701)) (lf 3195173)) (node (node (lf 53328528777241) (lf 116561118134336) (lf 53328528777241) (lf 53328528777241)) (node (lf 8523341879) (lf 1130517868027969592) (lf 8523341879) (lf 8523341879)) (node (lf 16443613413) (lf 1153022670682914852) (lf 16443613413) (lf 16443613413)) (lf 3473751))) (node (node (node (lf 1543577607) (lf 954848888547205148) (lf 1543577607) (lf 1543577607)) (node (lf 59926672416781) (lf 963886874261880908) (lf 59926672416781) (lf 59926672416781)) (node (lf 1044949476249747652) (lf 675614713043927048) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 7852679219) (lf 127556503011396) (lf 7852679219) (lf 7852679219))) (node (node (lf 1215997189164187654) (lf 1008913530995081268) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 64324987412517) (lf 1130534357884059662) (lf 64324987412517) (lf 64324987412517)) (node (lf 1098999269653364884) (lf 1153029266276384782) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 1720444884563509310)) (node (node (lf 118207768879239) (lf 8264925057125391384604) (lf 118207768879239) (lf 118207768879239)) (node (lf 12953526425) (lf 1071946881670430756) (lf 12953526425) (lf 12953526425)) (node (lf 17114603743) (lf 11006148640) (lf 17114603743) (lf 17114603743)) (lf 3457327)) (node (node (lf 12148121765) (lf 123159664394326) (lf 12148121765) (lf 12148121765)) (node (lf 11806208975238511067168) (lf 1062957274601717828) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 16040927463) (lf 101166210285606) (lf 16040927463) (lf 16040927463)) (lf 3195235))) (node (node (node (lf 13355901063) (lf 13087719478) (lf 13355901063) (lf 13355901063)) (node (lf 8707709976289488437388) (lf 1130511267736879112) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 100344237589254090412032012) (lf 8707610875103090622472) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16443547829) (lf 134153707094086) (lf 16443547829) (lf 16443547829))) (node (node (lf 114361021612172) (lf 1144024264971190339) (lf 114361021612172) (lf 114361021612172)) (node (lf 9002857885867424759956) (lf 1130534358286712852) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 999917328870719638) (lf 1062930883167911956) (lf 999917328870719638) (lf 999917328870719638)) (lf 3187075)) (node (node (lf 31337759301641) (lf 105564659515436) (lf 31337759301641) (lf 31337759301641)) (node (lf 1564827) (lf 1071947981182058534) (lf 1564827) (lf 1564827)) (node (lf 140752589668560) (lf 936849882931986464) (lf 140752589668560) (lf 140752589668560)) (lf 3506491)) (node (node (lf 10847144912192639614982) (lf 900814488574951468) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1630403) (lf 1062958374113345606) (lf 1630403) (lf 1630403)) (node (lf 1925227) (lf 1153022671488221232) (lf 1925227) (lf 1925227)) (lf 3252619)))) (node (node (node (node (lf 1335435) (lf 734172511369134104) (lf 1335435) (lf 1335435)) (node (lf 11879620745) (lf 9371954891426951331886) (lf 11879620745) (lf 11879620745)) (node (lf 118210990497927) (lf 15838961772) (lf 118210990497927) (lf 118210990497927)) (node (lf 909415) (lf 8781713125362212110384) (lf 909415) (lf 909415))) (node (node (lf 1253513) (lf 878297596391964716) (lf 1253513) (lf 1253513)) (node (lf 8781505959783715618958) (lf 936833944040112140) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 6510223437) (lf 130851011411976) (lf 6510223437) (lf 6510223437)) (node (lf 140204310192311) (lf 135255768875116) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 86321931657363) (lf 109961363914776) (lf 86321931657363) (lf 86321931657363)) (node (lf 9076653869361651826838) (lf 140754333909014) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2056403) (lf 8707601875600417259542) (lf 2056403) (lf 2056403)) (lf 3244303)) (node (node (lf 1286173) (lf 116560312827956) (lf 1286173) (lf 1286173)) (node (lf 12953559221) (lf 1130533260654116912) (lf 12953559221) (lf 12953559221)) (node (lf 7852597349) (lf 1062977062656868384) (lf 7852597349) (lf 7852597349)) (lf 3539277))) (node (node (node (lf 10000343173) (lf 10469531676) (lf 10000343173) (lf 10000343173)) (node (lf 7181033515) (lf 8265105215404137693238) (lf 7181033515) (lf 7181033515)) (node (lf 57729259970569) (lf 1108013062084804712) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449944145) (lf 8781695115361749106744) (lf 7449944145) (lf 7449944145))) (node (node (lf 42334217805837) (lf 864786796906020910) (lf 42334217805837) (lf 42334217805837)) (node (lf 12953460909) (lf 792718756098211854) (lf 12953460909) (lf 12953460909)) (node (lf 64327135043605) (lf 107761535320076) (lf 64327135043605) (lf 64327135043605)) (lf 140753864818872)) (node (node (lf 7822122132367603810436) (lf 95667980976156) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12953526455) (lf 130852286480416) (lf 12953526455) (lf 12953526455)) (node (lf 15101305045) (lf 129752439291926) (lf 15101305045) (lf 15101305045)) (lf 3326245)) (node (node (lf 1297089473536073752) (lf 13422395464) (lf 1297089473536073752) (lf 1297089473536073752)) (node (lf 17114341567) (lf 1062950674377408539) (lf 17114341567) (lf 17114341567)) (node (lf 16443547813) (lf 114360215797796) (lf 16443547813) (lf 16443547813)) (lf 3440987))) (node (node (node (lf 2617368583) (lf 11543085091) (lf 2617368583) (lf 2617368583)) (node (lf 90673421238059478307651596) (lf 137999849668635) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1044949476249747592) (lf 8707538817509052563464) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16577880275) (lf 135253084520516) (lf 16577880275) (lf 16577880275))) (node (node (lf 9597722761) (lf 1144014371850010678) (lf 9597722761) (lf 9597722761)) (node (lf 64325255864341) (lf 792718756500865044) (lf 64325255864341) (lf 64325255864341)) (node (lf 1761367) (lf 129751902421006) (lf 1761367) (lf 1761367)) (lf 141304358887647)) (node (node (lf 819738705199775878) (lf 9371765730346996776988) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 499739) (lf 882796796832153638) (lf 499739) (lf 499739)) (node (lf 53332555735073) (lf 11140382752) (lf 53332555735073) (lf 53332555735073)) (lf 3309873)) (node (node (lf 15369412773) (lf 6715425585324827770924) (lf 15369412773) (lf 15369412773)) (node (lf 869299194305118384) (lf 1098986071620747332) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 16577847527) (lf 114360350015526) (lf 16577847527) (lf 16577847527)) (lf 3211625))) (node (node (node (lf 1188963496369373188) (lf 13423108168) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 26941189316623) (lf 16845438984) (lf 26941189316623) (lf 26941189316623)) (node (lf 7449747527) (lf 1153018270757289992) (lf 7449747527) (lf 7449747527)) (node (lf 69826975031351) (lf 1153052359779008582) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 10134659219) (lf 117660831105100) (lf 10134659219) (lf 10134659219)) (node (lf 1499191) (lf 1130494776001740822) (lf 1499191) (lf 1499191)) (node (lf 9076798001593970114710) (lf 96766955749396) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3350935)) (node (node (lf 31338296188937) (lf 117659287601196) (lf 31338296188937) (lf 31338296188937)) (node (lf 2056371) (lf 1130538757541249062) (lf 2056371) (lf 2056371)) (node (lf 1892581) (lf 140749836845088) (lf 1892581) (lf 1892581)) (lf 3408193)) (node (node (lf 15503646887) (lf 1144008871808434220) (lf 15503646887) (lf 15503646887)) (node (lf 46734412161093) (lf 1107994370387132486) (lf 46734412161093) (lf 46734412161093)) (node (lf 16040943819) (lf 108863462883376) (lf 16040943819) (lf 16040943819)) (lf 3187075))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3441021) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11879637157) (lf 8264952088618760306734) (lf 11879637157) (lf 11879637157)) (node (lf 117111478853765) (lf 16846028880) (lf 117111478853765) (lf 117111478853765)) (node (lf 893005) (lf 8707800048277673082928) (lf 893005) (lf 893005))) (node (node (lf 10268778631) (lf 14228414548) (lf 10268778631) (lf 10268778631)) (node (lf 61026049777679) (lf 1130537656016338952) (lf 61026049777679) (lf 61026049777679)) (node (lf 12322920488879407054918) (lf 8707745983091911983112) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 16577880279) (lf 135253889826896) (lf 16577880279) (lf 16577880279))) (node (node (lf 7748434236364146507923) (lf 139646433067075) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 65424633258023) (lf 1130512368188047382) (lf 65424633258023) (lf 65424633258023)) (node (lf 12765570287955020955674) (lf 127553281785876) (lf 12765570287955020955674) (lf 12765570287955020955674)) (lf 3547567)) (node (node (lf 84122707067016) (lf 105564793733166) (lf 84122707067016) (lf 84122707067016)) (node (lf 1548349) (lf 1130511270421233712) (lf 1548349) (lf 1548349)) (node (lf 1925351) (lf 13959299104) (lf 1925351) (lf 1925351)) (lf 3227973))) (node (node (node (lf 1089541) (lf 810737553325326360) (lf 1089541) (lf 1089541)) (node (lf 12416589961) (lf 864790089602433076) (lf 12416589961) (lf 12416589961)) (node (lf 8486466154191170060422) (lf 16846323828) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 140203773485231) (lf 108863999754296) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 2885787659) (lf 900814494413422636) (lf 2885787659) (lf 2885787659)) (node (lf 4362477615) (lf 1130533258238197772) (lf 4362477615) (lf 4362477615)) (node (lf 5839167571) (lf 8781713103371979554824) (lf 5839167571) (lf 5839167571)) (node (lf 17249001705) (lf 8781713156148537688168) (lf 17249001705) (lf 17249001705))) (node (node (lf 117110136283283) (lf 139648178307096) (lf 117110136283283) (lf 117110136283283)) (node (lf 35737953558553) (lf 96767425511456) (lf 35737953558553) (lf 35737953558553)) (node (lf 1810525) (lf 6789194535126662774806) (lf 1810525) (lf 1810525)) (lf 3440925)) (node (node (lf 121506572181645) (lf 109963377180726) (lf 121506572181645) (lf 121506572181645)) (node (lf 12684992669) (lf 1130538758212337712) (lf 12684992669) (lf 12684992669)) (node (lf 7852564549) (lf 140753326932000) (lf 7852564549) (lf 7852564549)) (lf 3375445))) (node (node (node (lf 13221601413) (lf 878297595318222876) (lf 13221601413) (lf 13221601413)) (node (lf 15772016811) (lf 1008911876090331200) (lf 15772016811) (lf 15772016811)) (node (lf 110514274869385) (lf 1099008061853302892) (lf 110514274869385) (lf 110514274869385)) (node (lf 7315529777) (lf 7674737355146901635140) (lf 7315529777) (lf 7315529777))) (node (node (lf 95118293049483) (lf 1008901984982138926) (lf 95118293049483) (lf 95118293049483)) (node (lf 16308936883) (lf 891797947900542990) (lf 16308936883) (lf 16308936883)) (node (lf 117112149942421) (lf 8781695091172493295628) (lf 117112149942421) (lf 117112149942421)) (lf 208914994790460)) (node (node (lf 1237015) (lf 10469605404) (lf 1237015) (lf 1237015)) (node (lf 106115288703129) (lf 882795697320525860) (lf 106115288703129) (lf 106115288703129)) (node (lf 6510338135) (lf 9003074039953478221846) (lf 6510338135) (lf 6510338135)) (lf 3309863)) (node (node (lf 1368227) (lf 14227767372) (lf 1368227) (lf 1368227)) (node (lf 1581121) (lf 1130512371275055172) (lf 1581121) (lf 1581121)) (node (lf 7047274535) (lf 135250937036836) (lf 7047274535) (lf 7047274535)) (lf 3375457))) (node (node (node (lf 10134560903) (lf 11677491246) (lf 10134560903) (lf 10134560903)) (node (lf 130304812884133) (lf 137997836353544) (lf 130304812884133) (lf 130304812884133)) (node (lf 128656485138570) (lf 1062924286098145288) (lf 128656485138570) (lf 128656485138570)) (node (lf 7852679221) (lf 1153055658179723332) (lf 7852679221) (lf 7852679221))) (node (node (lf 11879424137) (lf 1008911880586788928) (lf 11879424137) (lf 11879424137)) (node (lf 99517816152213) (lf 936833944576983060) (lf 99517816152213) (lf 99517816152213)) (node (lf 12617996332616565440534) (lf 8707538824106122330132) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 9408965512754617893054)) (node (node (lf 963870385950048390) (lf 7896161312436369653788) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1564861) (lf 1130517866820010022) (lf 1564861) (lf 1564861)) (node (lf 1585320401457250336) (lf 11811553312) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3506487)) (node (node (lf 8412526040113556504708) (lf 8264952087519248678956) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1153027620096901296) (lf 936857584546742342) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 15503777959) (lf 135251071254566) (lf 15503777959) (lf 15503777959)) (lf 3408241)))) (node (node (node (node (lf 1335429) (lf 3359103) (lf 1335429) (lf 1335429)) (node (lf 12416589991) (lf 8265006131814288850990) (lf 12416589991) (lf 12416589991)) (node (lf 8412670170696942895236) (lf 1130534362313244752) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906717924) (lf 130853695766576) (lf 15906717924) (lf 15906717924))) (node (node (lf 110511187370119) (lf 15033720928) (lf 110511187370119) (lf 110511187370119)) (node (lf 96218744414351) (lf 698140415009931276) (lf 96218744414351) (lf 96218744414351)) (node (lf 5436448841) (lf 8707754990291166740488) (lf 5436448841) (lf 5436448841)) (node (lf 17114783927) (lf 8781713142954398154832) (lf 17114783927) (lf 17114783927))) (node (node (lf 46731190509587) (lf 1008922877850550356) (lf 46731190509587) (lf 46731190509587)) (node (lf 101717107957911) (lf 1044920335768289302) (lf 101717107957911) (lf 101717107957911)) (node (lf 2056413) (lf 828744798566613014) (lf 2056413) (lf 2056413)) (lf 3293449)) (node (node (lf 1269787) (lf 117659421818926) (lf 1269787) (lf 1269787)) (node (lf 532541) (lf 1130517867491098672) (lf 532541) (lf 532541)) (node (lf 1990891) (lf 140751447654432) (lf 1990891) (lf 1990891)) (lf 3293511))) (node (node (node (lf 4630585349) (lf 89620398833688) (lf 4630585349) (lf 4630585349)) (node (lf 828759099600830600) (lf 1008905279020564532) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 57729259987013) (lf 2097403) (lf 57729259987013) (lf 57729259987013)) (node (lf 131407344877742) (lf 8707800052675719594040) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 13624254603) (lf 963864889196724268) (lf 13624254603) (lf 13624254603)) (node (lf 106114751783085) (lf 1107970729880502284) (lf 106114751783085) (lf 106114751783085)) (node (lf 16309215443) (lf 792710503452639244) (lf 16309215443) (lf 16309215443)) (lf 17248985273)) (node (node (lf 99516071190661) (lf 8264952076524132401176) (lf 99516071190661) (lf 99516071190661)) (node (lf 1405158271937314840) (lf 108862053597216) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 6510321693) (lf 1153018271696814102) (lf 6510321693) (lf 6510321693)) (lf 3211553)) (node (node (lf 990895282651873420) (lf 139650191573046) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4362592303) (lf 1130511270958104632) (lf 4362592303) (lf 4362592303)) (node (lf 16443580645) (lf 101166076067876) (lf 16443580645) (lf 16443580645)) (lf 3359063))) (node (node (node (lf 7231862348606289805445) (lf 85767007789084) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 59926403964965) (lf 9371909865326282195008) (lf 59926403964965) (lf 59926403964965)) (node (lf 128107132035269) (lf 1130538762373087342) (lf 128107132035269) (lf 128107132035269)) (node (lf 1657385143260282928) (lf 114362363281476) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 95118293049477) (lf 900827139937992756) (lf 95118293049477) (lf 95118293049477)) (node (lf 1482805) (lf 1044920335231418382) (lf 1482805) (lf 1482805)) (node (lf 134704470204565) (lf 90169483231246) (lf 134704470204565) (lf 134704470204565)) (lf 2089087)) (node (node (lf 100615582834835) (lf 139648446742556) (lf 100615582834835) (lf 100615582834835)) (node (lf 12416622745) (lf 16845668388) (lf 12416622745) (lf 12416622745)) (node (lf 8523604055) (lf 792723697592205344) (lf 8523604055) (lf 8523604055)) (lf 3457325)) (node (node (lf 10773348927599370608674) (lf 117661971955796) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 11806208975238779568176) (lf 16845930564) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7986798663) (lf 96768163708966) (lf 7986798663) (lf 7986798663)) (lf 3514795))) (node (node (node (lf 11208351879) (lf 13087703092) (lf 11208351879) (lf 11208351879)) (node (lf 8707655931444491223180) (lf 1130500272620437512) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 59928820162573) (lf 8707601867903835865096) (lf 59928820162573) (lf 59928820162573)) (node (lf 16443662549) (lf 127556637229126) (lf 16443662549) (lf 16443662549))) (node (node (lf 96766553849992) (lf 954873085252239432) (lf 96766553849992) (lf 96766553849992)) (node (lf 134702322458773) (lf 1130531059751780372) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804653068487) (lf 936830091722489876) (lf 135804653068487) (lf 135804653068487)) (lf 17248821441)) (node (node (lf 31337759301653) (lf 95669054717996) (lf 31337759301653) (lf 31337759301653)) (node (lf 2056381) (lf 1130531060959739942) (lf 2056381) (lf 2056381)) (node (lf 123709958095056) (lf 1098975073886666784) (lf 123709958095056) (lf 123709958095056)) (lf 3277113)) (node (node (lf 10846928735012479320070) (lf 864785691555921964) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 614467) (lf 16845946950) (lf 614467) (lf 614467)) (node (lf 1908967) (lf 8707691961886615994416) (lf 1908967) (lf 1908967)) (lf 3342709)))) (node (node (node (node (lf 1335431) (lf 3473791) (lf 1335431) (lf 1335431)) (node (lf 15637880999) (lf 1144009971320061998) (lf 15637880999) (lf 15637880999)) (node (lf 6912925767) (lf 15570108443) (lf 6912925767) (lf 6912925767)) (node (lf 130307833233580) (lf 8707908134668730171440) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 10268778629) (lf 17046683715) (lf 10268778629) (lf 10268778629)) (node (lf 8781505959783715651750) (lf 792718755963994124) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 663625) (lf 8707800026287440527368) (lf 663625) (lf 663625)) (node (lf 140204310421687) (lf 17181769832) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 29139004465157) (lf 98966247473176) (lf 29139004465157) (lf 29139004465157)) (node (lf 9076653869361651925158) (lf 1130534358420930582) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2056415) (lf 140747554947094) (lf 2056415) (lf 2056415)) (lf 3178765)) (node (node (lf 1286299) (lf 105565196386356) (lf 1286299) (lf 1286299)) (node (lf 4094009373) (lf 1130531061630828592) (lf 4094009373) (lf 4094009373)) (node (lf 8929278100447367282850) (lf 16375513120) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3440973))) (node (node (node (lf 4630683653) (lf 1008913529116033048) (lf 4630683653) (lf 4630683653)) (node (lf 1044936280432230536) (lf 9371846809433940754486) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 57729259986953) (lf 1130534363923857512) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449976937) (lf 130854232637496) (lf 7449976937) (lf 7449976937))) (node (node (lf 1155085) (lf 1144021519279570988) (lf 1155085) (lf 1155085)) (node (lf 12953460911) (lf 738675560569667598) (lf 12953460911) (lf 12953460911)) (node (lf 64327135158341) (lf 140746883858444) (lf 64327135158341) (lf 64327135158341)) (lf 140753999134904)) (node (node (lf 117108525670533) (lf 954846689524023320) (lf 117108525670533) (lf 117108525670533)) (node (lf 12416639157) (lf 1269792) (lf 12416639157) (lf 12416639157)) (node (lf 761933) (lf 1153022669743390742) (lf 761933) (lf 761933)) (lf 3227941)) (node (node (lf 53330676293661) (lf 117660629778496) (lf 53330676293661) (lf 53330676293661)) (node (lf 8523341871) (lf 12349300792) (lf 8523341871) (lf 8523341871)) (node (lf 15906676933) (lf 107763145932836) (lf 15906676933) (lf 15906676933)) (lf 3490135))) (node (node (node (lf 2617319431) (lf 1008895937198424092) (lf 2617319431) (lf 2617319431)) (node (lf 59926403915789) (lf 9371909876321398472788) (lf 59926403915789) (lf 59926403915789)) (node (lf 936859236700815496) (lf 6124994647185017716744) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16577896691) (lf 129755526299716) (lf 16577896691) (lf 16577896691))) (node (node (lf 11745222795) (lf 1144013272338382900) (lf 11745222795) (lf 11745222795)) (node (lf 33538930286613) (lf 1130538755930636302) (lf 33538930286613) (lf 33538930286613)) (node (lf 1098995421161226388) (lf 108861181181966) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 1720444884026638398)) (node (node (lf 118209782161559) (lf 8264952078723155656732) (lf 118209782161559) (lf 118209782161559)) (node (lf 1515673) (lf 140748494503963) (lf 1515673) (lf 1515673)) (node (lf 17114587351) (lf 1062939679260966944) (lf 17114587351) (lf 17114587351)) (lf 3522863)) (node (node (lf 11611185285) (lf 139652339056726) (lf 11611185285) (lf 11611185285)) (node (lf 11806208974138999439392) (lf 1130533261996294212) (lf 11806208974138999439392) (lf 11806208974138999439392)) (node (lf 16577798375) (lf 107763280150566) (lf 16577798375) (lf 16577798375)) (lf 3309923))) (node (node (node (lf 13356032135) (lf 12886237248) (lf 13356032135) (lf 13356032135)) (node (lf 1433647) (lf 891797947497889800) (lf 1433647) (lf 1433647)) (node (lf 100344827939109294114947084) (lf 1153012773199069192) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16443416757) (lf 135253218738246) (lf 16443416757) (lf 16443416757))) (node (node (lf 114361021612168) (lf 1144024269602144328) (lf 114361021612168) (lf 114361021612168)) (node (lf 9002839869819446395028) (lf 1098963531162615828) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1108007568553951382) (lf 1071938082556870676) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3195139)) (node (node (lf 18143619751945) (lf 109962706092076) (lf 18143619751945) (lf 18143619751945)) (node (lf 2056383) (lf 1130534359494672422) (lf 2056383) (lf 2056383)) (node (lf 140752589652176) (lf 12348489760) (lf 140752589652176) (lf 140752589652176)) (lf 3522875)) (node (node (lf 12282355879) (lf 8265042159511796252716) (lf 12282355879) (lf 12282355879)) (node (lf 1663171) (lf 1071965573368102982) (lf 1663171) (lf 1663171)) (node (lf 16040960235) (lf 107763951239216) (lf 16040960235) (lf 16040960235)) (lf 3277175)))) (node (node (node (node (lf 1597579) (lf 10939990040) (lf 1597579) (lf 1597579)) (node (lf 15637815461) (lf 7084369478396991160372) (lf 15637815461) (lf 15637815461)) (node (lf 127008023044231) (lf 16846258284) (lf 127008023044231) (lf 127008023044231)) (node (lf 1040495) (lf 1153051258790969392) (lf 1040495) (lf 1040495))) (node (node (lf 13490135177) (lf 810742501865848876) (lf 13490135177) (lf 13490135177)) (node (lf 8781505959233624260750) (lf 10403020812) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 6510223433) (lf 134149546344456) (lf 6510223433) (lf 6510223433)) (node (lf 9372058511608756486326) (lf 17181802604) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 99516071190675) (lf 10201169944) (lf 99516071190675) (lf 99516071190675)) (node (lf 9076653868811560468630) (lf 90170355646496) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1728667) (lf 9076536757075279380502) (lf 1728667) (lf 1728667)) (lf 3277079)) (node (node (lf 18143888187405) (lf 117659824472116) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953559213) (lf 1071953478740197424) (lf 12953559213) (lf 12953559213)) (node (lf 7047258181) (lf 1071984262045827104) (lf 7047258181) (lf 7047258181)) (lf 3359055))) (node (node (node (lf 11074084997) (lf 13087506460) (lf 11074084997) (lf 11074084997)) (node (lf 11745468587) (lf 9371909859828724056118) (lf 11745468587) (lf 11745468587)) (node (lf 57729796874249) (lf 1130538761970434152) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449944113) (lf 8781713129760258621496) (lf 7449944113) (lf 7449944113))) (node (node (lf 9887652997285959254020) (lf 900815593925050414) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1581233) (lf 828747553117241358) (lf 1581233) (lf 1581233)) (node (lf 12544308438262509879364) (lf 108861046964236) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 2089211)) (node (node (lf 7822230220957885309074) (lf 98966515908636) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12416639129) (lf 138004682096672) (lf 12416639129) (lf 12416639129)) (node (lf 15101304989) (lf 130851950936086) (lf 15101304989) (lf 15101304989)) (lf 3162407)) (node (node (lf 10625756967207516209176) (lf 116561655005256) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 12819292335) (lf 1071957876786708536) (lf 12819292335) (lf 12819292335)) (node (lf 15369543845) (lf 127554355527716) (lf 15369543845) (lf 15369543845)) (lf 3473755))) (node (node (node (lf 2617434119) (lf 11544059948) (lf 2617434119) (lf 2617434119)) (node (lf 90673421238059478307602444) (lf 138004682096667) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1044949476249731208) (lf 891787497707929608) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16577880243) (lf 17181474884) (lf 16577880243) (lf 16577880243))) (node (node (lf 14026924173) (lf 105564055633984) (lf 14026924173) (lf 14026924173)) (node (lf 64324987297813) (lf 1130500273425743892) (lf 64324987297813) (lf 64324987297813)) (node (lf 65426781003847) (lf 17181032462) (lf 65426781003847) (lf 65426781003847)) (lf 141304358887615)) (node (node (lf 963853893275631750) (lf 864776895462899740) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 516147) (lf 1130511269750145062) (lf 516147) (lf 516147)) (node (lf 1585320401457348688) (lf 1062940778772611104) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3424565)) (node (node (lf 15369281669) (lf 7379508371979579588652) (lf 15369281669) (lf 15369281669)) (node (lf 9445602264933595545776) (lf 1130537660042870852) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 16040911047) (lf 8707800042780114944038) (lf 16040911047) (lf 16040911047)) (lf 3260777))) (node (node (node (lf 1188989884648439812) (lf 13422362691) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 61026184060967) (lf 1130531058946473992) (lf 61026184060967) (lf 61026184060967)) (node (lf 5436399631) (lf 101164197019656) (lf 5436399631) (lf 5436399631)) (node (lf 13798732086116386390102) (lf 127557308317776) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 12013707411) (lf 123156241842252) (lf 12013707411) (lf 12013707411)) (node (lf 31339772698647) (lf 792718756635082774) (lf 31339772698647) (lf 31339772698647)) (node (lf 778333) (lf 7674674278363839266836) (lf 778333) (lf 778333)) (lf 3416479)) (node (node (lf 10330320810210796666888) (lf 123156845821996) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1400987) (lf 140748628738075) (lf 1400987) (lf 1400987)) (node (lf 1925349) (lf 13153894432) (lf 1925349) (lf 1925349)) (lf 3506497)) (node (node (lf 15503515783) (lf 7896161321232462676012) (lf 15503515783) (lf 15503515783)) (node (lf 97926681079912863791333380) (lf 1130538759688732742) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9224444023324234301610) (lf 8707755012281399296048) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3219847))))))
set_option maxRecDepth 524288 in
private def p26469 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16b478750038b1e18ba800c2ff1fc13ffe1fa85d9089a10927f3c0850ca61a0c7f3874889b71a4c18d44d789ae142c26d440f87e6103a7fec54103553fee2bf862e9ff30dac14a4ff785fe07d27fac3f3008e1032042c1c301093fce2c5858d00493f661f683091fa23f847ec878e9fe30fd42d68047088a10327f7c4eb0a493fb60ab818a9fd718ac7f4c6850b2d3f9e3bc87f88fe31ff43f84f9f8386015c042c5d11f3d020e041800101093f961f5802f08013d2e2fb862e8307060c7a54fe3848e0e127f0c1c30ba607d27efc27d03e53f7613b80da9fb71f842f64fd98f8a1d1a7ebc59b0bd93f562ee869f0b1e18d27e9cf7f0fb53e1e13f81f289f70fd42238f8689f313e428984fa9e6301dc7984ecf895213da32bc6570b76165a0a6c3f31d9d000e02a814d000602027e3c3091f8d3f462e784e308353f3e7de80590fc21c3e040831d8f8a1c3a18dc31b06e20c727b9c1c11ee53f1e0e18fc68e3b070c13e81f301aa1d0c3fa871c9f9b0034004815c9f9700240af4fc9838607cc7c880809f8f171c02f81f488430fd4210416f838603ec0b782ff03ea05343a2871f8fc61c7a7e2c07108490bee346868f02c10bde17d836905ed3f0e29e87ff8aa615ba3f9c12d0a8213523eac57b0cfe1f543ff87f29f8335dc0b2c17b19e105860b2801502c118666788d7702de344a30ac6190afe18527dfc8090e9f1fac3a74fbd8b8a17b27ddc5bf03cd3ee626385249f6f246c48b832312313ed61df83149c6303f40af4e2d9c5a38c431b8e2e9f631afc31847558eaa0a2a3a6cfb10e9907460e0803104ae07427d9c0fd0281382630f8e209c0b381c70486371c093ec640288129f4f04947d34faf838e08162f282049f5b1bbc2ba4f6587763d927d5c3f30a7a10422bbc35307c915d62bb85090ae93ea640d877786ca1e0c3bb4765861a20543fd87649f4f15041eb41af832e06ba7d2c35307b91b7e36f83bb0c5912ae25586609f471b6c3154fa1839209040124f9f860207d27cec3bb07b93e6e00b85969f330fb4031841a9f2f1ce43f6c7e30fd93e561b6837f04d53e4e0e385e10b2d3e4631987089f1f01fc39ac7350ffe1c2a3adc7f50eb53e3631987da9f1712fc7c4c8070f571fec3d54f878082103a32ec5970d8219742924f85875e0f3a7c1c38f0d8d3e0629686c487ff0fac1ff4f7f8ffa1e327bec1c103a13dee14a862e9ef307e43174f77872a1b1a32cc6c10cb13dd61f5859f08720ffa32cc6590a493dce16c85a1006a074a7b8c32d0ed71cfc3fe876a9edf03f409e4f699ed2158a7a7c3af1e9d3db61cc860d0d953dae2b28f6987a63d9e3e687cf0efd05162aa81449ecb08fc157829a87cf14dc3038ec4828b1afc37683bd0dc904fe09f800d02890f961f3836707c91be6025840a8def001c37c86f69ec717f4233442980ea10a27b0c6bf0d0a1b8c28986609ebf15947aec6d71eb73b043e34eff855e3bfa390c7fb0e4110a61fa84f10bc610a27acc3c30dcd3d5e2d88408899716840e844c5898a132c2924f5587ea11242ec84269ea70b0c18b4f51809605027a7c38f07a51db67a0876c9e9b1ff43ed4f4b81fa058a373c6bf0dcd1dbe3f1876e9e930fcc0e2804d00493d1e2db84109e8b2b5456985249e8716fc026840c8f131f143c44f418ffe1cd279fc4491e7b176479c473d81fe0e1237ec6fd0e7902d60cd80b49e770fd42114f3987ea109279bc5df1e6b179c14b4f3187ea3cc2766c01b02b91e8e76687a29e6717dc3154f318bce1092797c1c704093cb607e815c9e5708fc156829a9e530e9c0d64f27826e04940124f25824204c401241ad8a8206b2791c12900493c861fa84289e3f1ecc2b24f1d87ea179c2144f1b838e179c1024f198f0e1c663fa87189e27065c7894f178e961e7e408879e8f0b1ffc3c247af90221eba78ac7250f911c0e38187a28f6f20143a647b39d861f22380c7010f651d9e3db87cf0ecd3c4e1d081ae9e231e143ff87dc9e1f17dc3084efd85663bf2407c80f0c9d3c363af87fb100d3c2e11f82969e1316242c7862a9e0f15f42bf862a9e0b1c144054803816e180477b46ff9006182437f87e70ca1203e40788110fc93c0e77186091012193c3f4c7030fd13b8e1cb8ee29e033b0440046d18aa2187c3684eff873e0f7277ec35107b93bee1a38eba9df307240e583849def08fc1384eb78c3e3ada77acedb07a13bce3be8725900a1c92778cedb079d3bbe0ea83a304d53bb61fb83f90a493bae25384c29dd3129c2744ee787ea177c03a84249dcb182412e4ee38a7618243654ee185863b7e11f83a307093b760c8853b03413b6e761877c9db3251448e89991daf0e9409583d69dab06bc0d583a502813b4e19f818a9da314ec3644ecf8b76103a3e9c7330c671ff439f46318c62161c319478190360f3c383c7070f011d5e38387568deb1bd43e9857a8eab1d5436b4ecd8fd6205a765c33f011a054c0c54755902e1fac3aa475390221d4a764c0fd00493b1e25484d49d8b193c36587e71d8720144014ec19022203a75fc0b704e13af61a28ebb873a0f7275cc3a304d93ade1d885510dae0f4c40788110ef51c16382872a9d6b1264759c5490ac906b60cb812d03590f5e0cb81ac87ab0f5c1ac83d49d630644297838d036e06822b4c0a30319159e2b484ff0acd3abe19383ad07a9) (q (ReplayFast.packedGroup 6 0x434615b90cf87760f8a866c67d0da9432e37790c0a1930b043b850c78aa615c2862c3910a6202f4861c11b0349430629e8570a17f0d4485ec2bf07c91e9615f86ef0aed1d5e3ab87a4a1771e6439450b98bc6109285bc779101542d606681aea16709ac83dc2430c1d415e2c7860e9d770ee41988eba9a4707dc14a4c738a7e06ba62cc0751e75315e6918c5900c6018462b4c599a4631cc02f8c589a47015402b80591a4540262d5906c9b670604718444d889a36ca764d08105b641ea379c05300f919660bd906b0e6a020a264c50b099219620d3c0430286065c0d385248abb1374804450780da3b22231c5d303e50f267c7906c86cb03fc16641bd80de415a055c46301561bcc3d2850706ca12242ae83c903794026036900902cd42c6080813aa15f00b47c79096a15b0a4c06d50ab8aaa1b8a854c071203d169e25e85a6a14f00bc3f550a5863a1f84851c5c70bd9428626e8420850b029406a42838b4200b42e380530e161c247a086330996074c3e790011fee0b041c88283050a427e3b8874b04b9400e2c49002881f16fc207509d8b520b7c03e873503a5196e32d82cca1371ec42725099808e102a84bc5a120d942562df804d0821424e0578f62a12300bc040508f8052014c03f440f809a103a7edc31d1fb542361439000a117110c7fa50898b62113c7fa414d809605323dcc40107fe14c425384770f321ee2837c5b120dd3e1e2e68f86a10f17343e2508185b64202842c0751e79420e2d583fea0e3176483850758b9a00a483a50818b52074a83fc2c3063141f60e9907b8eda0cb283cc6b109ad41de2e6805720eb0a1c839c07f1f2207ca838c4491f8941be222840ca0db00c41288f7ca0d700dc16c81d2a0d3017c17f8ff68e3b029438e50678f561eea82ec039085e41740e9506585860efc18c50638a1213da830c3a31ded041e0a88106a0bf0eec75e505d9e821f747de505b8a2615ba82cc39f07ba0dcc1384fff80d63ffa13ac2ff04e9415e14985e11e5d0cee19d83dca0ab0ee41ef50538ac61c543e450518f7e1f7a123c2470b2d413e2678410a09b161c307504b8d4e15d2824c5d51e953c662d180a5006609540608f1907fd411e28984d2a08b13440a0504387820e12820c36b035d0c4e02f8312a07f177c790503d8b3e17b232bc5f70cad049e0938106a07716742f64f7580663dd22d3c5a7080140e64e08149134d40de0dc89c2a06b0104819c5b1081940c61d083d6a05f0aa475b414d899e0532816c06b1e7536ce03587fa96972d245a585249a37346c1848db29a3f0bfc1808d1ea057019c0af4811902236f280ac05d202940062e381f29eeb11b47ba4fe78b6e10327ecc3bf062d3f4606180249f9f1bbc1f24fc98baa3cca7b8c53f074a06ba772c6e90ae93b5629f81aa99a311fc23e8cd0902336ec2168db6900b1ab41f247fd8bce109a3fdc5d9084d1fde29785628cb33bb432c471d80ba1c723fac0571f911fae21b8fce8fc7065c76a47d980ae3dc23ebc3991dc91f3e02990148f9b0c047f347c580ae3f7a32bc3f30cad1f0e0318fd88f830fb47e8478380c64002265c1c1099505960be8164834306440d041cf8382073a0e9c1c103a5068e0c881a2834b06440d2440387d6100a0f7c1c303dd106e1f6841a83e7070c0f941f1838607c2055c78301551da63c187688e5b1e0c39647738f9e1dca379c7cf0de51e6e3e787cc8ef31f3c3cd47118ef21c4237dc7c50df51e3e3e2878e8f331fac3cc475f8ff61d7a38ac8050e291c4e40287128f2b20143ca477590221dd23b1c8110ec51efe3f187f68e631fd439840078ffa001a2bdc7d90af51ef63eb857a8a0f1f0c28347bb8f7a141a3dcc7bf0a0d1dd63dc85068ee71f0428347158f76141a1b2c77506c91c4e3b9836481571c5405546f38e2602aa003c6f3000d1bee37d8006a053163c3084ffd832e3ff2813c5df08413f860318fe09f8b0fd47e24fbb838a3eea255c6c1095507462d281d09ec70fdc7b146f987e61be277fc3bb1dfd3d1e1f98f469eaf0fcc7ab41078332041a330c6c10cc11b8635f86e08dc71afc37146e58d7e1b92233c3f708cd06a60cb81a88357065c0d541b1832e06c20f3c1c503cd102e1f9840a88230fcc20845ff8d8617fa213c3f5084d0b360e582cc89670fe42594ed187363b42206c3f3081910261f98408a017178c8054f1b80ee3c6a7a1c3f31e853e361bc8373062d09d62cf81f58b8e070c7c681f484df09bc1b58274a04b111c79c502380d63c82211c3f509ba108a810c06b203f177c79c4f4d8bee183a39fc5c50e7e3d347de501d8b6e3fd2770c3bf1dc11cae39583650f9e1dd280dc5e10c551d263bc87488f1b142c279473f83860fb439f878d03ea106c17e84dd02c540662ab8f589ebf152c7af4f8d9f1a17b23d4c8050f51405e0e382349f733bcc1e646598cb2149408284b29e3b01dc78e44cd899a3ee2200c3eb08013fde0e181f48627070c2e38ff6840b01cc0e3831304093e1e0e18f86a02b171c7ef501380e23c82808c4c10f5220143e4855ea01f16747de4fa38bee3e8a7f7c5f90a4913be2778feea01b17642158f38a0170fd403a84f1084d05be02f816e884b0fd403584249fcf015c2e88fe69ee30c047b880848e371ff438d50098036036a3b8c8110ee20d92803c5f10b2d3f7e0e18fdea00b) (ReplayFast.packedGroup 6 0x469e8d382530c0e22b28d5c0590791469e1f991a704aa22b42388b47041a46a63228bd0a34f2a4c1068645154546960cc819b113a226c01251a384a62a4a8d0c0bd0345467e0fb833f046d46761fc83f509e942ee248852b017a068c85d8f88a33716dc2da84d0a33314b477a86caa32f07240e38294a32b14bc87151938a9606442978714a3230bbc8c1518f848a0a6a7c4c52b222939ae2a3854b149d1ed622f84570bb23c821adc7030f69097e28d851509ed096e12f835b04b539462a589ba992b394464a84311cd53bae299866b0d9a3e24775518d8bf2119a8c5c2b501ed46261928d34a30f0d5c15a9180a2f70e2c151917aa22f0dac1b381f9222d46162c78678a30716f40f3518183f208ba8bfc3c3053b1a342ab86e285330a741b98298a2fb04b47fe480f874a203a7b6c52b21fa3db28bdc23b04b945e605b80f0a2ef129c3ba517583ee0c6a899d1330d95453e34e914ea2e704b4269517183ee3e3414b516f82aa062a8b6c5b303cd45ae154860b123945a615491678c164596249891ca2c7155437483c30dc9457e29f8ed6a2af0eec14b4efd87763bf28a9c35522a54546152823b0c1602f412e50f1a1e2201a8a7c157063145361688770a2930eec15b83dc901f04ac0d44757893a203a145c28b0eae1222882c109220943161dd914893830e5c862866b0e5a20344e0510187720f72874c5370d95427e11d909ea17b0a94880474b8ee21d2c12c43e186920f826a5c353217915ce34786e28a0714f486343598ae626c41a9835888ef11dc281855e86b30d644bb8609073215cc4d8914f07ca43a41ee83ab07760ef44e2914d10263b0c6a586caa29b262431086d70a964542874d157138a15cc4d8835912ee0e844a28ee310021d4c760836706d2457c4d390e9062e19ec36850e983d207dc4c490e904760a948a6516183ee0a5a8afd157138a15cc4d8835912ee0e844a2915d9dc6456e4008ec122b30ed43b051578ae626c48a786eb07c945561b5836706d207dc14b86db062d454e1d083e0a2a31bbc4e1514f8ae60afc4d8514d8c420a228a4c2b71df53b6611d82a504b9270630685370d9926fe2aa86e90ae1266629b8f6c8ae73b644e181b70ae60d644bb8945071602741ab818b031a0424095812d133226fc294914d1382151c8a4514d82ae269c191912ea29716f435c4f23813a0d5c0c580ef031a03f403680d71e45452629486090d96202c3cd91418932157a89fc1090981445623084769db30d644bb8ed9137a14fc4a280bd0a7a26fc293857307163db44058705218a06944cc8109219d43ce04e818ca19f02741a5818c9db30d644bb90cf1db212344de860b055224748794ed9a19e15cc1ac89771db243ce37489c49db30ec40b4838b0ec2204c761856f0a26182477186c7128a3b64331866b0fe626fa867c35912ee15d424689bd0552182c48e89c5207315542b8491d8762187c2a8880e8ae70f1c879891d0372270c1ac89770ae627141d8838b0c12352c3659037a19e20026a5c537137915ce29f86e90aaa0e2c2b9848d137a0aa481c83e686b30d641e38d4b21e6247488990369a970d5c6a550f18f56130a867cec10ec13f3e37d87bc9c8b0ec436a4d4b86b2352c4e181b7128a0aec89f4d4b9f9e27141ac85550dd215c42ba848d137a0e3c8788d4b10121fa481c83e70c960f2c2f58e431c8a1af42fb85b50c1d40e630d86230dca0f0c4c44fcf85763f3c89f89449f9f0d641d8838d0ec2204c76189bd0a7245226a5c52722911d862a8911486b326c41cf8359128a45044e28761138606d4297854b123a0af419d89a7076a0d5477f89890c420e6c8a586d686770ee419d4761a28227141ac894513620e7c29d82bd0dde43ac7e790cf07ca0f8c4d3891d06420d241b9899905821d844df853d218e058481c86310c3e352a8a5c8131d86452687886ca9f9f0d547e75141936243e61de839f057a43e21acc9b1073e4504293853f0a82270c4df82bd21e20d6487d89c486b326f424e854b2292157c3e48ec322861b2c4cc83590dae0d243108eff131145262a5914790321e6c8a2c4910abd450e1ca866b0d9145061cf90b4a27f444c066809d227b128c07c513b83aa0b141785137819644da89cc1d505e144de0628024a26b0aec0ea822ea2671dcc40551319de21b22897c2c1224144b6303912b879e44a676d86caa24f187c40751258d9611ce85b8472a247118423951218cd63c3288fc60708e544761608f0d872a3c34364511b8b761032889c3a7222544662aa856ea22f036414a47ad8e5a1eb288ac61f0dad444e29f90b4a2230d44887c08d031544361cd853b0c021b2a885c1d505e5433e1cf82af219d442625484f4a20f1d7c17251058cc60bd2881c46109114406310880ea0af160482b50ff86aa0f9287ec80b0f36157a87dc3bd21f31bac1f150f780ea3cb2407c80f0dad43d61dc833d07b943ce4a289b103662472878c607137943be3048ee321db3efc12c46d98cfa0b0436c50eb87720cf41f050e9876e2622873c5e308411e8e3d184868ec30e54335811b05c61d843af8705100e069436680b70c0209c2872c6250dad438e08881a09e1b3c3417150e18dae1e8c24450df86f209b286ec3dd21b70dcc13650d9816e069286bcf011da1435609c83d6a1a71eac25f4fa987fa397236ccfa90db1))) (q (q (ReplayFast.packedGroup 6 0xdb40cd869515ee29cc7a4826b15e129ce215901f14e629de21e8bcc94e729dc2178a7296e318fc5ec4b5986fe0dd40cd80db1e6a3f125a9c48515851a5634a8af7972218fc6104aed80a62b2a431c63f17ed1a560028a7b15da2bdc34a819b03323d245e6859f038a17ac5f683f50bbe407c0128fa310c601246148bb715d2170c0bd8fdb01051a562fb85b9038a14641ba8bed07ea177c2cb8f210c561a543714af795da066c0cc8f49179a29ec54f8029235d2bb65768a9e95e316dc7874aed94f62e445a690af0c7e015c0298c2116d222a45654ae78bba3e8a555c6e30c55218e00285b9038a17dc1bd851f10c6116c2ef85971f461abc3304a8d951a17842ee8b7a951b31342f28b7494c7016420d49518332065c024813c918b17dc7c948af838a071c118486387e60fd422d48438b3e16845c2804d16891c462e185ec89b3078413544698332066c7f941d18d0a302c330419f957a12145cf410b8b0e185a05dcb8908fa2e3205cc73500f900165c88c1d01760db41bf8271000a042c01e80b904aa07442388ae9032e254c0cf8b3683a301045e6410b800a29ea05fc0a5018102e65318041007e00f45788645154602e43568ab081732a345498a9906da14441bd851f15560be426c8842800b2a7c38880bb004e0db41bf8271000a22bc05c8059017e191456788ed04ee0a4c5b685d303e62fd43a084311e822f440e8804d16a102fe02c83ed04aa009c052864508d22f44026804b16a22bb40e081d10e661cdc39d80070e320c7405f810b00f911a621888628173009c05c864517e102e612a819b0bbe3ce42158443118a254406d829308d22f4405c8b5c92a3191456748c590c646a2457c07b01f102e602b85c717e9001612a87110176009c1b6837f04e2065c1bd88c5039a07042d2906d0e661cec18e8af716a600141f68059079201f421884351792304402582f915ce0b7c4a889e10172042c003400580f6009c002842b01e642a45f640058b4a41b439d831d0e6e1c6412a83c9211e0014060846f115e2b245f3844521512d4e46285a520da1cec18e87110176009c0cd8f3f16a60f24847805900ae2b1c8568b6096a71694836873b063a009c5f68059086201f45e6804b15d230b40bd86b3176d2bde3568c2c954b2fb421a8c04918b095405d802706da0dfc1388199033623145528f490092076c1118af716a611c45d68b5d15c205ec02b807d0e1218cc04286a317c12d4e0cb895313c2144428f8ae90236134c4fc4af78a22065c28f84d90c0e27844a989f915a319ac08d8af6954b01ec11786b316b123161068b4c9153066c856486388e23c62421c4bd05be278a3c5cf410eb11c4631d8c2086230c447e6446988e225e205dc199033611a405d81c50e220094568878b04aa22a23c5c37f032e0dd45528c430f160a5c5b8827f118a02f4423478b841a18fc61840bb88d20db41bf827103320dd40cd878b15e22a044318297038e009405d8843115318ec554484388e22e6a05dcaf1032e210c5528b53017622a2431caf1234a066c06d8199033629b40e3886297370fcc31d8bd895e32bc48d18aa495e3094412a8b5294db29b4140827d16e929b629185190a22147c55c827f1e8923b60cd80da8f170db41bf827117361e2c54b446986da0dfc138846917362a5c388878b968a095c0cc819b150211bc2388b8d170a0fcc01281c70b0a2bc42064711952e2e6c0cc819b038a3d240128b8507ea11c42d1803317123f7447683ff01421e2c536871123593f762178431172a08945364c4796ba09f4561446988d20db41bf8271234e06640cd8ad104a6095454981c5004a311c3238a9c988f09541fa8a9b033606641298a931e922a6454a8c4700c6174c0718a63005e10c45fa4c478b22162c1bf83751ef52fd60cd80db04ee41ca5eacf9100fd2b461b6837f04e22272540c199033622ac4568024915f22bc237846b153122be54e84711791218e4318024913b06640cd878f90c6217c012446986da0dfc13891a7033214641ba819b154a2dc42348025038a16342c98b5304a222745ea8a8117ea2b4445384150f1e22bc3a08f41212e41b461885a9188e18ac3468c0b8d5a1b8a568c36d06fe09c456888aa95e3113c228823295a307140508233089e124c6054a819e72111c2228232913b0db41bf827116e207145a98aa504a216348048733115618cc2368c0b0f1e2fd479c8f3f014208ca3c7c19b0ba6018c3c7446986da0dfc13891a716e22a9430d819b07e60fd45ea8bf50066174c031846916a609442d58f7d113a1cca234cb7107ea2fd403185d307e62f5401985830336079c2348c31044a2a04218807f0e122276319878f9fbe07cc7ee8ad088d32dc41fa8bf500c6174c1f98bd500660dfc0c7819706ea10bc2cf8af123561e243c7840107fe3dd420d853108d2129c2a687150f421224069827d052a211c05e889ca3571d1c80a864915a2038c6054af187e62f541fa8bf5085e17ac5b8806300662a0411b82e905d601fc5788c470e161e142d351a78332066c0e3802507e60fd48d38aa517aa2fd401991ab16a6082c1068a81186210f48d7c0590b8a167c7ed807ea3570fcc5ea803304a222a64548c3107e62f542d5803307ea2fd410c8a81086246aa454c3f517ea0fcc5ea842f099622a439d80a1063a2a048d6c05900fd) (ReplayFast.packedGroup 6 0x2c3c0398b6d0ba61f1232bcacf000a2a4403d814700f230742428c35079317842fb8f78833f2a440028051183a0dfc1ba8a9315e201fc3858f410792067c0fc829487932fc45c4884509962d220cfc00500f608cc0ff8051183a2a4457883c90cae2a040cf90af1515195e7a58c1c8793001403d823303fe01cc0288a93183a2a44578807f0e123dfc3858f41002e2e545a88aa3159e2c3c80483c9090a1f045e885a9186a30f432b8c3895e33e546048aff17e210f45e28af110c52bfe21b8c18833f067c5c44a91800a01ec03b8a9104652a762218fe6850f17347c381f3050e2af2548c375000a01c41bf8077052a01d40288c1d153a1a545d28a91173e2e145ad8abd172a2a5c21e907495232bfc5488ad30c7e2b3a548ca910e1218cc5d587cf210e30d25d5cb6d0c7e2dd25d2c4431e852bfe2158f4314ef29dc60c4a9d800a2bfc54e8c19087e301254ec07100ee014454e8aa3159e33447a44a9d80a201dc03a80710c9203565648a9d16ca2a44052827d01a92a46041908f15212bfe1ba800500e20dfc03b829500ea30745ad8abd172a2a5c57f8b8d005210fc83b908f173e1c242fb85df0c663f1c5d2862d0db62eaa5dfcf1f0d952afe55f8bbe95232a440b88a8e957f121455f44818f1212042428c0c81c3037407080049f2306640cd85910b2600927c7c5dd0c5d3dd613b863303e53d2684780a501ab03543844f3584fa05d417f86f31f2207ba78cc1990336071c03b80249dd716ac01c8f8f1ef92cbe02b807e81ab1c6c06a449588fe12541ac8b2e989b002406d4c4780de036a618cb8d181a3e1c5b24c118a760e6c3654c09972a10dc5c44bad89021e225a5cb4b109620740dc8856969721dc568c1b3103d12062408ab788fe2fda3c4c5230a32144428f8ac91e8a11f456346958bbe3d2a04dc68d09e5001634a80a10d2a024c0cc819b000a160c2c28024800b001434a837f03320db40cd8789004a164404d822515a1026e0cd81990f1200942c880050136184a540cb55090a2ada04dc19b03321e2401283f508d2001434a809b08a22e441bf836d04d6082c5408bad178a2d2c5ec80e316a52a061bf837515020fd45f88c3501c612145674bad87ea0dfc1ba8bad052e038c53688c1085e218a5d6c46916970dfc1ba8a8181c60a547a54789800a0dfc1b681c50b262b42228c5b700821144206409b8d2a1e240e38005013617dc1bf819906da066c105826b012600942c1861281372e44540809b15462a2e31f8aa881372e4434a87891502082c604809b16962a2c4224b4b97221a543c481c7189a2a041b6837f041609ac604809b000a2eb45a5409b838e06640cd83f50bce009404d8f389813303431f8c08975b30c45d6846d012a27d4216843917e12eb66088bc4969706640cd8f3500492a2e128847d16a92a063c482190d2922765998b2f08fa2cf23c7c1151dd51e263c488ed0f122e4434a8bad06da0dfc1358a810f1e211405090a8908b148c28c85110a3e2a6c1288b4a8f1f024c44e478986fe2eb43c78695172200141ba82951516211453690491186334484b873b0f123c647ba8c469e3316dc02080a108193346567827d16d9230e5a1827d156d2116545837506fe0a541b68bad04d6065c668889b108a02f44614cd18f1e2a0434a81990336313478c8093004931360cc819b07e601040124a8b95021a5454d809308d2028479c4a818f1e3f34545837506fe3f3414a8f4906da2eb4135878f0d2a2e446688fdb189a11b45408fdd04a202544fa4a819fd62a027edc37506fe0a5466881990336010423480250b263f6c3178a6c9fd709447eec47f156d3f6e05088be99a306640cd842d189a010423480250b2618bc536889b04a233427e6cf4906da0dfc5d6826b0f1e1a545c88a9f11da3f347ed8fdd086610b45e84fdd812606640cd8fdd00493f6e0cc819b008200947ed8fdd81420d644538251163d3f6e2198c189f9b00141b6837f175a09ac80248ed86fe0dd44764f4986da0dfc5d6826b000a3cd62c185910c25313623f8ac2951711fc5454bad8f1e1a545c88a9f033606640e2803f004a3d24626822116560db41ba83dd175a0f2c43d4f1987ea2a6c5e28c4d88da22123c7c6950332066c6268be707ea1e3c0e2803f0049313634a819903362ccc3c78f49189a2f223c7ca9d0d2a2e441bf819906da066c1358dbd04a2024c3c74c4d844a0284604842f06b130c66188a9a988716b47a64c3188fa2aa2608c47d17b1302e5e6843b18092f861bf836d15a309ac309484d80fe3e447c346958d2a213460c4aab890a2ae2426c84d01dd2a667b38eb491db0a5c47648ef805200bc54c484d86da0dfc477826b109a066c1bf837501b6083414b48ef8c2a0012426c0050bee21344a888ee952700b40148a9292a316b430848ef8d2a3062467c0492321213634a8c190baa00142fb836d06fe09ac5f0851906ea233c555851f0baa066c0cc836d06fe09ac7a480050b7207142fb851106f61ab426886610b2e0044356837f1dde2132467c5d5000a17dc1b6837f04d616e45f0819b03323d240e2851106f6147c35586a309a2302c012884d05ea2544315818b0d1a1a3c0b3484d8332065c0a185f311de233c568884c981717540e280111fd52f860cd81991e9210ac80f8b9b94f629ce5e6843117d91a56002837f0332)) (q (ReplayFast.packedGroup 6 0x2eb20c7c00500f601c407940d580a200645f38f1900ea01c406a40ab815600a454f80ab005a2d3460e819f032e066c1e4414b805a00bc0cb819b062223bc1e48b46815701640cf8055183a065c0cd86570cb202ac18880df01a2092c1348a811dd62112055c6590cae104c5c8819f00aa02ac240820d038e02dc0cc819b00de00941f9814b00b201fc3848f7f0e161e140c78c0d179236f42e590830b56106c23084830f71052e0cd8199038e00941f9841300f611f459e845706b102ae05b805907da063c265828301a623b4036807f0e161c2438686331efe1cc41bd8c31083611f423d8b75162a070c2318fe102e2138413d8279060a052c05586f68507104c3c48bad05062d92421cb2b1dd62c7a3e1c0191f35195e0028c1d00aa195c387806d00de005c2d685d5003217dc2cb805900fe1c247bf86330c5e18ac13b846315f61f043428b7a8e1f17542fb837f06ea3dec2d685f7041a2f8232bcb910cae30842428aca8caf016403f87090c6600140378c211f0e2da2265c5cb0ba62dd21bdcb3d1f0e2c820e8c5f70baa165c315851906ea0dec28f81d08623113c7f3419f9722002400280450086011c0138055033e0c4432c87c31086085c32b8059157e1c3c42284cb150121165a98bd88e1f0024002804315e6121455944cb899605ec387873a8caf2f145728b490cae2ec2421c009000a01ec023819f0cb21f0c06f845706b222723e7c1b712211f0e0048005008e29ca32cc05518863072188c311033e307402a85ad1e9a00245b08b7511da2aaa188c19f001200140238055183a07a402b8a73188623b453683110e1218cc7c381f30ba62fda188c02700fd0a0e02b81e900fe1c243198f87156e30c20cfc009000a015403d819f03d20a0c0238bcd008e302c02b8045004e307403f87090c663e1c5a68c211dd6092c802419f80aa00240028045033e2da40238311042e2f345a68bb70caf16ac32c44cb8b5641aa188c009000a010c57442838012001402281990a32147c7aa822f06ae1aac1a0815d09ed067e004900d00ab30740cf80550856407453b40bb838a011401240559832067c03d8c1d032e066c02a83f506220a0c013802f005a00ac78c80bb01a21f0c4264283862201540cf8c1d09960a0c32b884507ea3c640238bcc8caf067c02a84cb07ea195c78c804716e22e123e1c5b721150a0e60e80b7031e065c0cd800900a201dc03880d10f9e09a454e8b4700fe2d741418ac2899701540cf8c1d06fe065c1ba819b09961f0c004805100e20a5434a80d1049609a403f8eeb168a230c42147cf971a1f3c5b247c389960c4402a819f183a1f0c422c86316ca015c422486386fe0dd434a80df052921162e388448f9f2b245ea87ce908b30741bf83750d2a2fd414a47c38996195e188819f17221f0c536865700a601fc421c7090c6640045d547c381a6195e31f86568997067c02a83f51e3201140218077183a132c56e8ad90c7e2bcc4548ab300a63bac1258614899701541fa8f19033e011418887c30e161e147a085a715ee30745a68c25099616d41258f0e8f8701dc03f808300a605dc57688a90cae18fc59346578a461464288851f1e8a037c60643118c920c440cf8047091a01ec593845f06b10c4602a83f51e32067c03d8c1d032e066c0688269046502ee5a38ae10b7209a40f382e9046d01560cf80bb0cae0154013802d183a065c0cd80d104d22d3202ac64900aa0c4402c807f0e163d0460e819703360344125826909962d32188cc1d032e066c5f380df01a22b1c125826900a62d2403f87350995015660e85f7019601140218047016e1f0c385807f0106016402b805502d22f145728b4916c22c142cf865906222ec23e1cc1d1e821f0c5708b470b42074c30982df0b6a2f723e1c78517da063c02c85c500fe1c247bf8a8b0835195e60e819703362e2402c865700fe1c2c18e8f410fc21f0c06888431f791f0e60e824b04d2132c5a24657832e066c32b40bb833e02ec4228863183a065c0cd80590b8a01fc38587090f0a3d047bf841b0c7e2a343e184cb151f092c0684a8b8a9a167c3248a8b07fd2a362a680b7031e011c0228bd916aa167c8418649151711843dc484d84d236f2422cc1d004e00b431f87c3832e066c1e48b54817702ec0cf4657804e195a05dcb89173e121405d8abc8caf00b45a283c984d2034205dc0df0175067e002819f00de0f2432b8bab16b5195e002819f00de0f2460e8a910cae1f0c422802915162a5a422c00500a201fc38486332002188c61047c3800a01445ca8aa316da30d4014884c87932a4460e83c90caf2bc457f884517e10f260cf8c1d0bee0014036806f1522014432b83c915362d84582802900fe1c2431990011f8e09dc7c78bfc879300140288a91033e01bc0368c1d0bee195c3e183c90bba3e8c55847c3805201fc38486331efe2c2c60e85f70f821f0c80082771f1e30a23e1c61b183a2a345bd8fa31701195e5f88aa316da2c3c01485d30f8601fc61e87091eea3e3a1e4caa3151e2a5455784370f85067e548819f0cae2fc45638b8915363074422908f0e1218cc80a8b61000a0f244314845885610f47a18bc48caf067c32b8a93157a211431f8ad2908b186c4224a93890a211660e85b91e9a30823e2c59f07fd195e0028051172a2a8c567802915fe01fc38486330cae) (ReplayFast.packedGroup 6 0x19bc5494bd985be3b425eac3930a6a046c0d04bd18a76046c8904bcd8efa200e1d683d08e4f0e6c29d87251d8607d440186ca85c31c9c3af82e0979319cc2cb4bc587621d82549c627152509761c5825c976f002409e4bb182c2343a5d6c8011da12eae2d985af05ed07960a489d4826b04d40f282f6973f3efc3634b958b7218425c6c2c30cea19c41014b898d863f8a582c04316092e161c583d2920723fc48180248ae70f042b94b8185e216f417a46cd873209747df86cc80d308c411c80691e5d2dd601e813c8e531ca412e475396ea1b2a144c3b70ea60a220f6c3b107a507ae0f681eb1f9d2dee40987608e433b6c1e9417f8e4e1c840bf4b7589fe1b5a5b8cef307a12db611f82ad04d92d8629a8b6096d315448704b658a6a0e345b0c11303411a1e2c585910c5517862f0862c895f0e6c76e42c7895e1a1c33882c696bb10bc6454af187362bc25adc2c306292d661d18135019e06a25aac8011d8211ea5a9c06702b92d461bc826a85cf0b9c1c24b4d85861a3c18b41e383c609ea5a4c2b91d792d1e7078e0b0c6e38325a2c42b0bd904e62a08138962b14dc23786ca860f0b0c1838ee10d822c525a1c3ad064e0f4259ec38d1d6d2cce7cb866c96570b1407e82f096430e3c3644b1f8a9e210a58ac2c31dc20efc3618202961f19dc09982f6961718a47ac4b0583b60bc257fc0b703452bee2a890e495ef072c5544af39e0a07d2578cec30e4a14ec0fa86cb016e18048304aed871e3ada574c6c304860e12183c3a303c619d41794289860e0a22572c60904760962570c4a90fe52b7629d86ca95b33b0c3654ad383320b1476f4acf8a760e6c56781a08ed31da44064acf9e0a3b42394c74f0e512b2e091813500492b261d78990958f02dc8bd4ac3840a062a55fc57d1ff52af61bc836b06fe091a55cc37906d60bca330c5f30d790b1e1638660956f17cc35c48b3916222cc2cb4ab583ee0c5a559c60913f52ac616386711ec12abe346901895571df47618a7313952aa61628024952314ec4a6469b8d362a4254dca9b00120104790845c954b011c22f42479df2091c1c24aa3875a26b2550c3af075a282a54fc04708212a6e22f902308a904e609c81b0952f3b0c54ac38f14e52a4e314859695231a5c2cb4a8f8d1e1ae2546c3ad1de92a2e38383d095033b4453dc1090cc6135a53bc7d31fed19661d2865894e7181c8744a6d8266135a101c5970d22080c18b46918d121a442cb48f3874a0f5a477c1d5047123b61db90bc8993146c26448c3873643ba45fc035213922a602b8f34913b03945ac4863871e4662426c397217521162d5905c90870edc87247118b3a1c42055c5a901551ff61e0914e8f1f0e543c747f7895245ca3e0c4911f111ee60da91948f130e4c871471b8746442a387c05721191c2602e8fde89c30e5c270447b876a11ea0fac39b03e91bde01c908288c7018c23146d3856a445a2d3c533228500de01b85a68d2b019c6d9468b874e42d232cc54121a9018603087c08caf3bc47bb41ad874206b20cfc5b9033d052e2dd814a8b970fd478c445388a640d22bcc0770ff9148e0268fba8a2314ac24e856489c314e48d044cb8a723ee48d044958a9612648934483873614ec3928ec303424414768448183ee3ed223dc54f219911a62aa83c10dc51126066880e87931a3c18c437b8a8e1fda188caa1153e1492183cec10dae1b4c28283070ee10c161b98367057609b2143c3bf1a450a161bc836903aa09b213dc3a304f50a0e1d1834d03aa09ee86f910a83eb14ec0d141d18d163fa20cfc04504d2079a0c7c0572001052e025904e81e7019c07e818102c502ee0cc819b017503862fb80d58bbe18aa055c2df03a501960048f3880ab0bfc0fa405180a229ec02a806501c1015660e80ab011210ac02a800508d203a480e8f3917da2f342168c04815701540cc85190a22066c044800501d215bc0508359156a2ccc055802507ea125447940ab86b22c9c55a8375038e465c45f827d16410156004803b0009014e01c85ab1ef9014660e819f00a6014402a8a7306222a92028c0ab000a01c4028807b01e501461fa819f1e322da402a8b9100a6067c055800500ea01c460e814b0bb210ac56580510a32147c06a86ab09ee108206acb0b1e6a2eda055cc1d07ea067c78c805500f6065c0cd80d104d208bc3598c2c80a72e440cf8c1d00aa0dfc0cc819706ea066c0298311029602ac1fa8f19089241c414a83590d2a29b445f802500a20354068824b04d2210a06aca6d00fe1c24319871b01aa0a1c54a82851571035629185190a22147c55482851e89014e02980ab81562fb2029c0d5033e015460e83f51e323fc413d805303a22f341fa8f190336066401281c5031e065c017807f0e161e145fa857907fe03441258eeb092636f20c7c18f16b9074602b8b6880a70fd40cf8f1903a2015c0298ab883a30dd41fa819f1e320dfc14a8b910336066413d8025038a3e4406a8055183a3fc42ec862f03a1063e0cb819b031e2d0a13dc0d500aa30747f883f5033e3c645c8837f032e0dd40cd805100e20a5413d83c903a109ee2ec8f4a83a307443208bc9186200bc5ea41d1832e066c5aa8bd9031f2a3c77540d5831e067c5c880ab000a035402880170032307402a85ad153600a403f87090c6609ec0378b611f0e07445fb427b8e1e)))) (q (q (q (ReplayFast.packedGroup 6 0x1bce353873b0e1622a437982131bd11c2e8d48e788de71a9c35186ab0e7622a48d491ab0e6a41c437988bf195631f4638803905b6420439c876f18d60cba379c02f19be3a946f486f3041a1c2c6e48f4121011cd67338dd91912393410690711b72335401686f30e6a4202454c6a70d461aac39d8c77115131ae1e58c6a915307a42158e5f1d4a3a2468691a9194639e4017917b201641c46a08cdf05fe22a4764821f1b913436112822b1b92385401c90810e6618cc686900b1cf2174c38491af81c6337a686d0810e6618cc6a0878305fe017c73c81ef20e209f466f4c77885612348d591a7044a08ac10c900b1bd2397c7528dc91c2a350401c82ff00be420439986331f0e07bc751827d2152337a45fc225041a31da3a1c6a7185d1cee21590330e7610ac2eb80648e77114c3a186a70d4617c43558d0d117e37a4752842b081a3d0c0138dc921021cec18e802700ae01f23a1c6a7194502fe38480bf0e321d0a686c6a71a1a1aaa45fc42b043208346e48ea5117e46b6025840c9a1b328c0be8d9a917f46b46518e791a1a016445f51ad994605ec68651a7a34e39e2454c02f1bd238544548d40a357328c72f843b1d1146a665184311cbd469e72f842d1d114696016807e9f33174c7cc46ab8d561a9c71c51a385b6094c0e751a19b8238d474d80392101466e16d8e5aa3331c948cbc7c91d69465629e84d0a3230adc1f2518b87423f6a8c2c51b0a1a13425dbc015176d45ee21881751cf2402c6a0465787120aa43048656a2e714f47634fefa336183c3618fee981b0b046064b8585522e128a7c54b071e0ec42b287c70f921f447608ec30e0e391436483d10cf6198c19086b8a2870ae41cf833aa2670e3c154860922522e12893c2a9079d44867b38566a22f0c8c1e7510b8bb21082878c5a70cd643c2882c39303412d3619b8b4c8cc30d5c330489da15222725fac33f17e92a462968a9095f70edc57d40ab806a02aa3dcc3930f7144061bf80510c020db4138473f80c61cfa877c38f22651b661da86d8977f01b471844cb872e132a203c52d177d049e203812700492dc61c68b708b5f20fc0da882283c716bc0f150e98d2613ca7aec54b1eba158a872c3b1075e0eb450650e3990a10e464c50e187321b2286fc2050d71413e8278876a1ab3d3c4c9404f83c2013a56cc38f15b12c3e1a78b0ea19b004c00480d096e32dc40d14107823e041a864c54b0a8e275a861cf0513313afe24181f506f23afa843c5e70b2d092612485fea107420c64290871931109e2be8426a17b146c28684d486e30dc41b382f2a17704ac0c650b58a960ec47b550af820204f2845c1c5211542b61d88f5e9f3b0e747ce4139874a04e2093c4ad024d427621e8e4ea11b0e340d15083a10639542188e6ea11707241365087885e3232841c437087a39220f6c38f03d941de3008050820f12c408350759e86102437c85bb05ed1c861d88720a0e70e9457b82f505e607145655017838a405a099c34b026615a281ac1c5206941ae4ba84e112850b164be860d1391049e1628126a0bb16142c98616820f0b14083410b8afa042a827c1b71075410e6b38d870c92364281ac1c7045d408e39284e0a03339a473f8437192540364d981b7128d1f3e3e7891b036a250a3e7c1b90f9d40062db8408953f16dc54f469787821a5c691404f825e013a7fdc6bf0586410a7f9c06d00de2d6a554cef915520e127f8c06b01ed1c861c78721164132ee65d82571b5937566f68dd504fe38da7f5c5410d152f2600a8009028519be3378bc89de713847798b848e9b3b643a688429fd302748c54fe38762276276fcf250319096e30580bd04b52b761cd87251d8607d456e80b71dbd3f7e4218f019e0229ca79acf3510252aae2da91850c1d0f564dc89a107122aac1ea4fdd82a6080418d478f8c121e3a0f2c1e513591fde2a087f69fb715040d74fcf868207dc7c682869f9b01cc7974fbb85fe34ba7dac3a121f507960f289249f53033c7d1c12903510f8e1de83e2863f072c010801702be0c7a32fc1e700920632166c65f05993e5e1c98f969f370d5c0c54f978a6a430a7cac19112992fd60a78bf49f231e0423d4f8f871e0c8c2d38f899db63e127bdc5eb0d7530d67df825a8eef044461a424d8722093416d82d10eed3de6349815e85c70e241714f779d822f127bac38f0d9519762f1865c9ec308ec1c887129eab002c00d81409e9318c42f442d58f6e1c4c16a82589e8b14043654f3584760e643db871305a22b9278fcf071e992ace3038ab29dbb07641354bd997b23b7278cc111027633aa77ac68d1d9d0c36192830c9dd71bac8754edf8c0209ba1d9c3b3219136ce1508eb69a470b2c18b4d0f855a07dc1df8f0a8ce7134c26a86730819334633e8fa8991716342c9862a988719ac29981151e1930f61dd839f055a3e9261cc341073e0ae48804c35822a25a2618c39514e530b65ea8f050b4d2a2e1cd8a8a98530ca45b887889517204c40d8be11515309634986ba9843187c3118a1c981b05243b243e3873e0f8a605c341062d0f7e1dc833907bd30262ec8596980b17cc11b4bf797ee0a1a5fec32313592fde1bc848097c30e6c5f04bf5859212023b2c3b50cfa1d9423d47778eee20343634bf184020a525f6c2cb0cde12aa5f3c6630d6d2f863928ec31dba0b747684bdd8ce6) (ReplayFast.packedGroup 6 0x17c2f5823704ca0fec1968637183d05be35f868681030e041bb861b04fe0a5c2f988c080072ee40f7821f00be000c18984fd16de2c4402b85d11f3e05d43a3831d0aba2f4c01780810856337c3ec82cf02de0aec8c181e7187615f485087cc82df00240248aef084605ba2aec21f16de05d415d8523059e1f6227ec1ef000613f4132855d0c6e2dca2aec2650626015c7cf8747063a18dc58981750fb20b3c2ae827517ad1576132852304c62a9c014807c89fb000c0f783130b86099427e8b7315fa2ddc2cd85990bda1f6c7bf80610ab9166621b855d81aa2d8a27ec2650b86015c04286330fb613f458b8b131fae10dc06a8b0684cb1b0c13244fd80ae02143a3831d02ea020c0ba8057010a1d1c18e8275086e0cb206ac6c30d7e0352196cbef179e308c2ef903c8627017c53e426584ca2e5202ac62b1509000e0f7821f00be000c53e8b6b00aa178c6154275887a424202ac3f50d861b040e2903d0b2e166413a8c1b00ae01545864275983610f45e7400383de087c1be8377062a017c196903d03e2315c189800314fe29ac13a8a7480070c4c00184fc86271b0435f8b1116362c1c5818ea50d3e137420d8fd318d5000e17f817500061e0c1898bf280071b0435f87450e8e1c7c18e800301021374017869f17c513f65b78afd16c62d7c0ba84638b3e429a196cb6b00be07bc10f832d0bba30fc5448b1b17fe10dc18981750e8e0cbe18e8082865b170402f8c5703de087c1be8377062a17a419682ff160e2c5c27e87db0c66188c231432d8b823fdc31987db0e8a1dbc2be821f00be1b0c5f784fd065e09dc1568611065a175c53f8a850c6e2a0a196c5c100be0cb453f8fd715050cb62be85c102ea1fd42ae832c8baf017c0ba8437065a337c16785228abb0b3c01381e689fb2994588843720762c743508b18865f1afc1978a0d0c3e308a197c6231845088660d843714f907be02f82370bde07141be8377062a017c11b85b303de1b0c360903d0b2e0fd40f885f30a2e14741fa84fd06fa0ddc18a86bf11b623c447b867d17862df417f8b1a83e329f45f78431179d07be36186c10a2e1afc2eb869f233a165a02fc20b043a088402f842b1d9207c40f790b906fa0ddc18a86c10a2e1afc28e84f50d3e177419741ef9d92017c10e855d03dd1b663e789250b9b26e40d9894c83e3017c21581f1201615761fa8ec90442087411286c30d82071435c85bd0b2e177c197cb9305af18fc61142818c7e303a0f8c21d00be3b240f7c18117de10cc5c986451b7106065f7842f179d03ce31f8c5080bf0894079805f03022fca02fc0f3044a411431982211776082c5b7821d172e017c5888f7f0d7e018c2e984631fc23e647c3870904ee0bf42ae84dd1faa30da0c0c2250416087411080f3172e0fd4822863317762dbc02f8b110d8614841c185170a1e07140c08c370b9a09fc0f881ef0602197461f41ef986e2e5c2dc863b186506062148aba80bf1b0c35f805f20d20bfc7c385c103de399c61b40f3a08a18cc110821d0d861afc5c980f31412171c586805f20d23f1c0f98f8717822f0c13b917a81e7082c10e8b93153a1f743c280f30b82171c0c08ea481e7082c10e8221208a2e4c54e87df0ede18cc36086bf0502282480a81f31fee09dc17e855d01e6178c278869e81e73dfc3198f871fee0bf456a81f304f209dc360836f06ee1afc51b80f30d3e17745fc8a5f15ea3e642a683dd167e0f2c0bc8933065e028c16b86d9148528de36186bf09ba106c51b4ad58d821afc5e085dd0d3e1374278841b1765157617e8221177241143198f871efe021456b8c4f15762ffc2ae8f98926702844994a0984162daa0c0c20b07ea00fc36186c10a1e14740e2903d0b2e2d7c2de81dd16f200dc0c08ada85030a042148a08946f45ec5fc4a098416282405083588503082c1408b6b00c62fba504cb3100c62c8a140c20b044208745c98281146e2822560c6630c021b1251bc0e3146e3a2255dc22107ea089436186c1038a177c8a58596946f038c51b8649176928de180864918292826140820b043a08848228b930c66282480a8ad706022b02504c64916ce112c1ac8b2285030df41bb820b04420c5c10e9045172618cc36183810d7e28dc14a8a090502405413f863515a90a0636186bf15760a0431a8b76941302845044a37841641143198a3703e22daa31ac5df0c6928de1058b6b0142082c10e8221172609fc1be8377062e034c20986bf146e154457d88170e0619242455045843a41145c951a98c7a2e2c2ef8ba0a08b082c3ed8a9d1d9106060c080fd208945ee2ee8634a07b1b0c36081c507e616fc2cb4ec9844a306a733c2770c692a7601f86c30d82071473383f51d9216fc2cb85df0c8a18fc3248c45153a303a764c3f50d861b040e28ec90b2e17042ef903d0c7e2f6a764c5b90b7a3b242e3864516e53b26322903b1891399e7338bef18d62f3a752c5c50b8e2d8a744c64916cd399e32286491b7137a631f8bf89bb319246074db9983e11446034d0d96d62e4c80a8acc99bf2fcc5e9843114fd33562cf859d17bd32e62e987090fa6014a655c2531ef931f6009846698ef094c65c4c71893a181c2034c6b8b3e10bc7de48bf874206a2454c6211ebd1cee1cc8609080d1bce35388a90de61cd610c8de88de71cec21586ab0d4e1bcc72f917b1945)) (q (ReplayFast.packedGroup 6 0x243c0cf839b0a7606740c885910b06008c00c8011003e240c2a1860f08c229cc30388011016307459d87051dda12bc2a284b90ee9098e14088810942361a0eec1dd04c50c4e15b8eba85d70aec0ea826e84c70fcc0fe8881073614ec01180190022007c4818a7310161c14257810909ae19dc46a878905d220da04dc3f507f2026a0fec1fd033e098c3e487251d8607d42388c1084c70a0429d8eb283fb0a0429d81fd0aca151417541fd833e0fcc3e481fd04c623ea175c3f507f215942a3854b11fa026c48442e987ea0fcc2f980a308b50a061408880851b0ec41e84281891a0fcc1fa82758be61152132c39b0e4a3b0c58a81f484c71c947618a81095d07fe7828c1083fb1c9476184af097a3b420eec3f307f214f40ee84d303df198c0848ace83bb0fcc1fc9194833f0fcc6bf419595e6304201dc03b1549064e70984e31a51063e1cc86090a5a1b2a0c1c7190f0e100a079c6471d25020601c840080ff15bc37840618d861afc14685e0805f00bc0be87ea80ab10dc5f7403797de306c2198db88007000c106803700c22fcc1038b8b00aa37a2030c1c5000601fc2dc85e7040e08340308b97173a1b0c35f86370c562e82030c1c5000601fc2dc85e70d861afc03086450c7e18ac622407f8d861b041fa908680bf14b48a7403780be00dc001820d14fe081c53786c30d7e18fc80d8a84806f00dc030c003041a306a02ac6c30d7e406a01bc003040e1b0c36085c5086e00dc1f985bf1f2601543618fd700c218fc3078c4480c31b0c3078b9c80ab01540018037207a17940ff81fd086e17143ed8f7f14c613743f0831d00c2020c0b4816301fa108a030cb0d00c230aa02ac003006e1b0c36085bf07e63e4c1048207170618fc5e04037886e0164001820900aa2ebc635802f006d015602a84370b8a01fc017808114c2118c0bd80f28103167c017808105de1fac01784370b8a05ec52d80f398d61f743ed87851efe03cc3e28a630a62129c26184610a9a419a040c5bd0d8219e425a8c6b1e2203ca03fc05517be16f40018207170e1b0435f864517ae18fc5ed86871189015621b85c50006082402a903b0fc20c7404181ef175d015621b8059005e403c01bc7e1063a01fa001c00316d500ae0cf80f880070c4c0018055005618cc3ed8037086e020402a8fbd02df167461340818d5e30ba01bc02b0c661f6c3a0878500aa000c10d808102de00dc81e4081810205be0b78b9319aa428c21e863f065905be36082eb0b7a19e425a86af17ca03ce2cf843d1fc90206246816f01022e4c35780f282df171c5a28f42806f00dc32491a8806f2e3c5f485df050100ae02b80550006086c015843d086e00da079c0f301aa3002040c59d18262e945fd403797263e1c196402b80aa000c040802b0d5e2f94017816e805701540408193032a015c001821b00aa020401b87e1063a1f6c7bf8f87202a171c7fb82fd031e09dc5ed8ac503ba3f1c581806d04c62f1c7cc84dd030601fc0158ae284c71b0c35f863483bb2f6c36186bf22f62f8a0cac0550102064c3f0831d005e2cba0c9ccd5214500de2e38057170e00bc2cf816f174617b42cf87dd0fc21e1418e8fe5006e09d425a8adf02d20124174814101fa2c040b88b2882df167c36082eb0b7a19e425a84011e22428a040c00304362e4c02b80551f0e02046ec8055031e09dc7d8408180ae3e1c81e80550006088c04085dd1845020681e816f0bbe02020b7d03d174a17a2040d03d031e09dc35f8f4880ab000c1118c1a8053233c35c40038052000c60d40298bde07142d98029043e015436186c1207a165c5f7851706ee1afc1be851d179e10c43a18317010217cc47b88db0cfa13cc478408196fa2e9c1c083770be605bc14b8c4f04fe230202ac00300be071453f821f0b6617bc81e8a7500521b0c360859714de29ac36186bf0326020402a419387f607c2014c6c30d820fd46044003862600a402f85eb046e2ee4001814703ba0fb42e28059086e098c017859f18d61fac3ee87db0fc205f43c286331efe3f941ff841b0a62129c230854d03261eec38084e91f3e2c8a0c9c193032a29740e186fa84c710dc2e28263086e1f8418e8b2d02fa020a0eec02903ba2f3a131cfd704ca2f5a0eecbb90006167c21e832f03ba1e143ee85ed21463a942148b7c83bb10f42cf81dd063a1f848518b6a83bb2ee4131843d03ba133c5bc803715b5133e02b842304e907762cf843d1fca12d40018bb9065e071402480fd16d6015c13a816902fa05040ee8b310d8614841c185170a1e0fd432e8c2a865f10f42cf85c30bda1f6c3198f9f16d5098e21e859f0d8216f413185c30bda1f743ed87e10f0a18cc18e8fe51f3e12d433c82ef15b605ec04142638b7a10f42cf86c30a421b041c185170a1e07145f783f50b2e19742e085ed0fba1f843c2831d1fca098c25a82ef0cf1098e5be8af900ae05ec13a41ef82fa2cb2014cbb900be17ac11b81ef06260cbc00184fd01fa2dac13180290b3616741328c48805300a421b90a30fd61f840b4831d0e7e423c0368acc865f13f4267909484c72ee402f85eb046e0c4c131832f02fa2ce2131d03d0b3616745568c4904c6042a197c1ef06262dac21b90a3065e1f8227ecb6b084640f42e084fd00562baa27ec4370d7e1fac3fa859b0c4609dc31882651889108e0bd8aea83df) (ReplayFast.packedGroup 6 0x1cfc3e681f30b5d00663fa80190fb2018a00cc3e911261e0c39a83f3057a006400f848d093e036c3a3406387d2224c3fa87df05d2018a3fac7350fd70fa42d7c8930b5e0fcc2c88583019a004430782ea8f071e0c1f947d98f8e3b0444c884310d11e0e15e85910b060334307835520b11cd63c187df07d2224c39a87450aca1f1c3cf8ec107e61cfc44c8885108621a47b280d30fb11f7e1f983e91126149c297852b0d16214238ccafb0e311f6630f91028fa7152c421458b876e22a20f9c3f3073e3bf41f9858b003207ca3e6c3bb055e3c2a3e2c39f1df91efe066826a8f5b0e5c5b043f985661cda1fac34905663e721f9c3e907f2128c1fa83f30be6028422d478b9962354c12b8d848f0f325c21883591b15184e7478e8b0c7e381a1fcc5910b06184c3c183f91d011e0e1f4849911251dbe29984a7022a43c2031c56500c60d62198c39d06611db61da8f5e8acf06d42b387b88ed7079c11c475b87f2369a3a3c3590b5e027c07b419f833e20fa3a2c54b11311d0e305884c8e7f16442c587350c551cde1d083dc8e6b0fa401188928e3b027c25140238a92008c298871f01371cdc43783950e39008e298871f0e6e1cd40118019066e0f2404d815e8e6f208c0dc887a8e6b12642a4852d0aca1f44383882310ea173c43d471f8dd6352a38ecc7111091a1e1de86868e37188c7814719833e211a384c43719051a1e37591528d031e643e5465d9ece0f42325d0230f9118d633b8a6c8bd32f543d684c28bcb19ac67c4011804600441d380cd1fd605040d445e3892644522f0c23b054a230a2eec5f308b50cc6198905485eb0e7417a43c985860f041e445d786aa15a22e9c38f22610a16142871a85eb0b0c19882f48b9f0e3c5a145c58f2a1f022dec5490b6712447b645679e2a159a2d5c3b71eb916960cf885a8b3b365c6bb82db1aa9166e3e48ec30b4d16661f488928abb0f045a6454389321592298c06305d2220227ec54b1c89133e7ad855e897324244cc88b687d30fa42f984b8897b154c27944b987ea0fcc1f484a108a9118e249860712390fe6303860911590fa603188808327064c6fe432b8aa613d2105c2510a6240220f9d1431e5d077629f857080c7133c1f981dd03e60fe410c83e91bae018c116820b044a118c1fa84b9234e0fcc35686a71cb6397416d808506021dac19544b987e6077426781f307f20fa4116820b045612e41e58d7e87d30fcc26781f303ba0fe4116820b044a118c10c83f5085a00e46ee8063234e1bcc3568e8708023a12105ce23085a38aa0f9c1f303ba082c1128dc9099e12f41f481f303ba13f41f98e5f1d3e108c8d744bd83e6077439a820a87d307cc0ee820b045638520f9c1dd041608b410c82250456133c1f986ad0d4e07cc6fb8ded1b5a373c7088e130072018c20041f384161a9c35681dd045a0864112822b09fa133c1f983e90ba6018c2a181f30e823d0425e8db71c46396c2d291a2897b0774105822b043208b435384cf09fa089435683e90ba612f403181f30e823d041f985430aba038c667455d84a6014a0f9c5910b163e1c0f982770aba02143178dd48abb16442c5862f1d41150e72b8dc11d3a38d474d80390803100404244bd899e13f40ee820b044a086411686ad0d4e0fa42e983f30e121d047a084bd2342395a25ec4cf09fa07741058225043208b435686a707d2174c38487411e820fcc24284bd0b4a094c0e784232336388a25ec4cf09fa07741058225043208b42c586ad0d4e0fa42e987090e8a1efc2c88daf1b8a371c1808dc30ca61a04367862a8847094c65c43e987d20fcc6eb8da91bc637946f381c10b5600e465586530b9e1ccc30186f484170fcc27e84cf03ba082c2178e570c8a12f2105c543099e336c10584851d29082e27e8e930a86336c1f98e55099e07742c8858b0c5e09dc0748d911986082c25e803304aa11c46f085d3017d082e10a8211041638cc7058dbf0846014c39b875b07960aaa2a1c0e303b913f62c885830c1d133e0ee85910b060fd42678ddb042208646fe8e6f0c8a183c73844cf87ea0fcc72484cf1b7600e40ee84fd1cd210e4737822b045a37f47138d83079639e437986ad1cee39d418082db21021db419544fd87ea0fcc72484cf1b7616ac0ee84fd1cde08ac1168dfd1c4e038c0748d8319ae32fc1e5827d04a241b4298c78b055513f61fa81dd09fa03b46fe44fd87ea133c6dd81dd01c603a466b8cbf202a1f4c84b44cf87ea0fcc72481dd044a08747378dfd0872171c73480e301d232fc38e8cd6897b0fe40768e0b085e37da25cce03085a37da231c3f507e62042211cdbf04a63a4a201c25119890fe61fc8e4f085e39fa1fcc433085a39521fbcdf7086237f20eec1dd0856128c1fc41f18856128a04dc557013507761f983f503e20fdc1fc81dd0e150fe61fa83f307f23214646842d19250fe61fa83f307f210d421d8e4887f30fd41f98e4f086239a21fbc3f507e62e6a0eec3f707f215ac2b68524833f0fcc6bf81dd033e100c2178d908837094465c440387ea360a0cfc3f51b06067c6cd44018fa642020cfc19f08621bcc35686b318c6365c6cc8d770b9e089410c8d551aba00e4031830114ee42021ffc43d16b907fe0ff84ae865f0b0c1d19138865b430c2704281854e3d3a131c53b08e630420fec7e90c9507760fe826303ba))) (q (q (ReplayFast.packedGroup 6 0x182470e4881838e072c7ec487d8c12217a437c87d06ae224c246809d10fa063444089bf10de0afc15d82b511be23a445188bd0c0e154447648939f5a21da440c00f00422202442c35721e5220629e853f028521f62c98585071e21ac43d8357013a21bc80b82bb056a17cc42f861110ca21f4304823b075e1bcc44088710646195c7c28bbd05aa1df2440c60910ca0d5c2c9858d038e072c3f58c0b11160f0444a862d0c422c7c6208f351c7d21ee150887586ae21be04e903490d314f44df485b95ba2f32428cec30e4a0e545f08bd91b690c3633e830c909b0ec444a484786822ada422c3c30c5d20fe2d38edb03e520de41d811110d5208e16d8ace902320ec616886a8feb209c616881c8fe3044c08a88488fd7055c26d47e1872606cc61447df888e13ca3eec5571de91f6e3ed8325064620aa3edc827064e23323ecc00f0042072c0e282f305e219dc09e47c3913e209408888408f0b1e0c6ab82511ad51e0e12b82551a9d1d6e23e8c5e861b0b0418647478926440a04bc09703ae08ba255c69d0aae12ac1ed8f588e8b176480947418d263f3a31ac6351e862c3a39fc5330e291cd630686f68e67104c25284f28e330a8c7c2470f8dd218ca2dcc5470b710fe61a983f88def0e3c89483d288db08fc14a8ef708da09aa34dc5550dda0ef4371469182121c94257466f83660e2429d8c288c6714fc81c45e98a6a046c2f4426184c2099c1c24617a102194c39987f10d050c0e2aa863085ff0c0c17f8dd08bdb34b41808d208133124c1f3408f8132023c0124589815a010c00842038b0e0cdc16185890afa080a234c68f08d1171e0388f3a8b7314a42b145af894e151c27345a58bf2141e05784668023004428341278022049a2ccc01120e5165e0088af68b23004476f458380222aa2298c01115951486008866e8a2f00445c643db80222a4a1bec01117b9091e008824686ef004455e430780220c1a18cc0110d35074600881d084070044101431180221a42110c0111e4908460088f268303004489b416f80223c8a05cc0111f4102060088596804b0044012407f9e72161c23340618aae1a34370405580d64092029c4a70a6643c201bc041081500b6029803700fe02e402a80030a42145c287851d169e2ee42d0806117de3ef43ee8f411ee62bac0a68c2702de42040e7802d006229f41888211203a2e4c1298c1e80a700dc03f80b900aa2f3c7988003169e16843608bef108a3ef4167816f0fba1e147a080810dee014c25a86790b6a182c60f40619e6201fa01bc07f0172060405c807f1e6217ac5f78221006e18dc3228c2300c22e4a0c0cf31030101fe05c85eb00aa000c03f823485af202c38287b8851b0c8c401407f817217ac02a8003046230bc28b850f0d7e01fa05ccc1b051a08ac05c416f82de2ee206ac6090c0e278205ccc1b185e0a3402a80b9042603543568a8681ab29ac0018a6914e21b0c360836f06ee0df433182db05e603543538a8881ab004433d8301062e232c06a40b980062d3c60d8c2f00aa0b5c356802d1772309c5f78b39210201640be80b885af306c2f886c10bb21b0c298428d98360a3436080550d86004481a80d4851b306c02a8c2f00060dbc1be828d0d5a0bca146cc2f00aa306c16b86a700ce0a3418c8b9316720f2c5dc431986ee0dbc1ee86bf145a145c1be851d1e7a13cc5148c2b0cfa287c10c8c0a85af30bc02a828d06ee0dbc1ee85170d7e0df428e86a7063213dc2298b9305ae28b450f8a290cfa30aa16bc3db00060e041b782a905ae09b44f243db8a3a1ab428784d100060e041b786bf17260b5c13682a913ba277c4f489e319a2278216bc6c30b5a183a146c6ad00062ee45a7816f85b6309a06ac5ef200d01fe07682bf00fd015602a85831835015602a85910542000c2c180d500f608ca06ac59101aa05ba10ac28d12fd035606a82d682df16441ed816f14fa12343228db9030105be2c8805507b6160c61786af0d5205bc10a85990fb618cc15080e31a19085615085a480ab085453e8f3100aa0d6459c4591972630bc1ed85af0b2216e42e385ed044e29f22f6c437005a2fbc06a8c230bda1c3c0728acc8bdb1d047a08f7d0c6e092c30a8c1e8b8f171c2f687e1063a015c1ac822714cd015e02b91a48b73083c5b545af80062d3a2c8c6af02dd0f6e617859107b62e4a2d2c0030465166685185ed0b862df21edc5170a1e1afc1ed807e8b23160c60d8649180d160e3598c2e8a87188c30f8a1a8a631f0c79c44b980220efc11f82c31dc22b4c0cd9101160a00947f98bf086f30de41b582f085d30ba44bf446f802203247e8446d802216e446240bb802202ec002446b801a3f2a1f9c3f308da33042358cbc88db11bc2388e4e87e73a04662846d1cad0fa680689ca85d324ec0db8974851b24ec0da89128507138c6c140118a6200420f9c38906520f420cfc3671e55026e24f8023899e210a008c0110b3100662aa86e08023004400c887a80231fac0cf8011004600643a285590b22160c30781f301360334158906083e716442c1861700321bc43ad4011804607cc3e387c90fa23b047618707051a14b40088bc51191004657d838f09722c847a786cb0022198c150860105050a3638c85a483e71524031c52d0a85007e1c6828c80330fa44498023003e0fa444985490031007e39a83f307d2) (ReplayFast.packedGroup 6 0x72c0e7869f066e1f641b3824f82be0c520e7c83b15a20f1c08a81cf10760e34445884d112a0f443bd8ec108f621c20e7c1c7066e232418d40ab9ba63eec6fa403590ea094c13e800f0042071400e81cf027604542ae80351ab635cc67d87c304a2034465b403584a6073c0e381c5049e02ac01a88af04660d04050836e806b00d417e40ab84fa094c08a855d015635ba127c6ad0d5e22ba055c25304fa04542ae8021001e04ec67586df096a1f0c59381c51a9e2c9459487db0b520b7c05588490e721fb4336905d0caa0ea46b587851df2093c0fa83ab0e55157641b881d036e20d21b7c27d022a1f6c36c82a90b310bf613e85ed022a0084007813b002e071435986ad0db2057467686191aa235ec16f8826806b09f408a8021001e04ec2c9858d038e071417e8341115e1ab4353888106362044184862d11921b646758d6d09ba358c6a78d6f1ae200d42e48616839f094c1a688af206a17cc1b785930b0a1f643088367059e071c0078021038a167435686a705ee3d4c09e84b50aba37c46f78dab1be616a4329866d0fde1bf430481ce8abb164c2c2861104fa1574706459d8b2616143ec861106ce09f40e38017004237d470f855d16b63de47a9455d8c1218921b7c5930b0a1f64308838706ce09f42c681c703920c2414a829701ba18ac2ae836f0db20f2c37485550d561b8a1b7c27d038a0dbc37485990f0a1e0c65945998c4a214c458436f84fa071465b8d7d0f0a1892129c27d001e005c0e2801d06de0d3445785990d5a1a8c82e8e15061222042ce8d7d1ab6369c12986248b3b0f2c71c436f86de09f408a888e86df0dbc41887db1082167440f47838f0621ba2cec3290b2616140e381c50c22167445782330682028441f885290df32b41298cae90a722844538803093e44822cec1c50b3a1acc6cd48419062227c82e883f8c120aa46b5483184fa045440f81b9111d0d7e41f835f188520a61608c429023071c0e583c118150dbe13e8811115e1ab4351836f1ae635f418488810bd90dbe2c985850c2209f408a836f037220a2408c27d022a0c841a086af0d62071c0e28233102203a482e882906de06e46d08d730c92363a1b7c8250c120dba414d05d11622acc1b748118b0a165433c86631ffa04246cd888f0372209c414852d223920162968b208fe30eb443847db87120e2c44f46df8dbe204441846df8fe2214c46845ed8fb617b2312c8a3104a0c9c45045ed91962364194882887b30e64638436f8552387a184c30911360aa445e4309854a0a9c451427d8396071413e836706de0d24179880507b10bfe31282ff0bda349a17fc30905fe3732312cdf305fe34b21b7c6df06de14b413e83bb07720ef41d581c7038a217c435889510e221941cc854b058208ec42088010d96189436b88131ec22d5c1298ba890833b043b886d7175209fc5bf46df84fa0eec1de85930b1a161436f861110be225443282a511250dbe363888e84fb0d4c13e836f07b90f661a288ae84fb0d4c1ec827d07ba0e1c1ce83a1110e227c45783e51082071c0e581c50dde1bac35388b1116a0c5c45083b5115a027443748ad8a9614ec45688130f9222e636b86390ac9221e304827c87b315dc1ec8fa484fb014477c827d0aee0f661ec903490df210445881b5104909f60288ef9073a0e8413e835307ca164c2c2800f0042071443788af013a1844356813b1c8236c468182df10d521be45783e50b26161430886ad013a003c010813b1a1207140bc882705b20b746e5427d910e0e741a98593038e07240e288af07ca21bc356895101ba35ac6bc8d571abe369414a8ccd05b609f445c4887838e07141a9822e90df164c4a881c5196635e41f28d570f0a1ab444f82db1b49215e0e481cb073e422c83b8384908b413c447476586460b043b248119022209a41bc837037206d4425483790ae06cc4734811823620720b2c16518fe05e4629416582ca05dc68047f58fea05c40bb8ce48feb314c0b58c5a8f0305f40b88d328d8f1e9408a45e589423eb208ac86f001e00844618115119a20ac2f2853d137e23a4645861f0d8e444c09d884b02222312363c5930b0a228c30886091b45179641588cd0b0a003c01085950cf205042f288e2822b04543fa88c310de164c2c291130c221b1c46088248d8f14fc4df838f055218246d387811b4a1b1c357880d1af21c1c19481ed10711e0630481c51aae0e3c16d87808feb045429f838f1186444c44f89bf0552211208ac8c310de161400780210b2a04ec41b86790fea045440888d0822b221c08a88538222214a443ccf90cd6221a41bc02110de003c09d88c510de20dc40f48c58a7a26fc64588c319f633dc46a88c519e5235646181c519d214f443781c70d661ab43538ced1d8e33e43ed88c905b60c6c46548c9802e00840af48c58b26161431b860f19e9230e46188c51182232212ec809101a1d3c383825d06c20f3a460c86b0a7e26fc19483890f03444c42f82a9118221343c048c9918a14fc2c985852226228c3088609137e23a4645861f1d312316461883b036621da461c86f103d179608a85e4908b233475b88d68feb21bc3fa88308dc3164c2c686e3108a1b82460c84d0ec2225245bc8cd1862237a411cd5b1afa0b6441148ad8e4a3b0c5f08bd91aa1216e191885a9153164c2c283a71133183c84548938c42)) (q (ReplayFast.packedGroup 6 0x3b04761875283a72ccc0e9400f801e144a07dc00f01f50df6007844a863f003c2c44319801e12aa047c00f011d080e0078202862b003c25c4311801e11ba008c00f0021049e007812685fb003c2c842f1801e14c213ec00f063d094e00783da8443003c1be4211801e0bf20e8c00f0631073e00781d08393003c1884181801e08820b7c00f042102ae00781808103003c0b74035801e0202012c00f0049005e1db8754801f003c00b88a9015600d443b41c58a7e1ffa055c00f115209f200bc00f015607140e4800f006a092c00b8d66838b212c0e48253001e164c2c281c505e2212c007824b002e073c18a42f19146184430487850329094e00788748393003c0e4887505e1072600780ab8ae609f2007c2bf001e21da010c6090395003e055800f00420a84447838f0a5a07242cb82b10a92126439d885e83932a641e940ab8156146442281c9071e21f415a82a110ca188c44781cb893214b476240ab903e06e4447800f00431c3c055400f839621dc2c6800f03922094150860904a5003e43b8895178a206c3838c8b0396165430f858d03920ec415085930b0a003c01081b9092a1b1c29f8611071e19643f183cf01ce05f443e8ca68b2b225430f8c8b1b2916360e5887701562d2c44a883b05422cf20e5c877039620ec1c68519112a21146d941cb8a32072c24ac1c9112a0a842c9858d0b0a1654459916711fd072e44a83b103920a8442f8609092907260e581c88a331b1c8af80aa84e70dd428c86e4839307240e280cd04e5165e1d788648a730e644cc860d21d9148629690fd0b4d073e1a681ce84e70e9c139451f8a5a1bda28bc17518c5144e29080fa83c3012426b40fb8a820844763405b83c2165a01fc237007e08c2003c0fb00b6001a264cf31046d11a635b86f30d79058e006800902c5112e0cc818122010ffe04f818a863f0cdc18f4261800609821fcc3bb07f10f2621c83fe870f0c946064307854a0c1a16dc51305b50e060d98b6486ef0cdc1e441f586e607d21b7c07111390b56374846884af112c810424d87220b520f5c2570499070e0e181ea82df0ad40b7431f877e145a183c39915c90bf619b830685b7147c26441e38b5a078a13cc343184907d61c08376838f0ef4375829c822b19742b14017802e0c7c150836f05420e7c1d188a90d8e211200bc31f002e0a842b9401785fa0c7c0e481c50542072c845826f1d720e1c1d380170542166200bc86b016e0a8441d80ab022a0ebc00b8191016e071c0e281f50e461cb44068ed105a60b6c3b882791a990456055883b038a231c1e8811511750bf618f82a10a720bf40e58599838a07241bd884b04de3ae405b81f50e5a203445b42fd85fa0c7a2b9c39f06dd0bf60e387cd05fa1afc64545398a720c7a2aecad90ef914e60e481c505420dec41d82a1038a07241bd80ab111e2b7429d91968613114c26b401d87860e1200bc00f002e008400e8b71061214bc48143d1871a216a1bdc3a70f7d0c7e150827d063d0dbe2c9858511310c7e01a88a2862b212c466800f00423c6441543098a722dc2178c2f110ed0b8e19182c105c50bf61dd82af10ad0be6392828b8f921442129c83922ca20ba0e5c5930b0a183a08ac83b10d6003c010811502d20ca4088813b068233b208ac1c7022a072c3f5881e83970d0c40f4115838e072c08a868f07820c7c1a18316822b2254435883b109a432405583c7038a094c3be811506861bc4428425395161b5c297838d07a20f4c5f087c90c82159208ac77d0efe1c943cd87b906f620ca055c83b01560bf414583c7022a1f641b383a3062a06cc17c83c7022a1ba4184884d04a50be61e38115038a0a7417c830906dd0c56145881e85fb0f1c1a6811485f3241419688b485e32b4441d4253838a0dbc129428b90760e341e3828b022a0d3c42688950aba2dea145c0ab0aa61ba434686e0839f0e8c17840ab839e155441d83c7001e00840e581c5022a1ba42b980ab0dc60a2c56882fd0d4a430409e82f907461fc429d913310bd0bf641d8021002e073c37485550ae6059c1458ad1078e04542c985850fb20e8c308858d001e005c01081c5003a43042ba813d01a2128430c8f21105a20cc41284150f150a2e0e786e90aaa0f1c08a8021002e15cc0b3834f062902ae1e381150042005c37485550ae6059c0e3828b069e062c438887b015603b42ba428b86ce0f1c08a86e90aaa003c01081cb038a1f6414586a505f2430409e428b8dd21554370424f8c460a2a0e7c24f078e04540e7832105fa1f641d18367107607141848ad106dd0c260e381c905420c24645829686df14ec39081ed0cc61df434882f6849f0f1c08a81cf06420bf43ec8367038e005c01081cb10720c9c12788dc85fb0bf444a42538a7644cc12982f085fb20ec0e78321078e04541c683b106de0bf42ae881286df20ec1b781ce8abb14ec0e581c51d861b24608866305e60e8c3048a7311550dbe19083c7022a071c0e581c51116153c1b7831711020dc4432866321ae210a1b7c321002e00840b38315813a062a17ec67b0daa153c44542f1839607140f7c2f303de0bc20e7c83b039e0f1c08a834f071a22541d882fd10be21ec7788ee285fb14ec1c681c9039607141d182f305e2198c08486c90ba6202c150870521b209aa129c3a31169073e1e381150b1a071c00b80210b2a) (ReplayFast.packedGroup 6 0xec44eb4007828a001a0e1c145038517b60a287bc8af705142bd459d828a1bd22cac1450df516460a287d48a03426437c8ed4849b3b0c7ba8f830a0209322c6c38f088916262a4847280430e640104561872a31c22aec3ad13550f861de86eb07c111b6161848285973bdc135846d059609822a2cee31db612aa29ad0371dc514c637590fe89ff19ac32b44fba16e1f02272c3b906721cda0f7c3a303aa0b0c0f74479871640ba239c2a7075e3daa237c39b0ae642d431d90ac88d3126430f90ac880f18241cc8499080d111e23781ec8883192c28843f1855e417a1f7c38f054e0f9a17ac3111f4505160a2844105ea14bc0c883f107de11a2222c54918e11106220814505ea06d40db852f03220fc41f78879112e20841aa854b23261dcc409880b1086219c77f8ee310c111060a282f5036a06dc43c88210dd643fc24c82a1056e0af4433871b10c1109e15a919e83630e9c06681b087db15740f943eb810e05547cd4377864614c20b5c12b020e203c1888155010e061a0a2c83d028a0bd41bb83eb0a5a05ac22381a882d70e940b5886d084e22221f5c3eb1112109c410812b10d90fae096882086ef0fb429683eb07de0ddc05b80cd08810dde4418f130a82152c444849106ed0fb6222852d0a960fc41f783ec888b06e443c416b8a8214b47f581ab016e11120a2c16b112e051444681c710f105160a288911106127434f44698a92414a1adc99905463e220b5c83d02d60d6c8be8447028a14b429b890082a7053c0a9831086b705ac234852709fe14042968ed706b511a64448447101e1d4a223c0b7019a11161f583ef0883218423c888286b70514486835b11a5109e29986f286b70fac1f883ef0a6619ac2c8416b82d62082186c3a11dd505ae41e82f502d60c3443c8889084e06e42a3835b0a56220a213c65910d90fb659a905286b70e2419483f107de04541b19052861b151c1f583ef1112220c2a0852b1e2602dc234855f0d0211d20b5c14511220c341f5816b17960c340b584b509ba0fb41ad8beb084e29e42728b3486b70c340b5836306b6153c1f68441088e11142398c1689cb14a41f583f107da05c40bb862b0b5d11ce29483eb07e218f47ae86d702ee1894409444787da2faa220cbeb088e29e20b5c5290a9e0fac1f883ef088219c43d384c102d6414a213c06b084e13ea1adc529061a153c1f583f108e6139422086710f4e0d6a272c3eb1796300c1f684e508862faa272c473061a14a42a784dd07d60fc41f68beb202205ac62c8b0888e70c34294854f0ac21f1c59a844086ef14a41f583f1117e0424808430d828a0fac1f7830d1122151c294888306ee447c234c145092222421bbc3eb07e20fb43c987970f5e1eac273835b82d61302186c8970a6605141f883ed1122151c37985b910da1f1c3d784e7028e05241bb887285eb22440a2c54505ea11cc2c48897028a0d6c34d42f58b120c341f583f10a8a153c27281910a6a11043d38469098212fc33e81090236198c43982f510d9139644184e50b120c341f583f10b1a1e5c3d5883d0a7e44fc818458d88e60fac1f7911e89cb14cc18644738b121bbc2c6435b8c3619ec1ad444187e20fbc2a78774861b1104370830d11d621a44724441861a110444b855521950d6e1f883ed07de1534243835b09c911a61f883ed0dc511062208855032211cc4858fad091a23e42a6859c88830c343778633112d0c362c48545088211a437783f107da222441e8659074206b443690eb104221cc0a483b5061a1d9c273454588e62232234c4730a9e2232220c4730b1211042a2854f2196242a220c4410b120d54377866d03220fc41f7887f08d214ec331875488831624444819108e619b41f583f107da0fbc37790c10aea1514246888d10fe208429d85950e2a05243c8887308820cf40ba8e388b2b153c338447388e61626370887888e71bbc6cd85530b1214fc2b886ef0aa6162429f856f091a1b844709113114a182c1f583ef0a6e11cc4cc45898dc221e42c481c7120e216433686df11e916262ca85ed0cda16222f6c19106c617b442745898c3e15441f683ef0b121e84243849706b119c61f883ed0ce11d563ba8bac8ea714cc379886c8e7314cc3048ad910251b8637088828e5700b4292472388423cec2be800908191c8603a8f388de70fac1f885a70cd63e2a371c58921351a7e1f583ef0d3d17b61f683ef092615442f687608dc319b41f583ef10fe126c34f46df8c0e0fac1f7849b04c519b6336865d112e0e3c44186d594e61b1e7bb88008d6f0a9c1c784930c460f9a34fc38f0a6e1a7a352c229044e117a34fc60722490cd616183350ff91a462498b688ce316243d884e68cdb179443c447993321834404879908f119762508ee48c571ec4312c7a9098117b630f87a28ba714fc2b745c98a6e181c37b459d87d60fc41f785370eea1e4c88f4599813e061a2cbc1090319165629d8537109d164e3038c108b23434c3dd458d891a15d22c4c3ef07e21c522c2c3bf22e115ce1cd84068a630e3c5468b208a3301c43fd451386e22d6a25cc311208202d2143c11d062109ee156828683c717bc0ea8eb903c609ec1218671006912ae1c59126892b009409d8141018e3f6a237c77f0f361dec76083b10a9614b445c851e88970f0c1588f0a83fb07f440443db8dd200621e9c7e50fce))))) (q (q (q (ReplayFast.packedGroup 6 0x3caa28ec0d701b21bca17cc3a7047e03341588ef71dba183c2fb8d0e80bf0a2c3e7805f0b1a0be2227c7c9062b3b0c3eb42f985f241aa02fc28b00be1f3c288405f80460ac42ac87c70f921e7c3ca805f155e186c3a380d3062a02dc30387c0862b03d407780a10945017e01182b105161f3c18a805f0fa21c1c3f681f30f923b0c43f844f0b9e2502227c7d10e0e1f243f8801f064e265202fc31500460ac414587cf0fa21c1c3e48ec30ab21bc443f805f16821474132893e862b1f2401182b105161f3c295886684cb0cdc18a405f9d861c9429583810f12423475880b70212440410889a30d92267456e82650cc6135c02f8d87089e3d0a433c72512862bc4433473b9eda25d2145c02307f20a2a196c3a123163e9c18842d78c361d1a145c1c70046156414581b5129e152c24e8c3d1eda0852145c1c70516253c2a5849d18e21cec43d83f112750a2e0e3832d051626042a5849d0c0e15ca145c1c707e20a2c2a5888105ae268a145c39f056e1c9c1454855836a253a25bc7891449008e25b81c70045008631180208ea3247c0da8946849f12742a48461049d11de24e84770ea23b62011c023111e21544c5488f8046273242ac54b0fa620643cd852d2281008e011899300462454011849d0a962154441cf6d12dd21564418023096e06d449e83a1093a152c29582bd21ea26141da855f0f8e3b043bcc8730dad008e0118791124d008e3c8802310aa12da23bc52b0f361de423b4855893a222c4c0862310a9222e1d082bd019a3fac87a888b06921cdc1b98eee8f23152c3c840239106008c4938911111b152c1cd8fde804706d4295894f093a152c01144fb9332183405e84fa9117274c4d1871b135d1ca627080bd0e51222615e90f4910f26644c04883910612dc0e3863110e6365217cc54905f1220e25b81c70c62188c6ca45678ace249a440cc31134521ee1cd887a90ff164c4a7487d80e60572364ced10d9221ee1ca893e90f343340774877857e3af22b3c94f0ace268a102c20509e521d64c084e1129d14462a4851090e7187c4c94849893e26f2415c49310910bd600682f483c70d340f148279a3e346a1afc32906bd0bb6323882682cb059441542e785da0b9a37ac3bf0de91ee61d1913a8b3f0d5c2b444078a92101a28bc1730a2d14760dc87b887c30e741f0427b847e09ea101c3bf04050b6e28e82da84bb0e2c12e431587460c52017c59f005d21c61d783b1132521be296886d871e0452435c0b5004921861d783b1142d215e1938856896f126425b47f18746007c190864a896f12dc3f8886b131614b4430486b896e1fc42c6485b875e216a38ac3af054e147e303851e896f1fc42968549136604e623085650f923b0c3ca860714e6164c2b087c122463e041ae8943132e02dc38a8139096e26d2433c9430f12265a0f0cf4303c114a62958529126d219615d882090c315241c7847290bf0e2c5a1485b8546183428f48598542192a42bc38d1005213e1538eae9093188c42447ad8f5a2912424c60b10911fc642781b9123e1fc448a471987161c621adc38f06b521561cc82a507cd214e0558eee909f14b44c38549109e008c4dd44cf899e1b5a428cfeb1369213e3e789b3130e188c34e89b51fd625d4010c2a500411a762ab868d0a9214847b6899712ea1a741d2868b019a08040d4484d95f6212e1cd8f0090930a943274675858e19d401a424988ca0922422c52308b5210635484f68c973b0c886864a8b1714ac2c545ab8c4216aa41fc0b904d518b62fb85d50c5920f61a88236907705d469c47db9e961f6a41cc63f1b1920de12080b4906b010401e84d28fb71f6c317483380ce01ac8844205840a13d2418c2711dba183a417c18d0296116a416d08509e520ae7e08c62905315f4826465b90523812166c65b059a1ae2414c8271d1618fc74748278c761914746473d83321cf2412d0b304dd20860ea881f95723bba26dc6a708b5080628587bd21ee13ca0adc20102b6136a40ec5490ac1204678d86a70bb63f3427c458b893a162a3fec21903151fc631183ee8fdf12a427980751d9d1fb61d883ad135d1fae27b84f302aa407a3f2c0411fcd1f6e1218270803b1afc11f801c8fb33cc46ee47d78c0e3dd23a3c5490e8d1f56138826f009202e234ec3370d391f3605884668f87425422d469d87821a741d3819716b23fec83f824102b6056401247bf8efe1e6c28847a7871e0eb43d347bb8f761fda3dec50b20c51eee88d8ae08f730ec40f942ad847e0ab4135470986ba1cfa173c00305cd0f2664a83c90e12391a3d8c32706522892063c0c70f2502361a582ad03aa02348c0428d87120a323c9c1550f25033e06380ce8f5329142d38a268f4f152419381148f4719ac4e3479782aa44423c9c15100491e4629586fc8f17054408e8188811f0094047916e8f0b09ac13785ad20f51dc61ca87679e021f4a3aac49d0a411d4e335810905820c8c786471b864a20a237ed1470fa515ee37e857a8df7005400481408deb07dc19f8d22819f033c01246f385920092342c68504a51b8e19b90648dc3188c3a346df877e458234fc58120510a26310823b051220022c8c6530b211a6e1d38fa88d03267c33589ce8ce33b8c2f6cfbf0fad16562ca85ec8cdb14b42b286578f662662325c7251d7d18ae1d883ad147d18965e289d6828b) (q (ReplayFast.packedGroup 6 0x20544cd87010cb23ba44e341b5874206d44bc818f10023b043e98211131504e6296813706ba0c6416b87c91d8604e44d983b1088e3dd431d8f5c827304dc16b87c71d821f4c4c587c91d86063c4bc83a708f604e44d4435d8a5a04dc18c894705ae1f1c3e48ec10e4a3b0c23d84fd1dc626a418ac97907460c5218cc1370046272218ac33708d90c3e1d090d085e305244d242d78a8e158a157c2a912dd09f62278510826f04dc0dc858c84e312442a38f6c84cb127487e413784e2099409b854709321cea138c137004626da09bc71f026d077e0ef825281ab0354608426584e2099413e80230f9e196429589b7136a151c253849d0abe1f247618a7306ba0aba13ec27104ca1f3c0118feb132e26dc3b789b484e309c416b827d0046033429589b70a8e158c3e48ec30a56181c3628663069a219213ec27105ae008c295827d136d0b5e1f0813684e3008c1328271136d0b161cf90fa855f118439f427d8a8e158c3e48ec30b26250a138c1f3132d099687c813683e714ac2a385630f923b0c6184145873e0af437583de826f0abc13e8137037214ac011814503e6275c2a385630fa21c1c4c0885f135d07ce29581f310a206e44eb85470ac61f4438381b91326213c4d741f38fda1ec40dc852b03e6151c43641f3837228c47f5835f14ad0516157827d026e06e42958023028a275c2a382710ac505160fd81450a56151c0dc8264828b15240a281f3146207ee06682bb06660754777837904820bc404481fb226907ce0dc87bf03e50abe011813704fa0abc0dc852b058a151c2b187c90e4a21d2162c1b912d61d0c50142af8a560b5c162830f0a8e253c1c681b90ac61f241d182af21ca0ac439342af8372158c3e48f6905420aba187c52b037225ac51f838d064e200c18a877c858b06e43d882c50a8e158c3e48725061e0eb425b895c861f06e42b187d10e0e07cc08a838d12b10b1631582c485af0b5c4eb852b0a8e06e42b187c907460b0c4a7833309050b5e2488566858b28c43f0896a855f3b0c1c788050d960454331860106420a1213ec2d7026d050639e814084e31f24761888684cb158c3e48ec3110104e615790f4826f008c09c813704ca39ac527852b093a157c3e4846104e23db44f942719d863fac5258a73094e1c22132c023219214ac24e855f0f923b0c4458886826f0994011854b0a56127409b89b684cb04e4132854b0a561274138855f0f8e3b043e9847b07f22612138c0230f220fe44c74265827206d41d0854b0a5612742af87c71d821f4c108849d1105091615f84e4836b0e844444139804604e442a90c90a56158c3e48ec310fd04e601190c90a5606d43e78499027106d601190c90a5606d424881378abe1f1c760879f0da21d8430f8461026d084615b90f4836b008c0da90c90a5608442b187c71d8245644d541b5836a252a108c02304220af415b86150c62150c1628da2842314ac01190c90ac61f243928ebb12961e244cf4137890e0d8c26f87748047017c011891e826b08441c1826480471bcc0dc846900be008c1388245071e04d4399852d0ca104d60dc8135026e271c1af899a826f1a345578557095215043ee822109aa13cc3f784d1026e407c83784050d720c3c18c424580be273402f86f304e206e423c897884070ca433d415b8762273209ac693077e065c1d2833704060b0c16386e302b62e2401a815904fa2e0409a802505e609141734271804611a4379805f047e03341d382b104e2180417c8733037214b443183ed064e3bbc5104733875a26a2328c54909323ad47b587d105521c1c2e789ea88d31bcc011805f0ca211a44a3855907d214bc39987a713511cce2ac83e90e66101c4bc47338a5e15641f482b1139a1afc132919909f911a602f89470de6156402f865107d214bc23446f38ca2017c4d9467b864e2882336c38b071a254a328c65107f2008a328c65100be1d42328c05f123e017c0e389cd00460fe42968023056e017c24c8eb50c3e1f243b6872513523aec27e45098f66063a27ec9470f12266a27dc60b055213ea24ac3fb08ad0b5e29581b908d1017e02f82d71236008c24a849909fa1f3c557861b0c4e1d041c7891305520f9a27ec05f05ae163448d44fb87163bcc1b08728892b017c16b80231236249c1d88559092a244c3068999100220244068ec10fd21c1c27e867b0de2127425582a906423dec328449592360e3c2a5852b0fae31c440087cf1d8203341d3868b09fa06a4284867b092a080216bc05f00460adc1dd82d7122613ec48883530e6d0b5e61e802285171ccc243405f85161bcc14582d700be008c3e887070e8e2abc24886270e8215243364741874e03341588ef70e82183a3a3c7d10e0e1f1c76081b90a561d1c19388030fe20e2c5e289808fe306e43f681f30fe2214615881d50d911fc65e289a28e8f11a44d74741874e08fc0668edc8d9308fc1bd466d8372173c3368972851714ac145869d893a15242af428b85ae0a2c4d2805f0f8e1f247608ec3093a1b240c7869d10a225d2364d15913750b5e16b86c90de706e428846c98516008c02f8495093a152439d4495877e065c1d3823f019a0ac4108837b059606a4001804901b21cf424a42d780461f1c3cf869306820ad43a0858501a60b5a092c137024a17de06b80d900490b2e1df8197074e08fc06682b10596) (ReplayFast.packedGroup 6 0x9343be40f1956603c207dc395082d03c61ca85370d96203438384b7137101864f88539148d015e006800902cd011615f801d01e2039c07582bb056a19ec55980450452084c2f984df0d1e0b7c18d404585762acc33d801d01e2015c10d804509be460c547405785762acc33d82b5003a03c407380eb00ae137c15181f1044d015e33d82bb15660ad400e816901e2039c07582a10642083c1a0805700c20a7435786d115661a3474e84dd016e1b3c36a80fb13963a4c1008361154614dc36689f0853b2acc60e9003098a123a030c5570d1a0c8455980610dce1abc1d586d101f700741ea848f0b9a272c22e841d018614dc1ca80fb22560a7202bc6b500ad03c600e85fd1396181c078867b045217cc11583590936128c2c88e2e89bf137c71a45fd81e2007433d82bb056a08a410985f304562acc2fe868f0636128c16fc669210a0b7c6408e2f086a38a22fecab3003a137c6bc40f1857603c22e1d0e3192503c615a80f11566007433d82df1c69137e33384df14550a8e559801d05be0a8a2c8c9a102fa0ca43488c9685bf268419489b8854738ec717843f19010a765158a350e362922113c9f706b2284c52982a3148107c634786b908be052c0b241af82fa3452078c67b041e086c11380f101ca2acc00e86cf068206bc35786a91d3a07c40b4805709ba3a4c74d82018b86194c3288710835f2acc00e84a302d210ac02b829d0d1a155c1b382df0b9a06a410081ae85bf33346ce8d5718ce32cc6af82df211d015e0f281611a4a347462e8d4300ae0b7e2d090a481e30d04113821b041e0c84559801d02d219ec35f86cf0cf21abc35486d11d3a1b5433486a508ba03c42ef86dd0c5e17d42bf85fd05be137433f8dbd1bbe3a2c74881c10ba216842c842df983a07940b08a9b1a8e347420882df099a339a36ac4971d0103c633d801d02d2089c1a086d50d4a117420e80f101b6002c00d815d0fba1ef47a887e30fea1ddc67a467986822acc00e81690cf61b8c8018679091f19a44e5848f1d011ad60f281611a76350c21f8c5c8cf30d043718c1d098a07940b08d48898b089c35f868d0aae1a9435a845d0b76177c01a86790bfa1312371c0610dab07940b08d3b1a8618f46a24539941e08ec29c46d193ce28bc503835b14551b160058c4c8d23291c24d8a408cff124c4e5467b85761852334ca1314a61adc5204667864e0ca45114651a0a219fa0a7c14f0c5518d6039818a86770af419d459581ae463a00bc23b054a005c06988ed0b2a1d32315c09d1da517a63da807508ad165624691788b1b0d0c7f64567872e45422a1c3970c1602f43708f171db11446152909e89fb0afc87a44df864a28d226ac4290d7112de1e78f8507622872248c09d030d11a61938468803b272c4dc8211003902361a5808c823f0e9c34d80cd035208f408e85f6811b023408f87b888db03140558793221d11a61d88f9084f7167c25141d98c420a9c71041898be2076411c401d803a26e20a9d17d025a054c0c4401d855a11b4303801d13b1025e15881f717ea09ec19f8096803b11a411f809d0576077c1ab801d135a25341c7853714e620243cc85e3016e08f477780d901ae268417e832305822f444e8401d874e11243a0801d019a163c1b281a888db11b44ec44839c3e369c1e58e4288db0ab42348ab30c2a14dc7ba88090f3225fc15482b506ae077c6f789ad064626842f180b7017a203c4a641df86861a3c7ee809d056a3f3c0fb8bf5045e1bd42c280d703be0092234c6b71321025e06c80d7012e0092099c1330c690236158823f01190b762f984a2847b027415a80ee8387021c8c3412f823e04bc012408d811a214a086c39b0582043433382dd0cd21c4c185823d03850ab615687a5124910668a68800855b249420c82ac889f118430f8690888f15348bb44199236247c1c78a7310023b0420c8bc5124d10661c78a7310121e6430385370aaa1ba486089210926448c1fe865d06b1105e2a88fde868b0344078430583aa0d145a4830515820dc21f6c1611a5d0f7e2f18799101230421edc7e910550e1e29e84d486f319ac2f44123874a23cc0918311035d0a8e29b82a286c70ac477b41d183a21b9a1aec6411b3d0c5679c8fc51fe10b5e2ef8f3105310ab649287a5124a247c16b82d505590a8e15183af0e690ab648d8537071e29cc405880d0e0a1c1c140891512320eb44018b851f6e244c1d181d522260ab457f8910803b065c1d3801c861b1ba48bf42f98d1a0f6a16bc9271236247c108c38f0da9080e8ad8592836b18244a9411585ae04dc0118115036a27242a389b30e6626a4193886e822b045409cc3e10271045616b8139026e008c0b08211022a06e44e489a9133626cc186871b138e3fac30a89790c121bac6a4411585ae008c0b08139026e27244cd830d05f226cc399820302290c360a489a8822b151c1c4852d02290be63758d16842304dc011852d0ea2084216bc315026e0b5c0dc824513650b5e2968023026e04e418a89c9061a0b5c3e487d11d861c1c0c789b312f20a0417c898a862b04dc3a88137062a251a18cc4170832165218ac52d004604dc4e482d70f921c9476184fd1822182418a421193920b5c3e4872509f904e609b8139139906d60dc89b2827304dc09c81b9136604e409b854b00461d444e481b5135211ec1c381490cfa))) (q (q (ReplayFast.packedGroup 6 0x150c2f189870f3a035c06c872d03460604442420f81fa050a101c1191285056e04e8f9a823304640db800705de056c14e8119000e06dc177825902b706dc2978eb50f923b0c0ad87d712f1056e0db852f1d6a1f44383820f0f921c9427089a903be056a08cc52d05a6251c49d82a90a5a001c49f827d01a60464101893d075e093a101c3bd04060e721dec77f0f361a72101c3ad04050e7625583230405046624e893b22d604621a3c09d084d09f613e839d04fa250c2978975201a182c05e85c5068d096627d825913150a7612c896e8407077c101427d853a14b4203827d12f1056e27d815b17090bbe4b8899b09f624fa169c2ef1d690abe16982ae853b4034296855905d206dc1de893d053a1a721dec69d0ab20ba43e487950c16178c05b823c873b250c4ba874313650d1e3e483198a924502177c7c91d860f6a0d1c9431f2e068a168c997036e24fa14fc42909b5083e0db828c80c70d5404e82bf158607aa003c52d000e008c08a8913124609c448f400780c6001a0d0c60904b9018e1a782d080bf26dc10089c8800f001c16781a100be018c2a3855905d216cc80641a1800e06841ac855900c60ba42a48390834304cc0d04203934a06dc4a04119823226ea0d1c949036e26d20d0c34f013a062c0c682b50be608e417784d50f8504ae2a58e51023306dc4a740a989463fa204dc1150779018e167806307ea04da031c39d09fa001c09983e1059e431402f8203068e00842a3898112e625ec421867d094e205404d870106b204ac27440078a5a018c167800700be151c284856280c70b3c00380a907c225d41c78063075e017c2a382d31ed102a64c080070b56018a003c1070266041c003816b0152101c2968979041e25f2054c007020e05ac86280a912ea26d44db86570b71043e30389fc815343144d940078a5a101c4bd8107218a25d449d80071302152c1ff40078a9224ec1cd819110ba041c6388eb509321f1c3e485730f3e1ebc3928ec30c0a180c0d081a3053e042408c810f097619941ec873f12fa02a418c80c109ce1c5c003859d0c3a122a1ecc34f058e1a3455786290c4e094c33a8bab0d710b7e8ac8980853f3b44870893a85370a6c103821f053e1a1435c429b85360a54313820d039e1ae2083c107022a14b424c854907b1041e16f82cf07e2041a1ecc5650f923b0c48d87d7123d0ef61de892716aa246216fc2df0a8e045448f83d912250ffe24c846e87ab25f423c89d6877b247c4cc891285bf008c16f4079811207e403c4397886a39ba19dcca118b6138c646433585320a542ea81f483732d1c0dc863b0c7e3a4a0dcce990c8a3a5209cc2b1047e0e8c26c413780be086c0838139026e0f844938b1f10321e6c2a3852d228a247a09cc1370a8e14b448d8201123d04de09c81b9026e26ca083c21b020e04541f089270b16247a182c3970e51041e02f821b022a041a145c5f30471041e48d83af0a8e14b4153838f1ed1017e02f828b020e086a168c09d2175041e4e48419020e25f415e84491df6252c1de888d13ad041e08383351295041e20e880e80bf0a2c10d830500be0d1c0838477073a0af419d809d07aa2044477410780be0d1c08381c705a20cd4426898085a324ec4a783b705a104ae0a383fe820f041c095880f018603241888793010e061223bc2bd07c90c16145821b038e27343e988131d8614b40c7830512f111ce37f818e88c70c7c0c5441d816e08ec15285ed031d106609b8922840b3c6c102428b8516086c4db89c9075e0a9c29582df0c0e147c3eb81b71012252c3a78449101e2b1c4be42df822a248a145c21b0516008c0b582df082f1adc80642df854e0ebc16f43db831e24ea145c21b0a5a008c4d9816b0c0e250c60881911002202c760879f0fa626ec3468557093a1524311846105161dca19ac3970c1602f423b42df84b2147c4a342d3854e0a944ba421b9306080e16f806304360b4c1f0899318722614224893d0406262a169c21b07c2264c2a5852d069e04cc4b7898d031e2004403880b1d821ebc3d5879b0722262404f82d30ad2062c4c78109028e129c2d7855f0982104c246849485a7027c1f08993069e3fb48ac89848437261c0db893d089225bc2de898a80c70b7c031821b1326152c169839d069e112461c82bd127a261432583b510261de2169c96f13260e642a5833484370f84031c21b05be0b4c4c388711326152c1a7844900c624f210dc2df04360b4a1eac09d2269086e4c3838f0436263c2a3833598e2262a10dc335130a0eb40b5893d069e1524031c38f074614b410d8062872314b40c7849f21f90926124803485bf045448a42d3880e25ba132c2650b250b4615282d0849f08ec12742d18a96188430587568547024c07c429d87b61f2a12cc38d036e14bc2a48229893211ca113c68917d9086e3e488591ed1083e2a38201893a43f43eb410383ee0efc1a0868f0d2e3f3c8ba85851816094c06b80d9020617c401f8024801f155c557868d0c521fbc00741eb86a220f411785f10cbd03c60fa829680c314ec89940458476182402282d103d61442022c74b05a62e7c12c401d857e0114150801d145e28ac2318a32803b0ad402286f1003a0a8415d867b1566312c078832913e2291c5078a5100c20e444cc823b076e1062078cab301e227ec523838f142a218425b823b03e3) (ReplayFast.packedGroup 6 0x40b479d805380e203ba011d0b109a1001e0038053020e008c08a891f124607cc48b405380a60afc09b4053800e008c08a809b03d604dc0dd83a1123e248c2a3805321a212742af87c71d82139448c847b0dd6249a029c007022a008c49185471242247c3aa80528137046409b81bb1fd60e8418786eb000e0454011809a8377001c08a89110046248c2a381bb123d04de0038023022a247c491839d123504660038023022a014c48f8923122a151c08c8c3110121d3c09b83951fbe24447da8926826f0e4c7ef89270dd60f8c2b389128233001c08a8915123e014c2ac86d912363fac1d78389055e244c3058615173201141ad409b924643d404d4053826e245a003c00702320af4298854900a6072c0dd89cc8397001c08c82bd073e1264029852f0a6215241aa83dd07563bf40d184ce837714bc13241b7952a262a08cc007057606dc029852f023226ca0dbc053000e06ec0e5838d036e14bc2a48eb50f921c9c1d181cf185a08044cd41cf98e2271a0e5c1b70a5e072c8cb81b7000e08fc2ac87251d861c9c56e8eb11da2099c084866309ae42f420283570be6198435c86f1039e1b6c2ff41cb836e14bc8cb81b7000e1c947618add1d623b447a18a7a8377072c2a4898700a615644d985930c0e2004404879f0f3206ec37041cb8a92014c1c681b70a5e08a410d8561131506ee3e080d3016e0e42095c01b025504be04e80ee82570d2c09787b880a7014c00382bd0ab204ac0dd809d019a03e425182bd013a0334077914306aa41640c5882900da3cbc60241bb928e06ec167800700a60af429881cb129e21ec3b341cb825624f20ddc00700a60af4298894702561524295821b0dfa253a095c0070f8a014e0038053025611240dd8997103a26ca0ddc12b00a6001c06683a70352042434585271e52047c224809d03760e241de849d0b12001c79482e28377086c38a899a8257250c029838f088a251a029c007025602740668449023e3ca43458527074e06a418c8997021205a44d98987037626d41ca860718621274397866b00a6201c4048f41136e1d7c3cc858d134a0b04172862303961f048049122863304ac00380cd0892047c79483a70352042404e8319077a152410042e3931a169c3358053100e263c3af858d05c626121dec98b138e014c1538f8f139216344d4431993361adc10d412b928604ac20b893c8257403409583bd1296001c2a48461093a2abc30d8a9510021e7c24480d306310f661c7912c877b40341cec547040104ae0958942872303bc38e80f4863308f41ab888502b6032c07e846c8257253c1d8900d093a04ac29580070ab211845e2861f089e204c40b80d30f2a1c0c24384130576027407b80ef094602dc23a83fb0bb9080629b820085df1fd467842d18a6644ba010c01300410a2e1c482ee80f3036403c4103856a040a127c1b310ad04e6065813883d714a415641d3874245220d0c2b10d91063e10d8a06826f0b3c09b411582d20452031c5a903a5008600d84b8800f001c010818f035a018c49d89790233093c2c940638a5e14ac4a94007880e008408c8021000e0b4415f8351013a07ac442806305be068411c83590bd6127c1458993054a11ca16fc20d00510b461688367031e00840038559056e0d4404e86d305fa002c06b918f1fd20b4c0d084a285a73c1c0f342d18042063c0038efd217e0afc1a8809d09fa07ac0ad888500e604c409081671e5e20442be876a8517152c1c88358831f063c4bd818f051600844bc83a1000e25c41aa8687229226043b8896e8517063c010800712e224ec08d85a700a620044be8ec102ae071c16f897284fb09f465d825518ed09f66e084031c1909c6231818c83430afc145418f80420684138818f000e0d5412290bf057e02740f5888500c6204401482388343063c01080070ab20d5415f809d02b622140a881430086012407c82dd0471063e0d0818f00421a1c86485b284e30e8477e41a1800e063c0d085b30a8e252c4e089ce834309c44cf418f8a5a001c4cd89c7139219ac253818f00a6151c16840178c42005a08cc6eb217d017e07e81668043017c4ba81190342017c0ad888502aa008414380808343017c4db85470b6626cc02fc05f023225e4303800712e20e2453988090f321adc3e0896f016e020202fc05f07d6017c08c81a10192030c14382598f2612420d0c119034214ac003869d22fa1f24761827c8343046400381a100bd055e0ab862a83430684101c12d0fee3ff402380c30f761e4c2cc41a1933614b44e38357013a3fb40c687531351017e08c805f000e06844e4899f02a626642ae89ab101a0c8c38384aa8343151c2d980071336046402f812d1ffa054c05b89a90646063c15481a080bf14b412c800700be080c138899f0d02216c1bb898f03be26aa101c2031391017e29682d30632156c02f43198a920b4c7b689c885a709c416942ef875a445a169c5470a5a001c4cd89c7094e09f4029866b05a3148440381090f5612fc1fd848d0c2a2124304809f08be06343588e9a8407266c10189c6853b051c24841538686054a13ec999100a1e8c4cd42598a5a063c405879b21924502101c59b0b71008601089868347188c4394119823215240d1820312ea11044d9424f90161e6c18c41a382321524101800705a21564174852f04fa034c80680bd0c16)) (q (ReplayFast.packedGroup 6 0xc3400e413783d62bec10d40c586aa0e7c8a4809d22860aec09b883d1e3603140e584a2818b0aec07c80f7018a311a0e5c82f21be062a09bc2bb0be6128c09b80f8827312840e5405b82721afc1e18ad30bee08fc15d8295074609040fc837d00b50e261c7839907210dde1c483b3071a0dda1c4c38907260de21c2c219053102ce059838481e30f0c12980f0872f0da487a42d785ae1092118c23105590ce63778246862740641cb843f19190b4e1a890f2856f14f482390c0848f0adc2bb41b58c1606d2118c13f02c900d601a82468397138404f8137892a03da01fc1cb026e00fa0e5c339232100fe19c81f703960c4c1dd82b707ba3bfc1b591610d4e08c401f82d2867b385c31c8e1883970cf41df81cb229100062e88000875f1e342b8411983660462187c3270652104a172c3b307e21c6c20342e385c60c3c1db82e485c70ec41d782e2865f107424583ea8513182414486ca850314ec0d9913283e30ebc11d81f10e31076637884750c620762127c53707bd063e29d838f0d9607fc0c7880d02121c1c140824f08320ccc197418f8a760e3c36581ff101a04443838281031d07f60fe8c1089c3027c25080f889bf38b426f8e3f0c8638f226fce2d09be18f471d44df8c7238b221fc43319310e5e21f839689b7136c311893c89b706cc311898689b3251c0d989b2853b0a74267c493128d131625f81a31b2912fe0d184bb9c6e05cc69f44b98a16416a25bc6530af507461e081d08957126c1ac44a582e605f462e416d8fea05b2177cd770a2e344a0b6c2ef18c605b468943df8c0e0f7a24fcf3d210a0054004818b030e0d3c0a144658d6e26f2223c61f0c462842120c241018a02d423288308313062435e441fa2be0ab218cc2a7088e0c64337818e85b3127c1c882a7083d0766710849f083e0b640ec8390893f0a94154830e866b4564203407d84320cd202cc05900f90fde1fb8c78893b31e46fe84371c1512663048399075a0aa4193912a892b037413844918b6a0bca087c609021d123e303860912f1122e20c871b031d016e1d183850b06016c0658476809f032c02742ed85da196c32086491d4d12261588593054511e6303835a88ef0da45a84301800e02161c7912a80030c0432986170d0600043fc87490109001e0038ac888eb001c61042ad800e0ab2239c0070b99079600381e488df001c7f14463800e2aca227c0071545111e0038aa0888b001c51e4441800e2492213c0071251107e00389da883b001c4954419800e282a20bc00712b5104e0038a22880f001c51a4405800e2742201c00712710ffe0038a3a87e3001c52443eb800e28621f1c00714010f860038a4c87b7001c52c43d7800e26b21e8c00712690f260038a46877b001c49743b3800e28aa0dfc007037d0eae0038930873b001c4f64395800e27ea1c8c00713e10de6003896086ef001c4ab4363800e25a21adc00714290c660038954861f001c50742e5800e2942171c00714390b660038a04855f0d3447742a3800e272a14ec007055a06cc24989b285370aec15141df8d322c2a0e1c497079100d636086c3006906263558be7164104661c68fb90701045e1e190aa822b14fc47940a7800e26e400ec007022a268408a82b1000e025c053811503be00745fe8007021a26b41608bd113a208fc29d83c3013a0d5c0c4815b110a015c0848121223a059c2fb86630536070a086c00715462ff4003854512fd029e0038115129a001c08a82af03be3e5400e82d9000e14ec551838f132226b4140832305820f441bb877b0efa2dc40e687630766029c08c8109022e0a7408642d9800e264435b83e883bf025c0ef82d885c3001c4bf42d9822a0b2e0f580070d6e272a157c007129a001c564853b055e44cc4bf42af800e2b241c78f9505d20abc4c8425d800e27544ec8b1f1321025e0038115012e09744d042b1800e253212ec00713aa27644d68765028e056a04bc007003a268400386f1034a025c4a680071fc62a2c12dc0070ec2276204bc007012e25b45e288131d862a544b24097800e27645e288131d863b8c04b82e8834b001c61086311c420a9c4c84115825e26fc29e82d5022904be097825b04ba3b8c304853b134606944e6425d825e096c1d8853484b7253c8b48946825f04bc31289c9152e204a0dbcc591e7640b45e4818683231c2c1ac8d9a825f06dc4c0825b036e09744e6854d0a760ac40c88a950c0e124c23088011012098c87784470f320fec25289d30bc614f405b84d3026204842fb812e84bb264c35b89cc836f096c1d881b704ba25e20dbc3b1059606dc3638a9502b6025c0a38765135106de1d8854f0c62068c36b88131d8606dc15382bb1c1d0b2e4cd825da06e164a08ac885022a056a12dc94f0422251a0d2c80b0e0a20243a782a9071602f412d81a505b20972157c2af008a151215ec071207d0a0e1418d98856718244b9426b8b8609ac73f843b1ca909ae21f909c819f001c4e140b9874e02e4067826a818f1a6c1d383d70352031c3de408f8f26009404784f90316107c2124267875a13fa132cc310f5108a630389b28437001c4ec420f800e2682100c6090c0e27e20f9c6090c0e27ba0f5c0071321073e00389b883970da455a41bb874e0d8a0d8c1b1024a0b2a09bc2b30672455487a411985c2441208ac057041d041e25383788137) (ReplayFast.packedGroup 6 0x154c26e82b51f8615d425c820500621be41fb821f0d4e1ab41ef8e9d1d020ffc2018c7518de0004654440385a2395a1ffcc8105a238921fbc18d0df209aa1f7cf3f0d4e13ca1efc2bb091d06d60da893a87bb0afc1144111822224ea1e9c0dd09950f2668481791c690ef66fb8e0305a231e2198c33105621b646b981ef05b10ede158853b0fc2083a1d7c4630c2a0b6470f42cb839e040c165404d8626013413543ab9d863d1438942e785ce0a341e8439d833a023e1eb839d043645640478812873b05a400781e4872703343c2437d965621f21bdc2ad041e07c438d83d686cb163c1b28ae8828308fc1df8ee102810de663c82651bed0d46705834b9bee098c6fe42ed86ce3fe2051c0a30cc20d5c35d818b085220ba146c2e7080e0c941d9428986ae08e2140c55321d1070e1a8883d047215e40e141e786ae0ab2027d02d0b8e03da00ac2bb074607541a58015027241d402782ec802f005c15a898a808b021429981f0806317cc0f34017857e0aec1508017139a26cc4bc89470cda08ec31083b70a8a0f4c022853b0bc219c4140864d051200c42d0907c802f27341bb853f057e0aec4d989790aa20e2c31083b70dae005c40d809d01121c1c15681230e320ca44cd40638a6600c432a8062829b154c29e8571095245cc26985bb0d5e1a840c687df029909363f78f38829b10340a6883503190846305828c83e307c44da87a5080907c61bc8210808b182415483b1047607c41268045102614144214379880a003c4e78379136a19744e3841d06f626348b1861b08c215341dd8487152e1e821bdc62306f226d4202865d138e10741f74379880a1ba46a5421193a608444e34377857e073c15a82ca817b266430680bd18690d8e1cd839912750cf62f082e0861f36446c182631afd0c3673a8e8504a6396a17cc53d0ce50bd6286830c85db0aec23240838856020a067c43d019d0b9624b80ce85a310ec06742c78872033a14dc437019d0a4621a80ce84cf10cc06742658862033a131c42f019d094e21680ce84433cdc1ee409186ba3652027c091009d00761e3801c8377032c14d41b18a8206c2095c0cd0375005600a812a8417002417a41df85760dea0e3c2bb06f901161cc80448237032c236410d8a7e3b5401e87e2818f16c48d64055819e0fdc7ab849c801f0154007408f9d861222040c08f041d003e1298103038e077c0078081039e083c227808f888219bc158408184a62abc2ab868d0102088425487eb0be60d5c35c4081801e2a440e381df06ee094c557861b04ee02041d9840707920fc41bc82650582124c23080990c0e19ac08d826307be201c10591068103077c040829107ad020604e8357001e077c107808106c6105c2cb82d08103043406383d6801f094c557862703be071c163800f04ce023c0648080811f077c12982c7038e2abc313800f04ce1a341ab878b011e030c040426785ca1d041738267041e113c176839d09fe0ffa176c71b0809099e17383bd084e100c13383aa85cf0c3c1c942e585ca0f42007caaf0c4e155c34682031d9e1fbc766800e858f040c129c2cb04a5031e0ef820f06460b04346840505a22f4408480c705610a46191820e83bf0d340ef4283854e07aa0efc1df05060154165428f9dc60b82141c05504a7071c0e741df8aae077c55786270cea0b1c129868d0be21ae2130c44107ae0c9c0e741c3881e070a104c43f1c55081e76784a91059015617c86e90d1a431c02a865d1dce1ef20e2c4a10972027c0e287f3025210442f441e78942027c0c585690626117c0a584d482bb0a0c689412181fa05743498e3080ab154c1d7404d809a3cc422185e700aa081c07b40ff85da196c270833c80ef3eac3ff404da12a013479884430bce015410384e300ee1394008407789c601342e58f31088608242df85e700aa081c106807705260a4414782e703ce17dc09082ad01fe098426f843f08ba116203bc5e700ee3cc42218055040e036e06d84e5815a03e2271c2090bce01540c644e18cb618f43218e1c89970c7c0b244bf81260224012449b8c6212fc30c448b8bee0a620c6c18d02ca0ab2233c101020a10621c6cbb7071910660c3838c8163169423380b101dd0d7669f81711939072e1ae841903951196055883e88bb191c3208e9888b331e40ba8d28887f20ec649426b84d6117c067441d8936033a20cc649107110562098d6b1b1619246ce44138826190c3228d64882735a43238d8886bb35a41ae8d8887fb146c2588837004907ce37781f287f305840f28d2a87d7024c04480e301d221aa1eecf1d20260a521ddc415019d0446088811313c50e4e1d5832307790c4e22e8313019d070e22c81c3019d0d8684180ce86b30ff4067433385c2023417080c50596073a182c2e107320fe40f582a5048a1c7c1eb82a3043614dc14441cb9aca18f46b640cf83961e94067424189523fba0e5c9b108ca262412081cb13890a3626583610609072e0e58359051a251427d89bc851b1c3c06741cb8482271406781cb222625da0e5c3330efa25dc1ac80cf00b6072c16a89a70b9e0a3449641cb80b6033c1e381ca86673b0c54a89bc83df0ccc0f74241937a09044258bc48483033c4a29113071e0d6475b8bc510263b0c120417f822605fc5b04391813a03e21c6c16d05590c3628a857084832a5415489f48397)))) (q (q (q (ReplayFast.packedGroup 6 0x73c0f6838f079e1dec10d8ec10429089e00081e507d9087e29b83d8840700040208202843b0ca41074215978a0cd20e2c1c518b5084e1178237009245b20bac7811aee05d46894211a12a09bc2db8f4c840f12c419540d58c620352102cf0701fd008e819802309ad080e02380f883e738041318dfa8393090c0e48f8c83db11bc0e741e78d96149c34541dd8002122a0e2c51718fd06ae1f8876f076506166fb87231bf9021625d8d948007000c04241539bda05f463c414f9052043a0a5c22b04320a5a0a4c1071ffe04a67408e5704a639c2083c129044a095c07480e300020864706827d020d04be10a82a503d504a612b80a1022d048e00080e3215203fa08cc00101f1045e72b8e9304c639c208ac2b921b9044e31d8ea2821f0d9c86d40bf88e2095401980be820f395c6e08e7119ba32e46f140ed98c635fc1328d8281d731fc71182651c4d039e72d8e7504ca327a072ce4f192609947344085810a394a06ac4751c4102d61bc8dfc8167154c275809903ba21e204cc56d0e5502163c38e6c8033006408b8abe80bf0dc443b401788c634f2001c00304a60a4464340039c960b4464740018166000c00b82bf136e000400b8003057e017c02282bb06ee0a8404282d50aba026405a85c912c502d600180170aba00041508119064e26aa04cc9ff12ce28e452a83270421021600180170576017c00082bf008a0f5202fc003002e0aec1bb853f137e017c0f8897d0e72189202fc017057e000c4db4045936e06cc4a54003800205a415f82bb06ee0114001853f0ada18541ef805f053a3a0202fc3770a7a14fc2938001057e0aec6c5805f06c61b2c4058705092627bc3d6895e80bf0ddc29e853f0a4e00041c781f10d96202c3828b61099d000e15d848f06ee154c2b780eb010a06ac7b880ed09420aec30a8045000205a402f8e930d4e081c37d8f3f0005017e15d83770aa618542b784a101da03ac04281ab008a17ac02f80211e6214047a191ad046a12a42be8721108102161bb85530ade0aec30a80450542003c04280991b262bb4087409980020afc15084d907be06cc8b2894e810b0ddc24682bb0c2a000415f82a103e60d8c6c984d907ce187c4dd406389b2182c49d81b30451011615d861507be3a7a018c53f0245005e022800105760a84031838f091e00c436783b10a9e005c29b8fdf010a0ca415a898280630aec022848f00c6000415d809912e226043b7803103e102660008377013207c4299876f0932268c16a8994813300c400b86b7056a264a031c2bf05760a844ba80b5073207c401889bb0c3e02644d9404581aa0afc15d8377008a25d44a1853f1ee20e644d980eb223226ec2a78fdf020d011616780d505760ddc02280e505860b541c780e71276253c30483b10a9e0ad449e823b10861d3440987b71d860eac18386cb00c63e0a073c2bb06ee196408a83a51ee2123c0f8810901d6039c25385331eea201c3d584c30982198c1fd82f3043e09aa072c4dd000205a40b0804505760ddc15080e50a7e19647b8848f0c2a07c407580e70a6644643f686f7094a0212072c38f09ba05a40b08941064e05242348d370dd2253a022c00105420c8419b838f008a1964018894108d2253a022c00105760ddc15081f10a66039429f89bf091e1fb402240e5927612644a040d58002035407281290212044c0f8867700020d3417b821d02c904a600081b307360a8409483ad064e0f343be8725025d04a615a800103660aec1bb82a1025e1c943be8128825f00040d984ae825307b40ff82b305aa4352072c2bf057625d407289bb1dc6153c4008ec11086041e15a898681cb0afc15d89750c121374000816906ee0b540b082f10c2a34f206ac0b303e2000415d80b507021cb440680d5000206cc08340b580020afc15d89750f1e265a059c2b500620aec3188615091e068c74c403190d20dda014c3611fce02ca000c001016a0ddc20f82ad067e00c431590cf013a163415a8c59005102d61bb800105aa0ab4000814b067e02741bb8ecb029e18ac2c6818d025e054c1888129030a31cc205802518b20da41b3836b06c2084c18b904b01ca02d435382f482970cfc0a5818580620dda0a5c09d067e06342c6862b0296061437c8c5906c10616315809d067e06342c682bf026231641b08fe7045202ca0a5c09d067e06342c68ecb056a052c0c086310bde17c4113867b0491052e3fd809d031a19ec1ee800281673a4c02fce710536326a009c6b304d500060f38377055a0aec04e8001016612842b4818b00be03f402b84570626059c2d8814b002601b40e2834481670004156809d00be02ca0a8c0570252061202fc18b031a01d402f40b3855a02740c68001056a0aec30a8029025a0f7c00140298576185415f80290c620f7c0018133003a111c74c4029857618541bb8869091e000a000c0010559008664d8e57019e3a4a001c6f907ed000615d848f000203941bb84a10576185404e818b02aa06342a982b5000614fc0ee8203025214043c980210a3608141f78235119e1ae427883f680070aec1bb8615183a000425082b5057e003c1e2809d031605440aa8553005214f409982fd0a0612a41d4820507de08d4166800301661492014c18d0df200a41fbc3f7193500a624f8f1b085200a411a43f79cae0994738400185760ddc30a809d031a) (ReplayFast.packedGroup 6 0x102c0108117010e048c188801680b70e8410588bf0bae030c12c81ad0006000404e84a30385001e0018001000e110402d824f059609e402f834703b1017e053800300020274157405b8562055c06280010a6200fc02f825c800f016c15682b1000600041ab809d047207340038061018a0cf40f54061800e00041ab8003013a08e40e680a7055e0ac413081ae800f00040018357013a08e40e682b100c2073c09582e1000e0aa405e83e880c30f5c0008531018a01841f1915d07b501860008531018a086c23d805f90263b0c147405b8882016c008c00f003e0d5400080c500060274169879702b6004411c804905be3ebc27890c5108a00a202dc00f003e031423140118006000404e883c80070044220805f00fa000c1068219042e00442ed800100b60e840e9839307ca3cbc40884630c2a01cc030405b8562017c02d807d000607a4107871f07ae0e7410d832505820ed424487690615017e03e801f0022016c173800f03ca0584085405b80b601f402f801f0006083410b801100de0e941be82ad08c6185403e800304320044007806183ca0182037c07d003e000c10c821700221b6400782ad03ca05840ba8c5480b701f402f801f000608642ed800100b63cbc03782dd01ed017e001820d042e00041f286ad00bd02260e085a9096e420203ec00100fa3aec03e800303ee0044000824f0662043c0fd82d880fb000c0fb808900fa0b6404780a98002359a047c2d90006086410b80110002054c156407d8006083403e80890006083410b801105621b641278823041d0226044808f048a000c0fb8219042e00440008153187204ba047c089048a0ac40018219042e30e40b2810908c607fa044c0110881012e0478d16806b000409a805b003d00460088343000600d410c85f30002125489e4035813a17cc00084a301ed005e25180f48023000c2ed8219002e0d540ad85f300e63cbc008827101510046001801706aa176c01a86ad02b601cc4428f2f041a017c2f98001043203bc7e280d700220bf402580e7041e19ac0f84035a17e005e001801703f208ec01a816701fa221201ac003042e1ff200bc003042e08642ed86351e5d000e00b8003000208b404e8225006a110407890f900fa0ac4239823500b6078c0e78601031d01f600083a7072500d60018225002e17c41168035003e0e7c000809d07ca3bfc08a86ad0c5a090c1568475010900d604e81c903be0ac461c86f10db2208c0f7820e802f005c6a58003045a027404480f10126000401a81ab03b100d6001822d013a02240788093000200d40ac8693044617dc7e740358112005c001809d00021a548158199059200d41df83ae806b000c116809d011203c400b85ef0be20894000831703ce1a8c0f68223006a01f40fa83a901ba052c7fe900508c6096c0d240f18d1e0f0400782510635022600b8003013a17bc11685f10002022400f800f055a089c0f2816105b234dc1e180f115620a32044cd4b002f000c044809d0be608b411280010d5a1a9c1248269002e074c196805f08c61854229832f029238346f1827f1d31005e001822d0d4e0924134809d0bde17c400086f1001e11340f2816103260b6400b80f08327000417f81930889005e34f801684d3027418d82450de20f040078251862e0b2481542498d4e000c11680010492093c1dc8397062d093e16586f084930ac43568003013a08b4112824307ae092436c805f055a083c2318615073a4622124c003013a1104001809d045a1a9c15882250d5a090c12483d7011e093c170860904a20652127c8271a31092600082ff07ad090e0338f2d05ee0c241bd40d58de2000406a8283039d088e00081d8835f007c00780a70562001c199410b9a661acc6a040619a92317435981af1a69001e0e7844f00c1000e13e810b00061acc00382d9021f000470a40078006042c19080070c02043c15881cf0a760a0c180410f8b5a088c12140078002001c066822304dd001e3598321039e001c08783e903d6087e153821e821f00046d38d73054e11e2085c0030002042c111826904de043c11f81a116da02dc14a82b1073e037c3598249049e0fa213ec353000509a617080030216182474f86b30005042e2d6826902163d34225410b8002042c34f80f084d316b4000827d200a18442fd915704d109f613e8353003d09f67e48d0e84d31b7c00f4003800208bc001827d04d20b7407c427d8c2a000a130c2e90bc207aa121c60f0486077a001c001000608ba12dc001090509260008d731b4e191c6c7423b801e007a001c5f31e8600042f985ef05ba03dc7e28003077a191c0724235803e0b9c047800f176108ae00080f6842b3fac0d241ed85ee1a5428941e78d12348a0d5c001090214745fb41a587a206ac1f0402b800200ac11941898002176418a416b841e0d7c0f8408d800203341c8401f839e000437881a503ce073c00f81ed07ae023410d825b10361c1c145820f02d60ccc8ae82b0811b073c15483d70de2007c0f6825b05c2204c08f808d1d860ac4107853b1da20c8c33183570311079e37881cf0002069400f81cf02560b840e786f100020aa470a412b823e023400e401f839e0e3c11582a70552086c0f582151026206c761870705c2007c095860103cd007e00082b10db21c9c00f83a305cd08ae11580010de209846fa422b8642)) (q (ReplayFast.packedGroup 6 0x17ac0c680b9000208bc03980ab01de20840138bbf0bee007600e844703fa250a013c13108d500560448601000201440118003003600b403c81610c2a02e4125816b2002015407680170d661ab40c680e7019605a40aa811b002a03bc0a186c5004e075c13b80eb07960aac3ac875d1e820c748408dbb00b231b2065c18d0172000409e82310196076c40f40238c02000402880890006006c30a80e9013a038c033902b0046024c1fe40238112000c04e86010002014400d902b005a01e40b0813916a5006e037801b020a463404c4003805a022403c8161010e3c7c30a80b9000201340c380e9013a038c22882ad0046000c0d086b3044a1e140cf849a800701bc07180e909ea000c28d8837097d008e0448187013a0ab422880e9005a01e40b080871e3e180400080510c2a02e40268023034205ac0018b74804700f403c86b30d5a089440f8023027d06861878351008a0eec737863f1ce5061e016808900f2058403786010002014430a80b920ae018404c8467030e12cc20c81a1098e16b400b41a1883246b400b86a7009a03b400b86b303160ab40ba833b0089061e016808900f20584300800100a205ac27c90010d4e005a0b0c6010002014430a80b9105210942108f3900c205ac004807509de0e340c58187069e05820cec2ad09b60242044c00110520c54044418f89b207c40c784ab09b102260ce8089029906761018fe6811318542d686a70d661ab430781bb0bea10340728151044a08641728dbd1c9e00e47438e851bba174404440659eae102401b840b0afa0194189418f86b2393a072c0e5031e32141298c8c832b0004226851901ed064e1328c9c831f039414882d11c9103ce32480f282d7029c051824082cf1acc0414165813a05741ab8001099105860db8143014e119c27b415d813a000400b8f430511015e02b81670816119c0a041599afe360c1298d8682af045c3228e9682a3389c71582531c45053e6fe8e0304a637da0a6c14d1c9e39241338e54829b053473482631cfd053612982c71cdd052e6de82531b75000e1038002816702cc00140998132000a00cc019000500c6018800282933dc40014145829a000a0a0c2f9000504e61408002802b0054001410d821a000a09bc387000504d617a8002825f1e94001412b856e000a091c3390005047e09c8002823b21a400141158ba6000a03bc0770005043e25c800282173b9400141098bca000a081c2d5000503ee319800281e30c0c00140d58ffe000a066cc73000503168638002817b140c00140b9a226000a05bced5000502c67e18002814f154c00140a38a7a000a04fc5550005023e3768002811b128400140878dd2000a041c575000502062b8800280fb15bc00140798ada000a037c56b000501ae29f800280d337dc0678c7880c317e4058405f857a03da02dc63f1d05014e8098f1d053101363778002809712f4001403f937e000a008c0110559007e035903e802f116c1b0401182ea0712003c17518fd000e0038003187a0042001c1eb002e000c10d820f01f60a8a003c0170006001c00f82e3039e0a8c0f5821d043d007e008800702d200fc36c83a7019a06a4345850f032e3fac00b801f034201240a0403f839e005c06a801708de007c0018011000e05a40b581b10101005e0088017028a0b2a01ac5df004b00bc79c4017802200041628011002e08fc00780010786088400381690006058403c81c7004a1b6401a82350d5205741f0855d076d00961e1801100060e9c066874106ca06a200bc00f002e0a0c01280030022001c0b48214804b000c0038319039d005e003816902c207940008d2880070d3400b8011000e05a4001800103aa23bc01280b7019a03a415886d90826065200bc349002d00d60258006805f00040358052802f000475d8ebd002e004400181d5029e01a2012c0110746000413784770922209200bc3f5006a004600881cf08c6005c0038169007e0094375800f03ca058430a8d48804b0b8401282b107ae457410d4025860a00440e740178022073c170830505623b8c4008ec10e3e04da008c025002e001c170838b00220f5c0f583271f0a00bc3be4011878e0b2c008402f87163b0c53982a2804b00440818017000e05a401282e10002182430a83f8804b003c008c011002f0aa41704011878e1bc410d801708c6004200bc0011c11001e00382ac802300043788f071e1e387a003c357000e000c000809d0472005c32c90950021005e000809d000608e402d852300230004001809d046e013402d861501fe118c0038017005e0d1c0fc801f00220f0c0a88595004a047413d402f8002000c11b801705b2088c6f78df918f635ac70b800f005e3c746ff405b800e000c000811f08920e9c0668feb011a027434d84a3035203bc08e8357031601b405c87d5212a20a4555823701460a7c4238f2e809b001c0018001009a047c1d380cd1fd61f6c046809d094608442ef845a809b186c00b80030002017c1ab809d047208dc02d81cd009a1234231864f0fce1edc1c483e7072a0c1c1ad405f802e0b641ab805b80060d1c04e8007000208dc0fc81bd1fd208f425182870b3d005e00383a1055a082c0d680c508c6185402d811d002e001c15683a106aa45240008531018a185423183c7033a027c31884751b46329c0df87310e1a020a00bc0030002) (ReplayFast.packedGroup 6 0x22140c6802920f1005e01a8011000203bc0468023006a004400080ef011a2afc00b86c50819007601a808d003a00b455f91ad002d00b601a801d00220004077808d00470a4c1198f43002d007601a8011000203bc007808d018e17c47a6811d025e03b41fb863101ae036402881810559003e008808d0002003c2048023003a056c04e8357110a00d407e80ef032200f4043822f0c6201242fb401d811a00740118011000200c40cb806b016e03340a48f551ec601640718219021a0bb408080f10059016601180350022052405b80b9011a00740078409000203bc01e8059042500f60de8293020618c2018c2ad011a008c0078f4d002200c409f8bb705d6407c0468023001e3d34204803d091e041a01ec08d0046003c7a6840907ee0234097800f081208a40da81b301d900c6156803d069a06340188147011a008c008800f1e9a0bac097840900f6041c0318229036a0e3c0bf820080630234011834d0022003c7a682eb025e10240b68031020d00f60118035011a00740078409007a063402cc6b3032100f601182ad011a0074097800f1e9a10240088001020e089413780630f060444678403180c61862011c02310520094046801d001e1024000803d016a02741168030807b008c4148025011a000c00784090322027400e808d0046003c2048003105200940c8822d0126086400d822501c6004400a812f055a00dc0428e731ede38dc01e8ccb196a35646b0841b1b0100f60bc8d0a806f0ab426d8d9a804700740118037003a023400784090022016401f809d055a1acc01f8061007a364c31d8d9480c338dc31d8e34807b05e4030863b010a00f4685406182e60f2469e803d807a03f40868f6e80b30074046800f0812000405a86b3013a00c66f682ad013a00046b3817302f234a467e8067007a3ecc0188f6e806f0004013ce1502263a7a011c01100023ffc83880ee803b008c00e8001006a06e2011c01d011a003c2048001022e05741a8830f055a055c0dc802180a2023c0918630803b20a4012808d001e10247a68003003a008c755401d811a003c20480010032000c4148f4d004a07cc31f80268033023400c801d020e008200ec645011a000401a834a803300040dc400f8002003c78380190be200742be808d006e3aac7549001004a008e0118e7b01c601562428ce2806f00040078f07003217c400e857d011a00dc31f8e1f200200940f940378002003c78380190be200742be808d1d5a400401280279cca098c73e401d803a18dc3228e20803b3aac31d8e1a8033003c783808d0002000c2f881b8801f003c043801904e60044000809f0dca0dcc1b38edd004e02342f886150039009e2bf857d011a00047e2842521ce3ce463e80b2803b00740ab8e14803b3d5c0dc400f806a009c55f808d010e003c07d82470be2005c04e830f055a07c400e84d906b23922013c09f002202340008f57006e1be4205800b00123d8c002901f00aa026400c802705f6106202ac08d081600342c0800f0965011e08e8f06806b00440468034804b00440468024808b029c05184a90059010e2c3857d03a23cb2014c409235a103420c818d028a0d040b1401b8002038c1c24011811a03a40148011014e01bc00d910b0321006e008806f003500460088079014601ac01480e9011a010c0c88f3d210a127c1c6404380f2006e01480e9011a328c74b80cf1cbd004600d80108047008c73d8e4d019e324200dd093000203a40308029011a006c05a803f87ee18ec034401b826a141c2c39093000203a403080af0052023403f842100ea097c3538021003600fc0b282ac807f03a402a401181d2023402180810d6600fc842818b002100fe0748045008e010c02c8081007e00a40468001016a0fdc31d808d01d200a4359818d009a119c0348f0900a20ab4039811b091d01ce02882ad096604cc0968097045101a673981931cb101660218059005203a404680c501da1acc842818b05de0ab202cc043005203a4046910b01d9014624780b90c0e1362021c051055a011c022802901d2023400080210036005c0218c59204e015631d80908087023401480e9002e119c01084a909da1064021813d0172123a028c08d02c9008e011826305363222023c08d00060202022c08d000200b40288601011a00b41bf819706ea00a407480df0002020401f8047002e2cdc79882950c620154866804480ab000406f837506fe02347988295009a065c07481c700ea056c0ce40478102023401683830332065c0cd802901d2000435986ad031a134402181a7050a0342022c0bb002e3cc4119402d81320202014d089011a426400080451fea15fc283857d008e03a401680290c8a03a404690890002011484c8ff50afe141c01382ad01be326460c8cdb1cde364460d81771a0e1334242809f1e0e3a52022cff50afe141c2be901d1e86426479c8723014e02f42548099032e0db41bf826d219900b670583fb18f2028c14d8b91172606146fe80a709de0932013c08d02b9008e65282651cc500761dd8044803701a4705401581721852001c601005a022403c81610006008c00a801b0d66057423580288037415c044860100020144037802300c20264001801b002a12cc016807902c2021c78f848d0c2a02e4026818d098e0b6c00b85eb004e08340f081d503ba007409d4027802e))) (q (q (ReplayFast.packedGroup 5 0x260bb817b1ae9000e002800300ca028c03e809f00121f94020840d001a0004102400d8006114c004400b895242ba004c003000a080c08c800b001240cc189400b81464262001c0050002002c041810f0006039407b8119032a029c35386b309ee0c7c0c64003800a020c0058001001e037400183f30022053c0ac800d02520954112804d0d6609bc0a883cb13dd004600281890015003e002800b00223ffc007400b800a053400880010016380c66c8e7f2152016a005c005001600640414011800a00440414019800603ca008c011000a05340009043001201ac0518019013a0ab4002804d031d004600c8fff003a004423f8e488023001400c8225003a004402e8253029600e404186ad0d4e1acc1868e770802054200ec01d000a00047018e4f003200441128dbd004239a42118e810006020a010c01d1ffe006200ec0050032053421280050002380c73f85df00b5006e0bc8d868033034c00c4017800a059a008c00500221f640088017058e006c7988de08037034c0088fff00330014115401780223cc46eb4011800a053407280110432375a008c011000a03940a682530432376a008c00501ca053410c8ddc801f334c66b825319b100366608cbd04a632fa005c0011c160b1c6fb4009800a000403e80a7009d001600780a300220234000800501c600247988fff004a00bc04d82d704ae42e404e85c10afa20a405384a91d9e20d40a08043081a00640d18e19198e39846708deb017e3a9a004c0050012114c000845103720024046800500821034023800e8013001404680010012000c04e82ad0016045c0dc8021061d002e0048005001e028c006800b0baa047435685f11e1218c4268918503ea12b41f5400d84320012005c00f000a002400586b3013a0ab407180010532047435684d70d2a1312005c06f095220cc1f74009800200240138009001e02f4002801500160274116801b025e04ac1568695006e0212005c001011a0024005800501c6003413181f30c7e3992006c0551d55002e73d8e7d0c7e3802004c009001e00140838829023a3cca004c00501c60024002860100220004112826f091d0026300800f096a004400080191992386c6718e63014a095423880330b46060c06040058022023400080ef002e001400480b50322000c01f4009801e00440468001004a026c1b785870f9a0112002c017000200142d885b70371001600b8001001e02348d6840d001600148c68135217a1ab40dc400580220004046840d001200148d6800f008a063420c800d0686015a006c08d235a003c0088001081a0024002800d008a057c20c4017801e023400e80170be2) (ReplayFast.packedGroup 4 0x31943a2875a802f0014085801b002e3f246c8401b8152006c32480088037004c00d801f800a000400f805e8037006c009800100a620a400b401b8006028400c8017000a000407b8c61003601c462f847d18d24124189401b800a000406d80f68027000c00b801b0142004a00dc0050106005c06a87bd15ce000435381ca8033006c01080190002001403d80f901ee02b400b8003062609ac0388a9f024e00aa010c07b002e006c000800501f2000c189826b00763c742db8076803700640088005055a020c3598174803301ec00b80138002001407b80f9063e020c00c80b1031a2a7c0094019800a043c041800101ee03e4036831f00061ed454f80190319005e0028001001a1052005c005000203dc1e980f8801300240028023002e00741044009802e008c00280090016006c715400b800602540458011000a38c405381150242002a004c0090041006e002801b1a09005e0018005002e02841894021800a324a004c005001201ec00b8312801300441568021000a00940be80091a21009600280211a62002603d8005000203dc07c831f00110086010802380220ab2010c00502e2361a00ec0a1000500461ab801080331abc09b40118002047c001400f82f200041e48cfd079608a2005c00b009500362f9800c8013002467f817d19dd)) (q (ReplayFast.packedGroup 3 0x240018115013e3c1c00080c900d6035400f800b082209d2005c00301160014004810f01060004061801302de04dc02886af001e38d2000c007000a000c004806b01aa007c00080f901ea02dc04a8115013e03c40068f07024a104422a4009800a042c097800700260044002829d00a200240708e80800f00740098011000a000400b82ad01061acc0a9800b06ba001c320843e800f0044156801d0016001a00bc12f0002001400e80f90026000c00882ad002e029c058811504d600ec14e80511e8e184a00bc001000a007407b8313202615f42c3860f01fd004e00b801b0026006400180050002028407b8c6118d2) (ReplayFast.packedGroup 1 0x441568001002a0022000c0030212001c002800900d6035400f8001001a0c4a000c007000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26469 : (runProg 6 (evenMask 217) (s26469,get4 s26469 0) p26469).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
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
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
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
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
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
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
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
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [12, 60] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6265 := (m.poolC false [10, 43] [12] 0 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6397 := (m.poolC false [17, 63] [12] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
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
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 63] [12] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 53] [12] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6513 := (m.poolC false [27, 53] [12] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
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
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6629 := (m.poolC false [43, 51] [12] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [53, 54] [12] 0 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [53, 63] [12] 0 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h15 h39 h44 h56 h62 h64 h72 h79 h80 h84 h102 h103 h108 h120 h124 h126
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s26469 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3873,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z979,Z5494,Z979,Z979⟩,⟨Z1736,(R Z6600 u64 64),Z1736,Z1736⟩,⟨Z2734,(R Z7659 u64 64),Z2734,Z2734⟩⟩,⟨⟨(R Z165 u20 20),(R (R Z4216 u15 15) u79 79),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1158,Z6010,Z1158,Z1158⟩,⟨(R u39 Z1987 39),Z6834,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R Z3021 u60 60),(R (R Z7798 u44 44) u108 108),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4603 u102 102),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1369,Z6248,Z1369,Z1369⟩,⟨(R u45 Z2301 45),(R (R Z7241 u44 44) u108 108),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3333⟩,⟨⟨Z593,(R (R Z5221 u15 15) u79 79),Z593,Z593⟩,⟨(R u93 Z1497 93),(R Z6446 u64 64),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2508 113),(R Z7449 u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4055 u15 15) u79 79),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z1029 84),(R Z5589 u102 102),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R Z1812 u103 103),(R (R Z6638 u44 44) u108 108),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u56 Z2796 56),(R Z7684 u64 64),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R u84 (R u72 Z186 72) 84),Z4322,(R u84 (R u72 Z186 72) 84),(R u84 (R u72 Z186 72) 84)⟩,⟨Z1201,(R (R Z6076 u44 44) u108 108),Z1201,Z1201⟩,⟨(R u72 Z2074 72),(R (R Z6867 u44 44) u108 108),(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨(R u124 Z3079 124),(R (R Z7828 u44 44) u108 108),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z489,(R (R Z4930 u15 15) u79 79),Z489,Z489⟩,⟨Z1413,(R Z6298 u80 80),Z1413,Z1413⟩,⟨(R u109 Z2325 109),Z7320,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3434⟩,⟨⟨Z694,(R (R Z5242 u15 15) u79 79),Z694,Z694⟩,⟨(R u93 Z1529 93),Z6480,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2526 49),(R (R Z7478 u64 64) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3682⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4130,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u93 Z1076 93),Z5712,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1840 u44 44),Z6673,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u56 Z2850 56),Z7724,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R Z270 u8 8),Z4384,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u29 Z1255 29),Z6128,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2158 u44 44),(R (R Z7009 u44 44) u108 108),(R Z2158 u44 44),(R Z2158 u44 44)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z509,(R (R Z5061 u15 15) u79 79),Z509,Z509⟩,⟨(R u124 (R u84 Z1448 84) 124),(R (R Z6348 u64 64) u80 80),(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨(R u109 Z2362 109),(R (R (R Z7382 u44 44) u64 64) u108 108),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3500⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5271 u15 15) u79 79),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1592 93),Z6520,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2575,(R (R Z7547 u44 44) u108 108),Z2575,Z2575⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4195 u15 15) u79 79),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1128,Z5942,Z1128,Z1128⟩,⟨(R u45 (R u39 Z1873 39) 45),(R Z6785 u80 80),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨Z2942,Z7755,Z2942,Z2942⟩⟩,⟨⟨(R u72 Z385 72),(R Z4519 u102 102),(R u72 Z385 72),(R u72 Z385 72)⟩,⟨Z1328,Z6194,Z1328,Z1328⟩,⟨Z2204,Z7159,Z2204,Z2204⟩,Z3258⟩,⟨⟨(R Z561 u79 79),Z5143,(R Z561 u79 79),(R Z561 u79 79)⟩,⟨(R u29 Z1474 29),Z6414,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R Z2457 u44 44),(R Z7419 u80 80),(R Z2457 u44 44),(R Z2457 u44 44)⟩,Z3569⟩,⟨⟨Z926,(R Z5434 u102 102),Z926,Z926⟩,⟨(R Z1655 u80 80),Z6562,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2614 113),(R (R Z7612 u44 44) u108 108),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3877,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z1017 84),Z5522,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1759 u102 102),Z6606,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u62 (R u56 Z2749 56) 62),Z7663,(R u62 (R u56 Z2749 56) 62),(R u62 (R u56 Z2749 56) 62)⟩⟩,⟨⟨(R u84 (R u72 Z173 72) 84),(R (R Z4227 u15 15) u79 79),(R u84 (R u72 Z173 72) 84),(R u84 (R u72 Z173 72) 84)⟩,⟨Z1170,Z6024,Z1170,Z1170⟩,⟨(R u39 Z2001 39),(R Z6847 u64 64),(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R u124 Z3029 124),(R (R (R Z7802 u44 44) u64 64) u108 108),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z459,(R Z4620 u102 102),Z459,Z459⟩,⟨Z1380,(R (R Z6265 u44 44) u108 108),Z1380,Z1380⟩,⟨(R u109 Z2313 109),(R (R Z7273 u44 44) u108 108),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3351⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R (R Z5225 u15 15) u79 79),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u29 Z1501 29),Z6458,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2512 113),(R Z7462 u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4074,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1033 84),Z5602,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨(R Z1817 u103 103),(R (R Z6646 u44 44) u108 108),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2831,Z7700,Z2831,Z2831⟩⟩,⟨⟨(R u1 Z201 1),Z4332,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u56 Z1216 56),Z6086,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u109 Z2110 109),Z6875,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z3085 124),(R Z7836 u64 64),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z496,Z4961,Z496,Z496⟩,⟨Z1425,(R Z6304 u80 80),Z1425,Z1425⟩,⟨(R u45 Z2330 45),(R (R Z7336 u44 44) u108 108),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3455⟩,⟨⟨(R Z718 u80 80),(R (R (R Z5249 u15 15) u79 79) u102 102),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R Z1552 u126 126),(R Z6489 u64 64),(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u49 Z2531 49),(R (R Z7494 u44 44) u108 108),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4138,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1088 93),Z5733,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1850,Z6680,Z1850,Z1850⟩,⟨(R u56 Z2859 56),(R (R Z7734 u44 44) u108 108),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R u72 Z284 72),Z4420,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨(R u93 Z1292 93),Z6138,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2172,(R Z7026 u64 64),Z2172,Z2172⟩,(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩,⟨⟨Z522,(R (R Z5066 u15 15) u79 79),Z522,Z522⟩,⟨(R u124 Z1452 124),Z6366,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R Z7391 u64 64),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,Z3506⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z5279 u15 15) u79 79) u102 102),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1620,Z6538,Z1620,Z1620⟩,⟨(R u49 Z2586 49),(R (R (R Z7551 u44 44) u64 64) u108 108),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4200 u15 15) u79 79),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1140,Z5976,Z1140,Z1140⟩,⟨Z1931,(R Z6789 u80 80),Z1931,Z1931⟩,⟨(R u62 Z2964 62),(R (R Z7769 u44 44) u108 108),(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨(R u72 Z392 72),Z4550,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1347,(R (R Z6206 u44 44) u108 108),Z1347,Z1347⟩,⟨(R Z2212 u44 44),(R Z7188 u80 80),(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R u124 Z3296 124)⟩,⟨⟨Z565,Z5173,Z565,Z565⟩,⟨(R u93 Z1485 93),(R (R Z6422 u44 44) u108 108),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z2461 u44 44) u64 64),(R Z7428 u80 80),(R (R Z2461 u44 44) u64 64),(R (R Z2461 u44 44) u64 64)⟩,Z3579⟩,⟨⟨Z936,Z5442,Z936,Z936⟩,⟨Z1659,Z6572,Z1659,Z1659⟩,⟨Z2626,(R (R (R Z7617 u44 44) u64 64) u108 108),Z2626,Z2626⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3881,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z1021 84),Z5541,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R Z1763 u102 102),Z6618,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R (R Z2782 u120 120) u126 126),(R (R Z7670 u44 44) u108 108),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨(R u72 Z178 72),(R (R Z4235 u15 15) u79 79),(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1191,(R Z6042 u80 80),Z1191,Z1191⟩,⟨(R u39 Z2032 39),(R Z6855 u64 64),(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u124 Z3034 124),Z7809,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z471,(R (R Z4904 u15 15) u79 79),Z471,Z471⟩,⟨Z1394,Z6272,Z1394,Z1394⟩,⟨(R u109 Z2317 109),(R Z7299 u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3359⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z5230 u15 15) u79 79),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1505 29),(R (R Z6466 u44 44) u108 108),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2516 113),(R (R (R Z7468 u44 44) u80 80) u108 108),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3653⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4094,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z1037 84),Z5642,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1822,Z6654,Z1822,Z1822⟩,⟨(R (R Z2837 u103 103) u120 120),Z7708,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨(R u65 Z233 65),Z4350,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u72 Z1230 72),(R Z6098 u64 64),(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨(R u109 Z2122 109),(R Z6937 u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u124 Z3093 124)⟩,⟨⟨Z500,Z4997,Z500,Z500⟩,⟨Z1440,(R Z6316 u80 80),Z1440,Z1440⟩,⟨(R u45 Z2334 45),Z7345,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3471⟩,⟨⟨Z722,(R (R Z5258 u15 15) u79 79),Z722,Z722⟩,⟨(R u29 Z1557 29),Z6498,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2551 113),Z7517,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3718⟩⟩,⟨⟨⟨Z88,(R Z4156 u102 102),Z88,Z88⟩,⟨Z1107,Z5746,Z1107,Z1107⟩,⟨Z1857,(R Z6700 u64 64),Z1857,Z1857⟩,⟨(R (R u56 Z2866 56) u64 64),Z7742,(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨(R Z298 u102 102),Z4442,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1309,Z6150,Z1309,Z1309⟩,⟨(R Z2183 u108 108),Z7091,(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨Z542,Z5089,Z542,Z542⟩,⟨(R u84 Z1456 84),Z6378,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u45 (R u39 Z2396 39) 45),(R Z7400 u80 80),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,Z3533⟩,⟨⟨(R Z906 u20 20),(R (R Z5293 u15 15) u79 79),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R Z1629 u64 64),Z6546,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u49 Z2590 49),Z7576,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4206 u15 15) u79 79),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1145,Z5988,Z1145,Z1145⟩,⟨Z1943,(R Z6805 u64 64),Z1943,Z1943⟩,⟨(R u124 Z2976 124),(R (R Z7777 u44 44) u108 108),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z4568,(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨Z1354,Z6214,Z1354,Z1354⟩,⟨Z2235,(R (R (R Z7195 u44 44) u80 80) u108 108),Z2235,Z2235⟩,(R (R Z3314 u120 120) u126 126)⟩,⟨⟨Z570,(R (R Z5209 u15 15) u79 79),Z570,Z570⟩,⟨(R u93 Z1489 93),Z6430,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R Z2484 u80 80) u108 108),(R Z7432 u80 80),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,Z3589⟩,⟨⟨(R Z958 u20 20),Z5459,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6578,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u124 (R u84 Z2669 84) 124),Z7640,(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩,Z3850⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3885,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z1025 84),Z5567,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u39 Z1783 39),(R (R Z6630 u44 44) u108 108),(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R (R (R Z2786 u102 102) u120 120) u126 126),Z7674,(R (R (R Z2786 u102 102) u120 120) u126 126),(R (R (R Z2786 u102 102) u120 120) u126 126)⟩⟩,⟨⟨Z182,(R (R Z4252 u15 15) u79 79),Z182,Z182⟩,⟨Z1197,Z6062,Z1197,Z1197⟩,⟨(R u56 (R u39 Z2038 39) 56),(R (R Z6863 u44 44) u108 108),(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,⟨Z3042,(R (R Z7823 u44 44) u108 108),Z3042,Z3042⟩⟩,⟨⟨Z477,(R (R Z4925 u15 15) u79 79),Z477,Z477⟩,⟨Z1409,Z6284,Z1409,Z1409⟩,⟨(R u109 Z2321 109),Z7307,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3375⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5237 u15 15) u79 79),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z6473,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨Z2522,(R (R (R Z7472 u44 44) u80 80) u108 108),Z2522,Z2522⟩,Z3675⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4118,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z1041 84),Z5687,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1830,Z6662,Z1830,Z1830⟩,⟨(R u56 Z2843 56),(R (R (R Z7717 u44 44) u64 64) u108 108),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z256,Z4370,Z256,Z256⟩,⟨(R u84 Z1238 84),Z6118,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z2145,(R (R Z6952 u44 44) u108 108),Z2145,Z2145⟩,(R u124 (R Z3102 u108 108) 124)⟩,⟨⟨Z504,Z5037,Z504,Z504⟩,⟨(R u84 Z1444 84),(R (R (R Z6324 u44 44) u80 80) u108 108),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u45 Z2338 45),(R (R Z7370 u44 44) u108 108),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3493⟩,⟨⟨Z796,(R (R Z5263 u15 15) u79 79),Z796,Z796⟩,⟨(R u93 Z1580 93),(R (R Z6508 u44 44) u108 108),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2555 113),(R Z7530 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4187,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1117,Z5856,Z1117,Z1117⟩,⟨Z1867,Z6770,Z1867,Z1867⟩,⟨(R u113 Z2927 113),(R (R Z7750 u44 44) u108 108),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u72 Z332 72),Z4470,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1321,Z6178,Z1321,Z1321⟩,⟨Z2187,(R (R Z7145 u44 44) u108 108),Z2187,Z2187⟩,(R Z3237 u61 61)⟩,⟨⟨Z554,Z5126,Z554,Z554⟩,⟨(R u29 Z1468 29),(R Z6398 u64 64),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2435,(R Z7407 u80 80),Z2435,Z2435⟩,Z3546⟩,⟨⟨(R u84 Z922 84),(R (R Z5306 u15 15) u79 79),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1645,Z6554,Z1645,Z1645⟩,⟨(R u113 Z2604 113),(R Z7596 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3774⟩⟩,⟨⟨⟨Z139,(R (R Z4211 u15 15) u79 79),Z139,Z139⟩,⟨Z1149,(R (R Z6001 u44 44) u108 108),Z1149,Z1149⟩,⟨Z1949,(R (R Z6822 u44 44) u108 108),Z1949,Z1949⟩,⟨(R Z2997 u126 126),(R (R (R Z7781 u44 44) u64 64) u108 108),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R (R u72 Z405 72) u80 80),(R Z4595 u102 102),(R (R u72 Z405 72) u80 80),(R (R u72 Z405 72) u80 80)⟩,⟨Z1358,Z6228,Z1358,Z1358⟩,⟨(R Z2239 u108 108),(R Z7199 u80 80),(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3320⟩,⟨⟨Z577,(R (R (R Z5213 u15 15) u79 79) u102 102),Z577,Z577⟩,⟨(R u93 Z1493 93),Z6440,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2490 49),(R Z7439 u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3613⟩,⟨⟨(R u84 Z968 84),(R Z5474 u102 102),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6588,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2713 113),Z7647,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3857⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3874,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z980,Z5498,Z980,Z980⟩,⟨Z1737,(R (R Z6601 u44 44) u108 108),Z1737,Z1737⟩,⟨(R u62 (R u56 Z2736 56) 62),(R (R Z7660 u44 44) u108 108),(R u62 (R u56 Z2736 56) 62),(R u62 (R u56 Z2736 56) 62)⟩⟩,⟨⟨(R (R Z166 u8 8) u20 20),(R (R (R Z4219 u15 15) u79 79) u102 102),(R (R Z166 u8 8) u20 20),(R (R Z166 u8 8) u20 20)⟩,⟨Z1160,Z6012,Z1160,Z1160⟩,⟨(R u39 Z1994 39),Z6840,(R u39 Z1994 39),(R u39 Z1994 39)⟩,⟨(R Z3023 u60 60),(R (R Z7799 u44 44) u108 108),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4604 u102 102),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1370,Z6256,Z1370,Z1370⟩,⟨(R u45 Z2303 45),Z7243,(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3335⟩,⟨⟨Z594,(R (R Z5222 u15 15) u79 79),Z594,Z594⟩,⟨(R u93 Z1498 93),Z6452,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2509 113),(R (R (R Z7454 u44 44) u80 80) u108 108),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4056 u15 15) u79 79),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z1030 84),Z5593,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R Z1813 u103 103),(R (R Z6640 u44 44) u108 108),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u56 (R u39 Z2797 39) 56),(R (R Z7690 u44 44) u108 108),(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩⟩,⟨⟨(R u84 Z187 84),Z4326,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1203,Z6078,Z1203,Z1203⟩,⟨(R (R (R Z2077 u102 102) u103 103) u120 120),(R (R (R Z6868 u44 44) u64 64) u108 108),(R (R (R Z2077 u102 102) u103 103) u120 120),(R (R (R Z2077 u102 102) u103 103) u120 120)⟩,⟨(R u124 Z3080 124),(R (R (R Z7829 u44 44) u64 64) u108 108),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z491,(R (R Z4931 u15 15) u79 79),Z491,Z491⟩,⟨Z1414,(R Z6300 u80 80),Z1414,Z1414⟩,⟨(R u109 Z2326 109),Z7323,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3451⟩,⟨⟨Z695,(R (R Z5246 u15 15) u79 79),Z695,Z695⟩,⟨(R u93 Z1531 93),Z6484,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2528 49),(R Z7479 u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4132,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 Z1077 93),Z5716,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1845,Z6674,Z1845,Z1845⟩,⟨(R u56 Z2852 56),(R Z7726 u64 64),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u72 Z275 72),(R Z4386 u102 102),(R u72 Z275 72),(R u72 Z275 72)⟩,⟨(R u93 Z1281 93),Z6130,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2159 u44 44),(R (R Z7016 u44 44) u108 108),(R Z2159 u44 44),(R Z2159 u44 44)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z510,(R (R Z5062 u15 15) u79 79),Z510,Z510⟩,⟨(R u124 Z1449 124),Z6350,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R (R Z2381 u102 102) u126 126),Z7383,(R (R Z2381 u102 102) u126 126),(R (R Z2381 u102 102) u126 126)⟩,Z3501⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5272 u15 15) u79 79),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1594 93),Z6528,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2577 49),(R (R Z7548 u44 44) u108 108),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3741⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4196 u15 15) u79 79),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1133,Z5954,Z1133,Z1133⟩,⟨(R u45 (R u39 Z1886 39) 45),(R (R (R Z6786 u44 44) u80 80) u108 108),(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨Z2946,(R Z7758 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u72 Z386 72),Z4526,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1330,Z6196,Z1330,Z1330⟩,⟨Z2209,(R Z7162 u64 64),Z2209,Z2209⟩,Z3260⟩,⟨⟨Z562,(R Z5159 u102 102),Z562,Z562⟩,⟨(R u29 Z1475 29),Z6416,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R (R Z2458 u44 44) u64 64),(R Z7423 u80 80),(R (R Z2458 u44 44) u64 64),(R (R Z2458 u44 44) u64 64)⟩,Z3572⟩,⟨⟨Z927,Z5436,Z927,Z927⟩,⟨(R Z1656 u80 80),Z6564,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2615 113),(R (R Z7613 u44 44) u108 108),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3878,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z1018 84),Z5527,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R Z1760 u102 102),Z6610,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u56 Z2750 56),(R (R Z7667 u44 44) u108 108),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R u72 Z174 72),(R (R Z4230 u15 15) u79 79),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1172,Z6030,Z1172,Z1172⟩,⟨(R u39 Z2002 39),Z6848,(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R u124 Z3030 124),Z7803,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z460,Z4651,Z460,Z460⟩,⟨Z1381,(R (R Z6266 u44 44) u108 108),Z1381,Z1381⟩,⟨(R u109 Z2314 109),(R (R Z7274 u44 44) u108 108),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3352⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R (R (R Z5226 u15 15) u79 79) u102 102),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u29 Z1502 29),Z6460,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2513 113),(R Z7463 u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4078,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z1034 84),Z5603,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1818,(R (R Z6648 u44 44) u108 108),Z1818,Z1818⟩,⟨(R (R Z2834 u103 103) u120 120),(R (R Z7705 u44 44) u108 108),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨Z218,(R Z4334 u102 102),Z218,Z218⟩,⟨(R (R Z1222 u8 8) u20 20),Z6090,(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨(R u109 Z2115 109),(R Z6882 u64 64),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 Z3087 124),(R Z7839 u64 64),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z497,Z4974,Z497,Z497⟩,⟨(R (R Z1435 u20 20) u60 60),(R Z6310 u80 80),(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨(R u45 Z2331 45),Z7338,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3456⟩,⟨⟨(R Z719 u80 80),(R (R Z5252 u15 15) u79 79),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1553,(R Z6490 u64 64),Z1553,Z1553⟩,⟨(R u49 Z2532 49),Z7501,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4146,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1095,Z5737,Z1095,Z1095⟩,⟨Z1851,(R Z6685 u64 64),Z1851,Z1851⟩,⟨(R (R u56 Z2861 56) u64 64),Z7736,(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨(R u72 Z285 72),Z4422,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u93 Z1293 93),(R (R Z6142 u44 44) u108 108),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2179,(R (R (R Z7075 u44 44) u80 80) u108 108),Z2179,Z2179⟩,(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩,⟨⟨Z528,(R (R Z5067 u15 15) u79 79),Z528,Z528⟩,⟨(R u84 Z1453 84),Z6368,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u45 Z2385 45),(R Z7394 u64 64),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3527⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z5280 u15 15) u79 79) u102 102),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1623,(R (R Z6541 u44 44) u108 108),Z1623,Z1623⟩,⟨(R u49 Z2587 49),Z7558,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4202 u15 15) u79 79),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1142,Z5980,Z1142,Z1142⟩,⟨Z1936,(R (R Z6792 u64 64) u80 80),Z1936,Z1936⟩,⟨(R u62 Z2965 62),Z7770,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨(R u72 Z395 72),Z4551,(R u72 Z395 72),(R u72 Z395 72)⟩,⟨Z1348,(R (R Z6208 u44 44) u108 108),Z1348,Z1348⟩,⟨Z2229,(R Z7190 u80 80),Z2229,Z2229⟩,(R u124 Z3297 124)⟩,⟨⟨Z566,Z5182,Z566,Z566⟩,⟨(R u93 Z1486 93),(R (R Z6424 u44 44) u108 108),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2469,(R Z7429 u80 80),Z2469,Z2469⟩,Z3581⟩,⟨⟨Z953,(R Z5445 u102 102),Z953,Z953⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6573 u44 44) u108 108),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2628,Z7619,Z2628,Z2628⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3882,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z1022 84),Z5546,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1765,Z6620,Z1765,Z1765⟩,⟨(R (R Z2783 u102 102) u120 120),(R (R Z7671 u44 44) u108 108),(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩⟩,⟨⟨(R u84 (R u72 Z179 72) 84),(R (R Z4236 u15 15) u79 79),(R u84 (R u72 Z179 72) 84),(R u84 (R u72 Z179 72) 84)⟩,⟨Z1193,Z6046,Z1193,Z1193⟩,⟨(R u56 (R u39 Z2033 39) 56),(R (R Z6856 u44 44) u108 108),(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,⟨(R u124 Z3035 124),(R (R Z7818 u44 44) u108 108),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z472,(R (R Z4922 u15 15) u79 79),Z472,Z472⟩,⟨Z1406,Z6276,Z1406,Z1406⟩,⟨(R u109 Z2318 109),(R (R (R Z7300 u44 44) u80 80) u108 108),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3368⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z5234 u15 15) u79 79),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1506 29),(R (R Z6468 u44 44) u108 108),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2517 113),(R (R (R Z7469 u44 44) u80 80) u108 108),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3671⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4098,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z1038 84),Z5646,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1824,Z6656,Z1824,Z1824⟩,⟨(R (R Z2838 u103 103) u120 120),(R (R Z7712 u44 44) u108 108),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨(R u65 Z239 65),Z4352,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u84 Z1232 84),Z6102,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z2133,(R Z6941 u80 80),Z2133,Z2133⟩,(R u124 Z3096 124)⟩,⟨⟨Z501,Z5002,Z501,Z501⟩,⟨(R u84 Z1441 84),(R Z6318 u80 80),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u62 (R u45 Z2335 45) 62),(R (R Z7346 u44 44) u108 108),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,Z3488⟩,⟨⟨Z789,(R (R (R Z5259 u15 15) u79 79) u102 102),Z789,Z789⟩,⟨(R u29 Z1564 29),Z6500,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2552 113),Z7520,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4162,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1108,(R Z5756 u102 102),Z1108,Z1108⟩,⟨Z1860,(R (R Z6757 u44 44) u108 108),Z1860,Z1860⟩,⟨(R u49 Z2895 49),Z7743,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z300,Z4451,Z300,Z300⟩,⟨Z1311,Z6154,Z1311,Z1311⟩,⟨(R Z2184 u108 108),(R (R Z7130 u44 44) u108 108),(R Z2184 u108 108),(R Z2184 u108 108)⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨Z546,(R Z5093 u102 102),Z546,Z546⟩,⟨(R u124 (R u84 Z1457 84) 124),Z6382,(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨(R u109 Z2409 109),(R Z7402 u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3536⟩,⟨⟨(R Z907 u20 20),(R (R Z5297 u15 15) u79 79),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R Z1630 u64 64),Z6548,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u49 Z2591 49),(R Z7577 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4207 u15 15) u79 79),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1146,Z5990,Z1146,Z1146⟩,⟨Z1945,Z6809,Z1945,Z1945⟩,⟨(R u124 Z2986 124),(R (R Z7778 u44 44) u108 108),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u72 Z402 72),Z4572,(R u72 Z402 72),(R u72 Z402 72)⟩,⟨Z1355,Z6218,Z1355,Z1355⟩,⟨(R Z2236 u108 108),(R Z7196 u80 80),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3317⟩,⟨⟨Z571,(R (R Z5210 u15 15) u79 79),Z571,Z571⟩,⟨(R u93 Z1490 93),Z6432,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2485 u80 80),(R (R Z7433 u64 64) u80 80),(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3591⟩,⟨⟨(R Z959 u20 20),Z5463,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6580,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u124 (R u84 Z2674 84) 124),Z7641,(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩,Z3852⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3886,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z1026 84),Z5576,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1789,(R (R Z6632 u44 44) u108 108),Z1789,Z1789⟩,⟨Z2787,(R Z7677 u64 64),Z2787,Z2787⟩⟩,⟨⟨(R u84 Z183 84),Z4314,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1198,Z6066,Z1198,Z1198⟩,⟨(R u56 Z2042 56),(R (R Z6864 u44 44) u108 108),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z3043,(R (R Z7824 u44 44) u108 108),Z3043,Z3043⟩⟩,⟨⟨Z478,(R (R Z4926 u15 15) u79 79),Z478,Z478⟩,⟨Z1410,Z6288,Z1410,Z1410⟩,⟨(R u109 Z2322 109),Z7309,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3382⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R (R Z5238 u15 15) u79 79) u102 102),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z6474,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u49 Z2523 49),(R (R (R (R Z7473 u44 44) u64 64) u80 80) u108 108),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4122 u15 15) u79 79),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u29 Z1044 29),Z5688,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1831,Z6664,Z1831,Z1831⟩,⟨(R u56 Z2844 56),Z7718,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z265,Z4374,Z265,Z265⟩,⟨(R u84 (R u72 Z1239 72) 84),Z6120,(R u84 (R u72 Z1239 72) 84),(R u84 (R u72 Z1239 72) 84)⟩,⟨Z2146,(R (R Z6975 u44 44) u108 108),Z2146,Z2146⟩,(R u124 (R Z3103 u108 108) 124)⟩,⟨⟨Z506,(R (R Z5058 u15 15) u79 79),Z506,Z506⟩,⟨Z1445,(R Z6332 u80 80),Z1445,Z1445⟩,⟨(R u62 (R u45 Z2339 45) 62),Z7372,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,Z3495⟩,⟨⟨(R (R Z798 u8 8) u15 15),(R (R Z5267 u15 15) u79 79),(R (R Z798 u8 8) u15 15),(R (R Z798 u8 8) u15 15)⟩,⟨(R u93 Z1581 93),Z6512,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2556 113),(R (R Z7532 u44 44) u108 108),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4188,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1118,Z5886,Z1118,Z1118⟩,⟨(R Z1868 u108 108),(R (R Z6772 u44 44) u108 108),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u113 Z2928 113),(R (R Z7751 u44 44) u108 108),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4476,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨Z1322,Z6184,Z1322,Z1322⟩,⟨(R Z2188 u108 108),(R (R Z7152 u44 44) u108 108),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3242⟩,⟨⟨Z558,Z5133,Z558,Z558⟩,⟨(R u29 Z1470 29),Z6402,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2444,(R (R Z7410 u64 64) u80 80),Z2444,Z2444⟩,Z3547⟩,⟨⟨(R u84 Z923 84),Z5426,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1650,Z6556,Z1650,Z1650⟩,⟨(R u113 Z2605 113),(R (R Z7598 u44 44) u108 108),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3793⟩⟩,⟨⟨⟨Z141,(R (R Z4212 u15 15) u79 79),Z141,Z141⟩,⟨Z1153,(R (R Z6002 u44 44) u108 108),Z1153,Z1153⟩,⟨(R u39 Z1982 39),Z6824,(R u39 Z1982 39),(R u39 Z1982 39)⟩,⟨Z2999,(R Z7786 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u1 Z408 1),(R Z4596 u102 102),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1359,Z6242,Z1359,Z1359⟩,⟨(R Z2240 u108 108),(R (R Z7201 u64 64) u80 80),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3325⟩,⟨⟨Z579,(R (R Z5215 u15 15) u79 79),Z579,Z579⟩,⟨(R u93 Z1494 93),Z6442,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2505 49),(R Z7441 u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3614⟩,⟨⟨(R u84 Z970 84),(R Z5476 u102 102),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1712,Z6592,Z1712,Z1712⟩,⟨(R u113 Z2714 113),(R Z7651 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3875,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z988,Z5502,Z988,Z988⟩,⟨Z1752,(R (R Z6602 u44 44) u108 108),Z1752,Z1752⟩,⟨(R u62 (R u56 Z2745 56) 62),Z7661,(R u62 (R u56 Z2745 56) 62),(R u62 (R u56 Z2745 56) 62)⟩⟩,⟨⟨(R (R Z167 u8 8) u20 20),(R (R (R Z4220 u15 15) u79 79) u102 102),(R (R Z167 u8 8) u20 20),(R (R Z167 u8 8) u20 20)⟩,⟨Z1165,Z6016,Z1165,Z1165⟩,⟨(R u39 Z1996 39),(R (R Z6841 u44 44) u108 108),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u124 Z3026 124),(R (R Z7800 u44 44) u108 108),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4618 u102 102),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1374,Z6258,Z1374,Z1374⟩,⟨(R u45 Z2305 45),(R (R Z7265 u44 44) u108 108),(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3337⟩,⟨⟨(R Z612 u80 80),(R (R Z5223 u15 15) u79 79),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1499 93),Z6454,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2510 113),(R Z7456 u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4062,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z1031 84),Z5597,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R Z1814 u103 103),(R (R Z6642 u44 44) u108 108),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u39 Z2807 39),Z7692,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R u1 Z195 1),Z4327,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u56 Z1205 56),Z6082,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z2083,(R Z6873 u64 64),Z2083,Z2083⟩,⟨(R u124 Z3082 124),(R (R (R Z7831 u44 44) u64 64) u108 108),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z492,(R (R Z4932 u15 15) u79 79),Z492,Z492⟩,⟨Z1416,(R Z6301 u80 80),Z1416,Z1416⟩,⟨(R u109 Z2328 109),Z7327,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3452⟩,⟨⟨Z696,(R (R Z5247 u15 15) u79 79),Z696,Z696⟩,⟨(R u93 Z1532 93),Z6486,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2529 49),(R Z7480 u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3688⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4134,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1082 93),(R Z5718 u102 102),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1847,Z6676,Z1847,Z1847⟩,⟨(R u56 Z2853 56),(R Z7729 u64 64),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R u72 Z276 72),(R Z4388 u102 102),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R u93 Z1286 93),Z6132,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2170,(R (R Z7017 u44 44) u108 108),Z2170,Z2170⟩,(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩,⟨⟨Z511,(R (R Z5063 u15 15) u79 79),Z511,Z511⟩,⟨(R u84 Z1450 84),Z6354,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨Z2382,Z7388,Z2382,Z2382⟩,Z3503⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5276 u15 15) u79 79),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1604 u79 79),Z6534,(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u49 Z2578 49),(R (R Z7549 u44 44) u108 108),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4198 u15 15) u79 79),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1134,Z5968,Z1134,Z1134⟩,⟨(R u109 Z1917 109),(R Z6787 u80 80),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u62 Z2952 62),(R Z7765 u64 64),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨(R u72 Z389 72),Z4527,(R u72 Z389 72),(R u72 Z389 72)⟩,⟨Z1332,Z6198,Z1332,Z1332⟩,⟨(R Z2210 u44 44),(R (R Z7181 u44 44) u108 108),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3261⟩,⟨⟨(R Z563 u79 79),(R Z5160 u102 102),(R Z563 u79 79),(R Z563 u79 79)⟩,⟨(R (R u29 Z1483 29) u61 61),Z6418,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R Z2459 u64 64),(R Z7426 u80 80),(R Z2459 u64 64),(R Z2459 u64 64)⟩,Z3575⟩,⟨⟨Z929,Z5437,Z929,Z929⟩,⟨(R Z1657 u80 80),(R Z6568 u64 64),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u113 Z2616 113),(R (R Z7615 u44 44) u108 108),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3879,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1019 84),Z5531,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R Z1761 u102 102),Z6614,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u62 Z2754 62),(R (R Z7668 u44 44) u108 108),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R u84 Z175 84),(R (R Z4231 u15 15) u79 79),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1181,Z6034,Z1181,Z1181⟩,⟨Z2030,(R (R Z6849 u44 44) u108 108),Z2030,Z2030⟩,⟨(R u124 Z3031 124),Z7804,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z465,Z4655,Z465,Z465⟩,⟨Z1383,(R (R Z6268 u44 44) u108 108),Z1383,Z1383⟩,⟨(R u109 Z2315 109),(R (R (R Z7277 u44 44) u64 64) u108 108),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3353⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R (R Z5228 u15 15) u79 79),(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u29 Z1503 29),Z6462,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2514 113),(R Z7464 u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4082,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1035 84),Z5607,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1819,(R (R (R Z6650 u44 44) u64 64) u108 108),Z1819,Z1819⟩,⟨(R Z2835 u120 120),Z7706,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4336 u102 102),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u84 Z1228 84),Z6092,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R u109 Z2116 109),(R Z6932 u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z3089 124),(R Z7845 u64 64),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z498,Z4981,Z498,Z498⟩,⟨(R (R Z1437 u20 20) u60 60),(R Z6312 u80 80),(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z7341,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,Z3458⟩,⟨⟨(R Z720 u80 80),(R (R Z5253 u15 15) u79 79),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1554 29),Z6494,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2549 113),(R (R Z7505 u44 44) u108 108),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4152,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1101,Z5738,Z1101,Z1101⟩,⟨Z1854,Z6694,Z1854,Z1854⟩,⟨(R (R u56 Z2862 56) u64 64),(R Z7740 u64 64),(R (R u56 Z2862 56) u64 64),(R (R u56 Z2862 56) u64 64)⟩⟩,⟨⟨(R u72 Z287 72),Z4426,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1304,(R (R Z6144 u44 44) u108 108),Z1304,Z1304⟩,⟨Z2180,(R Z7077 u80 80),Z2180,Z2180⟩,(R u62 (R Z3183 u61 61) 62)⟩,⟨⟨Z536,(R (R Z5068 u15 15) u79 79),Z536,Z536⟩,⟨(R u124 (R u84 Z1454 84) 124),(R (R Z6374 u44 44) u108 108),(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R Z7398 u80 80),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,Z3528⟩,⟨⟨Z883,(R (R (R Z5284 u15 15) u79 79) u102 102),Z883,Z883⟩,⟨Z1627,(R (R Z6542 u44 44) u108 108),Z1627,Z1627⟩,⟨(R u49 Z2588 49),Z7567,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4203 u15 15) u79 79),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1143,Z5982,Z1143,Z1143⟩,⟨Z1937,(R (R Z6799 u44 44) u108 108),Z1937,Z1937⟩,⟨(R Z2970 u60 60),Z7771,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u72 Z398 72),(R Z4556 u102 102),(R u72 Z398 72),(R u72 Z398 72)⟩,⟨Z1350,Z6210,Z1350,Z1350⟩,⟨Z2230,(R Z7191 u80 80),Z2230,Z2230⟩,Z3300⟩,⟨⟨Z567,Z5186,Z567,Z567⟩,⟨(R u93 Z1487 93),Z6426,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2475,(R Z7430 u80 80),Z2475,Z2475⟩,Z3582⟩,⟨⟨Z954,Z5449,Z954,Z954⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6574 u44 44) u108 108),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2652 u20 20) u60 60),(R (R Z7636 u44 44) u108 108),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩,Z3847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3883,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z1023 84),(R Z5554 u102 102),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R u39 Z1770 39),Z6624,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R (R (R Z2784 u102 102) u120 120) u126 126),(R (R (R Z7672 u44 44) u64 64) u108 108),(R (R (R Z2784 u102 102) u120 120) u126 126),(R (R (R Z2784 u102 102) u120 120) u126 126)⟩⟩,⟨⟨(R u72 Z180 72),(R (R Z4250 u15 15) u79 79),(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1195,Z6050,Z1195,Z1195⟩,⟨(R u39 Z2035 39),Z6857,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨Z3037,(R (R Z7819 u44 44) u108 108),Z3037,Z3037⟩⟩,⟨⟨Z475,(R (R Z4923 u15 15) u79 79),Z475,Z475⟩,⟨Z1407,Z6278,Z1407,Z1407⟩,⟨(R u109 Z2319 109),(R Z7302 u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3370⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R Z5235 u15 15) u79 79),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z6470,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u113 Z2519 113),(R (R (R Z7470 u44 44) u80 80) u108 108),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3672⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4102,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z1039 84),Z5658,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1825,Z6658,Z1825,Z1825⟩,⟨(R Z2839 u103 103),(R (R Z7713 u44 44) u108 108),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z244,Z4366,Z244,Z244⟩,⟨(R u84 (R u72 Z1233 72) 84),(R Z6110 u80 80),(R u84 (R u72 Z1233 72) 84),(R u84 (R u72 Z1233 72) 84)⟩,⟨Z2136,(R Z6942 u80 80),Z2136,Z2136⟩,(R u124 (R Z3099 u108 108) 124)⟩,⟨⟨Z502,Z5007,Z502,Z502⟩,⟨Z1442,(R (R (R Z6321 u44 44) u80 80) u108 108),Z1442,Z1442⟩,⟨(R u45 Z2336 45),Z7348,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3489⟩,⟨⟨Z790,(R (R Z5261 u15 15) u79 79),Z790,Z790⟩,⟨(R u29 Z1566 29),Z6504,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2553 113),(R Z7521 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3721⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4163,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1111,(R Z5796 u102 102),Z1111,Z1111⟩,⟨(R Z1865 u108 108),(R Z6764 u80 80),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u49 Z2902 49),(R (R Z7748 u44 44) u108 108),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R (R Z321 u8 8) u15 15),Z4452,(R (R Z321 u8 8) u15 15),(R (R Z321 u8 8) u15 15)⟩,⟨Z1316,Z6156,Z1316,Z1316⟩,⟨(R Z2185 u108 108),(R Z7136 u64 64),(R Z2185 u108 108),(R Z2185 u108 108)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨Z547,Z5110,Z547,Z547⟩,⟨(R u124 Z1458 124),Z6386,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 Z2411 109),(R (R (R Z7404 u44 44) u80 80) u108 108),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3540⟩,⟨⟨(R u84 Z920 84),(R (R Z5298 u15 15) u79 79),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R Z1631 u64 64),Z6550,(R Z1631 u64 64),(R Z1631 u64 64)⟩,⟨(R u113 Z2602 113),(R (R Z7581 u44 44) u108 108),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3767⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4208 u15 15) u79 79),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1147,Z5992,Z1147,Z1147⟩,⟨Z1946,Z6813,Z1946,Z1946⟩,⟨(R u124 Z2987 124),(R (R Z7779 u44 44) u108 108),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R (R u72 Z403 72) u80 80),Z4587,(R (R u72 Z403 72) u80 80),(R (R u72 Z403 72) u80 80)⟩,⟨Z1356,Z6220,Z1356,Z1356⟩,⟨(R Z2237 u108 108),(R Z7197 u80 80),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3318⟩,⟨⟨Z573,(R (R Z5211 u15 15) u79 79),Z573,Z573⟩,⟨(R u93 Z1491 93),Z6434,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R (R Z2486 u80 80) u108 108),(R Z7436 u80 80),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,Z3595⟩,⟨⟨(R Z960 u20 20),(R Z5464 u102 102),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6582,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2681,(R Z7642 u64 64),Z2681,Z2681⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4050,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z1027 84),Z5580,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1800,(R (R Z6634 u44 44) u108 108),Z1800,Z1800⟩,⟨(R u56 (R u39 Z2793 39) 56),Z7678,(R u56 (R u39 Z2793 39) 56),(R u56 (R u39 Z2793 39) 56)⟩⟩,⟨⟨(R u84 (R u72 Z184 72) 84),Z4316,(R u84 (R u72 Z184 72) 84),(R u84 (R u72 Z184 72) 84)⟩,⟨Z1199,Z6070,Z1199,Z1199⟩,⟨(R u56 Z2044 56),(R (R Z6865 u44 44) u108 108),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z3044,(R (R Z7825 u44 44) u108 108),Z3044,Z3044⟩⟩,⟨⟨Z486,(R (R Z4927 u15 15) u79 79),Z486,Z486⟩,⟨Z1411,(R Z6292 u64 64),Z1411,Z1411⟩,⟨(R u109 Z2323 109),Z7315,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3385⟩,⟨⟨Z671,(R (R Z5240 u15 15) u79 79),Z671,Z671⟩,⟨(R u93 Z1527 93),Z6476,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2524 49),(R Z7474 u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3679⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4123 u15 15) u79 79),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u29 Z1057 29),Z5693,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1834,Z6666,Z1834,Z1834⟩,⟨(R u56 Z2846 56),Z7719,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z267,Z4378,Z267,Z267⟩,⟨(R u72 Z1241 72),Z6122,(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨Z2156,(R (R Z6994 u44 44) u108 108),Z2156,Z2156⟩,(R u124 (R Z3104 u108 108) 124)⟩,⟨⟨Z507,(R (R Z5059 u15 15) u79 79),Z507,Z507⟩,⟨(R u124 Z1446 124),(R Z6334 u80 80),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 Z2356 109),(R (R Z7378 u44 44) u108 108),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3496⟩,⟨⟨(R (R Z802 u8 8) u15 15),(R (R (R Z5268 u15 15) u79 79) u102 102),(R (R Z802 u8 8) u15 15),(R (R Z802 u8 8) u15 15)⟩,⟨(R u93 Z1583 93),Z6513,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2557 113),(R (R Z7539 u44 44) u108 108),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3737⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4193 u15 15) u79 79),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1119,Z5902,Z1119,Z1119⟩,⟨(R Z1869 u108 108),Z6774,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u113 Z2933 113),(R (R Z7752 u44 44) u108 108),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u72 Z380 72),Z4510,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1323,Z6186,Z1323,Z1323⟩,⟨Z2189,(R (R Z7153 u44 44) u108 108),Z2189,Z2189⟩,Z3245⟩,⟨⟨(R Z559 u79 79),Z5137,(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R u29 Z1471 29),Z6410,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2450,(R (R (R Z7416 u44 44) u80 80) u108 108),Z2450,Z2450⟩,Z3550⟩,⟨⟨(R u84 Z924 84),Z5431,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R Z1653 u80 80),Z6558,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2612 113),(R (R Z7605 u44 44) u108 108),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3794⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),(R (R Z4214 u15 15) u79 79),(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨Z1154,(R (R Z6004 u44 44) u108 108),Z1154,Z1154⟩,⟨(R u39 Z1983 39),(R Z6828 u64 64),(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨Z3018,(R Z7793 u64 64),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z434 65),(R Z4600 u102 102),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1360,Z6244,Z1360,Z1360⟩,⟨Z2241,(R (R Z7231 u44 44) u108 108),Z2241,Z2241⟩,Z3328⟩,⟨⟨Z582,(R (R Z5216 u15 15) u79 79),Z582,Z582⟩,⟨(R u93 Z1495 93),Z6444,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2506 113),(R (R Z7443 u64 64) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3615⟩,⟨⟨(R u84 Z971 84),(R Z5480 u102 102),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1723,Z6594,Z1723,Z1723⟩,⟨(R u113 Z2719 113),(R (R Z7653 u44 44) u108 108),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3876,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z1016 84),Z5516,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1753,(R (R Z6604 u44 44) u108 108),Z1753,Z1753⟩,⟨(R u62 (R u56 Z2748 56) 62),Z7662,(R u62 (R u56 Z2748 56) 62),(R u62 (R u56 Z2748 56) 62)⟩⟩,⟨⟨(R u72 Z172 72),(R (R Z4226 u15 15) u79 79),(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1167,Z6020,Z1167,Z1167⟩,⟨(R u39 Z1998 39),Z6843,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R u124 Z3028 124),(R (R Z7801 u44 44) u108 108),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z455,(R Z4619 u102 102),Z455,Z455⟩,⟨Z1375,Z6260,Z1375,Z1375⟩,⟨(R (R u45 Z2312 45) u61 61),(R (R Z7272 u44 44) u108 108),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,Z3339⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R (R Z5224 u15 15) u79 79),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨Z1500,Z6456,Z1500,Z1500⟩,⟨(R u113 Z2511 113),(R (R (R Z7461 u44 44) u80 80) u108 108),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3635⟩⟩,⟨⟨⟨Z35,Z4070,Z35,Z35⟩,⟨(R u84 Z1032 84),(R Z5599 u102 102),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1815,(R (R Z6644 u44 44) u108 108),Z1815,Z1815⟩,⟨Z2828,(R (R Z7698 u44 44) u108 108),Z2828,Z2828⟩⟩,⟨⟨(R u1 Z200 1),Z4330,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u56 Z1210 56),Z6084,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u45 Z2084 45),Z6874,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 Z3083 124),Z7833,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z495,(R (R Z4936 u15 15) u79 79),Z495,Z495⟩,⟨Z1419,(R Z6302 u80 80),Z1419,Z1419⟩,⟨Z2329,Z7332,Z2329,Z2329⟩,Z3454⟩,⟨⟨Z715,(R (R Z5248 u15 15) u79 79),Z715,Z715⟩,⟨(R u93 Z1534 93),Z6488,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2530 49),(R (R Z7482 u64 64) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4136,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1083 93),(R Z5720 u102 102),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1848,Z6678,Z1848,Z1848⟩,⟨(R u56 Z2856 56),Z7733,(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z281,Z4402,Z281,Z281⟩,⟨(R u93 Z1287 93),Z6134,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2171,Z7023,Z2171,Z2171⟩,(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩,⟨⟨Z512,(R (R (R Z5064 u15 15) u79 79) u102 102),Z512,Z512⟩,⟨Z1451,Z6362,Z1451,Z1451⟩,⟨(R u45 Z2383 45),Z7389,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3505⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z5278 u15 15) u79 79) u102 102),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1606,Z6536,Z1606,Z1606⟩,⟨(R u49 Z2579 49),(R (R Z7550 u44 44) u108 108),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4199 u15 15) u79 79),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1139,(R Z5972 u80 80),Z1139,Z1139⟩,⟨(R (R Z1920 u102 102) u103 103),(R Z6788 u80 80),(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨(R u62 Z2953 62),(R Z7767 u64 64),(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨(R u72 Z391 72),Z4534,(R u72 Z391 72),(R u72 Z391 72)⟩,⟨Z1341,Z6202,Z1341,Z1341⟩,⟨(R Z2211 u44 44),Z7183,(R Z2211 u44 44),(R Z2211 u44 44)⟩,Z3263⟩,⟨⟨(R Z564 u79 79),Z5172,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u93 Z1484 93),Z6420,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R Z2460 u44 44) u64 64),(R (R (R Z7427 u44 44) u80 80) u108 108),(R (R Z2460 u44 44) u64 64),(R (R Z2460 u44 44) u64 64)⟩,Z3578⟩,⟨⟨Z934,Z5438,Z934,Z934⟩,⟨(R Z1658 u80 80),Z6570,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u113 Z2617 113),(R (R Z7616 u44 44) u108 108),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3880,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z1020 84),Z5537,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1762,Z6616,Z1762,Z1762⟩,⟨(R (R (R Z2781 u102 102) u120 120) u126 126),(R (R Z7669 u44 44) u108 108),(R (R (R Z2781 u102 102) u120 120) u126 126),(R (R (R Z2781 u102 102) u120 120) u126 126)⟩⟩,⟨⟨Z176,(R (R Z4234 u15 15) u79 79),Z176,Z176⟩,⟨Z1186,Z6038,Z1186,Z1186⟩,⟨(R u39 Z2031 39),Z6851,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u124 Z3032 124),Z7808,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z466,Z4656,Z466,Z466⟩,⟨Z1389,Z6270,Z1389,Z1389⟩,⟨(R u109 Z2316 109),(R Z7296 u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3357⟩,⟨⟨Z618,(R (R Z5229 u15 15) u79 79),Z618,Z618⟩,⟨(R u62 (R u29 Z1504 29) 62),Z6464,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u113 Z2515 113),(R (R Z7467 u64 64) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4086 u102 102),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1036 84),(R Z5620 u102 102),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1821,(R (R (R Z6652 u44 44) u64 64) u108 108),Z1821,Z1821⟩,⟨(R (R Z2836 u103 103) u120 120),Z7707,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u65 Z227 65),Z4346,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1229,Z6094,Z1229,Z1229⟩,⟨(R u109 Z2121 109),(R Z6934 u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u124 Z3091 124)⟩,⟨⟨Z499,Z4986,Z499,Z499⟩,⟨(R (R Z1439 u20 20) u60 60),(R Z6314 u80 80),(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R u45 Z2333 45),(R Z7342 u64 64),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3470⟩,⟨⟨(R Z721 u80 80),(R (R Z5257 u15 15) u79 79),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1555 29),Z6496,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2550 113),(R (R Z7515 u44 44) u108 108),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3716⟩⟩,⟨⟨⟨Z87,(R Z4155 u102 102),Z87,Z87⟩,⟨Z1102,Z5742,Z1102,Z1102⟩,⟨Z1856,Z6696,Z1856,Z1856⟩,⟨(R (R u56 Z2864 56) u64 64),(R (R Z7741 u44 44) u108 108),(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨Z290,Z4432,Z290,Z290⟩,⟨Z1307,Z6146,Z1307,Z1307⟩,⟨Z2182,(R (R Z7088 u44 44) u108 108),Z2182,Z2182⟩,Z3211⟩,⟨⟨Z541,(R (R Z5072 u15 15) u79 79),Z541,Z541⟩,⟨(R u124 Z1455 124),(R (R Z6376 u44 44) u108 108),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u45 Z2394 45),(R Z7399 u80 80),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3531⟩,⟨⟨(R Z905 u20 20),(R (R Z5292 u15 15) u79 79),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R Z1628 u64 64),(R (R Z6544 u44 44) u108 108),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u49 Z2589 49),(R (R Z7571 u44 44) u108 108),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4204 u15 15) u79 79),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1144,Z5984,Z1144,Z1144⟩,⟨Z1940,Z6801,Z1940,Z1940⟩,⟨(R u124 Z2975 124),(R (R Z7776 u44 44) u108 108),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R (R u72 Z400 72) u80 80),Z4564,(R (R u72 Z400 72) u80 80),(R (R u72 Z400 72) u80 80)⟩,⟨Z1353,Z6212,Z1353,Z1353⟩,⟨Z2232,(R Z7194 u80 80),Z2232,Z2232⟩,(R u124 Z3309 124)⟩,⟨⟨Z568,(R (R Z5208 u15 15) u79 79),Z568,Z568⟩,⟨(R u93 Z1488 93),Z6428,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R (R Z2483 u80 80) u108 108),(R Z7431 u80 80),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,Z3585⟩,⟨⟨(R Z957 u20 20),(R Z5455 u102 102),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6576 u44 44) u108 108),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u124 (R u84 Z2663 84) 124),Z7638,(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩,Z3849⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3884,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z1024 84),(R Z5558 u102 102),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R u39 Z1782 39),(R (R Z6629 u44 44) u108 108),(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R (R Z2785 u102 102) u126 126),Z7673,(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨(R u84 Z181 84),(R (R Z4251 u15 15) u79 79),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1196,Z6054,Z1196,Z1196⟩,⟨(R u56 (R u39 Z2036 39) 56),Z6858,(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,⟨Z3038,(R (R (R Z7822 u44 44) u64 64) u108 108),Z3038,Z3038⟩⟩,⟨⟨Z476,(R (R Z4924 u15 15) u79 79),Z476,Z476⟩,⟨Z1408,Z6280,Z1408,Z1408⟩,⟨(R u109 Z2320 109),(R (R Z7306 u64 64) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3372⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z5236 u15 15) u79 79),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1508 29),Z6472,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2521 113),(R (R (R Z7471 u44 44) u80 80) u108 108),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3674⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4104,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z1040 84),Z5671,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1828,Z6660,Z1828,Z1828⟩,⟨(R u56 Z2841 56),(R (R Z7714 u44 44) u108 108),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z247,Z4368,Z247,Z247⟩,⟨(R u72 Z1235 72),Z6114,(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨Z2144,(R (R Z6945 u64 64) u80 80),Z2144,Z2144⟩,(R u124 (R Z3101 u108 108) 124)⟩,⟨⟨Z503,(R Z5022 u102 102),Z503,Z503⟩,⟨(R u124 Z1443 124),(R (R (R Z6322 u44 44) u80 80) u108 108),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u62 (R u45 Z2337 45) 62),(R Z7352 u64 64),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,Z3491⟩,⟨⟨Z793,(R (R Z5262 u15 15) u79 79),Z793,Z793⟩,⟨(R u29 Z1568 29),(R (R Z6506 u44 44) u108 108),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2554 113),(R (R Z7524 u44 44) u108 108),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4170,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1114,Z5842,Z1114,Z1114⟩,⟨(R Z1866 u108 108),Z6766,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u113 Z2921 113),(R (R Z7749 u44 44) u108 108),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u72 Z329 72),Z4466,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1319,Z6164,Z1319,Z1319⟩,⟨(R Z2186 u108 108),(R (R Z7138 u44 44) u108 108),(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z548,Z5122,Z548,Z548⟩,⟨(R u124 (R u84 Z1459 84) 124),(R Z6397 u64 64),(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,⟨(R u109 Z2420 109),(R Z7406 u80 80),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3543⟩,⟨⟨(R u84 Z921 84),(R (R Z5302 u15 15) u79 79),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R Z1632 u64 64),Z6552,(R Z1632 u64 64),(R Z1632 u64 64)⟩,⟨(R u113 Z2603 113),(R (R Z7590 u44 44) u108 108),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4210 u15 15) u79 79),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1148,Z5994,Z1148,Z1148⟩,⟨Z1948,(R Z6817 u64 64),Z1948,Z1948⟩,⟨(R u124 Z2988 124),(R (R Z7780 u44 44) u108 108),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R (R u72 Z404 72) u80 80),Z4588,(R (R u72 Z404 72) u80 80),(R (R u72 Z404 72) u80 80)⟩,⟨Z1357,Z6222,Z1357,Z1357⟩,⟨(R Z2238 u108 108),(R Z7198 u80 80),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3319⟩,⟨⟨Z576,(R (R Z5212 u15 15) u79 79),Z576,Z576⟩,⟨(R u93 Z1492 93),Z6436,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R (R Z2487 u80 80) u108 108),(R (R (R Z7437 u44 44) u80 80) u108 108),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,Z3596⟩,⟨⟨(R u84 Z967 84),Z5468,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6586,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2708 113),(R (R Z7645 u44 44) u108 108),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3855⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4054 u15 15) u79 79),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z1028 84),Z5587,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1811,(R (R Z6636 u44 44) u108 108),Z1811,Z1811⟩,⟨(R u56 (R u39 Z2795 39) 56),(R Z7681 u64 64),(R u56 (R u39 Z2795 39) 56),(R u56 (R u39 Z2795 39) 56)⟩⟩,⟨⟨(R u72 Z185 72),Z4318,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1200,(R (R Z6074 u44 44) u108 108),Z1200,Z1200⟩,⟨(R u56 Z2047 56),(R (R Z6866 u44 44) u108 108),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z3051,(R (R (R Z7826 u44 44) u64 64) u108 108),Z3051,Z3051⟩⟩,⟨⟨Z488,(R (R (R Z4928 u15 15) u79 79) u102 102),Z488,Z488⟩,⟨Z1412,(R Z6294 u80 80),Z1412,Z1412⟩,⟨(R u109 Z2324 109),Z7318,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3427⟩,⟨⟨Z682,(R (R Z5241 u15 15) u79 79),Z682,Z682⟩,⟨(R u93 Z1528 93),Z6478,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2525 49),(R Z7475 u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4124 u15 15) u79 79),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u93 Z1070 93),Z5697,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1837,Z6668,Z1837,Z1837⟩,⟨(R u56 Z2847 56),Z7723,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R Z268 u8 8),Z4382,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R u84 (R u72 Z1244 72) 84),Z6126,(R u84 (R u72 Z1244 72) 84),(R u84 (R u72 Z1244 72) 84)⟩,⟨(R Z2157 u44 44),(R (R Z7002 u44 44) u108 108),(R Z2157 u44 44),(R Z2157 u44 44)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z508,(R (R Z5060 u15 15) u79 79),Z508,Z508⟩,⟨(R u84 Z1447 84),(R Z6336 u80 80),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u109 Z2359 109),(R (R Z7379 u44 44) u108 108),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3498⟩,⟨⟨(R Z803 u8 8),(R (R Z5270 u15 15) u79 79),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u93 Z1590 93),Z6518,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2558 113),(R (R Z7546 u44 44) u108 108),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3738⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4194 u15 15) u79 79),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1121,Z5938,Z1121,Z1121⟩,⟨(R Z1870 u108 108),(R Z6784 u80 80),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u113 Z2934 113),(R (R (R Z7753 u44 44) u64 64) u108 108),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u72 Z383 72),(R Z4518 u102 102),(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1327,Z6188,Z1327,Z1327⟩,⟨Z2203,(R (R (R Z7157 u44 44) u64 64) u108 108),Z2203,Z2203⟩,Z3246⟩,⟨⟨(R Z560 u79 79),(R Z5139 u102 102),(R Z560 u79 79),(R Z560 u79 79)⟩,⟨(R u29 Z1473 29),Z6412,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R (R Z2456 u44 44) u64 64),(R Z7418 u80 80),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,Z3566⟩,⟨⟨(R u84 Z925 84),Z5433,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨Z1654,Z6560,Z1654,Z1654⟩,⟨(R u113 Z2613 113),Z7607,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3797⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),(R (R Z4215 u15 15) u79 79),(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨Z1155,Z6008,Z1155,Z1155⟩,⟨(R u39 Z1984 39),(R (R Z6832 u44 44) u108 108),(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R Z3020 u60 60),(R (R Z7797 u44 44) u108 108),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4602 u102 102),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1368,Z6246,Z1368,Z1368⟩,⟨(R u45 Z2297 45),Z7240,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3331⟩,⟨⟨(R Z587 u44 44),(R (R Z5217 u15 15) u79 79),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u93 Z1496 93),(R Z6445 u64 64),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2507 113),(R (R (R Z7446 u44 44) u80 80) u108 108),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3618⟩,⟨⟨(R u84 Z972 84),Z5488,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1735,Z6596,Z1735,Z1735⟩,⟨Z2731,Z7655,Z2731,Z2731⟩,Z3868⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26469 ok26469)
