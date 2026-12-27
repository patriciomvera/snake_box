import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s27283 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 10603888670) (lf 90117) (lf 90117)) (node (lf 131403384938639) (lf 9150593965840568942644) (lf 131403384938639) (lf 131403384938639)) (node (lf 48934106488855) (lf 11006509092) (lf 48934106488855) (lf 48934106488855)) (lf 9372063017957162926262)) (node (node (lf 13624254603) (lf 138550679928886) (lf 13624254603) (lf 13624254603)) (node (lf 1107989974220062870) (lf 1144050653250650190) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1810635) (lf 7969885260326791331908) (lf 1810635) (lf 1810635)) (lf 3219847)) (node (node (lf 118209782145159) (lf 810734799982854174) (lf 118209782145159) (lf 118209782145159)) (node (lf 175926223028284) (lf 7969741112153366380552) (lf 175926223028284) (lf 175926223028284)) (lf 958565) (lf 3227975)) (node (node (lf 100616656707719) (lf 9297969755648862617644) (lf 100616656707719) (lf 100616656707719)) (node (lf 118760746303624) (lf 972855590743834638) (lf 118760746303624) (lf 118760746303624)) (lf 139654017663150) (lf 3539327))) (node (node (node (lf 2483101701) (lf 123156577386536) (lf 2483101701) (lf 2483101701)) (node (lf 4362477609) (lf 1135007169977679926) (lf 4362477609) (lf 4362477609)) (node (lf 135804116164807) (lf 1153052357631524902) (lf 135804116164807) (lf 135804116164807)) (lf 1040507)) (node (node (lf 13758734477) (lf 136352864600136) (lf 13758734477) (lf 13758734477)) (node (lf 1548443) (lf 891787497707888648) (lf 1548443) (lf 1548443)) (node (lf 8389369933) (lf 1071986461069115472) (lf 8389369933) (lf 8389369933)) (lf 3244303)) (node (node (lf 1269907) (lf 900806792127774750) (lf 1269907) (lf 1269907)) (node (lf 97926681115941660810297348) (lf 7305793433487435923464) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 7986798631) (lf 3539285)) (node (node (lf 2751766537) (lf 8264952088618760306734) (lf 2751766537) (lf 2751766537)) (node (lf 130305886871693) (lf 1071938082557001748) (lf 130305886871693) (lf 130305886871693)) (lf 16443662547) (lf 13422362691))) (node (node (node (lf 7231862348606289805445) (lf 139649520484396) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11363716799950764785684) (lf 963875879145603136) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 6510288983) (lf 118753162035248) (lf 6510288983) (lf 6510288983)) (lf 9445872513900345000124)) (node (node (lf 1171597) (lf 14362001492) (lf 1171597) (lf 1171597)) (node (lf 4094074925) (lf 140750642962500) (lf 4094074925) (lf 4094074925)) (lf 17114603743) (lf 3326247)) (node (node (lf 303139) (lf 9371954882630858309662) (lf 303139) (lf 303139)) (node (lf 1035945575462789314) (lf 90169349013516) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 15906726091) (lf 3473761)) (node (node (lf 8633859947400709554314) (lf 9371864819434403758126) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 61028197523471) (lf 747680004737122326) (lf 61028197523471) (lf 61028197523471)) (lf 139104664461493) (lf 16913031292))) (node (node (node (lf 11208417415) (lf 112162266251316) (lf 11208417415) (lf 11208417415)) (node (lf 65424633258007) (lf 1144026463994495052) (lf 65424633258007) (lf 65424633258007)) (node (lf 136354006221000) (lf 13288210502) (lf 136354006221000) (lf 136354006221000)) (lf 141304359002361)) (node (node (lf 5704687637) (lf 6715371534432717832222) (lf 5704687637) (lf 5704687637)) (node (lf 8523341879) (lf 666607514862911496) (lf 8523341879) (lf 8523341879)) (lf 17248821465) (lf 3424567)) (node (node (lf 125906229502117) (lf 8265060171711282511912) (lf 125906229502117) (lf 125906229502117)) (node (lf 5436416069) (lf 1153040261258608652) (lf 5436416069) (lf 5436416069)) (lf 130307497500845) (lf 3539321)) (node (node (lf 8707709974640019669132) (lf 8265006135112823734324) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5839167571) (lf 882787995705966614) (lf 5839167571) (lf 5839167571)) (lf 140204444672215) (lf 117660831105102)))) (node (node (node (node (lf 1204357) (lf 138549069316126) (lf 1204357) (lf 1204357)) (node (lf 1071952929991475342) (lf 864791189248278582) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 65426780905495) (lf 8707836070477622345764) (lf 65426780905495) (lf 65426780905495)) (lf 8121147481)) (node (node (lf 7453250302387237781643) (lf 12885540928) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 499755) (lf 1135024762163740756) (lf 499755) (lf 499755)) (node (lf 1827019) (lf 1153040265016705092) (lf 1827019) (lf 1827019)) (lf 3449251)) (node (node (lf 963870385950048390) (lf 9297969747952281223198) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 17248559293) (lf 891787497708060680) (lf 17248559293) (lf 17248559293)) (lf 6778560549) (lf 3391821)) (node (node (lf 6715398561535624495238) (lf 7527136367765052981292) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 15772262603) (lf 1153040261392826382) (lf 15772262603) (lf 15772262603)) (lf 7449976881) (lf 11274838056))) (node (node (node (lf 4630683653) (lf 95669054717996) (lf 4630683653) (lf 4630683653)) (node (lf 12282405043) (lf 9150593966940080570422) (lf 12282405043) (lf 12282405043)) (node (lf 135804116066455) (lf 14496235568) (lf 135804116066455) (lf 135804116066455)) (lf 2056435)) (node (node (lf 43433863536647) (lf 13690896460) (lf 43433863536647) (lf 43433863536647)) (node (lf 2056383) (lf 85222217875478) (lf 2056383) (lf 2056383)) (node (lf 1826911) (lf 140753998102608) (lf 1826911) (lf 1826911)) (lf 3359007)) (node (node (lf 10551960965571011592206) (lf 9298077834343338311710) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1026932878649893058) (lf 891787498379329544) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 16040911015) (lf 3490135)) (node (node (lf 11342758052) (lf 7896026214343152943150) (lf 11342758052) (lf 11342758052)) (node (lf 1062970472097464516) (lf 129752305074196) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 9224480056519836713138) (lf 639043))) (node (node (node (lf 2617368583) (lf 109962840309806) (lf 2617368583) (lf 2617368583)) (node (lf 134702322573461) (lf 918844280381472840) (lf 134702322573461) (lf 134702322573461)) (node (lf 6510288981) (lf 1062968266563715120) (lf 6510288981) (lf 6510288981)) (lf 14093884496544902529118)) (node (node (lf 1204243) (lf 17046683732) (lf 1204243) (lf 1204243)) (node (lf 12953559213) (lf 118755510911056) (lf 12953559213) (lf 12953559213)) (lf 1843297) (lf 3359023)) (node (node (lf 1400995) (lf 8264916056523206393896) (lf 1400995) (lf 1400995)) (node (lf 1035945575395639430) (lf 76971183046668) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 15772246187) (lf 3195235)) (node (node (lf 59926672416781) (lf 1144009971320078382) (lf 59926672416781) (lf 59926672416781)) (node (lf 100949364644899552838074382) (lf 82468741185558) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 1135043461982748852) (lf 107212987547678))) (node (node (node (lf 1122313) (lf 123157382692916) (lf 1122313) (lf 1122313)) (node (lf 11437512784544503578646) (lf 9150548943038434689100) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 761931) (lf 15972810832) (lf 761931) (lf 761931)) (lf 141304358969537)) (node (node (lf 12080816260) (lf 9371702681051725103134) (lf 12080816260) (lf 12080816260)) (node (lf 12953575607) (lf 1153002877594271752) (lf 12953575607) (lf 12953575607)) (lf 1925349) (lf 3375425)) (node (node (lf 8412526040113757855906) (lf 1116985074618368040) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 4899512329) (lf 738668407435853838) (lf 4899512329) (lf 4899512329)) (lf 1067481769849749676) (lf 3391869)) (node (node (lf 26941189349391) (lf 918833285265195060) (lf 26941189349391) (lf 26941189349391)) (node (lf 1089988771729391762) (lf 1107967979624726550) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 136905775308983) (lf 136347495596099)))) (node (node (node (node (lf 1204359) (lf 98967321215016) (lf 1204359) (lf 1204359)) (node (lf 26941189365801) (lf 9371846809433940754486) (lf 26941189365801) (lf 26941189365801)) (node (lf 103367511432038939215052822) (lf 91264834207782) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 136905775554777)) (node (node (lf 1207006482449645572) (lf 136352327729216) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 516139) (lf 1144050653250650196) (lf 516139) (lf 516139)) (node (lf 1663131) (lf 8781623065464292442182) (lf 1663131) (lf 1663131)) (lf 3178761)) (node (node (lf 5972877321) (lf 819741999237611550) (lf 5972877321) (lf 5972877321)) (node (lf 614467) (lf 140746615554056) (lf 614467) (lf 614467)) (lf 16443547845) (lf 3457359)) (node (node (lf 8486322024707295297670) (lf 8265060173910305767468) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1679437) (lf 675621313334919188) (lf 1679437) (lf 1679437)) (lf 893009) (lf 13087653934))) (node (node (node (lf 11074084997) (lf 109962706092076) (lf 11074084997) (lf 11074084997)) (node (lf 16308953267) (lf 7896125303430559924288) (lf 16308953267) (lf 16308953267)) (node (lf 9076770979996205891734) (lf 16509747248) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 14020088513050675347516)) (node (node (lf 10671480971) (lf 138552156323916) (lf 10671480971) (lf 10671480971)) (node (lf 1400987) (lf 129752774836272) (lf 1400987) (lf 1400987)) (node (lf 6510338079) (lf 1153056759033544792) (lf 6510338079) (lf 6510338079)) (lf 3490079)) (node (node (lf 10671546511) (lf 1144001175227056158) (lf 10671546511) (lf 10671546511)) (node (lf 1026932878448541828) (lf 140746615816200) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 1108016365720617126) (lf 3440987)) (node (node (lf 1400875) (lf 900815588623450158) (lf 1400875) (lf 1400875)) (node (lf 8707854107422429315212) (lf 891794095449096212) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 66528305913909) (lf 14362001475))) (node (node (node (lf 4765048839) (lf 117659421818926) (lf 4765048839) (lf 4765048839)) (node (lf 846776247694688404) (lf 1117002666804412488) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 8120967257) (lf 140751984590896) (lf 8120967257) (lf 8120967257)) (lf 141304358953199)) (node (node (lf 12013723795) (lf 139652339056726) (lf 12013723795) (lf 12013723795)) (node (lf 16980091053) (lf 17181139024) (lf 16980091053) (lf 16980091053)) (lf 1585320401457348688) (lf 3522863)) (node (node (lf 29140078338053) (lf 7084360464600666636328) (lf 29140078338053) (lf 29140078338053)) (node (lf 4899528773) (lf 129751768203276) (lf 4899528773) (lf 4899528773)) (lf 8389500973) (lf 3408241)) (node (node (lf 130303739125925) (lf 9371954891426951331886) (lf 130303739125925) (lf 130303739125925)) (node (lf 5436465225) (lf 1107967979624464406) (lf 5436465225) (lf 5436465225)) (lf 66528440279095) (lf 1135014320024813612))) (node (node (node (lf 110512261111943) (lf 105565330604086) (lf 110512261111943) (lf 110512261111943)) (node (lf 135801968418983) (lf 136347495596110) (lf 135801968418983) (lf 135801968418983)) (node (lf 1007711) (lf 135254426697816) (lf 1007711) (lf 1007711)) (lf 141304224555201)) (node (node (lf 5838921751) (lf 7527055295275178770462) (lf 5838921751) (lf 5838921751)) (node (lf 12819292319) (lf 1153003977105915912) (lf 12819292319) (lf 12819292319)) (lf 1990887) (lf 3506497)) (node (node (lf 1368103) (lf 9298167911833444024360) (lf 1368103) (lf 1368103)) (node (lf 119310502125765) (lf 9529851918) (lf 119310502125765) (lf 119310502125765)) (lf 8523735119) (lf 3506557)) (node (node (lf 25841409253391) (lf 1008905279020580916) (lf 25841409253391) (lf 25841409253391)) (node (lf 64327135043605) (lf 747687701318516772) (lf 64327135043605) (lf 64327135043605)) (lf 140204310323415) (lf 94568603549726)))) (node (node (node (node (lf 1597587) (lf 112161460944936) (lf 1597587) (lf 1597587)) (node (lf 3288719401) (lf 100061195911222) (lf 3288719401) (lf 3288719401)) (node (lf 135804653084887) (lf 118758396592166) (lf 135804653084887) (lf 135804653084887)) (lf 136905708437720)) (node (node (lf 11610988683) (lf 13422411848) (lf 11610988683) (lf 11610988683)) (node (lf 94905178124558540946620442) (lf 9372062999808240975958) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6510321741) (lf 1071975465952673872) (lf 6510321741) (lf 6510321741)) (lf 3195149)) (node (node (lf 153937533648904) (lf 9297978755151535980574) (lf 153937533648904) (lf 153937533648904)) (node (lf 1663171) (lf 118756383326216) (lf 1663171) (lf 1663171)) (lf 1892455) (lf 3375445)) (node (node (lf 26940786663433) (lf 1135001672419491884) (lf 26940786663433) (lf 26940786663433)) (node (lf 100344237589254090412032012) (lf 9932505108) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 1657385143260282928) (lf 13087719478))) (node (node (node (lf 13221601413) (lf 117659287601196) (lf 13221601413) (lf 13221601413)) (node (lf 29140480991253) (lf 105558754050112) (lf 29140480991253) (lf 29140480991253)) (node (lf 53332287348821) (lf 972886377069330480) (lf 53332287348821) (lf 53332287348821)) (lf 141304224719085)) (node (node (lf 11745353871) (lf 15033172046) (lf 11745353871) (lf 11745353871)) (node (lf 1548349) (lf 2097275) (lf 1548349) (lf 1548349)) (lf 8523604047) (lf 3162407)) (node (node (lf 1581215) (lf 8265105202209998159902) (lf 1581215) (lf 1581215)) (node (lf 98531217785703672605851654) (lf 1153055654153191432) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 598057) (lf 3318163)) (node (node (lf 15772000427) (lf 918829987132964910) (lf 15772000427) (lf 15772000427)) (node (lf 44535523106831) (lf 9002983966861419020308) (lf 44535523106831) (lf 44535523106831)) (lf 139104664576181) (lf 15033983072))) (node (node (node (lf 13355786375) (lf 139649654702126) (lf 13355786375) (lf 13355786375)) (node (lf 9002857884217955877012) (lf 112155823816780) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 136903762043081) (lf 108864805060676) (lf 136903762043081) (lf 136903762043081)) (lf 9445881521099734106302)) (node (node (lf 3556941843) (lf 138555109113976) (lf 3556941843) (lf 3556941843)) (node (lf 4362592287) (lf 140751985139800) (lf 4362592287) (lf 4362592287)) (lf 17248821471) (lf 3424565)) (node (node (lf 125905692598437) (lf 7896071247040891846696) (lf 125905692598437) (lf 125905692598437)) (node (lf 5973286983) (lf 972854491232206860) (lf 5973286983) (lf 5973286983)) (lf 139104127639725) (lf 3342711)) (node (node (lf 846771849111306380) (lf 819754093462863924) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 6510223437) (lf 118757322850326) (lf 6510223437) (lf 6510223437)) (lf 140204444672243) (lf 109956800512067))) (node (node (node (lf 900812293645844612) (lf 12214501430) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 855784546461073558) (lf 1117010363385823310) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 679963) (lf 17181818990) (lf 679963) (lf 679963)) (lf 1157564758855778496)) (node (node (lf 118209782145171) (lf 9150368773764572102686) (lf 118209782145171) (lf 118209782145171)) (node (lf 17114325151) (lf 1153011673687425032) (lf 17114325151) (lf 17114325151)) (lf 1990851) (lf 3227973)) (node (node (lf 88859811120685952352403462) (lf 7084360466799689891884) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 118760746303684) (lf 9530114062) (lf 118760746303684) (lf 118760746303684)) (lf 140203773485231) (lf 3408255)) (node (node (lf 96218744414351) (lf 1008905279020630068) (lf 96218744414351) (lf 96218744414351)) (node (lf 102762974708232082422267924) (lf 11006246948) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 9372063017957968363734) (lf 105563719991326))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 117658348077086) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 131404458745999) (lf 9371954894725486215220) (lf 131404458745999) (lf 131404458745999)) (node (lf 65426915254295) (lf 129753378816036) (lf 65426915254295) (lf 65426915254295)) (lf 9372058511608756486326)) (node (node (lf 11476787339) (lf 139650191573046) (lf 11476787339) (lf 11476787339)) (node (lf 9076653868811560468630) (lf 1144052852273938510) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2056413) (lf 1153030369411907652) (lf 2056413) (lf 2056413)) (lf 3293443)) (node (node (lf 819742003734659206) (lf 7896017198347805163550) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1441187619047702576) (lf 1153012773199069192) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 827461) (lf 3293511)) (node (node (lf 127005875314855) (lf 7527091331768779194412) (lf 127005875314855) (lf 127005875314855)) (node (lf 118760746287240) (lf 140747018469390) (lf 118760746287240) (lf 118760746287240)) (lf 139654017630382) (lf 10603749406))) (node (node (node (lf 1409392645) (lf 136350717116456) (lf 1409392645) (lf 1409392645)) (node (lf 11215908654132681343016) (lf 1144014369366638646) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 118211661586583) (lf 13153894448) (lf 118211661586583) (lf 118211661586583)) (lf 1007723)) (node (node (lf 918828891447050372) (lf 138551887888456) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1564851) (lf 85221278613512) (lf 1564851) (lf 1564851)) (node (lf 15101305037) (lf 140753326932048) (lf 15101305037) (lf 15101305037)) (lf 3375385)) (node (node (lf 1269899) (lf 9371846796239801221150) (lf 1269899) (lf 1269899)) (node (lf 125907840344261) (lf 882780299124572168) (lf 125907840344261) (lf 125907840344261)) (lf 6912794663) (lf 3359063)) (node (node (lf 3288670217) (lf 7084369475098456277038) (lf 3288670217) (lf 3288670217)) (node (lf 130306960629957) (lf 1107966880112836628) (lf 130306960629957) (lf 130306960629957)) (lf 16443662515) (lf 13423370312))) (node (node (node (lf 1543577607) (lf 98967723868206) (lf 1543577607) (lf 1543577607)) (node (lf 11363716799950764670996) (lf 1116998268757901376) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 8120901719) (lf 129749620490288) (lf 8120901719) (lf 8120901719)) (lf 9445872513899808129212)) (node (node (lf 1171593) (lf 15033172052) (lf 1171593) (lf 1171593)) (node (lf 8389107765) (lf 972886377069330459) (lf 8389107765) (lf 8389107765)) (lf 17114587351) (lf 3375405)) (node (node (lf 319523) (lf 9298275992726942973982) (lf 319523) (lf 319523)) (node (lf 963880284776317062) (lf 7305649320498383061004) (lf 963880284776317062) (lf 963880284776317062)) (lf 15906726059) (lf 3490145)) (node (node (lf 1417261) (lf 963865983540903982) (lf 1417261) (lf 1417261)) (node (lf 100949364644900102929465414) (lf 747680006884605974) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 1135043461982863588) (lf 17046683715))) (node (node (node (lf 13355901063) (lf 12080234548) (lf 13355901063) (lf 13355901063)) (node (lf 65424633159703) (lf 963882476215369804) (lf 65424633159703) (lf 65424633159703)) (node (lf 136354476007624) (lf 118760544075846) (lf 136354476007624) (lf 136354476007624)) (lf 141304359002337)) (node (node (lf 98966046916740) (lf 756691604051656734) (lf 98966046916740) (lf 98966046916740)) (node (lf 4228243487) (lf 81372987424776) (lf 4228243487) (lf 4228243487)) (lf 1153045214564942040) (lf 3359035)) (node (node (lf 125905692565637) (lf 1144006672785195048) (lf 125905692565637) (lf 125905692565637)) (node (lf 44535120437257) (lf 666610815545278478) (lf 44535120437257) (lf 44535120437257)) (lf 139104127393965) (lf 3187075)) (node (node (lf 1062952877763625100) (lf 9150449850652492824628) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 16309215443) (lf 891795194960723990) (lf 16309215443) (lf 16309215443)) (lf 140204444672183) (lf 139646433083459)))) (node (node (node (node (lf 1335429) (lf 139648580960286) (lf 1335429) (lf 1335429)) (node (lf 1071961176664260750) (lf 7896071254737473241142) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 103367511432038939215151174) (lf 1153040262869221412) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 8121131097)) (node (node (lf 1155085) (lf 12885590080) (lf 1155085) (lf 1155085)) (node (lf 499739) (lf 1144031961552699476) (lf 499739) (lf 499739)) (node (lf 1826971) (lf 972886377069412422) (lf 1826971) (lf 1826971)) (lf 3482023)) (node (node (lf 963870386419851398) (lf 7084369466302363254814) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 140750441922748) (lf 74772159791112) (lf 140750441922748) (lf 140750441922748)) (lf 16443613413) (lf 3457357)) (node (node (lf 8486322024707362447522) (lf 864785691690139692) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 13758980235) (lf 1153052356020912142) (lf 13758980235) (lf 13758980235)) (lf 909393) (lf 11543273516))) (node (node (node (lf 4630814725) (lf 98967589650476) (lf 4630814725) (lf 4630814725)) (node (lf 12148170899) (lf 9371954895824997842998) (lf 12148170899) (lf 12148170899)) (node (lf 9076798002144061571270) (lf 15838576688) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 2056427)) (node (node (lf 43433863667727) (lf 117661435084876) (lf 43433863667727) (lf 43433863667727)) (node (lf 1466539) (lf 1269808) (lf 1466539) (lf 1466539)) (node (lf 6510338135) (lf 8781713147352444665944) (lf 6510338135) (lf 6510338135)) (lf 3408159)) (node (node (lf 10551960982613777399830) (lf 9371864810638310735902) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 918844288368394372) (lf 7969885227341442498568) (lf 918844288368394372) (lf 918844288368394372)) (lf 16577781959) (lf 3539287)) (node (node (lf 92919873962120) (lf 8264961095818015064110) (lf 92919873962120) (lf 92919873962120)) (node (lf 990904631520952460) (lf 17181081620) (lf 990904631520952460) (lf 990904631520952460)) (lf 2007157) (lf 1597518))) (node (node (node (lf 4764852231) (lf 112161863598126) (lf 4764852231) (lf 4764852231)) (node (lf 103915996881045) (lf 963880277192065096) (lf 103915996881045) (lf 103915996881045)) (node (lf 5973385289) (lf 1071975465952673840) (lf 5973385289) (lf 5973385289)) (lf 14093884496544902529086)) (node (node (lf 10134659219) (lf 123159664394326) (lf 10134659219) (lf 10134659219)) (node (lf 16980123837) (lf 138003205521488) (lf 16980123837) (lf 16980123837)) (lf 12986944728738600517712) (lf 3408175)) (node (node (lf 1466531) (lf 7084333443002902364200) (lf 1466531) (lf 1466531)) (node (lf 1646665) (lf 972854491231944716) (lf 1646665) (lf 1646665)) (lf 9224444023324234301610) (lf 3178857)) (node (node (lf 59926403915789) (lf 1135002771931168814) (lf 59926403915789) (lf 59926403915789)) (node (lf 44535523156041) (lf 972859988790083606) (lf 44535523156041) (lf 44535523156041)) (lf 2023543) (lf 1144021518340046878))) (node (node (node (lf 9740205152082650513412) (lf 136351522422836) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 11437512780695877238806) (lf 9298167931624653324364) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1007709) (lf 16509747280) (lf 1007709) (lf 1007709)) (lf 141304358772929)) (node (node (lf 1237015) (lf 6641602572536254922782) (lf 1237015) (lf 1237015)) (node (lf 12953575599) (lf 675614714117668872) (lf 12953575599) (lf 12953575599)) (lf 1990885) (lf 3408193)) (node (node (lf 8412490009117514285188) (lf 1144006672785244200) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 5973352521) (lf 747675606690611214) (lf 5973352521) (lf 5973352521)) (lf 1135037413930401964) (lf 3416479)) (node (node (lf 26941189316623) (lf 7896125296833490157620) (lf 26941189316623) (lf 26941189316623)) (node (lf 64327135158341) (lf 140747555340310) (lf 64327135158341) (lf 64327135158341)) (lf 140204310421719) (lf 136352529055828)))) (node (node (node (node (lf 1597575) (lf 100066832859176) (lf 1597575) (lf 1597575)) (node (lf 35737416622125) (lf 918834384776822838) (lf 35737416622125) (lf 35737416622125)) (node (lf 119311441748167) (lf 972868784883105830) (lf 119311441748167) (lf 119311441748167)) (lf 141303956299993)) (node (node (lf 9887797121270128132100) (lf 138551351017536) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 516123) (lf 1144052852273938516) (lf 516123) (lf 516123)) (node (lf 9224371956932425629850) (lf 1153040265150922822) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3211529)) (node (node (lf 5972860937) (lf 7896026205547059920926) (lf 5972860937) (lf 5972860937)) (node (lf 680003) (lf 107761266884616) (lf 680003) (lf 680003)) (lf 16443547813) (lf 3539279)) (node (node (lf 1384489) (lf 9150503889449974857772) (lf 1384489) (lf 1384489)) (node (lf 44535388872717) (lf 8781325800401094754324) (lf 44535388872717) (lf 44535388872717)) (lf 892977) (lf 12080144436))) (node (node (node (lf 13221568645) (lf 112161729380396) (lf 13221568645) (lf 13221568645)) (node (lf 16308920467) (lf 9150503900445091135552) (lf 16308920467) (lf 16308920467)) (node (lf 9076798002144061472918) (lf 2097200) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 14020088513050675216444)) (node (node (lf 11745222795) (lf 139651667968076) (lf 11745222795) (lf 11745222795)) (node (lf 2056363) (lf 1269840) (lf 2056363) (lf 2056363)) (node (lf 6376054863) (lf 1153052362329145452) (lf 6376054863) (lf 6376054863)) (lf 3522847)) (node (node (lf 12819095703) (lf 1116979577060229150) (lf 12819095703) (lf 12819095703)) (node (lf 1630279) (lf 8781623031379431981064) (lf 1630279) (lf 1630279)) (lf 991333) (lf 3473755)) (node (node (lf 3154485291) (lf 9150485876150976970798) (lf 3154485291) (lf 3154485291)) (node (lf 1062970472097415308) (lf 972858889278717972) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 68727329169461) (lf 14362894422))) (node (node (node (lf 9597689991) (lf 123156980039726) (lf 9597689991) (lf 9597689991)) (node (lf 1098981675319574692) (lf 1144024264971288648) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 8120901705) (lf 1071986461069115440) (lf 8120901705) (lf 8120901705)) (lf 141304358887647)) (node (node (lf 14161207443) (lf 136354475212896) (lf 14161207443) (lf 14161207443)) (node (lf 1564735) (lf 17180876880) (lf 1564735) (lf 1564735)) (lf 1585320401457315920) (lf 3211569)) (node (node (lf 88255274378863047984037892) (lf 7084369471799921393704) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 40136939708425) (lf 17181016076) (lf 40136939708425) (lf 40136939708425)) (lf 7315497005) (lf 3457393)) (node (node (lf 103915460010125) (lf 9372062977818008420398) (lf 103915460010125) (lf 103915460010125)) (node (lf 6510223439) (lf 140747555078166) (lf 6510223439) (lf 6510223439)) (lf 66528440148023) (lf 864790088797028387))) (node (node (node (lf 11342520453) (lf 109963377180726) (lf 11342520453) (lf 11342520453)) (node (lf 105015642742935) (lf 138546787287118) (lf 105015642742935) (lf 105015642742935)) (node (lf 778267) (lf 17181638744) (lf 778267) (lf 778267)) (lf 1157564759124410592)) (node (node (lf 47832447049751) (lf 783713201815928862) (lf 47832447049751) (lf 47832447049751)) (node (lf 17114325175) (lf 738665108900970504) (lf 17114325175) (lf 17114325175)) (lf 1892547) (lf 3522881)) (node (node (lf 30239724216359) (lf 7527055302971760164908) (lf 30239724216359) (lf 30239724216359)) (node (lf 110514274869385) (lf 972855590743572494) (lf 110514274869385) (lf 110514274869385)) (lf 8523735087) (lf 3539325)) (node (node (lf 61026049777679) (lf 1116991671688085556) (lf 61026049777679) (lf 61026049777679)) (node (lf 102762974726248130400632900) (lf 91270471270436) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 140204310323383) (lf 95668115193886)))) (node (node (node (node (lf 7158066364012550996100) (lf 11274928168) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 4362477615) (lf 1135007169977630774) (lf 4362477615) (lf 4362477615)) (node (lf 135804250415303) (lf 17181229094) (lf 135804250415303) (lf 135804250415303)) (lf 140754200477912)) (node (node (lf 13758472331) (lf 13422461000) (lf 13758472331) (lf 13758472331)) (node (lf 1564861) (lf 9372063005305799114848) (lf 1564861) (lf 1564861)) (node (lf 8389402717) (lf 1098997064119550032) (lf 8389402717) (lf 8389402717)) (lf 3244301)) (node (node (lf 153937533632520) (lf 9371765731446508404766) (lf 153937533632520) (lf 153937533632520)) (node (lf 1728707) (lf 129751499767816) (lf 1728707) (lf 1728707)) (lf 843847) (lf 3391829)) (node (node (lf 3288670247) (lf 9150593961442522431532) (lf 3288670247) (lf 3288670247)) (node (lf 100344827939109294114947084) (lf 891794094777827348) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 1990771) (lf 12885426211))) (node (node (node (lf 11074183301) (lf 123156845821996) (lf 11074183301) (lf 11074183301)) (node (lf 64324987412517) (lf 963875879145553984) (lf 64324987412517) (lf 64324987412517)) (node (lf 66526426882133) (lf 1062958370958917680) (lf 66526426882133) (lf 66526426882133)) (lf 141304224653533)) (node (node (lf 96217938911371) (lf 16643981390) (lf 96217938911371) (lf 96217938911371)) (node (lf 4362575925) (lf 2097403) (lf 4362575925) (lf 4362575925)) (lf 6375989279) (lf 3211559)) (node (node (lf 1843359) (lf 9150548917749667250206) (lf 1843359) (lf 1843359)) (node (lf 98531217821732469624815622) (lf 1153056753664835592) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 13282196221107966115880) (lf 3375457)) (node (node (lf 11745452171) (lf 8265060175009817395246) (lf 11745452171) (lf 11745452171)) (node (lf 61028331806735) (lf 1153040261795479572) (lf 61028331806735) (lf 61028331806735)) (lf 139104933028069) (lf 16643981379))) (node (node (node (lf 10134610055) (lf 100067638165556) (lf 10134610055) (lf 10134610055)) (node (lf 1098981675319459988) (lf 963882476215320652) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 136904298930377) (lf 13153992772) (lf 136904298930377) (lf 136904298930377)) (lf 9445881521099733975230)) (node (node (lf 5704425491) (lf 139654620758136) (lf 5704425491) (lf 5704425491)) (node (lf 8523358271) (lf 140751984877656) (lf 8523358271) (lf 8523358271)) (lf 141302345474265) (lf 3522869)) (node (node (lf 99517145063557) (lf 8265006128515753967656) (lf 99517145063557) (lf 99517145063557)) (node (lf 48933166964745) (lf 1062926485121794060) (lf 48933166964745) (lf 48933166964745)) (lf 130307900154029) (lf 3424633)) (node (node (lf 1062952877763674276) (lf 8264961099116549947444) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 6510223433) (lf 129752439291926) (lf 6510223433) (lf 6510223433)) (lf 136905775538391) (lf 112163272900684))) (node (node (node (lf 1006739467) (lf 117659958689846) (lf 1006739467) (lf 1006739467)) (node (lf 1107989974220161190) (lf 1135024762163740750) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 104576584825608356753915930) (lf 135256305746036) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 1157563659344150720)) (node (node (lf 100615985488007) (lf 9371729702649489375262) (lf 100615985488007) (lf 100615985488007)) (node (lf 1581121) (lf 747672308155727880) (lf 1581121) (lf 1581121)) (lf 8929278100447367282850) (lf 3342661)) (node (node (lf 100617059377319) (lf 810742496161595436) (lf 100617059377319) (lf 100617059377319)) (node (lf 972888033719779464) (lf 130851414065166) (lf 972888033719779464) (lf 972888033719779464)) (lf 140203773452463) (lf 3441023)) (node (node (lf 131403384971431) (lf 1135006070466052148) (lf 131403384971431) (lf 131403384971431)) (node (lf 102762974726248130400518164) (lf 891802890870849572) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 9372063017957968363702) (lf 109961766567966))))) (node (node (node (node (node (lf 1106053) (lf 123155906297886) (lf 1106053) (lf 1106053)) (node (lf 855780147877691534) (lf 9372080995515052818484) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 65426781003847) (lf 17181212708) (lf 65426781003847) (lf 65426781003847)) (lf 2039929)) (node (node (lf 13624270987) (lf 109964048269376) (lf 13624270987) (lf 13624270987)) (node (lf 516157) (lf 1008923970718318676) (lf 516157) (lf 516157)) (node (lf 1810587) (lf 972885277557784644) (lf 1810587) (lf 1810587)) (lf 3350935)) (node (node (lf 963857191810515078) (lf 8264952079822667284510) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 175926223028272) (lf 9127198728) (lf 175926223028272) (lf 175926223028272)) (lf 827429) (lf 3342663)) (node (node (lf 100617059360903) (lf 819749695416352812) (lf 100617059360903) (lf 100617059360903)) (node (lf 1663051) (lf 8707836058382994440206) (lf 1663051) (lf 1663051)) (lf 909421) (lf 13087522846))) (node (node (node (lf 2483134469) (lf 138549740404776) (lf 2483134469) (lf 2483134469)) (node (lf 1466419) (lf 8265105215404137693238) (lf 1466419) (lf 1466419)) (node (lf 135804653068487) (lf 13288128560) (lf 135804653068487) (lf 135804653068487)) (lf 2072827)) (node (node (lf 1171471) (lf 139651399532616) (lf 1171471) (lf 1171471)) (node (lf 1564843) (lf 972852292208517128) (lf 1564843) (lf 1564843)) (node (lf 16980386013) (lf 140753461166160) (lf 16980386013) (lf 16980386013)) (lf 3424537)) (node (node (lf 1302559) (lf 918821190637289502) (lf 1302559) (lf 1302559)) (node (lf 112713432342661) (lf 7969876220142187741192) (lf 112713432342661) (lf 112713432342661)) (lf 16577847527) (lf 3408215)) (node (node (lf 92919941079177) (lf 7527091332868290822190) (lf 92919941079177) (lf 92919941079177)) (node (lf 121509793800333) (lf 9932767252) (lf 121509793800333) (lf 121509793800333)) (lf 16577880275) (lf 13690830915))) (node (node (node (lf 2617319431) (lf 100067235512366) (lf 2617319431) (lf 2617319431)) (node (lf 99517816152213) (lf 1135012667535818816) (lf 99517816152213) (lf 99517816152213)) (node (lf 53332287332425) (lf 130849266335792) (lf 53332287332425) (lf 53332287332425)) (lf 9335178535360133824700)) (node (node (lf 1155209) (lf 16643981396) (lf 1155209) (lf 1155209)) (node (lf 8389107757) (lf 140750776918086) (lf 8389107757) (lf 8389107757)) (lf 14967038111) (lf 3391789)) (node (node (lf 1351843) (lf 9372062969021915398174) (lf 1351843) (lf 1351843)) (node (lf 1035937878814244998) (lf 7969732107153134878732) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 16040943819) (lf 3514795)) (node (node (lf 26941055082509) (lf 1008901980485697582) (lf 26941055082509) (lf 26941055082509)) (node (lf 100948774286038799349235726) (lf 10066722838) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 1135043461982863540) (lf 17047249022))) (node (node (node (lf 13356032135) (lf 12080283700) (lf 13356032135) (lf 13356032135)) (node (lf 11437260579116744491030) (lf 1117004865827668044) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 778333) (lf 14496235600) (lf 778333) (lf 778333)) (lf 141304359002305)) (node (node (lf 10000416900) (lf 756691604454309918) (lf 10000416900) (lf 10000416900)) (node (lf 8523341871) (lf 7231790284410349322248) (lf 8523341871) (lf 8523341871)) (lf 106994141370981130044981282) (lf 3391803)) (node (node (lf 125906229436549) (lf 963862685006069800) (lf 125906229436549) (lf 125906229436549)) (node (lf 5973286981) (lf 675618012652552206) (lf 5973286981) (lf 5973286981)) (lf 1135037413930598604) (lf 3219847)) (node (node (lf 1433647) (lf 9298023803242437673012) (lf 1433647) (lf 1433647)) (node (lf 14430134419) (lf 972859988790345750) (lf 14430134419) (lf 14430134419)) (lf 136905775440087) (lf 117653516222531)))) (node (node (node (node (lf 1597573) (lf 94569274638376) (lf 1597573) (lf 1597573)) (node (lf 1071961176664227982) (lf 9150449851752004452406) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 103366625961301253300994070) (lf 11140464678) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 1693419988264583256)) (node (node (lf 42334217674763) (lf 117660629778496) (lf 42334217674763) (lf 42334217674763)) (node (lf 1007677) (lf 1117015860944044116) (lf 1007677) (lf 1007677)) (node (lf 1728715) (lf 1107994367903793222) (lf 1728715) (lf 1728715)) (lf 3547567)) (node (node (lf 1543675913) (lf 7379517371482252951582) (lf 1543675913) (lf 1543675913)) (node (lf 565315) (lf 972852292208689160) (lf 565315) (lf 565315)) (lf 15906676933) (lf 3490125)) (node (node (lf 8486285992611741450374) (lf 8265006130714777223212) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15772246155) (lf 675621311187435540) (lf 15772246155) (lf 15772246155)) (lf 909361) (lf 13087637548))) (node (node (node (lf 9463472261) (lf 100067101294636) (lf 9463472261) (lf 9463472261)) (node (lf 16308936883) (lf 9372080996614564446262) (lf 16308936883) (lf 16308936883)) (node (lf 8191327264458147414166) (lf 15972810800) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 2072701)) (node (node (lf 9961448981879698046982) (lf 123158993305676) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1466523) (lf 2056240) (lf 1466523) (lf 1466523)) (node (lf 6510338127) (lf 1153051261475323992) (lf 6510338127) (lf 6510338127)) (lf 3440927)) (node (node (lf 10551960982613777399822) (lf 963857187447881758) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8412634141899923931268) (lf 1153030365385375752) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 16577781927) (lf 3359067)) (node (node (lf 11342758024) (lf 8265006131814288850990) (lf 11342758024) (lf 11342758024)) (node (lf 1062962225558880396) (lf 7305793440084505690132) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 68727597867093) (lf 688195))) (node (node (node (lf 2617434119) (lf 11677581358) (lf 2617434119) (lf 2617434119)) (node (lf 134702859460773) (lf 1144024264971239496) (lf 134702859460773) (lf 134702859460773)) (node (lf 8120901717) (lf 1098997064119550000) (lf 8120901717) (lf 8120901717)) (lf 14093884496544902398014)) (node (node (lf 12013707411) (lf 136353804124246) (lf 12013707411) (lf 12013707411)) (node (lf 12685058221) (lf 129752774836304) (lf 12685058221) (lf 12685058221)) (lf 12986944728738600517712) (lf 3457327)) (node (node (lf 1351717) (lf 7895990182247599030312) (lf 1351717) (lf 1351717)) (node (lf 44535120453701) (lf 140746883989516) (lf 44535120453701) (lf 44535120453701)) (lf 1941613) (lf 3359083)) (node (node (lf 90671650296583557193433100) (lf 9150548926545760272430) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 53331750412365) (lf 1062931982679670806) (lf 53331750412365) (lf 53331750412365)) (lf 69827109511255) (lf 878307491996762156))) (node (node (node (lf 11342520455) (lf 138550545711156) (lf 11342520455) (lf 11342520455)) (node (lf 11437512784544503480342) (lf 9298276018015710412876) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 761883) (lf 2097232) (lf 761883) (lf 761883)) (lf 141304224751841)) (node (node (lf 3691241495) (lf 6715389548831227346974) (lf 3691241495) (lf 3691241495)) (node (lf 17114341567) (lf 82472499068936) (lf 17114341567) (lf 17114341567)) (lf 1876163) (lf 3440961)) (node (node (lf 8412526037914533249156) (lf 8265105207707556298792) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5436416009) (lf 7969741115451901263886) (lf 5436416009) (lf 5436416009)) (lf 1135037413527748780) (lf 3441021)) (node (node (lf 61026184060967) (lf 9371864822732938641460) (lf 61026184060967) (lf 61026184060967)) (node (lf 46734814781461) (lf 8781623039076013375510) (lf 46734814781461) (lf 46734814781461)) (lf 140204310421687) (lf 138551552344148)))) (node (node (node (node (lf 1204363) (lf 105564391079976) (lf 1204363) (lf 1204363)) (node (lf 3288719405) (lf 7896125297933001785398) (lf 3288719405) (lf 3288719405)) (node (lf 119311441748119) (lf 140748628820006) (lf 119311441748119) (lf 119311441748119)) (lf 141303956283609)) (node (node (lf 1207006484530044938) (lf 139650862661696) (lf 1207006484530044938) (lf 1207006484530044938)) (node (lf 1007679) (lf 9150593984532266614870) (lf 1007679) (lf 1007679)) (node (lf 1810525) (lf 1153052359779008582) (lf 1810525) (lf 1810525)) (lf 3326217)) (node (node (lf 1261056275651919880) (lf 8264961087021922041886) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 1614019) (lf 108860778528776) (lf 1614019) (lf 1614019)) (lf 15369543845) (lf 3178833)) (node (node (lf 22542605918217) (lf 9298077842039919706156) (lf 22542605918217) (lf 22542605918217)) (node (lf 59928551661581) (lf 1153003977911222292) (lf 59928551661581) (lf 59928551661581)) (lf 7315529777) (lf 13087703092))) (node (node (node (lf 10000375941) (lf 11543363628) (lf 10000375941) (lf 10000375941)) (node (lf 8929043885775664726162) (lf 9298077853035035983936) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 9076798001593970114710) (lf 891820483057057840) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 14020088513050138345532)) (node (node (lf 10671480967) (lf 688206) (lf 10671480967) (lf 10671480967)) (node (lf 2056347) (lf 2056272) (lf 2056347) (lf 2056347)) (lf 8523604055) (lf 3227941)) (node (node (lf 14966579351) (lf 1134993975838146590) (lf 14966579351) (lf 14966579351)) (node (lf 47834058006599) (lf 1153040260990173192) (lf 47834058006599) (lf 47834058006599)) (lf 991305) (lf 3490139)) (node (node (lf 11745468587) (lf 9371846805035894243374) (lf 11745468587) (lf 11745468587)) (node (lf 44535523139655) (lf 1071938082557263892) (lf 44535523139655) (lf 44535523139655)) (lf 139104933028083) (lf 15033172003))) (node (node (node (lf 10134560903) (lf 136351119769646) (lf 10134560903) (lf 10134560903)) (node (lf 1098981675319574676) (lf 9150593976835685220424) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 123709622509769) (lf 140753326932016) (lf 123709622509769) (lf 123709622509769)) (lf 140204310388959)) (node (node (lf 7748434236364146507923) (lf 138553498501216) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362592311) (lf 17181925456) (lf 4362592311) (lf 4362592311)) (lf 1585320401323098192) (lf 3375413)) (node (node (lf 99517413531813) (lf 819747496795750440) (lf 99517413531813) (lf 99517413531813)) (node (lf 48933703852103) (lf 891789697402585100) (lf 48933703852103) (lf 48933703852103)) (lf 68726792233005) (lf 3482023)) (node (node (lf 130304812884133) (lf 9372080992216517935150) (lf 130304812884133) (lf 130304812884133)) (node (lf 53331750395977) (lf 107762206408726) (lf 53331750395977) (lf 53331750395977)) (lf 69826975031351) (lf 918841539252813888))) (node (node (node (lf 13490004101) (lf 112162400469046) (lf 13490004101) (lf 13490004101)) (node (lf 135802505322663) (lf 139646433132622) (lf 135802505322663) (lf 135802505322663)) (node (lf 680011) (lf 130857722298476) (lf 680011) (lf 680011)) (lf 1157564759124410560)) (node (node (lf 100615985488019) (lf 783713202218582046) (lf 100615985488019) (lf 100615985488019)) (node (lf 12819226783) (lf 90169080578056) (lf 12819226783) (lf 12819226783)) (lf 1990891) (lf 3547567)) (node (node (lf 88859811084653856798556166) (lf 8264925065921484406828) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 119310502125705) (lf 1107963581577953294) (lf 119310502125705) (lf 119310502125705)) (lf 7449731119) (lf 3359103)) (node (node (lf 91277957943850287122169894) (lf 1135006070466002996) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 102762089264516544363790356) (lf 7969741127546529169444) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 140204310192311) (lf 98966650126366)))) (node (node (node (node (lf 1089541) (lf 11274977320) (lf 1089541) (lf 1089541)) (node (lf 3288703017) (lf 1144014369366589494) (lf 3288703017) (lf 3288703017)) (node (lf 119311441649815) (lf 140748629082150) (lf 119311441649815) (lf 119311441649815)) (lf 140754200461528)) (node (node (lf 11610988677) (lf 117661166649416) (lf 11610988677) (lf 11610988677)) (node (lf 1548467) (lf 10402988040) (lf 1548467) (lf 1548467)) (node (lf 6241820749) (lf 1108004263508508752) (lf 6241820749) (lf 6241820749)) (lf 3162383)) (node (node (lf 253979) (lf 864777995511398430) (lf 253979) (lf 253979)) (node (lf 1613893) (lf 130851011411976) (lf 1613893) (lf 1613893)) (lf 843815) (lf 3424597)) (node (node (lf 2751782921) (lf 9298167914032467279916) (lf 2751782921) (lf 2751782921)) (node (lf 130305886871749) (lf 81369229557780) (lf 130305886871749) (lf 130305886871749)) (lf 7986913395) (lf 12885450816))) (node (node (node (lf 13221666949) (lf 136350985551916) (lf 13221666949) (lf 13221666949)) (node (lf 11363464594523139899412) (lf 1116998268757852224) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 5973401685) (lf 1107994367903711280) (lf 5973401685) (lf 5973401685)) (lf 9445872513900345131228)) (node (node (lf 96217938911367) (lf 16912449614) (lf 96217938911367) (lf 96217938911367)) (node (lf 4362575917) (lf 891820483057057819) (lf 4362575917) (lf 4362575917)) (lf 8523603999) (lf 3227943)) (node (node (lf 1843393) (lf 9371909846634584522782) (lf 1843393) (lf 1843393)) (node (lf 127008023060679) (lf 82472767504396) (lf 127008023060679) (lf 127008023060679)) (lf 109412288176133265261412394) (lf 3408225)) (node (node (lf 15772016811) (lf 9150503890549486485550) (lf 15772016811) (lf 15772016811)) (node (lf 43435743043599) (lf 6125057705276382412822) (lf 43435743043599) (lf 43435743043599)) (lf 139104933028021) (lf 16644595832))) (node (node (node (lf 11208351879) (lf 105565196386356) (lf 11208351879) (lf 11208351879)) (node (lf 1499191) (lf 1117004865827618892) (lf 1499191) (lf 1499191)) (node (lf 123159866687688) (lf 118760409858116) (lf 123159866687688) (lf 123159866687688)) (lf 9445881521099197104318)) (node (node (lf 3556941829) (lf 139654889193596) (lf 3556941829) (lf 3556941829)) (node (lf 4228309039) (lf 140754334449752) (lf 4228309039) (lf 4228309039)) (lf 15101305049) (lf 3359031)) (node (node (lf 125906229469349) (lf 9150449844055423057960) (lf 125906229469349) (lf 125906229469349)) (node (lf 4899528713) (lf 140746884251660) (lf 4899528713) (lf 4899528713)) (lf 139104127590605) (lf 3449251)) (node (node (lf 1062944631225090188) (lf 864790089736650804) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12396644407632502292552) (lf 17181098006) (lf 12396644407632502292552) (lf 12396644407632502292552)) (lf 136905775538359) (lf 1135019269370642508))) (node (node (node (lf 9597722763) (lf 123157516910646) (lf 9597722763) (lf 9597722763)) (node (lf 1107989974220161174) (lf 1144031961552699470) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1827037) (lf 17181884534) (lf 1827037) (lf 1827037)) (lf 3162371)) (node (node (lf 118208171532423) (lf 7084360459103108497438) (lf 118208171532423) (lf 118208171532423)) (node (lf 1441187619047702576) (lf 91268592222216) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 1876069) (lf 3162439)) (node (node (lf 96218610196615) (lf 7896017206044386557996) (lf 96218610196615) (lf 96218610196615)) (node (lf 110514207752328) (lf 17181032462) (lf 110514207752328) (lf 110514207752328)) (lf 139654017663206) (lf 3473791)) (node (node (lf 105015105872015) (lf 8265105214304626065460) (lf 105015105872015) (lf 105015105872015)) (node (lf 1761367) (lf 972867685371478052) (lf 1761367) (lf 1761367)) (lf 9372063017957968232630) (lf 112160789856286))))) (node (node (node (node (node (lf 1138821) (lf 136350046027806) (lf 1138821) (lf 1138821)) (node (lf 1071961176664260774) (lf 7527136373262611120182) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 47834326425623) (lf 8707755005684329529380) (lf 47834326425623) (lf 47834326425623)) (lf 8121147509)) (node (node (lf 13624500363) (lf 112163071557696) (lf 13624500363) (lf 13624500363)) (node (lf 499763) (lf 1117010363385823316) (lf 499763) (lf 499763)) (node (lf 1827027) (lf 140750642348100) (lf 1827027) (lf 1827027)) (lf 3416479)) (node (node (lf 963870386419851410) (lf 9150395795362336374814) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 175926223011888) (lf 882780298319101960) (lf 175926223011888) (lf 175926223011888)) (lf 7852564549) (lf 3375437)) (node (node (lf 127005875364007) (lf 9297978762848117375020) (lf 127005875364007) (lf 127005875364007)) (node (lf 5302231115) (lf 8781623034677966864398) (lf 5302231115) (lf 5302231115)) (lf 7449976913) (lf 11275624488))) (node (node (node (lf 4630618117) (lf 139649252048936) (lf 4630618117) (lf 4630618117)) (node (lf 3691421747) (lf 9371909859828724056118) (lf 3691421747) (lf 3691421747)) (node (lf 122609976533143) (lf 655408) (lf 122609976533143) (lf 122609976533143)) (lf 2089211)) (node (node (lf 43433863536651) (lf 13690847308) (lf 43433863536651) (lf 43433863536651)) (node (lf 1564827) (lf 140747891441684) (lf 1564827) (lf 1564827)) (node (lf 16980353229) (lf 140753863868496) (lf 16980353229) (lf 16980353229)) (lf 3522841)) (node (node (lf 10551816850382935736334) (lf 7896125284738862252062) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 125907840311429) (lf 1153029265873731592) (lf 125907840311429) (lf 125907840311429)) (lf 16040911047) (lf 3424599)) (node (node (lf 92919873962120) (lf 819750795330633774) (lf 92919873962120) (lf 92919873962120)) (node (lf 130305886822541) (lf 118757188632596) (lf 130305886822541) (lf 130305886822541)) (lf 16577880243) (lf 13691805772))) (node (node (node (lf 4764803079) (lf 105564793733166) (lf 4764803079) (lf 4764803079)) (node (lf 134702322573477) (lf 9150548936441364922432) (lf 134702322573477) (lf 134702322573477)) (node (lf 66526963769429) (lf 17180524592) (lf 66526963769429) (lf 66526963769429)) (lf 2089087)) (node (node (lf 9530605704) (lf 16912449620) (lf 9530605704) (lf 9530605704)) (node (lf 12953559221) (lf 118753162035227) (lf 12953559221) (lf 12953559221)) (lf 17114587295) (lf 3457325)) (node (node (lf 1368227) (lf 7895981175048344272936) (lf 1368227) (lf 1368227)) (node (lf 8486466154191170060422) (lf 891789696731316236) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 16040943787) (lf 3539297)) (node (node (lf 59926672416805) (lf 1116988373153202222) (lf 59926672416805) (lf 59926672416805)) (node (lf 100949364644900102929465358) (lf 891795194289455126) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 1117027414004498612) (lf 878296495940796446))) (node (node (node (lf 7305658333200028598407) (lf 117659824472116) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11437512784544503578662) (lf 1135019264605585484) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 761939) (lf 15838576720) (lf 761939) (lf 761939)) (lf 141304358969569)) (node (node (lf 12080816274) (lf 8264898036627138740254) (lf 12080816274) (lf 12080816274)) (node (lf 8523341855) (lf 666607517010395144) (lf 8523341855) (lf 8523341855)) (lf 1892581) (lf 3350935)) (node (node (lf 6641602578041397330052) (lf 1008898681950863400) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 48933166948361) (lf 675618014800035854) (lf 48933166948361) (lf 48933166948361)) (lf 1135037413930598572) (lf 3375485)) (node (node (lf 26941189349415) (lf 9298059832039456702516) (lf 26941189349415) (lf 26941189349415)) (node (lf 16309182611) (lf 1071939182068891670) (lf 16309182611) (lf 16309182611)) (lf 136905775440055) (lf 117660831105108)))) (node (node (node (node (lf 1138823) (lf 95668786282536) (lf 1138823) (lf 1138823)) (node (lf 8781505959233624260750) (lf 900819986267308086) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 103367511432038939215151126) (lf 891803990382477350) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 141303956300021)) (node (node (lf 42334217674757) (lf 123158187999296) (lf 42334217674757) (lf 42334217674757)) (node (lf 516147) (lf 1135043453861691476) (lf 516147) (lf 516147)) (node (lf 2056395) (lf 140750776565830) (lf 2056395) (lf 2056395)) (lf 3383707)) (node (node (lf 5972877333) (lf 819741998834958366) (lf 5972877333) (lf 5972877333)) (node (lf 581699) (lf 1071931485487235080) (lf 581699) (lf 581699)) (lf 15906676901) (lf 3359055)) (node (node (lf 8486322021408760414342) (lf 918828887218683948) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1053954476615417994) (lf 82473304375316) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 7449747505) (lf 11677491246))) (node (node (node (lf 10000343173) (lf 105564659515436) (lf 10000343173) (lf 10000343173)) (node (lf 12282388627) (lf 918839882334961728) (lf 12282388627) (lf 12282388627)) (node (lf 9076798002144061571222) (lf 16375513136) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 14020088513050675347548)) (node (node (lf 9961593105863866925062) (lf 136353133035596) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 2056371) (lf 118755510911024) (lf 2056371) (lf 2056371)) (node (lf 8523620447) (lf 1153052360986968152) (lf 8523620447) (lf 8523620447)) (lf 3473695)) (node (node (lf 86441664369572064459407374) (lf 1116979577060179998) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1026930679425286276) (lf 972852292208951304) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 15503777959) (lf 3391835)) (node (node (lf 11342741640) (lf 900815588220796974) (lf 11342741640) (lf 11342741640)) (node (lf 1062970472097464460) (lf 882786896194338836) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 68727597867061) (lf 1597524))) (node (node (node (lf 4764917767) (lf 11677630510) (lf 4764917767) (lf 4764917767)) (node (lf 134702322458773) (lf 963880277192114248) (lf 134702322458773) (lf 134702322458773)) (node (lf 6510288969) (lf 1108004263508508720) (lf 6510288969) (lf 6510288969)) (lf 14093884496544365527102)) (node (node (lf 14161191059) (lf 138552827412566) (lf 14161191059) (lf 14161191059)) (node (lf 16980091061) (lf 17180524571) (lf 16980091061) (lf 16980091061)) (lf 1585320401457348696) (lf 3506479)) (node (node (lf 29140078370853) (lf 8264925063722461151272) (lf 29140078370853) (lf 29140078370853)) (node (lf 48933166964805) (lf 9395896332) (lf 48933166964805) (lf 48933166964805)) (lf 8389501005) (lf 3375473)) (node (node (lf 90673421238059478307651620) (lf 9371909855430677545006) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 5436465229) (lf 1071939182068629526) (lf 5436465229) (lf 5436465229)) (lf 69827109511223) (lf 918841537910636588))) (node (node (node (lf 13490004103) (lf 139650057355316) (lf 13490004103) (lf 13490004103)) (node (lf 100617327796375) (lf 117653516222542) (lf 100617327796375) (lf 100617327796375)) (node (lf 778323) (lf 134154915053656) (lf 778323) (lf 778323)) (lf 141304224751809)) (node (node (lf 5838725143) (lf 7895981169550786134046) (lf 5838725143) (lf 5838725143)) (node (lf 12819292335) (lf 675614716265152520) (lf 12819292335) (lf 12819292335)) (lf 1925351) (lf 3473729)) (node (node (lf 8412526040113556504708) (lf 9150593959243499175976) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5973286921) (lf 1153012773601722382) (lf 5973286921) (lf 5973286921)) (lf 1957999) (lf 3473789)) (node (node (lf 61026184060943) (lf 963869282075787316) (lf 61026184060943) (lf 61026184060943)) (node (lf 51132995510293) (lf 1153040261929697302) (lf 51132995510293) (lf 51132995510293)) (lf 135805995245751) (lf 92369580261406)))) (node (node (node (node (lf 1597579) (lf 109962437656616) (lf 1597579) (lf 1597579)) (node (lf 35737416622121) (lf 9371864823832450269238) (lf 35737416622121) (lf 35737416622121)) (node (lf 122610110881991) (lf 11140726822) (lf 122610110881991) (lf 122610110881991)) (lf 140754200477940)) (node (node (lf 1207006484530044932) (lf 112163608428616) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 417835) (lf 9371954913417183887446) (lf 417835) (lf 417835)) (node (lf 6510321749) (lf 1062968266563715152) (lf 6510321749) (lf 6510321749)) (lf 3178765)) (node (node (lf 153937533648916) (lf 9150404802561591132190) (lf 153937533648916) (lf 153937533648916)) (node (lf 1630403) (lf 9127460872) (lf 1630403) (lf 1630403)) (lf 1099008066820014244) (lf 3211601)) (node (node (lf 2751782949) (lf 963864884029276204) (lf 2751782949) (lf 2751782949)) (node (lf 100344827939109294114947140) (lf 738671705970737172) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 663601) (lf 12214362166))) (node (node (node (lf 11074117765) (lf 11543412780) (lf 11074117765) (lf 11074117765)) (node (lf 1482805) (lf 9371864829330008408128) (lf 1482805) (lf 1482805)) (node (lf 1777753) (lf 140750642249776) (lf 1777753) (lf 1777753)) (lf 114852565098911132447113276)) (node (node (lf 11745222791) (lf 14362001486) (lf 11745222791) (lf 11745222791)) (node (lf 9224227824150015983770) (lf 15838961772) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 6376054815) (lf 3326245)) (node (node (lf 8191210140077751713934) (lf 1144001175227105310) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 98530627489893313900199942) (lf 1153052355618258952) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 991273) (lf 3539291)) (node (node (lf 11611234443) (lf 918829986730311726) (lf 11611234443) (lf 11611234443)) (node (lf 61028331806791) (lf 140747421122580) (lf 61028331806791) (lf 61028331806791)) (lf 136905641320629) (lf 15033172035))) (node (node (node (lf 11208302727) (lf 138550143057966) (lf 11208302727) (lf 11208302727)) (node (lf 1098977826827436180) (lf 9372062992111659581512) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 136904298930391) (lf 140753461166128) (lf 136904298930391) (lf 136904298930391)) (lf 9445881521099734106334)) (node (node (lf 1220629) (lf 139653010145376) (lf 1220629) (lf 1220629)) (node (lf 4362592303) (lf 1062968267570511960) (lf 4362592303) (lf 4362592303)) (lf 15101321433) (lf 3391797)) (node (node (lf 95119098552453) (lf 9371765736944066543656) (lf 95119098552453) (lf 95119098552453)) (node (lf 5436416071) (lf 8707754992490189996044) (lf 5436416071) (lf 5436416071)) (lf 139104127639757) (lf 3252619)) (node (node (lf 130303739076749) (lf 7379517383576880857140) (lf 130303739076749) (lf 130303739076749)) (node (lf 5436448841) (lf 10066984982) (lf 5436448841) (lf 5436448841)) (lf 113038991888536552793096246) (lf 105558753960000))) (node (node (node (lf 13490266249) (lf 12214452278) (lf 13490266249) (lf 13490266249)) (node (lf 135801968320663) (lf 1008923970718318670) (lf 135801968320663) (lf 135801968320663)) (node (lf 1007699) (lf 17181802604) (lf 1007699) (lf 1007699)) (lf 1157564759124213952)) (node (node (lf 118208171532435) (lf 8264925058224903012382) (lf 118208171532435) (lf 118208171532435)) (node (lf 17114325167) (lf 7969732104954111623176) (lf 17114325167) (lf 17114325167)) (lf 1925315) (lf 3195205)) (node (node (lf 88859811120682653817520134) (lf 6715425585324827770924) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 119310502109321) (lf 140747018207246) (lf 119310502109321) (lf 119310502109321)) (lf 69826438094895) (lf 3383707)) (node (node (lf 91277957943850287122169870) (lf 1144013269854961716) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 102762974726248130400632852) (lf 1153012775078117412) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 135805189939383) (lf 100066161770526)))) (node (node (node (node (lf 1409359877) (lf 117659019165736) (lf 1409359877) (lf 1409359877)) (node (lf 4362477613) (lf 963870381587464246) (lf 4362477613) (lf 4362477613)) (node (lf 135804250415255) (lf 8781623047872106397734) (lf 135804250415255) (lf 135804250415255)) (lf 1024123)) (node (node (lf 13758472325) (lf 123158724870216) (lf 13758472325) (lf 13758472325)) (node (lf 1548459) (lf 882780298318929928) (lf 1548459) (lf 1548459)) (node (lf 8389369941) (lf 140751984590928) (lf 8389369941) (lf 8389369941)) (lf 3211535)) (node (node (lf 1302683) (lf 7896071241543333707806) (lf 1302683) (lf 1302683)) (node (lf 97926681079912863791333380) (lf 17180983304) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 7986798663) (lf 3490133)) (node (node (lf 3288670245) (lf 7527082325669036064814) (lf 3288670245) (lf 3288670245)) (node (lf 112713566560397) (lf 972858889278455828) (lf 112713566560397) (lf 112713566560397)) (lf 16577896691) (lf 13087801408))) (node (node (node (lf 13221798021) (lf 138550008840236) (lf 13221798021) (lf 13221798021)) (node (lf 11363716799950764785700) (lf 1135012667535769664) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 66526963769431) (lf 140750776483888) (lf 66526963769431) (lf 66526963769431)) (lf 9445872513900345131196)) (node (node (lf 783713206178758790) (lf 17046683726) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 8389140541) (lf 972885277557686299) (lf 8389140541) (lf 8389140541)) (lf 15101321431) (lf 3309863)) (node (node (lf 15033958558) (lf 9150593953745941037086) (lf 15033958558) (lf 15033958558)) (node (lf 118210990497927) (lf 675616915288408076) (lf 118210990497927) (lf 118210990497927)) (lf 16040960235) (lf 3440993)) (node (node (lf 15771984011) (lf 9298077843139431333934) (lf 15771984011) (lf 15771984011)) (node (lf 52232104501263) (lf 738672805482364950) (lf 52232104501263) (lf 52232104501263)) (lf 136905641205941) (lf 16912449603))) (node (node (node (lf 13355835527) (lf 109963242962996) (lf 13355835527) (lf 13355835527)) (node (lf 65424633258023) (lf 1135019264605536332) (lf 65424633258023) (lf 65424633258023)) (node (lf 136354476007638) (lf 17181474884) (lf 136354476007638) (lf 136354476007638)) (lf 9408965512754617893054)) (node (node (lf 5704425477) (lf 6420223629252828135454) (lf 5704425477) (lf 5704425477)) (node (lf 4228309023) (lf 6051198663690790535176) (lf 4228309023) (lf 4228309023)) (lf 17248821469) (lf 3408183)) (node (node (lf 99517413499013) (lf 8265042157312772997160) (lf 99517413499013) (lf 99517413499013)) (node (lf 48933703852101) (lf 8707836057283482812428) (lf 48933703852101) (lf 48933703852101)) (lf 139104127590573) (lf 3506553)) (node (node (lf 1062952877763674252) (lf 864790090139303988) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1728595) (lf 7305793441184017317910) (lf 1728595) (lf 1728595)) (lf 140204444672231) (lf 117653516173379))) (node (node (node (lf 11476770955) (lf 136351656640566) (lf 11476770955) (lf 11476770955)) (node (lf 1107986125593821334) (lf 1144037459110920270) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1810643) (lf 891820483728162884) (lf 1810643) (lf 1810643)) (lf 3195139)) (node (node (lf 118209782210711) (lf 810734799580200990) (lf 118209782210711) (lf 118209782210711)) (node (lf 1441187619047702576) (lf 747672310303211528) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 893029) (lf 3211591)) (node (node (lf 127005338443943) (lf 9150395803058917769260) (lf 127005338443943) (lf 127005338443943)) (node (lf 972888033719779464) (lf 7969885230639977381902) (lf 972888033719779464) (lf 972888033719779464)) (lf 131407344877742) (lf 3506559)) (node (node (lf 131404458746023) (lf 9298122882434240004148) (lf 131404458746023) (lf 131404458746023)) (node (lf 65426915254343) (lf 140748494602276) (lf 65426915254343) (lf 65426915254343)) (lf 9150697582724241866934) (lf 10603839518))))))
set_option maxRecDepth 524288 in
private def p27283 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x129c67841e385560a9413d41778a3a050c29d817683bb077414f81e29bab0dcc69f4dcd80660dcc03c4ce580b234fa393c5271a7d1bde29f85648d830bbc67246bb81a2042235cc6e70d810fbe0178d7887db0e2c1d743398a4a3732190c4c31aa10c7e014830f0d761b043b286e70dee1c1418f832106760ce41f783ed09660e1c23d8727081d14ee35c853a9a67051c13b8d329b4714ac6d14dd38e7a1c6e3b5871a9ba3168424980d307d1373e18683209b9b19442fc419180c2051c13b81909b6b142c6da47278e4e1d743984dcb80be34a26e4c53f0ca215f26e3c03d1af134960328d24884310942104d59895e356234ec7630d39371601780789b8704c408246e38eee1b8c14c4d1b89ea15fa3a4c1471a35175e2eb87490d8137062f48430865f0c541974dbf98f602bc35087009b7b13a42bf4dbb891a12242154db9853e08126d4cda90e051d661d2839f0925108621084928b47176427d42758b460ada138c27104ea0ada3a4c6e70eb113963b2874909c9063e0a3818e9b6f14fc2bf4db58b3e18e42e14db38ca216026d8c1bd056d36be0a1852302ed36b601a8d78997700140098cba9b57001400880e48dff347437f4da98e721afa6d3c4890751360e2b384f50b8534b62fd857909f510ce18b83731b0510c6218848708651d5e0328d2c809b098c026451f8a3e102419d428180aa01e213fc27f05460a02026c14300991af60a181eb02ea02b435e86a18eae1a826d2c009000a040a1a2c0050209013628e804d02ed0d0618b834084b7017c1a2425784b60a7412b4d1b80ca346a6d1c41b0681353e6a789e5058a25e26a7c2bf05760af44c0410b890611f4179865a820f042c00881068b93178c6a745c5828a00dc0b3456d8b9213ac2e2456b8ada13a42b54da189460eca363c7550d8d367e0d981f69b3b14540b74d9b85de09e2300c0cb020917f62fe84f10c01366662185851889064629681909b2f0bac6954d95862a128c1984d9384d21dec370c75d0dc136462e68a2a9b1f05240db801a98f70c3c19c460b98f6182c6384d8d84520ada3a5c03d01c91c560a3852909f51056069841507d11ae635c874a82a7054c38a4d8b836a08126c4c3f31b0f1db438ec75d0e391d4630f87509b0b0c541bb8d8380660cba3b4c2d705fd1a1e3b486870e7a133a3adc2d706011a26344875a9b030afc3184d7f893618ba37ec30d063d054e3b186fc828305040a946318c3e18c26bec61f058618c22d0c6290b4135ee186850306c20c7a35ac69b0d6916862d084929af3032c0724399870e12641cc4d77898e0be432e4d699ad2133a6bac627098617d432d4d73823a0b7c076812a9ae3047417180ab0259352616b8d489adf18842e686489adb0b142aa86349ad713446b4c3031acf1d0c3a286f08c87189c17684c10cd6196c29282cb094a190c29f80e89ac713046b14d658942153c3a84d638c4e19ac6b0c2ed0cb9357e2078d5d9a2a1ab2340c4a70c8503a631286410c86167c28584fa81cf039c00480e88cff000c340867e8693018c1a44d5b8c4e176432d84870b513566268864f1aaf331439d4d558e7e1a963ae86a486930c5c214852b0691354e61486091861354617b865e9a9f0bcc32c4d4d84620ada6a5c22904f5352615f83029a8f032c084465f8c4e197a6a2c50d07460cc26a1c1b503b1350628a803f06591ade06682b68d0b1a1435b4089824602221a1c317068534fe18b83449a6b149c29782069a5b0c5c69a46a99a5a1aa269ec56f041534ee1e28cd38d161aba347c68f0d5118be30f862e8e23334c3884d398a7e15f269bc627032214a4296865e9a6b14bc1a24d338a5a063a698c147032134be06881029a5b1ddc39d4d2b836a082a694c3170691349e68b84d09a4b0c5c29783489a47051c29781908d371d5c34d470f8eee1c3a36dc4a307551a3634686da9a4312941678d1f8c4a190a68ec7650ded346e297818e9a331cec391c7770e451a2e34587108d8b1dac362468f8d1e1cec2684d17999e1cf2394c7450e51345634487269a27129c1d84d11859233d232cc6270cb1343e2d782c30c65343629f85668e9f1d3c2cc4d0b8db21d743b64d098a4a340c2fd4d078a4a15f2682c1b5040d340e27884f50af9340627384e90af91dd629285fa8e9f1dd43bb874e921b0b9c4864cff8b321d4e345875299fb188425c85710c9133ee143826899f30a0c155820e99ef05240a582b699eb06d40ef4cbf8c4215c465f4cf38716124a678c62505a2158c3224cef85aa3362676ccdd060133ae0aa82cd03b11b5e3b586d699d30c6418d849299cf0f842074ce584523382671c2bf114533860da82cd056d337e30f85af05fe18c466ecccf0dd5336e3478723081d336611382689977144419746b98ec61ae22c1ccbb060916062c084ef0b05335e37482fe99ab0bfc379c68d0de51b4634686d099a71d543be46cd8eaa1b32364c7770d913346065801a8ea3166431a8751199f1dac3b44cc98c423322666c6e919971ddc3544cc9897604742b882e70c9e04b4663c77f0d631d143584cc58eee1dd2661c29d04f5330616681da997f0b6c25c864f197b0c0c65dc7750eee1ba2497c4ad096224ba183c3d3095a1342182c307050a0c1265cc11d09620b6409544d587120ea2269c4d508ca134a65bc2d5060932d61e983d914b9) (q (ReplayFast.packedGroup 6 0x18dc6c38ece9da315041c74ecf87c210f41fb4eb385ce3aca731c29f053605f47314ecd85ee3b2e2f0820d8986196a104c20d054a082239bc4991c9e1cda764c3e10e593b1e0bd827e9d3705ec72bc1e3040d38f63268e3d1cad1d3e1e7874e8edf173474d46d985ee1972363c5af058a1544318876d0ede1b643638eaa831714b40c54ec589361cca761c3e501a93b061658d1e9d7f06cc05581f69d2b3a543b64ebd8ae63aee17384bd0c9d3ae6287816a9d6f02ac368c1f70da20f1a711c4a10c69169e2d38e229d6b183471e864c9d67331c0974d3d814a34f2367c6cf03ed3ac614382649d5f01840c441698a1e05a2756c5e30cb51b7e14c86df04c91b3e35886ce9d5708740a781cf052e08fa754c5730c953a9e14f829b053a05ec103865104f53a96113823e9d4705a4289850f0c8938ce2578e329d43111c1fb4e9f89421cda74ec28f04810e6e1c3839a9d370f8421d840e9d3319b474bc5bd0c811d3e16d857109721d3a74ac71d07ed3a4e0c28d9a9cbf12d472f4e9185b61932730c4b91cc13a3e16185b30c653a36394840e8ebf1c7c3af4e83813a3a0a745c1b505ee082a744c4bb05ce3982743c15504a13a162b9864e9d07026400d4e8182aa069a73fc22904a939f624483ae9cf706d405f4e798a1a0cba71ac4bd1c6938be24f860d1c5e18ca73bc54f05ff0bfc73accdd0c6939ce2b8874e9ce312341d74e6f85a219b425286409cdb1b9c1cb426782e2099a685c2c31a1618ca735c6e10d5939a6294818a9ccf33143274e65830a398e05b82048ec31bcc3b04e618ae2193a72fc5cd0c9939760ec850f02d9396e0aa8e590c72076a72cc15504a5395e2d8860c9cab05cc1334e53870e0f1a728c05d0035393e3b8871f0995393605081de8e9f1d3c3274e4b99a60f1a6ebc5251bad1c4638883c29c9316842e34e478aee193a685cd0b048115266678732810f077c0438549071d391623783f29c870964720c2ab03b538fe24f85ad0c6538f6344877a9c771c741f94e398baa193271bc0f104d138d61708e338b9e1932718c0b904151b4636887129c5f1a243b647298e521dfa373c6e70ee138b61c784929c5703ac2e5827c9c5305ec1024e2780c60d0a712c03102d5334602d8cd082eb148c0ba4e23819a08d2698c05d1a61370e02d8dc29c43130432d4e1f80be1c9a283c3f10a0d37c602e8df09a3713c468d4e1d807a0cba70dc03702d5105e28a84169c33145401f8df49c2f0634360818e9c2b00ec289824f02d9384e1b8832e9c2314441984e05884e34a2282c5051c09383e28a803f06611cbe27a84e90b8d105e01f832e8827105c20984928e170e6c385872e8a13142437e4d638a12358a706c3890a95382e114827c9c131bec34a806a9c0f14bc0c64e05804a07140a04e038a2605b2700c47d085d37fe01880789bfb0b3467a4dfb81420eb26fcc05700f137de06283ae9beb063c0c6816d0d8205aa6f9c51502d9120628a816a876700c40b343ad875a12041d94d31840214a46984df184021d726f7c2f104f937b62da84fa9bd7049409f4de985d20c2a6f3c4cf0cfa1cf26f2c52d0319378e0de84fa9bc316fc1984ddf89de159203fc54700fe07023b1c5250ec537760928ddb899204fa6ecc2f3056d375e68186029ba3129431e4db580aa18026d4c5271a510ce62cf860f0671292e25183a88eef009c3bb45078a0e373a507ca4b01e2283a6cec1eb02e92fce5f9819b17f135ee10f8cbe9adf01641a14d6d898e04da6b2c38b011133e61778cf88d071a0c35f4d6387261bf269bcc010b2e2fe2696cccb0255147602481eb0a3a05d2687cda91b39330e661830a8eef0e4c6bd476b8c3a167c30d47658a1a0cb23b1cd030bf11d76294818c8eab14bc1a3474d99d237423a2c5251a591af602486bc8e87187c6b24739828e34da28fc30f0a3d1cde30f8d6c8c87190c6b14735896a35ba1ccc3cd0731049e08e8126825b047409646378c3e18da097c11d025d04ae08e812a825304740944179828605e219dc30f067505d60a181748c971884325464d8c421932324c6210c911cce30f8d0e8c67187c3194337861e0cda31ac61f0c69193e310864e8deb183c6da46b38dea1aca353c6f50d4d1b963a286e48e3f1d143a1470d8e8a1c7a373c7450e191a5637386948d071ce434147038e721c0a385c7550e151b663ae86d88cfb1dac33e42998ed60a62384c76b0e1114f63bb853c8e5b1ddc39646dd8eee1b7234cc7650d31000e3b180028a7b1d3429e447b8e6e11ea398c73108f51cbe399847a8e5b1cb423d46e58e6a11ea33ec72f08f50a663728298800719f400146838d06000a6c1c6390a16360a6d7c4f50acd36760288dae84b70c5c12d4d77828a367220ac31b08291a0631286809ae312ec6b84d618c4e35826a2c3151a89035609080d48b5318a42d441c18292070232bc6270cad196e313865a8cbb189c32e418d828e06320c5c14703150e3e18c838e82df05140b7416d828a05b20b4c14502d105ae0a2816a8313051c0c4432b862a0caa198c3150661152e315854a8c831894320463f8c4a18fa31ec6250c790d1e18b8346846b052c11a43e986360fa20b3c14502cd04de08f81368c8b1894322432d862a0cb2194c315065134ce0308d329aeb0bcc6ba4d418c4e35da691c0651a4533c618a8d408a77) (ReplayFast.packedGroup 6 0x16ac129502187c6176c2db8f9a9f8f0f843254af985ce12f47e38eba9557067c57c4a9d95562a7280fc35116514036173900ca03b08a413c4ae9821e2ba280dc2ab03b13fbe7f78b02a03305cc60d501787d2124a80ac4b705ce368c0798fc6a02715d453f4245848a0ada808c2290bc609ea807cfeb00aa0422806c1b5040a3414052856f1ffe3c72805c187040d402602b8de4a00f082c1028529200b015c0c75003989616146245001805e095a7ffccc71d751a8e36e86a29f1f0bdc7c74ffd8bc63d1a7fdc4b51c713fe617a8ce099cf10f46734ff78bd23fd607f827c9fe703b41344ff1897a35ca7f7c19715f13f7e1148fbf0d8218a47ef4fed85aa0c0239cc4c705f21ce27f5c22b019609427f4c2bf0c653f9e2fa865e9fcb05c41044fe38b9619327f0c2bd10753aa62e78ea89fbf08a436082ef0c563be20f0c2cd03c209427eec15503b93e3e2bd85791f1d042e33085e3021619027edc5bf02ba095a7eccce901d13f5e0a682529fab0bdc2bd82070a5a3dca698c63904a91ce639c8d311ee53f4e31c82569c8f12e47234fd182f609ea7e7cf6b0f013f363ab84309f971d242184fc98c9a3f1e663812a9f8b1934715812a8297052c7c84d3d9d7634f478e4e7d88fa39f27e1c2a304a13f0631581b9056d3efe16681610b7e094a12fc25f03e93ef62d582569f7715440d981ce9f7316ac6b14fb782aa06a205ec1210456338205dc0bd01753ed620f845e9c5f16b42268e2e9f67214c0b988209f6301840c64a8d887a2a327d7c5c304a93eb625d8d729f570aac1034fa98b5618327d3c2d91e2e3d427d2c53f03b53e8e16682ab048a076239cc1910e7201746b64dbd89ce36f2698cd310e72018409b4fa181e2045a7cfc17318190ac6155829f0562378a7cec2ab053e094a05dc0bb0035245651280ef12293e6e11685a89f33094c12a8f97807605aa4c8c55113213e5611685b71ab53e4e25088ac864317841904f918456006a7c7c2cd19c233dc11684fa8d9f35c417186ce9edf17cc7b74f89840e3e2410541c187120e2c0e04f8d80720e0a6f1ccf71bc60ada4d5c2d713553e2e075817104d53e2602e818e93570b544d54f87845a0ada7c2c4eb09ce17fa7c1cf171ae53e0666682fc9eff0e0c1bc80591a513df602b81889ef70a5c0fa4f79810607027bbcf47159a35027bac15f03b93dce26382f90cbd3dc62bd84fa9edf17b427d4f6d837238327b5c6f306013da616c812c9ecf15e47064f6585e20ada7b1c1b90a953d263598f449e8703cc25b812a9c47153c7114f3782ba06ba77cc4fb0bba061c13d45e78452358a0f0c2ab03c117762ee85e709f53bce11282549bdf08a46f74ee182aa06ba750c1b503b535663108d589d1f069479b4e85857e3bca72cc4971d4138e61728e849c2712ac7a44637858618da702c3cd1dc1367625b8ef89ac70b3472c4623804a358a024c0491b3914f6311853c8c9b12f43264da385c238e2284c2cf1e8500ae015850882eb01440ba4507893e3a3a014c0290a0d337e2938e04807b00f4709451d83361472637c3171b45147e027851e8c170afc66f46098c16181c3048c6e9e470c5c7914481807e12023aac0650ea935de01f8d769ebf0b9c6658cc51ebd3d867448d57060d3d7e25e864d0256172c075842e9ebb0bdc2bd817f1a093d6e24c83d909a139ce25783d31ce51936173864c9eb305ec6cd4e39896a38e27abc4c105e6196a7aac4a309c53d4e620811117913d3e25784ce997303b465c4d5f87a63d3a325cd5f0255097e662864f0c9611cc12f86e29ea312dc077812a9e9f11042694f4d896218842688d590e7615bc6658d97014a04b2486c2e112193d2e2678d570c993d2621c8ce69c530bbc7144f47898e0be432d4f45870e127423d4f438b7a18fa7a0c2ab053a05540ed4e51840e082c03e8e509c830b340aa8e411cb13cfe15f8e3e9e7b158c34045a38bbe168a6b6c2f91ad909b61ce83a3092509ae136828f04d53cee296818e9e7301546a34f3780ae14b470c491781de03c448b4f298242048c7944f35883617f2799c53f0a4e15f2798c4590c353cbe0028d3e9e5b32ec69f4f2b80b602fa794c145006e006a793c50d00720e9c1984f25874e0df2693cd270c692aae0d18aaa959b14942bf4ab195622b32791c1210246051c032801a9563165c5584f21818a0df20cac19500d53c7e0458efe9e3b12f40964efd80763bf278dc05d017d3c666b88f17999a0c02703c0651c0d38d625e8e35198e35ca78ac5e108552ace5598597155518de07086369e27048409183150066006a788c6610c811ad635a80929e1f199409f4f0d87fa04126e4c5251b9136fe0258dbe8a0b067c2824047808e0cea785c12100760392784c53f0e293c1e0af81d89e0b0fc43d74f038242039255bc593156d3c0603d80929dff01a40634ed389623b4a77ec121024605ac0a284ed00353bee16c83009df303bc0944ef78a5e019470c4ef582fa05fc6944ef3893633b431a4ef185aa09941808eef8dc21bb2776c62b0a8a124a775c149028e0812774c32507053b9e07b80fd00353b960dd820a9dc70c5418c83a89dc312641cd4edf8b72170427d4edd895e38cc6ab84ce9db713c427385c69c670b847194ed98d52134a76bc33d06f13b562468489085d3b4e0968d878d52133a31bc49f0b66))) (q (q (ReplayFast.packedGroup 6 0x19127a5c4af1e952bf60d1819b15f90ea625383a8855f08ac157822d202d45061718d868d1f12c43478128a27f027c00d513d8a1e389289dc25704aa0b340b5513987c617ac21751378936125c463513599160d74597513385e6197a721c2cd1c8544c62868328a1ab0bcc2f690d4a25f0afc180512d857a0afc41f512b8d5204aa6c3c4b11b0e04aa6eccf6f0cbd2c0631382291bb12bde57b819703422c0257bcaf7033a2fd2894c5110b85449e606819d160944962d68d7e94a31144224844f14a124a624d84991251448e24d8499146944866658d729f2333dc7c882b6a23f33741824c1f83de07ac60f41f383e6312a88ec4f109ce170a88dc451089224ca676cf3f057e33b288ccb4b03962ff288bc4b105b2445626886a90259299e24d8499092e299a825c2550b3e3ebe8258faea2272f2c586810d173d444638f84d2a21f1104543c45108922a1a7a9cf53161544366148b0502262e62205c4ab0815291e2208451148d442e27c84f30bfd34f66628ccb036a0bbc69e493985c6047449c4fd985f23f62884cf4313f944161718f508423084488251078a1615a2882c1b303e92e5e0a7821d172d440e24081690b8a0eb2880c44301de413c7a8493999961b74371812703e2099248ac939122943ae16f90eaa1ff05ec0f18e28a1fb164462350fb85f23ff47658108a12f0b5484b50f99f822b3287bc55f0b7618fa7ecc11f0c4e33dc7ec40f385be03ca72ac1731ef6395287ac11d100942ae07690aaa1e70184697509b85de426a878c2cb05d242f2873c55121cd30560f98c1484830aec120460b8aa2182a877c2bf0c69079e0f382649d9f038476750ed9fe2173c875c6ad0dc23fca874c1b305820a62873c5af0c613fce1138ff2a07f01a408c4e5f85ce40fc72f4fc9999e388a67cc0a519f129ae177817b05ce12f47ac8fc904f52676667863104771b1414c823b039d26464c88a6b0aa626724c8c54f13213cf61688f3ca1cb3fb4777826aa1c70b442da8640a1c30b4415b50df83b214fc2878564a1bb178c32f4fa188863e8286dc1590ac2077286cc2ed0cd20c2a86bce030c7d41e61739078a1ab08c413d50d382f60bbc80650d182f60bbc682506d85b641b2867c3e70b513bc61138ef0a19b0f9c06a50cb96622edc0868beaa19318a411982b6a18f332c6628d3c9a1716cc24f80e11a15431625a84b914ed430e15d90b8a183038446150bf8586388a85dc145028e06a2853c297044a429a809d0bb2026274285ec66f061542ee2b985711389364e0788d92a1730b6c1804683861e1a0a515c2d505b628aa85bc4a7216d33e607585cb0ade33e285bc55d0b7618f27f3c2f31fcd37b625386810c82155c2ae8deca16b16c412050998b564262859c6611ff940ce1789032a16305ec67c50af82f638a4104902585564092341c0510d0605d272bc2ef02f642bc358877f0c9a3aec2e5856f1cad42be17384bd1e3a04ac05280eb215342a471450ad85e6178c334865a9f5704a40758ec71eb219447d54cc385d219a42f18cc2a1570b7c36e8ccb04ca049c0b880a5040942a61558f58a14f09ec0b881f4a14b08140b8826484cf172c1334d9385c217546c98da2a1470b6417e509d8a1e4272850c26f0409427e11782b6a13b00c40b6509b999633147e282ab1a7942660a6823ea12f33bc77782fc9a7b0b9c69e4f4385be3d0a84ac2e11cc1424e01f8df281e703cc25b82691cd604aa848c14f1809423e175830a9c07077c0ed80371c052a6e8478a9b0ba62a5a847c5cf0baa2a52846c2db1cc1422e15e81ce9ee315e47b85089859e3e6432250879af24192842c2cf001a3b7c841c2550076094a840c02f034d41fe25e82e702553c761738f1ca0fb00cc1d6507ba0ca00c41285079860233347f85077a0de3e6283ac33d070141ce0d8820e927303c40768938a0e315bc052820889eb13d427785fe9d2703ec749506f8a16159a836cfcf0c9d40963289024829305240a38206a0d70614749805b041141a6261865ea0cf0684582506584a2412c0b54fff9ffe3fc2831c50f0acd41862b78648a0bf08a42df85b71df136c63158db0a0bb194415b902583f609ea130ccc5204a188416f811d1996331478e8261014a1b8c0d8820aa06340c4104505b81f603d400d5059a0aa415e030820484c30b8425e864d04c204aa7c3c6291f0d415610582050a52063a788c2cf0b7a3c42542c44d15093f6625386810aae3f6271bc5d31c6d414e1f28492a0a30af4181504f8d5a1a9408b504d8b56035c7674ff785e23fda70dd04b1c3609427ebc5ab1fad3f1625e82e7199633147e24ead85e63ab2825c2510a26095209ac1350e99412603181089ecb08a47b2504783661b3a822c253056e05340d881ce9f8f12dc21e8fc69f33094c2878f98a0870b1471f504183820ada81fc77f0d623d4212fc2e50d92097a81ec2db060540ee2628136a073178c13e4ff584523fd281bc2e50ae607da81ac069022940ce26280ff026d1b3e2ba86cea06314b42fd502f898e33a25f8c5d307c2192e25b864a95e72bcc0ce81a117e1014e0298057040940b6155824703b53f663128f471a82131c2928fd89d5306246064afb85ba3aa2579caf3032e2bea815c3311c1e00e40ec502989e613dc2be4fc98b9603ac7e45027893e18ba79dc0571e7540962b78ebaa047) (ReplayFast.packedGroup 6 0x480624d917e8f67376c176866923f60bb4334801900263b2c08291f90f921e143d987990f2a1ebc220918ca3ff19a48fec2ed23f70b1c18551f985da178c13e829d23ef19a46f44fc99f921baa8fac7ab1ae21e428f9c4970f5d47c66a086131ee547ae18a91eb06a247be1ae8b22a3db198479e51eb862e0c5480f8c7ea3d30bec09f46a988821aa48b551e7888203bc6c351e5a3c6114426751e3857e3daa8f0c2d91ed5477e1e684d0a05f047c81751d78f4613248eb51dd85f23b2a7dacfb51ad915262a4873c8f9312b425887c8a31b03848c646a98d5213328edc45122fd3f0e7e1830aa3b32ab46fa502f8c4e40ba8ebc463069d475608d86a50dda0c028e9d16b01de413a8e8c5cb1c150e6e1e7839aa39f030c1be4f49897604741f08f4922d5473615d8fa6a3970bdc68251c9857e3e9a8e3c16b04ad47162538f10a38716f48e0c2cf04a940e611482f3207103ce11385d301e5344e18c83150ac6028468951bf857e3fb213cc22905d209e239bc3cd0e6d3c160aa8256954f2a9c18a8f0518bd46f605281289e0b006400680e50f5e0fc426e87b9236e2eda560c2e516d92a9e00c800d062a2ab46748ac101ca3c1455351b98f6603bc3c251b585b63d2a3f3c7e7099d40461799010a2cf355c26551539a3e18f416785c69b171294260866309c530ee18b831506f20d3c3d14c39897e10aa3e7c54f0aa21f3a5e5cbcb18712fee25f842c968f30ec5fd81cb168d0d7e1758d8a869f0d3c8b39152869f454c1a7835f2369459e18b831506b20dac63f5153862a454c18b831519020d8464550af85e642ba5afc1c516bd454e1ab8351190942b688887709f7b0dbc8a94f1589620b7c8b346339d963c543348661086e11643cf87c10f460f6c15f919509a504ce26e87b9086e00346bc80eb092a1214241847d09da46e439d873d199633143918ccf0a0e1e54856813301fe1ecc25583e1081e172c3d58d4b237a1f1472387910d8205ec3c6816b1f7a18ca8dec229090a120c2798f7306ce46ee8d1878ca15b1ee43c2813f096204ac85682e70f8946e626787e1096203fc3c24d559aaa045a8dbc3d30f5546d618b831506ca31fa80fc369203d46ce262813ea36346c45908355164546c61af834f16513a1e11482cd1d0d46be16490d8a35b086c6a451ab89c2135c26e8ad115aa33a278ac31706363c527c6c4e1190d1f8626784ad09561f823f3c44108921f9a3f5c44908a21faa3edc3d307b21f6a627c627098233a2016c02d1f192f2e6278409179546a60628b591802071462051a78a7e150c10551a589ce13bc2b44dc581c2207261ac0571b892c1e61a8b06a3470b142a8849b0c6929261ec83d3149146860cf8c2694ab46844b7853914a9468629b853512bd3bde01f8aad1e463bda8c5c5e5085533c624080a119e10c0e2288302855318ac15982a90c4e15f42c0852904091a0e2ba85731499050e0a186829bff01646ff46958e0a1a548c54eb3897a3aca8cfc063083a0dc41a149b58ae226d2713c41d1c4d2ad62d5854d0c5d2ab655a8aaca33b18ac3148145062a145427d4ab58b2e2ad25a2c1c71689466e1ec91998a9e349a8cbc2d90576089c17e89390dd1428615590a0a32b359c7f6430385b6126c8bd41f785ae086c181828903ed464e2b98d58a08f02ac8235191858a15446934f8f8c4e3e3a8c7c4b1093644526ecc2ef1bb13a6616784a51d314636076904f1ae50d9e1668ce11f8215fa1adc35b06ce2cb28c4d189191e320c1af8c9286cf320c1b38c9286b70d6c59a835319110d6e1a7835b164d46268c48c89069a327a8c4c33306aa46220cac389075d00860108194a31701140cc806aa313321c1a78c8ea30f16546284fcf9f9e3a428c2c14f17f1121e24384e2a30702840ee5161858e45841855181859618fa8bfc0ed05be361a6c9c2271b2545f610f9050a2f70afc7a78f6b9ed61d1a73ac2bf043e154473a9050a2f316f48b251778b321d4c3a0517588a2134a8b9c30122221bc287bc2f70cb1433e6ab84d29c1b155c70650c985760c02725c0ab1c953e4e3328d74887f12ac21f84ce8d9f02ac3674e958a0e16cc74a4c3586d20d7461a4f6785a243da7a6c1bd1ecd3aae24d8f929c8f0b9472342338466433a66fc06319bd39461738f4c829305247284e5b859a396a733c2c11d55349e24d8d269c7b0b6c71e4c1f824243224abcd7312ad2dce24b8b6d895e399c2674a4f8882113c2248a4e964b0d8459241f383e62db45c381ed16e507ce60f81f3182518ce16286328a2f059428b5171895e12c4474516f9d3e20ba007c00f000a028a8b6c4af096212ac49e516b85b23d428b4c0610c01459e89584d094af11442278a568a9706fc2a5515583460da4611514ba29630a2584d15322aa2c92583cb0706a22c221a3c4e7068d459616786449ccf399c39d5163895e3a428b0c2a30536094a8afc4af05b635aa8aec4d322b7359c18240cf819e03928acc37d062a0c8c27d515785b63562893c36919093d9608f8f6495fb2bf4893515586a22caa8a9c35d06d232028a8c499092e26e23f6c49b092e1fb281ec2bf2079453e20b83aca29b03ac2184b5b838e07145ad514b83462c62522c49b092e29128a4c2bd1079451e22488c8951311242208a888e1b1c3437851458932125c454502d859a40b28a1c2cf1dbe)) (q (ReplayFast.packedGroup 6 0x17fc58085f89be700e4793833119a3144432240818a8202041c7400d801a33426ecc00d1bb137b60069142829700340a54de3801a3e426eac00d20b537160068dec9b1f003482f4d13801a3dc205dc00d017533a60068f8e998f00346f142b1801a0ac264ac00d1fbd32460068f6e829300340a445a3801a168a633c00d1e51313e0068f08988b003477c45dd801a1772621c00d1dcd30ee0068ede982b00347414745801a1d125c3c00d1b1d1c5600687148c87003432140e9801a03a227dc00d09f5006e006801a96ff0b1c7e143b7876e2e1c1dc8c90876f0edc1dd8b7e97e701646ea44f3893612bc2794b63893e3a52590c0330655273e6f2827d0311270e3b38d7c936b1bcc7f64021808a00824d7c9af0aea15c44e749af94fa15cc4e146838d0626d44d74b15836a0bbc55bcab3056d2ac655986c094930bb483446558caa17e24b3c2ab053e09424b2c03f090237f46f947ed801a026c89f47eb962a0d5c58b47e79b8a20423edc7db12ce11044b247db889210f44b647c9801a143c784434580120d123e2c00d21aa3dc23e0c39107aa29223dec0b9027d1ee62a9883a8f5f22e466488d68f57391c6638d708f4f1734748479f8dd23bea3c2c5cb1c251a1e05c82f51a55196624d82bf06333dac267431787822d8a18ac2db225d04ce172857716d900360068659026630ec27084dd09ae313c153865c8267196418c800d0f7204cc18a867b1a8204fa18ac7b90cb204cc3f58319001a04fc6a0902f0c7646dc8eb87b9026600347b983151f6a1a1a18ac317062a473a32cc659187604ec2708c3b001a0c5c3e287850f5615c48d58cc90772325232cc3190cb21e7a3ccc2f51c61196618c813f0f7247cc08f87990c4a1f1425782db0f4e129c67484c50fce1cec66286588f331e6418c879e8f331ee43f687af0f8a112416d879916d91ece26086568f4f1f6c8ab87998ae21eaa3c8c2f30cb91a3e2b88cae86332ac43cc813d0f7204e434787b309a21cec66283190f8a1e1471c8e510f211a3e3478799863204f43dc849b09321e9c68987c08d1f04f43dc81390f9204e43c28ab1027a1ee4268873b19960bb40998139001a1ef4228917f156e029434784c30cbe17d43cc4ab7863200346cb91f48d1f46e43474ab1827a46dc3dc4aa7898e1e8a525c2e91c151f762578e388fab0b948c9463385da18ca3e8cb77182a315a3e7c2eb1a091f360768f148f8f459c71947a38cca35823c6c66f0a11196673087aa8c930b9c7a8456983423fba18dcbf3033e0c6a27bc2cb217913b61768658869f126c72791a2863313b418a8319069e0c5c790434f8f460d3c27b91ea869f13b4062831986320c541d5834f075913de09e83db0f7113b62768649001a13dc2c98c4489ef1614276c4f709da15a43248c668397072c0e28c428d0f003464b8c410b123262324c13d0fb61ee2279c6870c69136e1ab836d16410ec624f83e101c23a5218dc19718190a8605c9032846b3e048b54019858e37a200bc4af0c91004e59383511659003600987b9236e0032009c00d2052004c3d383cf0f55004e2518ab3189d003600c84f3002640a461d800d06320c5400b823505420c6c52580a28543129490582a11a3d08d626d84f3046a004c61d84370ade1ee43c684d30e8e1bcc39e8ccf23761f1c18c83150f3e0ea41d847c78f3e1e143e8865385b245f226dc235002640a461d84370ade04ec3dc84d30e7a333c81787c7094e46ec3e0401989e608d40099029187610dc2b786530032136c3dc81330cf6129c3e3c79f0f1a0ec61d884f88033189c21b902f19d22ac47718019156e198c3dc84d30e8e1bcc3e387cd0aa61f523e3c7a70f9e154c3e347cf85b241443c644f9843e43ea279c01309ee13b42b3902909e61ee4559920a89e740a4009834f205e376c11ad0290c4e30ec09e87b9026608d422f84c3156633a211ad029027a1ee40998235187613b427c847d09e6170c55344f3a05204f43dc81331876004c1a782ed046a11f432d85cb23e604e421b91810b561f24266873f0d1218343de434f89ee13b41a785688763154c3d3431b8c4e130426e84f709da159c18c831519d20ec400c8ab0846b04e4814866b0f72199489b86530ca219a461d8437062e0c6c22f87af09a61ef43c284350e7a03ac6678d87050a38fc3e040198f9e1f442a987dc802740a43138c3b09ee13cc27680190026003427c91770f7204cc903811f205e0be409c857f036a02e41028d6d22163d1c33d82d10c76076c15b8df502aa428411a5207a2ee04fc906902905ee189c18b8315241e0df406182c9036a481a907c2c9036a0bdc31387a323d6030c903c0c5240e0812906c4f709e615fa885c41f04ee442a553caa7194d482e2528c4ea413199479e520789e613b4009800d1566031c0ec81a51be945de8d58c3aa1f745dc2694e9785ce2db23f0cc8706a2323a3e5c2cf1d2d1ece25784b10f951e562288c9e8c670b2c332830a869f129c2b341338f6604e43cf81330c660d3c27983151efe1e8a099c7b30c660be426384c9062e006400983150266198487d845d239e04da099c6330f6640bc24a84370fc21d1c379873d199e1f043d791bf0a0e1e643ca81332071481615f8e228267004c00c81090f8204cc3d746338f660be426383170636178421a80ff0c661e62901c2bb1fd9) (ReplayFast.packedGroup 6 0x81a8ebc5771ab1335617682cb094e33528c9c1bb0111161e378871f0dd2331416d84af0936161c8c951cf817208228ddc66909d934b633387b297ef153c5fb4b49834a34b20a2c145169133560a28cd49f2305147c8505b828a416a8aac14522a946ae0a291aa9dbf051476f502f828a40ba074c14501d13be60a28ef8984305146104c45828a31123f6c1450fd91f160a287c4801b05140064dd9828a37626f6c1451bd945660a291589bab05146ea4dc5828a3712157c145055d344e0a28d128177051405d4c95828a3252648c1451921168e0a285a28bbb05142ee4f13828a3c4a621c145188530ee0a28c3a982b051460a4745828a1d12321c1450c8513ee0a284fa8037051400d51b98d2a05aa13ac2750c8130460cb8c1095d7043c0898aeaa36f12fc69451178bc23dca834c2bb20f135268348d488ea315443a843c787a615d405583c7222d33366b98ccd196d1d461e9849b0ea140de0d990369f030aec7c051b1854e122c32e51a185aa39d27f7cc1b032e30125fbc4a105fd15a62b48fef033a2fda8cec2f521c13a860ac8ea0a23f129c3224dd18cda374284fc15f02953bae0d68031035137e6139826f056d188e1a686228dff08bc761451f8012001408440298a3e1bfc0144d2d806237e25f8c2c5043e447c31a4ba785b245f46968e7484630bbc77581b5040a06141188ba715660adc5f88b491c52209416488151022342c40e4fdfa34230025d3c2ef0c52189c695862b036a081438acd010e2908c6177829d045e08c460a8fde96930bbc0da8205030a18941688b49182a048484f4b4985a2189417781b5156635347ef4b19974e043458c41cb83962d22876c5630a7638540ee502585e64092718c4391c611a56556869488770b7c21d47a7895e1e9a7fcc11f1ff1407e1b0901ea1430a8c8505047842a411a7ddc2151f753a3e5568e8ea09f131482750e78592423a853c2e91a950ac615282b09dcf199c7734081874202027b6c55b1ed908ee160823a9cab0b7472a4d8f851e429a157c2ef1b1d0ab615682aea12f0b0487350858576425a778c2bb1de13fce16f90ec8c17087c305400b801642127ddc2c51f7538668ce8e1885670b7c7f942b185660ac28d5c4c31aa238348175155898640bc32d505b89863e4616582ed19a93e3e11885a899ab199482d87a28e270bb43348eca8da3381c13f43c785ae119423483c70da21c4c1448cd49c9b3e4439d4c218cc63e3a5c5c2d10ac639320f6c1ed171607ac61050e18c4a438235ac2f7056d05068aa8efa804b009435a81409f030b647c08f428b07086c2c18ebca327126c17f51778ae62be26f5c2fb1bd545563749143999633148334f41857e3bea21fcd17087d342e7a0828f1a1544fe2588d72a27b126c7f450bb88a23b72838c4430ba6183221dc0ed0875419e78e90711d752cd659a8bef021a2eea223c4471d0540a625884511fff126c2674fd3892e45fa12fc621036615cc12f4bf588923a0a3b0c60d0ec20c125bac4b116df0b148cd4b6596d62dd41318b6483db15bc3e881ef03da2dba2c3c64f0b0e13425a8c0b904091e1e0cd8bf4828f300c61581c516a105160a3814506361e1a7d1c2db1e83365c283470b823a12ec1c3870a8f0f42ec3c34d978ee61bcc8644d2d8dd211946964cf78cf2347a678d02906092ade1e78e528fd705ec6a5405d956601740508aad05d606d46788cc102c2017405e8037029233a42b787eb0d8204e455b83d307b2284c4928fff14c12ade0da8aad00ba0bac1638cf7017a2adc06280c1182a08140308bd7174a043458b4cf180ba0bac0da82c71f0e2adc0eb82570a16030452ac20b189e08123f5c05d156e0bac163830b0fd629540eb8fd294ab0bac163830b0fd619c4337805d155a33840da8cf7017a33047a0902d02c200dc29d8331018a305489e837d14a91fae0da8d971982058402e8aad05d602f41638cf70fd602840628c15227a40ac1be47eb836a365c660805d155a0bac6708f4119e2017406082eb036a2ab43608ce11b2e3d0409e820520aa015c032889f104245543f54d9780ba028455b805d03ae095c28582eb0aca03048d3405d955a1b041758ce1036a0b1c67581d902be01740a580b320a9017616381b505d63e1c02e80b71f8d01766cb805d0f9d2ade0da8aad058e0bac8338fa3156d44f602f80650409419e556803505d602f40724fbd9f7a46c45844af595ea419c5fc4af5833e068c57a512b889245fc4164bf1955a2ac221dc43b17e13c5e78b812aa217069480250d58c3e127c33e4e0d837a3832851c2bf23c141a66668d708ed3084c3b4505f8882133a82dc0e90cb541462558e8287ef16c41fb504f87ca03dc217502f8be217ac27d50299ace133a17fc2bf05fd3f1e0da8fc69fbf06d46958fc7840a33d43e481d89e9318847a44fc3a09e04aa7dac2cf0c813e466658d709f1f1304252865b01d21972725ce4b1ae13dc615d8efa9edf03bc7e3469583a2075415b40478a461a540234f6b89821602794c64108fa121432d8cf70b453c560e48092988b13bc11484f109ce3112784c481227a0eb277cc2d121c63d9c68f855909f503a62928d1f0a7e03a2773c5e31ead3b8e02f83429dbf14fc29384fa9d2b0afc11090a29d07125c2674e51857e38fc66e91be9c630f84255840c9c2712c489584cc9beb)))) (q (q (q (ReplayFast.packedGroup 6 0x86c65e8e3894d706d48688e290ade029455b47e987a61efe10d915c81a303443df47e585b60af472382131979161e10d858723591f6671f8d17088d1f0e10d82d71ad51efe03081088f770f342bb91568f6f0f4c2b891568f630f4c8c843c784360f1a3d6c2e307a602ac8c747a98b7a19bc8b047a5845229aa3d0c259029a422a3cfc58720791e760a682428f2f1aac3bc864d20fe172c0758a4a8e870afc10d87428f1f03ac705478b8bea292a2edc5e50bb613ea3c4c1bb1ba91e0e8d28db68e6f0b2c33286408cbf0bcc2f6865e8e4b0f8c7cd46458abe1912388c0b91ad91c362ba82e31d7d0d1e2628c43026d0c3618683468d67365c877430d861a11243d640e98ca203a2219c55117e10f466b391be878b0f4c8678e8886270aec2d8870d06010c462568736861f0be42fa8ff4861b0f443db878907a21edc18684af0c420c4c18883c5061e04e43ce43c587a21edc18684af08650c3e3598782861b0c343d883d10f6e0c4c18783110f86130c1e28783023a12c4388879d05da1e2c39287bf0cca196c6f38ac508362b6a392c7c3061a1ec426187110f3a1e2c1e887b7078a1e0c25887248f170f443db849509363e443df4789892e1eb2388c7c3078a1e0c16c83d10f6e12c418783110f520f4c38884d30f3e1e3c39d8747014a0bdc38786f30786194c2b78d2b0f150f163d483c507a20f4c3db43c5861a1ec409c879d07a21edc26987a905f20f443db84ad061e0c4439d87470e1e1bcc1e283c3014a15bc2ba90330f1e1e5c69582d522fa1e2a1e2c30f062212b41e2472b9e8e107c2148c928e4b187c39240b1816a02c400d472586260c44359c11d1bcd0c3618687ac88670c4c18884cf08661cec146828b0e5910fe24d843f0e6510ce189831106320a4c14a8de68817087c18243c9898e3352186c30d068f0f443db430d879212d41fe83d1061a0c3c24b840b068e2afc55e845d06ea1acc54f43478792102c24b84b507fa0f44187843308ba2b0c1a386b3154910ce1e4840b092e12d418784330d67133c1868313061e1cec39e87230e36103408683f4886710cc5618377154110ce1b8837315490d1e02c83470865102e24b84b50c420c4c1888de687931acc1e88313061e0c443db87c30f0612ac20590510b961cec7b9870f0e4615bc20680eb1ada02941e487a888170c4c187840b1a324142372c0e10dc91ace1e883130622047425b80ef241a1cac68a86b302560a5439884970f6d1c461718e3a87a30f4409e879c8e1b1c341fc46e58b620fe21e8c7890a6a0f4223dc0a10ac63f721e8c7bb027611ec372921107a11b9637284a30f4911ee21b84570e490f463e1847b0f421ea41e887108f2719b479e471189720c3c18887108f1311ec3d047258f061e4c3d846e58e4a127437284371a7611ec3ec87930fca115c29a87e88dcb0e443728d3a8e4b1e243108311062634ec25e811d0e5a1c1c8f587791d761c9437483048f2712dc9068d5d22d51e263e1847b0f420f5c69d82d9061e0c443c9821b0442087c3c787890f160bdc0da87a909761e7c0528d2b1c5215bc3cb83c319a635ca3c9cd3b07221b9416c879317ee1efa3c9c4c108f61e8425286630a6a1eec7888ead08ae1e4c3cb8f810f613a761e783c29c7702ac3cf46e59c761e9490c86e51b161efa372c11d08f60c3418983110f421eb43e183d7093a1884372872d0efe1c1c75d8585072d39b617b8c209c77484c15f847b061a0c443d087a51c46153c1eb8e6c88f711ec69dc13b0f051f8e07890848fbf0a1c71b47d78de61a3474e82fc8ce308a47fb447b88f61f7c6c586708f3f0c3c18884bb1a7604b2338c7c308f61e7c338879d0f523a243c086f30ca615c457c8311061e12f43be868b079202ac07691f50f161e3c3c490d30f2d1e7e3d487df08f6129427184bf097a0b9c3eb87b11ea210f43cf47d78fbe11ec25284e3097e0b9c3f186b10efe04f484687d68fc73d443f24725861a0c442c4858f072d1c4684685710e2119ae34583c288f71efc23d87b10f5a12dc08e8313062210f486a872488f719ac3ef84bf09c6125423f87bf08f6486408e87ad0f76113471d447b897e1efc30f87df023a0c4c1888ecb0fc611ec3598d730f2e17a421780eb20fe1f0a765c4bf0f7e187c33587df1d961784169842f01d6485c90cc4bb0f51485e08e8313062211ec359812a8cd719ac3df479f8d5a3454906466b8cd61f8c09e879d0f3e127c3d647258e4a4832335c6670c8e19ac16c87bb19da1eb23cfc2bf0c3e047418983110e5a1e7a90ad0d50d551f8e25d84bd0fc5484e25087a48cd71e7433587c29b1316b424f8d891e7d4846260866709c51f7e22a84370f6212dc906872b0d6645ac3ef92110f86190c3ce5211896e483439586b30c911f7e22a87df0f6212dc3d6811d06260c4486a87be8fbf115490884bb096e1f7a908c725086e48343d8520f85e6308271dc30d06260c4430f85ad1c761cc2906c313061e03bc20643fb858e36321fcc3f908ce0fea085c2cf0b7a042a715c1171c5618323c3c19f0f0d482e2d58ccf2279481e05d8136a2bb11448ae51f584420c128f9c36906ba320a8e0c229238147ae18883130cf947862ab84fa96c711242838b630ee211bc38f8bf496b7129432241cb96b6072a74dc2ef1d3541861748f591d8e05ec15585cb20c2) (ReplayFast.packedGroup 6 0xafc8b9c45122e53f9e24c84ad23be1cec3a3870f0de63f9c3df9283843646b465b88808f7f215c8df88448a87150c1f587bf1096229c4598577228a455a940c2bd21711efe24c85430f7e213493fc7d5117d1efe2a183eb093212b48ef873b198a1efc91e8499095a477c3a386f305ae1eec864886f043619c465b88828f7f126425691df0e7633143df923da11a21623dfc4990f7e48f22a1c54307d6213491892758f7e22ea2a1c54307d648c442587bf115d150e24c84ad23be1cec3878fe70e8e1bcc1f5854324ea2114414927d857a3fb293dc21f22b9150e24c84ad23be1cec3878fe70e8e1bcc1f592750a8649e642292031085150e24c84ad23be1cec3878fe70e8e1bcc1c3923110aa475c17c8625098a047c8ae88451fda0884146828b101e150c396527587d648c4256849923be1d1c379873b0e1e3f9c3df887f043632da2a1c3df1fba33ac2a1855f036e18ec8aa51238aea49ca1f5c3eb11112ade25688930f6220ba1f5cab7110e0fac6bfc44911150fae89184ad070e133439e8ccf0e12224c4458e230a9e0a2c6bf839707d643528b7c73d199e45bc44951d785f2027404c80c1068d3f9e2628fe7206615bc93a4ab7910e211c55b923123ad2ade4238ab723af126444491d7112949de16785c10c7d2ade4448891093212b48ef87410ea615d4939873b0e1e2adc93b882ea4e7154c939527788a202946b680eb0e7e1a9408c8069014a35b407e80f7182a031a8ebc2e523ad1da615e8768a2cf459c7235275814a394a939c2150b311f1e22884af0f8d457e24d915e9cd340842df84fa8a970e342a54bff83422ffa608cc1118010636019833082db0b242618e691fce17d42948fb1031a3e942bf8a4b000a05b2938c0eb0f152b062b98ac0a4c717a49314fa59f4a15fa8b4c59319451f468b48bdc83db07b43e849b3889e11444d94e53895a394a937cb8703b130460cf8c1094cb11442248a6496d32da40cb8b6a9f4b06e47d2420d8b022b341064e2d8986194421a490d924224344914a6d88a229b2486c90d1cc118ee31d85591c59016e02d8d2ea4db17d485340178b9615bc00b526b88a211244b44da788fa369a934cafd1c0e0e0288acdb72229499e2618fe6a4cb309c0cd8c16a4c717d4339525fa4be2152930c1b70111445688a857ea4bf215c3998842a4bb17bc27d4bfd87c62ff292dc191085949663ab81ac98270cfc033456583be49342b24181867e060403346ff81f21bfa5fec5ef1f1d1e1e3c38bfd032e304a0b6c4e902d9495e72e861ca4ab11fc23e918a9cbb0de41c08c1b806638420cecb1f033a306a6efc1b5059239746884d9989ce377a650cca11b31494e17581b50592344492691a70ac932862c9858d19411ade09086b6a4a305547ce8ceaa49f2ecc597810d17c949360ef850f03b1492e6a6855a983f307c2ad5249893612644df4b238586224a346c36f06ca2c8a11ec44901c2133411e868d0e8d16b62d68890a4870f643ea4e4d9c9a0c1a8e1c5bd2486470a923c37900660e02922c2290bd20bbc70582552487420c6bc5241898615642af8ce9205e354291fcda51af13db681e85089c6719447b64a7585b60b5448d4a7194ea29c47198a18a47b1edc46d523b894e37b27b6cf6d205d48e668b8306a46f344c8d55235898619847565233892e222a8cec1b5233948c633091dca45f0afc46e522d80661d92915c5851945414e09090528c8b0f8c2ad45bb85a216ec322522985761f0a88ac1b903bd1ad631381b50d6943e625891148cbb33a40a445a78cb619742d390f89be3040407c801a850737c41415227842e0c12912c571156d380623f8e00850708a4141455b8ac2156c27d52238b7a14ea30ac61504a948863078254848b2ab412251efa03e47bc63f521f81fa310c5c38088a40f113c2248a52a3e70bd49034b6381c22d8a009d1f3002516a61f185a8a43b00541f28e2ca437157c2e3521988a21124548521788a211245385213845e43828afc2bf22bd39562e78e54a41b05cc1324e699cd2062c5244e49871e39228f5c15519d6077431c8f9ca31f3f1439d5169821a2eaa542d10f150a2a5266bcccb0576335a068c0d104090c4e22680e1062545867b385a2a1ef168c87b50eb8576219a2ecc6611a823d1c85b85d8a1c719847b38d410bb23d1a2efc6611ece3be48718d130bbe43da1fbc44d07ed17662ec8d12a19f038408b504981a6412272cc5b101c239626cfc5751b3d422e24c88aaa07b157c2ac84fa8bcf16f42f34ff78b6203841204ff58aea2ada6d7c4eb1b5d3f8e19283ac9f57468c41c4f91997a0aac1b34ecb89623b2a7c0c49b09a2345c74f4ecb895a24b2020c3250081244e489893c9d7f0b3465e4e3f893e43ba5d3c0ed174d12e625c906c9a9b18a46a6430d85b60b6449e4003861a000a272c30d09c919fe186867e9c7706dc6ea4e3982f637d67148d97818606b26aecd7310f534ee251845b2421346605e86c102111d46162875094f3114453c4cd39a2e45d265ecf871be92b6e56d88cc97e30b0c8cd4adb8e66219a562c17b215e02947d545498936152481449139276173c4894ac3949645a48534abf998a3f8a0f3c6ab0d5a0a6437081e6954b12ec5524abd85a23082552c575015635c46698ab6954343ac6b947a1859e153431c87a087ef03841fb4a9f85b6)) (q (ReplayFast.packedGroup 6 0x32d2491ca5f14c23e4c491427f85c61eb452e8a6108a240a48bf8d870e7a284c0758ccf0bea09fa4d9c16d042e271c4db91511ec226ca492c495124a22ca4e3c16d042e04e445387ab0ff926ce09c88f0934f04e44954925a0b6299a491c92514b2284c2248fd291eb1c4c45946d18aee4a1213fca4b1d8a27a2106c33d24a905b61ec820d02da23d410b420d842e0834389816d027209fa341c4ad095e24c213fc499230108360b682170d0605b410682170272134c39e8ccf1012153c4039125100109f640487c11c4505b613e816d093212c4268873b199609fc10b8713041a0ba4227884d096212647b0892313a9113e1148fc510b109f60b684990962134439d8ccb04fa12c413fcd73108909f610b820d02da09f424c84b109a21cf466785f524ce085c12489b3150109f62648673003227da0b6c4990962134439d8ccb089e085c1718d7121f204ac075827d0e2616046b9816d022209fc3ea8a1c84ff116413f8077160a07bc58e427f8bd21b446e0427d82da126425884d10e76332c6b892168303126413e8e9f030105b610b820d089e05b44e3427da2fe286a0c0d17f130905b64d384b10932134439d8ccb05c604ac07590f91ae2499c2fa856f149629340b6897b17e226620b6c5f524ce029417682c904fe09f4294816d045e44540c08c14949b1d043a99272934f12c424c84d10e76332c6b88d588d0704e488d444f8d06085c22788f48d07085c4d3844f0e2621642278a4d093212c426886830e75293624c84b109a21cec662864d0b96332c83f80eb042e08342278a4b13ef12c442b892397e2210a47ac1390fe51a0e6658ff11089113e10b89a70e26126447a86830faa113a341c49905c643e4055868313ed113e09c844f124527de2278a4c91eb085c4d389f711ea1c4c54148f5842e27dc09c88f493ef27dc10b89a70e26481c24c87d4950704e440549f7842e269c4fb81390e262dfa4fbc9a7042e17a424c914101d6292c269873b199635c4258820d0e261f545418bf113ed490e4048e9f0fe1481e24c91dfa2fe220a4e3c499138d3ec674f88bb1d8a25ea74bd17f1089356624c927e96ff23d440549a794a2269a540c2ed24da382c52bc5291f61019e06380671829271e269873b199635c44dcd17f10ed26ce163926d030615fc2a389b195662c023e0c2c30fe91a3e03980c68493126492f420d8d1e083424c8249240e490c22784491361092634787c1042e26cc337820d0596126409c8581194a26e46f4824910b126e624c87d509a61cec66289c693671a3c106849913720f644d98a570d070b946ac844f0d05058e60a903d03be07740dc8b8702c613ea4e9d25b085526e634789b8938f1fcc744884c93731f044d3c4c908c6319247ac4990faa1fca347c3d90d1d23ce61d8f9a8d1f083410b88f308b2477c33789b921e2126425784d10e76332c3ea88f508921a3c42648f591ea3fc44d3468f8b021a3a4dcc66f10b2126445f8581095a134439d8ccb1ae215d449b8449195d251645f89b910b123ce10691df128a11444794945893224bc268873b198a271c4a288f91d76274a4a2c4990faa25145528a8091e723cc4e4cb7f0aea15cc45f48f389324a6c94e88f31d2e272294ec4d30e76331442c8e890fe54a6e24c87d523022a9445f51818faa202a4e3d18111f6271c7b089d2a3031f542ba8a809ac312b472948fb91e615c447d4b7f90b215c442642498faa15d4498917f1439083610b84c30cca0bb432d85eb20b612146b085250e260b2c312820d1b6e13a42a391810b8e0adc123824916fd3ea6332903d1f5246028efc139042d46e645888b3060622ba891c3cf2245060603881808f7712643dd51618a1e46e2729c49923bd092e1e68e52848b092c12250518cc2458281bc215206d10e621c90508f6312b43d846e5889a1b921fdc2e907f54a6615e8d7a876310f41d846558a4a1952879c26f21e52c8e15d8b2294eb0b6453a4f29836a38a23f5c2ef0fd531161778c449e2f19847944b7385b23c5a354c4b70d51279e2248b7293af43244f391bf13ad4a5e06b9064a52b0af418c51e589364792944c449092e4a22949cf4111794a4622488b4a51f11248bf528d88a20c62943c3d3114d085e94388a707a6085a945c44925130aec18c528787b2085a942c45116d949261678c3b0c81457e1e98888a25f0f4c1ec8a2e9fd3153c8774fe7857641b27d2c8dd104e2104441886f1fd2055411482cd2045390641388410bce220a715c9670b56035c71549b99ae2202a3adc7470de61d6a2a1c1551a96060c7d24217842e376a1f5c22b013a039218ac44908a2231210bc2170a860fac18a89bf249226dc25684d10e7a1d1c66786f3237e26944dc8f3f16c626f4338899e862b085c2a183eb062a1d0e25688a6862b299c16b84d10e8e1bcc89788b0842f0fac2a18743042e0c544268499095a477c39e8ccf10ae3a7c4144315862a22f445f88350426457a18ac2d7225a126425687bb1ad6084c42042178e86085c4268499095a477c3a386f310ae0c5442c421789320b5c7f388bd117e457c257821709a2206c39e8747199e1bcc8778fe9219215342d58e4110c53f9e16b8499095a1eec8ef873d0e8e333c379922721922374413886f21de3fa42a685ab1c811d0e7f3884d250a445c2b7874311794a1616b88bd1176) (ReplayFast.packedGroup 6 0x22ec2568e530e8e1bcc93e887e844722ec2568f8111b1011e05c8d6d01d6131481983fd107a11448ae84d30e761cf439f87470e1e1b7438486a50de6046408b801f106a12b41c3882d05aa3fb4143826704ca15bc11183c30116011c1a98398852303341e8816d017204e481982f5099206d48eb82051faa31b433d82d103b208fe88580c682af0f44066816d017235b40758139047e055c44484ad1ca61cf439f87090d4a2244228855302323c7c702422388a2088a11fc0cd02da04e41e89231111212b4729873f0d4a35fc55b80b91ada03ac8eb82239dfe04620abc3d1019a05b409c879513aa20bc0b6845109a61d043a9873d0dae1cec36e80b91ada03f407b80eb027240cc31382f5023e07940da91d709963a2c16890e120aa0814438856f03b233d47e382250326055c0b8814d0a9a166c132921f04d60a4414283850ba214f42cc82230a66181c369823f0fa613924eac13911211e5609c80b91ada132433d8f47083e1e5444847c78582089c07090b48f03056c0d743d58f8e204a1e8c3d902da03344fb83d1017240cc4ea82f5017240ec0759033093212bc16d915709a215bc39d87470dba1bcc1ea917d10590f563c08171239d0f4617a80b9207603f407b9033093206d46958c15040a41542b78ceb13d20f541e849e98a5240ec07b80fd13d10f4605c9033036a0bd481d80f701fa305482a8ceb040a05c407583d093ef0f640668139112a05b40668139017240cc24c84af09a21cec6628871212a22224f4c2d11a06058a4ebce9f1179275642082bd11060b5418086f1228e44423c0c2db04ca0a1c85c464f827222221eac4af05b6455c32783d50f02031c379807713ad0f464418ef1117e281425683d11ca5270603b80c6937f12bc16d928c937b0b5444149b78ade499a133cd5104ce08224d9c17b1c5208240de81e30bee15f24d3c54f1331267e0bd8ec704f603ac8de90a092e73314665907f20ce03ac7e5493385de3632491c0030d21238605980b700351f360bd8077035903360668dda8f833fa444047a3857e20223afcf411101197617b84c30db215e48aa865b0bd615ec31281b505a2132c81e8ea121ad132e17b80bd15660bdc0da92411bfa330404e81610cb910a684a88e084ff244476e8932847712c449140cd819a09fc0b6823b05d613dc404423b8e26126421482eb133e0aac26590f109323d8411d44cb89623d6c39d8ccb1f8a35cc440442991ba43c48a391de847721dc94788b4819b09fc0b680cd100e202400b86331015005e22883d9093212bc3e384cb0fee1cec662870f020214dc3f7817b1c52082400b81e28203029491287fe819b09fc0b684990476033408087c10f9a114431991de820312c43af8f9311b63d6c228873b0e7e1c3c3528537104e05ec3d182ab037606f40f184291b3617dc437810101f225ca3d1c17b05d638a410380a5117e15bc125442987fa0aac0f18d9b01d610a420f81170232318c60c8c290a6a0374023475f89620bac46e883f11b235d4933855308a20f647ad856f21f61cec10e8ccb158a2092066c4b1093205b406687c10f9a11448ef84cf0ebe1e8a3e6c49910fe0f643e647c19102476c46c40cd836a0b2417580cd1f26051405280b71eb622fc559873b21c23534387822f0496058c2b7900a819b0b2446e92671eb622f42b7873b0e1e092c052835f24a606145598c150d6a033437f423b896205b41758499133e1f0439d873d199635cc11d8f6110ed08ee662864d0b96332c83f80eb036a06c424c8e5714963d844d388630aa612647b082e70c42047440d86d70d8a08ea4d3c4991ec220d211dc21d0476399a4b9c00b00351e8e17584c30cca1e8c32d857b0b9617ac7d447c189623d6a13fc27f02da1c4c4b9880b095e0f648cd91910f8201743f849738e2612c44d38973199635cc4d9909b16de21024d9cb6f1059269e258871305d606d402e899f17e221ba4cfc4b1218e25ce39d8f5a84ff05b44b9899f08a2269c4d987f107b209fa4d9c4510c4e0bac24c902922fe1cf46678e9f1d8a20b44158d7524ce08a41638ab320b9269e4d2873d199e3b144d3805d0fe9269e164805d093211448bf84b1134a1cf46678ec50e76332c175885b06162b1429b8810933f267c4038b751079267e3138499036a24bc65a84d10e76332c4038bf11ae62acc43583fb10fd25ce264862d0ce605b424c897308a2267c39d873d199e269c74f89b30fe1269e6678ec5134e202c3fa8edd00321fda4b9c97311b612bc5b7883c9367114424c902922fe1cec39e8ccf1d3e210484d882c934f06d417590c700ba21ba4d2c451133f0f642694973925e0bac4b98e53117525ce0da873b11b6431c40347518aea08543a8421185ba05cc108492ba0a6006a494c21503660b8c1c385751d6d179681085bd0bca3db2491c449231923c6430918d10e917962f2861684ff42b48d14217858a1f620b6c16d042e26cc13f89b7138212b41e98713137a45d439d873d1996333c49189a5027235cc47849238e2626f417689b71f2617d493389bf1d8a1ec44cf8973058e150c540427f936605b410b827f0272126c232849508d2248c1e985751c9624ac82d892884ff26cc0b6821704fe1c4c53083070e76332c6b889a684ff085c0b689b304fe04e43fe427f85c6049413f8923015643e476989c788a2))) (q (q (ReplayFast.packedGroup 6 0x222a491c92300d523d62d88ece8b3704e444642498932166c3ea875b04911f563fc82b5108d0926124849909561104267873d0592333c3e9827c849312642558441099e0ad4164873d199e09243e9c6651bd1166e2cd8ecb0f111eee4d2893a8f1312642678e5314f228ec3adc2c923ed166e39d8ccb100621446b888b689cb110418c425d84520554128904d1ac5005e012801709ca126412e88d10956110426787470de6102c420425d893209742cd88d109561104267873b0e8e332c36e86f322d61d6c4058859110606d417a80b905aa03c41028fed02e23ac23adc4ab0882133c3a386f30e761b7416b92270eb60a1c441882701e209940b88fb68eb71d6c267459b91a212ac22089bd0b3509763c488d1093212ac22084cf0e76332c8b5825d0452202c42c8aad1ff1097626787470de61cfc34486a504520b3412e81c3244e1eec312880b104e39041788f6502aa358c71588da8f77133c3a386f3244e1cf4667823703863e923a1c22905e2047c87081b7059a3f043a1478989321e2446884ab0882133c39d8ccb22d6216440580b9028a21bc46e8d0b11911e2624c82d711a212ac220859b899e1d1c37990c910dd139600b859b09ca1f4c24c84411e9e1d1c37991b50baa1e24940882c8f1312642208f4f0e8e1bcc16d917d0452126422091b50b9614f43ea87bb0c4a0b3c47a85bd21061fc44148def0f123d9247ac499088246d42e6883c8f7712642208f4f0e8e1bcc89690b88b37139400b80250b361bc438f84af1249166e940883889cb005c01284e50f76126422091b50baa3d3c39d8cc505b62db42b787d5108a06d43cc859a8fab12642208ac08f9f33143ee47bb895e12641ec8f5b22ae1f5439d856f10a2332c34385e79aba200a272c7bb0fa6005c01284990f9e11047a787470de61cec66291b50b9a08a416682fb23ea1f7447a85bd0bce1f0484184e5101d23d62208625099219e422f8ad90d8221523e7c8f50932261422887cf23ea207c1148625059a2c542f389cc8f9f12bc3ee87cf0efd261616d8f4f16da1cec2b78cc50fba47d440f90d110a1260e71d8dee91eb12bc37887cf8e3e3d6a3ddc017004a126447a84410a7a12647a787470de60b6c5b6856f0f760b6c18082bf10ae1a1c40447bb89321eec3e788bc91eb12bc47a86f10e3e394c5fa8a6e924b2fd446048f585b60c0415f88ce8fa7005c01287d3093223c63db88628fa7430c25786f10e3e394c16d849905760c64224844114dd1f3e16d917a8f8316f48e047958baa3a323a2ca4b214e0d14030860120c90b4e0c387ce802f005c16988948e8716f47df90830bba375470542d38932009409c916d11a21104267873b19961c8c40591e701de0ad48ef82d3050a21648cd88dd21e2236c29b8827133e172c67388c8852708646134017804a005c4468499095e1104267873b0e1e331439e83d905262222080c17b239d005e257849902721d0c22084cf0e7633142cd8499095e1104267873d199e1cec387853d07b21f543f981010e8a1fc47c08809002e43c4403474580ba051413e4743827212bc24c880307b23d6c3ea873b10a2332c6b9909b10f51b4e82b8d188d6f01dc29b8826852718841c3857119fa39841e18405052619f2188c8bb107a0c4446c45d191023e04416459b8a7a368c3fb453d85ce479a299c855119a0ad440344d18272225215ac2e323cd08fe64a82b5156105b61ed84d282b3126c73a41578ae22be2023c2d91f050096012816d008e08fc26882f5017240cc81d80eb01ee03f429981591066055c3758ccf0a7a468c4599231116114f6023816d09a202e4819823f05ea40ec07580f701fa14cc0ac81570de21c7c2578bf5115114ce43a81b5182a081482a817119d63bc443044e58c4a0bbc0da82d115620e6635b80e2847f011c1cc8886804b05b4023839909a202e48198025110e05640ab86f10e3e4a1c2724159857a20ca0abcfed0816260a012c16d09a2009417a80b9207603f407b9033036a0b446958c15040a0764294823e804b13440b680b920661324023839914ce19ec299802502b214f420586f10e3e1d0c0ab89c7099d14f64c9898f132a260c25682d523c9056651a89890f6228ba012c2f5017240ec07e80f701d640cc0e181b51a563054102905502e2064c6758b5316fa01ec29e8f470bd61d1427e8159004a301229eca37142e3bc44f6453394ce13440b680b92066011c1cc8647237228cc85d8a0689cb299426944d18732376a265c66f0f950e6609c8047073223d402387fd228a011c7b088a687a340a468b91a287330e64023928687330e6402387fd008e05b4258892509a21cec39e8ccb1ae621d445783d100ba229c45988331f261ec445843d1999e249445988611f261ccc4584399808e4a1c02387fd115e1144269873b198a0d4e74488a684cf22a422488f082af1344269849b14d9011e1ec8046819b456c183404787a2033424c816d017240cc0ab80472462099c896829105aa3fb437586f1199e1c7c26884ad13ae269c742899885230a4443b84ad1f022202148c987130a12b48cc4267817235b407e80eb20660bd40da91d720aa0814675817104ce3bc414891bf10d90a4624c86eb0de2333c38f84d1095a3fa44fa4267893221dc2568e530e7a333c3e0404782ae03340b680b920660f44148804724f6) (ReplayFast.packedGroup 6 0x9ae24c84ab0882133c39d87470de61c3c20283d923ea09ac45e8a6b1049104605c8f2884d7215c914886c8333009400b8045030212642558441099e0bec264867b082209ac08f82f91a823d1c2928199036a3afc17d84c90cf635042b787470de61cec387840523ea22f412580a5046110460c08175895605d2202c7470de62204901886c872f09ac022431f893212ac22084cf0e76332c8b588088333009402281810332215c24c84ab08820b5c45e88d9070e4a34146828b1bce0f84463419989320094022818109561104267873d199e066442a8f3f109d066624c819884d70bec6ed41998956110426782d723c506060cc873d030106666678199119d092625687c2833312647f441819ac222da0bac2bf23350236566857f0a52429a022c249002e009404681810332223424c84ab0882133c3a087530e761c8c202882f0ba221c40788045112219847a3878511150116078855307b212642558441099e1cf439f86890d4a1d043a987090e761c8c36e853720e23e842e9859b04d604642078411008a148c0ba85010a6a11d423b8479063e0e5a2e8c2cf05f2047c313822921663d944488537102a17442cd8847037636c43f58dd50be6002a2e8cf59108e166e8918888880b126420241999bb6060609c8017011a09240cc827d03010a461638de9020d060600b82ed0302088e33491fa8303126422084ab099e1cf466792430932110425584cf0e7a333c39d8ccb23ce3d0c142859b044606041e682908447126422084ab099e1cf4667873b19960bb400c8ac50ba2088c74f83cd1179088e7c082230a6e20922e8c49923ce0a14255919b107d06660468249002e066413ec66523f9066601286d2811f1cf466788391d3e233a046c249002e009413e81390ba2223442e882f093212ac22084cf0e761c8c2a983d90e7e1a943a087530e7a1c2436e888922463814423808d011e02e46b680eb127642cc33088711e8e35042e5856f022e0464208826b0b3203640cc814284fb132413e813e8ba312644468405895611048b784ce84fb092400b863304f90c4629b87ee84fb009400b85e70956126413e91e7050a1104267873b052a45fc08e870f062217441c383cd0e5a0a4433485e30b9215bc1e1840518f917468cd88bc8623009400b85e7093209f48f382850ad6110425584cf0e76332c17686bb0ba20c448cd883f0aa614dc4128ac518ed179e36986650bcd1e2643380e11181179e36982cb1d9637a42f346d3900612c47ad873d199e3eac467418183021ffa2e8c499099e1cf466786d3079a490c8bf85d08da73ec445e46bb893212ac22084cf0e7a333c92182b524bd0a4e39d8ccb0525183616e920c8493092435d860d002e12640128ddb0f1222342558441099e1cec387887101e2254c17c811f0c4e1eec0da80b90da51eee1668739129605543dd4951859a189c33085bd0a123d9c2ac8f1692971ce424c888d09561104267873b0e7e1c3c352894b12a220524a9cd6d014a44bc4448be5049615bc8f84789802e376c17c811f0c4e00943c487d5836a02e43698d6c8f13009452380171bb60b3424c8739111a12ac267873b0e7e1c3c35287d50f12252e07580f11ada268c0528ff514111f5624c84ab099e1cfc34486a50e761b743ea80f112a2252c4ae82dd1f4241c471b80d70b563bca4a8c11900d22bf23eaca0d0a6e254a3ddd00f034d1e2608c80691dc1183609c805d0f1218343fb80f1004a041c1ec8bd68d77092400b80250f76126444687d5095611040da82f7099e1cf4667887122fe1fe408f80b91ada08144c380610d7643823eac499111a12ac22087d5099e1cec39e86dd0e46333c43880f1130e25443308f470b96339c4c289de92a312642558441099e21c4078873f0d4a1cec36e87d50e720464034898913c614dc0d68950931303c44c285d31121261666c82dd108d1eee1248789002e18cc09c84990956110413e91e722fe0a148cd88808f13009409c8ecb0bcf3d6c39d8ccb0bcd09f624c84410956133c39e8ccf04f9183624c8441056a3a5a149c8b71ae2200a124c0170c4e13241248229052601747fc813e85270a4c1248025111a08a4166801705e61e24085860d023e3f0429988910a6e2052299c22905e614ca3c4c499088212ac267873d199e08a4166860d0506224c2a790230c5d183624c87d48507055431382cd1eca06dc1798229023e3f040b0815f192237547b982831ad914ce6b18c3b0be6060c6a54293849214cc24c84410956133c39e8ccf0452005c31981390b361fcc40483d90a9e0a4c3178fb90fdd166e24c84ab23ce0ad4142919b10ad14ce1248017004a1d6c09c85330f1212c43dd45338932009442888cd08a214cc8a088028a6700944668451002e0bcc0758e0b0b96214439f868904521264299860d07b20a4c2d58d63103d092612480250b36223424c84410956133c39e873b1996261405280b91b3a1fe24c2cccf028a261a2cdc249002e00942cd8139002e18cc24c84410956133c39e8ccf0e76332c0da82c905e609f46ce80a5040a494c0c28c15156608bc35a459b8b3604e4765459b89321e2439e8ccf059247dc56d8633119d092600b80250492166c24c84ab0882133c39e8ccf049204e44c290b3130f217485f8892930b092409c885d127712642558441099e1cf438d889111ea)) (q (ReplayFast.packedGroup 6 0x472a2e8c2210436253a2a1c5730a85169e2598ec88b370b3c61045438efa1b343bd86e11ca914ce1e784bb1251140684180ce89ff32447ab44f9837230ea24cd02d1c0511de2c78c78882306d41779212880b05540c181a88513001405f427d986e2d341c98c4684d7199c76641818bc234b20bbc27d04760664144824b002e0604255826b0cc23c447a384950b96007c39d872302ed09ae135818104fa099c11d824b002e00944578887080a104410f8832882311d410d884a880b174c0788441095632dc18f86e908ce336a13ecddb04cf08ec0cc827d049506660c08a670332005c13588b1003e1d1c3798017237e221a0ccc199047647fc1254199802e009413388ab04d6299c00f87470de61cec36e88af0332221a135c017051221d2133c13914ce009400b828908222854534845122fe09aa0bbc87502ee22a211dc2890496005c01284050476099c33081391e8e172c455886110ea221c07892031dde33ba133c4050512005c01284991156218443a8227110e0b5490186e904ce22ba149c29308ce45fa133c6dd1c6d08ee1448025002e08ec25582670ff908ee50a892713d608ec531440594ce11dc14480170302007c3a386f30272221c20291bf10e911de1448017004a299c455841188821ff48bf88748513092c00b828908ee42cc27c84110c4e0b3c7b28665154e3d1c2a385f3192230ec93b850f1f3913e6144824b08ee42cc00b8499082322bc4438411250e4572208c221043e086c40c88330822212a24cc24b002e0094264866514ca117c0738bbb08f3218407088a888ef0a242648477027e092c332801888ef0a241258017004a22ac3fe8861239a221c1ecc2cb0fa50a261258627002e009453382891156007c39d873d0e8e332c66786f31162221c8b587fd023e0f648d191ad10661b0442543d99162218468588a8879b03ac81f43978bc63dcc80885290452047c179862706cd0c7e2288cf0851304e45338025002e22ac00f873d199e0a2445887fd23460ad4419805d10950a265338025002e22ac00f873d199e092c00b88b10512468c457875b106509ae09c89268497092c00b88b28497092c1358017004a0c7c43a828d888212bc17085d5051a119c7a543358b96339a135c335072e1104125826b002e0f3417883d9059e08a44439145238647448da43d9895e005c4438861057641b42b888a6879b110425783cd0f82035c3fe80ef05ce3f0a1e6c7fd110e473443043978496005c8a2801f0e76331445785cd0f4e33f451743358496005c012831f9462422c3db8a5a849704e4125426b94ce009400b88ab003e1cf4220826b1162333c18f888684d704e4135431f85b61e7c877858916d90a4e16f85d30c950a366d180f10f290a2e0dd801a851322c421f88608497060400b9145049509ae0c0801714ce092e00f873b19961ff432488b28303009400b88aa82ef03c4673417585760bf2047c2c91bd101ae113860c808b03c4077890a806f0b3408f82f1045239fc84182531f823efc12285dd1305007e255905e802f005c047801f0cc200dc022802500d60af41cb90b31a8215bc0ba844107b2154c27c4175916e21ec25691951ca501ae3308499107220d425583cd1ca61aa439d87470fe21b7437990b31e8e20b42e582d501e233ec7f6401f806e011400b802502ee12642558441099e1d1c379840b093212ac22084cf0e76332c8b587470de61cfc352873d0e121c3c3f88835107a0e1c1e6915d02ea20a48fa80b91ada03ac08b81190b1a007c1e683870956092c1e1804b066a01ac348869d015a01ec2c98e0482eb12ac22084cf0e8e1bcc39e8175051a0a2c33e83e1106d05de4668839116e0f3493d417585ae1da4946883c811f00dc0228499004a023c2558441099e1cf43a38ccf0de60c147f4821f107d023e45b84ad011e394a01bc025002e011417d8175093213240c084ab0882133c3a386f3006e05dc09f82f92166438c4a8927882ef126422084ab099e1cec665916b0e8e1bcc39e871b05a20b5c91390c9043632dc0bb82f92166254442d417790021fd43fb825d0fdd00de24c8025002e01140ba8181088212ac26787470de61cec36e817723ea0e5c08f82f9006e11d442a880f04d60664422426b85a20c7a01bc397023e009400b804502ea06040bb82d104d606d435a8037017202ee17c80d11ad900de08f82d10d6a06d426382f91a9a08bc7ea903d19ea076c01b91f301764282135c499088212ac267873d0e36210c42a88f5109d066616a87df1fd905de24c84410956133c39d87470de61c3c36482d7244e0f6493a838704361f0c2ba8ff522ba43ec65b8289078602a427f81f5066a05da0c0c181033209ac87188508333198416881e50332047c17c84c7216625442d387891755066676582931eb506061ec8181033209ac428847585f2047c31387d4863f08a47e0853284d73b2c4288f5b0e761d1c665870f0de647d440188b7103e32e4535887a8333086c8ae88cc8303060416b82d505b2200c43d8851017205120c0d0eb22e623320bac045002e189c24c8025030212ac22084cf0e761cfc3a38ccb0dba1a94379916b033205d413582cd063e06d44048ff91eca089444091f505aa03c41328825023205c40348e80863f0b3424c84ab0882133c3a386f3063e0be442b9227250620942f185431ee5) (ReplayFast.packedGroup 6 0x3e741f544059af2030409b43d991a6000c0798535113e01dc770430181e6000c09f805d000604fc18080f3091613e41ec878d0f52179470781d7020e24545ea8b3d178a10141c98bd687b303cc180813f091618cc00183d909f30b440aa830b054a13e4675448b800604fc18080f30a1219bc33283d990fa122c47b8941127e0f644734509a3d6055427cc0c5035d0fae6758f0507d6358a245c8d31c6a235a205c52509f50c0609f80f300060064878830101d110164dd821912c10c0611484051cb613e46b141f58ba226b410c895a82c712142458741236103ce18082fd027203cc17584f681e70bf4001830102c603cc4ed8a01120a38d450186650cba27f421d89f881e703cc0b181f481e7058c180800305fa199432e88d310fa201407988ca82c7000c17e83010baa0bac0da8145016e2acc168841111ae35340b18187201a20120fac8d703ea21f2180c2fd027222b44298805154a22e217ec88f10d2000c20585430bbe142443e8a2b036a04fc3cc80b905ea08140b889e905ea0aec1808ef10dd203c417e8cc5212a29da2a1c40b0a12150c33c887d027e000c0da879901720bd46818775040a31f44f48a9a8a87102c284887d10d2102c17b8003036a04fc05c8d6d040a03ac299c1711de1142600187bd0289102e205888e810f124c31d80868817102c43443cb87962a12205c85301ce086c8608b9887b32bec10c85428797110c54642fd81d603c481d8a9685e30b9c2e68f6e852f15bc7f2425f81663b92108d0530fd907d64028ff311a507360838bdc820322b445c83cb113d000e00181390201000e001883a81ff08748c24003900a03fc09f80030e9e0bac27b88d711a638d443e40ff827e0ba427b874f01fe395c074c0e911a503fe00188d681d314dc410400382020bb433291fb0005037e25387eb0d2203a48b24003907603fc253800301be07344f0890513b6416c39b850913fa1c242d585b50d5a28043449070839b04fc40284a719aa12a482d887d11961d3c55085d30b6a234a080c003111d03fe001880510d2037c44788ad10fa19941768533117212ec55085cb09da196c2bc847d1d82441c39b40df80060f64447400390763f843ca91e901be000c10f8fe1020222b425385b501fe0b3c3ad8fd908161ba437586ed0dba1b14352868910fa234c4658091a0e2024417840ff8b6a21f446988691fda1bac36b81cc81230b5471b82970121037e0018fe101be26ac8be86e9043e235c429825f10f9037e07f91e9000626ac10f8fe103ea0bf437486ed0d921a942538f111356087c3da885310fa234c3cf88b90aea029405380a9042235b407585351186036e22681170232037c06d892285e316ac8b241f581fe129c8f484c7023e087c31281f50cc248c47a38d41216e039c29285a31b6e0e2431e874d0c2235b4061910c83eb000c4d5821f1fc20bf437586d710fa21a446981cd8f8e230a07fc101115902467d08e3701ae08943d040039fc247a408088ad000602443ca40dd817205ec71490ff239e03660de8d0681230bc408f821f098e036404882cf045236c406e83050c72153411482cf0c4a1bac362904481bb129c8b2923b0b8215ec6ec4091843e024418240d9817235b41788fd91e8e0a7c13b820481231bb435285d9017235b407590331196234c43484432182045a001d1e90006087c7f0859905ae45f437486c90f4e02948198784800747a42638101115a3f84001865f059e189425384c7023e2c040e08493004203fc07a83e8804307042538d6d1ef203042ab83ae800742cc10f87b510a621a446982d703661da437486eb0dda1b2436286a511721e7c2ba80a7014a02a40fa90331ada232c0758443022e046406e80d90cfe000c34986970122073429a80208a13142448247b9859e45e467b40e9859e0bdc2e080e88f4f40dc6cf8a7e8f0b235c86287848f3f214c6cf88b88cbf346c32f479591ae35ec45c478591ae2a7c429475b8eb6155c2ae9237205e16e4392475b894e45947a6923b0b8215ec8d540e98b7203a46898d4b1c1a061c61d47538256332c374917c81d3129c0748e0d19211d3e4299047117116d617b8661216e1d3c6e2829d0b6a344c70684fa8b6b19842da8d5a8e9f13bc2bd90f68e1344244ed46918aae15746484599857a27446bd89c48a13268482389f084d3157491d41019076154c10f810111ae1d3c45c410b8dd211c489041018202198408591e924620be47a38d410b96198410f82bd0c4a166428482cf0b7a14fc78b850f0b96232c43e88c301e20b5421e82fd0dd21bb436e86a504d2045c11280d704a1166610f886911961f8c43e410ba166042c91a8805043e0b6443487091195040641d86911bd6040440284c7043e154c205887d0dd21bbc36e875311720f3c891859910a615bc05c8d511ada172c7c591ce820320ec6f588d3043e154c18286ef0ea622e440283cf2246166429b88530ade040441046918d22235a3a0c0e90cb51c2666b8f508db30a8c369c2ab045a295235dc54f04420bfa354c6391f311a7655f89728d231ee441d88b9043e1d3a2efc6610bbd052616881b503b633d417b8627017a05840a4857b0af233a42428dec8bcf0bcc86e453390a620ec29988b88bbf0bdc2ef847d0db2196c2bc90508bab06d417b82d1028a03045598cf5249a353481e8d13030e))))) (q (q (q (ReplayFast.packedGroup 6 0x2c040ac8447004102a61e98575042a43ea053c1bf027248cc444882f0f3622444458871060e085416e85370e761cfc36486a51b3e029405380a90a6a35b407580da8497092c44941bf827206fc4498139049722243a8882e847703c42e9840e842703c42e98cdb0e750236046854707f5079e17c811f1a823d1c5668525037232f20e0c3bd1c6104ce01b81390496225409981c11122222c24b82e50da222220e0c4a7112a0b949119179105e153444482151ce504ce449889511161124444849b026505662479040806f00dc42181590fd200dc4314159806e08ec0ac81c105ae00dc0f3886b10ce198410d84ab10c621947ec83d3092e0ae46b541e7a46221aa0e0c03710da126c15f840510c5056601b886f05ae218c432857713cd00de01b815902ee11440e081e7109e125c109885109560c7c10f8221105211ec4074213861e057c422884d10520b54256929483cf070417d84c910b2213c24b89bf057a084c41441c190ae0afc0e08851095607863ec884e83830c0c42b82bf09360c3c42282d5251a12b44264199850607720acc03710aa056442884ab088207040cc885703ce3ffc422873d072e333c8d1882883830564428884d247a355c6af41598ce2056491888570f7e126c378871f060e21320acc859109e125c3db884c812311244274037806e05dc0ac83eb08a202442b1853b0b56086c8ae830507961bac6fd84970e360c74722831e81230b3c0f08fd9094e131c313811f04360244580865f00420704223c0f5202d024618286ed0d121a9437586c50dd21b748ae83d3116e21dc048883487d70784228815902be086c1678fd9094e0be431382d7023e457418286e90dd61bb437886c50d4a1c7c1e5844708e211cc2568835057a06cc3718225056e00840e080eb01ee03f408b87ed01ae1e841d743cb87a622d20acc1e105f61324302867b1e8e172c16b82fd043644b40ac91371c5e0bfc2a8883685fb02841668f471a82149488a41e18496078417d8605099219e479e816d05ae0bf442088c9057a125c94642fd85fa125c41b87e511690bf616b928d250a0af42bb883483c3181416b816d0fd20f2a0b6c4af095a22fa01bc16d006d066616782f90b7a19844a8819882db05dc0b683eb05fa02842b18fdd07b2057c4668823003e359c913415f8a7602842b18fdd03c217041678fd9098e0be4719815f1ee5078605090ec82bf02842b182cf03c2057c5c59115036e149c27c43eb82da06fc8a482d7043622ec25683d307b235aa0dfc2cf0b7a19840ccc63f1a823f643c1416d833206fc16682f90c4e0bec08f84c902da19ec6a08f470a4a3e447a38d410a4a028418785eb0e72156c7ee887f2032208a0b6c3eb02da126c8d686f10e3e139600f8307116d05b624d82d7043646b417f86f10a9a1c7c18380b5116a05b444c44599ef618320b6c44502d90fae1cb8881043632dc378871f041b44dc18388bc837f0b5c896913702b2086c0df8d69095a39d441a41bf889239d441b4159a26e44b416b821b118e11246b484ad117902d688b85e108b2413c0588d6d01fa1fb41d6832518860e2c6b281bf075e08342bf40b1816a02c43f68fe2806f056401b4213894e158c3dc415982b20bec26482130cf23cf40bb4213a44605da0acc15902ee0bec26484a70f7221042a682130ed222fc37783d30aea33fa0acc159095e452454f4159859e16f40bb911f0a9a12bc16b821b153e39cc1f5403782b2139446e88db09361424468801f03ce1cf401b88828a13237424d8671110646fc378871f060e22fa27cc347188610d41f280b089cb161c25788bd1c8e1dfc38f8bf5118d12662248a9282b30b5c272849902b1139641f8841106a126c2bb8b6d089220da0acc15911b912663b487cf0dd10c0e42b830310b1122e24d886c880b12b41e987c287d70af441a43d9892e23121e5c8bb23ca22f2180c49b1cea25ea17ec2f912a100de905803683d3129c3e541e789560b5415f849b09c9049e08e80ed03ce049c0f581e90dbd08d616c823485130b0c30f899c82ab05540fac36b0d19062e89a8359165105565928b2e81e7001c144402980ea01bc00d400380060b4401480a10ac633d4079920902a906266258597193105568098581185a31d42ca8c6881e700a425380030a76158c050813f01e62e2c0ee82ab054a06dc17e92230916093c73e83af091a13e42028dd5079503ce001813f00520b44050856319ea07740798fdd050607d41ec40f380060b4401480a10a76158c67a813f1e7a19840ee85131db6171c88a859f1ee500a600182d10c4a03cc180811f005206d43cc80b905ea46747c38fc7040a02f404e8c150a5205f4030903d23e6126423e916480530c0409c802881d3444c5758b8d02222b82014c0e902aa000c07983010e8607d42de82d1104214240148e0f066216ec2af847d03b60a941f5402980060b44079815501d20c043a185bd03ea214c410887d02e614242a18c0d1a46062c0c48f7d00c22c1c6178c23178a2e6461280291861150e07280111d511426002809d02be06240ec82ab04b200bc5794405823e438427c81b718850f2e2fe845f079610145128c711b2228a227cc0d5016204da245c09d1ee910162fe8a9b08be0f2c63843eb83ba390c04e840487b31ce46068fb310f903a60748155800603cc0aa83d90b7a) (q (ReplayFast.packedGroup 6 0x2032227c51f210e034615580d0888f452c784878687ab2bf457a874909020df21cbc20f1e9e258a00ec13900390dee123916486230b1c847420f8e76331453888bf092e0e5a012c82707aa208a00ec20f003a009411b808d06220dec222c0b905ea34948e783bb840a340c680852705610dee264867b017222dc54282e486b702e417a811f036a0b3434380a11f0e3f1a188c20f004a132422f4213a34e41ba0b2c4891e420eaa012c4c90cf608dc04680b905ea009481d903301fa03dc3f68163068e084c34781650e9231cc528926b005206720b2c4c90cf605945288c72842708dc04680250fda058c264841d04250a160da82cd1e0d084e2318165864a00a41be401d841e08dc04684c90cf60074142847502ca02e46b68f470692084c54382e59712324c1dc8c9e842708dc04684c9041e19ec00e845e82cb29ec51d8433132d02b67ce8204803b02e46b68f47069235042bc82f503ca009420f902f01fa03dc1c884fd0fda058c1a3801d064e05940568a5100520dea056cf471ada107c092872b17122d846448c0b009601ec056869f1a3a1a6437e8623012646a41ad420f82ee084c1678237011a02e426484a7041e19e43dc88b70c822a1422f8557171230ec1728c9e841f084c11b808d041e0bf625391651e9a17042dc8c3b1a260c42107c0b91ada0b3c7ec84c705ea18e42ae8557077615ec7b98dd90a5a147c10782ab05f90eee1678fd90c7215742ab80b91ada129c27d822d05fa027c28f86911f1e1234063803307550c467b983038a5a473a17ecd7904a9084e11b808d01720bd4012903b0eb603f407b87ed02c60d1c109843714a201d47744213899219e41098c7285cb0eec1dc8caf0a4e324a109c2f50172009481d80f701fa1fb40b183470992118c03a80c682c706ec6b2415f89d6139c301408d8606057c01b802102ee02340998163056a126c24b82fd04260b9217ec2b5092e126c0bb808d026647fc54990151441084e16391f682c705dc0af8021006e0c0c046813302c611041258ac11015058e8ff808d82ee058c1718f51056a1ac43bf808d042509760f088bc811b125c89b808d0fba2322109c16307fa041c1718f510d621dfc15a8497093603bc22083fd0992117c5f782130cca08ec7fd8a908477066472f8a2284272a3c0cc8a2082c70bf416381630936007c39e871b199e468c10987f11002201c12e83108427126c00f873b0e460ff4264845f0882041c109891101e22f62109c44109560f84403823b0fed058e0bb8213101202361768627058e129c33281631d82023434884ec84270ff4264845f02ee11042558107088a092c4a189351232007c1f08212888b110425392090cca3b045f7854d01e223b4054890e87d71ba48fa4303806e00840af8303088a0fac40182851c9a22da1f5c80302ee48241f5829303c22b0453e40178722005a222c021006e0c0c202c4051005103e54c91db144d101641c9047116d0e5e45d8877242e3b72181c15f06060e5c01b41bf896245fc43c882d037e21ca1edd13722fe22021cbc39707b610143d69290880b126c17184b11da6133c055873b13720ba41148fc5117d0f6e20283db015612c414984cf0e7633143ee88be87b70f6c202c40508920b92202c02507d704cc90b87ab24310f6e17182931da50e5e389839707b602ac90b849b05c6361c075878b13710f6e1cb871305c6126c7698e4d242d0ece1e988bc872f00942618cd50e260b8c89b83970156485c6c3917f01d61e2c50d43979da643e41e99216869f06747f78f9720f50c7e2ba857312610c0e0af803700420c0c38980250266092c405830f95821124400430382be00dc0108303061e009412588070fe2202405087ff0a6e0c1c3f7873d1fba333c55a9250861f0c0c40487510ffd0c0e01284a720b60bf688d86830ffe202c40083d3092e459a172ca730f562a4a149c49711921eac45a4217947a28fc51c821713150a4624b8800850b126c46742838fe2468c404424b8936125c49a41f788922b020f3c6af19961b3437481f683c335c41e98ed883830f4c1ed8920837f111424d91a307b6393a0b9c497109d02461f080ef0892125c258811d07a61334709873b0e7a0a5466587230cfa07046ce40379086008401b815f04ce04cc8ff87f30122215c24d84b1099e05cc39d82e9089d05ce3f988572402211201bc02102be21543f9803708a205cc17482290962213c42c918f1d0505ce4228e3510b100de13387f308a213240df84b108a205cc8bf8857108a00dc14291e71b0e49c442841bf858e129c332905b0d020a4422f8bef01de03b44d48691149506660778451052505ce24d84971395057e0108dda82b3087c4144133894e132a01bc1e110a9008609c8021006e211a010c139004200dc42e40db86360ecc57e40b5906a0d3c45e4021826600dc01040a7912620bc445888d2346345c21c4021814e00842648139059a05dc05a81e70cf602842b18fdd033248cc06d40b582be19ec17e40a7827248cc01080b5072e029c06dc88910e2223440a8575060e0b74078817304321cec36486dd08b102d61cb87391f6d029e09c8d7f02ee008432783d3222e15bc1cb87390272029c2a690fb04323edc40a40a7814204e47ee80b5102a14e4442402182ee029c263865f02720c3c11482f90c4e047c12582cf094e) (ReplayFast.packedGroup 6 0xbf617e8f21075909a627384e904d1096611b808d0016132433c82c705d6016c2318673094e07a412c832721120c0c190432785d6097c115802907a909661758259060736141ea41e9846e023400584c90cf20b1c175805b0ce6129c8b883111d061cec39e8cc50e3604c418181e9055642242d58321063a0c9494b83f88643383431c85b918760ea46d383ad067a1234060903108690c0e00583110ade0c0a188c95512d225ac71a88e4860745c4741873b198a04c475d882684b3340c12c816b05fa0df4061806f018a41541d68d831f390bf619e8f33051713542be4259813e01d41d68edf06f9016e6d290870556016c82c421385ee08a48578b0102f61fac80e81bb001a412a08ac11501de245c0788735123504c609888e283d3332c8638956826310a4474407182fa01c40d640fb955a24ca07ac54f0735002e0058176817711fc73840a785623e22005c0f5014e08dc04680b91ada0bd40058f951a82344c7fe91dd0a3e35e47ed835b0176416414f9086814f08dc04680a7045207a47ac813101f507a600580f503d208dc046811f014e325433884c905ea116462282291d2634a405c8abb1866067c12c845d0c3a1dac2df8213198e093407b80c520fa01e212ccd37034b12041be8165818a3c220afcdb1055d04262b383ac81ef03dc0d18aaa81ef2ffc58840a7846e02341ad8109046e023426480f5062202e400581e9226e0bd408f815b01ee057c30e8617086e11742e58077035a05c4053912d236a220c46880f121c9057e0ad81e90b7e16dc10980fd02fe0ac430184fb0c36117403b817d0c5627040d7809b049a378a07ec1ad0352031403b914e81ef02e417a903b01fa03dc1a387ed02c5056e0398780826f1f4458f4109846e02341ad8237011a02e417a800b01ea0694084813708fa40ec0f484c90c3a185c22e815f02b61d242968165031e12046d582568213187430b841f02be147c08441a5801616dc2df8237011a02e407a82f50992069481d8259086e1f6c30d86030a5a3fbc712819c84b308dc04680b905ea069409b84a92076002c2d580f5027207a489b84cf0e7a1d1c66786f3014e44b47f6913d217228b20adc237011a0814155829f02b5069611b808d001616fc05c82f5034a01840c7852904b2147c6a3816b12ce082a12cc00b01ea07a411b808d034a01840c784ef20de03dc3f682f50172058c1a3907d046e023405c80c6834b08dc04680b905ea069411b8db90119069611b808d05ea02e400585bf01ea07a411b808d20b20aac0adc34f08b104266bc91c681eb002c11b808d099202e409c835b021208a4749815b098e40e480885e701ea05ec2bc90250fda0abc6b28dd5018e3c24800415b84520d6c33b82cf094e1ee406e86a88213042411b808d017206946b6800b238a0d6c17a8213234e159c83182fd20b20aac14f82591af236b401780c6821308dc04681a51e9a002c0ad80b91ada0bf42d18f731a2616dc81082330c320424731828a85fb3f6c1f78f3682b708dc04682f5017206946b69059053e002c1ad844f1e9a35b417a9021064203f407b857b1a26056c73483270a2d0b96741889a834b08dc04684c9027219dc25382e5088a0bd43dc855d01721b4c00585bd059e0d6c35491c304a6420c17e8e7901720bf452784c908ba18646e491cf034a2c241818c65076e283a181cbed0b162f9217ec0771e4a2702172c237011a0bd426481390cee0b3c25387b90aba02e4369800b238640ea145c2f5023e189c05d82b71ada47c430a81fb1e7206b207dc0fb2151056e1459054826b2f942048c8a801708dc04680b9001500763f5817b0ec60822005c237011a0bf4005801d07fa04d46b68445215217f41fe84c908be443c2474135846e023417a801d07fa002c26482fd01f6034428f845f221e04d46bc8d411e8e15ec7c285ff0b3e350456e8ff904aa0b3c6868cad230e327a07dc17b1c5203ec07a81bb02b6006a09ac17705fa00741fe910f0992117c11b808d095604d489b84cf221e132422f844505ca083a10bcd2507760822005c237011a02e410b8d6d05fa3d1c11b808d1a8215e400e83fd017615ec3138ff905ea34cc102829f210e002c1d08176842f08dc04680b902ee08dc0468489003a0ff4222830302720bf41ad8216891f2fbc64984091961085e25583fd0992117c887843917de324c172873b0812085c6629163117d12260bb8303046e023417a835b09120a7c102806120aa03d43f68163018e375483e8f09005e084c12b4489846e023400e83fd05fa0c0c1d0c35b05ea047c264845f221e113c56e822901f603d449987ed0376031c6ea907d1e1200bc109825886070bf400e83fd046e0234264845f221e05dc09ac2cf0c4a0ff417a81e5094e1a043208557088a16e461d8c930a320e8409a813717de10246588655060504d608f81348743324c5c4839d074246245b082e500f636fa17ec2fd02ed02ee1558229017510e621c83cb09a50bf611b808d099204e433c82fd0e2111d6801858d0b2632aa17ec131003a0ff411b808d099204e433d867908ea037c17a80d10a3e0b3c6bc8d3105f911d611b808d017208dc0468139003a0ff423a447b8062031a23ac4c90cf235b433d82cf05ea0d6c17e844f04521aa20adc15b2102259a239c6270c4a19ca238c17f03591166412881b0f62))) (q (q (ReplayFast.packedGroup 6 0x2b405384b101be468c3b3877119961c7c89f8bf51445037e24c83da815b00748108237011a02b4053cc450bd2029c27d862b034902b603891371ec202b48d182c50aa21d9c2798ccb089244fc50c40ad87b6112453940a7858e16fc922409f80161fc4038800b06422022038c177003a04cc0058dda803b05dc264800b027e08dc04682eb058e0074185404180da00a406380b70082006a036c1bb01660e2c04d808880b702dc369402589563b2a00ec01d004a08a4528910f099211cc11b808d00b61d6c93385f50cf61fac8538a4b058e49ac0fd9087126601d454e405ba21e002c88d84c908e608dc04686790ce6486472b8258804b002c00e8a51221e13242398237011a009403b805b0eb6095c33d405b94a201dc11b808d221e10dc26484730cf219cc16382eb094e09a4238807100da38342fd85a505fa48ea012ca51221e10dc264926b00b60bdc3ad867b05ca00941ea80c3018a04247849005015900961ea90050049016e33c8673058e0bac134805b004a0f543a490050a5a10c2012cafd063601d40b5401d814e002c11b808d003a0bdc012809f01be05ec80e83451d4e2acc109409f804a08a411b808d003a0bdc26480a708be11cc005809f0cf60b1c08a85ed0be60c0c22c914b018a3c240848252813f0074264800b1e1d009611b808d003a002c26480251e1e19ec163809f02ba03f40be815b1e6e031408480c302c6052c12941099b0614441d640fd82ba06a204fc4c9046e023400580a7003a0094787867b058e0bdc23980fd02fa027c5598109016607e40ad8de2813f08dc0468ef5001644dc0c3873d0992117c04f80c50262063c19781bf1f7a228a0c7c237011a3bd41c0410982fa27040b18ab302b6378c19781bd021103f60128d97046e023400e80250016132478782091a1a03f20c3c4391d96133a012c237011a007417b84c9014e117c0058f0f004a063c06180c5200e4014784911d1f390096053801d0992002c78784c908be063c062844708b100762648673094e19e411b808d014e002c012818702f6365c00e418784520b1c84485b9022a17e40c38279068a421a08ac229058e1d12036c269094e01c42388e0d09f630ec11688f30a020952012c025014e17f4264867304d2129c33c8237011a0bac16384730016056c0f48069018601b403b80c5042e058c559832f02960eb41d58db11b060e142468f9b04a6095427d8b4901ae14c42b781c1022a125c1ec823b11810456005916d046e0234267873b0e7e33148a186a5022a103a0e0c5fd22da132422f829104fe133c0e0873b041e2b1c5648c9d0b4e244a0f4c1af035a05f40bf8ab303d2097c1584025814e132433c8237011a0bac163800b0ce6117c012914b018603148038447055607ec3548474804b0c4424b839707a60092158c15b035a006c0a58de302fe36c415883e711e504c66678282814f13242398237011a04c43ad867b058e029c9339025156624ca053c237011a04c4264875b0cf611cc00580a7064e118c17282c709861d6c0ad8257018601b40628ce502c6052c00d83e5085610b491f904a864f029c11b808d026213243ad867b08e601dc12b43218f621ffa181c5c3198e3ebc785825284af0b1c17b815b1e6e06b40be8ab304ae08b40a58d1304bd095e17282f7198e0adc2f581fb1491029e11b808d026213243ad867b05ca029c2318459229603148028446831f452c22c40a7814e0c8c11b808d026213243ad867b05ca063c1158321075a360c287825701ca01d4181432189d213ac06287ed067e45620c7c32309d6132433d82c71f5e36ac0c783211f320eb406283028643144c18d8458814f08dc046800b099204c43ad867b058e0bdc02d82e50986029c5248d1307c610bc1908462814f0bdc32885eb014d0c8611b808d00160b1c17b805b09861d6c5248d1307c610bc21a837506070f5422c42e58af617c45244131899219cc33c8237011a11cc0988259136605ec6cb4259845209a425382eb058e1aa484485b9034a17dc66384fb0242124426a83af0e96386a0d2c22905d60b1c85381871566331a098c237011a132433c82eb04b20694098867304d2129c163800b02b60cbc17280c300da03140b183ad0756052c6c1825304aa2d2491f82091a123b52172c4c90ce609a411b808d0cf2056c19784a705d60b1c239800b24b206b40d78fbd02fa05fc55981e904be38340a5801b187613ec12a83e50b5248fc21685cb09520b9439d8cc5121a19345298fd3142104c60058237011a04c48a580c3018a3c248038447186a259a098d17106223a0c39d8cc502621a7441341a584b213243398269094e19e411b808d05d60b1c23981a500ee11c40388e0d1bda30ec27d872507c60bf655983830702109413641e99a0634e41bd8cc6834b09642648679046e023417582c70016016c0f482fd0862452c0d28f3b06350bf63a48afd018a111a12cc4c908c619cc13484a70cf208dc04682eb058e11cc12c807708e201c47068ded187613ec11683e30b522acc20c826d0bde13242318f3506f909fe148827f126d01c603b84711a0634e42be82b1071213541d78325013606bc0388c671bc5096626484630ce609a42538679058e11cc11b808d04b208a435482fd1c1a37b40c385f7214d0bf611482c705fa0c94843906504f2292c78181fb04e1) (ReplayFast.packedGroup 6 0x47d414e88790376207208bc08f022a02e46b680eb002e05dc2da88bd226e231c183844901c2355208ac05b0576045424d8b63109e22d41e58248822b045402d817704f2083208ac08f00b605dc00b862d246209e414281151249016e0bb8017004a045c012805b0ff202d400b8605004a191c330923105fa223202dc02502ee005c02d8847022f16d405ac89316c6222a02dc0250445010e89b804316c610cc41b4043917a033441f402b8436352200bc01707b200ac0bb805b046e010c0c7883d019a22ea021c01707b200ac15d892f100e0b6418a83188057005c0128890802f023c02d823702ee063c00b802b07960aec22880e10b6202d42378e590e42165c3eb402b857611448b984d322ba0a3c39e86d71fee087c41b4017804a005c012915e802f0b94228801709a6222c417873d0e7e16c416085370dae1c6c35282430dca045c08d815106d200ac0218e08831f0b4405085630a7633d43978edb0afe3dcc2cf85c70a26077205ac49705762fd418c873d051e1b5c120409184ae200202dc05b01222d8c462409180b6126c01284511d8a1dc43b9871f0de6133c26984ad1112165c182405b91b200942648451016a233c047809100b602e46b6841f0cf631ca048c02501222c8c45e885705ae0f4c8b940b58122009459191cd10120a1405c83b322e6457416a821f04422204118883e81230094449408f9bb60096047817702720094050801d241202448d780b509161fd443591db10b502d6012808f02ee02840da82c903be153409c80b509360b0c31a923906f502d6047813902ee009490480a101222acc16482ed0c4e06d415b82250766220440488d922ea42ac39d409185da02a42bd82d2804b18cc00580250e2602d42458091003f063c0e7801e831f002c4be87b113dd024605a813900160094389890913ea27fc04889fa816b009438980b509362d8c272873d199e468c41b40b58e260c7c46740258016009409c80b50622063c11c83d1034908e61e989f4816b009400580b5034a45d40e7c73d199e468c41541a5801625fc3d889f2816b09a4012c139004a0ecc1e9837a804b04e4012835b125e0692012c025011e04e4176880911b212c48ba873b199644fc44085f50a6e267c22c4025827200941cb88ce804b04e4012844109a61cf405a8ccf0506024446381a586b6464441e4199834a23aa054c1b505923444559924a811f023c16586650332008401b8177011a335479e8681098615340548903064e25f2054c441015211040f08862815323fc05488ea8333023c0cc83c902ed0666133808f0cca33542618f3d05da0d3c27b808f04ce199416586810a9a3cf422081990fe61ffc05487f08333073c42a81991bd221120e7c11d08820ad417181e108d63d4445d88350d564404160821503661b148748239039d023e046808f004200dc3fa886d0f5a218a047c08f04ba0984389885102721c4c40187ad116d098609c825d04c20dea1cbc8cd0a92200a1bdc8bb0a921ffa130c49b07a60d6c42a8e4d100d097604788cf10ae04e438988d908a20972047c13906f6126c00f837b0936098433484410e7a333c8d183970fe620a48bf808f10890e5e39e8ccf056a46bc141426184c20dee42b81390882097612e880886b7334c7624261893610fc130434f880a21421a3c05502090c9e82389ee864315bc6c7431f827222f44048091118d0c461e988fe86072774823897885fb02344238891112a217422081771e7a20bc44490470ff23ff47a388710b96222c07882dd219e1a8c66c419b977e066c5de42e581c2222a158c82f10ba053c40a428582ee008413c8441087109e615d873d0e8e1b5c37990c9060a0a3c16b810910ae028413c427f8ac637ea13cc56303ba426429d42758142158c1688cf484d3002c4364261900e0ad442a425984b2110425584cf0e8e1bcc29e90c30ff1096644a91cd1015095e2558bf5092e16c46e98ece847b125c46442239112457c726857508d2088a11dc49b10c6428c18341498c4e0bdc10980bd029223842af86d91566338206dc19301b5088e25d8e4a842f12d43b74213813a0a12107c1210821023611b808c83d3125c11e41cb832649a204bc1212439025631482748003025c00080948383072c60041bf863e23ea0dec1bd223207245a241bd98122d7c62441bb85ee178c7e841a591fe1ec4484418f87a625ea0c3c0eb16e505ae378871f060e23fa0b1c0371c9a27720aec8c901fb03f441b415b90c63984437415997d232742008c8c819b087c066413385aa276208ac4ab095a22da084c21b02b103f694c88b481bf0ef420640ad8b5a222a02dc67b1e8d007631382f7017a0b3400e8ab30d69007616681b5014201b414281df249a016c00d400b899208dc046800b003a017409f40a796da3d2c7698cf91b0d027e16d8658803b002c264801d027d01c616d8e74803b08dc046801d00e20bac111407180e2027c05380ad226e20e429e8840815b029c04f84b100e202b489b88dd23461dc438f8bf5003e2a2a056c0a7013e01c42588237011a0bac89b80ad0f2e426c667873b23462a2426740ad85ce44dc8f380ad23460b142a8876709e609842248a1e815b2a241ed40a7813e029c42084b1046e023417580ad04523f1439d8bf5106d02b60389137225620da053c01d2042027c11b808d00e2)) (q (ReplayFast.packedGroup 6 0x4c443f402180424a64416402180161eac422887d097e12f408e862104ea21d47308571093a0f3c1c387790efa2be433e868b01d60f7c01083c2824b049441687690dd2332c6b88876824b045c422812505f604fc09688810cc63cf443a8aa510ed04b642282bf05b23c6443b4117824a0bec09f82f7025a2af44408877057e045c4098fa710f609ac29b887e825b049417d813f05ee0b64416917d0dd2332c8b5887b04d621fc096859b110233b443c412d90fe20b410f885b0c1622043318c32822f049417d82f7027e12ec16c8abd1102045c37486eb1996333c8b5812d240a21ec052887504d6028443f89c1026314d44394117824a0bec09f82f7157a1d7a08ac80b22d6234207ec0fd02f606b207fcbaf06a22ec207ec0c31e5103760da90df19e903360038005042602fa00fc5f5003d02d60448028814f129433684e2813f18a431584fa8123128416a86ba802f129400b408d85ee388202dc147038e07245a040438016227a020cced113500de69e86e8804b05540fa836d224d0086199842c802f19b477c400b8016009401b80250042122c00b88f110dd00860128021006f217409c8025008200dc3fa40418892219201bc017004a21bc1e2886280430094010817704ea20ac00b886f2532218a012c037004a112402082c3093605dc010805b095e22d41e587b10f6e349c41b888b0a9a029a020c449118d00de010803705d613dc18a8024806f00dc012802102ee09d46bf844901f900de0128017228d009601284af011a00dc0bb80210086010409c880904960b0c27984cf0a9a1cf40538130808300dc0468025008612bc0108b2301220b84146809f016a0bd405c903b01d60104522906d052e3bc2020c037004a023402184af008102d640486590ff1027e4678659111902462578881013e21c2021c043012204e4148409181220b845b681390ae21ffa048c1390fed010e25786210042010c236809105c2089c14680b5019a0bd405c903b01d648cc15d90c320da3bc4374856f02e241cc37140cd804205dc13a87f10ff24a643ff40b582ee008413a888d10724a6445b40918086125c43c4043895e133c3a386f3218621c41708b6d0ae22222012c08d002e202c2688025002e2374161849b006e010c4414025811a00dc00b8883101605b4268802102ee09d400b884105820b540128318811b00dc0468091226e02d2048c021011a00dc6ee82eb059642f40488e35078a22ea05ad17f01230f1443b408f811e21ec834888c811f364c8e68870811b00dc00b8883227e332c39d80cd09a500de01b808d012204e40478808814f02846884091804200dc05a84af21361cec89b84ce811b00dc05a84af226e010604684ce806f00840bb8275016a03748788041027212bc010829110021fc440384cf01c20b042d8873d0a6e1b5c01b87ee8083037401090f102ee0b2c04880e7094e09d405a8e571d4604540208497106e03fc40e40418dfe0b9c0bb802109923d2c6c380a70b9603ac0c287ed0082118c7e6411590721e245cb881e81bb024405a84af0042376c150888d05b62304944888c812302d406e90f1022a04e40488806822b14f472f83d881bb05dc0108275016a12bc00b811508721cec3a38cc50de6430c445915f105e22241608e61051e037415881e8822b005c12c9233239a0a4205ac0b500b503361e988be816b005c010817704ea210416088c9022a02d444a8139101643c425888db17ea16c439e873f0a6e1b5c35288270486046c0a68069035d02d60128017004205dc13a8841019a22fa02dc01711922d8c46e40378f3a00da021c2d502da0c6201bc73f0d4a1cec662906102f603ac81a81a68043045c02d80370042010c25780b521861bc438f8bf5109d02d602d88468087016c021408d8e8e1bcc86180b480b700dc09c805b006e0084257813317ea222c04688b482671cec3a38cc50de6391c8618888822f04e401b411581c2232202dc0370272009400b80370042232444a82d702da4a2a01bc03700b61fca047cb631001016e02d803705220c3a046c5771fcd016e01b8017101500de02d803702e63d84426405b806e010e00b8858806f00dc3d58017052607dc45a4037802e0b8c01291471da602ac45f4025802e08f200fcdf1085d005e005805b0086005c012848b011a353c08b801f006e0c1c3d88747136a25da01bc133011d007e01b804300b6005c245808d022e045405c9033003d045e00b8981019a27d208ac48b033221b416c8e751055023601b801700b6122c021808d017221b415f8863060e1d1c37991f51fda2044794885a811b005c02d804310da08ec3fa405b806e010c00b805b07a6218a02dc17704ea005c02d821f1055016e0bb85b5002e45744354043802e009442e4037802e008401b8043011a016c08a8909093605ac8d64115802e00dc021808d0042016c10d817705ae045448391ed11d60c4447f82bd095a35ac24b8900822b005c01b8043011a008402d821b06224572047c30113e9016e021808d002e00dc1e388628087005c01b8021004a010c0bb808d11fa016c4f2849b02c5016e8f683028087005c01b8021004a023447e89e308a207844ee4017822e2d8c24d808f022a02e46b680eb002e05dc2da82f900b60aec02188b5079602840da84ad060e349c10287470a9a05c43798cf51de2) (ReplayFast.packedGroup 6 0x814061825681b707ec0f140cb807600243f680cb1c5204f40638075028e14e402140cb8076002402d813d0032030c10080cb034e036c0a340cb835a440a02dc13d02720bbc0da8ab3182a353467a81d9249a3f1c3e487c5014a08f40f4403b803200ec155822f01c6006c470806d214238a402d8c151bbd016e09e800302ce058c2b580cb00b60422065c56b0195016e02d814681972bd4086818f03321554099403b95660bbc13d81fb155a0ada00cc05d058e04f40d280cb214e292c3f5801903f603ec70a814707de2bd200cc0cb027206945618a4b027a000c00c82ef04be29246f8867300762acc0af40cb803201740658277025a042207dc17b030a08a41298efd01f5032e0d2813d000604e400c8229058e0bbc80e80cb03ea194413083390c0236d46e1825300c608142a386730c26177428a813084c3194400185e90ce507d61148139034a04f4001801920d6498c30041a5858e006411481f5244204f400181a483eb0b1c1148255155a04f400181390032017417790a714961fac8328ab3068a36c41fd82af03f62924339413186fe04c2096c12d05210696114904a825b04f409c81e9027a04b4334816d0f2e333c2a88260825b08a47ac813d0006017417786730f1604b40fa8537034904b600182c701de0b5c096821d0aa22aa45e68db120ed0b5e221845f17b10a4609e82fc80b7031402d918484d70b9442e41e19146221444d8fa3114905ce194913119a1047e135858b245502563208d1f012a486a068c55d23c102e605c8c5b06d6317205cc36506c23192047c3010172045c17e811f05ae154409c80b901a2023c0f082fe823f0424068c30101a202e417e82bf1d56045c0b5821b05ae39da068c13902e603440b182cd05fa02e408b821b01420afc09c8003024a32fc2ba816d185a445427785291eee0a441068f9f1f6e051a068c30305f902e6068810901720c0417e86870ade0afc09284b902d9034618080b902da4a6409240b9860e047c18080b91ada03ac17a820d021206d40688b510a66058a183c30105fa047c10681e12341047e17e8301023e04240f08432823f0bf41808627023e1b040b183039a160552180c13902e50bf6001822285f315348c142e1897e115c05342d38ffa45ac45542cb902a203c3f78583104d0b065eb8b1702223192158c56105610ad62a283ae85630c8c6d042a1980206840cb8afe852f0dac0c54293992209ea13cc2bf04f10a4633d90110ced062e0c5836f22690a3e0558846851b0dd46b7428ba3de407c26d428781de2232142cae506c22b9a141c51116b509e67e48e9484d732cc2c88ca484d337e47574089836e0264044838d0ac908de21e91d2839f173416d8fce811f023c0e7821b046d03466b682f90c4e047c0da8ce120b233ac8eb80d0811f085410f808e84cf43f462a4217824a15c40b641778276010a0bac5cd042e1ca467e410b887a099a084c0e10fe204ec0bb40e182ee038409e882e81c3038441e8175108204244158e35105a160c085882882eb20f41348175107109a616c817722d63e9c3568287057244b43708e37241e20b20bac177107a0b641428663107e33b441b40e182ee05d4420866701c220da084c4bd05760b640bb90c9008e2dcc83686e9105a03ac2b78ccb198a3c7432680a50b9620dc0708fa3107e19b441e8a9f105214dc858880c81c3038441e8109108205d625e817510560aec8368571106905d625e81771d3244b454f8047105220b4085c2ef0f4a08a44068fc507d50426070883d02ee13047568175105a20e413588290212042c4158e99107e00ac41a410b81da0c14085919681c30b6414185cb01c2210413482791071038622682d902ee0bc441c828b1056039c15d80e106262eec8ea8455176e0d8c418428b8506173c41685cb0b0620a43f5853710190a0e0bb82d919da20fc252844d0c0a3dbc41c8285108212f471e82831d690a1616c883d106e33b441f844d1aea20b407682790b9605dc14281091cda0ae441a84bb16e50a160bb84a50ec24214141c5ab1f6a20aa13ccd75105a05dc0468109199a12ec41a426982ee3dbc21d85cb1eae20b2133c0e123a505d60bb84c10cce3ab441682df096e45ac66586e91e8220fc74c882b154205d42e5808d02110986162863503c3127c0aa41bb82a21b1c0b1414f8376053c0f0415f85d60b1c114815f04a504365ed8ba9021a2c6a12ecaed17b2044c5c742599a720a2a098cfbd035a2bf40984257835a2bf40a34249859a0adc6f1909f013a0922125c5971941092614e901a848712ec09542418eaa06b2080c16d0f560492005c00b0201000e0058002847b002c3d7423b801643d211cc00b132108de00589748463002c1ee422380162352106c00b10f907de00588ca83eb002c54a41e9801620120f0c00b1401073e005898c8377002c4cd41a5801625b20ccc00b1291063e005897082ef002c41d41738016223a0b6c00b11ad05ae00588ac82c7002c43441558016230a0a8c00b11a5051e00588208267002c4b041318016257a096c00b12dd049600588b8822f002c429408f801626b2010c00b10fa04f409d802110e21fdc08b812510890086005888310fa04f409d87f70042023c43d885b1cbe3a6443f402190f2002c43e813b0fee04f44388a75110604b40108876825b002c43e845708aa)))) (q (q (q (ReplayFast.packedGroup 6 0x2acc05981b50116001c13f80170006038c168862501ce03340a5801b001a033c249838f0a822d6c06a81da812b135c001408585a20a8c1158094808706fc07789ae8027000c07182d102e6010c0428099017e017c00880e3000e0264001827f05a2189427084d71566347c2ac838f092616841f484550026007204cc01701c6000c1688123013206dc0ec90e109c219041238094810b010c00880070006038c1688625054e066404284e109ae190424985a107d2104c07f4199808602fc02f800701fd05ce27086408023005400880be81ab12341c780d5049e1cba003c00305a205cc0e381c90a2240ac0cc80070661066607182d10331073e04e8d4301e5072607182d10c82138400141c780060b442b184e10d0105ce07182d102e606660508df282e70b440b981d91716383a0becbb31722044457341738006031c09d81b5036e02fc02f80d8804b00941c1801c81bb2e742c58ba0802f000c74c866d0f26038c1688d1f05c239bc7b3801702e603747088f27031a40ac003c13b000e001473d80c681bb039c0cc8d250a56186c22d801d1ade05f406e419981ce066400e845b24ad05ce0018e990cda038c0b9861b0a5a14ac0738eeb1cba0cc40cc801c82e70b8474c866d08b6039c00e8173033235bc12041bb889a110c46041a7803a02e42708c6d06c2317a0b4c1a702d2309a0d3c5970b1a31a20d2c9690442290a0d1c20903da21520ccc04108f20f5c3f0418f918a23344488237100d062e15281b5139d05f657e87e682ef107407f41698b1630b20b3c76505060cb20b0c48d07ca498400d415f811e04fa0a7c0090b92330c52b91f88293110c21e8a4282672d1c0998b43038e2d5a099c1c50392301a098c96503b903661c080d9003904b60318da881ff0df407bc28b0039038623f848681bb0a141b4836d175d024618b8bb48083010407f40438276000a020c357008100ee01d8be106a22f8a020c361175900de6e88002803b007404888a4803b05dc3fd801d1146010c02088a11d32217c17380dd01c2221407b88730b06087c8648849006e20c207bc01d1146010c02088a11d32217c0708885057605dc83c87fa81bb010c06e81770ff6007445180430082228474c885f057608d4170889c81eb03ac0744041808604f404888a502ee1fec0208885060a1ba46628e891131010602180dd0122229471a88730436087c1108849008220c2048c0430122007445180430c86221433182d901ea217c15d90c9239a1ba444e86dd1aea21cc11380ed05662ae42e58939011a212207ac01d1146010c3218885059e483c73688731092086c66684bb1131038609e8042803b010c00e80dd827a2212065c4b5039d01068698816803b032c452801d10e6010c09d862d19c61fec25e8a9f1092010445082db05f6226c0f0849f10be39d411f88308083032c45282db0081032e021801d10e63b9c450813b0ff60b64020409182761fea00ec62d19c605dc3fd801d20f2229200ec0910dd6333c00e885f0a0e226a00ec1770ff6032c44b801d174e038200ec1770ff60074424802b11310246065889702ee1fec90191ad0122217c00e884881970b54250920517ee39d43b9821b10621bcc42492030016217a048c6531061022e09d808e811330cc2cb8c6c80c3017c6d44053823a12d41f08e8901961de43bd90d51a2a037a005c2cd0c4e084c17b801d036a052405e88e1040a0224098817d001601846b6812d027a024402988931102202441288b104420f3c0768bc880a700740a482f70426189c05e88e1036a08141668089026205f4005812d027a02440308d6d00a61ff440c888710ea12ec1108ccc80a7187c00e814905ee084c31380bd11c234ac0da8205059a0224098817d001604b409e809100c235b4032805301ba022c25080f5102a1fe42a783cf15661c2c67483df02c2222c1f0888d1c5a03da07ac4a101ea1b9c9024091914e222440d88bd012221da096c2130c4e0bdc05e88e1036a08140a4801d059a022409880611ada002c69580dd011604940b58223041a07a4250854f05be2acc1cd86b50e0e0894076812c82632acc124412f897a2dca096cccb0dba4294052812f021b12ec09240fb85be047437181b1215503660c5829706da0d5c595405b9a6a34fa01dc36106ae2f7a004c13d0011006610280d90411002601d813903d200640b682fd0012172c3268779199e016a054c21d0211006605482fd001200642f180fb21ce051c0dd810881f7002432885e30c4e02a400c82eb061203ec0da8d05156609c207dc003028e04340b4816701f6440c11c410d828e34dc29b814e815304b408680a8825b05ec175830b053e37d2054c17b0006002400c80a90ce61f3430981a91aee02e4021410d82f604346f48d97215d043614f8e388153002417582c9036a0d7c68280c10a4a344492680a90ded038e252800281973acc7444009803204f40b1813d00123a6c0a380cb02da46ec06dc53702a1032e09e813903d2000c111909b0ece016e2838154807700640b1400980320bbc00490e7027a0c2c14e827b02f608040a38109007642440b1403b821a059a004c0db00160c24004400b85de3992004c13d01b6006401d800900b6032c071817b0402051c0868af51fbe01d4005410d8b8a11ea07dcc2b033e068c60180311635038e09e82ef01b6) (ReplayFast.packedGroup 6 0x6dc04e81251e36060c0558575222a2dea0d9cccb034f35c409241a38a9a153c0ef80a102d50666174809902120b246f4813903d208a46b18199034606c44d841a3813204241648de905d204e40f482230452358c0cc866902a216ac17181a3034e172c2fa81f701de441422186ab0c96333c23385930c5d069e31382291d0e0ba48538ac30306499c5598366834704e40f486cf024906660b686730ae62be4307878e813304e40f482e30446187c11d82e9058a08540d9809902c60b1c114819919961b247e286e31ea205b40fb85f50642499a04cc1b3042a088c2a881e905c608ec14486cb013204920ccc5510d861d9c7dd8fd70c61064610680ed03d1057e14d8db882b3140c013815e826304c41d6413582b204d420183ff17c5063e07084bf04da44c20c6c0071b310626687814a8277012c1dc81530275013602682630bad054e0a98166800b0014197411981f204620c0cbfd01a105f6162810882f7365490841778b3e102a0bac8b5117633b445e413396aa2d642008b3e819f07040de80cf026505ce16681de82df23848c94167869608c20afc34b1b9d053e1a586fc82970d2c19d4145869631ea09dc34b066d00761b4801c824f0d9400e40f988a6007207bc361003903761ae801c81af0d6400e40d586ae0072067c355003903361a8801c817f0d3400e40b986de0072059c36d003902c61b5801c814719a40a7409d85e60a4a00fc4c3003d026610a870c812f038c924409581c64592043ce990005020e16e8126810307dc09d880280ff01fc22b86670986138c03f818108ae130c2f0847f1c0210ac031872700fe199c2f08f3080ff1c4c0af407388960072033c66d000501965e5840107fe2f4201fcbc71796100c61e402f89460eba008c03f0a2a0cc4556803f1e4600442978bf3018e019c691806501421fb41d38d77006201fc1fd802f07ca34a2017c52f00ca1d6401791b31a51019e28a803f0022019c198852f17e60e9c0634067802214bc5f980c700ce2ab428a803f1e461d5c01881ff03f60dc42978bf3001a09140b781d30731019e556803f1e463bdc0bd803119be019c039875908464122039c0110a5e2fcc0634067807e3c8c77b801102f600c40ff81fb0a5e2fcc0328aad0116031c6978103056e00540e980a28023004410080670063092c01840678a5e372c707801103f207f4556803f1e461454297808511c2019c0b781d5183d019e11582451d8500467078aad007e3c8c3ab852f0a2a348c033807301020e740418421002213146f784930c8a05ba008c067002200fc3ab83710a5e2fcc072800c810714bc6e540818a2a1d5c707806700e60dc42978dcb1a4614bc060807d817639f41d7842f07124972039cd2306e214bc03284a30746372c70085f50bde13ec2c0854b011e02fa033cd230a5e019c07c8dca80cf00fc7918d2300ce09bc0c88e0f155a1d5c1b8852f00ca006c03e80831bf201cc6bb824d0c32182404083ed1b960216211842704d90206251815080e701f434a82c907da128c058813e80cf07f41398d2280ab2c2c2c58b0e806332842c5859118a500be2978065236d005e60a926e800f000c00384e10111001e00380031b1609d42c08168800f000c00382d1002e01cc03b801d02ce02e200bc017000600c426c8007018a038c1688625005e2d6c0ef8c1b036e06e404b8029007500be0018007005e015426c80e305a218942ac855f0c72025c0c68067213a0954116903d1dae00ea033c0c503b2069c0378b8680ab001c00180750066069a017c00309b2031455980e305a2189401780e5019e005404340178006362c0338003027a04ec6c5801700aa22540408889111a1fe407781748103290472f891c80ab14dc40d881d1032209c3f78f49103d005e0018d8b000e04ec00b8077003a14d402a4067800604ec00b8055919a201c45d88db01de055a018c003000e038c1688f3d09c612fc018807300ee00746b78167231100c60018017000e04f409d8f3d05a2038c27184bf1a3e157c0c680c30062035c0c781bb18e5010623b8c32806309fc1688003002e001c6c5803101c61894559813d008201541408107020a3dfc1bc8145002a034c277852f0a4e0e3c24984d9034614dc165404388860462020c04100b234946d4820900ce037404080430b2e2ed2040c58d1725019e033808117ce16345e440818b2e162c5e740678412043c0f9806701de237c29b88f880cf253429b89cc80830de401dc0b9003900c604e8075006200cc1a281d9003a35bc0da80410076160408780430311003612e8b19021e04445714007800e00340124013a49e05f4087811315dd0036001800d01c60b442708d1f018e075c04e86411566135c31280810926033c00b855f0b42171c2ac84fb082a001c009825104560ab42098066802714bc07f400d801a02540098ab3016606d4003827f002e038c00182d1013a084c9268cf509c215647248640801b003400980b7156602cc00181b50116001c00b801b041e0264042810708aa107407b408581c6000c16880c109c249343208085219a171a04cc013016e02cc00d820f001a0254559800305a206d4045800704fe038c3128de30296080c04c8097020e138409b40998026083c05981b50116001c13f801700060b442ac8b5b03b63d8c06a8177020d003604a8013016e)) (q (ReplayFast.packedGroup 6 0x594012415183a6064c050813103f2156c76f852f02a208220ebc1d306ea06760ea8d250339074e0c981d31bfe1d5c006819d82c606720e9c00d0eae058c7f7405980b237320e7c2a10b2e2bca0decefb0dd2331484688a6835f06f46a2819a82ef142c0bb414d829a311a0d5c051009e2f020d4d205115d02d606280c301690696062807502df05bc0144011804a004406c400f801e36a20c7c26d066105fe449885d111618dc446417d857e2362053c005014d047e64780f7190503e603180f181e203bc3fb409981662c9a002c1d3000a02640eb828d03a60334002c163000a03ce6c2850d033500160b1800503a600ea002c1d703a6001206ec5710aea216206ac1db03aa06fa067c1b70a4e0962066c163019e058c07b80cc819f02c40fb403b8076323c06e8b308077035401d40cd83ee027606a8c82811b023404e40b1819a323a046c0f701aa3162039c0730b26058c87e4073886e045c0b185971945017e10f8108809b181c026400586860d04273800480270ddc0198d851cf2058c0468012807702cc59640139a02047a006c03b082e003401d8033018a39e400680131ade077402f4063835e21ea02fc0cf021100666eb82ef0031016e4668039826a165c01f40138076003401980131642031420b832f1cf206a427380bb05023394103401380760034019805700f2004c0bf8f1303b62c840db81e300da030c00d8aad07ca414c136838919ca060419784eb006207ec0ff865102f9004e01d800d164203140ed8033065e39e427380bb19ca274a006c03b0026031c01c832f09ce036469f8dab00c6003202ac06b1f4d004e06c8ee304b6022c01d84e7065e03cc3ab805f082e06ac2778e1f0026000c03980f900aa00c40d282010ace06d402d81ce802703640098b0d165e387c2c78b32802702cc06c8e1f0076310464c8589192e14340588e1d002502c664b8acb156600ec771818f010a02c2108c0c5004901362ce804c841f071408440ad815a224a081c23317fa040a0d7c0f101da200a09fc0690166432a058c0b102c606bc09f8024835f063467240b182c602c49168152827f0ca4590832b09ce3cbc06c40b1816204fa093c3890bb5016e14d805a81af2e042c88b84816302c409f80d7024e31fa0d6c1b7024633ca008c1ad002206ba106c1db227104fe09f8c8501aa320209fc0f7019a322a02ec13f00b904f609e805c811b023402e420b9a42017208bc11700b9063e0c7805c82f705ec02e420797f60172017c02f00b9080e27f805c81c3038402e420185c201720fcc2b100b9029e053805c83ef3e3402e41f59a7601720f9d21100b907c6773805c83db3dac02e41e99b1601720f1cf5500b907867ab805c83bf1b6c02e41db897e01720ebc45700b9075622a805c83a7116c02e41c9898201720e3c66300b90706333805c837f138c02e41bd89be01720ddc4dd00b906e626c805c836f128c02e41b3897a12ec53e418d831a46920d3c05d0f2214fc27f41a389ea195a0cdc2670b2e45a20ccc4d700b90646062818380ba14a42518c4f056a13ea05cc05d1be204fa02ac055016602e46204181987201720bec2050e2a082a0b6c16d0acd05c65cf8ba307fe2e6a0b6c50b0c3105ae59a816b15d22bc20b5c11302222e520b1c4e100b9055602c8da882a7017427080d882a3030c57e414d8b16315a097c2bf025d051e0a98144827f0f945fd413d8cce0b640848e75093e231209ccd830301049616c875280cb067c0cd403f80ca00fa08cc3a504210136290804c811b1ecc0468dbc822f31542708c48800704f4001410d923e03b4505410191de24b494c893c81f7222414787f881b7127c21940a3990e00745984099814603dc04c40a398b6007458b409981662c4a047c06b0469020e27884e7234a454a035c2bd02110176047813f00070264106800304460174084808b03d201ac0a880ed01461d9c04140a385be332c086812a8107410c0aa406b80d6045c04581e901320834041816301da0bac8fd866902da085c57c40838146020c09240a381320834113806b022e022c0f482eb0006088c02e817d0212187c0a880fb0ece425a041c08b03d212ec04c820d044e01ac08b808b03d20b7c11d82eb0006088c02e817d0c3e03b46b986ab0d5a1ac414c86e10efe06c41328171040e15bc75d816d0cd201fc0e6406b827207a402e8109208e049202ec1390132083402e81510592000c11181e91c6a05b4176806b022e06d40058163044e16bc0d190ab138501ae04c819103d2083402e81510006088c30f806b02c6089c16185af12721b543b38ea50e6618c40a682f91d5501ae02e809902a214dc0a3808300d61ab2041c1a703d101ae0a881910d4a3b840348077023101761648099027207a40c8806b00ba045c8bb90d902d901ae04c8139032207a411d80030446187c1068163044e0b0c051811705ba46bc0b6806b01063fc40a386ab0d5a0a64370826502e207c46cb8b7080d708340f481911fe239ac03540a3814646bc0b640a38132083404581e905be06441758163044e3fc435686e104ca05c4806409d98b603346304099800602640048116813302640a3809d0146036a04ec139020207a204cc13903d20404111819902c6026408482c91bd2079409c81e90cd205442d781b30ece42fc6be816b0346028486d82ab0372) (ReplayFast.packedGroup 6 0x3140188de5006600a4103805d091a05ba019c03b184e00341bc80d900ee1204600820f026500c621881350053251c10f8958803b00ec006837901b201dc00b8481180200fc6308d33018a00746328c6b184e2d3c1ff81c5128d0076006803b01b201dc699806f06f2005c6e380c50186120401f8c611b7606041f28029016a464c4b3875d0fce024200bc03b003a005c00680d900ee00fc07387e71749005e00680d900de01dc92382cd002e08ac7f582531cba02840c581d8803b003401d80d900ee0de401f8015003a3a3c0188431026a207a018c03b001a0de492385150116036403b8015003a01bc70c852909e2424c8798dc7227601040018de10062028401d800d06f2491c28a808b21e6036403b8015003a01bc70c84f121260b3455681d122c209a46fc81fd0066041a020c007225100fe00a803b003a00340c9803f06f203647ef909300de2ab49328e1709e20024707403f8152309a01ec523031100ee00a8163004f004c598401d801a048c09080291545005603480ff002a2f5c00e808918c900766e3811317490056075806900ae0b02006c00d003a00340b18015014603dc04c4025818e00760b18012802b00540068163002600ea00ac00d233e058c00e401398da004c006807501860054062802706e6165c0068b4d186e0104012803c804f00341bc8597187e146c0478391033606bc0a6818d1a7207240df401581862ddc2cb8b82802700fc0498013007e0ddc6438ad515a201e40ea807500de01dc04580c5037606640828b5d002a034c013839509260e447688ca2807f031401f801306ee030c0264079818600fc046804f00260ddc03a806f00ee10dc03480c5156601345698acf190e2e0c5ae851b004e0e441ca8ca3013a1c1437d8145029605641df83c10812101c7a28ca519521a9c03c8ca707e2046a04ecc470d721a1428e8505183a3004287818d23b1009e03d80270a06311c0a786f90df61a6c3428f011e2a14140e18ca31d723002026c04d0a36165c13e808e807f004c1ba8c8f0b2e30fa009c01d1c4e004c18e803f017e047a009c03f003a389c009809c807f02c401f8c868163007471380b0807f0074009c03f083e004a049c0c3170501362cb8b76807b009c2cb83930eee066c5bb86f900f61a6c04981c30ad607a4799401d803a31b407b8c5e803b0074079800c803b0034046803b007a007459880f7164e00ec0028461082e0ff420d8b3b0eae34fc2b48b031976013459c401d811a00740598c8718de32a405c8f2d194d02e6059801d190e105c60081a1000a11841fe8757009a307201ec03b001a139c05c801d0166321c01e813e817300ec2938b310b162cda047c04b011d0096042802502aa0de2047c3b9028d02365f5859717a50046002800d00ee0042042c1db03aa078a03cc53f02ed010e14387f8805b202c06580808013010c016800902a600ea02dcf2b018d01660e4913280af058c636404382d200b4004819301fe2bd457e8323090202840c1402d811600b201cc08500b100b601680030072088410c8846807305a40618039007e2acc016800901120de419181b703da0aa42c081bf03ea07a432880431aa6016a021c0c3000600fc923837900d203ac1a380d3031e010c467888d116e200c6a488508087000c02b91f50dd21bb466586a522d6010c4034057829203ec06b403f801a00142304039805a064c004803903aa00fc20b801320120c6a01fc1d5019900e600680030012064c1bc924706460314061806f00661204016831b0eba05a2019c1db036e06fc003819502c213bc8c58181205e19d2016c02d006600e40b440338066064c03c8057082e0c6a01ccab300da00a4016832306ee00cc00481b71a26023401f8039032600b4036802905de02f40cf8d36807306dc004802d006601b41bb832300522acc689808d0116041c6eb803f000600e40b2408d83b60f9405c8eed0302176c3ba403f805a0c8c0c88193005a01b4014808b007e041c17780bd1b6a02341bb800300120e443c380cf02e210f440080c50186057c7e38d4b011e09aa05ecaad212602f424040cf8186033a01fc0c3011600b41bb8009011a00fc191819303ca0e4406882ef03fe033c24080a1032a146407c80e50356052c09d87050d72043207cc0f9179104365b2817916d5039607c8bc681a300b41bb8009007e064c1918391032208140da8481019f2fe46088b690276065c607408d805a0c8c68981b70a4a13ec69c83891bed0116022810c805b002401683790113058c0444085919a0c34032cced119d0166446889511220bc43fc402d811a00260e98009064600b40a880cf09f60e240c9805906e206dc191809f064a01946928e0700da072a032c193036e0ebc559805915ee2bcc063819f1b96076c042905300ca0394087811115bd033e004819300b2054429781ce80130544004852f0635026e1828cdd1c7d00260e9802d075a0544068855b01360c6c0ef838b091a064c69287491c0e07540128009019e01d400f4009836e035493380090ce9026e0ef8389075a064c0028f7f06361d242f4816c805b074c062819d03a6054406281b7004a00b4191839f0136072c69281ce8397076c83a833f013e24aa0cac1b709f6156c0ca4165844222320a8c1d30326075c0b280a102a207e40e583731bf63b7c0b441658902))) (q (q (ReplayFast.packedGroup 6 0x3400f854d004e00b401881f50072022c404803d0dd2332c8b588cf010a02840fc8e3303aa088410d803710ae27047ae800b016e156c2b68103041900f60458809060a3dc410d886d0016215a01cc08b1a1638fc06d809b0ee6042410d86f31e821fd400587f2805b00c4013800d036e000c045803d0cea035401c803f057e3e9c0168806807f022c46c880905e2237201ec0110062009c00f854d006e00c4013801f0a9a47d411086e90136331446e908d117900de04588250fde38fc019ccdd1e8100c601b81c7036e00c40038033021200f446d9299117500f60038109043e00dc0b18027089a30a201bc1b7001a009c0188033003e157404580d5119a113401b8199007a069c0838063011900f60038031007701ac084803b11a100de003805f18a100ce003806b011600140f98201010e019c08081b301ce004c0c3816a8063007c2ae80270057001c015800500320422015c00700d600ac7d3808b100e0ff4035808b005900ae1fe808b0392071c0d3810701e20232013c08b0056009c00380551001009e015808b004e2002017c1630372007c5598003011618a41f190211b5e08b40d6842f0cea028416686b500b500ae015800d1182231c0ea800703d20572015c08b10020b6415f801f0a9a23047a086e90dd6332c66786351b0211942d58f69025635cc05280eb10f22ff445a800900562074854884e803f01cc001808b003e20044458033118200bc45a81e90976231c15f802b008e213c01888788067000c00f888b0116200400b8109000e009e8e488c6803f009c18e808b003e127c0198037007a02044048019000e042201ec027063a007c24f8033006e00f4467810b002e21b408480a1009237f40b988570362086c367403d804e0c7400f849f006600dc0f48007021200fc035803b008245aa01dcd7b116d00de001808b0ff2224c44681e9087a225432482f10d56224438d8037010e16ac13583f88067007c24f80030116003404280330ff2224c4448007038e080408488951122411c71a8847006221c2019c00d010a076c00f849f08ca009c014802f0076189c025402981161ffc0268808803f022c00680330052021401e87ff003e013600381c702124a64405401f807a00a4019808b1012342c3fa801f100e408400480110fdd007e01e808b10120034014808503b600cc0138325063a000c302844d1b12394433a83df0fee189c0d6801e807b00a400681db0066009c191832505b200bc313817b03d205d425d803d19da00ec025c0c501420e7c08c81091b56087c07a8124807700bc0f4800d004e0b64192832302f605d425d803b11023334023821b057201ac67a8856807b003401382d9064a0c8c017817b03d205d425d808511b205f409e8047014200ec43f402f805e22fc017803d006221dc0769079025e01ac00388bc807b160c426402f897600bc01e80311106011c917800700d500f604580dd10b2251405581e6805f003404280270646000c2b8929915f204240758007014200bc76a81270ce900a6019800d004e0c8c192808b007a012c16c804d009e23442b8929915f21eac084806300522142027c17b03d20194466404d807a00cc02584bb023a45ac1f0843d01de1aac3568d15081a0ccc00a83b50cfa2abc2ca8ad68097009c18e81b7011602041f08019087a12cc0848007014220243d183b11b121fd44038dfd03e61fcc54f880a807b022c3ff80330092042401e80ef116d012608e8007014200bc45e88b7070a45ac1f084b7242900f6019803d007e41fc020cccb0dd24a0201fc01711a100f616c81e91cea005c467403380062224001808b0ff20474013831d036e12ec01e8ccb0e4635c46b9884710e200c4446804307c210f40198f511b3a103438e8295077a1cc2018c06d001a009c1918325007637c406280c120ea00c201ec00301161fe4006802706460c9418e81b70e321d9c01e80a10212411c4238033111a00fc0ab889502f607a44489043112500fe06080c50006022c3fc800d064603ac076907510e200c604f80308067000c04587f907c210f401980ef07e609ac2d58095112602b402981f3112900f638c800301161fe4006802706460c9418e803d111a010c1f0843d0066055c1f9826b112a16ac04a817b015900f600681b7075e0e241c280bb0ece000c04587f90976009c1918325007621c40768d7302ae1abc44a868b02f607a48178893015a060481383330b2216141e1403b836e0fb41d78df100fa17dc76a403387c210f41fa403183b60034062839f0232061460940298142434c098402784220eb2011c08b101222047d688bc802f12dc00b4019887a087c614401781de049200acc2718c2005c01d8015001a0364061806f00ee146c0068b79009601ec0a287010e0a1a8435c80af0a3a07940f78c170eba31a200bc03b01b203145a740158076008c61382c1002e00fc630800d0186031400a804f18ca100460b8b79169e00f4291807b01da1af200ac03b0046309c00b803f002a009c630800d16ce2f0c02583c10a4601245f386bf0e06052c1fe81350ca200646d94023802e00fc630800d005201bc1f78c27182e2e9429180510116030c0628b79169e01240f5807b00461afc0a1870301923c340a54029802a2c5a00ec1a50019005e01d801d184e005c00680d900de01dc923803f0006) (ReplayFast.packedGroup 5 0x50407580a5091a0f940c2801d003603a401a80c6805b00143748ccb22d63314011808b022a233425e8e3520fe3c747488ebb1d7a21ec07580a50b9615bc42890b10a6e207a011c0050046002401688cf1f4e45ac0358ccb0dd200f2016c023004f000404580270dd21bac6658ccf240a0b4a011c00500463d04002800d03aa07a40118653007a0422011c00d03aa07a4014800500020b640ba84bb0dd21bac665870f199e3da401b802b1162008c009c9b7002500ae0008f3f035100a60028001118e22a40199204804f3d040024025a526001200fc08b002a2f940838349025a016200cc005097a15c47448cc9070e0f3c3be80370cd5004e1c38e9c801f000c045807f03e2070402281cc80130724000808b01c6001c05381c701060024083800f0416025c29f81a2801f004c07381368013071c00981e9000e0724000879100e6069c28680ff00c2003c01240058116200400080030ff21ff424e80090212001400c8081003e201c03f8201101601c4404401f81162004004810900061fe4002821f089a036c0148c50800b0024084800301161fe410f80010ffa154c400849d001a10dc00281d502c6201c40183e101b60c1408b88090dd60634015871b09d20fdc04b87f48013022c003880900061fe43d180010ffa388c3b986f323ea46fc8d687ef0fee03f43f940018002007c001808b0ff200242ae85571116009c4468043005a00140b1889105e210ec44a820310e100b6001808b0ff207a444a81571111009e0008003003e0024003808b0ff200340ea8085040207a444888951c6a21c4444813902ae0cf42fb914c80130004001802711220024449801f0a9a0034016803103aa02144459027089a1db43528039007e142c37a85c3041a0f34017403f801a07546268597193500e6001826b01ce15b45dc40318002000c018888a806f0ccc1dc801480630004001802711222234221808b0ff212dc02180091126187c08e801f0a9a127c81383e10ece1cb466587231112037c094402d8002000c013889101161fe40db800d112a19d472f80d51119009e00480010006224c00f854d036e00140f98895004e1d9c813888a804f000c000808b0ff20b9c6628e611111002600080031126022c3fc81b7004e00140f98895111616cc42e8011102a002444490210086055a013c001000602b2000c00d005a07d40188027003e1534045803911b220242268001043e005c46781d518510006018808b003e1534013802d001a07d401c880905b223642268391021202840fc803d0dd2332c8b588cf03aa00dc6208b4b00021a6438b81671ae2090c011885701d6499c1068d12806f)) (q (ReplayFast.packedGroup 4 0x12842a7801702c6222c056808d0c5e041c3b381e10e460cd200bc00b000e000c008c00f1122223422180030002001c0458043110e22241e7801e8017001c001800f112200044438005001a07540f4888911262a941e7854f108e002c2b58c97089a222a003c0050002006c003807f002e007445982790022209a00ec017057e001400081bd000a12f400b82bf153e006c83c82d90942153c00c8e750d662acc431884d10ee325408440178036001c100807f0002237445880191179001e00d8005004e007400b916b0212332c00386e9002247d4412401d804e233c00380090075006e00e8027003500760018023003618b433a82bf000a0b64045800d03b6075406a80e1005205d42418485092a342c01584bb1cea1d9c0238109199633147af888302b61b044a2401b80460014000801b0ca6042400388b111ba0064012401b80461ba4662802d003a008400d88db003222ea010c00d03aa076c00280030cea23740708f5e8037008c662801d000e006a00ec00500020d4c459401b821200340ea8cc51996008c002801d003622fc4e48eba803b087c011800505b200348468243079e03ac35b8f528037042410f806b198a008c002801d003622fc71a8020803b00142b78ebb117d006e177800d03aa076c665800504be22fc83f8f1d1ebe) (ReplayFast.packedGroup 2 0x40018007110e001444a8019111100160008003000e221c002800b10ba00240f48893217e1d9c665870f001a222425d83cf1ae60054438833300250036001800700160044004c007000600340ea8073001215340bf400b800e003c0008003110e0014045800b111a010c00484b71126))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27283 : (runProg 6 (evenMask 217) (s27283,get4 s27283 0) p27283).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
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
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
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
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6467 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6635 := (m.poolC false [43, 53] [60] 0 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h12 h14 h28 h52 h56 h64 h72 h76 h78 h80 h88 h92 h103 h104 h106 h116
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have good : Claims4 f s27283 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z5066 u14 14) u78 78) u106 106),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1193,Z5644,Z1193,Z1193⟩,⟨Z2198,(R (R (R Z7514 u28 28) u92 92) u104 104),Z2198,Z2198⟩,Z3050⟩,⟨⟨(R u65 Z227 65),(R (R Z5136 u14 14) u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1411 u92 92),(R Z5836 u103 103),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 Z2315 109),Z7734,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3320⟩,⟨⟨Z558,(R Z5240 u106 106),Z558,Z558⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z6811,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,(R u52 (R u49 Z2524 49) 52),Z3645⟩,⟨⟨Z970,Z5441,Z970,Z970⟩,⟨(R (R Z1869 u104 104) u116 116),(R Z7145 u104 104),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,(R (R Z2837 u103 103) u120 120),Z3886⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5083 u14 14) u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u56 Z1219 56),(R Z5691 u106 106),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z2229,(R Z7629 u64 64),Z2229,Z2229⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R u72 Z289 72),(R (R Z5154 u14 14) u78 78),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u93 Z1487 93),Z5993,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2337 45),(R Z7808 u104 104),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3385⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5269 u103 103),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1736,Z6839,Z1736,Z1736⟩,(R u49 Z2590 49),Z3715⟩,⟨⟨(R u52 Z1005 52),Z5516,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨Z1960,(R Z7234 u88 88),Z1960,Z1960⟩,(R u113 Z2927 113),(R (R Z4151 u14 14) u78 78)⟩⟩,⟨⟨⟨Z87,(R (R Z5101 u14 14) u78 78),Z87,Z87⟩,⟨(R Z1330 u28 28),(R Z5732 u106 106),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u12 Z2249 12),(R (R Z7660 u88 88) u104 104),(R u12 Z2249 12),(R u12 Z2249 12)⟩,Z3207⟩,⟨⟨(R u80 (R u72 Z381 72) 80),(R (R (R Z5172 u14 14) u78 78) u106 106),(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u29 Z1505 29),(R Z6566 u64 64),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u109 Z2411 109),Z3506⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5306,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1812 u103 103),(R (R Z6948 u28 28) u92 92),(R Z1812 u103 103),(R Z1812 u103 103)⟩,(R u113 Z2713 113),Z3761⟩,⟨⟨Z1091,Z5558,Z1091,Z1091⟩,⟨Z1996,(R Z7320 u88 88),Z1996,Z1996⟩,Z2990,(R (R Z4184 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5118 u14 14) u78 78),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1376,(R Z5795 u103 103),Z1376,Z1376⟩,⟨(R (R Z2292 u76 76) u106 106),(R (R (R Z7697 u28 28) u92 92) u104 104),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,Z3291⟩,⟨⟨(R u12 Z475 12),Z5196,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u29 Z1566 29),(R Z6752 u88 88),(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u80 Z2480 80),Z3575⟩,⟨⟨Z927,Z5385,Z927,Z927⟩,⟨(R u52 Z1830 52),(R Z7021 u64 64),(R u52 Z1830 52),(R u52 Z1830 52)⟩,Z2779,Z3864⟩,⟨⟨Z1146,Z5603,Z1146,Z1146⟩,⟨(R u45 Z2084 45),(R Z7354 u104 104),(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z3031,(R Z4628 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5071 u14 14) u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1197 u88 88),(R Z5655 u103 103),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2209,Z7547,Z2209,Z2209⟩,(R u52 Z3060 52)⟩,⟨⟨Z244,(R (R (R Z5140 u14 14) u78 78) u103 103),Z244,Z244⟩,⟨(R u29 Z1470 29),(R Z5841 u106 106),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2319 109),(R Z7753 u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3333⟩,⟨⟨(R Z562 u76 76),Z5245,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u80 Z1648 80),(R Z6820 u88 88),(R u80 Z1648 80),(R u80 Z1648 80)⟩,(R u49 Z2532 49),Z3672⟩,⟨⟨Z983,Z5455,Z983,Z983⟩,⟨(R u109 Z1905 109),(R Z7157 u64 64),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u56 Z2844 56),(R (R Z4127 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5088 u14 14) u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1281 93),Z5699,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2235,(R (R (R Z7636 u28 28) u88 88) u92 92),Z2235,Z2235⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z319,(R (R (R Z5158 u14 14) u78 78) u106 106),Z319,Z319⟩,⟨(R u93 Z1492 93),(R Z6246 u88 88),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2382,(R (R Z7817 u64 64) u104 104),Z2382,Z2382⟩,Z3460⟩,⟨⟨(R Z746 u16 16),Z5283,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1759 u106 106),(R Z6848 u104 104),(R Z1759 u106 106),(R Z1759 u106 106)⟩,(R u113 Z2614 113),Z3722⟩,⟨⟨(R (R (R Z1037 u88 88) u92 92) u116 116),Z5526,(R (R (R Z1037 u88 88) u92 92) u116 116),(R (R (R Z1037 u88 88) u92 92) u116 116)⟩,⟨(R Z1971 u104 104),(R (R Z7243 u28 28) u92 92),(R Z1971 u104 104),(R Z1971 u104 104)⟩,Z2942,(R (R (R Z4159 u14 14) u78 78) u103 103)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5105 u14 14) u78 78),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1343,(R Z5753 u103 103),Z1343,Z1343⟩,⟨(R u12 Z2255 12),(R Z7668 u88 88),(R u12 Z2255 12),(R u12 Z2255 12)⟩,(R Z3232 u64 64)⟩,⟨⟨Z406,(R (R (R Z5177 u14 14) u78 78) u106 106),Z406,Z406⟩,⟨(R u93 Z1528 93),(R Z6603 u104 104),(R u93 Z1528 93),(R u93 Z1528 93)⟩,Z2435,Z3536⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5322,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1817 u103 103),(R (R Z6974 u88 88) u104 104),(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u113 Z2726 113),Z3767⟩,⟨⟨Z1111,(R Z5565 u103 103),Z1111,Z1111⟩,⟨Z2003,(R (R Z7335 u88 88) u104 104),Z2003,Z2003⟩,(R Z2998 u106 106),(R Z4224 u103 103)⟩⟩,⟨⟨⟨Z141,(R (R Z5122 u14 14) u78 78),Z141,Z141⟩,⟨(R Z1383 u28 28),Z5804,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u45 Z2299 45),(R (R (R Z7708 u28 28) u92 92) u104 104),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3297⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u106 106),Z5207,(R (R (R Z511 u76 76) u78 78) u106 106),(R (R (R Z511 u76 76) u78 78) u106 106)⟩,⟨(R u93 Z1580 93),(R Z6763 u64 64),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u113 Z2507 113),Z3614⟩,⟨⟨Z931,(R Z5400 u106 106),Z931,Z931⟩,⟨(R u52 Z1834 52),(R Z7083 u88 88),(R u52 Z1834 52),(R u52 Z1834 52)⟩,(R Z2783 u120 120),Z3874⟩,⟨⟨Z1151,(R Z5617 u103 103),Z1151,Z1151⟩,⟨(R Z2133 u106 106),(R Z7375 u104 104),(R Z2133 u106 106),(R Z2133 u106 106)⟩,Z3035,(R Z4663 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5075 u14 14) u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1202,Z5671,Z1202,Z1202⟩,⟨Z2214,(R (R Z7570 u88 88) u104 104),Z2214,Z2214⟩,Z3081⟩,⟨⟨(R (R Z269 u8 8) u14 14),(R (R Z5145 u14 14) u78 78),(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨(R u29 Z1474 29),(R Z5851 u106 106),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2326 109),Z7778,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3351⟩,⟨⟨(R u12 Z574 12),(R Z5251 u106 106),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6828 u64 64) u88 88),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2556 113),Z3684⟩,⟨⟨Z988,Z5476,Z988,Z988⟩,⟨Z1924,(R Z7180 u104 104),Z1924,Z1924⟩,(R u56 (R u52 Z2852 52) 56),(R (R Z4136 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5092 u14 14) u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u93 Z1293 93),Z5719,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2239,(R (R (R Z7641 u28 28) u88 88) u92 92),Z2239,Z2239⟩,(R Z3180 u64 64)⟩,⟨⟨(R u72 Z328 72),(R (R Z5163 u14 14) u78 78),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R u93 Z1496 93),(R Z6474 u88 88),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2386 45),(R Z7832 u64 64),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3465⟩,⟨⟨(R u80 Z755 80),(R Z5291 u103 103),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R Z1763 u106 106),(R (R Z6862 u64 64) u104 104),(R Z1763 u106 106),(R Z1763 u106 106)⟩,(R Z2626 u116 116),Z3737⟩,⟨⟨Z1042,(R Z5544 u106 106),Z1042,Z1042⟩,⟨Z1975,(R Z7257 u104 104),Z1975,Z1975⟩,Z2962,(R (R Z4167 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5109 u14 14) u78 78),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1354 u92 92),(R Z5771 u106 106),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u12 Z2261 12),(R (R Z7672 u64 64) u88 88),(R u12 Z2261 12),(R u12 Z2261 12)⟩,Z3242⟩,⟨⟨(R u65 Z446 65),(R (R Z5182 u14 14) u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1535 93),(R (R Z6626 u64 64) u104 104),(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R (R Z2459 u16 16) u64 64),Z3543⟩,⟨⟨Z900,Z5341,Z900,Z900⟩,⟨(R u52 Z1821 52),(R (R Z6987 u28 28) u92 92),(R u52 Z1821 52),(R u52 Z1821 52)⟩,(R u56 Z2749 56),Z3827⟩,⟨⟨Z1128,Z5580,Z1128,Z1128⟩,⟨(R u56 Z2036 56),(R Z7341 u88 88),(R u56 Z2036 56),(R u56 Z2036 56)⟩,Z3008,Z4364⟩⟩,⟨⟨⟨Z177,(R (R Z5127 u14 14) u78 78),Z177,Z177⟩,⟨Z1401,(R (R Z5820 u103 103) u106 106),Z1401,Z1401⟩,⟨(R u45 Z2304 45),(R (R Z7716 u28 28) u92 92),(R u45 Z2304 45),(R u45 Z2304 45)⟩,Z3306⟩,⟨⟨(R u12 Z522 12),Z5226,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u93 Z1591 93),(R Z6778 u64 64),(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u113 Z2512 113),Z3618⟩,⟨⟨Z936,Z5410,Z936,Z936⟩,⟨Z1846,(R (R (R Z7107 u28 28) u88 88) u92 92),Z1846,Z1846⟩,(R u56 Z2795 56),Z3878⟩,⟨⟨Z1160,(R Z5627 u103 103),Z1160,Z1160⟩,⟨Z2156,(R Z7489 u88 88),Z2156,Z2156⟩,Z3042,(R (R Z5058 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5079 u14 14) u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u56 Z1208 56),(R (R Z5680 u103 103) u106 106),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z2221,(R (R Z7581 u28 28) u92 92),Z2221,Z2221⟩,(R (R Z3102 u92 92) u116 116)⟩,⟨⟨(R u72 Z276 72),(R (R (R Z5149 u14 14) u78 78) u103 103),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R u29 Z1483 29),Z5861,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2331 45),(R Z7799 u104 104),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3373⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),Z5256,(R (R (R u12 Z590 12) u16 16) u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6832 u28 28) u92 92),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2575,Z3707⟩,⟨⟨Z995,(R Z5486 u103 103),Z995,Z995⟩,⟨Z1946,(R (R (R Z7227 u28 28) u88 88) u92 92),Z1946,Z1946⟩,(R (R u56 Z2864 56) u64 64),(R (R Z4144 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5096 u14 14) u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1315,(R (R Z5725 u103 103) u106 106),Z1315,Z1315⟩,⟨Z2243,(R Z7653 u88 88),Z2243,Z2243⟩,Z3195⟩,⟨⟨(R u72 Z334 72),(R (R (R Z5167 u14 14) u78 78) u103 103),(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1500,(R (R (R Z6531 u28 28) u64 64) u92 92),Z1500,Z1500⟩,(R u45 Z2396 45),Z3498⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z5298,(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨Z1788,(R Z6882 u64 64),Z1788,Z1788⟩,(R u56 (R u52 Z2647 52) 56),Z3756⟩,⟨⟨(R u93 Z1077 93),(R Z5552 u106 106),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1984,Z7275,Z1984,Z1984⟩,Z2979,(R (R Z4172 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5114 u14 14) u78 78),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1358,(R (R Z5789 u103 103) u106 106),Z1358,Z1358⟩,⟨Z2276,(R (R Z7688 u28 28) u92 92),Z2276,Z2276⟩,Z3259⟩,⟨⟨(R u12 Z462 12),(R (R Z5190 u14 14) u78 78),(R u12 Z462 12),(R u12 Z462 12)⟩,⟨(R u29 Z1556 29),(R Z6650 u64 64),(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u80 Z2471 80),Z3566⟩,⟨⟨Z922,Z5367,Z922,Z922⟩,⟨(R u52 Z1826 52),(R Z7009 u104 104),(R u52 Z1826 52),(R u52 Z1826 52)⟩,Z2769,Z3857⟩,⟨⟨(R Z1142 u88 88),(R Z5590 u103 103),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u56 Z2044 56),(R (R Z7346 u28 28) u92 92),(R u56 Z2044 56),(R u56 Z2044 56)⟩,Z3026,(R Z4563 u106 106)⟩⟩,⟨⟨⟨(R Z191 u76 76),(R (R (R Z5131 u14 14) u78 78) u106 106),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R Z1407 u92 92),(R Z5825 u103 103),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u45 Z2308 45),(R (R (R Z7729 u28 28) u64 64) u92 92),(R u45 Z2308 45),(R u45 Z2308 45)⟩,(R Z3315 u120 120)⟩,⟨⟨Z554,Z5232,Z554,Z554⟩,⟨(R u93 Z1595 93),(R Z6805 u64 64),(R u93 Z1595 93),(R u93 Z1595 93)⟩,(R u113 Z2518 113),Z3635⟩,⟨⟨Z962,Z5432,Z962,Z962⟩,⟨(R (R Z1865 u104 104) u116 116),(R (R (R Z7120 u28 28) u92 92) u104 104),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,Z2828,Z3882⟩,⟨⟨Z1186,(R Z5633 u106 106),Z1186,Z1186⟩,⟨Z2160,(R (R (R Z7501 u28 28) u88 88) u92 92),Z2160,Z2160⟩,Z3046,(R (R Z5062 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5067 u14 14) u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1194,Z5646,Z1194,Z1194⟩,⟨Z2199,(R (R Z7517 u28 28) u92 92),Z2199,Z2199⟩,Z3051⟩,⟨⟨(R u65 Z232 65),(R (R Z5137 u14 14) u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1412,(R Z5837 u103 103),Z1412,Z1412⟩,⟨(R u109 Z2316 109),(R Z7740 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3325⟩,⟨⟨(R Z559 u76 76),Z5241,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R (R Z1630 u16 16) u64 64),(R Z6817 u64 64),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,(R u52 (R u49 Z2525 49) 52),Z3649⟩,⟨⟨Z971,Z5445,Z971,Z971⟩,⟨(R (R Z1870 u104 104) u116 116),(R (R Z7151 u64 64) u104 104),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,(R (R Z2838 u103 103) u120 120),(R (R Z4123 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5085 u14 14) u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1222 u8 8),(R Z5692 u106 106),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2230,(R (R (R Z7633 u28 28) u88 88) u92 92),Z2230,Z2230⟩,(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨(R Z298 u78 78),(R (R Z5155 u14 14) u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u93 Z1489 93),(R Z5998 u104 104),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2357 109),(R (R Z7811 u64 64) u104 104),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3432⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5276,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1750,(R Z6840 u104 104),Z1750,Z1750⟩,(R u49 Z2591 49),Z3716⟩,⟨⟨(R u52 Z1008 52),Z5521,(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨Z1967,(R Z7236 u88 88),Z1967,Z1967⟩,(R u113 Z2928 113),(R (R Z4152 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z5102 u14 14) u78 78),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1333 u28 28),(R Z5735 u106 106),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R u12 Z2252 12),(R (R Z7662 u88 88) u104 104),(R u12 Z2252 12),(R u12 Z2252 12)⟩,Z3208⟩,⟨⟨(R u80 (R u72 Z384 72) 80),(R (R (R Z5173 u14 14) u78 78) u106 106),(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u29 Z1507 29),Z6573,(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u109 Z2420 109),Z3527⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5310,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1813 u103 103),Z6950,(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R u113 Z2714 113),Z3762⟩,⟨⟨Z1095,(R Z5560 u103 103),Z1095,Z1095⟩,⟨Z1998,(R Z7324 u104 104),Z1998,Z1998⟩,(R Z2993 u106 106),(R (R Z4187 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z5119 u14 14) u78 78) u103 103),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1380,(R Z5796 u106 106),Z1380,Z1380⟩,⟨(R (R Z2294 u76 76) u106 106),(R (R Z7698 u28 28) u92 92),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,Z3293⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R Z5200 u103 103),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R u29 Z1567 29),(R (R Z6753 u28 28) u92 92),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R Z2482 u104 104),Z3589⟩,⟨⟨Z928,(R Z5396 u103 103),Z928,Z928⟩,⟨Z1831,(R Z7045 u104 104),Z1831,Z1831⟩,Z2780,Z3866⟩,⟨⟨(R Z1147 u88 88),Z5605,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u109 Z2121 109),(R Z7362 u104 104),(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3032,(R Z4647 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5072 u14 14) u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1198 u88 88),Z5657,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2210,(R Z7551 u64 64),Z2210,Z2210⟩,(R u52 Z3066 52)⟩,⟨⟨Z247,(R (R (R Z5141 u14 14) u78 78) u106 106),Z247,Z247⟩,⟨(R u29 Z1471 29),(R Z5842 u106 106),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2321 109),(R Z7769 u104 104),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3335⟩,⟨⟨(R Z563 u76 76),Z5247,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R (R Z1654 u88 88) u92 92),(R (R Z6821 u88 88) u104 104),(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,(R u113 Z2553 113),Z3675⟩,⟨⟨Z984,(R Z5456 u103 103),Z984,Z984⟩,⟨(R u109 Z1906 109),(R Z7169 u64 64),(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u56 (R u52 Z2846 52) 56),(R (R Z4131 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5089 u14 14) u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1286 93),Z5701,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2236,(R (R (R Z7638 u28 28) u88 88) u92 92),Z2236,Z2236⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z320,(R (R Z5159 u14 14) u78 78),Z320,Z320⟩,⟨(R u93 Z1493 93),(R (R (R Z6450 u28 28) u88 88) u92 92),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2383 45),Z7823,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3462⟩,⟨⟨(R Z747 u16 16),Z5284,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1760 u106 106),Z6849,(R Z1760 u106 106),(R Z1760 u106 106)⟩,(R u113 Z2615 113),Z3724⟩,⟨⟨(R (R Z1038 u88 88) u116 116),Z5527,(R (R Z1038 u88 88) u116 116),(R (R Z1038 u88 88) u116 116)⟩,⟨(R Z1972 u104 104),(R (R (R Z7247 u28 28) u64 64) u92 92),(R Z1972 u104 104),(R Z1972 u104 104)⟩,Z2946,(R (R (R Z4160 u14 14) u78 78) u103 103)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z5106 u14 14) u78 78),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1350,(R Z5762 u103 103),Z1350,Z1350⟩,⟨(R u12 Z2257 12),(R Z7669 u88 88),(R u12 Z2257 12),(R u12 Z2257 12)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u65 Z434 65),(R (R Z5178 u14 14) u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1530 93),(R Z6604 u104 104),(R u93 Z1530 93),(R u93 Z1530 93)⟩,(R Z2456 u64 64),Z3538⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5329,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1818,(R Z6975 u88 88),Z1818,Z1818⟩,Z2731,Z3793⟩,⟨⟨Z1114,(R Z5570 u106 106),Z1114,Z1114⟩,⟨Z2031,(R Z7336 u88 88),Z2031,Z2031⟩,Z2999,Z4252⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R Z5124 u14 14) u78 78),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R Z1384 u28 28),Z5809,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u45 Z2300 45),(R (R (R Z7710 u28 28) u92 92) u104 104),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3300⟩,⟨⟨Z512,Z5209,Z512,Z512⟩,⟨(R u93 Z1581 93),(R Z6767 u88 88),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u113 Z2508 113),Z3615⟩,⟨⟨Z932,(R Z5402 u106 106),Z932,Z932⟩,⟨(R u52 Z1835 52),(R Z7095 u88 88),(R u52 Z1835 52),(R u52 Z1835 52)⟩,(R Z2784 u120 120),Z3875⟩,⟨⟨Z1154,Z5619,Z1154,Z1154⟩,⟨Z2144,(R (R Z7376 u64 64) u104 104),Z2144,Z2144⟩,Z3037,(R Z4664 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5076 u14 14) u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1203,(R Z5672 u103 103),Z1203,Z1203⟩,⟨Z2217,(R Z7571 u88 88),Z2217,Z2217⟩,Z3084⟩,⟨⟨(R Z270 u8 8),(R (R Z5146 u14 14) u78 78),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u29 Z1475 29),(R Z5852 u106 106),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2328 109),(R Z7781 u64 64),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3352⟩,⟨⟨(R u12 Z580 12),Z5252,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6829 u28 28) u92 92),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2557 113),Z3688⟩,⟨⟨Z989,Z5478,Z989,Z989⟩,⟨Z1937,Z7184,Z1937,Z1937⟩,(R u56 (R u52 Z2853 52) 56),(R (R Z4139 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5093 u14 14) u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u93 Z1299 93),Z5722,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2240,(R (R (R (R Z7642 u28 28) u64 64) u88 88) u92 92),Z2240,Z2240⟩,(R Z3181 u64 64)⟩,⟨⟨(R u72 Z329 72),(R (R Z5164 u14 14) u78 78),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R u93 Z1497 93),(R (R (R Z6502 u28 28) u92 92) u104 104),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2393 45),(R Z7845 u64 64),(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3467⟩,⟨⟨(R u80 Z756 80),(R Z5295 u106 106),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨Z1765,Z6865,Z1765,Z1765⟩,(R u56 (R u52 Z2639 52) 56),Z3738⟩,⟨⟨(R u29 Z1044 29),Z5548,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1976 u104 104),(R Z7265 u104 104),(R Z1976 u104 104),(R Z1976 u104 104)⟩,Z2965,(R (R Z4168 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5110 u14 14) u78 78),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1355 u92 92),(R Z5773 u106 106),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u12 Z2262 12),(R Z7678 u88 88),(R u12 Z2262 12),(R u12 Z2262 12)⟩,Z3245⟩,⟨⟨(R u65 Z447 65),(R (R Z5184 u14 14) u78 78),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1553,(R (R Z6627 u64 64) u104 104),Z1553,Z1553⟩,(R (R Z2460 u16 16) u64 64),Z3546⟩,⟨⟨Z906,Z5352,Z906,Z906⟩,⟨Z1822,(R (R (R Z6991 u28 28) u64 64) u92 92),Z1822,Z1822⟩,(R u56 Z2750 56),Z3829⟩,⟨⟨Z1138,Z5585,Z1138,Z1138⟩,⟨(R u56 Z2038 56),(R (R Z7342 u64 64) u88 88),(R u56 Z2038 56),(R u56 Z2038 56)⟩,Z3009,Z4425⟩⟩,⟨⟨⟨(R u72 Z179 72),(R (R Z5128 u14 14) u78 78),(R u72 Z179 72),(R u72 Z179 72)⟩,⟨Z1403,(R (R Z5821 u103 103) u106 106),Z1403,Z1403⟩,⟨(R u45 Z2305 45),(R (R (R Z7717 u28 28) u64 64) u92 92),(R u45 Z2305 45),(R u45 Z2305 45)⟩,(R Z3311 u120 120)⟩,⟨⟨Z531,(R Z5227 u103 103),Z531,Z531⟩,⟨(R u93 Z1592 93),(R Z6794 u88 88),(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u113 Z2513 113),Z3619⟩,⟨⟨Z941,Z5422,Z941,Z941⟩,⟨Z1848,(R Z7111 u88 88),Z1848,Z1848⟩,(R u56 Z2796 56),Z3879⟩,⟨⟨Z1167,(R Z5629 u103 103),Z1167,Z1167⟩,⟨Z2157,(R (R Z7490 u28 28) u92 92),Z2157,Z2157⟩,Z3043,(R (R Z5059 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R (R Z5080 u14 14) u78 78) u103 103),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u56 Z1210 56),(R Z5685 u103 103),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z2223,(R (R (R Z7587 u28 28) u64 64) u92 92),Z2223,Z2223⟩,(R (R Z3103 u92 92) u116 116)⟩,⟨⟨(R u72 Z277 72),(R (R (R Z5150 u14 14) u78 78) u106 106),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R u93 Z1484 93),Z5867,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2332 45),(R Z7800 u104 104),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3375⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),Z5257,(R (R (R u12 Z591 12) u16 16) u28 28),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6834 u28 28) u92 92),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u52 (R u49 Z2578 49) 52),Z3708⟩,⟨⟨(R u52 Z996 52),Z5500,(R u52 Z996 52),(R u52 Z996 52)⟩,⟨Z1948,(R Z7229 u88 88),Z1948,Z1948⟩,Z2893,(R (R Z4145 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5097 u14 14) u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1316,(R Z5726 u103 103),Z1316,Z1316⟩,⟨Z2245,(R Z7655 u88 88),Z2245,Z2245⟩,Z3198⟩,⟨⟨Z340,(R (R (R Z5169 u14 14) u78 78) u103 103),Z340,Z340⟩,⟨(R u29 Z1501 29),(R (R (R Z6532 u28 28) u64 64) u92 92),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u45 Z2397 45),Z3500⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z5300,(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨Z1789,(R Z6883 u64 64),Z1789,Z1789⟩,(R u52 Z2652 52),Z3758⟩,⟨⟨(R u93 Z1082 93),Z5554,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1987,(R Z7277 u64 64),Z1987,Z1987⟩,Z2983,(R (R Z4179 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5115 u14 14) u78 78),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1359 u92 92),(R Z5790 u103 103),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨Z2285,(R (R (R Z7689 u28 28) u92 92) u104 104),Z2285,Z2285⟩,Z3260⟩,⟨⟨(R u12 Z463 12),(R (R Z5191 u14 14) u78 78),(R u12 Z463 12),(R u12 Z463 12)⟩,⟨(R u29 Z1557 29),(R Z6651 u64 64),(R u29 Z1557 29),(R u29 Z1557 29)⟩,Z2473,Z3570⟩,⟨⟨Z923,Z5368,Z923,Z923⟩,⟨Z1827,(R Z7011 u104 104),Z1827,Z1827⟩,Z2770,Z3860⟩,⟨⟨(R Z1143 u88 88),Z5593,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u56 Z2047 56),(R (R Z7348 u28 28) u92 92),(R u56 Z2047 56),(R u56 Z2047 56)⟩,Z3028,(R Z4592 u103 103)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z5132 u14 14) u78 78),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1408 u92 92),(R Z5826 u103 103),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u45 Z2312 45),(R (R Z7730 u28 28) u92 92),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R Z3316 u120 120)⟩,⟨⟨Z555,Z5234,Z555,Z555⟩,⟨Z1606,(R Z6806 u88 88),Z1606,Z1606⟩,(R u113 Z2521 113),Z3641⟩,⟨⟨Z967,(R Z5435 u103 103),Z967,Z967⟩,⟨(R Z1866 u104 104),(R (R Z7124 u28 28) u92 92),(R Z1866 u104 104),(R Z1866 u104 104)⟩,Z2831,Z3883⟩,⟨⟨Z1187,(R Z5636 u106 106),Z1187,Z1187⟩,⟨Z2162,(R Z7503 u88 88),Z2162,Z2162⟩,Z3047,(R (R Z5063 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5068 u14 14) u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1195 u88 88),Z5652,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2203,(R (R (R Z7521 u28 28) u64 64) u92 92),Z2203,Z2203⟩,Z3052⟩,⟨⟨(R u65 Z233 65),(R (R Z5138 u14 14) u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u29 Z1468 29),(R Z5838 u106 106),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2317 109),(R Z7741 u104 104),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3328⟩,⟨⟨(R Z560 u76 76),Z5242,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z6818 u28 28) u88 88) u92 92),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,(R u52 (R u49 Z2526 49) 52),Z3651⟩,⟨⟨Z979,(R Z5446 u103 103),Z979,Z979⟩,⟨Z1871,Z7153,Z1871,Z1871⟩,(R u56 (R u52 Z2841 52) 56),(R (R Z4124 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5086 u14 14) u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1254,Z5693,Z1254,Z1254⟩,⟨Z2232,(R (R (R Z7634 u28 28) u88 88) u92 92),Z2232,Z2232⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z300,(R (R Z5156 u14 14) u78 78),Z300,Z300⟩,⟨(R u93 Z1490 93),Z6001,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2358 109),(R (R Z7814 u64 64) u104 104),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3434⟩,⟨⟨Z724,(R Z5277 u103 103),Z724,Z724⟩,⟨Z1751,Z6841,Z1751,Z1751⟩,(R u113 Z2612 113),Z3718⟩,⟨⟨Z1018,Z5523,Z1018,Z1018⟩,⟨Z1968,(R (R (R Z7240 u28 28) u92 92) u104 104),Z1968,Z1968⟩,(R u113 Z2933 113),(R (R Z4155 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5103 u14 14) u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1341,(R Z5736 u106 106),Z1341,Z1341⟩,⟨Z2253,(R (R Z7663 u88 88) u104 104),Z2253,Z2253⟩,Z3209⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R (R (R Z5175 u14 14) u78 78) u106 106),(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u29 Z1509 29),(R Z6599 u64 64),(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u109 Z2421 109),Z3528⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5311,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1814 u103 103),Z6952,(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R u113 Z2719 113),Z3763⟩,⟨⟨Z1107,(R Z5561 u103 103),Z1107,Z1107⟩,⟨Z1999,(R (R (R Z7332 u28 28) u88 88) u92 92),Z1999,Z1999⟩,(R Z2995 u106 106),(R (R Z4188 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z5120 u14 14) u78 78) u106 106),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1381 u28 28),(R Z5799 u106 106),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u45 Z2297 45),(R (R (R Z7705 u28 28) u92 92) u104 104),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3294⟩,⟨⟨(R (R (R Z507 u76 76) u78 78) u106 106),(R Z5201 u106 106),(R (R (R Z507 u76 76) u78 78) u106 106),(R (R (R Z507 u76 76) u78 78) u106 106)⟩,⟨(R u29 Z1568 29),Z6754,(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u49 Z2505 49),Z3591⟩,⟨⟨Z929,(R Z5397 u106 106),Z929,Z929⟩,⟨(R u52 Z1832 52),(R Z7056 u88 88),(R u52 Z1832 52),(R u52 Z1832 52)⟩,(R Z2781 u120 120),Z3868⟩,⟨⟨Z1148,Z5606,Z1148,Z1148⟩,⟨(R u109 Z2122 109),(R Z7370 u104 104),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3033,(R Z4651 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5073 u14 14) u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1199 u88 88),Z5660,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2211,(R (R (R Z7567 u28 28) u88 88) u92 92),Z2211,Z2211⟩,(R (R Z3075 u28 28) u64 64)⟩,⟨⟨Z257,(R (R Z5142 u14 14) u78 78),Z257,Z257⟩,⟨(R u29 Z1472 29),(R Z5844 u106 106),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2322 109),(R Z7774 u104 104),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3339⟩,⟨⟨(R u12 Z567 12),Z5248,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6822 u88 88),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2554 113),Z3677⟩,⟨⟨Z985,Z5459,Z985,Z985⟩,⟨(R u109 Z1917 109),(R Z7176 u88 88),(R u109 Z1917 109),(R u109 Z1917 109)⟩,(R u56 (R u52 Z2847 52) 56),(R (R Z4132 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5090 u14 14) u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u93 Z1287 93),Z5707,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2237,(R (R (R Z7639 u28 28) u88 88) u92 92),Z2237,Z2237⟩,Z3158⟩,⟨⟨(R Z321 u8 8),(R (R Z5160 u14 14) u78 78),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u93 Z1494 93),(R (R (R Z6452 u28 28) u88 88) u92 92),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2384 45),(R Z7826 u64 64),(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3463⟩,⟨⟨(R Z748 u16 16),(R Z5286 u103 103),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1761,(R Z6855 u64 64),Z1761,Z1761⟩,(R u113 Z2616 113),Z3733⟩,⟨⟨(R (R (R Z1040 u88 88) u92 92) u116 116),Z5537,(R (R (R Z1040 u88 88) u92 92) u116 116),(R (R (R Z1040 u88 88) u92 92) u116 116)⟩,⟨(R Z1973 u104 104),Z7248,(R Z1973 u104 104),(R Z1973 u104 104)⟩,Z2958,(R (R (R Z4163 u14 14) u78 78) u106 106)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R (R Z5107 u14 14) u78 78) u103 103),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1351,(R Z5767 u103 103),Z1351,Z1351⟩,⟨(R u12 Z2258 12),(R Z7670 u88 88),(R u12 Z2258 12),(R u12 Z2258 12)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u65 Z440 65),(R (R Z5180 u14 14) u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1531 93),(R Z6610 u104 104),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R Z2457 u16 16),Z3540⟩,⟨⟨Z883,Z5334,Z883,Z883⟩,⟨Z1819,(R (R Z6981 u64 64) u88 88),Z1819,Z1819⟩,Z2734,Z3801⟩,⟨⟨Z1116,Z5574,Z1116,Z1116⟩,⟨Z2032,(R Z7338 u88 88),Z2032,Z2032⟩,Z3005,Z4328⟩⟩,⟨⟨⟨(R u72 Z173 72),(R (R Z5125 u14 14) u78 78),(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R Z1385 u28 28),Z5814,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u45 Z2301 45),(R (R (R (R Z7711 u28 28) u64 64) u92 92) u104 104),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3302⟩,⟨⟨(R u12 Z518 12),Z5210,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u93 Z1583 93),(R (R Z6768 u28 28) u92 92),(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R u113 Z2509 113),Z3616⟩,⟨⟨Z933,Z5403,Z933,Z933⟩,⟨(R u52 Z1837 52),Z7100,(R u52 Z1837 52),(R u52 Z1837 52)⟩,(R Z2786 u120 120),Z3876⟩,⟨⟨Z1155,Z5624,Z1155,Z1155⟩,⟨Z2145,Z7379,Z2145,Z2145⟩,Z3038,(R Z4668 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5077 u14 14) u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u56 Z1205 56),Z5674,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z2219,(R (R Z7577 u64 64) u88 88),Z2219,Z2219⟩,Z3090⟩,⟨⟨(R (R Z271 u8 8) u14 14),(R (R Z5147 u14 14) u78 78),(R (R Z271 u8 8) u14 14),(R (R Z271 u8 8) u14 14)⟩,⟨(R u29 Z1476 29),Z5854,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2329,(R Z7793 u64 64),Z2329,Z2329⟩,Z3359⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z5253,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6830 u28 28) u92 92),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2558 113),Z3689⟩,⟨⟨Z992,Z5479,Z992,Z992⟩,⟨Z1943,(R Z7187 u64 64),Z1943,Z1943⟩,(R u56 Z2856 56),(R (R Z4140 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z5094 u14 14) u78 78) u103 103),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1304,Z5723,Z1304,Z1304⟩,⟨Z2241,(R Z7643 u88 88),Z2241,Z2241⟩,(R Z3182 u64 64)⟩,⟨⟨(R u72 Z331 72),(R (R (R (R Z5165 u14 14) u78 78) u103 103) u106 106),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u93 Z1498 93),(R (R (R Z6504 u28 28) u92 92) u104 104),(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u45 Z2394 45),Z3491⟩,⟨⟨(R u80 Z757 80),(R Z5296 u106 106),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨Z1770,(R Z6868 u64 64),Z1770,Z1770⟩,(R u56 (R u52 Z2645 52) 56),Z3739⟩,⟨⟨(R u93 Z1070 93),Z5550,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1978,(R Z7268 u104 104),Z1978,Z1978⟩,Z2973,(R (R Z4169 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5112 u14 14) u78 78),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1356 u92 92),Z5780,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2273,(R (R Z7681 u64 64) u88 88),Z2273,Z2273⟩,Z3254⟩,⟨⟨Z455,(R (R Z5185 u14 14) u78 78),Z455,Z455⟩,⟨(R u29 Z1554 29),(R (R Z6628 u64 64) u104 104),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R (R Z2461 u16 16) u64 64),Z3563⟩,⟨⟨Z920,(R Z5356 u106 106),Z920,Z920⟩,⟨Z1823,(R Z7001 u104 104),Z1823,Z1823⟩,Z2754,Z3830⟩,⟨⟨Z1139,Z5586,Z1139,Z1139⟩,⟨Z2041,(R (R Z7343 u28 28) u92 92),Z2041,Z2041⟩,Z3018,Z4520⟩⟩,⟨⟨⟨(R u72 Z180 72),(R (R Z5129 u14 14) u78 78),(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1404,(R (R Z5822 u103 103) u106 106),Z1404,Z1404⟩,⟨(R u45 Z2306 45),(R (R Z7723 u28 28) u92 92),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R Z3312 u120 120)⟩,⟨⟨Z550,(R Z5228 u106 106),Z550,Z550⟩,⟨(R u93 Z1593 93),(R (R Z6795 u28 28) u92 92),(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u113 Z2515 113),Z3620⟩,⟨⟨Z959,Z5426,Z959,Z959⟩,⟨Z1853,(R Z7116 u88 88),Z1853,Z1853⟩,(R u56 Z2797 56),Z3880⟩,⟨⟨Z1170,(R Z5630 u103 103),Z1170,Z1170⟩,⟨Z2158,Z7494,Z2158,Z2158⟩,Z3044,(R (R Z5060 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R (R Z5081 u14 14) u78 78) u106 106),Z35,Z35⟩,⟨(R u56 Z1214 56),(R Z5686 u103 103),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z2224,(R (R Z7611 u64 64) u104 104),Z2224,Z2224⟩,(R (R Z3104 u92 92) u116 116)⟩,⟨⟨(R u72 Z285 72),(R (R Z5151 u14 14) u78 78),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u93 Z1485 93),(R (R Z5986 u28 28) u92 92),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2334 45),(R Z7801 u104 104),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3382⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z5261 u106 106),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1712,(R (R Z6835 u28 28) u92 92),Z1712,Z1712⟩,(R u52 (R u49 Z2579 49) 52),Z3710⟩,⟨⟨(R u52 Z999 52),Z5501,(R u52 Z999 52),(R u52 Z999 52)⟩,⟨Z1956,(R (R Z7230 u88 88) u104 104),Z1956,Z1956⟩,(R u49 Z2895 49),(R (R Z4147 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5099 u14 14) u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1328 u28 28),(R Z5729 u103 103),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R u12 Z2246 12),(R Z7658 u88 88),(R u12 Z2246 12),(R u12 Z2246 12)⟩,Z3205⟩,⟨⟨Z343,(R (R (R Z5170 u14 14) u78 78) u103 103),Z343,Z343⟩,⟨(R u29 Z1502 29),Z6533,(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u45 Z2398 45),Z3501⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z5302,(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨Z1799,(R (R Z6921 u28 28) u92 92),Z1799,Z1799⟩,Z2705,Z3759⟩,⟨⟨(R u93 Z1083 93),Z5556,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1990,Z7307,Z1990,Z1990⟩,Z2985,(R (R Z4180 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5116 u14 14) u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1360,(R Z5793 u103 103),Z1360,Z1360⟩,⟨(R (R Z2290 u76 76) u106 106),(R (R Z7690 u28 28) u92 92),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,Z3261⟩,⟨⟨(R u12 Z473 12),(R (R Z5192 u14 14) u78 78),(R u12 Z473 12),(R u12 Z473 12)⟩,⟨(R u29 Z1564 29),(R Z6652 u64 64),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u80 Z2474 80),Z3572⟩,⟨⟨Z924,Z5370,Z924,Z924⟩,⟨(R u52 Z1828 52),(R (R Z7015 u64 64) u104 104),(R u52 Z1828 52),(R u52 Z1828 52)⟩,Z2777,Z3861⟩,⟨⟨(R Z1144 u88 88),(R Z5600 u103 103),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R Z2052 u8 8),(R (R (R Z7352 u28 28) u64 64) u92 92),(R Z2052 u8 8),(R Z2052 u8 8)⟩,Z3029,Z4616⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z5133 u14 14) u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1409 u92 92),(R Z5827 u103 103),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 Z2313 109),(R (R (R Z7732 u28 28) u64 64) u92 92),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3317⟩,⟨⟨Z556,Z5236,Z556,Z556⟩,⟨(R (R Z1627 u16 16) u28 28),(R (R Z6807 u28 28) u92 92),(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,Z2522,Z3642⟩,⟨⟨Z968,Z5437,Z968,Z968⟩,⟨(R (R Z1867 u104 104) u116 116),(R (R (R Z7127 u28 28) u64 64) u92 92),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,(R (R Z2834 u103 103) u120 120),Z3884⟩,⟨⟨Z1191,Z5638,Z1191,Z1191⟩,⟨Z2189,(R Z7505 u88 88),Z2189,Z2189⟩,Z3048,(R (R Z5064 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5070 u14 14) u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1196 u88 88),Z5654,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2204,Z7534,Z2204,Z2204⟩,(R u52 Z3054 52)⟩,⟨⟨(R u65 Z239 65),(R (R Z5139 u14 14) u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u29 Z1469 29),(R Z5840 u106 106),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2318 109),(R (R Z7747 u64 64) u104 104),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3331⟩,⟨⟨(R Z561 u76 76),Z5244,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),(R Z6819 u88 88),(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,(R u49 Z2530 49),Z3671⟩,⟨⟨Z980,Z5452,Z980,Z980⟩,⟨(R u45 Z1873 45),Z7154,(R u45 Z1873 45),(R u45 Z1873 45)⟩,(R u56 Z2843 56),(R (R Z4126 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5087 u14 14) u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u29 Z1255 29),Z5697,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2233,(R (R (R (R Z7635 u28 28) u88 88) u92 92) u104 104),Z2233,Z2233⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z316,(R (R (R Z5157 u14 14) u78 78) u103 103),Z316,Z316⟩,⟨(R u93 Z1491 93),(R Z6230 u64 64),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2363 109),(R (R Z7816 u64 64) u104 104),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3439⟩,⟨⟨(R Z745 u16 16),Z5279,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1757,(R Z6847 u64 64),Z1757,Z1757⟩,(R u113 Z2613 113),Z3719⟩,⟨⟨(R (R Z1036 u88 88) u92 92),(R Z5525 u106 106),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z1969,(R (R Z7241 u28 28) u92 92),Z1969,Z1969⟩,(R u113 Z2934 113),(R (R Z4156 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5104 u14 14) u78 78),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1342,Z5740,Z1342,Z1342⟩,⟨Z2254,(R (R (R Z7666 u64 64) u88 88) u104 104),Z2254,Z2254⟩,Z3211⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),(R (R (R Z5176 u14 14) u78 78) u106 106),(R (R (R u72 Z402 72) u88 88) u104 104),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨(R u93 Z1527 93),(R Z6601 u104 104),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u109 Z2424 109),Z3531⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5321,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1815,(R Z6973 u88 88),Z1815,Z1815⟩,(R u113 Z2720 113),Z3764⟩,⟨⟨Z1108,(R Z5563 u103 103),Z1108,Z1108⟩,⟨Z2001,(R Z7334 u88 88),Z2001,Z2001⟩,(R Z2996 u106 106),Z4196⟩⟩,⟨⟨⟨Z139,(R (R Z5121 u14 14) u78 78),Z139,Z139⟩,⟨(R Z1382 u28 28),(R Z5800 u106 106),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u45 Z2298 45),(R (R (R Z7707 u28 28) u92 92) u104 104),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3296⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u106 106),Z5203,(R (R (R Z508 u76 76) u78 78) u106 106),(R (R (R Z508 u76 76) u78 78) u106 106)⟩,⟨(R u29 Z1569 29),(R Z6756 u104 104),(R u29 Z1569 29),(R u29 Z1569 29)⟩,(R u113 Z2506 113),Z3613⟩,⟨⟨Z930,(R Z5398 u106 106),Z930,Z930⟩,⟨Z1833,(R Z7060 u104 104),Z1833,Z1833⟩,(R Z2782 u120 120),Z3873⟩,⟨⟨Z1149,Z5615,Z1149,Z1149⟩,⟨(R u109 Z2128 109),(R Z7373 u104 104),(R u109 Z2128 109),(R u109 Z2128 109)⟩,Z3034,(R Z4652 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5074 u14 14) u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1200,(R Z5664 u103 103),Z1200,Z1200⟩,⟨Z2212,(R Z7569 u88 88),Z2212,Z2212⟩,Z3079⟩,⟨⟨Z266,(R (R Z5143 u14 14) u78 78),Z266,Z266⟩,⟨(R u29 Z1473 29),(R Z5850 u106 106),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2325 109),(R (R Z7775 u64 64) u104 104),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3341⟩,⟨⟨(R u12 Z569 12),(R Z5250 u103 103),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6825 u88 88),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2555 113),Z3680⟩,⟨⟨Z986,(R Z5473 u103 103),Z986,Z986⟩,⟨(R Z1920 u103 103),(R (R Z7177 u28 28) u92 92),(R Z1920 u103 103),(R Z1920 u103 103)⟩,(R u56 Z2850 56),(R (R Z4135 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5091 u14 14) u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u93 Z1292 93),(R Z5717 u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2238,(R (R (R Z7640 u28 28) u88 88) u92 92),Z2238,Z2238⟩,(R Z3179 u64 64)⟩,⟨⟨(R Z323 u8 8),(R (R Z5162 u14 14) u78 78),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u93 Z1495 93),(R Z6467 u88 88),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2385 45),(R Z7829 u64 64),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3464⟩,⟨⟨Z750,(R Z5289 u103 103),Z750,Z750⟩,⟨(R Z1762 u106 106),(R Z6856 u104 104),(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R u113 Z2617 113),Z3735⟩,⟨⟨(R (R (R Z1041 u88 88) u92 92) u116 116),(R Z5543 u103 103),(R (R (R Z1041 u88 88) u92 92) u116 116),(R (R (R Z1041 u88 88) u92 92) u116 116)⟩,⟨(R Z1974 u104 104),(R Z7249 u104 104),(R Z1974 u104 104),(R Z1974 u104 104)⟩,Z2959,(R (R (R Z4164 u14 14) u78 78) u106 106)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R (R Z5108 u14 14) u78 78) u106 106),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1353,(R Z5768 u106 106),Z1353,Z1353⟩,⟨(R u12 Z2260 12),(R Z7671 u88 88),(R u12 Z2260 12),(R u12 Z2260 12)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u65 Z441 65),(R (R Z5181 u14 14) u78 78),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1533 93),(R (R Z6625 u64 64) u104 104),(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R (R Z2458 u16 16) u64 64),Z3542⟩,⟨⟨Z894,Z5335,Z894,Z894⟩,⟨Z1820,(R (R (R Z6984 u28 28) u92 92) u104 104),Z1820,Z1820⟩,(R u56 Z2748 56),Z3826⟩,⟨⟨Z1117,Z5576,Z1117,Z1117⟩,⟨(R u56 Z2033 56),(R Z7339 u88 88),(R u56 Z2033 56),(R u56 Z2033 56)⟩,Z3006,Z4336⟩⟩,⟨⟨⟨(R u72 Z174 72),(R (R Z5126 u14 14) u78 78),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1400,(R (R Z5817 u103 103) u106 106),Z1400,Z1400⟩,⟨(R u45 Z2302 45),(R (R Z7715 u28 28) u92 92),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3303⟩,⟨⟨(R u12 Z519 12),Z5216,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u93 Z1590 93),(R Z6771 u104 104),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u113 Z2511 113),Z3617⟩,⟨⟨Z934,Z5409,Z934,Z934⟩,⟨(R u52 Z1838 52),(R Z7106 u64 64),(R u52 Z1838 52),(R u52 Z1838 52)⟩,Z2787,Z3877⟩,⟨⟨Z1158,(R Z5626 u103 103),Z1158,Z1158⟩,⟨Z2154,(R Z7382 u64 64),Z2154,Z2154⟩,Z3041,(R (R Z5057 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5078 u14 14) u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1206,Z5679,Z1206,Z1206⟩,⟨Z2220,(R (R (R Z7580 u28 28) u92 92) u104 104),Z2220,Z2220⟩,(R (R Z3100 u92 92) u116 116)⟩,⟨⟨(R (R Z273 u8 8) u14 14),(R (R Z5148 u14 14) u78 78),(R (R Z273 u8 8) u14 14),(R (R Z273 u8 8) u14 14)⟩,⟨(R u29 Z1477 29),Z5856,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2330 45),(R Z7798 u104 104),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3372⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),Z5255,(R (R (R u12 Z588 12) u16 16) u28 28),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z6831 u28 28) u92 92) u104 104),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R Z2574 u116 116),Z3690⟩,⟨⟨(R u52 Z993 52),(R Z5482 u103 103),(R u52 Z993 52),(R u52 Z993 52)⟩,⟨Z1945,(R Z7203 u88 88),Z1945,Z1945⟩,(R u56 (R u52 Z2859 52) 56),(R (R Z4143 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z5095 u14 14) u78 78) u106 106),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1307,Z5724,Z1307,Z1307⟩,⟨Z2242,(R (R Z7651 u64 64) u88 88),Z2242,Z2242⟩,Z3183⟩,⟨⟨(R u72 Z332 72),(R (R (R Z5166 u14 14) u78 78) u103 103),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u93 Z1499 93),(R (R Z6514 u28 28) u92 92),(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u45 Z2395 45),Z3496⟩,⟨⟨Z776,(R Z5297 u106 106),Z776,Z776⟩,⟨Z1787,(R Z6880 u64 64),Z1787,Z1787⟩,(R u56 (R u52 Z2646 52) 56),Z3741⟩,⟨⟨(R u93 Z1076 93),(R Z5551 u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1983,(R (R Z7271 u64 64) u104 104),Z1983,Z1983⟩,Z2976,(R (R Z4171 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5113 u14 14) u78 78),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1357 u92 92),Z5787,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2274,(R (R Z7684 u64 64) u88 88),Z2274,Z2274⟩,Z3258⟩,⟨⟨Z459,(R (R Z5186 u14 14) u78 78),Z459,Z459⟩,⟨(R u29 Z1555 29),Z6635,(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u80 Z2468 80),Z3564⟩,⟨⟨Z921,Z5362,Z921,Z921⟩,⟨(R u52 Z1824 52),Z7004,(R u52 Z1824 52),(R u52 Z1824 52)⟩,Z2768,Z3854⟩,⟨⟨Z1140,Z5588,Z1140,Z1140⟩,⟨(R u56 Z2042 56),(R (R (R Z7345 u28 28) u92 92) u104 104),(R u56 Z2042 56),(R u56 Z2042 56)⟩,Z3023,(R Z4527 u106 106)⟩⟩,⟨⟨⟨(R u72 Z186 72),(R (R (R Z5130 u14 14) u78 78) u103 103),(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1406,(R Z5823 u103 103),Z1406,Z1406⟩,⟨(R u45 Z2307 45),(R (R (R Z7726 u28 28) u64 64) u92 92),(R u45 Z2307 45),(R u45 Z2307 45)⟩,(R Z3314 u120 120)⟩,⟨⟨Z551,Z5230,Z551,Z551⟩,⟨(R u93 Z1594 93),Z6799,(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R u113 Z2516 113),Z3633⟩,⟨⟨Z960,Z5431,Z960,Z960⟩,⟨Z1859,(R (R Z7117 u64 64) u88 88),Z1859,Z1859⟩,Z2807,Z3881⟩,⟨⟨Z1172,(R Z5631 u103 103),Z1172,Z1172⟩,⟨Z2159,(R Z7500 u64 64),Z2159,Z2159⟩,Z3045,(R (R Z5061 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z5082 u14 14) u78 78),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u56 Z1216 56),(R Z5687 u106 106),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2225,Z7614,Z2225,Z2225⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R u72 Z286 72),(R (R Z5152 u14 14) u78 78),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R u93 Z1486 93),Z5989,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2335 45),(R (R Z7802 u64 64) u104 104),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3384⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5262,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1735,(R (R (R Z6838 u28 28) u64 64) u92 92),Z1735,Z1735⟩,(R u49 Z2589 49),Z3713⟩,⟨⟨(R u52 Z1002 52),Z5512,(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨Z1957,(R Z7231 u88 88),Z1957,Z1957⟩,(R u113 Z2921 113),(R (R Z4148 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5100 u14 14) u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1329 u28 28),(R Z5730 u103 103),(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨Z2248,(R (R Z7659 u64 64) u88 88),Z2248,Z2248⟩,Z3206⟩,⟨⟨(R Z352 u103 103),(R (R (R Z5171 u14 14) u78 78) u103 103),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u29 Z1504 29),Z6541,(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R u109 Z2409 109),Z3505⟩,⟨⟨(R u80 (R (R Z826 u76 76) u78 78) 80),Z5304,(R u80 (R (R Z826 u76 76) u78 78) 80),(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,⟨Z1800,(R Z6924 u104 104),Z1800,Z1800⟩,(R u113 Z2708 113),Z3760⟩,⟨⟨(R u93 Z1088 93),Z5557,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1995,(R Z7308 u88 88),Z1995,Z1995⟩,Z2987,(R (R Z4183 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5117 u14 14) u78 78),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1375,(R Z5794 u103 103),Z1375,Z1375⟩,⟨(R (R Z2291 u76 76) u106 106),(R (R (R Z7696 u28 28) u64 64) u92 92),(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,Z3263⟩,⟨⟨(R u12 Z474 12),Z5194,(R u12 Z474 12),(R u12 Z474 12)⟩,⟨(R u29 Z1565 29),Z6750,(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u80 Z2477 80),Z3574⟩,⟨⟨Z926,Z5377,Z926,Z926⟩,⟨Z1829,Z7017,Z1829,Z1829⟩,Z2778,Z3863⟩,⟨⟨(R Z1145 u88 88),(R Z5601 u106 106),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2083,Z7353,Z2083,Z2083⟩,Z3030,(R Z4627 u103 103)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z5135 u14 14) u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1410 u92 92),(R Z5831 u103 103),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 Z2314 109),(R Z7733 u104 104),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3319⟩,⟨⟨Z557,(R Z5239 u103 103),Z557,Z557⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z6810 u104 104),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,(R u52 (R u49 Z2523 49) 52),Z3644⟩,⟨⟨Z969,Z5440,Z969,Z969⟩,⟨(R Z1868 u116 116),Z7138,(R Z1868 u116 116),(R Z1868 u116 116)⟩,(R (R Z2836 u103 103) u120 120),Z3885⟩,⟨⟨Z1192,Z5641,Z1192,Z1192⟩,⟨Z2197,(R (R Z7511 u64 64) u88 88),Z2197,Z2197⟩,Z3049,(R (R (R Z5065 u14 14) u78 78) u103 103)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27283 ok27283)
