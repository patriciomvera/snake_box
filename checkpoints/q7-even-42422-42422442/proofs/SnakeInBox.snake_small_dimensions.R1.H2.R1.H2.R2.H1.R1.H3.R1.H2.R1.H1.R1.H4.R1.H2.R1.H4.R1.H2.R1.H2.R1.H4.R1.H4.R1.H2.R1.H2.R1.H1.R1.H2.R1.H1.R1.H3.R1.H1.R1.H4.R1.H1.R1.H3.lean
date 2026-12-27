import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1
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
private def s34866 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375457) (lf 118760409694240) (lf 57349)) (node (lf 127005338427527) (lf 6715326495137909162008) (lf 127005338427527) (lf 127005338427527)) (node (lf 125908377247941) (lf 698134917183275016) (lf 125908377247941) (lf 125908377247941)) (node (lf 7047274535) (lf 8707529810309797806088) (lf 7047274535) (lf 7047274535))) (node (node (lf 110511187370117) (lf 954846689523949592) (lf 1071975469710950438) (lf 110511187370117)) (node (lf 91277957943850287122169870) (lf 109962706092076) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 130305886822541) (lf 137998641790996) (lf 130305886822541) (lf 130305886822541)) (node (lf 2105577) (lf 140751984984072) (lf 2105577) (lf 2105577))) (node (node (lf 14161207443) (lf 864785697394393132) (lf 140751985492038) (lf 14161207443)) (node (lf 135802102669463) (lf 7527046288075924013086) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804250415255) (lf 1130504672680280102) (lf 135804250415255) (lf 135804250415255)) (node (lf 139104664527037) (lf 1153030365653811212) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 101715094462601) (lf 774706000279355408) (lf 101715094462601) (lf 101715094462601)) (node (lf 2056347) (lf 7527091332868290822190) (lf 2056347) (lf 2056347)) (node (lf 6510338135) (lf 1044943975603830854) (lf 6510338135) (lf 6510338135)) (node (lf 3522863) (lf 828743699055116308) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1335443) (lf 3211631) (lf 140753326932000) (lf 1335443)) (node (lf 3825606693) (lf 6715398552731947221016) (lf 3825606693) (lf 3825606693)) (node (lf 1035945575395639430) (lf 1130504670667014152) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1908841) (lf 1062924286098145288) (lf 1908841) (lf 1908841))) (node (node (lf 42332338626565) (lf 13087703092) (lf 1044942872669356080) (lf 42332338626565)) (node (lf 35737416622097) (lf 138550143057966) (lf 35737416622097) (lf 35737416622097)) (node (lf 5704933395) (lf 1130512368188047382) (lf 5704933395) (lf 5704933395)) (node (lf 7852564533) (lf 7305550241306580729868) (lf 7852564533) (lf 7852564533))) (node (node (lf 954862087250813074) (lf 1135014320159031342) (lf 140753998905462) (lf 954862087250813074)) (node (lf 35737953558553) (lf 7822230222052832739358) (lf 35737953558553) (lf 35737953558553)) (node (lf 123709622509721) (lf 140754334040102) (lf 123709622509721) (lf 123709622509721)) (node (lf 141304157438144) (lf 891790796242812942) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 1269899) (lf 1135001672419213328) (lf 1269899) (lf 1269899)) (node (lf 4362592311) (lf 8265105211006091182126) (lf 4362592311) (lf 4362592311)) (node (lf 1585320401457348640) (lf 1062977065811017832) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3375425) (lf 118757322391574) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13221601413) (lf 3416479) (lf 1098968476816900132) (lf 13221601413)) (node (lf 15772000427) (lf 9297978751853001097240) (lf 15772000427) (lf 15772000427)) (node (lf 128106595147913) (lf 1130484879725854732) (lf 128106595147913) (lf 128106595147913)) (node (lf 13429720636300764741676) (lf 8560036922513145774088) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 25840603766799) (lf 639043) (lf 140753998102576) (lf 25840603766799)) (node (lf 93091568025198314593337380) (lf 123157516910646) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 119311307530437) (lf 138001997414432) (lf 119311307530437) (lf 119311307530437)) (node (lf 974963) (lf 891789696731185164) (lf 974963) (lf 974963))) (node (node (lf 118208171548823) (lf 107215269249088) (lf 118208171548823) (lf 118208171548823)) (node (lf 101717107974297) (lf 9298077834343338311710) (lf 101717107974297) (lf 101717107974297)) (node (lf 778267) (lf 134150821412912) (lf 778267) (lf 778267)) (node (lf 3211535) (lf 1071934784022118414) (lf 3211535) (lf 3211535))) (node (node (lf 53328528793625) (lf 100060793061392) (lf 53328528793625) (lf 53328528793625)) (node (lf 864796144030826654) (lf 9298167918430513791028) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1876163) (lf 140754334695542) (lf 1876163) (lf 1876163)) (node (lf 3408201) (lf 90163174998048) (lf 3408201) (lf 3408201)))) (node (node (node (lf 13355786375) (lf 95668450738192) (lf 9076897052742051069988) (lf 13355786375)) (node (lf 130303739076749) (lf 94568603549726) (lf 130303739076749) (lf 130303739076749)) (node (lf 1053954476615417994) (lf 1130494775464869902) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7449960527) (lf 8560117987306438590472) (lf 7449960527) (lf 7449960527))) (node (node (lf 26939175854093) (lf 783715955963707422) (lf 9002902928456405270596) (lf 26939175854093)) (node (lf 9002839869819446395028) (lf 116561923440716) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9003002018649834291348) (lf 137999715532836) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 7986815033) (lf 1153012773467504652) (lf 7986815033) (lf 7986815033))) (node (node (lf 18143619768341) (lf 954846689523597328) (lf 18143619768341) (lf 18143619768341)) (node (lf 417835) (lf 9297969755648862617644) (lf 417835) (lf 417835)) (node (lf 1663131) (lf 1130512371275055172) (lf 1663131) (lf 1663131)) (node (lf 3473695) (lf 140751985033230) (lf 3473695) (lf 3473695))) (node (node (lf 1351717) (lf 86871619387416) (lf 1351717) (lf 1351717)) (node (lf 140750441906360) (lf 918839882334961728) (lf 140750441906360) (lf 140750441906360)) (node (lf 7315693637) (lf 1152998479547695112) (lf 7315693637) (lf 7315693637)) (node (lf 3375445) (lf 107756703318048) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1106053) (lf 3490145) (lf 1044943972181000224) (lf 1106053)) (node (lf 1035927981061849222) (lf 7822131139562495524888) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8412634141899923931268) (lf 698139315229851656) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6912794663) (lf 6789077433839769534472) (lf 6912794663) (lf 6912794663))) (node (node (lf 900803497552822404) (lf 10603749406) (lf 1153049059096592422) (lf 900803497552822404)) (node (lf 131403384938639) (lf 117659287601196) (lf 131403384938639) (lf 131403384938639)) (node (lf 12322920488879339946054) (lf 1130531059751780372) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 16577896691) (lf 1153049057083326472) (lf 16577896691) (lf 16577896691))) (node (node (lf 10182981059645284720658) (lf 107213927071788) (lf 1153051260267364422) (lf 10182981059645284720658)) (node (lf 7010591510958326464662) (lf 6715398556030482104350) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804653068487) (lf 1130512369261789222) (lf 135804653068487) (lf 135804653068487)) (node (lf 9445872513899808129212) (lf 1108004264985149452) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 119307280490633) (lf 864777994168942608) (lf 119307280490633) (lf 119307280490633)) (node (lf 4362575917) (lf 7527136368864564609070) (lf 4362575917) (lf 4362575917)) (node (lf 6376054863) (lf 1130534361642156102) (lf 6376054863) (lf 6376054863)) (node (lf 3424565) (lf 8707754996888236507156) (lf 3424565) (lf 3424565)))) (node (node (node (lf 872488965) (lf 3252619) (lf 747687701318516772) (lf 872488965)) (node (lf 7046897701) (lf 7822203197156533583896) (lf 7046897701) (lf 7046897701)) (node (lf 57729259986953) (lf 118757658787848) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449960523) (lf 6125057697579801018376) (lf 7449960523) (lf 7449960523))) (node (node (lf 9887797121270329483268) (lf 12885426211) (lf 127557845188656) (lf 9887797121270329483268)) (node (lf 4362477585) (lf 112162266251316) (lf 4362477585) (lf 4362477585)) (node (lf 16309199059) (lf 1062934734277804054) (lf 16309199059) (lf 16309199059)) (node (lf 139104664576181) (lf 8781289767206029213708) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1237015) (lf 107214463942708) (lf 1153056760107286632) (lf 1237015)) (node (lf 3825655833) (lf 7527091324072197799966) (lf 3825655833) (lf 3825655833)) (node (lf 119311307448473) (lf 138001863180336) (lf 119311307448473) (lf 119311307448473)) (node (lf 3293443) (lf 1071934784021987342) (lf 3293443) (lf 3293443))) (node (node (lf 86441664369572614550798358) (lf 900815587817930768) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 4228309039) (lf 7527136372163099492404) (lf 4228309039) (lf 4228309039)) (node (lf 15101321433) (lf 1099005862830047336) (lf 15101321433) (lf 15101321433)) (node (lf 3506497) (lf 972867689532129302) (lf 3506497) (lf 3506497)))) (node (node (node (lf 7231862348606289805445) (lf 3539325) (lf 8560118002699601379364) (lf 7231862348606289805445)) (node (lf 59926672416811) (lf 8265006119719660945432) (lf 59926672416811) (lf 59926672416811)) (node (lf 128107668906181) (lf 747682759690207244) (lf 128107668906181) (lf 128107668906181)) (node (lf 15906726061) (lf 828737101985349640) (lf 15906726061) (lf 15906726061))) (node (node (lf 81604190059559036492267526) (lf 14228676692) (lf 972886383511781432) (lf 81604190059559036492267526)) (node (lf 134702322573477) (lf 12885540928) (lf 134702322573477) (lf 134702322573477)) (node (lf 121510599237781) (lf 127553751547936) (lf 121510599237781) (lf 121510599237781)) (node (lf 7986798679) (lf 1098955282677235724) (lf 7986798679) (lf 7986798679))) (node (node (lf 100615985488019) (lf 117660831105102) (lf 100615985488019) (lf 100615985488019)) (node (lf 105565532897460) (lf 9298113863140357341214) (lf 105565532897460) (lf 105565532897460)) (node (lf 1810643) (lf 17181138992) (lf 1810643) (lf 1810643)) (node (lf 3490065) (lf 9076626824669780443150) (lf 3490065) (lf 3490065))) (node (node (lf 35736342700049) (lf 105558351282192) (lf 35736342700049) (lf 35736342700049)) (node (lf 11806208975238779568176) (lf 8265006136212335362102) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1892547) (lf 630578716770140168) (lf 1892547) (lf 1892547)) (node (lf 3293515) (lf 1062939679260966944) (lf 3293515) (lf 3293515)))) (node (node (node (lf 11208417415) (lf 138551552344080) (lf 118758396264486) (lf 11208417415)) (node (lf 1062952877763674252) (lf 105563719991326) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 12249124504285601153092) (lf 1130504671069667342) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 16040943791) (lf 972885280778911752) (lf 16040943791) (lf 16040943791))) (node (node (lf 18143082815497) (lf 878307491057238046) (lf 1062968272469459012) (lf 18143082815497)) (node (lf 31339772796967) (lf 14227767374) (lf 31339772796967) (lf 31339772796967)) (node (lf 12618104422856248672326) (lf 1044925283906158628) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 206716105719864) (lf 1062926485121531916) (lf 206716105719864) (lf 206716105719864))) (node (node (lf 31338296188951) (lf 11543085072) (lf 31338296188951) (lf 31338296188951)) (node (lf 1548459) (lf 7822284272944942678060) (lf 1548459) (lf 1548459)) (node (lf 6510321741) (lf 1044942876092203076) (lf 6510321741) (lf 6510321741)) (node (lf 3162407) (lf 1153056754067488782) (lf 3162407) (lf 3162407))) (node (node (lf 125906229502117) (lf 100065759117336) (lf 125906229502117) (lf 125906229502117)) (node (lf 680003) (lf 1008911876090347584) (lf 680003) (lf 680003)) (node (lf 16443580645) (lf 7231763262812585050120) (lf 16443580645) (lf 16443580645)) (node (lf 3359063) (lf 129749620228128) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1597573) (lf 3195235) (lf 129756868476960) (lf 1597573)) (node (lf 2617548809) (lf 6641602569237720039448) (lf 2617548809) (lf 2617548809)) (node (lf 47834058006599) (lf 85221278220296) (lf 47834058006599) (lf 47834058006599)) (node (lf 15638257831) (lf 738665108095631368) (lf 15638257831) (lf 15638257831))) (node (node (lf 9597722763) (lf 11543273516) (lf 882806686598234160) (lf 9597722763)) (node (lf 1071961176664260750) (lf 100067235512366) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 15101173961) (lf 85222217744406) (lf 15101173961) (lf 15101173961)) (node (lf 16577880243) (lf 1153052355618258952) (lf 16577880243) (lf 16577880243))) (node (node (lf 117108257235091) (lf 878300895061114926) (lf 1108013066178445416) (lf 117108257235091)) (node (lf 9076653869361651826838) (lf 783713201815928862) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076798002144061571222) (lf 1130531060959739942) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 210014640652350) (lf 1153051256375050252) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 972861642219094152) (lf 1134993975837704208) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 8389107757) (lf 8265006131814288850990) (lf 8389107757) (lf 8389107757)) (node (lf 6375989279) (lf 127557845606504) (lf 6375989279) (lf 6375989279)) (node (lf 3506487) (lf 8707908119275567382548) (lf 3506487) (lf 3506487)))) (node (node (node (lf 2483200005) (lf 3449251) (lf 8707610890496253411364) (lf 2483200005)) (node (lf 7046832137) (lf 7084360455804573614104) (lf 7046832137) (lf 7046832137)) (node (lf 1477237857281671176) (lf 1062934733338279944) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 15772246187) (lf 8560027915313891016712) (lf 15772246187) (lf 15772246187))) (node (node (lf 112159649513604) (lf 13423108168) (lf 17181638704) (lf 112159649513604)) (node (lf 12282405043) (lf 123157382692916) (lf 12282405043) (lf 12282405043)) (node (lf 16309182611) (lf 91269867290656) (lf 16309182611) (lf 16309182611)) (node (lf 139104664330421) (lf 666609712812425228) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 47830836387863) (lf 1135006073083625524) (lf 47830836387863) (lf 47830836387863)) (node (lf 3825639449) (lf 7527136360068471586846) (lf 3825639449) (lf 3825639449)) (node (lf 977398781112287384) (lf 14496784432) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3547567) (lf 9076536752677232869390) (lf 3547567) (lf 3547567))) (node (node (lf 122606218043535) (lf 1135002771930857488) (lf 122606218043535) (lf 122606218043535)) (node (lf 516143) (lf 9298023803242437673012) (lf 516143) (lf 516143)) (node (lf 17248821465) (lf 140754334580840) (lf 17248821465) (lf 17248821465)) (node (lf 3195205) (lf 118757322522646) (lf 3195205) (lf 3195205)))) (node (node (node (lf 2617319431) (lf 3441023) (lf 1153022670682914852) (lf 2617319431)) (node (lf 59927477755949) (lf 918817892102406168) (lf 59927477755949) (lf 59927477755949)) (node (lf 15638012041) (lf 1130531059214909452) (lf 15638012041) (lf 15638012041)) (node (lf 15906676909) (lf 1044909887320358920) (lf 15906676909) (lf 15906676909))) (node (node (lf 783713206178758790) (lf 15033720928) (lf 1108004267937939512) (lf 783713206178758790)) (node (lf 134702591025317) (lf 138551351017536) (lf 134702591025317) (lf 134702591025317)) (node (lf 134705007206597) (lf 138004682096672) (lf 134705007206597) (lf 134705007206597)) (node (lf 135805928259798) (lf 6789140486433576091660) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 118209782210711) (lf 10200743952) (lf 118209782210711) (lf 118209782210711)) (node (lf 105565532881048) (lf 7084333445201925619756) (lf 105565532881048) (lf 105565532881048)) (node (lf 1827027) (lf 138003206307896) (lf 1827027) (lf 1827027)) (node (lf 3162391) (lf 9002902898769591320590) (lf 3162391) (lf 3162391))) (node (node (lf 303139) (lf 954873077803057168) (lf 303139) (lf 303139)) (node (lf 11806208974138999439392) (lf 918834384776822838) (lf 11806208974138999439392) (lf 11806208974138999439392)) (node (lf 1925283) (lf 6789032397843495747592) (lf 1925283) (lf 1925283)) (node (lf 3457357) (lf 91262686642208) (lf 3457357) (lf 3457357)))) (node (node (node (lf 40133852209159) (lf 774708756306296856) (lf 1107976775717486630) (lf 40133852209159)) (node (lf 26941189316623) (lf 116558836432926) (lf 26941189316623) (lf 26941189316623)) (node (lf 15906480331) (lf 1044920335231418382) (lf 15906480331) (lf 15906480331)) (node (lf 17248936173) (lf 972886380290555912) (lf 17248936173) (lf 17248936173))) (node (node (lf 10035172900632860393480) (lf 954870333990141982) (lf 8707908145663846449220) (lf 10035172900632860393480)) (node (lf 93696104730989123407855654) (lf 117661971955796) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 103367511432038389123694614) (lf 1071946881670430756) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2056427) (lf 8707691942095406694412) (lf 2056427) (lf 2056427))) (node (node (lf 31337759285257) (lf 12885426192) (lf 31337759285257) (lf 31337759285257)) (node (lf 1564843) (lf 954857684640317484) (lf 1564843) (lf 1564843)) (node (lf 8389369933) (lf 1071964473856475204) (lf 8389369933) (lf 8389369933)) (node (lf 3424553) (lf 8707538824106122330132) (lf 3424553) (lf 3424553))) (node (node (lf 1026915284114751620) (lf 10201186328) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1728707) (lf 8265105220901695832128) (lf 1728707) (lf 1728707)) (node (lf 15906676933) (lf 8707502788712033533960) (lf 15906676933) (lf 15906676933)) (node (lf 3490135) (lf 17180262432) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1597575) (lf 3342691) (lf 17181638688) (lf 1597575)) (node (lf 7046832167) (lf 7822194189957278826520) (lf 7046832167) (lf 7046832167)) (node (lf 1035945575462789314) (lf 747682759421771784) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16577781959) (lf 882780298318970888) (lf 16577781959) (lf 16577781959))) (node (node (lf 13624500363) (lf 13087653934) (lf 1098979471933243440) (lf 13624500363)) (node (lf 35737416622125) (lf 11677581358) (lf 35737416622125) (lf 35737416622125)) (node (lf 15034056904) (lf 85222217875478) (lf 15034056904) (lf 15034056904)) (node (lf 7852679221) (lf 6051171644292049518604) (lf 7852679221) (lf 7852679221))) (node (node (lf 117110136316053) (lf 954870335063883822) (lf 140753327816812) (lf 117110136316053)) (node (lf 3825655861) (lf 9297942726354516951070) (lf 3825655861) (lf 3825655861)) (node (lf 123709622509781) (lf 1130534359494672422) (lf 123709622509781) (lf 123709622509781)) (node (lf 17249050849) (lf 747675606019473422) (lf 17249050849) (lf 17249050849))) (node (node (lf 972878684850651272) (lf 900814488306286608) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 12685058221) (lf 8265060175009817395246) (lf 12685058221) (lf 12685058221)) (node (lf 14967038111) (lf 138004682965102) (lf 14967038111) (lf 14967038111)) (node (lf 3473723) (lf 747680004065984534) (lf 3473723) (lf 3473723)))) (node (node (node (lf 11074084997) (lf 3187075) (lf 891802890870849572) (lf 11074084997)) (node (lf 1400875) (lf 7527091320773662916632) (lf 1400875) (lf 1400875)) (node (lf 15638012103) (lf 1130538755527983112) (lf 15638012103) (lf 15638012103)) (node (lf 59930162339885) (lf 1153011673687425032) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 112161729912964) (lf 13691543628) (lf 1108015258624950320) (lf 112161729912964)) (node (lf 16308953267) (lf 112162400469046) (lf 16308953267) (lf 16308953267)) (node (lf 51132995510293) (lf 101165472088096) (lf 51132995510293) (lf 51132995510293)) (node (lf 1135041812513849524) (lf 738667307118886924) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 87421443301523) (lf 963870381587324982) (lf 87421443301523) (lf 87421443301523)) (node (lf 532537) (lf 9298023791147809767454) (lf 532537) (lf 532537)) (node (lf 761939) (lf 129752774836272) (lf 761939) (lf 761939)) (node (lf 3326217) (lf 828740400520232974) (lf 3326217) (lf 3326217))) (node (node (lf 999903581552459918) (lf 1008905279020367888) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12953575583) (lf 9298077846437966217268) (lf 12953575583) (lf 12953575583)) (node (lf 106994141370981130044981282) (lf 1108016360619688046) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3162439) (lf 1044953870872936470) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4765048839) (lf 1335312) (lf 1108004266595762212) (lf 4765048839)) (node (lf 90673421238059478307651620) (lf 963853888912998424) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 5302231115) (lf 140746883817484) (lf 5302231115) (lf 5302231115)) (node (lf 139104127590605) (lf 140746615554056) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 95668115988614) (lf 16912449603) (lf 1153055657374416952) (lf 95668115988614)) (node (lf 134702322458773) (lf 117661166649416) (lf 134702322458773) (lf 134702322458773)) (node (lf 8117540287063797563540) (lf 17181925408) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 135805122822326) (lf 1153011673955860492) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 7896026202252887867526) (lf 819738698689216528) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 499739) (lf 9297942734051098345516) (lf 499739) (lf 499739)) (node (lf 1728715) (lf 1130534360702631992) (lf 1728715) (lf 1728715)) (node (lf 3490073) (lf 1062968268845580302) (lf 3490073) (lf 3490073))) (node (node (lf 1351843) (lf 123151745400848) (lf 1351843) (lf 1351843)) (node (lf 1153027620231151800) (lf 1008906378532208694) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1876069) (lf 8559919828922833928200) (lf 1876069) (lf 1876069)) (node (lf 3440975) (lf 1071947978161569824) (lf 3440975) (lf 3440975)))) (node (node (node (lf 4899086345) (lf 864780748853870616) (lf 9076626837863919976486) (lf 4899086345)) (node (lf 61026049777679) (lf 95669054717996) (lf 61026049777679) (lf 61026049777679)) (node (lf 15906480325) (lf 1130534357884059662) (lf 15906480325) (lf 15906480325)) (node (lf 2105583) (lf 1044953869933412360) (lf 2105583) (lf 2105583))) (node (node (lf 10035244966473436856328) (lf 878297596391964716) (lf 1044953874094161990) (lf 10035244966473436856328)) (node (lf 101717107957927) (lf 138552827412566) (lf 101717107957927) (lf 101717107957927)) (node (lf 122610110881991) (lf 140754334023716) (lf 122610110881991) (lf 122610110881991)) (node (lf 1711436585662906428) (lf 9076680866765797359628) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 10330428900450345582600) (lf 14227767312) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1466523) (lf 9298167914032467279916) (lf 1466523) (lf 1466523)) (node (lf 14832804045) (lf 140750642962500) (lf 14832804045) (lf 14832804045)) (node (lf 3457325) (lf 118757188173844) (lf 3457325) (lf 3457325))) (node (node (lf 3691372583) (lf 138548666662936) (lf 3691372583) (lf 3691372583)) (node (lf 97926681115941660810297348) (lf 1135023662652096590) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15369543845) (lf 666607513789169672) (lf 15369543845) (lf 15369543845)) (node (lf 3473755) (lf 1098979471933243424) (lf 3473755) (lf 3473755)))))) (node (node (node (node (node (lf 155653) (lf 3408225) (lf 1044942872669356064) (lf 155653)) (node (lf 819750800901554310) (lf 7084261376612771282968) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 117111747289221) (lf 1130480481410842632) (lf 117111747289221) (lf 117111747289221)) (node (lf 7986864231) (lf 9076464691784659927048) (lf 7986864231) (lf 7986864231))) (node (node (lf 83572078723204) (lf 963853888912908312) (lf 1108004266729979942) (lf 83572078723204)) (node (lf 91277957943850287122137102) (lf 112161729380396) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8707854107422429315212) (lf 1130504671472320532) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 140753462198504) (lf 8707908112678497615880) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 7748434236364146507923) (lf 918828892922937388) (lf 8707908146763358076998) (lf 7748434236364146507923)) (node (lf 135801968418983) (lf 8264916051025648255006) (lf 135801968418983) (lf 135801968418983)) (node (lf 135804116164807) (lf 882796796832153638) (lf 135804116164807) (lf 135804116164807)) (node (lf 9445872513900345131228) (lf 1044953870201847820) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 119307280507017) (lf 783713199668314128) (lf 119307280507017) (lf 119307280507017)) (node (lf 9224227824150015983770) (lf 819750794927980590) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6510338127) (lf 1130531063107223622) (lf 6510338127) (lf 6510338127)) (node (lf 3277107) (lf 118757188304916) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1597587) (lf 3285391) (lf 140753461166112) (lf 1597587)) (node (lf 3288637449) (lf 7084333434206809341976) (lf 3288637449) (lf 3288637449)) (node (lf 1646665) (lf 882790748243132424) (lf 1646665) (lf 1646665)) (node (lf 860233) (lf 1098953083653980168) (lf 860233) (lf 860233))) (node (node (lf 42334217707533) (lf 12215148598) (lf 118760543928368) (lf 42334217707533)) (node (lf 4362477613) (lf 100067638165556) (lf 4362477613) (lf 4362477613)) (node (lf 7718232147) (lf 118757658902550) (lf 7718232147) (lf 7718232147)) (node (lf 7852433461) (lf 972855594232954892) (lf 7852433461) (lf 7852433461))) (node (node (lf 7822230218758660702340) (lf 819754099167117364) (lf 9076861061328427384936) (lf 7822230218758660702340)) (node (lf 4362543159) (lf 8264952079822667284510) (lf 4362543159) (lf 4362543159)) (node (lf 119311441666201) (lf 101165472088112) (lf 119311441666201) (lf 119311441666201)) (node (lf 3187075) (lf 118756785520654) (lf 3187075) (lf 3187075))) (node (node (lf 1302559) (lf 810743593928343568) (lf 1302559) (lf 1302559)) (node (lf 4362592303) (lf 7084369478396991160372) (lf 4362592303) (lf 4362592303)) (node (lf 1585320401457348640) (lf 1130533264412213352) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3408193) (lf 1044917583901622294) (lf 3408193) (lf 3408193)))) (node (node (node (lf 11074183301) (lf 3441021) (lf 1107975676205858852) (lf 11074183301)) (node (lf 11745452171) (lf 7527136356769936703512) (lf 11745452171) (lf 11745452171)) (node (lf 14564270277) (lf 85221546655756) (lf 14564270277) (lf 14564270277)) (node (lf 13429788191944845393964) (lf 8707610875103090622472) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 43432789811215) (lf 1597518) (lf 7305793459875714990136) (lf 43432789811215)) (node (lf 93091568025198314593222676) (lf 138550679928886) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 119311307530389) (lf 14495776795) (lf 119311307530389) (lf 119311307530389)) (node (lf 974935) (lf 118756651302924) (lf 974935) (lf 974935))) (node (node (lf 100615582834823) (lf 963877535526600768) (lf 100615582834823) (lf 100615582834823)) (node (lf 106115288719513) (lf 963857187447881758) (lf 106115288719513) (lf 106115288719513)) (node (lf 680011) (lf 138005084799024) (lf 680011) (lf 680011)) (node (lf 3244303) (lf 1107963581577953294) (lf 3244303) (lf 3244303))) (node (node (lf 35736342749201) (lf 1008906378532012048) (lf 35736342749201) (lf 35736342749201)) (node (lf 1581121) (lf 864791189248278582) (lf 1581121) (lf 1581121)) (node (lf 1876131) (lf 5239505895649074839560) (lf 1876131) (lf 1876131)) (node (lf 3424585) (lf 828752495148040224) (lf 3424585) (lf 3424585)))) (node (node (node (lf 10134610055) (lf 98966985670672) (lf 1153055656032239652) (lf 10134610055)) (node (lf 846771849111306380) (lf 95668115193886) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1679437) (lf 85221681004558) (lf 1679437) (lf 1679437)) (node (lf 7449927759) (lf 9002839845076273135624) (lf 7449927759) (lf 7449927759))) (node (node (lf 18143082831881) (lf 878297595452440606) (lf 9076689904751377694788) (lf 18143082831881)) (node (lf 9002857884217955877012) (lf 117661435084876) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1761367) (lf 1130504672546062372) (lf 1761367) (lf 1761367)) (node (lf 7852597305) (lf 828739301008605196) (lf 7852597305) (lf 7852597305))) (node (node (lf 13745439023113) (lf 1008889885857349648) (lf 13745439023113) (lf 13745439023113)) (node (lf 11584834534455200006170) (lf 7896026213243641315372) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 9224371956932425629850) (lf 118760409694235) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3490079) (lf 9003056021156922195982) (lf 3490079) (lf 3490079))) (node (node (lf 3557138469) (lf 94568200896536) (lf 3557138469) (lf 3557138469)) (node (lf 565315) (lf 8265060184905422045248) (lf 565315) (lf 565315)) (node (lf 7315693605) (lf 639585916024897544) (lf 7315693605) (lf 7315693605)) (node (lf 3391829) (lf 108856349163552) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1138821) (lf 3514795) (lf 1062958370958917664) (lf 1138821)) (node (lf 8486322024707295297670) (lf 8264852997332330070040) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8412670170696942895236) (lf 1130484879457419272) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16040927463) (lf 972859992011096072) (lf 16040927463) (lf 16040927463))) (node (node (lf 109961364447366) (lf 13087522846) (lf 1153052357631524902) (lf 109961364447366)) (node (lf 855780147877691534) (lf 123156845821996) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 12322848423038629232654) (lf 1062934734143586324) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 16443662547) (lf 9003074032256896827400) (lf 16443662547) (lf 16443662547))) (node (node (lf 83418980840614172431630340) (lf 954857684640227372) (lf 1153056757825585222) (lf 83418980840614172431630340)) (node (lf 9076653869361651925158) (lf 7084333437505344225310) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804116066455) (lf 118758397141030) (lf 135804116066455) (lf 135804116066455)) (node (lf 9335178535360133824700) (lf 140751985016844) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 119309428007061) (lf 900806791724777488) (lf 119309428007061) (lf 119309428007061)) (node (lf 8389140541) (lf 864786791201767470) (lf 8389140541) (lf 8389140541)) (node (lf 778327) (lf 1130537660177088582) (lf 778327) (lf 778327)) (node (lf 3359031) (lf 1062968269248233492) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1409359877) (lf 3375481) (lf 6789149506826970382372) (lf 1409359877)) (node (lf 7046733833) (lf 8264925054926368129048) (lf 7046733833) (lf 7046733833)) (node (lf 57729259970569) (lf 138003205914632) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040960235) (lf 738665108900970504) (lf 16040960235) (lf 16040960235))) (node (node (lf 112711552835723) (lf 12886237248) (lf 129756868476976) (lf 112711552835723)) (node (lf 1466419) (lf 12080234548) (lf 1466419) (lf 1466419)) (node (lf 14295916691) (lf 1130538756467507222) (lf 14295916691) (lf 14295916691)) (node (lf 134706483601589) (lf 9002650696090946486284) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 17044108140563) (lf 954862087988478004) (lf 1153056760375722092) (lf 17044108140563)) (node (lf 4362543157) (lf 7896026205547059920926) (lf 4362543157) (lf 4362543157)) (node (lf 123709622395033) (lf 108862053597232) (lf 123709622395033) (lf 123709622395033)) (node (lf 3449251) (lf 1098956382188863502) (lf 3449251) (lf 3449251))) (node (node (lf 86441664369572614550798350) (lf 918829986595848208) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 4228309023) (lf 864790089736650804) (lf 4228309023) (lf 4228309023)) (node (lf 17248821471) (lf 1130537662458789992) (lf 17248821471) (lf 17248821471)) (node (lf 3522881) (lf 9076536757075279380502) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1105927) (lf 3359103) (lf 8707691955289546227748) (lf 1105927)) (node (lf 59926403964965) (lf 9298023787849274884120) (lf 59926403964965) (lf 59926403964965)) (node (lf 119310502109321) (lf 85221546786828) (lf 119310502109321) (lf 119310502109321)) (node (lf 139104127639757) (lf 882780298319101960) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 81605370723237347941498886) (lf 14362632278) (lf 8560181064089500958776) (lf 81605370723237347941498886)) (node (lf 103916265447589) (lf 116561118134336) (lf 103916265447589) (lf 103916265447589)) (node (lf 134704738771141) (lf 138004279394336) (lf 134704738771141) (lf 134704738771141)) (node (lf 7986667575) (lf 140746883858444) (lf 7986667575) (lf 7986667575))) (node (node (lf 118208171532435) (lf 963886874261880899) (lf 118208171532435) (lf 118208171532435)) (node (lf 864792845495992472) (lf 9298167906335885885470) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1810635) (lf 17181925424) (lf 1810635) (lf 1810635)) (node (lf 3522833) (lf 972885281181564942) (lf 3522833) (lf 3522833))) (node (node (lf 53328528744465) (lf 954868679756480528) (lf 53328528744465) (lf 53328528744465)) (node (lf 11806208975238779568160) (lf 9298023804341949300790) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1892515) (lf 6051162634893771505672) (lf 1892515) (lf 1892515)) (node (lf 3375437) (lf 1098968476816801824) (lf 3375437) (lf 3375437)))) (node (node (node (lf 13355901063) (lf 10939990040) (lf 1044926379994775590) (lf 13355901063)) (node (lf 8707709974640019669132) (lf 109961766567966) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12249052438445024641036) (lf 882790748645785614) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 16040911023) (lf 8707745983091911983112) (lf 16040911023) (lf 16040911023))) (node (node (lf 26939175837705) (lf 900827138461597726) (lf 1098997069488488516) (lf 26939175837705)) (node (lf 65424767508503) (lf 14362001486) (lf 65424767508503) (lf 65424767508503)) (node (lf 12617996332616565440534) (lf 1130531060825522212) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 206715971502136) (lf 1098955282677366796) (lf 206715971502136) (lf 206715971502136))) (node (node (lf 31337759301641) (lf 11677319184) (lf 31337759301641) (lf 31337759301641)) (node (lf 1548443) (lf 8265006130714777223212) (lf 1548443) (lf 1548443)) (node (lf 8389402717) (lf 1130531062973005892) (lf 8389402717) (lf 8389402717)) (node (lf 3227943) (lf 675621310113693716) (lf 3227943) (lf 3227943))) (node (node (lf 125906229436549) (lf 105563317338136) (lf 125906229436549) (lf 125906229436549)) (node (lf 1614019) (lf 1135012667535769664) (lf 1614019) (lf 1614019)) (node (lf 15638241477) (lf 7305550239107557474312) (lf 15638241477) (lf 15638241477)) (node (lf 3408215) (lf 130849266073632) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1138823) (lf 3228003) (lf 130856380121120) (lf 1138823)) (node (lf 7046750245) (lf 6715389545532692463640) (lf 7046750245) (lf 7046750245)) (node (lf 43435608825863) (lf 137997836353544) (lf 43435608825863) (lf 43435608825863)) (node (lf 16577847527) (lf 747672307484590088) (lf 16577847527) (lf 16577847527))) (node (node (lf 13624254603) (lf 13087637548) (lf 118759604289584) (lf 13624254603)) (node (lf 1071961176664227982) (lf 105564793733166) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1679561) (lf 137998775877654) (lf 1679561) (lf 1679561)) (node (lf 16309182643) (lf 1153055654153191432) (lf 16309182643) (lf 16309182643))) (node (node (lf 117110136283283) (lf 819750800632234030) (lf 140753059381352) (lf 117110136283283)) (node (lf 9076653868811560468630) (lf 7822203200455068467230) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076770979996205891734) (lf 1062940781927301158) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 210014640521278) (lf 1153055654421626892) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 972878684850667668) (lf 783720896249823248) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 12953559221) (lf 900815588220796974) (lf 12953559221) (lf 12953559221)) (node (lf 778271) (lf 138004280311912) (lf 778271) (lf 778271)) (node (lf 3359035) (lf 1153051256911921172) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4630683653) (lf 3473785) (lf 9002758795676143108132) (lf 4630683653)) (node (lf 7046897673) (lf 7527082313574408159256) (lf 7046897673) (lf 7046897673)) (node (lf 13490512069) (lf 1130533257969762312) (lf 13490512069) (lf 13490512069)) (node (lf 9224444023324234301610) (lf 8707601867903835865096) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 918828891447050372) (lf 13422362691) (lf 1062977062656868400) (lf 918828891447050372)) (node (lf 12148170899) (lf 138550545711156) (lf 12148170899) (lf 12148170899)) (node (lf 8929188018558074372242) (lf 137999849668640) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 134705544077493) (lf 6051207673089068548108) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 47832447000599) (lf 864791194952532022) (lf 47832447000599) (lf 47832447000599)) (node (lf 466997) (lf 864777995108745246) (lf 466997) (lf 466997)) (node (lf 1008925627905540248) (lf 16846094384) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3383707) (lf 747675606690611214) (lf 3383707) (lf 3383707))) (node (node (lf 855771350710796430) (lf 900818886352863248) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 516127) (lf 8265042163909842763828) (lf 516127) (lf 516127)) (node (lf 1153045214564942040) (lf 1071986464089030764) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3227973) (lf 1107967979624464406) (lf 3227973) (lf 3227973)))) (node (node (node (lf 4764803079) (lf 3473791) (lf 972886382169604132) (lf 4764803079)) (node (lf 59926672416781) (lf 7822338305145354944536) (lf 59926672416781) (lf 59926672416781)) (node (lf 128107668906121) (lf 1062934733606715404) (lf 128107668906121) (lf 128107668906121)) (node (lf 16980484301) (lf 1062924286098276360) (lf 16980484301) (lf 16980484301))) (node (node (lf 86871016292486) (lf 15033172035) (lf 1153049060304551992) (lf 86871016292486)) (node (lf 134702591025301) (lf 112163608428616) (lf 134702591025301) (lf 134702591025301)) (node (lf 121510330671253) (lf 138005084799008) (lf 121510330671253) (lf 121510330671253)) (node (lf 135805928259766) (lf 972867688861040652) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 6715326495144419672198) (lf 711652306021711888) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 516157) (lf 7527055302971760164908) (lf 516157) (lf 516157)) (node (lf 1827019) (lf 1044936279022436408) (lf 1827019) (lf 1827019)) (node (lf 3211543) (lf 9076689875064563744782) (lf 3211543) (lf 3211543))) (node (node (lf 319523) (lf 112155421147152) (lf 319523) (lf 319523)) (node (lf 141300197744825) (lf 7896125297933001785398) (lf 141300197744825) (lf 141300197744825)) (node (lf 1990851) (lf 7231754255613330292744) (lf 1990851) (lf 1990851)) (node (lf 3490125) (lf 828753594659684384) (lf 3490125) (lf 3490125)))) (node (node (node (lf 40133852209157) (lf 783715955561054232) (lf 140748628820006) (lf 40133852209157)) (node (lf 61026184060967) (lf 117658348077086) (lf 61026184060967) (lf 61026184060967)) (node (lf 13758980237) (lf 1130531059349127182) (lf 13758980237) (lf 13758980237)) (node (lf 1958125) (lf 8707754990291166740488) (lf 1958125) (lf 1958125))) (node (node (lf 10035244958226898321416) (lf 963857187447791646) (lf 1153049061109858372) (lf 10035244958226898321416)) (node (lf 93696104730989123407855638) (lf 123159530176596) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311441748167) (lf 1130534359360454692) (lf 119311441748167) (lf 119311441748167)) (node (lf 2072701) (lf 9002839847275296391180) (lf 2072701) (lf 2072701))) (node (node (lf 31338296188937) (lf 13422362640) (lf 31338296188937) (lf 31338296188937)) (node (lf 1564827) (lf 1008900880974069804) (lf 1564827) (lf 1564827)) (node (lf 15101305045) (lf 1130537660042870852) (lf 15101305045) (lf 15101305045)) (node (lf 3457321) (lf 1153003977911222292) (lf 3457321) (lf 3457321))) (node (node (lf 1026919682161262724) (lf 116558433779736) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1613893) (lf 9298167925027583557696) (lf 1613893) (lf 1613893)) (node (lf 15906676901) (lf 9076437670186895654920) (lf 15906676901) (lf 15906676901)) (node (lf 3359067) (lf 118759604289568) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1204363) (lf 3178861) (lf 1062977062656868384) (lf 1204363)) (node (lf 3825524745) (lf 7895981166252251250712) (lf 3825524745) (lf 3825524745)) (node (lf 963880284776317062) (lf 1130494775062216712) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16577781927) (lf 891787497707929608) (lf 16577781927) (lf 16577781927))) (node (node (lf 7453250302387237781643) (lf 12080021539) (lf 1107986671322202160) (lf 7453250302387237781643)) (node (lf 26941189365777) (lf 116559910174766) (lf 26941189365777) (lf 26941189365777)) (node (lf 1728595) (lf 137998776008726) (lf 1728595) (lf 1728595)) (node (lf 8389566565) (lf 6124958620587021942796) (lf 8389566565) (lf 8389566565))) (node (node (lf 117110136283269) (lf 963865983540813870) (lf 1108016364713328750) (lf 117110136283269)) (node (lf 31339772813337) (lf 6715425577628246376478) (lf 31339772813337) (lf 31339772813337)) (node (lf 119311441764553) (lf 1130537658029604902) (lf 119311441764553) (lf 119311441764553)) (node (lf 17249050817) (lf 78068547059726) (lf 17249050817) (lf 17249050817))) (node (node (lf 253979) (lf 918828887084204048) (lf 253979) (lf 253979)) (node (lf 16980091061) (lf 963865983540903982) (lf 16980091061) (lf 16980091061)) (node (lf 1843297) (lf 138005085618292) (lf 1843297) (lf 1843297)) (node (lf 3506491) (lf 82466593570838) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13221568645) (lf 3219847) (lf 118758262046756) (lf 13221568645)) (node (lf 3154485291) (lf 819738700300075032) (lf 3154485291) (lf 3154485291)) (node (lf 13490512009) (lf 140747891343368) (lf 13490512009) (lf 13490512009)) (node (lf 68726792233005) (lf 747672308155727880) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1171471) (lf 13690830915) (lf 140753461166128) (lf 1171471)) (node (lf 8929043885775664726162) (lf 12214452278) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 64327135043605) (lf 107762541953056) (lf 64327135043605) (lf 64327135043605)) (node (lf 1103514964915290292) (lf 76969035431948) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 100615582834835) (lf 963877534855512118) (lf 100615582834835) (lf 100615582834835)) (node (lf 4362543129) (lf 900806792127774750) (lf 4362543129) (lf 4362543129)) (node (lf 761931) (lf 138004547862576) (lf 761931) (lf 761931)) (node (lf 3195149) (lf 118756785651726) (lf 3195149) (lf 3195149))) (node (node (lf 8191210140077751713934) (lf 1135006070465789968) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12819292335) (lf 1008905279020580916) (lf 12819292335) (lf 12819292335)) (node (lf 1892581) (lf 1108019659154571380) (lf 1892581) (lf 1892581)) (node (lf 3211591) (lf 1062968269382451222) (lf 3211591) (lf 3211591)))) (node (node (node (lf 9597689991) (lf 548880) (lf 140751985213476) (lf 9597689991)) (node (lf 90673421238059478307651596) (lf 1134990677303214104) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 99740291179273090748661770) (lf 85221680873486) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 130307497500845) (lf 7231952413996934955016) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 783713206178758790) (lf 16913031292) (lf 1153056756886061112) (lf 783713206178758790)) (node (lf 6936804533563976614036) (lf 123158724870216) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9003002018649834406036) (lf 747687708499165220) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1112522164304265398) (lf 747674507178983436) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 7896026205551489900678) (lf 864774695634010128) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 516147) (lf 7084360466799689891884) (lf 516147) (lf 516147)) (node (lf 2056403) (lf 1130537659237564472) (lf 2056403) (lf 2056403)) (node (lf 3359007) (lf 1071975468100337678) (lf 3359007) (lf 3359007))) (node (node (lf 1368227) (lf 138546787237904) (lf 1368227) (lf 1368227)) (node (lf 1153027620231151800) (lf 8265096208204882935862) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7315726437) (lf 8707493781512778776584) (lf 7315726437) (lf 7315726437)) (node (lf 3457359) (lf 1107976775717404704) (lf 3457359) (lf 3457359)))) (node (node (node (lf 4899151881) (lf 878307490654584856) (lf 972886382303821862) (lf 4899151881)) (node (lf 91276186993368266130636814) (lf 98967589650476) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 13758931085) (lf 698140415546802196) (lf 13758931085) (lf 13758931085)) (node (lf 17248919785) (lf 1062968268442927112) (lf 17248919785) (lf 17248919785))) (node (node (lf 1543675923) (lf 810742501865848876) (lf 1062968272603676742) (lf 1543675923)) (node (lf 105015777091751) (lf 138553498501216) (lf 105015777091751) (lf 105015777091751)) (node (lf 122610110881943) (lf 91269867372582) (lf 122610110881943) (lf 122610110881943)) (node (lf 1711436585126035516) (lf 1153029266142167052) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 84122774184073) (lf 14362001424) (lf 84122774184073) (lf 84122774184073)) (node (lf 2056371) (lf 7527082325669036064814) (lf 2056371) (lf 2056371)) (node (lf 16980353237) (lf 140754334285892) (lf 16980353237) (lf 16980353237)) (node (lf 3359023) (lf 1062930883167911956) (lf 3359023) (lf 3359023))) (node (node (lf 88859811120685952352403462) (lf 6346391613663047041048) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 97926681115943859833552900) (lf 1008923970718318670) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892455) (lf 6789068426640514777096) (lf 1892455) (lf 1892455)) (node (lf 3490139) (lf 1107986671322202144) (lf 3490139) (lf 3490139)))))) (node (node (node (node (node (lf 90119) (lf 3440993) (lf 140750642249760) (lf 90119)) (node (lf 1035927981531652258) (lf 7526983234382605828120) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 8412670172896167502018) (lf 698136016694919176) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7449927751) (lf 1153002877594271752) (lf 7449927751) (lf 7449927751))) (node (node (lf 900803497552822404) (lf 1134990677303123992) (lf 140751985229862) (lf 900803497552822404)) (node (lf 91277957943849737030778894) (lf 11543363628) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 61028197556295) (lf 138003206012948) (lf 61028197556295) (lf 61028197556295)) (node (lf 7986913395) (lf 9003056017858387312648) (lf 7986913395) (lf 7986913395))) (node (node (lf 1220629) (lf 918841537910636588) (lf 9076843028238220197958) (lf 1220629)) (node (lf 135802505322663) (lf 9297933719155262193694) (lf 135802505322663) (lf 135802505322663)) (node (lf 118211661586583) (lf 1130511269750145062) (lf 118211661586583) (lf 118211661586583)) (node (lf 9445872513900345131196) (lf 1062968268711362572) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 119309428007063) (lf 810734797835190288) (lf 119309428007063) (lf 119309428007063)) (node (lf 1548349) (lf 7896026214343152943150) (lf 1548349) (lf 1548349)) (node (lf 794719) (lf 1062958374113345606) (lf 794719) (lf 794719)) (node (lf 3375413) (lf 972878684514353172) (lf 3375413) (lf 3375413)))) (node (node (node (lf 7158066364012550996100) (lf 3309935) (lf 140753863868448) (lf 7158066364012550996100)) (node (lf 7046832165) (lf 7527055291976643887128) (lf 7046832165) (lf 7046832165)) (node (lf 57729259987013) (lf 1130511267736879112) (lf 57729259987013) (lf 57729259987013)) (node (lf 128108541542600) (lf 1107960283042938888) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 9887797105876965343236) (lf 12214362166) (lf 1044943972181000240) (lf 9887797105876965343236)) (node (lf 3288702993) (lf 105565196386356) (lf 3288702993) (lf 3288702993)) (node (lf 5839151123) (lf 1044920335768289302) (lf 5839151123) (lf 5839151123)) (node (lf 68727329169461) (lf 8559928838321111941132) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 954862087049461892) (lf 878301994975412276) (lf 1153051262549065832) (lf 954862087049461892)) (node (lf 3825655833) (lf 9297969747952281223198) (lf 3825655833) (lf 3825655833)) (node (lf 123709622493385) (lf 138001057775664) (lf 123709622493385) (lf 123709622493385)) (node (lf 3195139) (lf 1044913185855111182) (lf 3195139) (lf 3195139))) (node (node (lf 18144022421519) (lf 819750793317302288) (lf 18144022421519) (lf 18144022421519)) (node (lf 4362592287) (lf 7822239241346715402292) (lf 4362592287) (lf 4362592287)) (node (lf 193520556818464) (lf 1071984265065775208) (lf 193520556818464) (lf 193520556818464)) (node (lf 3440961) (lf 1062931982679539734) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13221666949) (lf 3473789) (lf 140748494602276) (lf 13221666949)) (node (lf 15772016811) (lf 864774696573861912) (lf 15772016811) (lf 15772016811)) (node (lf 15638012101) (lf 738675560435449868) (lf 15638012101) (lf 15638012101)) (node (lf 13429788191944442740780) (lf 9002758780282980319240) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 43433863553039) (lf 14228414548) (lf 972885284000137272) (lf 43433863553039)) (node (lf 101716973740197) (lf 109964048269376) (lf 101716973740197) (lf 101716973740197)) (node (lf 134704470319301) (lf 14496784416) (lf 134704470319301) (lf 134704470319301)) (node (lf 974903) (lf 1044912086343483404) (lf 974903) (lf 974903))) (node (node (lf 118207768879239) (lf 1008911880586788928) (lf 118207768879239) (lf 118207768879239)) (node (lf 106115288703129) (lf 1008893184392675358) (lf 106115288703129) (lf 106115288703129)) (node (lf 12765570287955020955674) (lf 135250333057072) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3408145) (lf 140747018207246) (lf 3408145) (lf 3408145))) (node (node (lf 53328528793617) (lf 1135007169977434128) (lf 53328528793617) (lf 53328528793617)) (node (lf 35737953509409) (lf 7822284278442500816950) (lf 35737953509409) (lf 35737953509409)) (node (lf 1925351) (lf 5460866824533992112136) (lf 1925351) (lf 1925351)) (node (lf 3457353) (lf 118758261948448) (lf 3457353) (lf 3457353)))) (node (node (node (lf 11208351879) (lf 107214463729680) (lf 828753594659766310) (lf 11208351879)) (node (lf 1062952877763674276) (lf 98966650126366) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 59928551710733) (lf 137998239137806) (lf 59928551710733) (lf 59928551710733)) (node (lf 7449731119) (lf 9076626821371245559816) (lf 7449731119) (lf 7449731119))) (node (node (lf 26939175854089) (lf 878300893987373086) (lf 1153030369411907652) (lf 26939175854089)) (node (lf 9002857885867424645268) (lf 123158993305676) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 65426781003847) (lf 882795697320525860) (lf 65426781003847) (lf 65426781003847)) (node (lf 206716105818216) (lf 118756651433996) (lf 206716105818216) (lf 206716105818216))) (node (node (lf 31337759301653) (lf 1134990677302771728) (lf 31337759301653) (lf 31337759301653)) (node (lf 1564861) (lf 8264961094718503436332) (lf 1564861) (lf 1564861)) (node (lf 1810525) (lf 118760410406980) (lf 1810525) (lf 1810525)) (node (lf 3522847) (lf 1153052356020912142) (lf 3522847) (lf 3522847))) (node (node (lf 88255274414894044026257412) (lf 95667712540696) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 581699) (lf 954868679756595264) (lf 581699) (lf 581699)) (node (lf 7852564549) (lf 639585917098639368) (lf 7852564549) (lf 7852564549)) (node (lf 3424597) (lf 14495907872) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1204357) (lf 3539297) (lf 140750776483872) (lf 1204357)) (node (lf 3288653861) (lf 9297870665461944008728) (lf 3288653861) (lf 3288653861)) (node (lf 8412670172895966150788) (lf 698140414741495816) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16577798375) (lf 8707538817509052563464) (lf 16577798375) (lf 16577798375))) (node (node (lf 109961364447364) (lf 11543085091) (lf 9076897053841562697766) (lf 109961364447364)) (node (lf 1071961176664260774) (lf 138550008840236) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 12322920488879339945998) (lf 1130538756333289492) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16443662515) (lf 9076861008551869251592) (lf 16443662515) (lf 16443662515))) (node (node (lf 10182981059645284720644) (lf 1135001675037114412) (lf 1062977069904658536) (lf 10182981059645284720644)) (node (lf 9076653869361651925142) (lf 7379481342685233922078) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076798002144061571270) (lf 138003206160422) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7986864191) (lf 1153049057351761932) (lf 7986864191) (lf 7986864191))) (node (node (lf 119309428007049) (lf 954849988058529808) (lf 119309428007049) (lf 119309428007049)) (node (lf 4094074925) (lf 7822284274044454305838) (lf 4094074925) (lf 4094074925)) (node (lf 6376054815) (lf 1130538759688732742) (lf 6376054815) (lf 6376054815)) (node (lf 3408183) (lf 1098997066267262996) (lf 3408183) (lf 3408183)))) (node (node (node (lf 4630585349) (lf 3408249) (lf 972868789983297572) (lf 4630585349)) (node (lf 3825606665) (lf 9297942723055982067736) (lf 3825606665) (lf 3825606665)) (node (lf 1477220814650114056) (lf 1044920334828765192) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 15906726091) (lf 6789140484234552836104) (lf 15906726091) (lf 15906726091))) (node (node (lf 112711552835717) (lf 12885450816) (lf 130856380121136) (lf 112711552835717)) (node (lf 3691421747) (lf 116560312827956) (lf 3691421747) (lf 3691421747)) (node (lf 16309215443) (lf 90170355646496) (lf 16309215443) (lf 16309215443)) (node (lf 139104664461525) (lf 9076437672385918910476) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 30238247673875) (lf 954862082686738484) (lf 1153056760912593012) (lf 30238247673875)) (node (lf 35737953542169) (lf 8264961087021922041886) (lf 35737953542169) (lf 35737953542169)) (node (lf 1008925627905638600) (lf 138001997414448) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 3482023) (lf 140747018076174) (lf 3482023) (lf 3482023))) (node (node (lf 86441664369572064459407374) (lf 954858784151683088) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 516151) (lf 7822284277342989189172) (lf 516151) (lf 516151)) (node (lf 15101305049) (lf 1108013062084804712) (lf 15101305049) (lf 15101305049)) (node (lf 3547567) (lf 972868789043773462) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1006706695) (lf 3383707) (lf 9002839860469435924516) (lf 1006706695)) (node (lf 26941055082509) (lf 7822320290746845429784) (lf 26941055082509) (lf 26941055082509)) (node (lf 15638143177) (lf 137998104920076) (lf 15638143177) (lf 15638143177)) (node (lf 130307900154029) (lf 891787497708060680) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 96217938911371) (lf 14362001475) (lf 1044953873154637880) (lf 96217938911371)) (node (lf 103916265447573) (lf 117660629778496) (lf 103916265447573) (lf 103916265447573)) (node (lf 119311307415701) (lf 129752774836256) (lf 119311307415701) (lf 119311307415701)) (node (lf 135805995245751) (lf 6125057699778824273932) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 100615985488007) (lf 1135023665269669972) (lf 100615985488007) (lf 100615985488007)) (node (lf 101717040857240) (lf 6641611587432091074604) (lf 101717040857240) (lf 101717040857240)) (node (lf 2056413) (lf 1130511270958104632) (lf 2056413) (lf 2056413)) (node (lf 3178773) (lf 9002893891570336563214) (lf 3178773) (lf 3178773))) (node (node (lf 53330676293657) (lf 1008911876090232848) (lf 53330676293657) (lf 53330676293657)) (node (lf 11806208975238779502624) (lf 7896107283534492270646) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 1990891) (lf 6124949611188743929864) (lf 1990891) (lf 1990891)) (node (lf 3391821) (lf 1107975676205760544) (lf 3391821) (lf 3391821)))) (node (node (node (lf 13356032135) (lf 10201096216) (lf 1062940778772693030) (lf 13356032135)) (node (lf 1062952877763625100) (lf 112160789856286) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 12249124504285601153036) (lf 1130512367651176462) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 131407344877742) (lf 9076680864566774104072) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 26940249612301) (lf 107212987547678) (lf 1108004268743245892) (lf 26940249612301)) (node (lf 30239992635415) (lf 15033172046) (lf 30239992635415) (lf 30239992635415)) (node (lf 12618104422856248672278) (lf 1062939682415673380) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2072827) (lf 1107962482066325516) (lf 2072827) (lf 2072827))) (node (node (lf 18143619751945) (lf 12080021520) (lf 18143619751945) (lf 18143619751945)) (node (lf 2056381) (lf 918828887218683948) (lf 2056381) (lf 2056381)) (node (lf 6241820749) (lf 1062957274601717828) (lf 6241820749) (lf 6241820749)) (node (lf 3309863) (lf 6789077440436839301140) (lf 3309863) (lf 3309863))) (node (node (lf 810742502000967812) (lf 109961363914776) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1630403) (lf 8265096213702441074752) (lf 1630403) (lf 1630403)) (node (lf 15638241445) (lf 972855593964519432) (lf 15638241445) (lf 15638241445)) (node (lf 3424599) (lf 134148203610144) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1204359) (lf 3260771) (lf 134154915053600) (lf 1204359)) (node (lf 3825606695) (lf 7084324427007554584600) (lf 3825606695) (lf 3825606695)) (node (lf 98531217785703672605851654) (lf 738675560167014408) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040911047) (lf 74770012176392) (lf 16040911047) (lf 16040911047))) (node (node (lf 11476787339) (lf 11678277678) (lf 1044936275599491120) (lf 11476787339)) (node (lf 8781505959233624260750) (lf 109962840309806) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1843405) (lf 747682760361295894) (lf 1843405) (lf 1843405)) (node (lf 9224480056519836713138) (lf 1153056753664835592) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 99516071190661) (lf 819750794189783086) (lf 1071986468182671468) (lf 99516071190661)) (node (lf 1515577) (lf 7895990176750040891422) (lf 1515577) (lf 1515577)) (node (lf 9076798002144061472918) (lf 1130533259983028262) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 210014103650366) (lf 1153056753933271052) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 7969822186296669536392) (lf 819749693805658128) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12953559213) (lf 8265042160611307880494) (lf 12953559213) (lf 12953559213)) (node (lf 15101321431) (lf 129756868862060) (lf 15101321431) (lf 15101321431)) (node (lf 3391803) (lf 1153055654958497812) (lf 3391803) (lf 3391803)))) (node (node (node (lf 9463472261) (lf 3506553) (lf 1153012775078117412) (lf 9463472261)) (node (lf 10920940896786848202760) (lf 8264952076524132401176) (lf 10920940896786848202760) (lf 10920940896786848202760)) (node (lf 110514274869385) (lf 1130534357481406472) (lf 110514274869385) (lf 110514274869385)) (node (lf 1941613) (lf 9002749773083725561864) (lf 1941613) (lf 1941613))) (node (node (lf 112161729912970) (lf 13423370312) (lf 1099005860212703280) (lf 112161729912970)) (node (lf 16308936883) (lf 105565330604086) (lf 16308936883) (lf 16308936883)) (node (lf 1744981) (lf 10402267168) (lf 1744981) (lf 1744981)) (node (lf 1135041812513980628) (lf 675616913140924428) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 47832447049751) (lf 878307492667850806) (lf 47832447049751) (lf 47832447049751)) (node (lf 3825639449) (lf 7822284265248361283614) (lf 3825639449) (lf 3825639449)) (node (lf 1008925627771322520) (lf 127553751547952) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 3178761) (lf 972868788506902542) (lf 3178761) (lf 3178761))) (node (node (lf 999886538786652302) (lf 98961281417232) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12953575607) (lf 918833285265195060) (lf 12953575607) (lf 12953575607)) (node (lf 876645) (lf 1099008061853302892) (lf 876645) (lf 876645)) (node (lf 3293509) (lf 972878684648570902) (lf 3293509) (lf 3293509)))) (node (node (node (lf 4764852231) (lf 3506559) (lf 1044953871812460580) (lf 4764852231)) (node (lf 59926403915789) (lf 9298077831044803428376) (lf 59926403915789) (lf 59926403915789)) (node (lf 8560262138234951729288) (lf 1130533258238197772) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16980484269) (lf 1098953083654111240) (lf 16980484269) (lf 16980484269))) (node (node (lf 95667109314694) (lf 15033983072) (lf 9076861034940148318264) (lf 95667109314694)) (node (lf 134702859460773) (lf 13422411848) (lf 134702859460773) (lf 134702859460773)) (node (lf 134704470204565) (lf 138005219033120) (lf 134704470204565) (lf 134704470204565)) (node (lf 135805928128694) (lf 8560027917512914272268) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 7895918115861830975622) (lf 774702701744422928) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 499763) (lf 783720898397323308) (lf 499763) (lf 499763)) (node (lf 2056415) (lf 1130531062167699512) (lf 2056415) (lf 2056415)) (node (lf 3326231) (lf 1153030365788028942) (lf 3326231) (lf 3326231))) (node (node (lf 352291) (lf 1135019264605519888) (lf 352291) (lf 352291)) (node (lf 141300197728441) (lf 8265060179407863906358) (lf 141300197728441) (lf 141300197728441)) (node (lf 1990819) (lf 7305541231908302716936) (lf 1990819) (lf 1990819)) (node (lf 3359055) (lf 118758396182560) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1677860873) (lf 810737553325326360) (lf 972878685722312742) (lf 1677860873)) (node (lf 61026184060943) (lf 123155906297886) (lf 61026184060943) (lf 61026184060943)) (node (lf 130305886871749) (lf 1062934733740933134) (lf 130305886871749) (lf 130305886871749)) (node (lf 17248936169) (lf 9076689871766028861448) (lf 17248936169) (lf 17248936169))) (node (node (lf 10035244966473436872716) (lf 963877533244899358) (lf 1153051260133146692) (lf 10035244966473436872716)) (node (lf 93696104703966975552176150) (lf 138552693194836) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 135804250415315) (lf 1130537657895387172) (lf 135804250415315) (lf 135804250415315)) (node (lf 1711436585663037532) (lf 9076626823570268815372) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 10330428900450345598996) (lf 13690830864) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 2056383) (lf 1135001672419491884) (lf 2056383) (lf 2056383)) (node (lf 15101305037) (lf 1107993270875504708) (lf 15101305037) (lf 15101305037)) (node (lf 3391789) (lf 81367081943060) (lf 3391789) (lf 3391789))) (node (node (lf 8412526040113556504708) (lf 117657945423896) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 46734412161093) (lf 9298167929425630068808) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443547845) (lf 1152999579059339272) (lf 16443547845) (lf 16443547845)) (node (lf 3391835) (lf 1044936275599491104) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1335435) (lf 3244397) (lf 1108013059601661984) (lf 1335435)) (node (lf 7046897703) (lf 8264916047727113371672) (lf 7046897703) (lf 7046897703)) (node (lf 1035937878814244998) (lf 85221278351368) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15503777959) (lf 118756382867464) (lf 15503777959) (lf 15503777959))) (node (node (lf 1155085) (lf 12080930868) (lf 891820483057057840) (lf 1155085)) (node (lf 4362477615) (lf 117659421818926) (lf 4362477615) (lf 4362477615)) (node (lf 5839167571) (lf 828747553654112278) (lf 5839167571) (lf 5839167571)) (node (lf 8389566549) (lf 639588116121894924) (lf 8389566549) (lf 8389566549))) (node (node (lf 810731505810817156) (lf 1008913530592428078) (lf 1108019663248212084) (lf 810731505810817156)) (node (lf 3825655861) (lf 7527082316872943042590) (lf 3825655861) (lf 3825655861)) (node (lf 119311441764505) (lf 1107976778201088038) (lf 119311441764505) (lf 119311441764505)) (node (lf 141304224555201) (lf 828740400520101902) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 1302683) (lf 94563234840592) (lf 1302683) (lf 1302683)) (node (lf 16980091053) (lf 1008901980485697582) (lf 16980091053) (lf 16980091053)) (node (lf 193520556818524) (lf 138005219836022) (lf 193520556818524) (lf 193520556818524)) (node (lf 3522875) (lf 828744798566613014) (lf 3522875) (lf 3522875)))) (node (node (node (lf 10000375941) (lf 3375485) (lf 1044925280483147812) (lf 10000375941)) (node (lf 11745468587) (lf 7822239225953552613400) (lf 11745468587) (lf 11745468587)) (node (lf 128107668906183) (lf 140754333794312) (lf 128107668906183) (lf 128107668906183)) (node (lf 13429788191944845590604) (lf 6789149491433807593480) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 17043571204107) (lf 13691805772) (lf 1108019656671526960) (lf 17043571204107)) (node (lf 1482805) (lf 116560447045686) (lf 1482805) (lf 1482805)) (node (lf 12544308438262509879364) (lf 138001863180320) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 1135041811574325428) (lf 828739301008474124) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 118207768879251) (lf 1008913531129298998) (lf 118207768879251) (lf 118207768879251)) (node (lf 466969) (lf 918821190637289502) (lf 466969) (lf 466969)) (node (lf 761883) (lf 130852286480432) (lf 761883) (lf 761883)) (node (lf 3244301) (lf 1044913185855242254) (lf 3244301) (lf 3244301))) (node (node (lf 18144022437905) (lf 864791188308672528) (lf 18144022437905) (lf 18144022437905)) (node (lf 12819292319) (lf 1135006070466002996) (lf 12819292319) (lf 12819292319)) (node (lf 1925349) (lf 1130538762775740532) (lf 1925349) (lf 1925349)) (node (lf 3227975) (lf 140751985098774) (lf 3227975) (lf 3227975)))) (node (node (node (lf 10134560903) (lf 1597456) (lf 8707908128071660404772) (lf 10134560903)) (node (lf 95119232770189) (lf 9298113859841822457880) (lf 95119232770189) (lf 95119232770189)) (node (lf 15772262603) (lf 137998239006734) (lf 15772262603) (lf 15772262603)) (node (lf 139104127393965) (lf 7305739390291907379208) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 9346855575561) (lf 774708756708950046) (lf 972886384317087812) (lf 9346855575561)) (node (lf 9002857885867424759972) (lf 138551887888456) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9002984002601856041108) (lf 1130494776941264932) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 7986913385) (lf 8560036924712169029644) (lf 7986913385) (lf 7986913385))) (node (node (lf 7896026205551422750854) (lf 900803493189845008) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 516139) (lf 810742496161595436) (lf 516139) (lf 516139)) (node (lf 1728667) (lf 1130538758749208632) (lf 1728667) (lf 1728667)) (node (lf 3408159) (lf 1098997065864609806) (lf 3408159) (lf 3408159))) (node (node (lf 1400995) (lf 1135023662652096528) (lf 1400995) (lf 1400995)) (node (lf 140750441922748) (lf 8265105215404137693238) (lf 140750441922748) (lf 140750441922748)) (node (lf 7047258181) (lf 9002641686692668473352) (lf 7047258181) (lf 7047258181)) (node (lf 3490127) (lf 140748628738080) (lf 3490127) (lf 3490127)))) (node (node (node (lf 79791760533807327459983364) (lf 900827138058944536) (lf 1044953871946678310) (lf 79791760533807327459983364)) (node (lf 91277957943850287122169894) (lf 100067101294636) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 15906480269) (lf 85222083526676) (lf 15906480269) (lf 15906480269)) (node (lf 1941737) (lf 1071975467697684488) (lf 1941737) (lf 1941737))) (node (node (lf 10134659219) (lf 878300894926897196) (lf 1098997069622706246) (lf 10134659219)) (node (lf 101717107859607) (lf 6420241643651337650206) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804250415303) (lf 137999849750566) (lf 135804250415303) (lf 135804250415303)) (node (lf 14020088509751603462204) (lf 972886380558991372) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 101715094462613) (lf 15033171984) (lf 101715094462613) (lf 101715094462613)) (node (lf 1400987) (lf 8264952088618760306734) (lf 1400987) (lf 1400987)) (node (lf 16980353229) (lf 118760544624710) (lf 16980353229) (lf 16980353229)) (node (lf 3457327) (lf 1098959680723746836) (lf 3457327) (lf 3457327))) (node (node (lf 100617059360903) (lf 6420178589958019465240) (lf 100617059360903) (lf 100617059360903)) (node (lf 117111747322053) (lf 1135030259721961550) (lf 117111747322053) (lf 117111747322053)) (node (lf 7449944167) (lf 972858892499451912) (lf 7449944167) (lf 7449944167)) (node (lf 3539291) (lf 140749836845088) (lf 3539291) (lf 3539291)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3473761) (lf 118760543928352) (lf 77978150488493595035746308)) (node (lf 1035923583015338118) (lf 711652309242986520) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7822338331541218279556) (lf 1130481580922486792) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7986798663) (lf 675614713043927048) (lf 7986798663) (lf 7986798663))) (node (node (lf 109960357789828) (lf 10940039198) (lf 8707908129171172032550) (lf 109960357789828)) (node (lf 96218744414351) (lf 116559775957036) (lf 96218744414351) (lf 96218744414351)) (node (lf 61028197523471) (lf 1044920335634071572) (lf 61028197523471) (lf 61028197523471)) (node (lf 7986896947) (lf 9076842994153359736840) (lf 7986896947) (lf 7986896947))) (node (node (lf 46732801155093) (lf 94568939372588) (lf 1153049061244076102) (lf 46732801155093)) (node (lf 135801968320663) (lf 6641611579735509680158) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804116164759) (lf 891803996086911014) (lf 135804116164759) (lf 135804116164759)) (node (lf 9445872513900345000124) (lf 1098997065730392076) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 101715094446217) (lf 819741997224149008) (lf 101715094446217) (lf 101715094446217)) (node (lf 4362575925) (lf 8264961095818015064110) (lf 4362575925) (lf 4362575925)) (node (lf 6510338079) (lf 1130533262130511942) (lf 6510338079) (lf 6510338079)) (node (lf 3391797) (lf 1153022669609173012) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1089541) (lf 3482023) (lf 140753998102560) (lf 1089541)) (node (lf 3825508361) (lf 783709903281045528) (lf 3825508361) (lf 3825508361)) (node (lf 40136939708425) (lf 1130512367248523272) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449976939) (lf 140746615422984) (lf 7449976939) (lf 7449976939))) (node (node (lf 81000834017446539126980612) (lf 13087719478) (lf 1107994367903711280) (lf 81000834017446539126980612)) (node (lf 35737416605713) (lf 109963242962996) (lf 35737416605713) (lf 35737416605713)) (node (lf 14430150867) (lf 1130531059885998102) (lf 14430150867) (lf 14430150867)) (node (lf 139104664576213) (lf 8707502790911056789516) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 954862087250813060) (lf 864790095440904244) (lf 1153055660595642472) (lf 954862087250813060)) (node (lf 466999) (lf 7084369466302363254814) (lf 466999) (lf 466999)) (node (lf 123709622493337) (lf 107762541953072) (lf 123709622493337) (lf 123709622493337)) (node (lf 3219847) (lf 1062927584633028622) (lf 3219847) (lf 3219847))) (node (node (lf 86440483642843358226989070) (lf 864786790262095888) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 532543) (lf 8264961099116549947444) (lf 532543) (lf 532543)) (node (lf 193520556802080) (lf 1130534363923857512) (lf 193520556802080) (lf 193520556802080)) (node (lf 3473729) (lf 738672805482364950) (lf 3473729) (lf 3473729)))) (node (node (node (lf 13221798021) (lf 3506557) (lf 972878685588095012) (lf 13221798021)) (node (lf 1417261) (lf 7822284261949826400280) (lf 1417261) (lf 1417261)) (node (lf 13490495625) (lf 1130493675819008012) (lf 13490495625) (lf 13490495625)) (node (lf 16980484331) (lf 1153012773199069192) (lf 16980484331) (lf 16980484331))) (node (node (lf 43433863667727) (lf 14227767363) (lf 8560172056890246201400) (lf 43433863667727)) (node (lf 99517816152213) (lf 112163071557696) (lf 99517816152213) (lf 99517816152213)) (node (lf 117112149942421) (lf 16846094368) (lf 117112149942421) (lf 117112149942421)) (node (lf 7986667575) (lf 1062926485121400844) (lf 7986667575) (lf 7986667575))) (node (node (lf 118209782161559) (lf 1008913531800387648) (lf 118209782161559) (lf 118209782161559)) (node (lf 864792845495992472) (lf 1134993975838097438) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1827037) (lf 138005219033136) (lf 1827037) (lf 1827037)) (node (lf 3457297) (lf 972878684111699982) (lf 3457297) (lf 3457297))) (node (node (lf 53330676293663) (lf 900825483422728208) (lf 53330676293663) (lf 53330676293663)) (node (lf 96716463925156082222497824) (lf 7896071254737473241142) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1990887) (lf 5534653800828964536328) (lf 1990887) (lf 1990887)) (node (lf 3490121) (lf 1044925280483049504) (lf 3490121) (lf 3490121)))) (node (node (node (lf 13355835527) (lf 117660831105040) (lf 891803990382477350) (lf 13355835527)) (node (lf 1062944631225090188) (lf 100066161770526) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 59928551661581) (lf 828747553117241358) (lf 59928551661581) (lf 59928551661581)) (node (lf 13503516619794991923246) (lf 1153022668803866632) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 26940249612303) (lf 878301993499017246) (lf 1044953873959944260) (lf 26940249612303)) (node (lf 1499191) (lf 138552156323916) (lf 1499191) (lf 1499191)) (node (lf 65426780905495) (lf 118758262923300) (lf 65426780905495) (lf 65426780905495)) (node (lf 206716105818168) (lf 1044912086343614476) (lf 206716105818168) (lf 206716105818168))) (node (node (lf 18143619768329) (lf 10603446288) (lf 18143619768329) (lf 18143619768329)) (node (lf 1548467) (lf 864785691690139692) (lf 1548467) (lf 1548467)) (node (lf 6510321749) (lf 138003206406212) (lf 6510321749) (lf 6510321749)) (node (lf 3227941) (lf 1153055654555844622) (lf 3227941) (lf 3227941))) (node (node (lf 99517413499013) (lf 98966247473176) (lf 99517413499013) (lf 99517413499013)) (node (lf 614467) (lf 963875879145553984) (lf 614467) (lf 614467)) (node (lf 15906709733) (lf 6789041405042750504968) (lf 15906709733) (lf 15906709733)) (node (lf 3473749) (lf 127550328537120) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 1335429) (lf 3162467) (lf 127557845188640) (lf 1335429)) (node (lf 3825524773) (lf 6420241640352802766872) (lf 3825524773) (lf 3825524773)) (node (lf 1630279) (lf 1130485978969063432) (lf 1630279) (lf 1630279)) (node (lf 15638257863) (lf 1153003977105915912) (lf 15638257863) (lf 15638257863))) (node (node (lf 1006739467) (lf 11544059948) (lf 1153055656166457382) (lf 1006739467)) (node (lf 1071952929991475342) (lf 98967723868206) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 12322920488879339913230) (lf 140754333892628) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16577880275) (lf 1153051256106614792) (lf 16577880275) (lf 16577880275))) (node (node (lf 99516071190675) (lf 810743601377476654) (lf 1099005866923688040) (lf 99516071190675)) (node (lf 9076626847213796245654) (lf 7527055295275178770462) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8191327264458147414166) (lf 1044926383417786406) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 210014640652382) (lf 8781713105571002810380) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 828746454143238280) (lf 1008893184392282128) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 8389107765) (lf 7896071250339426730030) (lf 8389107765) (lf 8389107765)) (node (lf 778319) (lf 140754334302278) (lf 778319) (lf 778319)) (node (lf 3424567) (lf 1108004265522020372) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4630618117) (lf 3424633) (lf 8560036937906308562980) (lf 4630618117)) (node (lf 7046897713) (lf 6715425574329711493144) (lf 7046897713) (lf 7046897713)) (node (lf 1477237857281687560) (lf 1130531058946473992) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 16040943819) (lf 972867688592605192) (lf 16040943819) (lf 16040943819))) (node (node (lf 94567463469188) (lf 13087801408) (lf 135254426697776) (lf 94567463469188)) (node (lf 92487031301390908245950482) (lf 117659824472116) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 14430134419) (lf 137999715434528) (lf 14430134419) (lf 14430134419)) (node (lf 139104664461493) (lf 5534689831825006821388) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 30238650343447) (lf 954870335466537012) (lf 30238650343447) (lf 30238650343447)) (node (lf 4362543157) (lf 9297978755151535980574) (lf 4362543157) (lf 4362543157)) (node (lf 1008925627905638552) (lf 14495907867) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3514795) (lf 738668407435853838) (lf 3514795) (lf 3514795))) (node (node (lf 105014031999119) (lf 1008901980485435408) (lf 105014031999119) (lf 105014031999119)) (node (lf 4228243487) (lf 8265006135112823734324) (lf 4228243487) (lf 4228243487)) (node (lf 17248821469) (lf 1130538761970434152) (lf 17248821469) (lf 17248821469)) (node (lf 3178821) (lf 9076545764274534137878) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1543577607) (lf 3408255) (lf 9076626836764408348708) (lf 1543577607)) (node (lf 59926672416805) (lf 9298059816646293913624) (lf 59926672416805) (lf 59926672416805)) (node (lf 14564270217) (lf 1044920335097200652) (lf 14564270217) (lf 14564270217)) (node (lf 16980484325) (lf 118756382998536) (lf 16980484325) (lf 16980484325))) (node (node (lf 96217938911367) (lf 14362894422) (lf 1098997068683182136) (lf 96217938911367)) (node (lf 101716973625493) (lf 123158187999296) (lf 101716973625493) (lf 101716973625493)) (node (lf 134704738771093) (lf 130852286480416) (lf 134704738771093) (lf 134704738771093)) (node (lf 135805189939383) (lf 738667307924226060) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 118208171532423) (lf 1135024762163740739) (lf 118208171532423) (lf 118208171532423)) (node (lf 105565532897432) (lf 6715398563727063498796) (lf 105565532897432) (lf 105565532897432)) (node (lf 1810587) (lf 1130512370469748792) (lf 1810587) (lf 1810587)) (node (lf 3277077) (lf 972886380693209102) (lf 3277077) (lf 3277077))) (node (node (lf 53330676293649) (lf 1135012667535654928) (lf 53330676293649) (lf 53330676293649)) (node (lf 11806208975238511067168) (lf 8265042165009354391606) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 1925315) (lf 630578717843881992) (lf 1925315) (lf 1925315)) (node (lf 3440973) (lf 140748494503968) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1122313) (lf 13087473688) (lf 1098969576328527910) (lf 1122313)) (node (lf 1433647) (lf 10603839518) (lf 1433647) (lf 1433647)) (node (lf 13758980293) (lf 118757658837006) (lf 13758980293) (lf 13758980293)) (node (lf 16040960233) (lf 1153029265873731592) (lf 16040960233) (lf 16040960233))) (node (node (lf 26940249612297) (lf 954849988058832926) (lf 140751985475652) (lf 26940249612297)) (node (lf 65424633159703) (lf 16912449614) (lf 65424633159703) (lf 65424633159703)) (node (lf 12618104422856248573974) (lf 1130533259848810532) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2056435) (lf 140746883989516) (lf 2056435) (lf 2056435))) (node (node (lf 31338296188949) (lf 12214255632) (lf 31338296188949) (lf 31338296188949)) (node (lf 1564851) (lf 8265060173910305767468) (lf 1564851) (lf 1564851)) (node (lf 8389369941) (lf 1130533261996294212) (lf 8389369941) (lf 8389369941)) (node (lf 3326247) (lf 972859992816402452) (lf 3326247) (lf 3326247))) (node (node (lf 1026919682631049378) (lf 112160387203096) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1663171) (lf 9298113881832055013440) (lf 1663171) (lf 1663171)) (node (lf 16443613413) (lf 8559928836122088685576) (lf 16443613413) (lf 16443613413)) (node (lf 3473751) (lf 135247849455648) (lf 3473751) (lf 3473751))))) (node (node (node (node (lf 1335431) (lf 3309923) (lf 135254426697760) (lf 1335431)) (node (lf 3288653833) (lf 774702704026288152) (lf 3288653833) (lf 3288653833)) (node (lf 98531217821732469624815622) (lf 1130493675550572552) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040911015) (lf 828737101985218568) (lf 16040911015) (lf 16040911015))) (node (node (lf 13624270987) (lf 11677491246) (lf 1062950674377408560) (lf 13624270987)) (node (lf 3288719405) (lf 112161863598126) (lf 3288719405) (lf 3288719405)) (node (lf 1843401) (lf 1130494776001740822) (lf 1843401) (lf 1843401)) (node (lf 2007157) (lf 639588115048153100) (lf 2007157) (lf 2007157))) (node (node (lf 117108257235077) (lf 918841538044854318) (lf 1108015265201700972) (lf 117108257235077)) (node (lf 35737953558581) (lf 8264925058224903012382) (lf 35737953558581) (lf 35737953558581)) (node (lf 9076798001593970114710) (lf 1071947981182058534) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1720439936224313406) (lf 738668406630514702) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 972878684850667656) (lf 864785690750451728) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 16980123837) (lf 918829986730311726) (lf 16980123837) (lf 16980123837)) (node (lf 15101321375) (lf 138004548747372) (lf 15101321375) (lf 15101321375)) (node (lf 3440955) (lf 1153056754470141972) (lf 3440955) (lf 3440955)))) (node (node (node (lf 10000343173) (lf 3539321) (lf 828752495148138532) (lf 10000343173)) (node (lf 10920940896786848186376) (lf 7084369463003828371480) (lf 10920940896786848186376) (lf 10920940896786848186376)) (node (lf 14564270279) (lf 1130537656016338952) (lf 14564270279) (lf 14564270279)) (node (lf 68726792478765) (lf 9076536749378697986056) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 918828891447050372) (lf 13690830883) (lf 140753058463792) (lf 918828891447050372)) (node (lf 12282388627) (lf 109963377180726) (lf 12282388627) (lf 12282388627)) (node (lf 46734814781461) (lf 16844718112) (lf 46734814781461) (lf 46734814781461)) (node (lf 1135041812513980596) (lf 972859992279531532) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 84022336846697872777953286) (lf 954863182198366262) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 4362543129) (lf 8265006123018195828766) (lf 4362543129) (lf 4362543129)) (node (lf 778333) (lf 138004279394352) (lf 778333) (lf 778333)) (node (lf 3227913) (lf 1153012773601722382) (lf 3227913) (lf 3227913))) (node (node (lf 999903581552459926) (lf 954862082686615568) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12953575599) (lf 8265060178308352278580) (lf 12953575599) (lf 12953575599)) (node (lf 843811) (lf 140753327317100) (lf 843811) (lf 843811)) (node (lf 3342661) (lf 972885281718435862) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4764917767) (lf 3539327) (lf 1062968270321975332) (lf 4764917767)) (node (lf 90671650296583557193433100) (lf 954846689524039704) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1663051) (lf 1071941932861472780) (lf 1663051) (lf 1663051)) (node (lf 15906480301) (lf 1107960283043069960) (lf 15906480301) (lf 15906480301))) (node (node (lf 95668115988618) (lf 16912769148) (lf 9076897063737167347768) (lf 95668115988618)) (node (lf 134702859460757) (lf 116561655005256) (lf 134702859460757) (lf 134702859460757)) (node (lf 9003002018649834406084) (lf 17181138976) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1112522164304265398) (lf 9002749775282748817420) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 7896026205551489900690) (lf 783709901133381648) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 499755) (lf 7895990184446622285868) (lf 499755) (lf 499755)) (node (lf 1826971) (lf 1062950677531951160) (lf 1826971) (lf 1826971)) (node (lf 3424537) (lf 1044953870336065550) (lf 3424537) (lf 3424537))) (node (node (lf 417827) (lf 116553870327824) (lf 417827) (lf 417827)) (node (lf 106115624304824) (lf 9298077847537477845046) (lf 106115624304824) (lf 106115624304824)) (node (lf 8929278100447367282850) (lf 972854494452875272) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3408207) (lf 1044926379994693664) (lf 3408207) (lf 3408207)))) (node (node (node (lf 40133852274697) (lf 819744752580083736) (lf 8560118003799113007142) (lf 40133852274697)) (node (lf 61026049810471) (lf 138549069316126) (lf 61026049810471) (lf 61026049810471)) (node (lf 14832738501) (lf 1071941932995690510) (lf 14832738501) (lf 14832738501)) (node (lf 1958121) (lf 1153030365385375752) (lf 1958121) (lf 1958121))) (node (node (lf 10035244966473436872712) (lf 783720904101576748) (lf 1153056757691367492) (lf 10035244966473436872712)) (node (lf 93696104730989123407757334) (lf 123159664394326) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 119311441748119) (lf 1130538757407031332) (lf 119311441748119) (lf 119311441748119)) (node (lf 1711436585663037500) (lf 972885281047347212) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 10330428900450345598984) (lf 638992) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1466539) (lf 8265105209906579554348) (lf 1466539) (lf 1466539)) (node (lf 16980386013) (lf 1130538759554515012) (lf 16980386013) (lf 16980386013)) (node (lf 3440941) (lf 828743699054985236) (lf 3440941) (lf 3440941))) (node (node (lf 1368103) (lf 123155503644696) (lf 1368103) (lf 1368103)) (node (lf 97926681079912863791333380) (lf 9298113888429124780108) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443547813) (lf 5534689829625983565832) (lf 16443547813) (lf 16443547813)) (node (lf 3440987) (lf 1062950674377408544) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1597579) (lf 3309933) (lf 140753058463776) (lf 1597579)) (node (lf 7046750217) (lf 6641611576436974796824) (lf 7046750217) (lf 7046750217)) (node (lf 8486466154191170060422) (lf 137997836484616) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9076870068535266164902) (lf 1044909887320227848) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 42332338626571) (lf 12080144436) (lf 118760409694256) (lf 42332338626571)) (node (lf 3288719377) (lf 123156980039726) (lf 3288719377) (lf 3288719377)) (node (lf 7718215763) (lf 1130504671606538262) (lf 7718215763) (lf 7718215763)) (node (lf 8389566517) (lf 7231763265011608305676) (lf 8389566517) (lf 8389566517))) (node (node (lf 954846693886673028) (lf 1135002771931029550) (lf 140753864687732) (lf 954846693886673028)) (node (lf 4362543159) (lf 810734799580200990) (lf 4362543159) (lf 4362543159)) (node (lf 123709622509769) (lf 1130538757541249062) (lf 123709622509769) (lf 123709622509769)) (node (lf 17248821441) (lf 882783596853854222) (lf 17248821441) (lf 17248821441))) (node (node (lf 1269907) (lf 954857684640038928) (lf 1269907) (lf 1269907)) (node (lf 1564735) (lf 1135002771931119662) (lf 1564735) (lf 1564735)) (node (lf 1585320401457348640) (lf 17181925592) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3350935) (lf 882787994900365334) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11074117765) (lf 3391869) (lf 1062939679261065252) (lf 11074117765)) (node (lf 11611234443) (lf 8264961083723387158552) (lf 11611234443) (lf 11611234443)) (node (lf 119310502125705) (lf 698136016963354636) (lf 119310502125705) (lf 119310502125705)) (node (lf 13429788191944845590572) (lf 972868788104249352) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 43431850270727) (lf 1335374) (lf 140753863868464) (lf 43431850270727)) (node (lf 64324987297813) (lf 117659958689846) (lf 64324987297813) (lf 64324987297813)) (node (lf 12544308438262509879316) (lf 108862053597216) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 2023543) (lf 882782497342226444) (lf 2023543) (lf 2023543))) (node (node (lf 100615985504407) (lf 918841539252813888) (lf 100615985504407) (lf 100615985504407)) (node (lf 106115288719541) (lf 7896125284738862252062) (lf 106115288719541) (lf 106115288719541)) (node (lf 778323) (lf 138004682096688) (lf 778323) (lf 778323)) (node (lf 3260685) (lf 1062927584633159694) (lf 3260685) (lf 3260685))) (node (node (lf 35736342749209) (lf 900819985864507408) (lf 35736342749209) (lf 35736342749209)) (node (lf 12819226783) (lf 8265096207105371308084) (lf 12819226783) (lf 12819226783)) (node (lf 1990885) (lf 140754334679156) (lf 1990885) (lf 1990885)) (node (lf 3342663) (lf 747687700647411744) (lf 3342663) (lf 3342663)))) (node (node (node (lf 11208302727) (lf 94568939094032) (lf 1153049058962374692) (lf 11208302727)) (node (lf 130303739125925) (lf 9298167903037351002136) (lf 130303739125925) (lf 130303739125925)) (node (lf 13758980235) (lf 747682759824424974) (lf 13758980235) (lf 13758980235)) (node (lf 1957999) (lf 972878683709046792) (lf 1957999) (lf 1957999))) (node (node (lf 18143082831885) (lf 878296495940796446) (lf 8707755023276515573828) (lf 18143082831885)) (node (lf 9002857885867424759956) (lf 13690847308) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9003002017000365523092) (lf 90170355744804) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7986913337) (lf 8707610877302113878028) (lf 7986913337) (lf 7986913337))) (node (node (lf 1253401) (lf 83568118398992) (lf 1253401) (lf 1253401)) (node (lf 516123) (lf 8264952087519248678956) (lf 516123) (lf 516123)) (node (lf 2056395) (lf 140754334187576) (lf 2056395) (lf 2056395)) (node (lf 3440927) (lf 1108004265119367182) (lf 3440927) (lf 3440927))) (node (node (lf 1466531) (lf 1135030259721961488) (lf 1466531) (lf 1466531)) (node (lf 140750441922744) (lf 9298167919530025418806) (lf 140750441922744) (lf 140750441922744)) (node (lf 7852630117) (lf 9076428662987640897544) (lf 7852630117) (lf 7852630117)) (node (lf 3539279) (lf 101158828245024) (lf 3539279) (lf 3539279)))) (node (node (node (lf 110511187370119) (lf 918841536568459288) (lf 1062968270456193062) (lf 110511187370119)) (node (lf 91277957880799342247591950) (lf 105564659515436) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 130306960629957) (lf 85222083657748) (lf 130306960629957) (lf 130306960629957)) (node (lf 2105581) (lf 1108004264716713992) (lf 2105581) (lf 2105581))) (node (node (lf 14161191059) (lf 819749701120606252) (lf 1108004268877463622) (lf 14161191059)) (node (lf 135802102669479) (lf 7084324430306089467934) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311441649815) (lf 828753601303609382) (lf 119311441649815) (lf 119311441649815)) (node (lf 141304224719085) (lf 9076689873965052117004) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 119307280507029) (lf 16912449552) (lf 119307280507029) (lf 119307280507029)) (node (lf 2056363) (lf 7084369475098456277038) (lf 2056363) (lf 2056363)) (node (lf 1135030266232471756) (lf 138003206422598) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 3506479) (lf 140747420729364) (lf 3506479) (lf 3506479))) (node (node (lf 127005875364007) (lf 6641539518842936737816) (lf 127005875364007) (lf 127005875364007)) (node (lf 117111478853765) (lf 9298167936022699835476) (lf 117111478853765) (lf 117111478853765)) (node (lf 7047274567) (lf 8559955857719852957704) (lf 7047274567) (lf 7047274567)) (node (lf 3318163) (lf 891820483057057824) (lf 3318163) (lf 3318163)))))))
set_option maxRecDepth 524288 in
private def p34866 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x51c0cb52798d1a0e0a182c303060a0e0a93bc83b102216e2104c1db041149d617f8208a4e70f8c01683f8a4d70fac93552718d121bfc35a526f8d121b42935c04524d549b630884d0a4d711242055269831a022a933c009003217d4265840aa4cb1ec43dd45158b9a19b227dc4fb09ee158a289c5130aa21452931c06d235d498628e925f894e144292ec6890bea175a903c5f50996481a8a6c3eb22993db630384e7082d0c460c18f6c861f0c3c1b78310905317a4312476b81921dac3a1c8290e85496e27f841ea4b300340048152a4af00240aa441987da1062229c45301150b96033841c85c30b941b382e0a33301b48cc525582821664288525389fa10625b0cb6117620e445ad4b6187160e1c1c48b60a4a33fcc0adc1711ef1055e0ad801502ad493e92792511f8e089c7fa5251845608cc7e1524f9c3e385c1148e10a49b076401f81eca4970e942c391ea8d7b0cf419c8a308d731af42df86b8a49315c405191ed0c76096c4228779904e1de2923c69f0d462fba0fac5f903e9131e2638562a48b024405752438d121ada0dcc36b06ca165c0dc524187760c227aec5d500493d1e7a38f570dc63d7291fc0a315c948f678386e31e0548ee04880d48db31bb439046d58daa171c36c5163833a458c2b15239876e46aa91bc37104c948c68f092308f3b215c1b187ad0f3948d6179923390a21e3e418878ea46327dc917c1bd14e948b6916922f039e0714501522fa45a282c0e18a48a45b06f40e581c9166d48ae132826d047e02c2914c6d30da20c1c28752278602143a384c709039e072c4f55225a44a07240e189e0a44b27ac0de8a68a44702440585221834202c290fc09101a548760ee823f0049486e1db83d6a433005c2eb52178c1210561f28414a23b447437190d0a42b0f9402c8416a4270ac41c152118dbe4332907c1db0c2e175a4dbc10109ee12ca425c16d12a11ee63dc89bb0d3a26da3dcc69f0d46277239ac7b910721cd23f0c84b109a1f82669c6dd19a5483600a801b01a5482e11e828aa41312f442187e590621f92903c3eb089600ec20552058bae1bbc3478562a4070e8c1e4482f90861b9c395c72b105d1bd62b586f487ef0f8c1fb520190721ee28ffd1ff24023f5c1068fc6a403089410c8fbea3ff3f047f382131fa147f65628a6b037e27b27b6c05d010931ee0b6816702e63db2604cc7b181a05846044c7b82da059c63d51fb871e1bda8fcc6ef0d16158a8fbc6b10e0d47d622c856908d502e60a08599037502d605a800b017147ce0e280f4a29f0ef48a751f183360eac09781a8a39b066c1d780c703551ab61d191cc8d4f1ab435385d6a3df1b0c38751ed872218ec37d51eb8b460f348f4c80910161ea20dbc19d036d479e2b3859ca3cb13b48f1c7ed0ebd47860e581c513c11c264fb81c9159d0f862be8708824f1bb438387090d1217bc2eb41218242003409343df83b200e42fb82d103e502361f0836507bd022e046800901151c9e0228406804712bc01180150a22143c30c841c8e4b001c3938724a3bf18bc23051dd8b461c548edd13710014766402875790621d5a8ebc5eb080913460ed82fd0411131626284d10ac547563088208a3870c1c8e151d385720e0a8e8d07d0dc2420a8e7c2b1061547361c583cc88370fb420d51cb886646e28e4c3eb03b2011c01251c7894e158a63cc23d04c531de63c8c770ac547162fc804708111ed63ff87b4a3871a2436b441b89fe10dc20d51c1887246fe30791b88137068404d51bd812e034a8ddc3ed083546e61f6841ca36f18548d8c61d051946be1f691b08e631d942d1873110191d6e8d7875aa36b197c14851b38916452e39687608fb7452c3ed51b18c3a1072105c1db041546be4268800a35b044408b8024a35708f414851a98af21362210c3ed0841469e8cb85a2a34b076c30e820aa347129c26f51a18f661cf6414873ca33f0e5c1ee47d5909a1f523a7c8230e9d2076414881ca33b1a2435a519b8dda1c223d8c83b0f61466630e82088fd321343f4472d8e5a1f6a3bac8410ee9465e41f8802a32b1fa4426883c8fe3202c3f847ed8e561fb28c9c39522e946460a08196a31f06740d080d2a31b1a7c1c786f8a3171e244188842a31308f414651878b761b4a8c2c6130da5460e03a8e14a30344dc41e517f872a0f5a8bec345226545ee1898377052945e60ee81df070545de8b983caa2eb08f41345173a25e1c528b8c6ed073a1974385516f8dba403a8b6c05b010e002c06947338e661e2c179516ba2a60f2a8b4c72d0e8e03d23a4d15307911cbe3978748a2cf0d2c7ef5165819e06e28b1c101036d1e1e4208786a2c30fbc1f88562a2bf1274276515d815a079c135515b864e3fca8acc2b122a9455e1c58adca2ab08f41cc8382a2a720fc3d1515193da07244b9514f833a04fc0db514d8bea102a3b4c8390ed10366389912f079d035e06b801301b1203e42b83c90f571cc43d547818e621e02391c723101e16e28a5c82710a5452638a8281228f214c3bec8270ef945162c987148ef721343bd514381fa00928a0c19d037144fe25384da907f210441f513d8f4244ee426875aa27321543b1c80b0ec544de426884aa26b14ec246513387260f5a898c39904c944be425884d0f410f462c185a2879f0f441a983ce8b4f066c2c383a5035116962d385370b49) (ReplayFast.packedGroup 6 0x4d163e38846a68717dc0f7534190861cac375533f88c2158a422c8450fa211b2899c3b5067e44ca99ec04303d94cee09486bf06194ce62f681eea66f01ac8dd5335876a0d0c1ed51f38146030414d81ab23e64cce3a38760a663257c4ab80c712a54cbe2f6932d807207c2411c4411045450e0319142a657019c95452bd89764af2994c03f03e14c9e3d083cca62317e4988530380864c0a992c59922814c8e00481f28d1b0e0c34682baa64300f4092531f840e456410444d180d2134298ec0430bee0b640f9531b8082101a98cc47b08864712206c5f9008e103298bc3b522f94c5621b91b8824703f41678122a6270b440f95311808e102a27cc4f909e6158a987c43310254c3623d9222a617133439353098bd6111440944d5808a1352409c04110254c1e23693058fa21f22981c5ed26030b3c0f952ff80d646fa21cc60f08714bf622e8632a5f70ac418652e38bd6112431252698c22445e2f68624887310e4172443d8c1e10f431250d58c22189285cc06925b9181630e8206809b01343024e8da1aa3a3485c823125c5181630287358e6a01f286ad117089e435488b512b831a448e227808aa1ab448c93490d4a24744ac891822f21714be62fb81f2a5ef0ac41dd830ca5eb135c979c5470a214bc62dd91b8a5df16ec0f852ed873245d2975c119227d4ba609e8102a5cf04ec90e52e58bda07c2971d12322571a0489552e18072099a96fc1a512cd4b7630885ed25b7082410381f322b207c296cc5f903e54b5e1ca83d725ab0dc413452d38076111c04352d18bf207c2943c05d0302020a940c03903d93ea6030928689934a047d444b189621a4408144c38992130a8e1c61b23854b3e1a183d687b30ed41ec52858b421e5c401405580aa181413a9284a59b0ac416d52cb848a175a964c10300494b1e0d284e716854b1625a852ea3431784047802f04a6029c8d083f6a58745641a752c1876e0f6a95fc57309b14af62f283f8a57717ac20452b98c1a1892959c3b903654a062739058a4bb024c05852498c1a4a02917c4df0a5948a65cd81351705484615b8102906320c4824902b043240da8fbc5970369135626a914ca3df01848dd482380c2208a04dc45f013545ee1dd917aa2cb17c42044f6d8d2a175a426c71f011921061de883b8b2e4502418c831207a08548174831843a08bc81448278c3a107a411c60f083d04068b081009033186c9144817838e492a40ac3912491204e1f592b290170fac92e480987ca3db23ffc6dd24211ff60e5922e82b705cc0ad47fb8dda47da0f2c58b23dd069e0cd81a68357066c0d541d183a207921fdc3e307f506b60cd81ac8353066c0d441fb83a607ea20bc3e5082d1eb61df91648ecb1eb43b2474b8f5a1d2a3ccc80b0f311f7640588088fa7202c3ee47c790161f4a3cfc80b0f8d1d6640587588e731e7c39c445b8ffe116a003c7ff000d1f4641387d08f8b209c3e24773904e1dca3a3c8270e8d1f0e41887c28f1320c43c4477190621dc23cbc8410f2d1ca642087288f9b21043e6479b909a1e6a3c5c84d0f150abe41182ae8e7720ec39d45b9903216e23fcc8170b711fde40a85b88feb204c2dc45458ffa15123f9c7f70a891f263fc85448f371fcc2a247998ff615123cbc7f50a89116e3e4845a86c71e6c1b147958f2e0d8a3c1c79906c51ca63ca8362855f1e0c15740078e52001a95bc6150831181602a860488a7063422942e587da0b920fac1d903e926de1f889b6a42f016490b40b9833a02e28efc3ef23bd0f8637683e0a39b16448e6472787d61c9a95ac3b722fd106e035841aa3af0fac8eb4103833e040a34ac6ef0d29081e0ed8206840b076c102446187de11822d3c1c70b4d07ce0ec81f283df07640f741f183b207c2101c1db0405101e1f58406881b0fac20646338de218ca383c6ed0e0d1c1637687048e071bb4381441f87da107a15dc1df057512ce1f884b283db07640f641b5833a06d20ddc19d037506ce0ce81b28e171bb4385440987d61022202c3eb0809208630c8820a4db01a493651a580da46928e2c3eb238945c62be9170a56711ec20452b1869a0e4c1a7426d894e1432133c26706d209b221ac43523714abe30c91b8a55b006c05752ab80c24aa630a91b8890317c4240515987764562953c05f24e91dbe3cf876ea54b152428652a385f20e0a8c2c6130a2a4612950c03b08960c4294fc09701a947762c291dca53b020c00580d4a537076c17f861b040949d60ed9274a4a71864929529990061f8e42087e2820347e42b181010965134e07f8562898f134c26343f987c60fe294bc3010da949c62f79270a333076c17e9198a52b019c21052758c3649d2949c61b0da149f60c3928a8a13142493e525b80d6496a261c4c30ac520861f6806b0a16107a408c6670b72208441d8810a52315e426d441d87da018420e464184a617842338640a4d717ac266926a8f2721343c98362a51f183431285bf0da54a361cc82e28eab1e7c3aa46058c0a121c20a528b806e0212944c6890da54a1e1f6860f088210728eac1db233113860ed91d489bb13742a484e088170fac205528581961d0c3de528386ee0a2a940c6250b7e1b4241cc3b506120d9c1eb475190721d42240c3eb00821202320c6270c81496e30783ed087a496a93fc5c90b960092240c481081149f62818562a4f7)) (q (ReplayFast.packedGroup 6 0x336c10b8c14a86f50dc112821919b550de674820d1a1d50ce0cf81a118a650cc01281d919da09341b5837d04d2223aa19c36b06fa09a46bc8d132866083467654338b8207c26bcc19f0342076c01285c11af2314ca1981f119d950ce12688929af3153c2b083eb090650cc12789051af250d633b8225189d35e623383eb0cf235e2a19c5c12866094c449543383e2311247cc19f034223e447b8024a863093c62247fb8af60e6c3fd4845839e2112a17c2d103dd50b6378862f0ac550ae0ee81db051550a60e68950a84f052c0a78024a84b129c28d84d8a84715a423654218c9e191c2eb541f8d521abc2eb541d8b0a506e9e89419a3b61682a0bc2a500ea03e29d4c23b018a4ea2a09c3bd0b3205440db540f8b8e16ec35d53ff877a04fc0d953fb8b3205040da53cd8e5a1fba9dcc599028206da9d4c29b076219948a453a7877a05340d953a38ca6120a9c1c1c5018606ac9c0c75b0b491d2e3a5880ca6cb0a9403c80f8a6ab1cc40d5505d92e221160e28a688c5b18b423044bf893a12fa37ec571108a1bf212dc3890532096a818ce3320ba087c81842938ad24e02147c29306e20a3a8f6c56923d9462e2b4938d23d9096e11d825a937f16349e64999828a065a3c8c71326ca0cbc9d4427d84fa4ee45354785a25e1c4a13eca6b0f224e0c3c2827d070a0e5c1c98999062a0d0c56e8aa70d3e12545408ab715a6078c156918b0df92666535879113324e0a4d9d099268640da13ed38304fa0d143c88a6b133321343c2427d8f2229ac9c1878503361c7c9af933507662a5456a866513322a045538ab704760a6c13e4999933226cc4df823b052e09f61c6827c97eb15dc9fd4bcf876e0a323c2d40f0f0a0d9c1b2839315ba4e9c55b834315b6161c9d1883d226e0ecc9ff4785a81e2a049678bf5011a0f7418a8345073e0edc3c28bcf172a2ecc2c9939c8f0b1e145534bf5a59e2fd41938ab697eb4b3c5fa83b707a62adc96786c5152a0a5c0fc909b20ca4d3e30d820497eb4b3c1eb917d062a2a9c1c6878517ea2f3c34f8593055a078c9aa82c08f0b2adca09838d07560ab43c281e305811e169a78784a82b15ac8c654138d3e2b72a07ca81072e4b3c0cd871b011a4d7c1ee8345073e2a9c54a8ab7071a164ca07541184760a6c40a53ff8e261afc36193fea81f08ec3ce540d806e021aa05c3970e3a4cd2a04c3972335501e1cb871d07b94fd62c983b30d964fd2a02c393068a0f6aa01c065040550069f28842a7ff2b640a3830ca28b0ecc8a2534fa26e4d3a161c38d03c60ccc16147818be607c2140c2810f0212329fec3b722f94fee38e919a8f3b1b14156879d0e251a3e34784b2a7f30e4c9af5383a70629aa7cac1071f294fde37393650e254fd609a8717227206b28dac0bb23694fce2f981eea7074e0c4f6518ba3160b029a5c57326954fc61b082c0a7df1c6c04653ed868a02329a7c585269d1bf631d85710df94fae2b891eca7d30d6c160446d88b211b29f3d36f0f454f963f284bea7c707f492053e18ca219242eb53df874e4ec62c593b0a7bb1b0c9edc3a70e254f6619592028f231e4453552cf876a4b3a9ebc7f109d94f5640093d3a26e4f462c293508fc3127436184bf0fc21c4a9e7c58d226e4f361d993b0a7970ac416f538f873a4e3a3a4c7490df14f2641e9137278f164c9a853498ade1b9c9a486f8a78b454c37d53c388b211a29e0c1f705e14efe3c7875ea71f15dc9c753bd8bea10229ddc06505211e463c893b9958a070c4b953b78956040a9dac21120d520de3d58836a71f1c649c753b3907e1be29d8c6c30e254ebe41e918ca75b164406381aca757098c9d0c5f303e54e7e1ca935ea72f129c28747918b260ecc3c88395272e4cd41ee808d076e0c541a2939f156d4e5e38d93a10f224e5c1a18345156e4e9c56e5397a72e2b729d4c6a30dcd4e5e9cb839507ae0ed455b93a78b264d44427883f15b64e8e2b5918d154d4e5e1ca83d7076a2adc56e839507ae0dbc2c983b326a21b144278851107e1e3c39593a3272e2b6c2b58ad702320b7c34b86f906aa0c9c9d2c1f905e14e8e34e83270dcd4e862c983b30f220e5438f9335156e21341ee8315068a0edc9cfcaa7152a4e7615686c503f20bc43c7885126a12f3636186c517994e6e2ca85210b654e6636286e6a72f4ad454a539588b212329c9c11905bd4e4603280248f231e444f6538f8caa466a9c6c84727031f742ce51fd8d8a4d9c9a8479182be07049c091fd0f222b6a9c5c329270b1b149a8869d26cd1e4638f83dd26be0ed4426859307662a5455b812f27161e443b19384a71707e418a86c505ed4e2656e93878ade46329c2c1ad018e2b529c1c1bd12e5452e8a5848ca7030e548fe47838b2e453a13ec2ad03f21e0c3be827ca6ff0ecc389937da27206aa9bdc61908314de62c784590fb54dde31a846ca6eb47e435d53738cca1c529b8c84f26df20fc8c647db8e2a1f6c246536d85c60ddc132536b8ade1a7437c5369a3021be29b3c6e726cb1cac42847c78f8e21529b1c79910a94d863f284bca6bf0edc1ee535d876e0a429adc41109dd4d569aa8784a6b31b2c38953578d8a04cc1795355a26e4d429a9c58f26a30eb49a7c6c50e254d2e2ca934aa69b15cc2d9534b8a3216ca3efc61104091e063c087dea6931cac42147f18fe221529a3c6190839) (q (ReplayFast.packedGroup 6 0x2946a4c1d903b650da48cc0050ce61ecc02a80a5000a24648c787b31b4a02941be8373052231c413a87b31b4a313c02a80a506fa0dac6bc8605040e31c46c087b7090e00e41318ce9049a2d5248ccda51ad20df40cf83730a9e15740d08d0f051a09cca1b82150be600e40f98d53004a0f7c1678da909be321c25d8918922f00e448b4d45995a088465c4c3b833e06841f5803b0049248695c851091bf051c0ca40db8cf630ea02ac0a511be1ecc616805506fa35141b9892101b60a4410b86051a1d248621b8d9080ab237c3d98d4506fa0dcc6c0892100a9340e1168d5280ab237c3d98c2d1a8a369462780a51a92076c6818d69084e01546bc8c709a070294627800506fa067c1b581a107d617c48e48479004a098c0228d031b22349e2218d269a07321c674824d06d60de46d482e31a05352646f87b3185a029410b8d0e9a8b19cc00248df814a08c446f800481b70df41b981a1033a036c8d882e49a4f132c20248df8cfe30ea02ac08f01c2121c02a473d80a6105a39ac2ff0da502963d98d35189634c446f8d491a56029460e803b1a4e109439e40a5804e08ac1198429043e014c66f8d2319f6010c93a8c7f1a8a02940af8185196a32640748735101102960298027033a02944848c991012058c39a4d499a621ecc69a8d711a9230726b8c8df1a621ecc69a8039087e337c10991af19f5352610f8cfb0c3a4c526a0c1e704c501460298051009e34ac67d91991931237e0cf81a11ae200942e081a1033e34c46b8802507da34ac3d98d35000a240c69384250e7a30742a7855d11be08cc1158c571a46337c98984de98af08cc1158d232602337a46fcd310f6634d400289031a4e06840cf8d71004a0fb469584250e7a307462b8d491a8208cc10f8d2319f649d446f4d718f6634d40ec81db19be084c67d473d833a113c39e4d498d6a1bfc6a44c57833e06842e98f5c920717c422188f988f2102246fc6dd1a891ede0cf81a124fd1ece33e80048e7b09f465a400591be23e40028d27008e00ec66f8c1d1a6208ac1088d3519f60fde2f5844921a9001647c8c4b1a72237c1b5837d04d215842a783f30bc2119c241890304aa337c698804318fe0fcc2a7855d000a07bc2fb8d4109be12ec5704005807230740f580050856109c69a843d1a55001601c8c1d004e0fdc3d987b70e7a1ce462b8005014b03a465a400580fa00140524c57808631fc01c8c1d02da32d2481c54f0ac20fcc24188f9189634e4233836b06fa09a454148f991be0dac1be826911f2314c4818c31007250c462b80e112d133960ce899a98af463c63a499b84fa3332481c8f9120608c46d049038d0236da053c08f01c2029a47cc36b06fa09a446f8903133623e462b825319ca304247ccc5704a600ec47c8cbb19cb03b44b448f98a9e158401d848311f1315e6008039286a31124cdc99b120608c433b8c4e9337240c46f836b06fa09a4672899b18ae08c48c78c7098af08c462b8d69008e31ae1118ce898af03ac2138c569337266c1188d80933703ac2b0854f0c2a46e42118433086e120c6b8918f04a6266c6354d7181d6315c6b24d03857e29ea678c52909b1339633b890298af119c8d04c23903e1ed41fb499b88ce266a481c37d06e6240c490d18f0521242617e92589207240c4848921184531262c3935498473054a1c8231040e184467449219212240ca1c8223044a081c3088c2c92130dac1be82691206308ca1889091af230fc13a8a789213153c2b088df0076120c1b5837d04d2240c6119431007624244908ce4921300ec112820d1212119c6b48b6d1a05308e6788225041a308a481c36b06fa09a42b0819f0a9e06848e48483120635c447c8c569847345c6d28b6d8c22081a481c54f0ac206840cf91c90906237c01c836b06fa09a44818c01042e312410386110462313a481c25312062486233890996a619945b649039846085c68182070c2208c46b448f984a6119c54148df86d60df4134891712120dac1be8269033e0dcc0d089031242237c14681db004a50c444948dfa86206840ce88f911be36cc13a80d118e9237e47c81a1033a036c0cf81a12876076c01283eb11bd50c6a1e943118a52486481890906d60df41348561033e0dcc2a781a109060fac01281db051a35e4a1d88f9287a2484629543d849a094c676543ba87609d41388d16a87715842ab854f0aba317c1398c769af306840ce80da920724241b5837d04d215840cf83730a9e06840ce8d39189634f466f890304aa120c1f5802503b60a3467d88f904f2036c631490986d60df41348561033e153c0d089091a72312c6bc8cdf1206120c1f5802503b633ec10986771a69240e66f8255033e068448184671a4e0fac01281db0b8633ec20484472867084460e4d79989634e42b0819f0a9e06840ec91c9004a120c6938467117924866248c3f188a09c412788f8922f067c0d0943a921350cc1b5837d04d235e40cf81a11212093c1298c4503b2009412981a1033e093c62291c90a9e15842418c4906fa0dcc8c7828b187e2484138863b122d2486624837d06d60dcc2a7828b187e09c433c919b124150ee0f881d90b820092484c36b06fa09a4a1d4905874a0f2a481c19f0342240c482802491bf0674484890511be031c6358467187d50ee0cf81a1111e224c0125439a87208341118c18a873) (ReplayFast.packedGroup 6 0x16142d04c3f8b0e04d427685a70a721cc261dc33b079d30c68f281a8985b0c7c1e74c1d83564ccc07b4c198b1a04c40d44c158e36467a600c5a11657476c389499ba3d2168a3dfc13f077a0c223dec28d052202449c847b787164daa23fc65704d111d632e83e086c713943cb42e987420a6411d83c706c60ba413d42f788ea11fc2b142f585ee0d6c17a4743887646ba39dc29f1e5e3ccc1088de481b7067c0d080da8e7313f436a4737838225f22dbc7b71886037462d4557983a3524616443d8cae02c220ac27311290fde00c921884c325b4083895081b7076401f8024819700248c740a7886601f623c91c480a3001433e80a7195a032c130805500da19f405380cb04c201545958cad00ca01a41be855706e6157402882311b02329463880db00fa266c1488da50a2e36b413a843c81b7360424386731b49014633e80a7195a032c130805500ca01a46958c6300a2121c3398d3c8197032c69a822b19bd032e1188c6a814f19f41fb80db183a30b41308225182901f6315867d06f215746568617165613440288231044636046388ca519d20f9402980e50be6098402a8c4f00320024014808f241e07cc0f882cf05a2091c643869502c603ec94d826f01961d043a1873b0e4a1ef439b80a70b6e472403e84631ad2108c8e240518cfa2cac6db8c991a5634d4028822b0bfe337c20a85f304c21efc02a8c4518961ce4004802900fa315c0b18c7e96572cac11982311a452cae6818d3484c300fc130499b86fa0dcc94d93bb24e9245ea1c8cfb2866337a3d9cc0101be304223ec7b308fa30b23dbc0e301d230fa3d9c7b31a1e084467447b3843e08ac66d447d9832084c60a4441828e064a1fbc7b307ee0df41b9819d122e1edc02d805f0516110464e8d2318ce33fc07381a504e2260a220c7b707ee0de41b9891700be0c2402d80090f660dac1eb8441133606740d28b2b08fa3112595c989063e261a4cdcc5f042a318a130c5f304c207c2490c8af038e235248bc05d0f6f015401a847c8f671ecc658805f07ee32d402a89171a891ece1fb8cb9042a32d2220cc95042a32621fbc5570aba06741fb818d030231bc22081db24ea30ec288867d0f6e209c3d9827d19891ede0ed818d033e06840ce80810f6e00941048343198a217444581c3115d23e60ce884511f111f623e922088830fdc0c0818d0aae15744cd8c310bce11044908822933731bc8c78c6f07ee30c459580810342266c02a4b2b8bce06042ab855d031a143c1be837306f24ae4189866f0516328c5958d0a986331bc1fb818d1862245c02a4c319862339a637c3f7030206340ce807f00b6017c0308c6f1aa636cc13e4c6f8aae1574287837d06e60de40ce85e70cde4ae414a831319462cac6588d1d18be341c68b8487258d2cae6be85570ac2153c2ae819d18de36e46678c7705de139c0d28b2a98df06746378c8b84f2121c9148b1098eb00d4041491784c2245a1fbc3f7001200d402a4c53a44a2542618cd910426342a4cdd2210cae02ba21ec4e717350fde0458083089e114402f8d0b1b2208646984005800a0fdc6d0844d1b290fde00283f71862113c6ca43f7846234e2002c005001210f46b68ce507ee344c4cd8c7500ce016c6c28c310852368462991b093370fdc6898ce5087a35b4002800906fa0dac1b983790176266c654805d00d630c46c284291b423654984926b24ce322c6da8c5319da09ac17182bf1a720a2c13894311699314e984837d06d609a4968499b887a35b44cd819d25be33324cdd31318a6037c66643f799ca10f46b6800500da017c6c28c31085236841fb8d94887b06744cd8d57186210ac2138da11b0a365421e8005003200248d08d1323630844676443d8bda10f26abc00500be01846898d85084a36846ca84531a7208546ab4005a3620012693c5f51a4d46c68d88da1033a4c4c6b69315006a30c4215899aa62b46c46d093151b0a0fb40cf81a12342009468981d9042633b298ad1b11b42067498a899aa62701049895315885210946188d6d006a4c4e23d9220a4ff0df41b581a1016202d401f8264a393109c20a51b1a36230c48e08d85033a01549848d6d084e266a8d8c005235f00d404351a1833e06840ed806d0049435616784daa0bb14ac29084189ae3164c0d548f9833a35c40ce88f89ebb44f41e54db79a6a10a46954db3814a0184045818d0f6536a6455886b039a2342302c06d0c091de63bc87a69af332d41188cc89ae3259c0e3897c9aa732d46648219196132b66568cfb0462343a656c217043e34d2606c593278e44e48f84b5388ce2d4a06dc05500120df41b58c0d180a01946a980db04d232b460e40db81b6354e02a8c0d180a307461680651a93086460c4cada5ca50e2606c055195a01a46068c45033a4b7c6084cad817630741be837318320a2c138896b188b311402a8cad189603a406f8c1d00b6318a656c0ef01da039c600805b187d311602a8cb5188603840758c5b00b6304248cc67f07b923e682e89cc8f6735946c884251af902962f8803b088e23e202ac7b3014a352402a8d53007224640528225188a32b41b5837d00aa00e413180a501da0294002836b06e625a433f82a307ba25c26a9c7b300aa02940cf81a1004a1704041885d055222bc3db836b06e645f496781f3041250da48cc0551aa630ec48c4d538f66)))) (q (q (ReplayFast.packedGroup 6 0x1b1c712473b9b02369439d4d698cfe099a48ec93d07320674a1a833f0b321b542a8891d07ba0d146b4923b253a4b2e96891839b020a7c8c18a3ea47701ac34086790c3d10f621e8262927b06dc031914083630e640d8893d036648ec6a28262927b2a7c0d8942f067e0d1449e829f2595525e89b8c56a5973f4470a82111f8124f61cc808318ea003413181590b324b2a0d8c93d033a50bc19f891d07320f741a281e7059e020c9689497070648740d881030aa206da0d8c399285e0f741a281e701064b440d88679053e52667e88f1b04f23faa968ca2b00ea384c70a82190d02387a0d8c1b1127a06741cc83dd25a2525e65b8cb304e619e4668493da85e0cfc1cc834506ee0acc1628263127a48ee91d81b2927b05642cc92da923b24746c0893ca8bb0ec4a2e4f499e7230841178c2e9e73307c69282331a6d35260fb8205269e500c3088f39170e0c9c3628d491e913ce614f8d491e71525635a82dc9e73379479c82331e79524e1bb8262a85f51b497353a78e424062973d42f07320f5c5c88947053e32dc7ef8cb529220ac41c192e7061a186c1038065274e3c6c0608b36a5cf3f7ca4882b100d2081c3088fe7045208cc7e08e1503ce4b9ca2c549183ee081469c861104663f9aa17c39907ae50bc5c8548f806a0212a17c39907ae251c14f8d81196e3f7c65a8fd11792086c15883091c2a0174a2c813b285d523630d8065040d522e03a83251c2d522602d923aa90f12cc2b1543d8b1a0ecc62b813528795216a42822704363efaa42ce13041e3842a41d483043a086c70f54839fae08cc709548187624ec294ec1b300b64a72a2cc39900ba5164041545d8cca163ca2e91470e2d51660f39458a8ff01740ac547d8f1e0bd2a3dc03504c551e68ac93910342014462280250c6a02b493f542f87320e0ca178115243951be11e828b231202ec32f946f1ae151de1938f38a8eb0a4414586171b73017c104466999ce19a43358db919bd51ce101940300d206ca6dcc6ef1b7151c600980b0a8df44e48a2546d8786516aa35c2ab05c551a692c9286a8cf0efc8aa4ce78ca2339aa2ec66528b951960a8830ca8c704bc17954618b2647c2a2fd34f234a080c0348512a8bb0314141545b85525112a2cc03705b5515e1c586f8a8ab1c847fe54538db23362a28c23d07361954385944f85a20992388c6bf194919165458ccd15d9190e154944b06820ce41d383cf0f4244dc56086c50e26163c57645b58c8a16d4321427784ee1c42a26c3410881096e3bc825aa8970ce47ef544983ee02ec13d4bfd97fa1e8489d8d3087c3194c1f054478cae09929b9c58f26e551163908ff0a887016c0318190a88306140db543f8822428a683c3a51a61043668388568213498c2894003821a000c084543da27206a299dcc5f267606a2a1dc5490ab2120aa1cc1df1ed946d68a291b51ae150de65b8cb522b108d63118234a86b1bc412083829adb164c6b64c4b9896341aa19c05b010d50c60608a9ea85f0e641c182db03ce48728b4d1690ec150a69f884110a8613c29f8c41109154eee06b8f1aa6ff1e2c3bd81f9063e4dfa9d4c19903260174043423780f2188c11b427786c209dc17853a3875e06aa9c8c19f056645528f2c0cf23c94d260f3811505c14d1634e93489a1f4fac9a28d0e9e733ce4a019064a707030c5f4537fa74a4d661b0827aa62b079c91152df8d2e1be296dd141012234f2968c3832597450404a8d3ca58f1ad416f511d99ce447295eca751a622bb293ac33b064628fa933d13d0799494e89e81aa9a1f15c431d8d0ea453509c0db521983f20c7c83251f386ee0da41be8db4a3cb03340125163836e458c0ac4695856a1a528e4c2dd05be470e02181f08eb31d643d451b196ca0c8450e51a18ae22b9288ec23d0732462414892ed04ca076c048806524fe079c96d91550b923db615980249b730e648aa9179056a175a397c72f0f5136de1468d85052136d68bc92cb070536ce1d283a1165936b601f92449b4b2f640628b869b4320fc3db4d9580ca49d26c2c0650411205615388149b0307e414f8fd09afb0ad41c14d6d818206aa6b4c1d905a207a47b64ce999d20b8a691c3991a45355e78d8d499a922e740618b169aa707a41334d49818203145a24d45847e035269ec1b72282018c06a4d399c2a3f4469ac05f040534c60618591035534ae1fe852909b9348e1328d1d858a0e0a68bc2a10d59344e06280f69a1f028c2364d0b84824bf2683c7ab079520561c593eb102a21241ae87ab0799340e1de838299ff04a40c94cfb826a16340d44ced847a44c2674c37704d5339e1cc81e919cb08f41324cdf8cd219ac2eb4cdb875e47ca667c58327051cde0de8736999b163c9d44cb1839e50a2654c57d274532962c9937e855f075c157445b87ce116a62fc59318bd315e1d68c568e8701843a148f98b3623e2651c5f7285d327601992bc993314048e14c9587da494a404c0571011321e1dc883a98ff447436e86e1219d1eb60ce87ac98ef011c9684bf5872e2fd2413c06d104d07d602381f498df0ecc89d913718dd31c61dc93b898df164c62f81a90d7e04a42884c6b8ad2168a633d3f104ad318e2cb85270b6512068e2848104c5317e1d9871298af162c9ac4c4f8b160e9c36187851875312e2c9913b226e06a417587128a071864281841e9887) (ReplayFast.packedGroup 6 0x50bc0188b03288a29241538c0d166d282e5058ac1068a00c4a598a7513ee2cb609780751f3651a470a4a1d816a48fc75e4a0ba986531c50e8b2d166e282c1909454943b530ca638031158228748d88fdf24eb0a9c56751b1a4ea2b3a50ec3ab16d646c450e838b29930f2c89e9460a98f1914a62c3932435530ea17917d0c8a0edca1754c196d628746278b769ec3030c7b054bf8a7213b2a5ec24b0ded52ee2f685e905c152e65b58b6516e60e2c1d3858f079644bc9a84a4994920a9c50e54b785520a945b554b58cbe02ec14754b3854a2c0aa58c51b094e0ff61fe91a8a7c70a945bc414d829a4f8aa57c069051d52b60618ca4a95707740ed828ca95307f49f18063051d529e84b903704aa3b8a9bed1450766164c9be542b81a650aaa52c2db28e207c2581ca1d160630345b254a3850e4902a50c4a70a3615e41fe84d6829305340a48024a93f185c034828aa93b0eac6984d7d8dde35f230bc2910516185c10451c78af2471aa4dc00901a952461cd803107c248fc765548d80622a2a91fd23f1515522e63a8035002602ba12dc25b28e5520e34491870d691fc63f884e8a8f312bc2b1546585620ef4a3254778d2e1b9a8d8d1b116d551ce1c483cc82eb1d7c3ab8174a65351c499482daa677164c1d9913b226e4ceaa38c2db0bee0b7aa37c3b1018a19942c784590501340e1588d02a3930b742f991c8a8db0e449b5545990aa1c5aa27c0c1194950de1d98d30a86b15f4329870aa77721543b18c188c8b2a7c0188644a76b0e9c1e652e780c6054a3c5c33d00ea05e213bc3a9226e1e2c13b8792a59708ec12b52c380b6020a907c5990375460e8a983cca23b16640a881baa05318643694fe18d8e127409a84ec9c53186c3694d4183ee09ea65cc3b922f930c60fc9476972308a4835491da91a0c323b3ce3d1c5208a472046af8a8e136231fc55b0a9a13622f1d4831c2e3f4c10f8ff48b6b031407a43258b1a30c20d8d41315ed00c60189435064a24740d886ed0b6a18d402892c28b6b00c411e9435064a24740d892cb07760d3a018c1b10caa00c20e8cc75006a51c2018c91d270650d4192831503620e645c880310e163fb42bd83cf0f4a1d5c57989f700ea3f9470a81790a6a112c25d8fe0806324749c183251fd206c43798399048e0af416986a90d5e0b447ba8fc10062178c0e88767103a3fa47e085e304ca090413382470b6a18fc231862724563fac0088035241e38541088fd0972324745674947928e40f49da8e50928f460c10f822b20511f6e9438c7500be0c4a334c58f0fb50c960d886ed17220c9433489471a824564a1b8cb9045a30426a0cb91064a19a44a3891d289e2924a458bc8928f08f46a0894580b6017c1454669864a2e4448e81b10dda190c4a3894525ce24743218945128e06c45c886ed064a4eec8b88655223a4bb493f8668a77724749dd81b0864b2e441b783bf077650d4192944fa4ea0aa47ef4325923a29245e48325166d50d648e942f8c862b3a9ddcbc90d520c9c3628fdf1ff61b4c306861b1fea08647e952e7856251e40a1c14327c52e4648e93831722512c97342c986ee0b241324b91923a4e0c7ef8b911b030ce419e8a48972324749c18fdf1b020ef43218b91166e03049dd4d819b02190c93a4d81a7062e445e494911b014e0e154829f17214b2e37683991a4609942a782d10e150b1672c90730422411212fc399058a097a8c1ce2b042638ea48ec91d182a06c248ec91d03620dc41e9865507324556a2787049f470e640f3947a947f0c9c19e8a3e9b4b16640a781ba923b4fbc0d8d46d036224741db83bf166e0eec5e486c527063292192c075025e0c947ce94591c2d355e1168231042e41da6a4c6651e5128ae3618ca4923b24740d883b5077235241a28a2b053e3694a018d569b4b06c41da83b91a920d145158da5230528ae5158b869b4b35241a281b107720ed41e983711a82016c6d28d8114572c5c6068a2a9b4b2e1c596829f01823d126a4c1b1076a36941dc8d351a9136960d883b5158202341938fd31fbe08643408ff4836351b40d88ace9af33a241128e38836350bc6d2833f068a3e8c0d8823d1af2185c10086112472350405d92cb00ea30448aa52cba596282a6bcc399036236941ee833f1f46076c11e82091b6e006402f86690cea35e4608542f83623e8c6d2819d067e0d1411e942f040218446a0915500ea27da8aace151826387c8aa8225058a38426a0c39918ea3502a17c4d11b0a06ca968c6c317b94b2e1d98d710ec621549e38ac0a53b0ecca37523b9c8e396410c8e889a8335040414fa3836246241cc8f998cf20f726d2d2b5036134e61588308836351b4a1781b11a722e4414f94449a7307dc1a2833f1a6a080ca01806928e6369414f8d391e36030403a8a0a9ad301dc0bb41b183622476a368ace8e770a7c0fc8e3a84bf097c1c141b1a85e06c439d839907ba0cfc1a2891d1ad22e1c5158b17025e3e6c7cc82190d023e8a6b4c29f2306016c78d80c11b022cb248ec3dd00ba4b2a39dc39907ba0cfc1a2891d0e7635a463a91831b4b2e1c5158b1700ea04bc703473b87320d1419f83dd03ce1cea48ec3dd24b21cee04192ca836350bc19f8345036224f42cc86d51b4a1cec162891c9b4b4a748c18b8714562e8403a81331c0d1cee02e80630e762e1c5158ba100ea)) (q (ReplayFast.packedGroup 6 0x4126030902f8072021a398c5870e6206a2816c0a314d938fe1d292529a3b00e4a1942cb85963472718c191059e065a3b3ce31205a38fc109822b0ecd40b67188233043a1d9a71fce2d043e40aa718ce311c7e083c11387669c7f41dc1088e609c634124817821b1c6138be83e8e2f042608ac71f4e2f9c5e087c816507da0aa39e4108907ca0d7166c658870912e133a61cc8041008a33a257fd56115fd38eeab9906520d608cc71d5573aae6394410e8e48aae7087c10d9094883f107cab8c5c709651bd634e86f4aadf0acc0878102aadb17b495c556b80c6019469c5569908a25c40e38966aaa7083c7e0554b8ad615a45a04b51aaa62d427b6d1791eda0e0a7ecc27504e23f6257fcaff16160a6c4c44b51aa962d4415289a6a10309d41389080aaa70aa4aa950ad84f242b2ab3c5c70b761ad2a4ac1d903be52528c1c38b2306515aab2c6230dd5558eab282a92ac555964c1829d1311558e14f8b0aa92b17542e19494a2d71edc1c5916aaac3558457e82a11301558614c82a71305557e77282552075557657f82a513112c9e1d78c48960b0c9c59346ad87461ab4a398b04aab70ea49d24bf78ad615a42b38bf6aab3166c9169559038207344c4555992a6071c4ad53558b0e0e949aa555785be1a24963d471258d3e0e7d88e4f02c63e0aaaac7dd0b49554e14e82a313255546191895893430e241c589a0aa9f0a841538a0eaa9b160427446fd8c760e4437e554b853e0a5c4cb51b5a26e44ec11e83bb2369552600a80090249551e2c68135035955161d3880f2761550e2e985c10d7553260df94c8a97f52fc8c655418d2e1c1aa9fc38305f20a2aa31c3ab28c505de194817697ff17dc35b4bbf977e2ffc5e04bbf8d3e2efaa98d53125cd54f675d8e1501ba3c6aa9dc0352445526e005949aaa7306040db553780160024069553583e600542df82ba96072c0ca3f55338072020aa98c01b002a0342a97cedb1b9e087c77352bd87564af2a8ac58f018a5452a96c57b233554ae05d93fe84ef09dc9d75529959e070c53a5147901e315a13fd14704fd549e1a1808ca73b0c641d8939ca45316649145525843e41caa91c0c1183935b61d88d6caa43166492f428387760a0a99ed34327e649340fa933d14bd2efe34e8bbeaa3f3f3ca8ed34327e61c12a8dc27920e515061c586fa84ef0e3c89b82770a824d42902c619240912fe08384beaa2f545ca3054638ebe1e3ca3155178ebe1e3ca8b551984760e3439455178d8a518e156831b28c5545633293948a2b171c28a53bb87664eec9d84475873a11d2a15c01d002e50aaa89c39d0705544600e801701a1543e36386e6aa1b006c00a80d4aa1714dc9b7550986360bca5ffc6a317fd541e1ce95058cba1e948b855038caa1e9438254c987665322a80c2ad058145de1d39176a9ff10ec04254fda7721b52a7dcff11e5a039471354f98036003405854f7803602c2a7ad13b226e46d2a79c38729c909de1568276a9e30a847f854ef820e2bcaa76c1071efd53ae01a80b0a9d30ee4a73c39507b909de3628276a9cb0e9ca6854e38f42538689b93b0a7831b149e054df87d60fbc5bc8ca8a9bb113c24c54db86d235c29e0c3ad063a0ab40cd859318be32943ce8851017608e43c793c10515536634c86a10b71535e30785d6a6430d9c186511d877a4472956c03d255a4c82a6ac689281e1b4aa69c3b91829534619783caa99f04fc41c54cd875a1b2c91a8c56923b4ffc09f891d0f7d532e0fe828aa98f08f48ba94c384ca00fca60c5ed03e50a0e89d913726760ddc8da427f85060d7413f54b9a3024ec2a5bc5ed04cd52ce3c382c0a92318446c2548d87420f2a8dac3b3236933ee1d58cfaa8d316ec35b53e3a6e24f1a9dfd22304c54b6602392d8a57b04d42c682f3277e06a291fc5e90d6d2dce5b98ba706562f225b9c319063e2eba581c00d002a020a3d2c26904ca191601f92f88c87007400780b0836300fc01e82da806319143d286430062522c5818315296e2b3c1d383cf0f4244ec89b93b103624af2581c64329861914a458031296e2c0a50ec0b51d951e96a4694b30c860e6c01887a5286a48fca5b8eba8f4b5234a618a1d292246c4a59864300621a5c37f82d127c62dcc1e78ebb1fd23f043d282550e5651a250ed48d298646c4321839b00622874a1a8acf16e63f7aa48d4b32922190aa59d48d298646c401880b50c860e6ca1a869727c62dcc1a794c3291a46c47ef52d18d8a4b42a46c6430c8a522e1db8c14a8ef0e2412c4b73854e2d945b986c528d2163c415913727b551a65b2942f8d8a51da9f1cbe917924d4c362936681b30e84362858f01b149d6004811ea3930e6c8e4870a9ae30a441468065243d2ff636a90da96f3007c00880ae9697164c1d981a8965b0e6c358857b0e1529261d98d708c87190c57d4a0b8806046c8d446438c862cb439092751fe1190e5968a0b00622dac3218a49282652dca604a49965a00c4524831529712cb65968a49068a00c44fb80751c2a022ca458ebb092648fa596c2a52919297e2bc84830ab2137a524d4c7291a2924a638ace9417282c5968bf30c86297c5a5803116f20a9c1c483a506762ff41e34d81a94a00e416d4b2da266282c5a5803117be531c1a28a5f27c62cb2581cd811fbd282e0188a0b296e5112524c2a72889282e8998ac11416) (q (ReplayFast.packedGroup 6 0xe042fc920518ee011c6ce44fd8dde359c2dc84fd1aed16e637086dd1a9a589c6b9441b8dba30da025c41b08560764025953d0846412460d8219183d012e20d842b084617dc2f985bb0bba0f8c17292f1009601ac0368061181e306c6158c33186e301c3009625186a189c13c85b92c5e30e22dcc1d30d0a0bbc2dc876f03f5106eb1d841b185e108c824563b83b217b4a6b441b8846364c20d963b23aa58fe688963d842e34dab1dd62f06ea0decb1cd263062558de33c8d8eac6b5234665553d8de21bbc1f6953cac670db41ba96318b620f5c36c52938dde4a4a091c043024558be37784fca0531bbc814562d884a327227ec61909fa1b42b15c6dd1d1958a66c5930f8dba3632023c04706fe0db498756278dde1bb41688bfeac4b1bc41bf83750c2a4cac145866ca61f4c644818268814f17e4053930f18a1029e1bf836d013a029c13456238d02363ab10c6811879535e37886ef07da535a07ec0fd02fe0562620c6e31b3500a6014802b1881587e37686dd2c0a356c26595669ac310a42158d60ac3b364c2148c2aac371b0c5c256199af6109c61e493b8d8624eab0bcc2b1afe109c6b356158a1e1b52b09d5692a5225f2b08d55913ee29d40df8aceac1f13fc99b55fbabf63542b06cd7f084a359ab05c81304d15826a468cb2ac0f353c02c8d00ac0b1b846a856038dde1b42b00c5bb0da157f637886ef03b20fac2fc85d69b0f361c33f8d8eabf71b846ce55f99ade19fc6bd55e19b0635ac2138c2ea5570e5caf04ed9892a19e433b80b51db23c32770c05f010d3b66afc8495016a19e46f08ed9092a02d4afd8679092a02d410c8ee09db3125c9558495016a57ec33986792bfe57f476c80b51502093c78855fd9e021094afe8f0a9da7093c76955ff80be40baafed5fd00763beaafec05f010a149c2038efaabf719e477755f9892a02d433c8eef0462125433c8677016a3c32afbc5ad09f157d62fa913ea8b3164c1d891cd0cca1d8ca2c55db874e15acaed55f38ace310aaf8c0c326a952360db827ca42b0c8ca464c238b2e0ee40db464585a2191240fd1011d02109c87743fb87f6207a320c05b010918263049214805f119c0178c230c8157be7e18fd30422385a3c2c3a70b161e149da55ed8af2120aaf5c595272d57a6aa4940cab6b56d48d743fb8f6a0feaaf3c57909ad49d600a9274abcb0e5c3825229877248a2af1c12f07561cc2af0c71d0e0d44fe2b98519227d576e1c58c431802200c406883f0f56515c36f83caaba30ac41a09392ab9b20bca2b55a3872a4b3aacdd5a32b36194caed8971074e159c4bc95a32b3614e429b8565165a25b41c3832f12ee124c4b995d32ad241acae688510fda1cacae886e70d2e1c2c1b293b912f6104427455df879657768f485a4abb7566cad195d9872e1c6c1f055d7862e0f22aeac60f083157369e893b12b99574e2d291e929c9574636186c52b99573ea09896eab9b25bca09897aab97476c2d252fd865e5512325c64b25f953461c394d0ab9316042d05401a70e1a94a0055c7876606b2277c6c309dd42861d88c00a13b4284215842921394c8e10282030b764c8aadbc1ed03de00242dd8208a99f0d0ca674fe18b1a3f82aa3c1bf2b6d4dce1d59546a34315ac8d050ad87624dca631c57318c51dfe1be80510c6a0dac13442e98efe0ba23ded4ab0f79319e1c68c668fc3162c3f0479d875a1e7261fc6c7187d1e461d38790a1030eb45bf4f5b911607044374f3ba83a280279ad0811e6a3d6c1398f3aa10342048569068ab8b0e4437c55c38036047aae0c56b11b524862cd8920ab7f315c533557daafa22aaadec13b020556ee368830ea5d3043c97449219242222aadcc8c90d3a236a593c0c1164d56de1d28c18a74703049d155b580260024057553d8c3a175a865d53d2aea378c0758e96a14b01042044e5d9cb6109472e50a1a142109c85250c7a18e109c8654ce999d2101aacad55d1cd339a4aca8e789ca301ac0da4e4d9ca2392c2128e4cab0f561c26f55b387361c2aad8c58527b556be2c283a723d556b62d291e9079d03fe07f811eab2f0764acb53158732099498a8268ab570a74aa255a9843e33f279cc3a723b938ee71d8f38ab4f02541c155a5a7a22b0aad1c56b12fd56862b58adcab3f0ddc1588db6ab3b50744c3558b8b36562aacdc56912e93f9e70a8fe7043e3f42681c19d1a053d2632a8b2c9c773d2411682311aa90ad615a8e3aa6930e640f3934905920b6aaccc3f10ba617243698516aabb5574873842721f1565e0ee8264ab2b1094738555d885210ac86e4981aaba0aa44c053b587164ed2974c4af25d1564eac98a7f054229e2ac9c2a705362a4aac8c5e90bda0b725f7c56b0ace2fbaac7d1970df156362b4856715c133a60238ce8ab1748c4ac5859b2462259aac5c73712a156263628abe85930e6416454878ad2507271ed41d12dd355e1cd941f0e1530062c28c00856b355c15a8219045e38f215acd571c82085473042b385660dec15a9486ab0f471417052e985664ba2ac2c56b0ad22b9a4c0c98105465572ac1c56b0ad22752ac0cc7709b20b6426b557f958a073c4b9557d838e221aabdc56b0ace2bd27fbcfc304aa3fda9b6c39926d955e62f88404aaef0dbc1b282e2960b0ce4582557581ca03846e45573a4fe0152929c0550ac541f61c4838b1519) (ReplayFast.packedGroup 6 0xcc6d185f32a7a34dc6888217082f014c6174059a4c65892019c1d900b254f42f99263087600ca02cc05719fa087c0298c1e80af08641188c1b00a710ec8244033986608c469d402980b200a401980530dc63542029c0330052016402b8052824712143cd405780b258ca029c6e31abd012e3ea95148067012c02c8032805301640258029006716e46c94029805217742ed95f8805300a402c8123263a17dc2ff805900a6000c37786ed083635746a68c8300661ad425a83f90f5e480423f8c992526327c2718057082d11fe2ff840f00060dd41bd96071a02105c10f84e318421b5417583088837000c2aa837504660874117841b1836113c175960888374c742fb80030de21bbc37681d9083630e46058c990c361ad49498c0f0bae146c28e816510f9106e001855506ea113c17582efa91a32da091cd5b045e350a02cc0530096589c02c8dab1b7a0fdc68d82191a8501660918053009601646d782ef187208c46a342ef800615541ba844f05d6523466a40598246012c00183f705de344402c8c890316448cb1e8c2e80b301646b542ef87ee0bbc67e82312256306a1fbc6ef0c361cd2177c00305de0864694962d1902062c891821f183d0bbe2aa83750f5e480430484e3043e086436a8c1f196e0c04227948c80b332743d7876924020fdc2fd861b0c2634446d380590c12485c27182ef0da90fde37786d10da6138c17f86091a21048e029804b02463672177c2e70cca07ea091cd930c7e4a9c68682191a65014e025840f08fe048c1778d9300a61152177c12308fe012cb13844f05de106c61742ef88fe048c1fb9627092e012c17785e5015217640c586bf081e000c2aa855b09a2145c65388090f761ec4962927289a302a42dd84d12c7d0bbe23f812307ee589c24b86070096000c2a6855b09be0bbc6d58c89193a1ebc90088090e7a329c27181850a5d0bbeb1385e4824711fc025873f05de589c025876f05d6048c36e8c370bcb08c43a7412380961dbc0c282eb2c4e181c1f280030a9a156c6d58c2f0bca1a145c287af0246274426f80a90b7617cc2688da31a22074c39186271b4e19e405349d1949a01d44e84123896a12ec0918c88970b17940018c9d24e6322425a81228edf000c2aa8375291a332c2aa837500065234b138cd28e9f1b746a1473f88fe012c6c980530c7f30ac1188d3288ff012c23f96051b2500a66cd85f7005111fe23f804b2c6636c22dcc0030aaa0dd471d844f05d658d223fc04b0dc2349471d8219089e57fc68043f780960bbe2dc8d6a80a70f7c02942eb8072113c18840a980864c02053cdb10dba36fa029c6dd1b35012e053844d009617b400180a90052359c6cd8053190a4c0c36f8d5080a7181c0298c9d0f5e480436184168153029c226855b0096103c37785550152206469982171a1902a63408dc080531bbc376931d0051029e0258681222e184469082171a95012eb1085ed081e1bc41bf86ef0aaa0dd41bd855b00721144a6086771a3a022c043805d2bfe0a541fb86810c1a145c1898c9305d6352a014c63f0d69000e21180a7000600a48e280a90096588c001402980060bbc984802885df000c0259623014e000c054c6812c3100a62af854d005231dc33e848280530dfc1b6847e80070bbc053804b084657846178d8318ee4b648e29311048e0af423184b52c3a4c642668c51191200a466580e902da02a4001874f0e7d0bbe053804b08460db43b792d926220bbc5c284291afe132c28e8d8b2ba21b549874b858ede0db461584cb0a3a30dcae886d50dba30e2177c04b014e1dbc21191c505de2e1461585b118792e162148d7f0b62363a3b7cd61184e109461242ef8096029c1778cc10852304a177c1e905de182c1ba8555036e029c025842306fe0db40ec865729ce09a41eb8679007e11ec05592db2c2e0a3429984d10b9248a2177c1e90abe15541ba854d18ee0bbc2418dad2282182e918958b12f90bbe1b68375123107a6384906b12f9029e02584230072029c0f494c125b20bbc6c1960d0116017c684818d043a353a177c1e925b200e4a6080a700be108c045860b05de35aa305c4251a6e364c0c6876e83d3108c0f4808a85df341410c8d28808f011c63b41e986ea029c02d855500ba06ec02f801900961bc41bf86ef06f607640f48c6d1a1232843058d830bda175c1458d2d0c1a09c41898d8d05de2e0c4d280c31611182e053804b00be342410e8d4f031a182a0f4c0a700be07a42128c61062a08741b6837b1a1a34140c48b8498c30db41bd860b031a06246a68b85a40e0b7a305c04b084615342ad960d1aa24c441ef90d483d3029c1ba805b0aaa01740dd805f00960dfc1bd855b051607a4639860d0c160c4c28b8c9305d634fc6328cfd1916326a175c37506f60c4c2aa81bb05d6325c10a8c9e85d70bac630821518d10bae6598d011a3e346427382eb04ea2e12659cc8b042a3562649c3750aaa06ec2a6818d068a1a042d99613196631746688c8b192531ce1ba837f051615540dd8c731a6e329c3b7834519960694ab1476f9a2208546aa41e986ea0dfc053805b00be0a2c00c86f10dde07642eb85ed03d234dc8be8b5089fb108c04340a7884640ba025c04b2c7613f46b5963b014e31da27ec04b09fa31dcafe876f0dc21b74b0f9627008e366a3b7c55507da07642a686f10abe))))) (q (q (q (ReplayFast.packedGroup 6 0x2fd431a86ed0ede16a402891608e6b1dbc2d4801f0022125405888e91186236c42e8735117925061a1884c927f46049f549218ade1274083940083af075c46a849512410fc635b83f09243248445e4935844608341128e409243075c46a876f0022007c2d685a901622174474889301463b62474c01900aa45841b6837f10ff000c131487ba05640dc10b8e2c8bb3419410990948b730c8c8fe44e5877206742e0801119a608f41328d2303e512261a192b486c707146b641d783ae320432f858506c61ebc8a243638b0a16e40eb8c810cbe13941b18921282612242e7c7af0e2912261d383ad12690d8e2c285b903ae32042ce865f1002200c89b87d50e2a1c3c1af83a7127e250c4a0845906c61222272c5850b72075c640865f1e7247742d1893f11d20d7c1d68801100624d489b87d50e1e250422c848d09121e5c05d84e5223a250a2dcc5b90726173a1ecc39307b116e632f81d70bb219e42dc8c8123ba0e7c60a94e7149917662dc81d70cbe22bc6408f388b73075c32f85d90b72274443f887a8b73176433c81d70b9e0e5c2dc45cf8cf2173c2e4935f0cd916e62cd85b88bb319cc33b867919261764af294090af6550a680d23729cd17662e085d30d6e004404681f3068634042ec88da9a03172400c8209224e423c1099062992722bc45ac1cf10b921fe43f8569074e324c8ee46e3854a078c76741d78dc619e424981d7116933967378ce51ced1b8e2e785c90dc619cc1f7867910ba2de433681cf273e22ba371c59b0b9e17242498cd1198a19b445a886f077e13f49dc852c8dbf340437191290dbe434a371c6dd0dc6436a680d0d9225a1b848934ce5884a3a221f7c3ef07d657b249dc6c512753356001826499a7000c1bf836d04c9334642e81c5111533160e5885c998305c47b74cbd8ad60e2c9254cb3856252920ebc3eb03ae4012464c5671191329e197869f0d7e5732650c2a328e5327e8f483ca99370e7438286552a5a550a64cc0a31d95325e23a94de992707344374c8ba6de200a644c8010b4932162c1858711d9320e9c6918c87e30fac1f8857909bd32062b488bc98e70ebca914c6d877a04fc97d4c6987da16640a094132b311c161ce86550e0931961d183c6984b04646124c27984e431c7304c618d3e3fb2628c5c10ba61adc35d8c418af61c6c32a9408986f19546724c358e361fea619d1531209304e1d38c1287b30cfc1ec4b8587262e12615c39b05bd309e72e84290856430a612c3eb07e21ac42bd84de864b1b0c1924c1b884e387a609c38729c65392607c2ad063a1b1c95e4c0ba08240cc10b8e348e930e2c3a44c0389ba1adc1f583f10af613625c2c2b1067e0b7a526c8bd11b6224c9f59555108d176634f88a08b7322f446a88db0bb2224c2dc918a8bb31764a74886f11aa27460e688ae83af0fb480681d7084a407a4d4c1290d7e144a43ed4852bdd207e4538c57119d1eee401883f270d1ece1da94e68f63200c2ce47afa3b616723b7c4970c111da619c95aa8bf315dc37683ef07e217e23a7c74f01d203bc774474f9ca603b46ed473f81be038c6ed473d9be203a475345b7a31e16dc3d98c048e6b343c44945f9833a17e2378c0870ecd105e20b90a28d5f1654287463f8756545a304c4fd1169181e1dc93248bff0edc90545fb90ba070c44545f98b2e158a2f2c3bf277117667ad88d489fb004400c84fd0bb117761268f048bb30fac1f685d92aba1a0440f45d98bb21a041f683eb1cd117661f683eb103d16e62c188c28b570efc8a0441b8836125c45a441b883616e42d58421198916e61f68cc1084a075c66545ab8b720fbc1f885ab0b5e158a2dcc4212031075e21185c10b9218920eac1d503ae1ca2268d137215912161df81b68837106c1f585ab0b5e32f465d916088ff0e4c1ee4445874e0f2a21dc5830b022522210c5b119ae16c42d485ad19b2458220dc3eb2009105e85784e71f610bee17d92a2881b017c93e43df894e1abc9cb42eb9f8a3f941118e1c8113165c2d9407d81de039c6f6406da13a393202cc6b12ba1015e26c93bd09b5014e8078fe5045e3fca023c5772555000e0018c7700ae014c023800325b20b446a891c5088e111461582331b25015e1bf836d08f611e41344053808e000c2fc854d0ab6014c05484db2622124c2064053808e35440018053088a011c62080471b25014e001836d0bf231dc1bf807d2c15011e0238002806700cc67e821d1a4900ce10c822f1a0100a60c68088800700a4001803300a6105c6c14053ac76309c228867700da3622019c003005200cc6c180292c4500ce001963b1a6e01bc71d821700ae3442001c03300b2000c0298c350cf230f2001c029184e35fc001855506ea0bac227948d198101660198059005258dc6c4405980b2015c11895a880b300cc1ef843700b208cc6ac43df8066366433c8d9e8067188401983df1c76106c1ef8c1f00ae56a220dc0291a590f7e01480531a5901b601c865f00060dfc2aa83752bfe50cc0438d0918da0a5402e8279172626a40dd80c3161900ce1ef8053006608c461240578aaa156c30e91d500da466417f91b9084210dc288403387be00cc2ed8003005e106c1188c030c8a30dc02b86dd07ee30e220dc6211c750f7e014822f043208c46a78d0907be309a019c0290066361a1efd2a707be58a2019c1d92c76) (ReplayFast.packedGroup 6 0x60404542ef9186022c0c688b505dd230e02f92d2915f08ac45748bd842622ba177c55506ea060417748b590ce5832457c00319c1229e0018caf044a332a450c225041a3442449cb551326030c57e486991c20a5c46e48678aaa156c9538511104d182600188670c1233ba433c24f049a3152304c253188d10360018cfd19c2084460f43f78d020afe6cf800319f20afc61e82231a950afe4338db10c1221a420682bf000633e42a6855b031a352c1068d210c220fdc41484df0a6121a64338db1000633e46cf92e30c2234841068d4a87ef15542ad926d07ee145a433c00319f208946a542bf800633e415f8db10426219a15fc40d191e21a46e0800319f20db41ba854d06f6156c30788291b7e0b8c15f88931af6137c25d8d9f24b61b14b1c8ba491274b8c6cf4869ac5e367a433d2631a4118266af80030c1233e2432c03700ba05ec042440d800633e42068d5f0c1308846a5440d9a96000c67c8223041a30f42068d208b73129c28c84d68b4f345c89e8d6c89fb00441dd823d056245649c881a10efe06c4012956b299510ee1bb836905b510862108f9d1c2e058c7bb442198f637ec0b08e0881b7004406d80548837003492b43ed9fce0fb470f82171fad0fb611882191c25004643286bf09fa16e4008841b11aa0fb42d388c9074e1cc409484210d8a10ec43788a6887716e420d88d50b4e232421d8c850b42200489b8d048b4f219c2d384210a3a1822432c0110836235421d8c850b7221a21f6c6bf07da1b14432892487db13f42dc83ed112622644328928913342b489c91cc9127219448843ed90ce0fb421081470a26147427e8011074e106c46a85b910ca24bcaf98801101a46d43d58ca111f9219620d88d5002216e444544fd90ce169c00883a70836235421d85b9084223ac27e851d11e2159caf98c0110021afc4329137028e23b485688e310de2394445c3872ba521be1a092f690cf004420d88d5087632142dc886710d3572c9ed48678d86233a42ec315050520c619c85d88b4f106c46a8011087632142dc842107da124c43485a3100244dcad886bf1062148c28985a7028e2192418c01108362354ad885b91062217443395f1129121a620d8c8111a9219621d86c511cd2176008841b11aa10ec64293dc906310ec36188f48fc3139c803476f854e51ca21dc42108761f8446a85270edd1f966218801226e4f723f0c43b033a16e400884212bb6236c376857b22c216644678c13184a22822fdc3bd027e0d0497d443b8836235446485b9084231a46218801226e10ec00893dd119d106e2dc841a8bf31b0c3c845b9802216e445a88d48b7300442fd84210ede148429387830bf2233c45395b90b1616e23e7c2b126751d9e3f287ce8e6b1b0c091c58b093a159c2ce8801226e1fa4389870f09d20d7c0914011802222ba36dc69d0ade1f82210c6db11aa1dbc008885d084222bc0e4886e8db7004445786db10ba21bc19d85a5101a1eac2ecc2a9079d174e1d28cce8b930efc8d545c1870e17022d3d13b226e169c4d493da8b830cb41e544e587620fbe33291dc841702ec41841d7876a176200fcf452a3642ea00cc3b72311004600f85c90b82006400885d309ca0fbc0eb888b0da6082c39a83b918e245f449d8c5103e61d9c4328899053e41c40fc88a690cb21a434f886491171394ad1801e83af139400f839503ae172400c83b723124b3c1044767a11a418410690bc8e6b1cd446a8c85003e0e5427292cf07de1d9c40f88a690633f64a4c47678e6a570446a44e59a121d9c00f8395076a0f5ca73873511aa0fbc2c295c110ba230c2d18801227644dca1b90ad1116226433f84e48ecf0fbc39a876711a9207e3d793d08ecf570436d941d114d0fbe00f80110caa576438d95e519360e5491582d10119007e39a88d5003e0fbc36d95d9190221744378893117a161405185a30de3201c3a3941687df007c39a88d507de1b6e662886e87df1cd446a8b790b0a224c46d856b0722168c401883f149a4fac37c8635117a0fbcadc45d9867e4bea1f8c69d2b890fae03a82a5183900b6418802d044208941069076805b17641078b90803f17242e98c9718e2007c3688cd0803f325c63885c90ba6007c3688cda803f325c638893b0b92174c36d80110b8207c439a8019003e00b41f585290c4a1bc21f5cd2921a100b6016852d089e11343b3404da3b6479a016c93b0b92174c36d90d120b2083c841401f802217040f885c90ba6325c63886db127634cc016801f0e6a235421d88c90b3a200489b881e803f007c00c80d5068a1cd42e085d3009a062c294849929160fc2026d059210601340c382111cfd01362e085d307d6300a016c15f00224acc0c2928709fa075c1f683eb223639fc7af90ff21da00b4071804c9a67325c63880110b8207c42e485d30da2334466d893b1f9a3f6c1068fee9a5b4f542d24cdb868604fc1874cd18772172400c8209068604fc6494c978e6a2354668885d1126222c2c38c9711b615ac2d18801227650dc4614c978e6a23542c3948b0e36325c44c8cdb117934a619388a69a4b034c1474d198ad6320a686c18d0302144a684c86f0e6a331446a4d05918642b444c4cd58766333a649d321259d293641f88db0df60e4444949d1a34e1bea017c5e1005d250e1d88665018a19a2474c37f19a91cd63b785ad0e6a)) (q (ReplayFast.packedGroup 6 0x111c1cf80d110c6217c362831d055a54643c693a481a3175405983b50b961b4c22383b7002e00741dc80d101820a7c3628f42888f02cc1db8017003a0ee406888f7121e21841da83b71226172c2ea81d90da61b140f18f312086039c7e644158cca031c9fa43d583c60a5c82240b78cbe007c13a82731e6d02ce007801d016e0f5401984150c12124c0594415816e0db448c440d8e3e0f721eac1d907aa170c2ea80b70dda1adc47d8cf51a86076c1068d1a87ab02dc1b683d707aa0d1419f80b70baa172c36981db03b2103420a8d21041a33e220ac1db03ba076433a867b051a10546798cdd19ee09cc3628912882b076c1068d1f1a2a1b1412788fe881b076c6c3840c87ab02dc0ed81d907aa34dc670821319f90f560ed81d9115e228467540b787aa003c00e801703ba077c1cb838300aa576405b43d58b86175420a83d51ace223c6c183931af61adc00781d9003a24c46bf800f002e24ac0428447089e13726c3c00f002e020a6bdc3d51ace360c1c98d7f111e10542e185d5031a1adc6c3892b1af613726c3c5c30baa1adc00781d9003a24c26bdcd7b07a9360e0ee81df1ad60e0a6bfc00f0042061c08e4d67911e0f5c1c981db0baa0764016923f113a078c0ec83331ae64132498c0af12620954129904092633b5c1278eea87ab10541ea8d67126135de76d8dcf04223b3a6b3c3931ace170c0ed85d503b21adc6054d6783b6076447d82c5049e38e410b903492630f741eac1dd03be0f541c181d903b6245a1eac3d503b60764340802c925724c434f892a9817302c6b3906f0422395249ac935128d105620a885890f7412c84b824d1de11d3e43d8e490422419220ac05122f210543a782a5111d34a66a3888e8e9f34a41ea8ff0882b003c00e80af03b6076420a8d770e9e3ba481f906d01be3cfc6bf8213216535fe0078451286535ee00b92d29aef003c00e80af1aee037c0ed81dd002e076400e867d0ce60a3406a8f2f1e66084c79e4d7783b607647678edb0cfa084c7734415801e007405780ed01ce10540ed81dd002e007433e8673051a035474d82191d4910560768d7703b603b476f81dd051a10547874d778cf23c426b9c69f11ad35ae0078017003a02bc02a465d8cba0e74acb4d6784460834722416f82de37da0adc15b1cbe05bc6fe415b82b605b47c24d619ac2059c0b68f6e9ac337f40b08e0a9abb034c865443d872a003c0ee81d9003a10f4acb4d5b8b2e005c00e91f7036e0efc06a4d59839222aa39fc879110d1cf639f873c9aaf172c00b8497237135562e58017239521d60cd859110e9249e44780a311711326264905290f322ac0e1885890eb1164983431b90ea0c6c18b887890eb21d419089269aa3093c75d499b8b96076c2ea95ba921b266c1e748fb91f61a7c4864d33911e35444554d299a5234ca6a8c2a71d75353e0578eba929b17442e5866d2a2222fc4a68d4911293536609889c9a9738fc1e74d479a7e3f241268fe89a7f09541298fc09a77194c45c494d910e030c45f493192621a8c4a6492b8d3a24aa688cd111a760a9469f8d329a77076c0ee81d923fe34cc69f829f1a7623dc1de8677051934fe0ed8fd103b23f040ed91ff042238542298fe49a770aa414f890111ee0edca154d3383b607647e18fd3041a3f7a688c00f002e07640ed9485010e3444007801703b2076ca428087041e08a42288fd69a53076c0ec95531fa134467df821d08a23f1a684c2ad2a11341635892ea99df1b144e14ce381ee1d2c2d14cdf852252ac49748e980060dfc47482630ce21ef266dc013001202c2668c3b9280d06a67ae81a89997046489f4cc585620d0416f4caf882243fa650c3a50542499c9d14c9b877e20ea325c2450c95325e2b4924a990b04c43984c81870e4bf2634c2992405315604e937698a306947a54c4d8bd246723add4370eb60f42623c58113a10c46a3f800d062130961c593c5079930862c28567234e4e1a3d6c5970f59307633293788b4f070c2d3417582ea06a260bc39b0e0d300e89d91cc97230e9c6004b798d3e0cbcae6462b810201fc0124011812200f400841278c26466c3158126949b019c8dd49d18ace1682136c59504d9004600891429353004491449938022355a4a4c011287124ee0088f6c829300440a4492f80224792494c0111b69249600891f28f7b00443de491180224f8247ec01119bd23d6008942691e300448d648ed80225082475c011283d239e008921c8d4f004435341278022049a2ebc0110bad0096008802491cb46e42e2846091c71e9c1e4443580c210d246ec04325b9236e01c81f291ab15ac2c28c010b420d4cac748a78ad616144e842efa2a22b1215fc8a7196d00ce15f82ef2c6600ca467c011254200ec96448198ade50021fbc03b080d00ce01983f705de233c37785550ab62064afd48cfa4c600ce1fb82ef006523268c08c5e918715542ad90292c29219e00188671842088460b48678006088c1168ce287ef0fdc43348bd86425322304c0030c12338462682551a7522d63088db890cf0bbc15f836d06ea58c46c942ef87ee0bbc4338c2f116a06346c948b590ce022c61748679a6e000c1118cea85df0bbc43388af8006089410c8cdc90cf0bbc4338003044a08c460b48678aaa0dd446188b501160634433960d291a331a177c8bd19fa22bc60f82ef116b) (q (ReplayFast.packedGroup 6 0x1a7c417918c92270d0c36a447788ee11bc2608562921f0b4497c4907801a00240ac48099012499464e49018a42062425886d091ff0cbc10548f79f0a058c72f44ef8b1613ba12dc29904b522561d4889491c3147468248dd8b0a4f7246dc00311b9235e0ce946691a3000c85c48cb80064b72136c51904d923161ca92c08b7315cc2dc4059873601622f4c5e9248522fe2c995c686ff0dc41bf45ed8bda236a458c64d1a1522be18e93668fb700d43ed48a3927a458a174c7a905d122861dd953e913b1624a14425b8746096a44ac29d26fd223e08a934886f355e467442b386f20aca443c36f2b3d21e60e3935490d70ca49ab40d98646036212fc00304bd21662c493f0908b028c9b246d7838e30fa165c0030595197607395748c132114a94437f86fe24922e8c3b51829172e9e7880084d70e943b7420b993e16820eccc03100102be18e80ae82fb1c7ca7440b7816e3d94138908a81671bb4a89400f801e05f2057c2ad2999007652482752289005e105886a801f216432e80b3001e23440e788aa801f197400781d9003a005c0ee80af04d6249c699426b8cba005c0ec81dd0dae076400b81dd0ca634a4007801d03b2005c6a781dd873a30da00bc00f003a182400b88bf018a225200bc1dd002e0074135892701aa3a5a135c1dd0ba2172c00b81d9003a194c06a8f271e2e3a5c12a866d11ee352448341dd83ba07641ce865504d521ae78c8f2904e63c6a39fc315079d1b5e15482a51201190e3618f148bab12cc99f45c3898226da0edc3bb062502ce2bb86ed0ba2175400e87190cba02cc39f8d59033a165c6ad85b3092a11842b189b70a4e21aa059c65d271e190c0ec8d110b86076c43c80b306963af44478ff7014634ea0edc7190aee0d948cd81db03b219f48ff45c38cba1c642bb86d70b861c1c38181db03ba005c00e8673051a03540dc894c8b87197436b88790e32170c2ea86bb18c650ac4a64879a71e1bb400781dd002e00741cd8d6b12751b5e9c78d110e3215dc37685d103b6005c00e836523361c1c1f084610dae0efc06988698ce60a3a36bc373002e007406a83c123ee4fec2cb8c630201197632181dd03b20e5c13180208c87003c00e8609815e19740584435830a0d3a1fed3d30f41077e0a8952082fb0f0c46b838b02fa21ac19d83a703be232c9d888570f5610d41e541df874e077c46b817d10d60cec1c583c30b2a0ff428c84a7086a0f2c3d0913718de221c30481512a421afc389858f117d18261e188d702fa21ac21a838b074e0cec1e587a1226e228c9a988be886b356442c43fd874e235c0be886b06760e2c4628609268a06fc36288872826228a0efc8d702fa0f0c6d495db11a105f645788a303be1b140be41df915e172c2ea86d282fb077c0be88af11460c8c1fe851d21a10ff646b85c30baa231435a88a083bf22bc451832302fa172c2ea86d711961b1c86d83c30e420ff47fd417d91ae22bc451838b02fa232c0ef9215292e1e820efc8d7115e228c191817d11961b1c21a88c50716077c0ec83fd11a215ac5bc95cd113a1a5c08c82e30732223c1519544886b15bc34e95cc87fb22bc45188cb0d8e172c2ea86d70646235c1c588592a8a355c24b849501da22c432188bf08223bfa0bec8af11460c8c46b83a107160f0c1fe81290282221c0be853711c105f646b838b115e228c1d0832307fa04a40a08887086a23440be83c310f221a245cd3c90f6d21a619188d707420e2c90a86090f4644fc41f92de886b0f0cabe858703510ff646b88af11460ff4468856b086a22743628b78886b228c45c86970d3a231408c851d0b9621a426e8435032122e62b583230742248a1fec8d70b96170c00b85d50b2a148447f856f0ae2246446288b90d6e0464253939707fa46e247fc595115e228c19188d70742172c2e185d511fe243c35a86d324c1243e0ed81df03b2332c462869d0e920a8c605888f030e4a3247fc8af11460c8c46b83a107160f0c44e8d73231a1d2442487ab242a21e442c888705424ee41df8894915f235c2e185d5115e232c0a388ff110e0e9448986b7113a0cbc6b9890f11a22464491c7490552216248cc5210b2a15942b788c5272e35542dc491383b6077c0ec83411a720d9416d81192929243e2b581c707160cbc619918c91ff22bca0988ca915f235c0ed81df115e221c3df8783027e0ef41a088d1062622742b58ca6915f0f0c43c88af0682353247dd1972b9122be271899b025216341d288d707160f0c457889d065e238643c81a8915f138c46b85c30baa076445788c50d6a15bc24e87b70d3a0b84421810527c922be2e581db0baa077c0ec811905b60d94368830a91431a7486b48779a8e3b1c69f8d511d7121ce2b5945690e32924a5a914490d3172c2ea86d30a25218e41f941490c3161c42fc56b0b411826462916b11ad0c6e1d3917329c90346280853281670c6c4918933065a21da010c5d501660ed42e586d30c1203441db83b9002e008442f834502a6218443481db03b21b144318873025e3eac1068fae90c7076c14b81f910e204bc7d748618d8a076c8388fb303f22384097887290bf175405983b50b961b4c304885f0d8a0c9c84d485f816617541da85cb0da618240ed81d90d8a0c9c83c820d209d182605983b51145111e2b595c481a302cc1dc888701660ed445180b30336) (ReplayFast.packedGroup 6 0x5312278c4ad0d2906ee2cc88f5037510b664585a087d310dc29a43e78a3a4e9a1f2c72d10a642b21f1c58323150d661f188d306b215ac46c856911760f94aec88ac87cb216c1f188d306b215ac46c8567118e15a445d81cf0b4a203432987ab165a53cc44f435990b60d64456842d119a0f8c46983e5038a072c6b3888887cb0f8c4698585085a0fa41f392850b42200489b87d5119a066c44488c107c6234c2c283e5017644749a888a486b30f8c469858507d20f9c1d384f11112216c0e79285188647741ac88010cbe47ac3ea82a70542224444b823d077e0a4446080bb07cb0f941f387eb8b06122a3d8c7cd0f611f061df892f036513c61f483e70336071c942442d89e235cc45687c108591f9e2b588fb23191f8e36187e28f8315a42b5891489e30f8c469446b83f20bd2140c23b050110b6216835f1ad50f8e23583e3119a22241d98d6a88d711ac3e083e3190e308c05d8129119a13c43f7872d07c6233424b88b307ce216446047e3866a1b9a3e0c3e30b162332216c3e907ca0f9c2c587ea87c7216c3e088bb11e6146446383e3085a1f9c41a88d8885b242c47985210f8a10b443643e38ada11ac1f183e907ce2fd402386350d2e11a23e0c8f30a32231c231846b11e6148424b886d116610b43e087e3106a24566a688d8906b0f8c1f48d488e0711e4693870288d711ac456479f8f3e20d2479c46b115a125424b871f269624b2477c5770e3a16ca235c49508d622ea442c5951299220e35891708fa300cc2b147c9883246ec2dd800908111e5e20485b8897b01ac8dc446b88d612f43cb87998b2e1fca3cbc88910b60e9c0e18883118111ae235888911b2066c1f383e90ae2164c3e487d10f2e1d743cc87a907c6216c47788f28fb34fec0a09261094e1f0e28784eb8c320b92235c4971166216c46084bd07ce163c4a184eb123e35cc2b8891b08d6504c427891489d7165c1f483e5077e326c0db80bb0252355c3eb87d90f861fb421684eb08d615c444293b9129d11ae3e683e307ce346c2358cc301da34ba3f9c5770fe524b61f183e521de4404203840500124bc2485c497116523ce524846b01c24ed2477c1c310b5220e0618d5891031a8c80a47f38e3216ca216c3e307ca01dc21647678b7a118225ec4bd1102148442d81c910d912f63b387f3097a1464440cd731199206617380208fe714843f98597229e1b540148d730d8a24e23f9cd7311e51ce620295790bea1c0a25ec4bd07c61ce438c90048e7315dc2318497080a55e42fa87190e0512f646c84970a621d9c1d384630ae20e2c6a788ef097a0cec1e587a3107e4faca2b918d12161a5c496837907c60f94a098fff0e7230fc49b44bd897a22023b3c7671ae621b429088cc8ecf1d9c2c9819b074e0fa41f388c70ada1fcc19d879b11b21e849c783cb071222423b3c5270a321d9c40c88cc8ecf35cc44144bd8a4e14846b9894a88d311a43b384bc9033163440c91e32a8d1d6619d8c3b0eb235a26bfc00b0811248e491840684e30bcc17a835504e20f2248ad353122935ee1ff94249ae70e9c6b540218daa00826b5c3e907ca35aa3f8c6c30fe24ec26b5c6c32762162c3f84d518f2e35426b3cc7110d9356e38f94e69ab30f941f38591236606aa278c3e907ca1b0c2784d5787ca0f9c2454d558ada4c142354d51909e4ec26a7c3e307d21a742b792090f6d1fae3cb87ea9a9b576445d4d498d3a15bc25e47f387c60fa41f3869d26c21fca40cc3e907ca04c427547eb8fd620626a3c599272d05e603a833102f1350e1c992129a7709741654d3385162d42378c6f10b4934a611e8367056e09948ba803f0049348669090f3084e441a690c42b0852439200ed13b226e0072615c2b11855347e272853b128509ee1d481f9053e09ea68dc3e707d21e5a423c5390a6e206636184e88a7f4e1c40c88470a7e1f744e84d1588b206ac3ae87610f9a1d1c396846b01e2109c2454a3186460ca418e8a309a2300f4a7b811e8293165c0a481b688f311e4abc4d0b8ad64dc49e84d058cae464a67ec569188533e61c495ae99ef08ec14d946e90bf1ea43ee858510bd004655389ed020e2b5a007c00f002118ae007862a824f003c09348cf801e233a27ec00f09f926a600789a899eb003ca6b4993801e264a0a4c00f029124be007892e9223003c48848fd801e23f247ac00f11e923c600788f091db003c47648eb801e23aa405c00f10151a9e00786a68baf003c2eb4025801e0092679c1c12bc533ae93c870699d3116442c4ce18542279266ec2231c8d329e10b8e38915715ac2c18c82887b0ec48a440218d8e00a2007c00f115610f40104211a062329c84382111d05329e11582131c85327e26887a0993b378412a8e8e98df15ac1e84c3f8d8a00a261bc56b271a4e1a619c6c30051302e3db883d226e4f7a601d369137d266e1978748929b129c28c851092930efc059493398ee010c26e49318afa1c2a495c1e71291249e01f9222805324ac80e8fef04623894014844f202d00a67f780291c4a24ac4934029925640740148fcd044a3fba014c9311fb6017c495901d00723fbc0149016926324ac80e82191fdd0c460c18310835f018c0d7953092571a048134029845e00a20d7c0d5035e569a493c231203900a60148ffa924b15c422c8544924700248dd4919812611cc8ef482f8ad6)))) (q (q (ReplayFast.packedGroup 6 0x4f4c3e548958d8a48d49e84361a3ce2b2a13fc66504fe42b213dcd2720d64fec05d9413112a073c55a8a930d8a4f44193885110a61e3c3be955b06c209ea44ad4131a4e41ac9fd80bb1a5e25ac4b78339053a1b149e8889510a21e843c7920306aa556a697d3fb01764ee41cf9413137a269c36293d1064e07e442888530f1e1df4aad8361050a19944e44cdd99ba40d2693d4130b3231c41dc81b702520e5469383d7062a25ac4b786c50f664f42693c1cb13ca27a43628d2f27a11ece0fc8d268c8b3514334890f072e195438287b31ab245d4960864503b935666ac897b14e62a74ac4944e9ab3243c6a294e89a9b0e5c9674d458cd21c6c4874c6d85f62f4c47e828c97e347640bc490f92f62fc44878d671599243e5f88669121e25ec6a28c6d0f061c6424a80b517ce352636a95891e293516487938f0cd131b656681c913e91ef632f87bc97e3243c24a890f12f619a49c78be7016a1c6476541db856207fc0ed490f95ee25ec6b5890e929f232c147490f921e2b344bd8d4d074e2a24aee9472921f19a44a78653159a25ec1ce917117e207748ba803f0552243ca254b3fa2e207741ce865322ea00fc66192f8943747a4621494f959a25ec50d8939129d286e56683a7143619a44bd839d0caa24e46218f391002197c89d8c6d03ba08f48ba803f24460a441df8b3e98db24e46a48d450b0a168cad78801101a356489b87ab2b620f3c35f9589062a31b26a4c9391a91286e6c18acd12f616941d3880d0f560aa4a3983cf0676286a6c1cacd074e19a44bd839d0caa24e46218f391002197c89d91372b62360c0ee823d22ea00fc91182912b120ef459f4d8393ea35144594d73816a2f9c7654d6b839e2b326acc387155d352654e8a73018221e249cc56915c5204629790b08cd32be4408897b0cd224e25e3c6c5178d19a63348d491ab235a61db8d5a9acf070c539466992f620443348939854a2a22334caf71a9219a46ac93fd072a24e26acc81112f60a7c54e4d57838a29ca6a7c29f196d207e2c2881e9a9320446a4897a9a9b0a9c5444d4985522b326a2cacd05422a72697c1f9064e349ea3e88509023204457c499b99b6487a49bc6b91e2520464088669126e1c7c4268343122656248604937959a19a4408897b13360e9c5758a730b1e030c0e189370355266e1c58783074e2afc5758323101f203c9a94937a27a4ed2408caf713360f0c40883b70cd215ac2c2917d271a24da645c1170325266e57b8acd12f6073c9da81cf13352e86ab58d44902320445668af712f6071454e8ba114e60ee4334839522fa24e69678aaf1a162afa408c811288a2bdc334856b076e45f4621893910052fee11e86790cfe36dc13285bb03e52e6e00387f896ef322c1e848118cd22e6c4088b7715ed2e865448ccd15d52dde54e856b12f62c9c539481192f6349c5d08b77068620425bbc3b917f633348bf8b769a4f2fc44bd4b638d8a2d8a5f8ca9d1a3e2baa5eec6d52b1200a25cdcbf10ad62f745c74b4397362c540628b429a370e444524cb78d8a586a65ac3910b0a22925f3cae301462a22342c0c317cd19a657c89f50d0a125433448bd87e610c2334c8bd04be25ec0e48668917b1a1424a88bc97a71bbc8e94b3f94e634c457548bd84be349c68d897b05520e9c11e81c907160f3465a8cb70f421e8c59f883f0ae224dc5399159117a2afa59fcb3f117a53d41dd8bd29a2b030c68a4d279a36097c4bd819d055207245718aeb0ae20e9c06c891b184a2afc557863519a6456268dcd1b04bd327e64f8d169a372a744bd81c91a2e1e8489b8cf9a15a2baa07bc07701ed0d661ac94d88feb0d643fa47f986b21fe240ac35924ed1fde1ac87f68e470d64391400786b2001a392c3590e4919a657188151511097e4fa825f1599192631a80510bce0e54462823d2472006432486111b0a175c37782fa84bf1a1424a86850e3e25ec5718cf914e606f41d98aeb01860f9422c8d0f153a19a454483b70cbe0e54462823d253a48e46b88065231e034c8ba82630016194412f81f299f31c7c1dc94e715d6343c5444cc3877e067432b8399047a339c9768d7d19a602b447e939119bd2e6e06080c3173530fe524933301e12f9e8b48a488d0b1a1457b425b8146096a5abc56910b51a1657c868512f61c245ab499b8ad6266a5eec4e517cd2d5e2b58acd07160aa4ad7499b8f521f741e88aea929f2a2442dc2a719f1204642d8bdc8d0b1a1457b43e587ca5452342c9f50d0a2be44bd81cb0ad61614408941d0d2a2afa417c335105d1a1657c897b0d0a27d2408c56b234e24da342ca9d0ad6072c2728aea8bbf0d641c883b30ad6168c8ee8801100644ec89b883f286e317cae286fb0d0a180c2ef8637102125361549326929714bc7f24939907e24de8c68aae92670a0c400492d8ad610b248fc29f054a2d5a48dc69f13352456158891c9217500c1018069256523ee1df8c9b036e04e44974149877a0524048883a91e7244469448d9a7d21c4a469c0bb0bfd23369b588c7a3024f42460c58508b247340638665229522eea3191f091670cecad648ad8676082a448c56b112122969b5919713a1227e3328f38912f20343d594f29123469c9f541ed83da4d0c499488991fa35c2436c38b26a244bc90a485f900231aa42dc6d5187d20d642f93b48fdf17d42024695867e) (q (ReplayFast.packedGroup 6 0x225c05c8399046a166cac683d12be2200c41f8e4114e2514c3db8a770caa39146cd927f22b2367a722c4e514c5390644b82352b1a0f44401883f100244dc05c8399033a390411e83bf19ce35f447e828d05224c5431a8655122215040ff95a49c83225c11a958d07a220343d58803107e200489b80b91a2e1bb45d0c5d9073208d418a8ba11a3e56c43628a909743340c1de8ba12239225e44b880d0f5608d44184e3ba8262a4268bd5b10d7e345c54d87b71541345e1508d17079e0c54a0e9465158536762b38ae8932715f44c94897846a57cc57440b98172225c4b849058b0611642454897920a367405c8235112e160cacd85a29b3b02e44bb4d47874e082a637c89f12d524164b680b9817208d44828c6f159229a43ad856909262b1a637ce3b0b0616640ce80b91b3a146c2538905046a31bc376857b0ac6115c2498ac70ad2168c40091370faa4f446a38ab49c7724145644d9d920a08d46ce8ac9159629a42b3875a9b3b241456485831596479c40091371c75351e88e81510176391c6a34905817208d46ce8e45120a53cc3d087a922761f7468383d10ad2124c5364905870e0cbc5378587120a1ea43ee8e410b4539362c187a10f5244ec3ee89d11a0e29c2722caab14ca57c42b48493155136766ce8235111536766ce82352bb62acc1ce8e45155a15ec68f8a8f1c9308f432a87a50e15391e20787ea9c8b08d42b3941d28262a8a6cec0b91b3a39062b4849315bd367611a8d8f155502e605c89710172566c11a8d9d0b0e0e942d1880d0f5653444b64d9d846a02e4acd896d12ce25dc1c3832f0b06082c1d095ce8173367405c8df799aa2b22637caa515a231bc56440b99b3a02e45344d9d846a37dc1d285a5199e20346ce8aaa9bef02e411a8df6963f2c7c68f8b069bef222c5324c6fa82a465c6374ba58ad62b42595c567159528be212900c86af03045c540b986ae129c2cc819d006608d42cd8df7145e14740a087c324aa351c88e80b90d7e18641df9289174a2caa6fbc4a70b3206742bd8563073a19542cc849908e62cfc22f826906e234f25d2c5792bce11bc2b14a2f8e4228ba1abc235174a37dc72083571c871694400913716ff504c2fbcda91a3e2dfa1abcba5046a37dc0a08e4106ae45c42be839d0caa16640ce85f706e24ee22fbc26504d217dc239937486af169440687ab10021decac68357172139061ce83bf167e07746cd8927017137de11a8df6974b08d42cd86b9174a2eb43909024974b08d4abd85a5100620fc40687ab174937de2cd8535282637da71fd31104cd1f0e0a085990f8649524a4c23d129128bea09834b145e3ff271dd3d128262ad21abc88b06ae0c541e782a1151d0d5e35f83a7151e0a8436295af15460d5c88e9449061d2e96a0983a7174a1edca688ab2974b2bd45d294569657561471d8585165538eeac28b909657168c6908b2a9c6b1a8c4b64c1b9c6a38ec2128c1a9c7740242158e1a9c6b3ffc80184291c3138b60cf94789c4b00ec022819084c309844bc4e09874a53426fdc681056937de1a58a2f1fe537c613482670086239a5d1c62f1463025c2304a2f945e28c45d14a2f946228ba6dfc34b1ff928be19d832f145d2e968c6838b0d3a48545d24ba3946e0cd45d14bada48e2ec434e8bac9b7b0aec2e382089b73275c44c89ac98970e9c4008c4b101936d64c889b11132276a4c6c98d270e26126d8c54925e5196e15883128c9b196c32685d693bb15ac2b389dc9b5f0e9c2e047158e2a36a43328b7fa7a22dfa690c3b1210114fe083853e81f316943a580f899cb34846724dad803612bc99f4dab8b9a11848fc4da9a7a22f0a616c2a91859369e0a3886e9b3f20343d58b050bb136763d594d0827b051409e4d9b8caa45d2059c2b701653666a0e8bc322b22e2a6c9c06129fd363e44b8c429b1711842e685c50da5360e28d8498911f2fdca0e8bca84f70dc449e88e6829716641df9141036e052c4974235911e161c11a859b04f6584c30583b31b0608f495a93fd09120c544b6896f27a21b141568d0b10a2214c44a897f0f1e1cb40d2950705e225d40fb80190cbe4e544bb4d83846a09ec2cd860b2c26360c4bf8d8b12da36361a293ee9b17223c11a896b0b3609ecb09860b0b0e0e549ce8d87a59e25ba6c1c23512d609ec6c1896d0b36584c30583452b360e54967917d12de0dbc9e886c5109e214441f878f1b0e0d546c4c3272ab5361e37c936b0d2e36169c989789b0708d413d859b0c16584c1ca92cf1333342c4b7488f84f6259c11ac27b038a166c3059613046a122453393fd14ca522c6858a76846b09ec2cd96130c16071411a8a628e0b051c0eb4235838a0e5411a8a77182a195438d870506e2099404682d10f4908d60e28395259e299c9e888510ee2213c41f856b231a29941a292e91b0629b432b92d7111e02ac4cc8a6b053e07e403c83270469360e0e283e514dd04f609e80249ad7320c4c84d678d4635669e886c5115d34be1d780c71839266629180250c562662693c58323cd013602690ac8f97019c01247b183f209fa13dd4130b32067413d83bf277245040db80cd11ea166c0f492b5072a08f43d881cb13d227c41a682cb226218d4131809d015a27bc2b487cb08d91ec62cd81e9256a0e5411e959b12ee160c1a682cb226218d4131809d015a25d43d894228f97) (ReplayFast.packedGroup 6 0x4ff463883b7047a0e545f89537241a26246b88809057616fc5fbc1f30ce209925f8c39527fa08f41db861700122fea5c1d413163d222644480b9040a195c8c980ad047a0edc0a58b1e911302e410283b7047a1e2c44492b5282644cc586953713122c7e33c8d70961b48e42ff82f9101128860ff8e4c911302e4102878b076e08f41ca92b51442249c1658d7d19ce222463c4a21840a02e411e8607124e19fc98a4927869a4ad2479c23d072a249a404c3b7047a0e541c1867119a51e2e0288c450c0b18d493f4475857207fc47944439c52145a1e9c1fd0bfd09ee3518b48840b02e41ca8235161a08142918681259e517c5f8420581720e5433f8cd3040a035ca86949b033a16641dc8b1104f6348c1eb4205961a124c34080b90e36108c1ca82350c0e08141da913307ae30c4302929b05fa00a4289851b089e110c2d28bf70d7220044018805227620fc3ab8b1f160e11d411680750f16386c70c88091c45081611a80b90e362c3424986070cfe3914a2f8203040a34d428d80092ace432c2d28b8317ee4884400880507a60d3469d913b0eae4db4082878b1e7650745108a489c8b08d45868681186330c45f84dfb8596098a637d53323fd30c6227844d07d92e0e2498bf71886200489b868118620cf45c1844f1a6a31bc83a821921992e0e3408dfb269e0814ab38b82986330c49e88a218bee28825c1c075067a39845c18e64986330c44fe8a2107563122618c29f164e30c45004b838dba398a2f3c5e7296d2c3605c83950b362c3406b950d293616641dc84990cae4b6c7224b11877231c4a09834d07ad2c3605c8395046a166c586806f011631c424c86570e361a043a592cf1a6a47fc5c983d725ae0e7c04e80530a3a169407c957b10020a7c89b8b11199e2e0a5c9c039068a34340f98b3b8b7e461a586c0b9046a166c30390cb093211ec38d86810cf20fb43028c1b2b422c3414f8b271fd63c6c7f1848716752c365c9875b16192e0ea0e8b8296232c449a98b088e971d0c824826681e316943a580f09c9b1b3c1874e43895a1b4a6d4c4a71bf236a40424df9807600dc26c4da980ba01849cb4b1f86c62c7ca0a8d1f168d2c1e58c9415160d367e550918d151d36669319347061d06be1bb81ae82a7496466d8152924f464c4938264911f030444741bb80360034a8681ba9a7b530c1344c6fa12642a410e906897e3403c7ea82191fc9054ea7b8152945f53a405c464d8dde19346694a2da5fe1432514c16b1bf1287ea4d89a9877216640ce81b71352025c27d4989847a0e549d59192928b494470e48b1847a2514043803928f5225e7bc901509764002447c0c3173d1bd666d948e8c3b15ac2b48a548bef03040628a068be7376410c8dcc88eb28a450f8c211459117e13485f304c508b62c385a3100244ec5a54201871e2b4209ec10717e2167a05cc89712e211d4253813d112e02e41cc82350bee195c66c8cd708be080411e917522b23fc4132849308f6187428e834f01163ff41168e268c3b579c16c91a888bf17dc22f84748bef04f405c84750ff6225c11a95850bee161437a85a28bef11d4253813d01720e642cd819d0b3217dc11e8ce7077e35f447e894f0c3a46222fbc897027a02e423a87fb2b0a08d4a0985f68deb336466b8801227644dc9e886f522b22ad237aca9306c629a223ac89712e204f444b80b9046a166c37a84752af6223c100945319ae09bc534875b1b31223e09e86f508ea225c05c82351986504cabd85f78b0a50642fb46f5827a08d437a8ba11fe2367c713844f20311bd644b958d027a02e41cc8235033a31bc11e8ce7077e35f447e894f231218d432a891103fe161456585a3100620fc37a888e87a328bc80f420181ae0d5c796413d8172166c69e83d1112e02e411a859b027a566c4e58201198626242c2872113a250742be8801137a51441414201912e04f42cd86d907a2566c05c8399046a1c84a0e8d9b0caa26f493f9158827b0f4411e80b9046a166c6738da90cae4bb4734913101561c842be917128a21aa416c88fd1162175c249859b1c8614d4974813d004a063c1009433051d390e34080529b530f4411e889701720e6411a859b2b1a1b643908d9b0caa336c93f931522b2185c1cf83bf0b0a168c400913b226e36a46988a6898df225c11a8e4287a3225c11a83d12b36269c27289c896ff124c29a43d1912e08d42d28801227644dc549836316fe29a20ecc1d907a123862bd88e086af31bc1ab8b3298df030c0628b0a912f225c63782351c9a336405c8cd722b239724a7c23d07324bb413293150d06336c0f3894e9cd30e648ae4e4d98de225c05c8399046a166ca2987211c9a15f4a2884fd1cbb566c71e4e4d8732366c32a959b046a49fc8ac8e3c9c8f200489d897712d647344b34e4584f609a2720c60d251134f67a4872098df08d444b959b18de25da1bcc4050bea0de244bc0b9046a166c44b8f4928b501ae253850d00d6497a22fc59b046a02e4a2986570af2129c1cc819d0b32330c2b1845f1a7a0dc423982689b3f03940758f2d13363b2a6c1c51b1741345e2cd87208c3b244430d861d1b0614325d0c59b0931225e11a8897174239344184ba19b3e225c05c82351986345c3768e410ace0f44400880d226e1eac5d04e419a3e2a6a68bd57b07a22004401880d226e20fc3d58d169b3f))) (q (ReplayFast.packedGroup 6 0x34164f88a6f28c22aea65eccbd016e15a42c285a3100e1d1c68289e519c225aca0b8a789a0b15a42c285a3100244dc05b80b5215a25dc66f8a8505363bba670c96b014629e266fc0a3150932f638d801c994318c41c14c978af635ea60ec1c5164d1d6e0e2875a912b0ec460e467b875a2252324c67b0c9125160e48ce082b7056c4a248b3839a22ca12fc6f304bd32161da8d429033138c40c48618382218263ac1cd1b5d31be0e18d0698d30e746cd4645816e191261dc4511a392fde02d8c7485d30e2417441a9874a06a25cdc1cf192d2e0e6698d2296c30ca4a874b5583823212599c3bf19bd2cc60e18ca089fb0e6427e4b1f838e32f2588cf49155128861ce86550e15227e2b5889e918f15ac46349278676031c14c8d4a918f0e2c105427184e222b244fc38b115911d646393ea84e30e245aa40b98ad22a5a00ec271003a227c23a83a513ca26941c480b914f111d600e847514c5227e549801d913e11d4138892714420074529c56914d90076459801d191128861388927113e16142d1880d0f56200479c8665144211d45374a21803a30ea493c47504e2249c2b48b3111322f82493c271124e274e2c285a3100244ec8e68ac8924f09c423a85850b46200489b90ad1665227e493847504e2227c4e98569113229424e9c271124e11d444f8879018e27c244fca050ad2227c50349c58bb62e6a120c23f048211824e0c5690ace294a4d2c33b2bbd260e1d1898288eb09c423a8a9715be572c8564983853251ca23ac47504e2260c54c89f1053a22ca4c1c56908ea09c44c1898d903e38ea4c1c569113d1c56051829b0b69167e56891ed14fd11d6563856904e211d45c585830b3e200489b94130e2911d613894130ad2139423a4927948a288c52182710ad2139246ac32327a244bc1c48c6884e323540e6859b2c2227c44f789e50b32504c13889e891cf1edc8cb8d2684e30c8c1d186c5183a42b405d885110ae06d43c787ab025209c246ac8d52826239c0e08b3316162cc4474c5830ad2173e1d886650b9d239e5218a23148a34bc50148d5958e16142b487af0e2b161469087149013207c55a46059382521c4e94475a83a2f0a1f6c6c5172108d64e9863b133908060758e16835f41f41008b60816f02e40d7939f017206bc46a8235016d0aee11e8474846b31c4682823d076e2c7a05bc0b9035e23549fe8c710e360edc11e80b7072a08d402882bb0686051c5e98a211222334c4798265070617fc5ff830325b20fb4253851d25e90fb6ac1858507da168215dc0b9035e014446a8c7127fa0edc11e83950c0a4834a9b88e907060aec2df85c7047a2fdc6db4605817206bc46a805127fa0edc11e8395247219c4404919304ca00fc30248d5817206bc1db823d11aa34145c18235016e397246ac0b90e3606bc05b823500a2235447394130d2a0edc2c29537124e4a740fe921f1311249eac18d6b1309239e58692b491ab02e40d78051076e08f41ca88d5298a0b2c33f826491ab02e449381ae8e970ecc6244605aa6a185a028c0510c0a1dfa386c9db12be14fc4da43ed9002200ca7a883f131906ee4b5889912ed06be05c81af046a02dc63885852b36391c2d141af817206bc62080b7046a1c340dd91330e960fb42b590a12b3a1b1444c89c083771c3405c83b9037616640ce83950c0e24f41eb92db2936239c6fd470d817206bc62080b7046a2c442c289830b42200c41f870d11aa22644ed94151369260e2b58db491ab26c4a0a89a28e1b2614a0a899087db26444b28c0d138906be05c81af07da4fb405c8395035e1c341ee83712a051c3605b80b907da31c438643ed835e02e41ca94e7011a0dc446a83ed0caa45521f6c0b7017206bca7383b5077208d41f648d5835e02e4a738371072a540c05c81af29ce0ee405b82350d7227742c28e290b421ee44008803217e20fc00e898c835f02e40d78395259e02dc38d89dd046a23548be839f23ba50744e086651349235605c81af016e31c438d870d846a259c1d989dd12fe36e461091dd134619944da41af816e02e438d82350e1a06bc89983ed93ba16142d08801226e1d2c85090ad0d8a27020d7c70d01720e5411a819d0b320ee43039413036e24f41eb940307da19ec66981af1a450fb663783ec887700e421d470d816e02e438d89dd046a1ae42c287b90b4223544008803226e20fc58889830e1a26346248e2904ea3fb2714c957136226b429f89a2931b26344c84b1181720e545884983a3ba45141d889829a7731fc88748d5a14223544d8443b806e10ec7d14d018b0e22925f8c1211efd2e4e1159044945f3f947ea82171c391d2e4c189a5181a255a240c96d12fe30dc4bc4205a38a120413240b7817208149cf80b68e8708c410b90888c9b08c4111905e85f708f40ff864d05f502de3a18493016e1d0c10280b9072a022c99a86570e962fc205bca2f01ae081411a94fa803f02dc00f4a2f840a28ba3a1c0b9040a0e541ee83b50772023411a8ff11a02035c5d08f2d0a460384072945f1d96389c3a18b9308a247fa680c205046a3fc405c839507ba0ee406b8f2d01c2039476581d11c4d30c6721851297e302341ca8b931a0128ee9e88a3a91130ed45e942058172081411e83b7111231c45f88b1f1a0911d60fe847501b60e0a5f8c20517e202e4244888897e302e4102878b1112) (q (ReplayFast.packedGroup 6 0x1674401883f100244dca408d9e968300744bd81cb1681233600e958b168215a42c2958b0b42200489b8809119a15a42c2958b0b42200c41f83b52266305453b8d210d3e29925a0c97b1a8a19146b944ed82661b1c2764afd8d96300252ac7af18ad20be361882e947315a44d4474b98ae1d2a519c65f0e1d284e3d78a0598ae520454849a98f5e5202499c6d5186523ae561889114f9233640495be91832b34534880987662d523a5d48116111a1636190a0827b0ebc5aa401d803a04f21fec3fd242912060e689a4803b00740178975016e2a0c15388b2803b00740178ac687df0e2454142bf94423d243d2413d805e27ba04cc8631005007615f802f13de0fbc00e802f0b0a120404c958d12ea1874ac683d9155204f4570448187de00bcac2848107b21872240c5a5100620fc240401d803a0fbca459585016e02d47658ff1005e25d453680e10e950afe01782be8c8f0e4446642bf857e27ba1f7c71b2b0a0fbc01794130c3b207c55c43ef8e3600bc1f786fd005e28141d9858714aa18742d18c0110061b1441f8a39282a44cc51943ef8e3600bc32381c12a962d042c2868507de1672323c02f0b0a1c6cac285a3100244ec323868523e22ae2342c81f1651191e2c2871b2b0a168c401883f2266120657e8ae687db191c522402f803a0fb405b802f0902278a323c95b1a1e292a240c59b03d2522c4fc89f11a1e25421f6c647005e15a434283ed0902160c635880d0f560e2442d955108890fb63428647016e00bc2b483ed1425120642d895e805f00bc0e680b70c8e1202017c02f0d0a504c0e5856910e11a163428647003a15a4a45880890e3207c4b746858c8e02dc2c285691352224440f8ac28c8f504c01740998e361bb42cc819d0af60264a0486471b5912062b488c1071215a42c283a711590a4e6878a06805f00bc4f08481003a0a4ca45955885271204017801d2ab215a44fc868513ce1a54149485f903e27a2342c587190517c62f885f52bc9167e3428a5a89e30e245cd4481805e120405b85870ad2168c40687ab13c6254413589ea89030074017948b0b0e120444889f88903217c4f144338776484a1f4c96f014629f2017c59b0c1633f405b801d100620fc0178bd12916350a017c59b016e182c00e8587005e10cc1d2848107d22f5a240c56920fa22b2219c59b0c1600bc400913b0b0e47c4401883f003a2ad421983e9900244dc8a2865f18be1afc89d8b4b0252292405d917b03fe0eec2cd893329ea0d4412288eb09e223b4ad98b2d0a92151c6d883e90a2d10ce05b859e805f20042cd860b003a0edc01783dd06d253d2017c8010b3602dc05a860b003a00bc2cd83b70c162004a7a9137227621c414383b30b0e47c4219896f1a623412219c59b2916161c05a860b226607f424090cb1a4654cc33f8876805f0edca7a913b169604a489b8871050e317c35f9145291602dc65e84230a36144c7618fe50cfe10cc808802f200132f62c3808b2196181630289688577000c15d4bd7981a2ad419d8bd698db15ec5104bd78b0e15a467985a1101a1eac55a8445071229f25e8cbd1067629a25e8d5590b0a15a42d0880d0f5629a41d383cb176b0e245304b97926616825c0c3511ffa1af619886bc90bf161c1db823d29ea217a3bfd4f5275d117e11e8c790efe117c0018c6c96f74d048c646fd96f627ba1f1c96912fe0f8c4bb44758d3e1bf200ec475003a2a5a15fc1cb12e9007623a89ef057e00741dc8599036e04a4a09847515722b7c85688510f1e0ca4362846a857f0afc23a89ee857f11d415f8b7b838229b25acc1c114c526360e5896a88eb11d415f89e50ad207044c68a6293ff22544bb4475803a11d4a698b7b057e007423a8569038230541da8b4e88eb02dc15f801d08ea27fc5bd86070176225450b8a5b127e28ea23acb8116b2181c05d889515de2a1423a8aba97030704a0988e991d229ba149c9e10b0e27a49a8829310a92dee5bd89e093ff0074a0991330ad22dec4ff8a0d231a20f489b90ad140d2dee69789f08e1f16143d7870e96b307042b48b4f903e299a59ecd27107905d6097832902e92c764f18cf713e12c1e4b48a87027a29ea346c1f91db502661cb86ed0b320ee40ce84a7186a15ec8cd87070ac6191c2308097013244743464afda82a2aa2528c6bf02a2075a1f7c803107e50548998b1c857f0afc54b83ef057e007452894d328262f5cac2941c94a32b7c44c8a6c87df0afc00e83ef172e160c2b586f30b4250744008803170244ec89b883f160e2d2c62f941502521afc0eb8b7a87df0afc1f794130ad60ec42c285a323ba2004332913727a22f421f7c01d057e0ec42b58a5107de2cf2528c3b10ad622645288c0d10c242843988bd110061afc094883f03ae50545da42bf997a02dc15f8585003a15a42d18801100620fc57e918b15412bf689b93d116b22d3ca0a83b5169a0cfc158933b28262bf2691ca8d150e308453d4cdf951a20fca0a8a7a935315a4460c81f14f918168c5897e8aff028c53042bf918202dc05a8cbd003a181ca09949b0b4a200489b82bf1d8642b466f8604857f181c2cd8d830afe26a466c8681057d23062d28801226e348c2b48c1d118225da583c83f282644cc5834d4b8ca2354a6a1ca7727d62982693d1371a4742b45374ca199421182690c6f9071e2992683cce11d95) (ReplayFast.packedGroup 6 0x23ac4b0869d04be520c789425f96aa2562120cc870b2a1bb4a4585770b3d07464f7895104be27e4093871f269627cc34e81d126be4e7c1c9824083a3254412f89f9024e1c7c9a589f30d3a035c58e85f7072a356c7b3884d1e8a0dc435c82d101de098c0e88df484bf522c9c78b1c848302d44758936840b0c7413b412793de1c7c31d85730786049c12f82050772165c6438c2302fa125c99b80b511d63b64120829326be0334426836906da0a3493682fd0d0618b44514293852613be1f28d0f141d0a4e5138703142d09064af824112b908161e1812704be1c7c10282931ab64e7c1da80d70ed10a4e10283c3024e097c38f8b1d26be0e4c2a083b3052627ea102c3c3024e097c38f895312be08146ad939f076a255c20a8958840b254c1d983c3024e097c1028954824f049c6438c2319a2125c05d81290cd2296c2778a4e824f1c7c31d857313f2522c1cb938f01ae02d44758b1d12f6257c99889570d86199475681271d511da62fb86d50d863da22fbc5f7144e030c4fe463b93de0f0c3b4825f0c7605f45eb896114ae343c50c4bd782fa28446118129143f162c361915f232a4daa31dc7690786097c4f9849d0c76356c42683b5062a287a43acde901ce392a31dc57111d627844f889e30c7621d250fc58b143d1da64fc948b271e33443b489f3163a2f5c4bd4b1d963a27925ebc95312be255c0cd83b314b311643328a58961b1a7c1c78c0294b315b450ec6c3093a4d8c38b4a118722278a3b4c58b0b1e2962381c3b104091506a5c8a1089df104467493cd09dd09062088f00837306e44f541e783ce0092102c93f276106e64fb83ed13de28742b887030ae6314c2cb819d0a82243ca09934b094e27a424b867f13e200cc9a98563109e20fc9f5945713c61a5c120913f0b724714102804504ce488c0dc4541874e15c41c593b1109e20fc9f5918d0a8218d44f18769193608f498a89e68ed31da44f24a1d8e0627e438c938f092e4d2c05a88eb13e20bbc48784110d863c049bd8f148e07314c38189f30f6e20f489b8c0b121e504c4f4935313e11c0e4fc8c530b2e15dc38c938f0fe6125c38189f3016a23ac17783f51df528462b893eb231a284245fc4590b1222fa486c83d226e2432140c665018e0a02503c2a306720f2245fc56d193119c611e8395033a2c3444488f30ce22f5c48842ed85da22fa235c32703f211ac6c481a526b10fb64fb83ed143a35a45034a4193d21b2c4fa4a078e3e53a4a7383b518d627f45038a010cca1b1481191850051287e4f4938513e528761f689f713de1c7c50e459f943e23ba1f6c9f707da29044f5859f13dd2b9e19589e689b715cc26d459f95ce167c1dd8ae70ae225441d3838b047a27c42c782a9067245dc612891b0cbe18d44f3931505212b9e9c789f894832b9c4f7459f93e229044f443ed93ee27bc2cf8a1519be0fb2682d5370c81167e2cf89e29483163c436459f99be0e9c68293b1121e0a8c1d394730f4620fc9f58965014629042cf8a0c9483504c52d80d91481167e2cf89649a0b213c42b883f0f564faca3982a712c9337e38c8a1c927324e420c4cbd91da466a64ec611051d326624e8d5098d7279444c89f0931348e46b8953713110ba68e680c70ec60ba2086c10d27b52f4615882e296ab1b1478a4b4191d63b2a583c31713d128764758a1c95cf27944f883e512a12636014916f20290afe1ce82be9273293430a40b3847a0eec05946158c2a498c147490da15a27c2475c9510146278a46cd43d1481235e2b585408c3b0cec48646058b0a0eb436583ef0a7230022b2c6c30e1d0fbe62b81330c090f8e182801d0aca07341f189392b0a56341d3861d1e920fbc19d810d11b918760e68c1315510f8e2b281cd060a00741f18ae28acb0c1400e861d0aca14dc49c95852b1a2b1c1cb8c3518821c6c3838aa915061a5c3618335071a1b9c415882d226e1e1c0f188d88dfb327471c461d96821bf418288d7158e44cc30e48d791ae534c56348d795ce20bc55446fd96820c1437e93bb14d9233614b92ca91830e646814433848610ca43fc399047a21fc46b4305860a07341e18569003a0f8c48747f7866e1762378c37706d20b7a157c2af0fed153e376915909fa153ca2843e38d862e42182c30507c616142b4859b03d21684403874712e229fc0519416860b00741f1890f0ad216142cd81e90b42200489b86f112e22304390839d033a166ca298c57156a1b0ca4081e5077a00a432f8a93047a0c1414648c1a03214cc22780751c4d1bc62b488c08c0b1b2c9eb43e396820f8c30285850ad2167440091372902522c4c64605968215a42c285a1100244dc62b88cd016a007430283e90e361b5432146058c0a02d438d8c990ad20e5c38d85850b42201439586c3067a1b9c34b83d90e0e15ec5834605803a15a42c285a1100244dc62b896f12d2201439583970b361c6c342896b25820f6418a896d2a3a078c82d86c3208a14cc22786e9046238e21f1c8cd0c0a072c1f14605968215a42c285a1100244dc62b88cd11d6233489985850ad21684302880319be028c37848cd968223341dc85850ad216744008803226e20fc62b8b55039630544b7897f22662f425ebc1ff00312f46a0a896c96ab2d0400e8933119a0ee41ca83dd07ae30545a0819d22662d545868b9b8cfe23ca5aac5690b0a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x129c08c851d25221a5c59e945695ff29c459e87b6951f15ac53b46ad944a29a405b95612bba1ab2512c653165a288e53885850ace173c5374a0f8ace29c24fec56b0ace2d224d3cb1f15dd255e2b5856717f1224e38a89c8903b0e2459843cd81722a3a0d5c75b153102e60d580b9079a0e4c2b592cf192d1fd634e93988d0f19142e5c5cb2b910f3602683cd0172576c54940b9835602e46c68aa08bb7030c79240b9809a02e41e6ca63038e2a4a05cc04d079a176c55086870172348c27846878d0e0e9466f8a9c8d0f2e3c9e788012b92311c2b48b8d1a462e222edcb0b16322c541d38cdf0ad2159c5878d2316250f360268a63154206ac4708a9309e202dc1e644f18ace2a6a1e6c5870b4220343d5896b04d629e20d5c1ab151d096e3d789be835701340d589e516b2298c12d83b505620cfc99d8c8884b7303454842518ad2337a0d5cb4d009a55640d580b704a2124c6354251809a345c2cd95590356191405b8f490a5e1694400913701ae3c8c46e825084930e6c1f041ab849255642d28801101a44ec3d58a9320fa0e9c1e68aff04b6161c44981aa84b70e2415383cb0676255a124c24904b60f8c4fe8957141e2894aa784f084931bcc1cd83e10ca6348c124425186ae269a124c4630b3655642d28801100644dc1828aff0336124c29a90110cf21a0406b9013201e3c8c31385fd0bb6224c31e83b318be0944124881d03aa1e4c34387f4860b2dfc7f2425b94460c145c4404d809a096c54794d3154244cc548856b103d096e026825b152503c607b825301e135462e39468809b3544a69804d156616145558d538ad6173a6a8c04d04b62a926a1c56b19bd3506ae28a7a978f526c3204b6d80be2db250ac9e7039625b21f8ca4b148e0fc450a4bc3a5ca21f21b0c6c3178d0136026825b06c129462a1954c86c332e41b047d38fba1f4c89a859c86c325c45e1858514a202dc566948110aa1f746a08d2306c13506566948110aa1f742c28ad10ad61672528ca5112e12f0e56383e51591294653f8a39999a2b22026c25b1786013452885852bb200744f78a3913e92f0e528804d062757641f1404d94a20c4c0268585003a290c51c890e809b16146918a47009a2912189ca5107c6348c189890f1786272c39a89c897870ec40e58d5117ca26f6361856718010c4e1f18d2307360c4ca1a8697139242b4428872b282626f43bdc32927310c4e05b8d5103960ec42c28b6717ca08ec14d856713a24284a0e88010d7e2f0c3bd83bd056244740a880bb1a820c4a528ca5113d629444b88d51159129465288d43016e278c4a88ccd13e1350e33483b10b0a27e49d8856b0f5d29462c28a510b0a350c6a981cb12ed354e33486c31aa64282528ca511a8742b442a87dd1a8529464bb81cb15de15aca0e90a114a22aea6b4d3511575354e2b58aee9aa3072c68f4d438b4a1674693c1cb2b3533e62c1859c996f52043224c97903e2a425a6c3e313c9268e36a8cb7005118762c287ae8acb281467c425b84b615944d181cf074e18743b78b4d192e191230ec25b0aca268c0e795dc8acb096c4b5825b039e159430e8645039e325e64b85a48c3b187453c81cf054e2a6406c885b1522159c02c8a9a8c3b0f0c30e456584b6159230ed593116627922b2c1cf2bb62a8212dc25b12da096c0e78d1f155510f62b58ab284b7096c21e83c3016e1594487443d8c3a25dc21e89688fcb566c1d185850e2a168414c880109a2267230ec3c320d6187405b83c3121e1604acd87e48c3b0f0c83583a32b36187414c89688c3b161430e4c979002235689b88dc8e2b566c8f5838912d118768f5861d0712255212dc1cf04b619141d18c970b49096e46a825b1a86349c15081cf00b256b42d28323100e2aec55c8a7d0e8e1c526a1c8d51a46349e0e78d270ace347c5744d278542073c1d1858523d60e2468f8a84988700d4922425b91aa349c1f181cf18862cb431a89e304b627ba693cd2318870a840e78d27188620343d58983079e0cec4f14d278ace22cc4f94c43839e310a691c39b0d6250d266fd5c9192f538440048d5992e337c46a8969016e19a42b2c9772b3619942b248d592ee0f0c835843d84760a642c1866511aa10f4a95896e9a4323544b74cdfabb625fa64cc72117f9325e1e1859b0e42073ca784c6b8b3614cc80c49ff817627fa612c7dd188d2f5e83e957b23d52d5634f86e7105620b43f4883f297d2c761d793ac949f0ab41c687a3149e1e1ca8045f38be6085c1188edc94af14742204a4f8f421e8c3c9883f297920563308663102928869f993390d0528669268702942f0034004815c92c30114204421f9cf6443410f907e92bb2efc86c495382be459a176c19705a6064215fc57b057d0a161d9823b0cca031c39482ed050911ae429877d10a21e3c1d5829708d5185630a91b8926f0adc08893b6923b41cc9a790c0914722bc38947798daa4b44014473386aa1cca3b4c31f03a11c0e0fa93f30905196635f8da68c7746eca1f45f78cb2264a2cfc23b13061de4a3b4541a5060c4a277cfe123c64dca1f6c7c327f50a4e2bd8697144109de36193672901097e01288f1192d09061de891c83a30e9c8a341b9821e0454012412787da27dc0dc89ef03a205f405a81270e3e4d2ca09824113f2097c38f827726be4ac4426427789de289ca088a1684bf) (ReplayFast.packedGroup 6 0x75211cd133057a04c41db864d0db2161c2b585a1100244dc62f9145100620fc67986c1157629f43308391088e1a6c0ead1372276066c1d994f51696451462f82390256180c0ea82af0f251b66899864d0ad6009ca0e8a668d5730cc334464da2661934aec8c0d15851936aec8027151e50744734627a87a2af2303c3e3102e16142d083e3100244dc4f089bf09c117de2dd85bd0bed17861218d448b072f0c2f144e1803a27d2238d1b7252910561df949f03650fee1fd864d1af10fee85b8b931cb10bae91d87432a4a42da122c06909c1046e0b28a28804f009c271819d057a04c408d8c6b19b2124c1f1824322b202d45a089ee8237046c0ce82bd0262166c12291330db245641f1859b016a27bc4758ebb0d0212647628ec3089e08c46e44245804e090e271893283b30914148408380be020a08dc1d90b36046c8998242823707642cd811b0487348c390411b83b20af4098802709c60efc0ce86d50052090c06680cf05d6124c01989390116401c2738fa102360a1c51742eb804e138c2cd82ea8487009c15e813119860efc8a081b30aa2090a182c8191585090e27185790b362c0c12182eb892614ca121d58105d507662cd802709c6252c29784930d02022c20a411b872624ec6428906804f046c013913317b9046e00e82bd02620fec0668305019e0764013808b033a166401991c70af20efc2378473036e03341c988f52436046c12191a2860b009c15e813107264d7c00e859b09261a0429a808b060a105680782311c39076628d94b103b2044c01243fb8c0e009a139cc310a1d090e168804881371dac0fd40538486026a013c90f04e6166c15e8131003a16641df91410296504c029945304a2009c05d80b7033a1c8480c85a51002200c24991370faa20fc29a8a3b096a471c2bc811b0806160c22b91a3200a123434b83fb14221be2029c59b003a348c1cd943516fe0924340900f1fca08947e282d100a509ce487859b057a04c400e827328a6052c0138599016e06743908415096a471c2bc811b0806468c80286970d661aac47e90230b0a0fec2b585a1100620fcae2887314fd0fee23183fb08e240821fdc5e10c4e0fec31e44158b361c8480c8b7f003909ce15e8131029600741cd94350b36348c12484930d0214d47f2900f044a3f1416882d90072056a0ecc4a7141504ce01783cd009a04c4099955903b244cc4f4841513e107664f08133aab244cc0e08a6707624ec4361813306521eca098c13122660762128c56b13f107661288131005e0f3402681d904e60ebc46c856b0e9509ce5008a0d0752350a0ecc4e30daa055c2cd8c350e3614bc0ec88111f7a448462384e71002440489b91a5210a09cc0f241d983b228223a5c9e9026a1cc2382d38119f50c966608e0a84a300bc098804d277644cc3028a66827b200489b874a82630f340178131027a09444fc8705064a348c40bc56913dd1c16192856713e50c961d18cde84a30e8c2c08339118d04f61e68131009a280c01783af027a292c2b58c49018e291209ec9bd148e348c1288a42826300bc1e6804d02621c141d1813d2702306209ec1310e0a0e8c2c0889f14ed04c61f1839b286a1ac440b83a311d204c409e8539064923a640b83a3141e337a40bc817075e30643b188552901205e59a87f58ace1a12382cba5027a29a20ecd43d147900be02681d9005e1c143fa8d8d0cd11fd653981c113e91c16017804d079a29cc44c8aea850b35cc4bd402f83b20f341428463005e0d1440b85871b1a4c5c6978d6915de2aec42886c50f1e1cac19381f90fea0bd43828ae8902f0f3402688e888d74f44362846a8e0b147408c8cfe8c8f298453b8a710c8e299a142c1d9079a205c4aa8705050a3634ac2931715724f1c42a87dd19f22b7a142c1c52bb20e4c05b896912fe0e444bb82851b0d1c164aa83cd102e07642c381bb27461d8c42a90ad18be35a435f870492b325fc4bc8d1b12d1255640b801d03b20f3405b95d9132e07040e2895512ca0e444af8285226625624cbc3cd03760074aec8b270ad6249e44c8aee902f07641e6804d14da576453b881714dd239e8998b2e902f16146a946ad93f6283465a8a0885d3347c53741d98d5a0f3402682e9102e29cc0e3856903b22baa40bc6ad15990ba635682e915c51f9644c8ade8d5b1ab43f283cd102e071c32281c70ad22c2a40bc6ad0fca0f3417488e72b0a205a473c01d11c2563440bc1c7075e31240638ade8fcb1ab417483cd159234bc563477d932e346c4e546ad8d5a0ba400e83cd009a1df4aa587e50a3a0464a268b4e8fcb1f9453888e714dd1f9653b877d803a238451146ad809a29a2174c2e9121d0a160cd90ad109e214c42a877d0ec60a12174c04d2ad22bfc35683cd0fca191440b82e9162a046428e944c90f3031c06089da902f249c58542e9902e066c2b58aef15860ba45464817a0fa21e440b80c705322a1258ac3af0b0e55ec5eb88790b420a64063880316ea36845b849278b0e15ac4fc8aef124e2a323f2cd230fca159c44c8ae88fcb2c9c3f24b13818e2a123f2c0b70fc92c2e2c388790b42031c40687ab13062a1257fc6ad079a2bfc4e983cc95ff0ebc6918b0b0ace2bfa585c89917c9274e5d289d295ff31240638ac8944b2fac5f28d1b16cd1ab61e6804d14e6166c5128a690d5a584453b8a8f15fe)) (q (ReplayFast.packedGroup 6 0x42e15e8021005e1a1405c406f875e337a029cac30e0a2be2015cab50e0a2b32010c0270042014c376839b00de00ac47085e10ff500ae015802100a6009cacd86ed073601bc71e402b804e00ac1a28053073608b2015c02b004e045401080530dda0e6c037810f02162ad41d58ccf159100ae013802100a61bb41cd806f026206a4582802a822b009c01080530dda0e6c0378131022a06a61a2822c822b243c0d4810f86720c9c55a406f85620d0408740698ad62a32029c06900a600840988115004e04640378ba514d2161c56885a11006201c41f87c514fe0e4444895c50df62b1c34b86351a5656d45628a5f0c4622f208ad3fd004d01a6029806915a20edc01383450726166c11c83da821f05746c0406980d2161cabd85a1100620fc0298021021e04540138345072608246c0818922b508261bb82e72af60eac62480bb076e51d208ac3b7004e0d141c985872af61684401883f10020454ae2869704120ac45c2820b85ba000c0ae42098d3a2af208ac7cf14f9043e53f95c501f71a7456540698042014c098802714d20e4c03483450c8e0ac46c08cc702b901a6013818d2989014e029959b00d20ce408a4069878604c44c0833914360f3a029c0690b0a014a034c3a5199e0aa44d34053878600840988981151e1684401880d107e1eac1e78315160a29dc46b88730c6a1a5c01382b1028601bc09880f919c6027405d804f00a606e4170803918ee0094a1d95bc809f15fc8168b008043009c0348345004203ec470810f1656013c1a0858728362ad2087c04f004e008407d806906820c54085c3a50b0e042c4b482a30e29042e2c383a5004e23846678d9d0b42082c40683890f5630b453e404f804e008407d88e1009d03ee010802700d20d142cd83e701f6009c0348341068a0c5408740fb8042009c034834501f6009c2cd83e681f7009c027c069068a04c418a802b8b0a0ad2010c0690262009c1a2890f06820c540d4802100561c1455a402b80560824ad6402b99f61d7c3f686d68043046425a8345121e0d040af82bd13023f947ba8e15086a00ac7cd80fb009e042c3a68751004204da0d4c581056a06a459585a1100244ec67d8ab4835306a410483cf0f52309455e42b59302283c2d0880d0f560f3c534424591aa1e820d4c3a50b0233ec09a913b0e6206a43d08567071217644cf420985520a8c4ca41f181863122087c10f0b0e16844008803227620fc08a8a25090e333ca4e8353178a4dac5e541158b0e168440687ab074a082c2ec89a0821f2fbc4ee85d312ad01a609880270b3607c40cb8199021e045412282390dda0e6c0ae8069028a160c10485bb0c22470c927424583e2406211cd4c50e4108b638d92c082bb0ac40a18433037101a60ae854f00d22f0a113c063295d086e4708119165a1ac40c782e1142e1e020f8c131298a0fc410d8227025207c43fd82491ffa56341168b0483e3009c113817f025253141f881db0a46051409894c503e252ec33a86250c2221f4147953725c907c692782b5047208242dd81f1007e54dc865959b138e262c1d38730844f009c0c78115048a389c1138ffc848b009c0c78115298a0fc410d81db0a460e6c122867525ca21f430888872b221892122d24f056a0b648e182c723aa47242df85490a8e110a10dc0270b361c847138ffd0bc6063c10d82331fba091480f45e3804e0454113c233044e407c9728fce87e3166ca6294530262009c158814307e20e6c21981b918564b34a3886a911fa0eec06d892903fe3492219c1a108650fc6013859b0e42389c7fe83f1023214a410d82331fba407c0ff94bb0c490fc6098957b0b361c847f883f11301153e92785e300d20574104800d25dd121e3be89ce855f188c3724131877e009c09882b1027e17ec1a08143248207fc9dc914f27fe154406681b9031e040c3e0803924de0b8211cd24f0bc631dc8ea8c1a826304c41df80272772076e499890e83ab1c1c33f870a82630efc8be8027804e0af4098859b03aa514c0ed915919ae153c39041db804e075e121864483ab009c32282bd02621a54121402783aa009c30341d58472166c0ed8d2303aa075c39082bd0b0e09442d08801226e406409882af137e27d428d85870b42200489d83b323ba30045a58a490cbe1afc09480bb22f6498c806848714b6576c52243f18b0e2e5a157d41d13d108e601381d513c1076e0ea81db0472009c15e81310d5a161c2d08803107e075c1f882390b0e168440083b320fa082c6258315050627a211cc56b0ace29720ebc1db03aa094401389e10b0e1684400913722762d2c62f81290d7e075c42f41dbabb2075401381db047225441d28ccf13e108e601389e083b7280c52283b3199e256a0eac2af03b608e4aed8c0d057a04c455a83bb14fe0af40ea813083b70abc60681db055e0ecc15e81310c6e192c691907d1349192e2b383b3150e0e244d24637981a0ecc2c38c4923ba22b405d865f20fa0e24325865314fa0a3c0ff89928c070eec0fe865a83b708e40ed8d2315a1076e15783b304720af40988ad11656194c39891dd180204a432f86bf0c962ad40ed8992888f07fc32d42af855e08e401395db14d10abe11c8027088e348c59c8a8f055d111e5078a69055f0e9c2c28bb5115907562b585870b42200489b8c5f0d82200c41f8cf307225714453869b0c6e) (q (ReplayFast.packedGroup 6 0xb72079c02f07ce15e40e781030ca61b0c249957f07e204fc8a793ff126e15442a980bb056a1f0408b84030906137c04e80350d2e063c18a86e710660a9403c874701e50fc609a82dd10a21fb442384111591091655281cd074e09143b743e780420f9caec83f0886b045c20184348887045c201861b086b49bc26f43f1ab3616044b68c8312fd0f9e01082c72b36160412c86c30b3a04d440093ff0faa1fa405d8493139255fc2088a510fd50966acd8581074e09621edc1971bf20442163c96d182625c2088c7c10222064a151c45908e90a662c08c83158509663d793b084370c74156867a827b04f4a404209870e0a6209ec863109d048e0e78c12821f276c4d8889513a901663518058805f043c0178a8712f2048c6388acb02630e9caee876e8247043c4bc8a8715e2048c56582a30b0a25e401780210b4a0ee45568a87071a20044018807226e1dd43a38c57157a04fc8a793ff079e151c2a980bb0d7e1c4c15281e306ba03d412c8131013a34fc3818ae08247043c5788021155a00bc609410f821e048c0268567005e161409e823918e208242d08803107e4e1c6a6825b1519082601781230b0a159c2d08801226e15945028a9c827b159c4bb84e512d5043e09183a7021d048e2b385e50246086c48741238ace179401783bf004224cc09f813d04120b1c2b38585077e1684401883f270e04fc1e786bf0246522c57743cf8686324a104caa515560d0c104413d805e0084609813d14f50b7662b8ab4827b216c4b6410f809a00bc1c385850ace23fa017c02f021e2a1c5708979027a04c4151ca9b199a2ba2098d48b15d2343c57a410f805e56341518131021e0ad4638821a856b25c411cca7f14722a4a087c131054600bcac68581058e0ad40878d4d0472462c12dc97f1542333457741318bca04c4334948b121d04c61518021058e04c4a45825a826300bcac68130858f1cd456442b58e6a2b7a151c02f039e25d44b482a312d634844ff93fe8547073c2f2897b0e6a25da14cc31703a108e654285cf14f100be01785672af6566caec813c805f00bc4bc813d2bb22bd42c2802119062ab2017c0210b3600bc63895d904724ffc1a1813f04b6526ca8681250326124c296425b827e0d0c63886690772486c1b3830d0d7e16040918aab186e2bba11cd5d918e204c4334422d933225fa10dcd450cd20e5c99a881f157d082609186bf1925043e2c08a12805f00bc48793b906ca504c01081cd021e08246858102841350d434b8d58839b25b40e78aa482072b440e7897e80b30c74a87402f8b0a167440091370d8656c40918ac8804300bc2b4805900420f8c4f7402180420af402c8133005e15ac081959b0396522c4fc410380420164017856b020609440e68ad08207348c02c8021005e159c69389f280b300bc2b485670ad6008415e959b038a0164026810314d90166010802f2b3607142b485670ad60824ab48a6d14ee29c41a285f70d62016408c821b265a0b82104c021005e566c0e78569077e08248be8ac6841308b49fe8021005e566c0e78208845b00841df802f2b36073c8be8b2a8413348c5d2410394ee348c538402f805e040c8358020838f315c57c41c186fe18ca09ec1cf1595040e01082bd005e55a402683bf277204f48a782b127fe17ec1a08143027e154406687bf037207fc1438289020504f60178021057a55a402683bf2772243c010802f026b160452a810e822b0e24503410f956a073c4b74103820602e60c7926f166600e4170402f804200bc899885f039621c2017c393057a0d1409a802f022a1bcc15e859b021e02e44b38a61199a29ba09ad21b0099045665c811482631b0c40f8123157504560178d8d14ed014e49f9350805f014c2c382bd022a02e44d4802e822b166c0d18021038e584408a88550fba33e45644115a78e26fc62f8ab50cb22b32029c0210382161c029913313d24d4442a87dd19f227c2029c39300a600840e282bd0b360d1408780b9005e0ebc0cd897f12d24ec41c8823b109e1ca460182ab0d2e1a746c2410f868a08e4046405380a600840d1956880a7014c15e948b0265014e029810b8b0e096a029c345057a5314017402b826a2a1a010c2bd00420134029802b151e042a029c0530ad2043c01582bd004201346918a6c80a70af4010804d0056009c0878059005e160409e85a0805704542b5805300560af401080b9174a01a44c187a1227647345774115857a008401785810b4220343d580b9075e3124063805300562a144c189d280a70af4013802b004200bc27181150ad64c5c0294115857a008401785810b42200c41f80b9075e31240638b27004e0e4c087802b022a574434b89692b8a276a015c2bd004e043c0988b2d0c6a0164358839b004202e41d7819b023200bc271802b041208ec4c182990712167c3d0879303c251aa104c70514f904c661a810f857a0084026802f0b0204c410489fd021e1682104c1312af60af401080b9026200bc2c08b2712b104c615e8021005e013409880b90fea29c2098c2bd004202e409882090ace2cac54389830f4244ec8e68ae884130af4010802f026202e41d7858118921684063880d0f5608244c18ac884130af401080b9075e2c4c62441a9818228aa09ac567165620744bc41319b1a009a08ac3af0e622c9c09a896e821f200489b94810171) (ReplayFast.packedGroup 6 0x46341f84359838a11ac1ea42f7a31a25b207cc131000203e44b98add2bb22b4c2b483f881f300840008131056a0ea407c8ab312fe16940f188070ee608da07cc1310042576417b8359155201e415280a301f10d6605f857b02620e5c38d87070d2e1694402872b06b10bde098802105ee25b21d4c1c507ce566c1cb871b266a21c217bc1e3072e1c6ca8f42b58002120c09880bf000200841cb871b2bb215eca4592cf011a1c1c651869714a60bdc15a40bf817e2a1c22d83a9017e04c40108a7b151a4e1c41e913707664ec49e38c5f151229f435f8343076a4b3c0a3932088b7116c09883970e364cd4a4583a90b0e02fc53c939d14f9116e05f802114f510d61b4935c8753000405f8a6086b30cccab2423b854a3f0205fc0bf026200040108a71047607141ac957b155a2bd45bb8ae8850755ec1414359abb2563438d8397038a0ecc60086c5266a2af2141c75b15d108ee4bc80bf850602fc1ac823b086a0e3422d84750b0e0ea223ac6a50a46008435c81310002191c1a18333219d116e1ac80bf050610d429180210d7200041f38880886b000401083d5086a0e446808a64886b0084559423b86b20a0c29180bf00421ae4098800112fe08ec3529387107a44dc4b3822d18be0d0c0a386bf032e34ec7d48512847726142c3823a850702fc3348581004204c40008435050630dc2c0802107aa123a141c6690ace0f9c5598a77188e2c9c1418800886b16042b38001004208ec4bf8b0d12cd0ea60e288a484770f5468d89ba817f02fc21a81c50262576405a871b0ace2c9ca458d07152d02fe1ac80bf0262576405a871b0002116c8168c591e16148c765838d0e360e5c6ab948b266a298c533823b055a01641d4872b0f2902fe0988567000200841ea80bf12da2c9ca4583cc88b700044b3435988ea116c2b38131090e161c0e28c1d0b3a20042478c3705072a841ac83430505123e0108d1b1565121e0008483804229dc53288ab14dd11d622d802112da25fc235c8ab12ed0fe6535948b07f1116e09895d91741110eaec871b0be2101221ac021026225b438d83971c6a35644b783432a3a078c199905087ff20f49c443f9983a2a521f8cab312da226c1358a6487d30fa455c43e794ee07144bf43db87b6557c1298ed287b7415c2ee90aa87ab29940e2896c86bf2ab4464936a86b32bd46b38ac285ef35641ea8b08856b0f3415a8aa308d6507215acb1b0d8a07e414b891c855f0ccc0f182a518cd0a662f786b684d7161c0e28c1d0bbd0456160835b0229097e2c28d4684b70e84aeb42598d862de211bc2a5046d0916314866708b6209211bc333046d08d6a688b5c839b1eec62341af86ca536a09dc13b126d04de5619387157904c6000813112e204d66fb8a6882630004098896914c2174c5424131800255a40108131026a09ac3d4876318de222c5554135800255a40988585004225b4acd83a5071223fa098c0010262259a091c7e5152d043e08783cc822f304c553410f98262a72079d3d1156902fe0108a6480d304940cf84d2805f033431540018002045c0178c71016a25ec3348d4517ce0e5c99a8d48805f00bc000890f0b3205049308117017e043c09195850d7e161401085a31722200c41f8a7f00d250540794123821e000448781cf0bca0ad2087c117005e000448780bf2b0a00840d785990282498435f851d094e143c207858527f602ec9dc85e5073e043c389884f10a620fc39686fb046a123c3328905135502fe0178001121e02fc08bc117077200046388d45233e19a208bc02f0002243c9fd851d094e124c3e141038a3a129c2cc81410a1e498430c819d0dda471c22e86a72942579c3e182f7241e0d9449840bf8b320504930851d094e143c0ce86ed0af6142405f911d126e1f0c033809704bd02fe2cc814124c2067428e84a70a1e15ec37685090c321b4c2e68461012e4fea034c06917522eac6878bb080d3073c153885b106a15a45dc4001800201a42c08021150625a453d8569017e0ee460a8c83151902fe0108a7b024629fa000c0690b0200bc010859b00020ee405f8c152b0a040c62b82991906453c2a38551068604fc12d83db0a521262081d5850c3902fe2c0804d1552522c8c58ab2800301a405a8581005e12d40d1815f004202fc0e6810307e20b9c09f8c13158e22a42b480a319fa1b0c66f88011006201c387835f0f9a1d1c564845908da47d433086630f3618e425184a5102a1fe43a987b5108a2b141fc8529000204dc75b410380d207342c0802f039e040c5638ad10ad204d42ce857b027e453c9ff8801126e154405d87d5056a2b2467487c1158a045c1ff8cf0839b09644b84103839e2b1c6878ac881e72b44081885a817f25b45548aa5039a2d5a034c0bf07ce008453d8581024629fcaec8a8d00d2320a05fc0bf005e160401080f31a32576427182af1586207c12284932b410abeaec83b90af204fc8a78343126e154412d83cf0f82110c41c42458d86315c40f88510a721fb4aa6841115dd03ceaec83b90af2138c0268ab30ad6207c551813f229e533c49b87c10aa20f3c0ff8434817f0f9c2c08021048a34641f38021048a16040d1815f01e60fc41738c1311521b0c2d284931002201456291370faa1fa439581e5159210449ad86610cc613a42a184a510b202fc09b875506b20aba1f8cc132b96)))) (q (q (ReplayFast.packedGroup 6 0x90c0e6813703ca243ca09813483cb1694402872b100244dc32383351152194c231859b0de6138c36187e303ca1ba434c86a1159217f433087231036124c31e853320210a0e1ce857b1c91090e1ea83f104be27aa0e6d59b04be25c20bcc001026f0e7400e857b1c9200aa00ec01d2af616142d08803107e05e4a0e813682f3161400e8179125a2bd20bcc01d2af607342c285a1100a1d5c61089f902f225fa055c19d077608f41ca9193070602b405582b7125e0f4c01241cdaaf6363c000802b039a122456541cd800200ac610848915a100760e68243047200741c382832bba1112141c32d160d07360e68239003a0f0c1d3825f121e159cacd9413141e333c574401d803a0a0caec8b2a8507073400e82832bb20a120bcc10702f10a162c285a1100a1d5c11c89eb0ba605e2141c01d2bb225c20e6cc130399097e1c3825f065a2b9a0e6c1cd003a57644f584bf15950736015801d039a25c4000846304de2b2c59f80bd14d107361cb8001047a541200ed58d1b1e0a1400e8669039a0aec1388282839b007433483d513f207344f942bb803a19a456581cd15a10a161428c132b1a16142d08801226e0a1462b802b0576522c55a42bbab1a16142d08285100244dc00e83d50b360aec00085dd072e1c6c297951d20b6078c4f142bb80560eec11e80b318d2077401f87bd03c90a161ea823909c10a0e00e893284e300ac244800081e301dc07841ab870e0ff2087c23d07762f4c47e8099847a0eec5e9918903fe0aec48882648057043c04c802b009a01bc550410f821e0c4c0d542458fa621540f241ab821e00ac02681ab074e0e1c240410f8132043c4f282398c8a0002087c09913ca043c0008395047106ae04c8a92821f138c0878099848a0264189802b0356347c138804c83571614acd85a3100244dc0d54245813200ac122804c84e301bc57742458b4a200440691370f5642b463a8ac8835742b44bb40998132347c4f881ab00020e543228239805631c411ad2cf1265026604c895083e315ac1c7869f121a1be20d5c1ab1a3e27c40f88d1f159106ae015804d035607c42c2838713e2199418d41f1805601340008c130c8906ae4f5809987620264000402b8056298c01582e912cd06a657e8a6681330914322406f8ad61614216402b805601bc04c8aa10ad606aa04cc06f013215ac60e40998056249a037c96b00de04cc015809880df00ac000864500de0f34550856b161901be03780010c8a00ac0d4861d079906a6acd81f0813322644ed89b50132257a015c02b03520f3411a86450472222c5494235846a3104aec80010ac908d6271810e835309c40d4823504731c6caec801d050908d601083af11320a0c1b1913b0f4208e44c18234850722641d785872b3631248ee8275112506a61d781a9048909c632281a90c961912037c3630ec62154326402b805655ec03782710eb60a0c1e686590c8a00045cf853f13c909c6037802b2af630720f8c3af04e20002037c96b1132275c015889900de0084000870c80df55ec037864480570fe40dd86752bb200ac27881f08057161c1b1913b100230744e8802a8ceb0ecc32281a909e2337a138ccdf0c8907c600083b30b0e07c4513827117150fe61ea867512a20fe45a64675ab1a199e343800087f30f541fc8c1c8cb71d8c42a93b0848b566c66f40bd8766161c0cd8567093a1d6c6008c4923ba4a1436480bd048919661e68aa1039a2a6a326ccb70001192eacd806e83cf0e641a0843302ba0ac4966814303cd192645989e68c6f259c31b8a628c5326443148b188bdf223c2f7401d803a02dc0004647800227aa31cc23d131118de0628a6e8c67031c06089768a8715ac2a1409981322182314c0c501822d1a30ec7e71361181ea7480008bef539c1b882c28be31b0cac445ef90f226c22f1c38706560aa41e345e1870e0cac63245dfa81e20a22eec3d513d517668dd933700ce06ca2e9c1071595172e54681e31565167e9dd8a648b3b0cd413b44bf8b0227442b386a3253212fa2c1cc1314fd043e0878a928aff04cc4f3456587e2172a2a7cc8313f1150e2c08c828a731f7424144e98ad25614588958c89cb1b1455b44d3868213f2252c655057d128e1c3829d27b1123e34b86a30e1615ec565423783c608da0aec34102b907c60e281f0890f35847bc43ef8b160fba098c3bd0261048e2cc8122890715a467c425b870e096a189c15f062511d60e585a488d707243fb445b8cde19221fcc9c1024d0fc61ea88168167067c05943eb833a25221f1c3cd16f904ce15e813287ab057c1f143a98b26177a17bc1bd07d50b0e1ce9502856b067c6d6413186822452091c51d0fb103e60e48758817f1bbc6754001800202fc0914001817e00045428131017e03e45418d2f04d7522c53c4001800202fc53040f9817e03e4091ca8d004229ec4558a8481f3576409840bf856a04c405f80010042048c07c856b0b0e0b0c17b8891116e09aa17bc587112225d2161c56b0de607141ea82f7045a1a7c5868843068619a43c48a57020a0b0a07cc49301f1048e15a83f1075204c415a802107f2116ca4581230ad230740d5445b8e360e5c4b681bb071a0edc9e0933512dd0fe60e2948b12ea25dc697896a87e30ad409895d9075325fc1acccd515dd03e607c856b0de60ad42c3800100420d642d18803107e) (q (ReplayFast.packedGroup 6 0xd9e1b39492888f0eec367844688d315b42344001800253ba093c001024d14fe00087788a7b0004677453b80022dca29cc001177d14be00091b089e3000451f4031800200c2274c001270513860008db2897f00044e144a3800226ba247c001162d122600089cc890700045c3448180022e9a23ac00117a911c60008bc8888b00045ef443d80022f6a216c00115ed0ff60008a7487f3000459143f180022cda1f3c00117e50f560008be287a700045af43cd80022eda1d4c00113710dfe0008a3486c700045d7435980022f02197c00113ed0c6e0008b64862700045b7430580022daa17dc00115150bc60008ada85d3000457242dd80022bca15dc00112f90ade0008aec852700045ec42858002258a141c00113bd09ee0008b9884e300045ce425f80022d1212dc001177509660008bb284a300045ca424f9522545455c4245836e4892109c21320e9090e12182250456307a121cc2f044634da11dccdb235d08e647e837f052108067ef82011d7908d61b292d4845b0004560421b80022bea10cc001153d07f643d824f04a63b420f8c001159d079e856912f094507963f0802883af000455841cf975a1ee40e181cb83962c8434e8b2483971a7c13d41c79a761a5c3ff8c7f2221071623d931a835700045d786a317d906a600086b912b905e60008b6b054a273209ec001135e263ca2c89d8826f1adc32887a4826b1b54099c7211d2a03bc86041158b2e23ea085c3bb03fa4a0c0a140b7874202da02cc059106e096a079c33301e31b0c1d993f6816f0e3c1e487490a7a293a059c32f03c60452026c0011792303c59b4027800250c2010c00125a100765f480018002007465880208003007401081cf000202dc4bd83c30b36584c013823d077e01344b680bd12de315c42a87dd12ee330c2418974809b007401081cf009a25fcacd8001016e09644bd404d803a00840e78027078625dc2cd9613000202dc4bd88dd167e215429c8974804f007401081cf000202dc4bd8027009a02cc013804d003a00840e78001016e25ec2c0897f12d617e41978979052609da059c13d12d5009e00e8021078655a2010c0b3004e03cc08583b70ad60074ac5819d01e228540108695047a4ad45c1865707aa217a078c01d2b160af407885850ad61bcc2a7410b803a04d40998a152b1603c600e81cb0de6042ca0980f0826b27940f8857e81e7009c835801c81e320bc3344027816615ac000802701e24ff424480f3103e2a8a085c22d12d903c60138001016603c437980b70cd2150c02640f180020e542b5801d01e2259c3798001016e19a42b5810a81e307149678b4e804f02cc3798001016e19a42c0856b003a166c4b8860901e2009c6618c831549009e0598971003a03c45648001047a166c30483bf11f21bcc05b86690ad62b1c22c8135154a0e646738d7d017a23f416e8291109e033406793150f9a31540134135816603ce00086f3016e150c33440f1800202cc37980b70cd216042b58971003a166c3048c83009902ce00e85850166072c07889f915a20f9c00083950772181c63883d71a8a4b3c8be86c3062a244c5618ab3075a0ab40e38d5904364e7442886a302522a843c7872b15ea4acc11e82f10dd211c410c8623082e14a456e40f1816600742cd80f10e12534c8f040f1800203c4015c71b005503c60598001016e00742cd8609121e03c45498c69167e077411e94f9158e00fc59986c30ad228ca078c0b30b0a2b244a1853b0b9d02ce4bf89712bb21c6c1ea8951000200ae6c685f6804f08f41cc887f1256098a00ec01d0042009c015823d016e02cc1df8137017b0e64681813f068217ec9498d38816702cc00e8027017a08e440c8a66816702cc00e80270ad6199a05ec01d0042009c01593fd0b36514c26940b3803a0084013823900564ff40598a7714d201bc7a483a7141e06a2059c01d004200ac013823904de50f405984630cae334c2698ac312de220c05e86268167007401382390766008415e84e919bd01be37680b303cd00762c28135005603cc037801d04de25b444d89e714f60c4c21e8ab302f22abc1d485a314ca200c403883f0e8e350434b83910df60f5400e946d283a2ab455194a1223a2a9c05d80f082f3007403789e707aa00ac55584e312da166c2498aa70a6624e403b8411011639c209ac01d01e600aca45843d0c8a01bc4f383d51012181432b8a65154602ae66980aa81e70074552801d01e6576c55940f3803a01bc4b680f314f60a9c32440f3803a01bc4f383d50056191459f859e80df000405b823900de007411c8aa5074e03cc21e8cde81e7007455283a7047200040158cdf0ace0a0c556406f872a08d200ec0f3003a01bc09a89f912fe2b0c9e888550fba11d209ac2390fce0c1411c401d80de00740d580f313f20f5409a8179151a25fc2e5933d047505e64fc83d50b0a00ac3228179033a07342ff80190176197c1228aee839b0e5417d92b4835709c409a417992fe0d6453b4135826a03cc0bc825f04a2577463a41798b0a03cc4968ad0826b03cc09a41119916044209ac23918261f9c56840f3826a03cc0bc83131a5a27a20bcc001016e04de36a8c33047103ce09a81d7026e1694400880d226e1eac63a80f2826f04dc4f481ab0c8d04de000839d04721954609848f1ab22ad209ac135291600aa09ac88b02f2) (ReplayFast.packedGroup 6 0x16ca13dc3d5054209ea21fc0a3013d10c666e907283531c840d4441f89d2122414e84a288270f5413d921908e906563938407007606521e5c43f23dd0ebe1cc8bd086fb0b8c158834e86771af45c08f8702da399a19ad07b2106139c7d641639f4a38840b18f7a865313e420f42bd9ac2121c70e81631f41031e063914b16390aae1a088de84d712743f8410d874e0432102c335040909262ca852111dd082e2bb8c1683bf0adc208842c820f141c6c5856281f355e471f40f7865210c204fc0f905f603dc04f8a610b2e077c53f88ef151a308c094810713c6082c34f82051512504c53e83ad0d8a342445787132a161e32102c58b0d862d520efc3a7020e278c07b80f905f6027c53085970fe612545468a830ae2463442487ab0b8207244b4410781f20bec04f8a610f0629f408385e514f2077c5468495150615c410241df813e298417d80f70f31041e54480f9013e298417d878314fa0ab42cb820b299a04a461181b714fe0efc640959312d103de17d85b101f2027c53082fb01ee278c3c18c630a4229f45438a8904d61b2c2c5879114fd03de4b480f714fe027c53082fb1846057c07c82bd03be2a1c090826b020e504c2808a7d0d8a3e5a0efc09f14c20bec611812901f24d2c5448cd10416162c3618b55151903de07c82fb0392077c9a580f683bf057c07c82bd06fa2a1a089c4671e1503e64b481df151a2a142c7811314fe027c53080f92b26092454494130bca29f44f181c910d9092604f8a6105f6165c08980f92b260efc0db8129193602ec5428a7f074e4ec4361885110a61fb43968497075d03e617d80f9092a2a0a07cc11303be2a345428a7f05f6027c530859707ca15c453c82ab077e1eb454381b7092e04a454080f913c6149c091863b1511077e0ef871905f5077e4b4811314fe29ec17d809f14c22a142c781df0392278c3c18c6314fa2a1c19186c527b6213c428883f0e561edc5468577073650bc38341df950a163c0898a7f074e027c53082fb04922a3483e886d14fa1e0c4f1833b079645ac3d08a87226e4f7c9ed8a890d7e14640ef424985f6044c53f8a8514f615dc1cd87070492466c3548a8311da0f9453c82a9022629fc53d809f14c20bec06c8a7d0f06278c6278a8902a2111a155c11314fe0e9c04f8a6118161a7454487490646504c53e411394f6044c8998a7c82270bec04f8a6114f6104c54486c30b16321c611806302520ee41d68c5710a21e3c3f6872b22be2a1c2b9811322fa278a089c2e70726057c276886b16c2056424d82ab0d2e044c1718c7709bd104e17d8413150e110e38f934a8827027c530941314fa31c44f183b9082611fa218c6c5075a1a743bd93450e6620aa209c2fb0e3a2a349c5858f1509082e04f8a6105f60cd418e89e30f0629f2050c2b104164f2a04fc0a1150e0ecc4b4843105f6027c38c8a7f151a070c45c87b70b4e45ac53e883d10ba29e2050c41305f602844f1852712d2070c1548fe48863110c53d809f14fe127c704843112d1110e04f8a7f074a02844f181a305f6110c29084951506127c4b484a10ae6125c3fd8119094e332c5408a8d09b21a5c3598a850ae2460c2048591018634540759537007637d2250c2fb092e2a1c17d80a113c614844b484951506068c54083f521de101c54295371ec1127e04f8a7f038625a2221ca8912d2027c53f83a503864ec442b87ab106110c63d0913b18de2a12209c09f14fd0df609094ec8143057c05040f798262a22050ca8505f6278c0508a8912d2027c53f81bf034631bc06187610e8e0df428f8a81055203da1bec96913c60bec24b8a8100ee38746828f228143027c53f83a50cb6551a04fc2fb013e2a2424b8a81092a2a144b48a83018633a43968853137d027e17d871f26960bec38f80a1076e027c8be940706f90ebe44e8a8084d70bec38f8a8704d60ebc53080a1076e522ca02837d86fa2a321d7c2fb0e3e2a2461183b919a204a4a028a8d14f60e3c50f426b95122a1c13589e2814329e41d782fb150e02844f184971502104c5468bf52bb2502c31a8a8314fa2a142c9856d07ea1b1433293c30f8e1c5a209c2fb0e3e0df41f7c34510990df6543869d0ade1bcc17d8a7b0d722c3488f85211511028617d871f02be0284546859306f9028605082fb2bb22a0c53c81a3150e125c31980d71502110c1fa8f1e814306f44b4409f85f60edc4f1809f280e2a3204fc2fb150a125c54089690186164c24a8a8308b20ecc0de8d310ec21cb42458413081e4e54330866300ee30fc050809f0f8a1d743e68765033622342b8892507de2a1c388826c87df0fd424f84a127862714218437d950e278c379869d271629f41ec8a7b02421ae47ca426b893a0bec38f83ef14fa0f6453d86a3124216741358a8c864b0bec0d0c1e303ad05c66708a9681bb1cf47108ec701ba3c9a0b7c42102e205bc703417182e231ec7b5419f864a3ed2065c1bd26f901961db81a1033e0df4065802500ca1594146437b981231f460881631921036e48b837b0012036a2b2c3b706d63e622abc71f26bd0dee48b94c1195a155a144c37b00060b6a142d22d091206fc14242878daa3992120c395288d06e639086b90a7240920a6c33903e102e615882410bf604fc8a793ff28261efc0a68551019a0a2430d82872ade06e405c454f8e1200c22a1c33b03e1))) (q (ReplayFast.packedGroup 6 0x3dc56c81a304fa0414a1e8ab6820b068c13e80f715b2045c56286f305e20ecc4df93bb0d86213c42a913713da20fc3b18343169600a4094810515ae149c0c98119154e0d7434f9014820b03dc56c86c300520dfc37984b50db60ffc9b5919d020a2a9c1c28cc481ef0bc424a8ad312e603dc08b8ac505e21c7c535827d15aa22646878a95273e2a0207bc117158a0bc4a098ab718e227b407b844315ad03de08b8ac505e2308c09480f6822f0f0c4b9811702a209f4177941327f6179455b8ad501762a5415087b082a325cc18c835902a22adc1388a6b022e1bcc8ab83bf277227b4190810d0b1e2b5218cc31915290d66272815184e229ac4b986f322ae0bc43c189ed15aa163c19b846b021a1e8c35f883f02a10c6664f8ad482a30bc41388a6b022e054444287b715ad09c64b982a9276a1e8489d8270822f25cc379915715b20c641d3858b06b2045c5358b31287a2a5455b83bb047a53d44a64117822e2b4c1ac803315b2162c18c897315aa0f9454a823d182621b455388c1156d045e1ac8ad9063225cc56a8c9f152a330c08b435995b20c644b9809f054e1b0c3c2431987860bbc178827d0b2e453c55b86f322ae0c8c17dc3c305de0bc413e8597229e2adc4b982a903a109c64b98c6f15a906fe0df896683b3118431781d884b31024afa840684a31b545e6802883f345342fa880b098a117420441e185f60064305402786660d6200cc395259e00640f08413004e08f420a84931735009e11681e1121631c41dc821905760e5414f81f907ae244c128401983c20064ad18c710772176401382590826351412d841109021b2c34086d50c46441200cc395259e07842098c71004e08b415d8319003209bc14f81f912161b54128c02120e100661dc80331a8a06741ca8251047a10541c180cf0cf200646de800d17f5094613882510d8e01e431184110dd21e7c21741e187fa009c0eb833308260e5438d92cf043608b41458c5f0b261a7c1c7884f273a1e1c10c81e12a01009e9fe82bb2b4632e410c829f043208b401387b1056d104e1ca935f04320e5499a822d011a0d14a7481d707fa164c9ce42bf845a0afc15d432598e214fa15fc03103ae0a2c1d682b70b1e1c4c457869f00b1097e30691ce84bb14840c8424398de0ada0f9c1f1045a0adc1c5880e81b308b40fc821880b30364197821b05760164192802b03e508fe14f821883e70aec1d481f28407075c1c381f083e70aec10d8059048614ec192865503e6099c634843d25b24c8c1a490972122119c20941f38a7619541ce8cdb29f207cc0ee8265040608fca7583490e9d07ce29d865525b200fc12e92f903e60afc2df85bb024a1b4c1a48f812136424484c84bb04bd10f61a48ee2864b090c192817907c602d4149809f0dc64a0499c95b72a5d0c9604f8243052602d438d83972a3a0a941928ece87c70f3405183d284873634018822d0c12090c32a86c5087a13a41f1443d847a4c5420a43e3843207e416ed45d056d090e018822d02f202d41498243121e1b2c36a8eec848705e4304822d0bca4fec10c94030d19016610d95d90576016430480310a76090c8b883490a7e0b74a6a828b00510b768b880310a3a129c16e81dd01ae009c78e42dda5b24c748d442438576086c02c95d90c1200c429d834902f23f7a081c0791cc90166aec83e303ae08b412182a9056e040c16e8059121e17940f38218820757640818209121d0f8e329857d2bb256cc116814d0d2e0cb61d686c5056e163c9fb428b8d8a08b212fc6c50879090eaec81f0818b1afc01081410b3251042894027804e123c062825e848302d41498ebc83c308f41db839503c2099463c824108b653e466d80510c2e54ec12183831b7a24d209ec2350515036615d83e3027a07c40af870900620cb424080d904b50cb60af870900620cb44a943e3827a0ea615481f082f30aa40bc4313816a3aec149c43f0ace0c4a142c5990b5504f609e821a850700c415d413d827a534c1fe413d82be068c14282830c1604f42c98293097e0ea429e88ba8527522c09e95d9052618fc36283e328b2096a149c475090635b43b0872d2a2a0a4a09ed48b034600c429e813c8507111414181bd006218fc1ac42858ade1384238815f03460a1425f803109020cb46df44e18346057c2b582850ade11c425f84e1006212042e087a1227631bc149456f82be068c1428c0c8ad71c6c10d437786ee528a2b4c709229e18222a0c6c316c5130e43b809e88c746dc8dc443182ce38021c6c12109864d321bfc5bf2c010d766a8926e858b0ccc19e837e84af0bac99c8431058a083465342379aa220a20fec1210d7200047be41ed83fa529a059c3bb0a81028e0eb80b3029a07c40f182a7071a118c12380b501461a8c16e823703da095c3b9835d11c502ce0f8838d0ad21ddc3ba87890f4602ca2b4c1e3071a028c4668569043108de3bb877103e20a9c2318247016a028c0f6c1e3048e08dc0f682f08ad305340f881e3054e0e342318247016a028c12b835d0ad2178c3d187a70f0e1d1c633884505e21a8c16e81ed8a5207b47674569854e18242f28c81121d159e15d80a305d1127e123849f15a5159625087968a0f05b40b38f7289db38140b08e0e89470e641ce8d50894316e4022913e893f10fc4b9448992fe25e407b896e890f523c9704447a54a) (q (ReplayFast.packedGroup 6 0x8240f841df862a01cc1a0834304060aec304825106c60fe415483a503be0f1a128c073068607c40398343057618241fe8243074a44ec128420985525512039c073057506860fa90fe80e7068403981f0834306840f9c2a503e506861a280192502063481d8345034207ce00c809e80e708b403983a105760aa41e181f30412243c9fd85e50176086406c827f056d07ce1e1831503ae0bbc0f9821a8487090c1fe407387860aec3048031069100460398010884f10ac008407980f20042038c0710021109621480108847109c0084413884a0042201c62300210ec61d8840285031644140431b863643e2208c50709d909ae1d3826a818f164406340bd877a02f2162c449058906fe0e481be83c3078430440f9a63603e2206c15f0d7902861a080a0853b0a742f0428986da0a22201c58914b10ffe2c58a1c85030ec414043cf87760f3a1f7c3bb08bd0f460c18900870717ac4b041f98ae6165444284a7227e186426c91b9001207e21bbc5ef0c510ce692f84a714590cb66a2890f281219a2192c2bb050645f4918431b9f72139c88841e583ca3e82162c1270a4e475a142cca10ac509be2ca844680ef01dc008425b87de067e04f8323043606661748d0f056d05be91281bf12e1055602e947f108205520b5c19902b6049a0b2c16b02ca05ba08dc191023505ae47b819e82cb05940b58dfc8007000c8e2931108de471a0fec01107a24012036c06d002107d6208801083db14e40fe40ab8cae02aa0efc7a1227631bc12d4135877e46dc231893905ca3692081c6c312f500060008493002103461b082a70a81031602c86f3029a0ce2000c4950576040c14284230002031449c82e50c320344638834d00f24fe4311828b05890346062842312720efc08193b903bd031600080590de60aec08183bf01a204d41a580c503da04cc01441eda9fa0d2a09ac2bb077e00c438480c504de04d2068c00100b20aec0818423077e07b48be807927f20a2c31181f50b3206dc1628b3b01a24ae473c42c58d023a1a0fac4230daa14cc73f41ed862a0b1434f81d68003040c21183bf03ea00040f686d483eb0efc49c81ed8b3254e404541df8576153c1a5400180b21bcc0818285019e0efc000872103be0d2c0c680c52241077e15d80310e1234340ef4001884600048be808a80031bcc18a842303da0004042928b0af2100c0fa91a30d2e0b16196822c83eb1bcc3348021070507b6379818d018a34343348caf056d040e14283bf020607d40f693b9092a0aec02c814d0de6006419286690daa008415b8411214e03bc0768e7518863bfa0f6c1ed0205000629a86b9024214e40008f8c83eb040c21183bf12724ee40f6c327092a53141624103850a033c21183bf092a0aec02c86f306ee19e4340867f07fe1c84a6292b524360da4231828d184e11ec0fa81ed1b6e0c6c30d86c502050ffe1bb867f0cf21254142842300b21bcc1df8721256a486c6218369051a57fc0f6809e86ef125415d83770bca3ff4046870883bf008436a872103be442a142c3bf10760a1219cc02119310a161428339121e108c49c80590de6008436a87212216104415b4339850a108c49c8339190e0aecaec83250cd2008436a82b708223d4c07390a686730a142118339190e5764334893900421b541c1c2b7084614cc6574339877e0ce441d82ba86730efc19c834b1076153a19cc495050a01643798382864f0cf419c8327146d0f8638c83e087f7004467291c507f501ee03d801087eb45dc0f843838e4214bc1bbc02117f90d660eb8c1303e10cdeaca801086471bcc02c82ef057600c489981e885df0e6c37682ef06460d041de8d0327fe04fc04a956b06ee0352191c6f300b10bbe15d80312c2607841a282ef0643333415b426f857600c413785e52c260d14177431987ea004217dc0970f950bc62c586c327ed03c62c680f085df531410c42d1875a228a15ed567049109f61a38e1684e3526ca1942518f42178a124d11f22261b74890420b92da10fc55441518832171c2e2815082eb427c79a83db16a642aa027c04f12cd05a67588dc502ce3aba0a8d1bb002600542ea411b857a049a08bc42102de05a408d40f78242000407b41058aa616ca07bc1271eee02be19b833106c50006197800103ad004617880af15ba1c6407b8a6b04fa0bc40578add020a2b1408b940b13da00449dd8ad88023041456282f1015e2b7408b940b07b203dc13e8010822f03dc53580af15ba0bc40828ac50766164c2bb9409033609f43768ab704a21b142ca8249269600a42d989ed08f22b5c28084f523e204bc0ba8f9f1922158c3b284b70972115c2a2410581ee29ac13e82f1015e2b742bb8117020a2adc1288c0d273627b208bc0f704fa0bc40578add0aee2a9c6098ad9273600469a5801117e1041607b827d06723ff417880af15ba15dc1cd820b0682466c168867d01160fea07bc2f101ee1e0c55b80af15ba15dc082939b15b21b1c6688ac506460e84128858b05f64fdc1c29540820b0bc4057871915b903de17880af15ba1c6417880af15ba334417880af15ba0bbc9c7809f01ee02d424f8eca81ef125417840af822e2b140828a6b07720bc40578aa707261032057c117158a0bc40828a6b184604a407b8ad902a227b43c180af156d054608b8ac505e204145358c23025203dc1028ad8820b) (ReplayFast.packedGroup 6 0x2d441a4811507324ee40a093fb06e238c4a4d93be811300bc24a87830042125c044854907da04540be80b501d504ce017884d02661e0c0108114826714848c841158daa044407780e701da17c46ef8df301221254a4d80b082231b544d1802905420d82075c0d11c3a03ac76140d181de03b46eb40cf8ae6129c9cb82fb0ac500fe14d809e805f0084017801909d100be010809f05360862010c3bf004200bc9dc803f109a522c48986aa807f00bc1df93b90f0600840ed402f8bca008429f802f004204fc9ff80cf019a00fc08a811111e200ac0c8403f827e00bc2f280210506522c1a183cf02220d7429c9014805f17940108283005e04fc9ff80cf019a0344294803f022a0064a4583cf0a721ae41bf8ff903de08847e54115850605e40dc86551a520faa01fc0d10a5200bc8a78551027e0084141818b068648440bc81b90f8231a401f81dc81a300bc9ff80cd019e453c2a38551027e17940108283077e14b42ec88f102761f04068818d0686243c1548079003a07d470d40d1831e347401a803b09be03440bc948b06ba0f3a068c36703ba0d74186402f804200ba062c0c52006108c80440c5884a109c7ff402f8bca14fa010c0ef01ce03b42f280d1027200840c2813f005e006406240218272034407680ef077e06cc08a85e500b21bcc00080210daa0c0c05a953b003204ca181d4dd1bbd045609c80d101da03bc08a83bf036e151c2a881b3019a033c2f2801922fa522c1a183cf299e0dfc921830303fe1b441d2818f11e24ab429c8ddc874b062425888cf0c5648ba09cc0d10bca03b407380ef077e045400c917d291600bc0d9813906860f3c0cb811103260dfc8ce8c430a7257a47798451247904e600080210daa02d4784402f827204fc00080210daa02d46ef8ead005e126208ac3a901a3179407680ef077e165c3c18115036e034436a85f1074a00d473f40d181a205f41df8597036e04543c185e501da03bc0c2818308161b5401f82a906c239941108e3681a3125406843c38b620232068c0b50b2e0efc0db85e50f0603b4077840b0fe619a41e18dd703022134068440b830a060c42686d5121e1b0c6ef43c3816a165c1df81b709c61e0c07680ef0daa0e966ef81831e110e8618c8be0872311cc23040e381c640ea18dd26d02d5052e048921f02960352071d0450742113c715839100ea0c6c81e8233206e251c21b90390926049c29181851a8a3f047d380e309ce3cbc6ca904287230e4415d406381ae03540318c2287430c6c201903c872316c482243358012102a18dc68120890b1e53681c312e9094624b807883cb100c37441df8722027a0c3c3c90f42134415b4073846a46aa02bc6790b6500ae0398497002f005c1a2818700e606046118343031a1c7c8b6849504760e1c8f780570b66244c2a882ef257e077c015948b17ea19f40f2897b1686247c5f38e9c83cb100c18d41dfa3de19a435c81de80af005c039818d03021c7c1c391ef068a0d0c2bb85730cd21ae402b81df83be22d42f684c9082e083419a41df8e3e092202bc18d0302005c039871f070e244a00bc073030e094400b8057092a0b1a02bc251002e00ec043806100ae01cc0c0818d121e079424a83a0802f061c0c6807300ae094421481df002e0f0c1d244298ae64afc2a884a70b6647bc34080f087871fcc9c785532b6a2604654804f1d750e9612881df002e015c0398181031a061c2148341085e10ac9cd83c3092a08ec33f92ed074910be0c3818d00ae005c0ef842906820944039818103f210ae48791ef0daa0792214c6b9112e29c21fccdb127350f0eab18fe4874b013c05a8ec281e303c480743a186fe1022163c03b04b1005e00b82510346015c0398181031a2b2420182c703f24e6c8b689710d02176a163cac923de2b340fa9006802f09440d1916d002d03c680384132001005e128801723de03c402b83a10daa0d04163890e8743015c0c0818d03ca243a00bc0f104a2015c0398181031a125411d81f9273619e433f80170a26018482486151fca04361338b50802f4a9c00b828f12d503c612881a300ae01cc0c0818d030e0c54086916d01e10e1e9cd81f98a9236c49a386ae81e316543f98495074a00cc3c581f91e46030c078410d921e094402b8315031a16340c091ef03ca1afc36a8ca5021a0d0406183871555094624b807281e32ba48b58aee80af01cc24b805700c2021c039818d01e215cc6fc84a723dd03c602b825103be06040c683df00c2021c01a803b01e20e841e18a6c81e30e844b3405784a2077c0c0818d00ae0fdc1ef83f912ea03c44b343f987f2070c0788ac687f329a453682a90632427a1efcacb14e2070c4bc43c386323bdc06f916d1e950e861fb83a112ea03c44bc43a187ee070c5638acb01e30c647db916d18a1015e0ef8181031a061c18a805707be1374487869701e2100c375882b226e4f7c53440f1862a03c202bc0730ae609440c0818d030e00ec12c916508124b4c8e28ee12866015c66d85510b6616ec2df890f0cf21b4420b8267051e2d42177c03b00ae101a07dc2ef038603ec56842ef92f21a744bf40578ae6015a082c54b020909fe152809e83f316540fc939684a3125403941df83be060403991f70413125ca1941df830201cc2cb81b7077e526c8fb4073862a01cc1a083430576080c0ef9413121e))))) (q (q (q (ReplayFast.packedGroup 6 0x2c2056c28301ca05e408084f1001e02b40998200815b13c45fb80ad007a05ac09380f70842146c48340e5883e05e411e8101027a00b4072413d882a48b2072c10109e2003c78e80e51c2e04ce2278ff28203042c24b800e805b042c1418346801f00b41a7800e81df0c6470c40a58872016e33b828e801f04cc09e805b014a00b4080812700ee385c07780e71bce003ca4d9222801f165c048812700ee385c0e483bf048a02c40508ac7120e003c72d816b06321464565413d814a00b4080812700ee016c9128e1682671264080c0a500b600b424a807903d20a0c13e40ef81de03b46e840a5805a0c9a02dc08b005b0134010805b005a039c07680d122da3a8a016c02d009a016c075402d84fe042c010916d0056013401a805b014a0404339867d026606a469a802c826719f48b690492bfe21a4099817e820300848b6804d04ce57fc09e81331e450296052827f031e1254133810122c906a663c836523550296052827f04ce063e24a91c4827b21a411e813c80b7008402d899b092a042a02dc10b031e016a0bfcf4b1e9e104c7ab405b80b6013407280e71c3904ce154835680b7042c026805b092a336c03ec07d1e96109c2118f57237e3d3a03ed309102616ec8dc8f57084a3d3a02dc04d1bd900d6085804d026603bc07380ed00b605fc0d481ab00fa00ac01a93a88357370c015884c82ff06a402d804d2886008490f916d01d5016e09980ed01de0134010805b02fe487c0d4940d1bad06a624b810a82ff016c099810b092e0134a06807c80b7016c026810b026603b407381c31d45016e085804d0042016c0758009248a0e542ab80d682873c0c77b84131df904fe7a88f6308263d32099c10b109a00ac085871f092e01e4713410b83e60ea205fc28b05e648cc9e3404d8042013429585230216243cb0980be8217013429581f2809b01340f9804d07861484085804d0266244c61941339a8a19a40468913280e502c01483b71a9d042e026810b031a0f0a085c0ed01ce03bc02685210a4e008408580c5092a04cc6e19537149a101c09dcdd50826374a099c1c519b6266c8dd8de9082637aa085c84d068a061438f85210b5a125433e95d5065a244c07980b51b8e37542738dde81e7539c1ca83711a7903166f78dd9092a266a049c093072101be062806e8143010498640899e421094792406f9c32387c2098e1a809b01bc09f82a90042149c290890f009a04cc534858d01e62a92026c06f00420aa409c852707be100c290890f01de013404480a113024e3c67386c32ace46744148e8681430aa409c80e709de2ad41528341013e219c27e4089855204e407380a1054a0222050c021055229a2044c4ef013e2ad41cc80a080df0134044852100de01e40858e170682076a085c22f042a088470f8e1324d23842037c0890a4e01bc026810b026704ec15482a502661a8c9c78b5a82670a94154938f16d10226037804d02f20a0c044810b05520d8c34f8c6d07cd0226141806f009a0224085c0791c45022615481aa80df01bc20f8179047a0a0c08586b901120b0a085c06f0a3a243c05fc28306b102261ce86ff0f4901be2908527009a00840378b5103b60eec0448341017e559c41481b302fe042c16a924e82170ac49948cb3020354dc86540bf85620d040a186ed073610cc0ae93291ab90226487940f0d724d0c414871901121c0424a8683016a3b6443b85830415022638c85770dda0f848cd878b016a23b4865868b017e0ae42d48095050901be293806f271e1ae2037c5210a4e0134010806f271e559c0ed834124de0e6415880d7092a432c3c585ad0b52336ca7c81b1040e0094187830b01260dd4080406f8a42149c0379567011206140bf828909a6076a037c06f03b5022629081db09a6580c437404d8312060c0c6804d0a4e14840d48089021604ccab381b30876021c00981b90387125466d41b9988a16b42d48d4b092a36ac35a41b396a2076c937886e82670b843788d1d2bfe04cc1b283991a6504ce9e581da81130134290802122da100c0c780ed01ce243c7528133104602220d4c04d0a42149c01081a901ce03b420181b3281e1ae4414938f22da56d475241b3921e45b40d981cf271e00bc8f795b503ea3a820d9c18f1d5506a602685270042042c35c813b035245b479541a981c23b240c7c495047504ee1548bac82170134085938f16a1042e02685770dda1484293818d0306008409d95b5188a45b40ed810b0776021c2d48495001600340ec85630d1e12cc349830c82770e7445883bb03b501360c68021083e05e411e813f0276147448784a502f2107c154814d05060d8c02683e70d3e100c1dd8ff91fea22c42518828827f0084304413b82f2107c141814d02760e7445883bb057d04ee0c681a8826707d40174115858e2b1a044c5b11ea900be53781c315910086010802f0f06022408a852b0a4e1484188818d0daa47dc61180bb00b6243c08885f101da522477a83c5092a46ec1fb813f1df207d41d08be4822b02240178021026604546434133827603b40738089026600bc24a87830daa17c4784953b1ebd062e888841321d904fe77f953b1ea504ee099802f0f0600840884139853e2a4a099c02f011200849fd8115a9360822044c089026600bc3c1859700421484a2083b902290226099802f0f06008424a80890e3e) (ReplayFast.packedGroup 6 0xd42066d10d21f6109473d40cb9cea109c87140bf9c4e4014211900c817b3a3c884842321e902e673d80b7a1d2109c88640b19cf643a421190fa815b49d407e40ab8b7a100423040a382d205b40b08dc68133058c04c816d02c2383204cc4311ee1020e3e1911c80eb00042d680010b5e15d402c812700ea4064a0981be80eb016403a9413226648944b84075800216bc00085ad203101660008521028e0d040fc819680630c64877401d8a8e152400e4021a37e0af48dc401da44e143200cc5e70c49000600c82bf000207c415d80190062075c1ac94f3085a1e8489d94130485006615d800103d2584c00e81d70032086415b800103ce07c200ec00103e20aec0f49613003208641d183a90646086c098838b045a0c7c0c3401980020ea42f2842d0032000404181f0803317942168019013e08f400083a903e202f404c401980020064116801d03ae0a0c0f49613068202e200ec00103e20aec15383a7003208b41c4814d19020f2421687a1282644ec15d8001048607c200cc2e700b20aec00081f1054e00740188018803b00040f882a7071207a4b09831f03a210b42f280cc8033075c18b869f016d0006010828b0576000410c823f01b20b72000c0a30032000441e9137004208b49a982b68033028c1db8021045a0d4c1aa838503be0f5c00c8315065e02ac1fe80b1017d000603a809f256a0c5400c832f004208b414583ad00020ff405893c70b26214442a878f0ec60bd40d681f711a50006000801c80eb01d41fe80ab803a00840004075876e0084116819b00ea0cbc8be81d7055a0c7434f918d23f614dc9e3879d109e092ca5940758e6e0afc010c5d1004201d410d4021857644cc0eb80ab065e0064010914f259e027c2a38553072e078c10d80e314320392055c0ab2bb20072055c21b003a0aec065913303ae1a7c1c78331015a1f8c1788219105a0d6c05587750f0e20fc160809f055e095437b40ad8d3e09da03ac3fd076a0aec19281d7015a091c00c81e1065e01d407a821911320ada07ac395076a0f5c00c929d047a1dfc1f782ff05f246843ed8c11039903361908218815b1bcc1da832503ae1a7c04f80cd013e0ed419281d7057609fc0f180ad01c60d0c99e923103da0cba066c1990575032ea09842c816308b409783fc815f049c24a832e815b038c99c9281268626cc72a82332169012e1db823d072a48e46b880652a6e45d413182cb274100b67278423213d009e854909f0826428a00ec499001f125c249800f005a009c0258127003a028c10c91a105060aec0eb82b7071e1a7c03a8d1327661d1200ec01d014701642e8821a803b0a0c15d878b0de6028c1ca823d003a22240eb813718c1028e18982ba809700b424b8019004e003c15d84930625009e016800f092e124c02580a300320aec05a8293056e02b402c83b5068630540138ee2815b006415d8293016a1bcc0568d0f079a1b8c34f93431dd502b600c82bb03c20f4c63883330cd23b8c36189131dd9028e02582bb0c160ba41dc8c150436007407280ad0195012e15d839322660164025860b07720f7433c80b08097006412d402d892e07c424984970576012c17481e9015e00b4051809e815f125c15d800f009607a4304849305d2032c2f2890f010615a42aa84d3013332040eb408380b208b41c587688097125c24982e9092e07c414182bb056e075c0418219053a012c3d04083892e0aec00782830926020c05781f10146027c04c809d03ae31a410d91a127ce1cfa04cc1d7056e03d410c8099019902be24b81f1092e124c174849709260aec0578283001e0a4c04e81d706560adc10183a7078e1e843ea9515043231a410d91a1123502be041849705060aec24980af01ee0c1405183d481ef125c141849301060aec05783e306560902057c4970506003c15d80af03e20adc0eb821901eb16d4397829c815f125c0078283057602bc066c0f50e8e1e9c0f881d7074e178a057c49705060aec04cc0bb040607c415b81d701860cac2c783fd0b92197c1fa4083892e0a0c0078493024e02bc7ef849705060d42016c19f0575007614582b7045a075c34f858f05a1003e016801d0926125c15d810b024e02643848283019a0eec0bc800f015e08f48c491ab1ae254dc04183510401033615d827b01970adc1f2821881330ed415d80cb0506026413f8639047d026615d878b04fe08fc1ca9239019a0262065c2bb0216182c13f823f015b53a433892b4805b125c24982bb0216049c05685430e120a0c0168058815b125c02c801d092602b41dc80b185760ba415b80e507ca539c10c867f11e646aa056c49709260aec08581270ffa0afa00ec01d0cf219cc249849701620aec0568059273e0392056c2bb0f1602b406540e5856e0ba4687809e819709fc15d40b1892e08fc15d40ad872a334c462823d11e6228200ec493092e0aec32f82a90216049c00e800f07e2030c065402d8de60d2ca2a400f855207c4154802113d609fc24b8075001e02b40588021011600b2058c19d00664562056c2a9027102460108091128a04e2048c02103d2008404882a913d5024664d80cd001e0ef42cb81b72826243c0ce82a5013e4e3c048839919ce043a048c1c915a204a41028aa4805b0d442068e5f0b62399a007c00f092e0404384802d01ca040427880ad25860804048800f0926)) (q (ReplayFast.packedGroup 6 0x3ec0b183de80030304000410f821e000209bc1370001079e12e800082d305a400041e5870e00020f1d5eb000107861fc800083bf1abc00041dd85de00020edd2bf0001033e067800080c7018c00041d7858a00020aac1550001074626d8000820b041400041cd84de00020e1c259000106fe2b2800083730e34000417d82fa00020d9cd5b000105260a4800083631fcc00041ad87a200020d5c26d000106a664d8000834f3b6400041a598460002023c0470001068eafb8000833f321c0004195a0ba00020c8d38f0001063e41d800082f34d2c00041778f0600020bad1f7000105ce426800082e3165400041678b5200020aec5190001051e2938000824b149400041218ae60002086c52b0001042e38c80008213165c00040fd8e3e000207bc71d000103d624a800081e716cc00040e38b5e000206dc5ad000102b62bb80008157427c2138e4e8153183c93182e5051d029e808816d1cf5020e00085550702157c2ad854d00ea16cc007810e80eb01d401980010b6214ac22785250922049c0908c3d191e05b466c4075800216c4019852b0a3e113c292844d0922049c03a83d90daa020c2f88c3881071bb433486c3005205b40b38c8d015a32aa03ac1270aaa0dd466c8c3d033205cc0b681b7127a357c64780fd05a6029c1808dc080d3115419b40599c3a401c211900080af0cf40bc871280970c6408a401d800200740198075028e165429085af00b200ac6cc8441272e1abc01b80570095016600e85af0a4216543c1803300ea051c0cb819106820d0c34080c300b2552403492a9237212542dd85c50d9e02a415a87190cfe049401e953704ce0a3c4c68b51039e100c85a40698a4206442ca86af066e1564712806880b314840a381970682030c0c8859500ea2214af584a10b721b3c8dc8495002600cc06d80aa80971564034401d803a129c28e808326960aec08595272c263fc200ec14700960004290939b07f209740cb801d00b21b3caa491b88097051c025800081bf072c5d687b901be0e2c34f835e81bf52b45de86a317f1031e87590fd0826443a061c2ff021102ee290800081571c9c20480ab098d01d600085210b2a00cc0a38075017615cc253888501864e5c36686cf248617a49a3926323722ffc2de84950026118423e8562817700042908033028e1ae4176944d09aa031a03ac0010e3200049a58075068202ec35c407580ea148493d40758a42051c1c3405780ea4e6c03a83410a4211040a38d990b2a1e0c158894100ae037ca54940c81bf1c6429084950d02065401380d701ea0f7c7a3837701ce1a744ba831921d5031e0a3852106823664289838705ae0b64938815d12821254340823b021a009a061c5210b2a0d040a38119272e366415540c18e32067a05dc5772735012e2908386807f003c061808b0002125402580b50186049c063803f017606f4865404b8002031c060803f801e000424a80c3024e031c03b81bd187e00fc00084950186049c063809d00960ecc2c982f7013d00fe0078001092a030c09380c700ee06f461f800101c6037c1da800f092a030c09380c71ab605c42c9803f031d038e0078001092a030c09380c700ee06f41d5812f034e1d7c3ab817681bf000424a80c3024e031c55d81bd14921d84396824e818f038c06f80bb0002031c38f863312d64e7c2ab8ed90869038e0008495018e0ed48998d5b280e25fc4ba897712da0a8c04f40df8002125406181270e3e003c4ba897712de164c1d98459025e06b43b0872d091612340fa866512f625ac9a5948b0911031e000809d092a030c093871f01be0e5402583dd12ea25dc4b583b508b21994063896e80970e54000871f03464b048ba86730095037e000871f01be038c9fc809f12ee338422c82970501038e06f800f00021254061812704160cc407183b5280e25fc20180f681c70004061834d1099037e000849512e9030e0798001109a00ac061817501be125438f80e3068a082c007867d26722fd411b897f0d3e3a4c85f822320c5037e05d809d01be432a0bac001092a030c38f80e3109a00ac1a18345001e03cc33e928f17ea08dc0ba803507d21b141288e5682eb082c4bf869f04ae52447b340f3801e000424a871f109a00ac0ba40e38002213438f8345018a00ac24a800f02e9030e000884d00560d1438f8495001e030c0ba80c58cfa03ca061c001109a00ac1a183450e3e12540d18ed9016a288406180e31b9e370c6e5820d044a3734a4880c481c706940718e9d1aee08aca488ee6834b08c410b82231d9a3a64a488ed48187000438f884d092a02d40158de10002213438f8495016a0d1476c8a21018606941118eb8834b0004426871f092a02d41a28ed91442030c0d281a9042e088c766926d1d6506a6000884d0e3e125405a80c304623c32061cebb034a3ad40c28ee48183030c060871f273e2a620bbc12f02ed067e2bb8cbc833305bc093418f80ee06f463940c7825e031a0c3c07b1c22387c1128e1482f3214439581e482eb0fec93182ea826343bc0988e8082d315cc29284cd0982132cac341378b6204da0b1c69d132105360e48ac6827b43d409cc5b1000104de874910d082643ea099c3db013d04c62119100805b00b4851412982ea3b92087c5af0fa103de2b8869f16f503d62d880f081cb258426385bb0156004c8dc40d986fa) (q (ReplayFast.packedGroup 6 0x29c44b38077011e2ca439d8b0e811f01dc077831910e9019606b808f072a0edc032823d1ae2024433794c6812308f41db94c50cde2e0a047c0d708b6464a02bc057028e023c057812500ee02c409c80dd024a051c201808b1d11023e02b80a3028e0494045816f012201e409c8e5880af051c05780a3028e02f40b780a3017a032c058812502ba015c0668047099e03dc0478147024a022c06e8e950402208420840578162028c05e80cb01ba05744bd858b028e0494045840300ae0cf41d983ad130e03640b080b9099e3a14730869f067e261206ec147024a022c0ae924901fa3a5206cc97b0b16015c1d983ad130e08148998984819b25ec2c589910766015a065c12500f502f6092807b02ba02c40a381250116032c0668147024a022c0ae80d924920cf405e40d9828e049404581391d29033608481a50199032e08480b1011e051c092808b02ba188406581b7036a0ef452686d5025903360db83bd069e0c9c14340cb8c42049406588210419032eb0780ca813704e404d40bd9d0e4a5c73040b9828e0494045815d1bfe492470140b18162057408140b18146051c0ae86c3121e19a405794d3037a29ca051c15d024a028c058802900f2040a058c08f028e0494045815d2492325403740a3828e049404581391c4d023e09c806381ea0574265808f099a051c092808b238a02f423f8125028e022c047815d015e132c26680b1238a02f40b981670982048405c803f03660f741b4836b0fa2074c05181a5033e0bf45d18097179e018a051c0b5009e028c0d3841b25761a0a05ec0af076a0ee4abb80cc8163051c0ae808f015e1334092808b016202f41da83b9019b0d340ab8116817b04948e28167011e130409081b307ba02d41b587d103a6130a05cc34d02e502c609291c5011e1334265957708fd023e26684c10996051c092808b0242059c0588127238a023c1a8834f01b20ebc1b5807b0fa2074c05a86fd013d02c603a8167028e11dc0ce816f19ad023e2668147024a022c093816906750116129809e800f0b7c1708399265d00162b182b306d60b8a001c003000a011404780cd03f6001c07a80b7024d001e05c80db02ce00140af816d01624c2c266846f000e1f4205cd00b084a406a05bc0f501b6059c05d8147080a101c2df85bd0016003423084b30fa102c67c884251f11029e07a80bb028e0714107408f8006023c05e80b0811f03d40478099a61247140f4408f811e057c07a81d6811f49ac09c8045011e40847c980e91095023e9848f0502723c42022c0f50006011406680b12612376c8e28e331ca6099c0f9407181b6059c2b1821b0b8616fc202404582723a3a00fc4610fa1001e02280fe8007000c1f98007017204e4747842702724492003c681000e183c17291bf01ba03d466d4007800657540bc860f05ca498c07a867712ea029418c801f1359000e07a8003000e001400890f10d0243d2008c7c902e2023c0e1800b001246e447285bb080a13140df40079b4635bc2f58cf48007000c7358e7b000e0574988862124c60842003c221099608947454003816e001c00187c9000a0862001c003000a13fc10c930b0131001e05b800300ee01c4008800702e2365c00280f5014e023e0728726800f209c83f8601266e1f2452692b71f7611ec7ac91151e0a09e40478006814f029c7c540038c4208740018827043d000e10e800502e2000c1159056843b001410c821c844b3254b154221a376088420c42238176051c0ca91bb044316ec19a421d824e051c05d89228433036c0b3846f04361f44279813da376106400a9570816f188409e80b683f707ec8788e6b084a437a0fdc219084e104c73941f788960fda097c18b21fd04b6096812f03d9032e0658413084a39b20e9c1f7120504be09c910b0272109474a412da22204e4894412b8cd202b419640c982be03240458e7e819343fc21190ed07063e3c0b68028813743dc88584231d29001e003812b025a026a003c1d3000e1c943b6874103f604bc06440bd827202f210dc12102ce13043e84219a206108c7414217805a4bfc7c142159e42104c79242139bda09d473e420f880a101c2df85bd001a12cc104420d82720802105c1710242129c3e8420982ce036c00580090066118492942079c3a403c213900084073a04889842721dd0806100910721ca109c73b42018402104c2128e6e84033a2421190f283f312ac29841f7801618b20b1c1630c5907ce126809e83e306740ba81b700ce29341df929f09f105360a6897483df42a47278425214507b673f9111084a43fa055c0ab2151076e20d811a839325ac0e48a92838305c40908da882df05bc6294193948207241b04081a19a104c862402f805e25da02ec11507be0c6402e4031a032045401883de8097012c1ef405d8d72073c875403780ba00da03fc5d711fa070202ec02b01760174030807f00be007404081db21f10206864821d20f500de01580bb03da020401c8037003a064c0f7904703e243248ea821283e307c428590c883e343347d48681039907be05d802b03da00dc0c98081003a00e40f791d50a163ea40f8820f23a107c68e8821d20a907be01c80bb20a6020400e81ef116a083c110906683df00e405d90f90452414a0f6c00f010d07a6133813283b7144c306817104e5058e0058013010d03ee25381da8183) (ReplayFast.packedGroup 6 0x3c00680bb2af24c6c8e28132801b05e4002800f003a042c33f800d0246259c4ba91c512ee25fc4b7858f1a5e15c49f1805312d625b4676809e801b003c0198005003a02ec0b881210f1600440f181ab000f2cec6bf8106800b02ec0b881b1000e03d4006800f003a02ec00f86b92ace00f40238069006e00ac0148031010200141e2897513960c6487386e12512062a023c00d003e1ae4ab3800f017610748dc814505d900f6006801f2ace1ae4003800f003a02ec0b88029007a05049fd82e504e500f601880f5001a02ec007804b213d00c61a281728053081c20e80f0803f001c05d800f003e02ac007801f0052000c33f800f000e02ec1014029801e02ec003801f00d2498c04780f502e218d4014803126560b9403386830b8a28c4087850503ce17cc01e814a806300a431a801f0062001c00680bb001e05c410393fb011e01a407a8cdb23724aa42e28683012603f4087802f07be012c08a849b1ac611642c78d54806300a431a801f000e003405d800f1e0e3a8c10393fb0cba00c40d380c101fa1a0a018c23503660302014c01f0c6a094c014809d000e03d400680bb001e081c9fd80ed12ea027c2338235036603048754029813a003c00380bb011e01a407a800d02e24cac17280670d06171407180fd146200cc10385631c5a141404f81e7032e08d46f882cd2772017200fc00701ea003405d800f02e200dc20780f1003e03f433f8137004e0014014814127f654ec01881b7046a0112018c40f028500a606080c6803f02ec00780f5001a07940a0818102e600c2003c0f5001a003c00e80bb0d02007c7d481e5039a05040bd81810c1a1b4c0b9817103623ea40e68c4d0d7e1a44003805d010d007e05d800f0d0204c405d800f0d0219dc33e80f5001a498c21c91c125fe02a466d81e103ce065cab69549068a099c5a88128801b02ec09084a709ae003c00e8171001a390419c400d8176003c0b8801f0362003200fc0fb03c62194034400d817603ec08c8121094e135c6a8800f003a05c420e91b9011e004c0a2806b01ea230c92187670a11001620780ed01ce05fca9d8142800303d400f8001021a051c05d8029008e243c026805f00ca4c4420384050fde1c9c98d800b001a00242df85bd08c212cc361837f02ce036c03a80b7000a16dc3dc8dba80cb0434106405f8176243c08681472c1e065411191bb26f6293409e85c5002605d43618461022a0f7c18c816701b635d43e8404d821604340a380ad0e721bb405d890f02ce0134b07937b03e20544361811507be0c646ba404d821604340a380ad0e7204341004047805200040538173030a069405d810d028e059c06d8075007e259c026878b02a201b2014c10d028e00a407e8173068a177c0c28047034a019405a803f12ce072c027804d1dd500a605d890f003e1b0c08695d502be075c000814700be1b540bb83df027200a202fc10d0135007e08681470176017c0ca82232376575409e85c5002602440b380db01ea007a02fc13900be043466b80b6814f0434053405f8272043400080be8053017c08a400181760f2c0a380f503ee059c09c818d02e6243c0c1810d000206dc014811507be017e017831903ea4392014c0b101760f2c0a380f503ee04e408680290cfa07f2014c0f502723b2c802902108ce3fc40268974800302ec1e5814701ea07dc06d8139031a05cc4878189021a0dbc1b280010d7e1b541bf81770052466caab919d00be021e06f902480bf04541ef802f039e0c640fa90e0805302ec00086d5077605dc1bf839f06ca0dbc1e5814701ea07dc09c818d02e6243c0c4810d0cfa00a4aab80bd03fa066c08a83df117e00ba014c67d0c6a02ec00086d5077605dc1b280b10796051c07a81f701b604e40c68173121e04340ea81910d2e02bc014805f010e116401740af83fa013c0cd80ae810f02ec487810d028e00a402f83df093a0c64234405f9d7e3b042098ec4805325d408a804d1d7500061b2836f00be02ec1e580db027206340c4810d028e021c014867d01960754000864f0d76187caff82da81970d941b78147258e0a6436f402986ca017c05880bb028e03d409c818d02e6060c08680cb077e45d401440cb82e61a0c138817507822db4187408780be04e408685bf0b8e021c062c6250d05021e1b98086815f04541ef802f07623382043c67d01ea036c0b38139031a043436f816323f100a648786430d8600a408a843f015d017e05d80f501b604e40c68173121e06240a3865f0cee19cc06581a700be0dbc1b2839f2336021c36f86b9258e14541df80b903360332043c6d50c261b441dd851480bf03d405d80cb034e19cc32f80b102ce06340b9890f030604340a381b70172066c1d980cd0c2606b436880c50d1e173402f8209010d033636180291d1a04541ef84650ada0ffa065c673021a19dc05880bb027206340c48183028e064413382352bfe031436f86b905920b5496392ed0a29031636a86130da21a4418440bd81ae46740e58637027d02e607a804f034d02c608680f5047502be01783df0b1607d41358970814712a434481d08123332465d8413084e32fc1e58c10811f30a46c884271ac90196062839507ba0ed41b8808d068a0194007867d011609a41328153059e046a032c08d08a6015c1a28127273e0e541ee83b50fbe0194226803f06f2)))) (q (q (ReplayFast.packedGroup 6 0x3cc0828549037200240758e4e80132f1c0ee8135004e050c07680f0800b001400483b7007e03f400080f5024e003c9cf935f016a013c05c896706d201dc1488d051bc100260048017005600340348681001e005c0158009026200360048017005600140078001003a003c93180a48013015c004800102de036c0b38075001a005c015800501ea003c2988d111c5a047ca9b8043003201bc33b867d00490066000800f0a6204e403a8cd703450026000816f0012003400b802b000a03d40078561237a015c688801900de239400595c2803319dc33e828f11b60092004c139001a00140078001002a002400c811f02f224e200cc139002e00ac007800102de02fa006c0170056001400080f5024e003c00c813902ce036c0b7801b00620dec3e8800d0026477c05f926300ce0a3a006c01902ce006c00780db0056000407a812700620dec3e88117000a46f40069263192a4aa48bd834e801b00640b3801b001e036c015800101ea049c018837b0fa246f4014816f001a005c002806f0cee19f414788cb004900c600d800102de006406d8167001a005c015800501ea003cb07806f0cee19f411395730fa246f414788d124ba009603984c28037000400c800f00ae14c425689b7000a0064000800f0056015c29884f5005a003407a8127022e0d3c1a8860300360092016c4af03f1006e000816f0032005c015801b0aba156406d813900ea003c02b8329017d00a6000816f003204e400680170056001407a800f2446185403786770cfa00a200ec16f040d0066002802b002e006400e800101ea089c01680d3241a4b9c04a83bb051a0bf40b5402d803200140158017003a089c07a800f051e185418d8068803b003c33b866b097a01a200cc02b01ea046a006c02b01ea003408d8001001a54dc00480170056001407a812702b62424007861500390036a9b80090016001407a800f0002059c06d8019001a496427b83bb03b21f4402a80510169003600c816700ea0034a9b80170056001400080f5024e003c08b802d07760004093837b00121854059851706a207fc98f84ad016a08e40f58048805b00041a740198002003c00f400daa6e002c01580050002003c0068019003f015c298401981b6059c00080f5024e003c27a8501022e0dec3e8846123be17342e286310da60eec17f8294801b54dc00b802b000a000407a8127001e0064006816524b20c1c410801d80b601a2006d5370012005c0158005000200341809258801b003c00685590a0612b403486770cfa007414780c316750066015800101ea076a00bc00102de003c07a91c50056049c0c380f5001e000434091d707064aec031817903b5001600c8005002e06ea00cc00512cd005e07a8005000200ca002c005000203d40938017037a18da00bc00f000203d40938077000a005c09c8e27000a000407a800f002e04e437a8ecb000a005c09c80e11fe1005e007800101ea049c03b8e1d0dea3b0c0708fe4800b035c00080f5024e003c00f801900ee001462e8c5b1bc6364c8f7806100163c8c47281a2800b006406b800101ea049c0de819914c629b453780170cca0014a8a819103661f5c53b82350f9a15c431a867308da03b47a0401981ea0004019801f01ae03d4007800118ba316c0088f1f005a3a5c66d86f5238200642138f24805b003c62d80f518ba004478f897508ce3c9c33f8f2c803f000400f803102de007c01680d7000203d40078f21006a25ec01bc1f512ed00d60178de30112475c0ae8f22805f0fdc0ae81c0803f00d401680d70002003c0178017003d00be07a800f005e00dc66d81c5262642942de8093043601f46f640378002049c03d8dc2805f03d400780010dea00cc74b402d805e005c016402f805e035c07a800f000200cc74b8f211e3e1bd42118de2805f035c0178035813a00d200fc08b003d00b606b802d005e00d6015801e805f03d40008975005e00ce0cc8031807e259a017c00f1e3e119c10a867d1e4d00b606b8001001e3a8474f84230116370a015c001001e022a00fc00f000203d4093807701ae370c6f180ed1bc9005e007800101ea1bd4093807701ae005a00ccc05180e003c8dc91bb0b8a024c0d18dec802f37b409c8df4800b027c5318cf714d900060078001000a007c33e812b003e19f407a8099000a007caea8037005a00ac0bb801721463f940fa802e802f00ac01b801f0cfa03d413f80330476005c00c85e704ce08d4312825f0bd900ae01b802d020200aa016c005003e57540188035005900de002801f2baa19f434080f512ea04c487791190476044a019c005003e575434081308057007c34090b0805349fc05a823d129e06bc69e401f8052001400f937b01ea1f248f786c3222243b42138e7e805303d4002801f0f9247bc487897b006a02aa00fc005003e00a4018890e805300ac014801f01e200c401781f5080643e2018c01702e500ae07a8005003e00a401d84090bea0dfc124898d01fa1b0c0d0802e805305dc00f80f5000a1b54361812f007610242fa8017038d007e00f8079080639e200fc00512f6007c36181ec803f001407a8069238a0dfc4b0840501461b4430d8e2e8033184400c401d91fa327403f400581ea0012006c1710a1e4abc2884005801e001400684050fde475c00e80bb167609240e380fd003e0de41a4401f800a) (q (ReplayFast.packedGroup 4 0x14340867d21620034740953b187607a2006c127031e06a41de86d50192040c0c9811080170014084819d001e000406d800b0fa2003400981b500ae26da009c0db000a0424007819d00161f440048001001e00340168005021203d4093801300ae14c44db9413090a0d3ca4d811f022d0036256800c80270004045400d895214c2005c55901b604e40028109033a03d40078001003206d40d4960f002e002ca16891923be19b410480130b76021420482008017003c07a8005001204e400c80170352000409386830c5a002c00980850019005e0048001000a06a407a8127001e19dc045800d827239647138df51d2209d40e44009800a03d400780fd033e0ee41ee836d0012005c0068019812e28c45d1862d0b7a17140624017877203f41ee836d08fe04240ce800101e6041409081b904c2022c6fe4009800a0ee407e83dd06da0da423f8109127a03d40be80b5033e06940468001024e003c004867725fe49b45e780d5178e5434a4d8097023a4aec00682171bae03b402c400d800a06940ce800f0002036c27d801e801300141dc80fd07ba0db41b4847f01ea05f405a819f034a003c00080092c1e005c045800d0276376200bc005077203f41ee836d033e06940ce80f5001e01c40e98ba30d05003603780ed00d9002605a8109033a) (ReplayFast.packedGroup 3 0x67407a800f000205d4242802309d62f1ca4d80cf0a2203fc08d40118006003c002819d01ea002c08481b10a0a053c41091b90b8a0044518810f04160082008c003000a06a40078007033a03d40418011001a002c0048001024e022c055820704260722003c0050212003c9958e512551000e006800b01ea003c0008013005e07bc0018005282604240ce80f5001e048410581ab272e157c0034003aaf203e498d8003008a375a009c001001e022c034400d80160014084800101ea003c33e868101e61524006801303be053c74086f5010a00e424381328027001400792ff087205d2006c00f000203d400495d50016))) (q (ReplayFast.packedGroup 2 0x3cc33f80130dea005401c81e8802b04243208085036a00540aa4013800a042407a800f000201a48e281e9014253e466d8041029205640da4011802201a40f78e711c3a4714abc80f9263607d406883db1339004609386f507ee050c01380f1029a03b44bc8319006e4372001c00b0006004404180050212) (q (ReplayFast.packedGroup 1 0x1ec0058009000203d4093800f001a000c002926323de1f2449c8a4d000e3cd40e48206800b003c00080f50012000c487800d0016001408480110242) (ReplayFast.packedGroup 0 0x3c00080f5024e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34866 : (runProg 6 (evenMask 217) (s34866,get4 s34866 0) p34866).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1.H3 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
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
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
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
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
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
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4129 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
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
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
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
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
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
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6097 := (m.poolC false [5, 63] [12] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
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
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6465 := (m.poolC false [23, 43] [12] 0 0 (by decide))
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
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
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
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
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
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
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
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h20 h44 h60 h63 h64 h72 h78 h80 h88 h103 h104 h120 h124 h127
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s34866 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3758,(R (R Z7446 u44 44) u80 80),(R u1 Z3 1)⟩,⟨Z981,Z4925,Z981,Z981⟩,⟨Z1755,Z5954,Z1755,Z1755⟩,⟨(R u49 Z2579 49),Z6759,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z182,Z4095,(R Z7614 u44 44),Z182⟩,⟨Z1172,(R (R Z5092 u14 14) u78 78),Z1172,Z1172⟩,⟨Z1969,(R Z6188 u88 88),Z1969,Z1969⟩,⟨(R u120 (R u104 Z2883 104) 120),(R (R Z6868 u44 44) u64 64),(R u120 (R u104 Z2883 104) 120),(R u120 (R u104 Z2883 104) 120)⟩⟩,⟨⟨(R u65 Z447 65),Z4326,(R (R Z7781 u44 44) u64 64),(R u65 Z447 65)⟩,⟨Z1396,Z5213,Z1396,Z1396⟩,⟨Z2225,Z6408,Z2225,Z2225⟩,⟨Z3202,(R Z7008 u64 64),Z3202,Z3202⟩⟩,⟨⟨Z599,(R Z4769 u72 72),Z599,Z599⟩,⟨(R u93 Z1498 93),Z5523,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2383 45),Z6578,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3543,(R Z7227 u88 88),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3820,(R (R Z7482 u64 64) u80 80),(R u65 Z31 65)⟩,⟨(R u20 Z1000 20),Z4967,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R Z1817 u103 103),Z5988,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2628,(R Z6788 u80 80),Z2628,Z2628⟩⟩,⟨⟨Z260,(R (R Z4140 u14 14) u78 78),(R Z7646 u88 88),Z260⟩,⟨Z1209,(R (R Z5113 u14 14) u78 78),Z1209,Z1209⟩,⟨(R u45 Z2090 45),Z6260,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u60 Z2961 60),Z6892,(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨(R Z508 u78 78),Z4416,(R (R Z7832 u44 44) u64 64),(R Z508 u78 78)⟩,⟨Z1419,Z5240,Z1419,Z1419⟩,⟨Z2275,(R Z6448 u64 64),Z2275,Z2275⟩,⟨(R (R Z3313 u124 124) u127 127),(R Z7073 u80 80),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4811 u72 72),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1554 29),Z5572,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R Z2458 u44 44) u64 64),Z6654,(R (R Z2458 u44 44) u64 64),(R (R Z2458 u44 44) u64 64)⟩,⟨Z3614,(R (R Z7300 u44 44) u80 80),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3875,(R Z7509 u88 88),(R u65 Z68 65)⟩,⟨(R u93 Z1077 93),Z5000,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1854,Z6036,Z1854,Z1854⟩,⟨(R Z2757 u56 56),Z6812,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z308,(R (R (R Z4159 u14 14) u78 78) u103 103),(R (R Z7687 u64 64) u88 88),Z308⟩,⟨Z1329,(R (R Z5133 u14 14) u78 78),Z1329,Z1329⟩,⟨Z2164,(R Z6316 u80 80),Z2164,Z2164⟩,⟨(R u63 (R u60 Z3000 60) 63),(R Z6937 u80 80),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨Z545,(R Z4524 u103 103),Z545,Z545⟩,⟨Z1442,Z5283,Z1442,Z1442⟩,⟨(R u45 Z2305 45),(R Z6482 u88 88),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3384,(R Z7114 u88 88),Z3384,Z3384⟩⟩,⟨⟨Z784,(R (R Z4841 u72 72) u103 103),Z784,Z784⟩,⟨(R Z1604 u127 127),Z5645,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u113 Z2509 113),(R Z6712 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3653,(R (R Z7399 u80 80) u88 88),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3994 u72 72),Z7564,(R u65 Z118 65)⟩,⟨Z1140,(R (R Z5058 u14 14) u78 78),Z1140,Z1140⟩,⟨(R Z1920 u103 103),Z6120,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u63 Z2801 63),Z6833,(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨Z356,Z4198,Z7738,Z356⟩,⟨Z1357,(R (R Z5158 u14 14) u78 78),Z1357,Z1357⟩,⟨Z2188,(R Z6356 u88 88),Z2188,Z2188⟩,⟨(R u60 Z3061 60),(R Z6970 u64 64),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z566,(R Z4744 u72 72),Z566,Z566⟩,⟨(R u29 Z1477 29),Z5441,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2326 109),Z6536,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3464,(R (R Z7157 u44 44) u64 64),Z3464,Z3464⟩⟩,⟨⟨Z883,(R (R Z4904 u14 14) u78 78),Z883,Z883⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z5717 u103 103),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2528 49),(R Z6730 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3707,(R (R Z7424 u80 80) u88 88),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3762,(R Z7455 u80 80),(R u65 Z19 65)⟩,⟨(R Z986 u84 84),Z4930,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1761,Z5962,Z1761,Z1761⟩,⟨(R u49 Z2591 49),Z6768,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z191 u84 84),(R (R Z4123 u14 14) u78 78),(R Z7622 u64 64),(R Z191 u84 84)⟩,⟨Z1193,(R (R Z5096 u14 14) u78 78),Z1193,Z1193⟩,⟨(R Z1998 u40 40),Z6212,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u113 Z2921 113),(R Z6873 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z482 u14 14),(R Z4340 u103 103),(R Z7790 u64 64),(R Z482 u14 14)⟩,⟨Z1407,Z5223,Z1407,Z1407⟩,⟨Z2232,Z6416,Z2232,Z2232⟩,⟨Z3208,(R Z7020 u44 44),Z3208,Z3208⟩⟩,⟨⟨Z606,(R Z4773 u72 72),Z606,Z606⟩,⟨(R u29 Z1502 29),Z5533,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2393 45),Z6588,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3566,Z7260,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3854,(R Z7489 u88 88),(R u1 Z36 1)⟩,⟨(R u20 Z1004 20),Z4972,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1828,(R Z6002 u44 44),Z1828,Z1828⟩,⟨(R u49 Z2693 49),Z6793,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R Z273 u14 14),(R (R Z4145 u14 14) u78 78),(R (R Z7667 u44 44) u88 88),(R Z273 u14 14)⟩,⟨(R u20 Z1218 20),(R (R Z5118 u14 14) u78 78),(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨(R u109 Z2115 109),Z6274,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2979,Z6897,Z2979,Z2979⟩⟩,⟨⟨Z512,(R Z4440 u103 103),(R Z7842 u64 64),Z512⟩,⟨(R u60 Z1423 60),Z5249,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2283,(R Z6456 u88 88),Z2283,Z2283⟩,⟨Z3325,(R Z7078 u80 80),Z3325,Z3325⟩⟩,⟨⟨Z747,(R Z4816 u72 72),Z747,Z747⟩,⟨(R u29 Z1564 29),Z5599,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u104 Z2466 104),Z6662,(R u104 Z2466 104),(R u104 Z2466 104)⟩,⟨Z3618,(R Z7313 u44 44),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z87,Z3879,Z7516,Z87⟩,⟨Z1099,Z5007,Z1099,Z1099⟩,⟨Z1858,Z6050,Z1858,Z1858⟩,⟨(R u120 Z2764 120),(R Z6818 u88 88),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z321,(R (R Z4164 u14 14) u78 78),(R Z7698 u44 44),Z321⟩,⟨Z1342,(R (R (R Z5140 u14 14) u78 78) u103 103),Z1342,Z1342⟩,⟨Z2175,(R Z6326 u80 80),Z2175,Z2175⟩,⟨(R u63 Z3016 63),(R Z6943 u80 80),(R u63 Z3016 63),(R u63 Z3016 63)⟩⟩,⟨⟨Z550,(R Z4628 u103 103),Z550,Z550⟩,⟨(R (R Z1461 u84 84) u124 124),Z5296,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u109 Z2314 109),(R (R Z6490 u64 64) u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3397,Z7126,Z3397,Z3397⟩⟩,⟨⟨Z794,(R (R Z4851 u72 72) u103 103),Z794,Z794⟩,⟨(R Z1628 u64 64),Z5658,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2513 113),(R Z6716 u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3668,(R Z7406 u80 80),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4044 u72 72),(R (R Z7571 u44 44) u88 88),(R u65 Z128 65)⟩,⟨(R Z1145 u88 88),(R (R Z5062 u14 14) u78 78),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z1945 u40 40),Z6128,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u120 Z2817 120),(R Z6841 u44 44),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z364,Z4212,(R Z7749 u44 44),Z364⟩,⟨Z1362,(R (R (R Z5165 u14 14) u78 78) u103 103),Z1362,Z1362⟩,⟨(R Z2210 u44 44),Z6378,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R (R u60 (R Z3077 u44 44) 60) u64 64),(R Z6977 u88 88),(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩⟩,⟨⟨Z571,(R (R (R Z4753 u14 14) u72 72) u78 78),Z571,Z571⟩,⟨(R u93 Z1486 93),Z5457,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2331 45),Z6546,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3498,(R Z7172 u64 64),Z3498,Z3498⟩⟩,⟨⟨Z927,(R (R Z4909 u14 14) u78 78),Z927,Z927⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5727 u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2550 113),Z6738,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3716,(R (R Z7429 u80 80) u88 88),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3767,(R (R Z7469 u44 44) u80 80),(R u65 Z23 65)⟩,⟨(R u20 Z992 20),Z4953,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1770,(R Z5970 u80 80),Z1770,Z1770⟩,⟨(R u113 Z2605 113),(R Z6779 u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4131 u14 14) u78 78),(R Z7633 u88 88),(R u65 Z221 65)⟩,⟨(R Z1198 u88 88),(R (R Z5103 u14 14) u78 78),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u104 Z2067 104),(R Z6234 u80 80),(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u113 Z2934 113),(R Z6880 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z489,Z4372,(R Z7821 u44 44),Z489⟩,⟨Z1411,(R Z5227 u103 103),Z1411,Z1411⟩,⟨Z2238,Z6428,Z2238,Z2238⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7030 u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z613 u80 80),(R Z4782 u72 72),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u29 Z1509 29),Z5537,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2397 45),(R Z6630 u44 44),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3578,Z7278,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3861,Z7496,(R u1 Z43 1)⟩,⟨(R u20 Z1008 20),Z4980,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨(R (R Z1844 u40 40) u44 44),Z6010,(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨(R u113 Z2726 113),Z6800,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),(R (R Z4150 u14 14) u78 78),(R (R (R Z7672 u44 44) u64 64) u88 88),(R (R Z295 u72 72) u78 78)⟩,⟨(R u93 Z1281 93),(R (R Z5122 u14 14) u78 78),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2128 109),(R Z6298 u80 80),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2991,(R Z6902 u80 80),Z2991,Z2991⟩⟩,⟨⟨Z519,Z4462,Z519,Z519⟩,⟨(R u20 Z1427 20),Z5259,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R Z2292 u124 124),(R (R Z6466 u44 44) u88 88),(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨Z3339,Z7093,Z3339,Z3339⟩⟩,⟨⟨Z768,(R Z4824 u72 72),Z768,Z768⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5606,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u104 Z2478 104),(R Z6672 u64 64),(R u104 Z2478 104),(R u104 Z2478 104)⟩,⟨Z3633,(R (R Z7336 u44 44) u88 88),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3883,(R Z7521 u64 64),(R u1 Z91 1)⟩,⟨Z1110,(R Z5021 u103 103),Z1110,Z1110⟩,⟨(R u104 Z1863 104),Z6080,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u120 Z2773 120),(R Z6823 u88 88),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R Z347 u72 72),(R (R Z4170 u14 14) u78 78),(R Z7716 u44 44),(R Z347 u72 72)⟩,⟨Z1348,(R (R Z5146 u14 14) u78 78),Z1348,Z1348⟩,⟨Z2179,(R Z6336 u80 80),Z2179,Z2179⟩,⟨(R (R Z3046 u124 124) u127 127),Z6948,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z557,(R (R (R Z4733 u14 14) u72 72) u78 78),Z557,Z557⟩,⟨(R (R Z1465 u84 84) u124 124),Z5420,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u109 Z2318 109),(R Z6508 u44 44),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3422,Z7142,Z3422,Z3422⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4861 u72 72),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1632 u64 64),(R Z5672 u103 103),(R Z1632 u64 64),(R Z1632 u64 64)⟩,⟨(R u113 Z2517 113),Z6720,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3675,(R (R Z7411 u80 80) u88 88),Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z150,Z4062,(R Z7576 u88 88),Z150⟩,⟨Z1154,(R (R Z5066 u14 14) u78 78),Z1154,Z1154⟩,⟨(R u104 Z1953 104),Z6146,(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u120 Z2868 120),(R Z6849 u44 44),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨(R Z375 u40 40),Z4228,Z7754,(R Z375 u40 40)⟩,⟨Z1382,(R (R Z5172 u14 14) u78 78),Z1382,Z1382⟩,⟨Z2215,Z6386,Z2215,Z2215⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6987,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z579,(R (R (R Z4757 u14 14) u72 72) u78 78),Z579,Z579⟩,⟨(R u93 Z1490 93),(R Z5481 u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2337 45),Z6554,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3510,Z7183,Z3510,Z3510⟩⟩,⟨⟨(R Z932 u84 84),(R (R (R Z4913 u14 14) u78 78) u103 103),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5738,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2554 113),Z6743,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3722,(R (R (R Z7433 u64 64) u80 80) u88 88),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3774,(R (R (R Z7473 u44 44) u64 64) u80 80),(R u65 Z27 65)⟩,⟨(R u20 Z996 20),Z4959,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R Z1812 u103 103),Z5978,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2615 113),(R Z6783 u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4136 u14 14) u78 78),(R Z7640 u88 88),(R u65 Z239 65)⟩,⟨Z1203,(R (R (R Z5107 u14 14) u78 78) u103 103),Z1203,Z1203⟩,⟨(R u104 (R (R Z2078 u72 72) u103 103) 104),(R Z6246 u88 88),(R u104 (R (R Z2078 u72 72) u103 103) 104),(R u104 (R (R Z2078 u72 72) u103 103) 104)⟩,⟨(R u60 Z2950 60),Z6887,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z501,Z4396,(R (R Z7826 u44 44) u64 64),Z501⟩,⟨(R u20 Z1415 20),Z5233,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨Z2269,Z6436,Z2269,Z2269⟩,⟨(R u120 Z3304 120),(R Z7069 u80 80),(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩,⟨⟨(R Z617 u80 80),(R Z4803 u72 72),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1531 93),Z5554,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2421 109),(R Z6640 u44 44),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3594,(R Z7294 u80 80),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3866,(R Z7503 u88 88),(R u65 Z64 65)⟩,⟨Z1042,Z4993,Z1042,Z1042⟩,⟨(R u104 Z1850 104),Z6024,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2753,(R Z6805 u64 64),Z2753,Z2753⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),(R (R Z4154 u14 14) u78 78),(R Z7680 u88 88),(R (R Z299 u72 72) u78 78)⟩,⟨(R u93 Z1293 93),(R (R Z5129 u14 14) u78 78),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2154,(R Z6306 u80 80),Z2154,Z2154⟩,⟨(R Z2995 u124 124),(R Z6932 u80 80),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z539,Z4491,Z539,Z539⟩,⟨(R u60 (R u20 Z1431 20) 60),Z5266,(R u60 (R u20 Z1431 20) 60),(R u60 (R u20 Z1431 20) 60)⟩,⟨(R u45 Z2298 45),(R Z6474 u88 88),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3359,(R Z7107 u88 88),Z3359,Z3359⟩⟩,⟨⟨(R Z774 u80 80),(R Z4833 u72 72),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1582 93),Z5623,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2505 49),Z6694,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3642,(R Z7377 u44 44),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z3978 u14 14) u72 72) u78 78),(R Z7550 u44 44),(R u1 Z104 1)⟩,⟨Z1117,(R Z5030 u103 103),Z1117,Z1117⟩,⟨(R u45 Z1873 45),(R Z6097 u64 64),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2777,(R (R Z6828 u64 64) u88 88),Z2777,Z2777⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R (R Z4183 u14 14) u78 78),(R Z7731 u64 64),(R (R Z351 u72 72) u103 103)⟩,⟨Z1353,(R (R Z5151 u14 14) u78 78),Z1353,Z1353⟩,⟨Z2184,(R (R Z6348 u64 64) u80 80),Z2184,Z2184⟩,⟨(R (R Z3050 u124 124) u127 127),(R Z6958 u64 64),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z562,(R Z4739 u72 72),Z562,Z562⟩,⟨(R u29 Z1471 29),Z5429,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2322 109),Z6520,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3437,(R Z7153 u44 44),Z3437,Z3437⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4878 u72 72) u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1654 u88 88),(R Z5682 u103 103),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2522,Z6725,Z2522,Z2522⟩,⟨Z3683,(R Z7419 u80 80),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4078,Z7586,(R u20 Z160 20)⟩,⟨Z1167,(R (R Z5088 u14 14) u78 78),Z1167,Z1167⟩,⟨(R u104 Z1962 104),Z6156,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u120 (R u104 Z2874 104) 120),(R Z6863 u44 44),(R u120 (R u104 Z2874 104) 120),(R u120 (R u104 Z2874 104) 120)⟩⟩,⟨⟨(R Z379 u40 40),Z4316,(R Z7776 u44 44),(R Z379 u40 40)⟩,⟨Z1388,(R (R Z5181 u14 14) u78 78),Z1388,Z1388⟩,⟨Z2220,(R Z6400 u64 64),Z2220,Z2220⟩,⟨(R (R Z3181 u61 61) u64 64),Z6999,(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨(R Z591 u44 44),(R (R (R Z4761 u14 14) u72 72) u78 78),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u93 Z1494 93),Z5501,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2360 109),(R Z6566 u64 64),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3531,(R (R Z7195 u44 44) u80 80),Z3531,Z3531⟩⟩,⟨⟨(R u20 Z941 20),(R (R Z4919 u14 14) u78 78),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1736,(R Z5821 u103 103),Z1736,Z1736⟩,⟨(R u113 Z2558 113),(R Z6749 u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3738,(R Z7441 u80 80),Z3738,Z3738⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3759,(R Z7447 u80 80),(R u1 Z5 1)⟩,⟨(R Z983 u84 84),Z4926,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1756,Z5956,Z1756,Z1756⟩,⟨(R u49 Z2586 49),Z6762,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R (R Z188 u72 72) u84 84),Z4099,(R Z7616 u44 44),(R (R Z188 u72 72) u84 84)⟩,⟨Z1173,(R (R Z5093 u14 14) u78 78),Z1173,Z1173⟩,⟨Z1975,Z6192,Z1975,Z1975⟩,⟨(R u120 (R Z2888 u88 88) 120),Z6869,(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨Z455,Z4334,Z7782,Z455⟩,⟨Z1401,Z5217,Z1401,Z1401⟩,⟨Z2229,Z6410,Z2229,Z2229⟩,⟨Z3205,(R Z7016 u44 44),Z3205,Z3205⟩⟩,⟨⟨Z600,(R Z4770 u72 72),Z600,Z600⟩,⟨(R u93 Z1499 93),(R Z5524 u103 103),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2384 45),Z6580,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3559,(R (R Z7231 u44 44) u88 88),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3823,(R (R Z7485 u64 64) u80 80),(R u65 Z32 65)⟩,⟨(R u20 Z1001 20),Z4968,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1818,Z5990,Z1818,Z1818⟩,⟨(R u60 (R u20 Z2648 20) 60),(R Z6790 u80 80),(R u60 (R u20 Z2648 20) 60),(R u60 (R u20 Z2648 20) 60)⟩⟩,⟨⟨Z263,(R (R Z4142 u14 14) u78 78),(R (R Z7653 u44 44) u88 88),Z263⟩,⟨(R u20 Z1212 20),(R (R Z5115 u14 14) u78 78),(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨(R u45 Z2095 45),(R Z6266 u44 44),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u60 Z2962 60),(R Z6894 u44 44),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z509,Z4422,Z7835,Z509⟩,⟨(R u60 Z1420 60),Z5242,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2277,(R Z6450 u88 88),Z2277,Z2277⟩,⟨Z3318,(R (R Z7075 u44 44) u80 80),Z3318,Z3318⟩⟩,⟨⟨Z724,(R Z4813 u72 72),Z724,Z724⟩,⟨(R u29 Z1555 29),Z5587,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R Z2459 u40 40) u64 64),Z6656,(R (R Z2459 u40 40) u64 64),(R (R Z2459 u40 40) u64 64)⟩,⟨Z3615,(R Z7301 u80 80),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3876,(R Z7510 u88 88),(R u65 Z69 65)⟩,⟨(R u93 Z1082 93),Z5003,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u104 Z1855 104),(R Z6042 u80 80),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R Z2758 u56 56),Z6813,(R Z2758 u56 56),(R Z2758 u56 56)⟩⟩,⟨⟨Z309,(R (R (R Z4160 u14 14) u78 78) u103 103),Z7688,Z309⟩,⟨Z1333,(R (R Z5136 u14 14) u78 78),Z1333,Z1333⟩,⟨Z2166,(R (R Z6321 u44 44) u80 80),Z2166,Z2166⟩,⟨(R u63 (R u60 Z3005 60) 63),(R (R Z6939 u44 44) u80 80),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨Z546,Z4532,Z546,Z546⟩,⟨Z1445,(R Z5286 u103 103),Z1445,Z1445⟩,⟨(R u45 Z2306 45),(R Z6484 u88 88),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3385,(R Z7116 u88 88),Z3385,Z3385⟩⟩,⟨⟨Z785,(R Z4844 u72 72),Z785,Z785⟩,⟨Z1606,(R Z5655 u103 103),Z1606,Z1606⟩,⟨(R u113 Z2510 113),Z6713,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3654,(R Z7400 u80 80),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z3998 u72 72),(R Z7565 u64 64),(R u65 Z125 65)⟩,⟨(R Z1142 u88 88),(R (R Z5059 u14 14) u78 78),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1924,(R Z6122 u88 88),Z1924,Z1924⟩,⟨(R u63 Z2804 63),Z6836,(R u63 Z2804 63),(R u63 Z2804 63)⟩⟩,⟨⟨Z358,Z4200,Z7739,Z358⟩,⟨Z1358,(R (R Z5159 u14 14) u78 78),Z1358,Z1358⟩,⟨Z2189,Z6360,Z2189,Z2189⟩,⟨(R u60 Z3067 60),(R Z6971 u88 88),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z567,(R Z4746 u72 72),Z567,Z567⟩,⟨(R (R u29 Z1483 29) u61 61),Z5448,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2328 109),(R Z6541 u44 44),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3465,Z7160,Z3465,Z3465⟩⟩,⟨⟨(R u20 Z894 20),(R (R Z4906 u14 14) u78 78),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5720,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2529 49),(R Z6733 u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3708,(R (R Z7425 u80 80) u88 88),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3763,(R Z7456 u80 80),(R u65 Z20 65)⟩,⟨Z988,Z4932,Z988,Z988⟩,⟨Z1762,Z5964,Z1762,Z1762⟩,⟨(R u113 Z2602 113),(R Z6772 u44 44),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),(R (R Z4124 u14 14) u78 78),(R Z7629 u64 64),(R (R Z192 u72 72) u84 84)⟩,⟨(R Z1195 u88 88),(R (R Z5097 u14 14) u78 78),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R Z1999 u40 40),Z6214,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u113 Z2927 113),Z6875,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z483,Z4343,(R Z7796 u64 64),Z483⟩,⟨Z1408,Z5224,Z1408,Z1408⟩,⟨Z2235,(R Z6422 u44 44),Z2235,Z2235⟩,⟨Z3209,(R (R Z7021 u44 44) u64 64),Z3209,Z3209⟩⟩,⟨⟨Z607,(R Z4774 u72 72),Z607,Z607⟩,⟨(R u29 Z1504 29),(R Z5534 u103 103),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6592,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3572,(R Z7273 u44 44),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3858,Z7490,(R u1 Z37 1)⟩,⟨(R u20 Z1005 20),Z4974,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1834,(R Z6004 u44 44),Z1834,Z1834⟩,⟨(R u113 Z2708 113),(R Z6794 u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z283,(R (R Z4146 u14 14) u78 78),(R (R Z7668 u44 44) u88 88),Z283⟩,⟨Z1254,(R (R (R Z5119 u14 14) u78 78) u103 103),Z1254,Z1254⟩,⟨(R u109 Z2116 109),Z6288,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2982,Z6898,Z2982,Z2982⟩⟩,⟨⟨Z513,Z4442,(R Z7848 u64 64),Z513⟩,⟨(R u20 Z1424 20),Z5252,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨Z2286,(R Z6458 u88 88),Z2286,Z2286⟩,⟨Z3333,(R Z7079 u80 80),Z3333,Z3333⟩⟩,⟨⟨Z748,(R Z4817 u72 72),Z748,Z748⟩,⟨(R u29 Z1565 29),(R Z5600 u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u104 Z2469 104),Z6664,(R u104 Z2469 104),(R u104 Z2469 104)⟩,⟨Z3619,Z7318,Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z88,Z3880,Z7517,Z88⟩,⟨Z1102,Z5010,Z1102,Z1102⟩,⟨Z1859,(R Z6054 u88 88),Z1859,Z1859⟩,⟨Z2768,(R Z6819 u88 88),Z2768,Z2768⟩⟩,⟨⟨Z323,(R (R Z4166 u14 14) u78 78),Z7699,Z323⟩,⟨Z1344,(R (R Z5141 u14 14) u78 78),Z1344,Z1344⟩,⟨Z2176,(R Z6328 u80 80),Z2176,Z2176⟩,⟨(R u63 Z3018 63),(R (R Z6945 u64 64) u80 80),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z551,Z4651,Z551,Z551⟩,⟨(R Z1462 u124 124),Z5305,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u109 Z2315 109),(R (R Z6492 u64 64) u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3399,(R Z7130 u44 44),Z3399,Z3399⟩⟩,⟨⟨Z795,(R Z4852 u72 72),Z795,Z795⟩,⟨(R Z1629 u64 64),Z5661,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u113 Z2514 113),Z6717,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3671,(R Z7408 u80 80),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4050 u14 14) u78 78),(R Z7572 u88 88),(R u65 Z129 65)⟩,⟨Z1146,(R (R Z5063 u14 14) u78 78),Z1146,Z1146⟩,⟨(R Z1946 u40 40),Z6130,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u120 Z2820 120),Z6843,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z365,Z4216,(R Z7751 u44 44),Z365⟩,⟨Z1370,(R (R (R Z5166 u14 14) u78 78) u103 103),Z1370,Z1370⟩,⟨(R Z2211 u44 44),Z6380,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),(R Z6979 u88 88),(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩,⟨⟨Z573,(R (R (R Z4754 u14 14) u72 72) u78 78),Z573,Z573⟩,⟨(R u93 Z1487 93),Z5459,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2332 45),Z6548,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3501,(R Z7173 u80 80),Z3501,Z3501⟩⟩,⟨⟨Z929,(R (R Z4910 u14 14) u78 78),Z929,Z929⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5730 u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2551 113),Z6739,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3718,(R (R Z7430 u80 80) u88 88),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3769,(R (R Z7470 u44 44) u80 80),(R u65 Z24 65)⟩,⟨(R u20 Z993 20),Z4954,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1772,(R Z5972 u80 80),Z1772,Z1772⟩,⟨(R u113 Z2612 113),(R Z6780 u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4132 u14 14) u78 78),(R (R Z7636 u44 44) u88 88),(R u65 Z227 65)⟩,⟨(R Z1199 u88 88),(R (R Z5104 u14 14) u78 78),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u120 (R u104 Z2068 104) 120),(R Z6236 u80 80),(R u120 (R u104 Z2068 104) 120),(R u120 (R u104 Z2068 104) 120)⟩,⟨(R u113 Z2939 113),(R Z6882 u64 64),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z495,Z4374,(R (R Z7822 u44 44) u64 64),Z495⟩,⟨Z1412,Z5228,Z1412,Z1412⟩,⟨Z2239,Z6430,Z2239,Z2239⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7035 u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z614 u80 80),(R Z4799 u72 72),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1527 93),(R Z5543 u103 103),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u63 (R u45 Z2398 45) 63),(R Z6632 u44 44),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3589,(R Z7286 u64 64),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3862,Z7498,(R u1 Z44 1)⟩,⟨(R u20 Z1009 20),Z4982,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R u104 Z1845 104),Z6012,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2731,Z6801,Z2731,Z2731⟩⟩,⟨⟨(R Z296 u72 72),(R (R Z4151 u14 14) u78 78),(R Z7673 u88 88),(R Z296 u72 72)⟩,⟨(R u93 Z1286 93),(R (R Z5125 u14 14) u78 78),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2133,(R Z6300 u80 80),Z2133,Z2133⟩,⟨Z2992,Z6918,Z2992,Z2992⟩⟩,⟨⟨Z522,Z4470,Z522,Z522⟩,⟨(R u60 (R u20 Z1428 20) 60),(R Z5260 u103 103),(R u60 (R u20 Z1428 20) 60),(R u60 (R u20 Z1428 20) 60)⟩,⟨(R Z2293 u124 124),(R (R Z6468 u44 44) u88 88),(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3341,(R Z7095 u88 88),Z3341,Z3341⟩⟩,⟨⟨(R Z771 u80 80),(R Z4828 u72 72),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5612,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R Z2484 u80 80),Z6674,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3635,(R Z7341 u88 88),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3884,(R Z7532 u44 44),(R u1 Z92 1)⟩,⟨Z1111,Z5022,Z1111,Z1111⟩,⟨Z1864,Z6082,Z1864,Z1864⟩,⟨(R u120 Z2774 120),(R Z6824 u88 88),(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R Z4171 u14 14) u78 78),(R Z7722 u64 64),(R (R Z348 u72 72) u103 103)⟩,⟨Z1349,(R (R Z5148 u14 14) u78 78),Z1349,Z1349⟩,⟨Z2180,(R Z6340 u80 80),Z2180,Z2180⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z6952 u44 44),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z559,(R Z4734 u72 72),Z559,Z559⟩,⟨(R u29 Z1468 29),Z5422,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2319 109),Z6510,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3424,Z7143,Z3424,Z3424⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4868 u72 72) u103 103),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1639,Z5674,Z1639,Z1639⟩,⟨(R u113 Z2518 113),Z6721,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3677,(R Z7412 u80 80),Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z156,Z4066,(R (R Z7577 u64 64) u88 88),Z156⟩,⟨Z1155,(R (R Z5067 u14 14) u78 78),Z1155,Z1155⟩,⟨(R u104 Z1954 104),Z6148,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u120 (R u104 Z2869 104) 120),Z6851,(R u120 (R u104 Z2869 104) 120),(R u120 (R u104 Z2869 104) 120)⟩⟩,⟨⟨(R Z376 u40 40),Z4231,(R Z7758 u64 64),(R Z376 u40 40)⟩,⟨Z1383,(R (R Z5173 u14 14) u78 78),Z1383,Z1383⟩,⟨Z2217,Z6388,Z2217,Z2217⟩,⟨Z3158,Z6989,Z3158,Z3158⟩⟩,⟨⟨Z582,(R (R (R Z4758 u14 14) u72 72) u78 78),Z582,Z582⟩,⟨(R u93 Z1491 93),(R Z5483 u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2356 109),Z6560,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3512,(R Z7187 u64 64),Z3512,Z3512⟩⟩,⟨⟨(R Z933 u84 84),(R (R Z4914 u14 14) u78 78),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1712,Z5745,Z1712,Z1712⟩,⟨(R u113 Z2555 113),Z6746,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3733,(R (R Z7437 u44 44) u80 80),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3810,(R Z7474 u80 80),(R u65 Z28 65)⟩,⟨(R u20 Z997 20),Z4960,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R Z1813 u103 103),Z5980,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2616 113),(R Z6784 u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z244,(R (R Z4137 u14 14) u78 78),(R Z7641 u88 88),Z244⟩,⟨Z1204,(R (R Z5108 u14 14) u78 78),Z1204,Z1204⟩,⟨Z2083,(R Z6248 u88 88),Z2083,Z2083⟩,⟨(R u60 Z2957 60),Z6888,(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨Z505,Z4399,(R Z7828 u44 44),Z505⟩,⟨Z1416,Z5235,Z1416,Z1416⟩,⟨Z2270,Z6440,Z2270,Z2270⟩,⟨(R u120 Z3305 120),(R (R Z7070 u80 80) u88 88),(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4804 u72 72),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1533 93),(R Z5560 u103 103),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2435,(R Z6644 u44 44),Z2435,Z2435⟩,⟨Z3595,(R (R Z7295 u80 80) u88 88),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3868,(R (R Z7505 u44 44) u88 88),(R u65 Z65 65)⟩,⟨(R u29 Z1044 29),(R Z4994 u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u104 Z1851 104),(R Z6026 u64 64),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2754,(R Z6806 u88 88),Z2754,Z2754⟩⟩,⟨⟨Z300,(R (R Z4155 u14 14) u78 78),(R (R Z7684 u64 64) u88 88),Z300⟩,⟨Z1304,(R (R (R Z5130 u14 14) u78 78) u103 103),Z1304,Z1304⟩,⟨Z2156,(R Z6310 u80 80),Z2156,Z2156⟩,⟨(R Z2996 u124 124),(R (R Z6934 u80 80) u88 88),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z541,Z4492,Z541,Z541⟩,⟨(R u60 Z1432 60),(R Z5269 u103 103),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u45 Z2299 45),(R Z6476 u88 88),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3373,(R (R Z7111 u44 44) u88 88),Z3373,Z3373⟩⟩,⟨⟨Z776,(R Z4836 u72 72),Z776,Z776⟩,⟨(R u93 Z1590 93),(R Z5627 u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2506 113),Z6702,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3644,(R Z7378 u44 44),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z3979 u14 14) u72 72) u78 78),(R (R Z7551 u44 44) u64 64),(R u65 Z115 65)⟩,⟨Z1119,(R Z5034 u103 103),Z1119,Z1119⟩,⟨Z1894,(R Z6110 u80 80),Z1894,Z1894⟩,⟨Z2779,Z6829,Z2779,Z2779⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z4184 u14 14) u78 78),(R Z7732 u64 64),(R Z352 u103 103)⟩,⟨Z1354,(R (R Z5152 u14 14) u78 78),Z1354,Z1354⟩,⟨Z2185,Z6350,Z2185,Z2185⟩,⟨(R Z3051 u127 127),(R Z6959 u88 88),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z563,(R Z4740 u72 72),Z563,Z563⟩,⟨(R u29 Z1473 29),Z5432,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2323 109),Z6524,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3460,(R Z7154 u44 44),Z3460,Z3460⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4881 u72 72) u103 103),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1655 u80 80),Z5688,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2523 49),Z6726,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3684,(R Z7421 u80 80),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z4080,(R Z7598 u44 44),(R u20 Z161 20)⟩,⟨Z1169,(R (R Z5089 u14 14) u78 78),Z1169,Z1169⟩,⟨(R u104 Z1963 104),Z6170,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u120 Z2877 120),(R Z6864 u44 44),(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨(R u1 Z408 1),Z4318,(R Z7777 u44 44),(R u1 Z408 1)⟩,⟨Z1391,(R (R Z5185 u14 14) u78 78),Z1391,Z1391⟩,⟨Z2222,(R Z6402 u88 88),Z2222,Z2222⟩,⟨(R (R Z3182 u61 61) u64 64),(R Z7000 u64 64),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨Z593,(R (R (R Z4762 u14 14) u72 72) u78 78),Z593,Z593⟩,⟨(R u93 Z1495 93),Z5512,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2361 109),(R Z6568 u64 64),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3536,(R Z7197 u80 80),Z3536,Z3536⟩⟩,⟨⟨Z962,Z4922,Z962,Z962⟩,⟨Z1737,(R Z5823 u103 103),Z1737,Z1737⟩,⟨Z2575,Z6753,Z2575,Z2575⟩,⟨Z3739,(R Z7442 u80 80),Z3739,Z3739⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3760,(R (R Z7452 u64 64) u80 80),(R u1 Z8 1)⟩,⟨(R Z984 u84 84),Z4928,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1759,Z5958,Z1759,Z1759⟩,⟨(R u49 Z2587 49),(R Z6763 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z189 u72 72),Z4115,(R (R Z7617 u44 44) u64 64),(R Z189 u72 72)⟩,⟨Z1174,(R (R (R Z5094 u14 14) u78 78) u103 103),Z1174,Z1174⟩,⟨Z1989,(R Z6208 u44 44),Z1989,Z1989⟩,⟨(R u49 Z2895 49),Z6871,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z459,Z4336,Z7785,Z459⟩,⟨Z1404,Z5220,Z1404,Z1404⟩,⟨Z2230,Z6412,Z2230,Z2230⟩,⟨Z3206,(R Z7017 u44 44),Z3206,Z3206⟩⟩,⟨⟨Z601,(R Z4771 u72 72),Z601,Z601⟩,⟨Z1500,Z5526,Z1500,Z1500⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6582,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3563,(R Z7241 u44 44),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3824,(R (R Z7487 u64 64) u80 80),(R u65 Z34 65)⟩,⟨(R u20 Z1002 20),Z4970,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1821,Z5992,Z1821,Z1821⟩,⟨(R (R Z2678 u84 84) u124 124),(R Z6791 u80 80),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨(R Z269 u14 14),(R (R Z4143 u14 14) u78 78),(R Z7654 u88 88),(R Z269 u14 14)⟩,⟨(R u20 Z1213 20),(R (R Z5116 u14 14) u78 78),(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨(R u45 Z2096 45),Z6270,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2965,Z6895,Z2965,Z2965⟩⟩,⟨⟨(R Z510 u78 78),Z4424,(R Z7836 u64 64),(R Z510 u78 78)⟩,⟨(R u20 Z1421 20),Z5245,(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨Z2279,(R Z6452 u88 88),Z2279,Z2279⟩,⟨Z3319,(R Z7076 u80 80),Z3319,Z3319⟩⟩,⟨⟨Z729,(R Z4814 u72 72),Z729,Z729⟩,⟨(R u29 Z1556 29),Z5591,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R (R (R Z2460 u40 40) u44 44) u64 64),Z6658,(R (R (R Z2460 u40 40) u44 44) u64 64),(R (R (R Z2460 u40 40) u44 44) u64 64)⟩,⟨Z3616,(R Z7302 u80 80),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3877,(R (R Z7511 u64 64) u88 88),(R u65 Z70 65)⟩,⟨(R u93 Z1083 93),(R Z5004 u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u104 Z1856 104),Z6046,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R Z2760 u56 56),Z6815,(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨Z310,(R (R Z4162 u14 14) u78 78),(R Z7690 u44 44),Z310⟩,⟨Z1335,(R (R Z5138 u14 14) u78 78),Z1335,Z1335⟩,⟨Z2170,(R (R Z6322 u44 44) u80 80),Z2170,Z2170⟩,⟨(R u63 (R u60 Z3006 60) 63),(R Z6940 u80 80),(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨Z547,Z4534,Z547,Z547⟩,⟨Z1451,(R Z5287 u103 103),Z1451,Z1451⟩,⟨(R (R u45 Z2312 45) u61 61),(R Z6486 u88 88),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3393,(R (R Z7117 u64 64) u88 88),Z3393,Z3393⟩⟩,⟨⟨Z786,(R Z4847 u72 72),Z786,Z786⟩,⟨Z1623,Z5656,Z1623,Z1623⟩,⟨(R u113 Z2511 113),Z6714,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3656,(R (R Z7404 u44 44) u80 80),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4000 u72 72),(R Z7567 u88 88),(R u65 Z126 65)⟩,⟨(R Z1143 u88 88),(R (R Z5060 u14 14) u78 78),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1934,(R Z6124 u88 88),Z1934,Z1934⟩,⟨(R u63 Z2807 63),Z6837,(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨Z359,Z4204,(R Z7740 u64 64),Z359⟩,⟨Z1359,(R (R Z5160 u14 14) u78 78),Z1359,Z1359⟩,⟨Z2203,Z6362,Z2203,Z2203⟩,⟨(R (R u60 (R Z3073 u44 44) 60) u64 64),(R (R Z6975 u44 44) u88 88),(R (R u60 (R Z3073 u44 44) 60) u64 64),(R (R u60 (R Z3073 u44 44) 60) u64 64)⟩⟩,⟨⟨Z568,(R Z4749 u72 72),Z568,Z568⟩,⟨(R u93 Z1484 93),Z5449,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2329,(R Z6542 u44 44),Z2329,Z2329⟩,⟨Z3467,(R Z7169 u64 64),Z3467,Z3467⟩⟩,⟨⟨Z908,(R (R Z4907 u14 14) u78 78),Z908,Z908⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5725 u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2530 49),(R Z6736 u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3710,(R (R (R Z7427 u44 44) u80 80) u88 88),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3764,(R (R Z7460 u64 64) u80 80),(R u65 Z21 65)⟩,⟨(R u20 Z990 20),Z4935,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1763,Z5966,Z1763,Z1763⟩,⟨(R u113 Z2603 113),Z6774,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R (R Z193 u72 72) u84 84),(R (R Z4129 u14 14) u78 78),Z7630,(R (R Z193 u72 72) u84 84)⟩,⟨(R Z1196 u88 88),(R (R Z5100 u14 14) u78 78),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R Z2001 u40 40),Z6228,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u113 Z2928 113),Z6876,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z485 u14 14),Z4362,(R Z7818 u44 44),(R Z485 u14 14)⟩,⟨Z1409,Z5225,Z1409,Z1409⟩,⟨Z2236,(R Z6424 u44 44),Z2236,Z2236⟩,⟨(R u63 Z3229 63),(R Z7026 u64 64),(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨Z611,(R Z4777 u72 72),Z611,Z611⟩,⟨(R u29 Z1505 29),Z5535,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2395 45),Z6596,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3574,(R Z7275 u44 44),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3859,(R Z7494 u44 44),(R u1 Z39 1)⟩,⟨(R u20 Z1006 20),Z4977,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R (R Z1840 u40 40) u44 44),Z6006,(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨(R u113 Z2713 113),Z6795,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z292,(R (R Z4147 u14 14) u78 78),(R (R Z7669 u44 44) u88 88),Z292⟩,⟨(R u29 Z1255 29),(R (R Z5120 u14 14) u78 78),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2121 109),(R Z6294 u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2989,Z6899,Z2989,Z2989⟩⟩,⟨⟨Z515,Z4443,(R Z7852 u64 64),Z515⟩,⟨Z1425,Z5253,Z1425,Z1425⟩,⟨(R Z2289 u124 124),(R Z6460 u88 88),(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨Z3335,(R (R Z7081 u64 64) u80 80),Z3335,Z3335⟩⟩,⟨⟨Z750,(R Z4819 u72 72),Z750,Z750⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5601,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u104 Z2472 104),Z6666,(R u104 Z2472 104),(R u104 Z2472 104)⟩,⟨Z3620,(R Z7325 u44 44),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3881,Z7519,(R u1 Z89 1)⟩,⟨Z1107,Z5014,Z1107,Z1107⟩,⟨(R u104 Z1861 104),(R Z6056 u88 88),(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨Z2770,(R Z6820 u88 88),Z2770,Z2770⟩⟩,⟨⟨Z340,(R (R Z4167 u14 14) u78 78),(R Z7712 u44 44),Z340⟩,⟨Z1345,(R (R Z5142 u14 14) u78 78),Z1345,Z1345⟩,⟨Z2177,(R Z6330 u80 80),Z2177,Z2177⟩,⟨Z3041,Z6946,Z3041,Z3041⟩⟩,⟨⟨Z555,Z4666,Z555,Z555⟩,⟨(R (R Z1463 u84 84) u124 124),Z5418,(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u109 Z2316 109),Z6496,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3412,Z7134,Z3412,Z3412⟩⟩,⟨⟨Z796,(R Z4854 u72 72),Z796,Z796⟩,⟨(R Z1630 u64 64),Z5666,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u113 Z2515 113),Z6718,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3672,(R Z7409 u80 80),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4051 u14 14) u78 78),(R Z7573 u88 88),(R u65 Z130 65)⟩,⟨(R Z1147 u88 88),(R (R Z5064 u14 14) u78 78),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z1948 u40 40),Z6136,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R (R Z2839 u103 103) u127 127),Z6846,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z367,(R Z4224 u103 103),(R Z7752 u44 44),Z367⟩,⟨Z1374,(R (R (R Z5167 u14 14) u78 78) u103 103),Z1374,Z1374⟩,⟨(R Z2212 u44 44),Z6382,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6980 u88 88),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z576,(R (R (R Z4755 u14 14) u72 72) u78 78),Z576,Z576⟩,⟨(R u93 Z1488 93),(R Z5473 u103 103),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2334 45),Z6550,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3505,Z7177,Z3505,Z3505⟩⟩,⟨⟨(R Z930 u84 84),(R (R Z4911 u14 14) u78 78),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5733,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2552 113),(R Z6741 u44 44),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3719,(R (R Z7431 u80 80) u88 88),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3771,(R (R Z7471 u44 44) u80 80),(R u65 Z25 65)⟩,⟨(R u20 Z994 20),Z4955,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1788,Z5974,Z1788,Z1788⟩,⟨(R u113 Z2613 113),(R (R Z6781 u80 80) u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4134 u14 14) u78 78),(R Z7637 u88 88),(R u65 Z232 65)⟩,⟨Z1200,(R (R Z5105 u14 14) u78 78),Z1200,Z1200⟩,⟨(R u120 (R u104 Z2070 104) 120),Z6242,(R u120 (R u104 Z2070 104) 120),(R u120 (R u104 Z2070 104) 120)⟩,⟨Z2942,(R Z6883 u64 64),Z2942,Z2942⟩⟩,⟨⟨Z499,Z4375,(R Z7823 u44 44),Z499⟩,⟨Z1413,Z5229,Z1413,Z1413⟩,⟨Z2240,Z6432,Z2240,Z2240⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z7036 u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z615,(R Z4801 u72 72),Z615,Z615⟩,⟨(R u93 Z1528 93),Z5546,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2409 109),(R Z6634 u44 44),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3591,(R Z7291 u64 64),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3863,(R Z7500 u64 64),(R u65 Z62 65)⟩,⟨(R u20 Z1014 20),Z4986,(R u20 Z1014 20),(R u20 Z1014 20)⟩,⟨Z1848,Z6016,Z1848,Z1848⟩,⟨Z2734,Z6803,Z2734,Z2734⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),(R (R Z4152 u14 14) u78 78),(R Z7675 u88 88),(R (R Z297 u72 72) u78 78)⟩,⟨(R u93 Z1287 93),(R (R Z5127 u14 14) u78 78),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2136,(R (R Z6302 u80 80) u88 88),Z2136,Z2136⟩,⟨(R Z2993 u124 124),(R Z6920 u88 88),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z531,Z4472,Z531,Z531⟩,⟨(R u60 Z1429 60),Z5261,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R Z2294 u124 124),(R Z6470 u88 88),(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨Z3351,(R Z7100 u44 44),Z3351,Z3351⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z4830 u72 72) u103 103),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1580 93),(R Z5617 u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2491 49),Z6678,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3639,(R Z7346 u44 44),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3885,(R Z7546 u44 44),(R u1 Z101 1)⟩,⟨Z1114,Z5027,Z1114,Z1114⟩,⟨Z1868,Z6084,Z1868,Z1868⟩,⟨(R u120 Z2775 120),(R Z6826 u88 88),(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z4172 u14 14) u78 78),Z7725,(R (R Z349 u72 72) u103 103)⟩,⟨Z1351,(R (R (R Z5149 u14 14) u78 78) u103 103),Z1351,Z1351⟩,⟨Z2182,(R Z6344 u80 80),Z2182,Z2182⟩,⟨(R (R Z3048 u124 124) u127 127),Z6953,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z560,(R Z4736 u72 72),Z560,Z560⟩,⟨(R u29 Z1469 29),(R Z5423 u103 103),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2320 109),Z6512,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3430,(R Z7144 u64 64),Z3430,Z3430⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4874 u72 72),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1645,Z5675,Z1645,Z1645⟩,⟨(R u113 Z2519 113),Z6722,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3680,(R (R Z7416 u44 44) u80 80),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z4070,(R Z7581 u44 44),(R u20 Z158 20)⟩,⟨Z1158,(R (R Z5068 u14 14) u78 78),Z1158,Z1158⟩,⟨Z1956,Z6150,Z1956,Z1956⟩,⟨(R u120 Z2871 120),Z6854,(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨(R Z377 u40 40),Z4232,(R Z7762 u64 64),(R Z377 u40 40)⟩,⟨Z1384,(R (R Z5176 u14 14) u78 78),Z1384,Z1384⟩,⟨Z2218,Z6392,Z2218,Z2218⟩,⟨(R (R Z3179 u61 61) u64 64),Z6990,(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨(R Z588 u44 44),(R (R (R Z4759 u14 14) u72 72) u78 78),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u93 Z1492 93),(R Z5486 u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2357 109),Z6562,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3528,(R (R Z7190 u80 80) u88 88),Z3528,Z3528⟩⟩,⟨⟨Z934,(R (R Z4915 u14 14) u78 78),Z934,Z934⟩,⟨Z1723,Z5781,Z1723,Z1723⟩,⟨(R u113 Z2556 113),(R Z6747 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3735,(R Z7438 u80 80),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3813,(R Z7477 u80 80),(R u65 Z29 65)⟩,⟨(R u20 Z998 20),Z4961,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R Z1814 u103 103),(R Z5982 u88 88),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2617 113),(R (R Z6786 u44 44) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z247,(R (R Z4138 u14 14) u78 78),(R Z7643 u88 88),Z247⟩,⟨(R u20 Z1206 20),(R (R Z5109 u14 14) u78 78),(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨(R u45 Z2084 45),Z6250,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u60 Z2958 60),(R Z6889 u88 88),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R Z506 u78 78),Z4404,(R Z7830 u44 44),(R Z506 u78 78)⟩,⟨(R u60 Z1417 60),Z5238,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2272,Z6442,Z2272,Z2272⟩,⟨Z3306,(R Z7071 u80 80),Z3306,Z3306⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4805 u72 72) u103 103),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1535 93),(R Z5561 u103 103),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R (R (R Z2456 u40 40) u44 44) u64 64),(R Z6648 u44 44),(R (R (R Z2456 u40 40) u44 44) u64 64),(R (R (R Z2456 u40 40) u44 44) u64 64)⟩,⟨Z3596,(R Z7296 u80 80),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3873,(R Z7506 u88 88),(R u65 Z66 65)⟩,⟨(R u93 Z1070 93),Z4995,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1852,(R Z6028 u64 64),Z1852,Z1852⟩,⟨(R Z2755 u56 56),Z6807,(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨Z302,(R (R Z4156 u14 14) u78 78),(R Z7685 u88 88),Z302⟩,⟨Z1307,(R (R Z5131 u14 14) u78 78),Z1307,Z1307⟩,⟨(R Z2157 u44 44),(R Z6312 u80 80),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R Z2998 u124 124),(R Z6935 u80 80),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z542,Z4496,Z542,Z542⟩,⟨(R u60 (R u20 Z1433 20) 60),(R Z5277 u103 103),(R u60 (R u20 Z1433 20) 60),(R u60 (R u20 Z1433 20) 60)⟩,⟨(R u45 Z2301 45),(R Z6478 u88 88),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3375,(R Z7112 u88 88),Z3375,Z3375⟩⟩,⟨⟨Z782,(R Z4838 u72 72),Z782,Z782⟩,⟨(R u93 Z1591 93),(R Z5630 u103 103),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2507 113),Z6704,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3645,(R (R Z7382 u44 44) u64 64),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z3980 u14 14) u72 72) u78 78),Z7552,(R u65 Z116 65)⟩,⟨Z1127,Z5040,Z1127,Z1127⟩,⟨(R u109 Z1905 109),(R Z6112 u80 80),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2780,Z6830,Z2780,Z2780⟩⟩,⟨⟨Z354,Z4194,(R Z7734 u44 44),Z354⟩,⟨Z1355,(R (R Z5155 u14 14) u78 78),Z1355,Z1355⟩,⟨Z2186,Z6352,Z2186,Z2186⟩,⟨(R u60 Z3054 60),Z6965,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z564,(R Z4741 u72 72),Z564,Z564⟩,⟨(R u29 Z1474 29),(R Z5435 u103 103),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2324 109),Z6528,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3462,(R Z7155 u44 44),Z3462,Z3462⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4887 u72 72),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1656 u80 80) u88 88),Z5693,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2525 49),Z6728,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3686,(R (R Z7422 u64 64) u80 80),Z3686,Z3686⟩⟩⟩,⟨⟨⟨Z163,Z4084,(R Z7612 u44 44),Z163⟩,⟨Z1170,(R (R Z5090 u14 14) u78 78),Z1170,Z1170⟩,⟨(R u104 Z1966 104),(R Z6174 u80 80),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u120 (R u104 Z2878 104) 120),(R Z6865 u44 44),(R u120 (R u104 Z2878 104) 120),(R u120 (R u104 Z2878 104) 120)⟩⟩,⟨⟨(R u65 Z434 65),Z4320,(R Z7779 u44 44),(R u65 Z434 65)⟩,⟨Z1394,Z5208,Z1394,Z1394⟩,⟨Z2223,(R Z6404 u88 88),Z2223,Z2223⟩,⟨(R Z3183 u61 61),(R Z7002 u44 44),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨Z594,(R (R (R Z4763 u14 14) u72 72) u78 78),Z594,Z594⟩,⟨(R u93 Z1496 93),Z5516,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2363 109),(R Z6574 u44 44),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3540,(R Z7199 u80 80),Z3540,Z3540⟩⟩,⟨⟨Z979,Z4923,Z979,Z979⟩,⟨Z1749,(R Z5830 u103 103),Z1749,Z1749⟩,⟨(R u49 Z2576 49),(R Z6757 u44 44),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3741,(R (R Z7443 u64 64) u80 80),Z3741,Z3741⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3761,(R (R Z7454 u44 44) u80 80),(R u1 Z18 1)⟩,⟨(R Z985 u84 84),(R Z4929 u103 103),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1760,Z5960,Z1760,Z1760⟩,⟨(R u49 Z2589 49),(R Z6764 u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),(R (R Z4122 u14 14) u78 78),Z7618,(R (R Z190 u72 72) u84 84)⟩,⟨Z1186,(R (R Z5095 u14 14) u78 78),Z1186,Z1186⟩,⟨Z1996,Z6210,Z1996,Z1996⟩,⟨(R u49 Z2908 49),Z6872,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z475,(R Z4338 u103 103),(R Z7786 u64 64),Z475⟩,⟨Z1406,Z5222,Z1406,Z1406⟩,⟨Z2231,Z6414,Z2231,Z2231⟩,⟨Z3207,(R Z7019 u44 44),Z3207,Z3207⟩⟩,⟨⟨Z605,(R Z4772 u72 72),Z605,Z605⟩,⟨(R u29 Z1501 29),Z5527,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2386 45),Z6584,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3564,(R Z7247 u64 64),Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z35,Z3830,(R (R Z7488 u64 64) u80 80),Z35⟩,⟨(R u20 Z1003 20),(R Z4971 u103 103),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1822,Z5996,Z1822,Z1822⟩,⟨(R u49 Z2682 49),(R (R Z6792 u64 64) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z270,(R (R Z4144 u14 14) u78 78),(R Z7658 u88 88),Z270⟩,⟨Z1215,(R (R Z5117 u14 14) u78 78),Z1215,Z1215⟩,⟨(R u109 Z2110 109),Z6272,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2978,Z6896,Z2978,Z2978⟩⟩,⟨⟨(R Z511 u78 78),Z4426,(R Z7841 u64 64),(R Z511 u78 78)⟩,⟨(R u60 (R u20 Z1422 20) 60),Z5247,(R u60 (R u20 Z1422 20) 60),(R u60 (R u20 Z1422 20) 60)⟩,⟨Z2281,(R Z6454 u88 88),Z2281,Z2281⟩,⟨Z3320,(R Z7077 u80 80),Z3320,Z3320⟩⟩,⟨⟨Z745,(R Z4815 u72 72),Z745,Z745⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5593,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R (R (R Z2461 u40 40) u44 44) u64 64),Z6660,(R (R (R Z2461 u40 40) u44 44) u64 64),(R (R (R Z2461 u40 40) u44 44) u64 64)⟩,⟨Z3617,(R Z7308 u88 88),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3878,(R Z7515 u44 44),(R u65 Z71 65)⟩,⟨Z1095,Z5005,Z1095,Z1095⟩,⟨(R u104 Z1857 104),Z6048,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u120 Z2762 120),(R Z6817 u64 64),(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨Z320,(R (R Z4163 u14 14) u78 78),Z7691,Z320⟩,⟨Z1341,(R (R Z5139 u14 14) u78 78),Z1341,Z1341⟩,⟨Z2171,(R (R Z6324 u44 44) u80 80),Z2171,Z2171⟩,⟨(R u60 Z3009 60),(R Z6941 u80 80),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z548,Z4536,Z548,Z548⟩,⟨(R Z1460 u84 84),(R Z5290 u103 103),(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u109 Z2313 109),(R Z6488 u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3395,(R Z7121 u44 44),Z3395,Z3395⟩⟩,⟨⟨Z787,(R Z4849 u72 72),Z787,Z787⟩,⟨Z1627,Z5657,Z1627,Z1627⟩,⟨(R u113 Z2512 113),Z6715,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3658,(R Z7405 u80 80),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4028 u72 72),(R Z7569 u88 88),(R u65 Z127 65)⟩,⟨(R Z1144 u88 88),(R (R Z5061 u14 14) u78 78),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1943,Z6126,Z1943,Z1943⟩,⟨(R Z2810 u56 56),(R Z6838 u64 64),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨Z361,Z4208,(R Z7748 u44 44),Z361⟩,⟨Z1360,(R (R Z5163 u14 14) u78 78),Z1360,Z1360⟩,⟨Z2209,(R Z6374 u44 44),Z2209,Z2209⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),(R Z6976 u88 88),(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩,⟨⟨Z570,(R (R (R Z4751 u14 14) u72 72) u78 78),Z570,Z570⟩,⟨(R u93 Z1485 93),(R Z5456 u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2330 45),(R Z6544 u44 44),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3491,(R Z7171 u64 64),Z3491,Z3491⟩⟩,⟨⟨Z926,(R (R Z4908 u14 14) u78 78),Z926,Z926⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5726 u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2549 113),Z6737,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3712,(R (R Z7428 u80 80) u88 88),Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3765,(R (R Z7468 u44 44) u80 80),(R u65 Z22 65)⟩,⟨(R u20 Z991 20),Z4952,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1765,Z5968,Z1765,Z1765⟩,⟨(R u113 Z2604 113),(R Z6778 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4130 u14 14) u78 78),(R Z7631 u64 64),(R u1 Z195 1)⟩,⟨(R Z1197 u88 88),(R (R Z5102 u14 14) u78 78),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R Z2002 u40 40),(R Z6232 u64 64),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u113 Z2933 113),(R Z6877 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z488,Z4370,(R Z7820 u44 44),Z488⟩,⟨Z1410,Z5226,Z1410,Z1410⟩,⟨Z2237,Z6426,Z2237,Z2237⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7027,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z612 u80 80),(R Z4779 u72 72),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1507 29),Z5536,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u63 (R u45 Z2396 45) 63),(R Z6600 u64 64),(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨Z3575,(R Z7276 u44 44),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3860,Z7495,(R u1 Z42 1)⟩,⟨(R u20 Z1007 20),Z4979,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨(R (R Z1843 u40 40) u44 44),Z6008,(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R u113 Z2719 113),(R Z6799 u44 44),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R (R Z4148 u14 14) u78 78),(R (R Z7671 u44 44) u88 88),(R (R Z294 u72 72) u78 78)⟩,⟨Z1278,(R (R Z5121 u14 14) u78 78),Z1278,Z1278⟩,⟨(R u109 Z2122 109),(R Z6296 u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2990,Z6901,Z2990,Z2990⟩⟩,⟨⟨Z518,Z4444,Z518,Z518⟩,⟨(R u60 Z1426 60),Z5256,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R Z2291 u124 124),(R (R Z6465 u44 44) u88 88),(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3337,(R Z7083 u88 88),Z3337,Z3337⟩⟩,⟨⟨Z767,(R Z4821 u72 72),Z767,Z767⟩,⟨(R u29 Z1567 29),Z5603,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u104 Z2475 104),Z6668,(R u104 Z2475 104),(R u104 Z2475 104)⟩,⟨Z3632,Z7330,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3882,Z7520,(R u1 Z90 1)⟩,⟨Z1108,Z5019,Z1108,Z1108⟩,⟨(R u104 Z1862 104),Z6078,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u120 Z2771 120),(R (R Z6822 u44 44) u88 88),(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨Z343,(R (R Z4168 u14 14) u78 78),(R Z7715 u44 44),Z343⟩,⟨Z1347,(R (R Z5143 u14 14) u78 78),Z1347,Z1347⟩,⟨Z2178,(R Z6334 u80 80),Z2178,Z2178⟩,⟨Z3045,(R Z6947 u88 88),Z3045,Z3045⟩⟩,⟨⟨Z556,Z4687,Z556,Z556⟩,⟨(R (R Z1464 u84 84) u124 124),Z5419,(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u109 Z2317 109),Z6500,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3417,(R Z7138 u44 44),Z3417,Z3417⟩⟩,⟨⟨Z797,(R Z4857 u72 72),Z797,Z797⟩,⟨(R Z1631 u64 64),Z5667,(R Z1631 u64 64),(R Z1631 u64 64)⟩,⟨(R u113 Z2516 113),(R Z6719 u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3674,(R (R Z7410 u64 64) u80 80),Z3674,Z3674⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4052 u14 14) u78 78),(R Z7575 u88 88),Z141⟩,⟨Z1148,(R (R (R Z5065 u14 14) u78 78) u103 103),Z1148,Z1148⟩,⟨(R u104 Z1951 104),(R Z6142 u44 44),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u120 Z2867 120),(R Z6847 u64 64),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z370,Z4227,(R (R Z7753 u44 44) u64 64),Z370⟩,⟨Z1380,(R (R (R Z5170 u14 14) u78 78) u103 103),Z1380,Z1380⟩,⟨(R Z2214 u44 44),Z6384,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z6981 u64 64) u88 88),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z577,(R (R (R Z4756 u14 14) u72 72) u78 78),Z577,Z577⟩,⟨(R u93 Z1489 93),Z5476,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2335 45),Z6552,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3506,(R Z7181 u44 44),Z3506,Z3506⟩⟩,⟨⟨(R Z931 u84 84),(R (R Z4912 u14 14) u78 78),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5736,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2553 113),Z6742,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3721,(R (R Z7432 u80 80) u88 88),Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3773,(R (R Z7472 u44 44) u80 80),(R u65 Z26 65)⟩,⟨(R u20 Z995 20),(R Z4958 u103 103),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1789,Z5976,Z1789,Z1789⟩,⟨(R u113 Z2614 113),(R Z6782 u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4135 u14 14) u78 78),(R Z7638 u88 88),(R u65 Z233 65)⟩,⟨(R u20 Z1202 20),(R (R Z5106 u14 14) u78 78),(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R u120 (R u104 Z2073 104) 120),Z6244,(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,⟨Z2946,(R Z6886 u80 80),Z2946,Z2946⟩⟩,⟨⟨Z500,Z4388,(R Z7825 u44 44),Z500⟩,⟨Z1414,Z5230,Z1414,Z1414⟩,⟨Z2241,Z6434,Z2241,Z2241⟩,⟨(R u63 (R Z3237 u61 61) 63),(R Z7068 u80 80),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨(R Z616 u80 80),(R Z4802 u72 72),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1530 93),(R Z5551 u103 103),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2412 109),(R Z6636 u44 44),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3593,(R Z7292 u64 64),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3864,(R Z7501 u88 88),(R u65 Z63 65)⟩,⟨(R u20 Z1015 20),Z4991,(R u20 Z1015 20),(R u20 Z1015 20)⟩,⟨(R u104 Z1849 104),Z6020,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨Z2743,Z6804,Z2743,Z2743⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z4153 u14 14) u78 78),(R (R Z7677 u64 64) u88 88),(R Z298 u78 78)⟩,⟨(R u93 Z1292 93),(R (R Z5128 u14 14) u78 78),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2145,(R (R Z6304 u80 80) u88 88),Z2145,Z2145⟩,⟨(R Z2994 u124 124),(R Z6925 u44 44),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z533,Z4487,Z533,Z533⟩,⟨(R u20 Z1430 20),Z5263,(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R u45 Z2297 45),(R Z6472 u88 88),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3353,(R Z7106 u64 64),Z3353,Z3353⟩⟩,⟨⟨(R Z773 u80 80),(R Z4831 u72 72),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1581 93),Z5620,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2498 49),(R Z6686 u64 64),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3641,(R Z7355 u44 44),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3886,(R Z7547 u44 44),(R u1 Z103 1)⟩,⟨Z1116,(R Z5029 u103 103),Z1116,Z1116⟩,⟨Z1871,Z6086,Z1871,Z1871⟩,⟨(R u120 Z2776 120),(R Z6827 u88 88),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R Z4182 u14 14) u78 78),Z7730,(R (R Z350 u72 72) u103 103)⟩,⟨Z1352,(R (R Z5150 u14 14) u78 78),Z1352,Z1352⟩,⟨Z2183,(R (R Z6346 u64 64) u80 80),Z2183,Z2183⟩,⟨(R Z3049 u124 124),Z6956,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z561,(R Z4737 u72 72),Z561,Z561⟩,⟨(R u29 Z1470 29),Z5425,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2321 109),Z6514,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3434,(R Z7152 u44 44),Z3434,Z3434⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4876 u72 72) u103 103),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5678,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2521 113),(R Z6724 u44 44),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3682,(R Z7417 u80 80),Z3682,Z3682⟩⟩⟩,⟨⟨⟨Z159,Z4074,Z7582,Z159⟩,⟨Z1161,(R (R Z5071 u14 14) u78 78),Z1161,Z1161⟩,⟨(R u104 Z1961 104),Z6154,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u120 (R u104 Z2872 104) 120),(R Z6855 u64 64),(R u120 (R u104 Z2872 104) 120),(R u120 (R u104 Z2872 104) 120)⟩⟩,⟨⟨(R Z378 u40 40),Z4314,(R Z7768 u64 64),(R Z378 u40 40)⟩,⟨Z1385,(R (R Z5178 u14 14) u78 78),Z1385,Z1385⟩,⟨Z2219,Z6396,Z2219,Z2219⟩,⟨(R (R Z3180 u61 61) u64 64),(R Z6994 u44 44),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨(R Z590 u44 44),(R (R (R (R Z4760 u14 14) u72 72) u78 78) u103 103),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u93 Z1493 93),Z5494,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2358 109),Z6564,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3530,(R Z7191 u80 80),Z3530,Z3530⟩⟩,⟨⟨Z936,(R (R Z4916 u14 14) u78 78),Z936,Z936⟩,⟨Z1735,Z5800,Z1735,Z1735⟩,⟨(R u113 Z2557 113),Z6748,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3737,(R Z7439 u80 80),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3816,(R (R Z7478 u64 64) u80 80),(R u65 Z30 65)⟩,⟨(R u20 Z999 20),Z4966,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1815,(R Z5984 u88 88),Z1815,Z1815⟩,⟨Z2626,(R Z6787 u80 80),Z2626,Z2626⟩⟩,⟨⟨Z251,(R (R Z4139 u14 14) u78 78),(R (R Z7645 u44 44) u88 88),Z251⟩,⟨(R u20 Z1207 20),(R (R Z5110 u14 14) u78 78),(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨(R u45 Z2089 45),Z6252,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u60 Z2959 60),Z6891,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R Z507 u78 78),Z4415,(R (R Z7831 u44 44) u64 64),(R Z507 u78 78)⟩,⟨(R u20 Z1418 20),(R Z5239 u103 103),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨Z2273,Z6444,Z2273,Z2273⟩,⟨(R u120 Z3310 120),(R Z7072 u80 80),(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4806 u72 72),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1553,(R Z5564 u103 103),Z1553,Z1553⟩,⟨(R (R Z2457 u40 40) u44 44),(R (R Z6652 u44 44) u64 64),(R (R Z2457 u40 40) u44 44),(R (R Z2457 u40 40) u44 44)⟩,⟨Z3613,(R Z7297 u80 80),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3874,(R Z7507 u88 88),(R u65 Z67 65)⟩,⟨(R u93 Z1076 93),Z4997,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1853,Z6030,Z1853,Z1853⟩,⟨(R Z2756 u56 56),(R Z6811 u44 44),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨Z307,(R (R (R Z4158 u14 14) u78 78) u103 103),(R (R Z7686 u64 64) u88 88),Z307⟩,⟨Z1327,(R (R Z5132 u14 14) u78 78),Z1327,Z1327⟩,⟨(R Z2159 u44 44),(R Z6314 u80 80),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2999,(R Z6936 u80 80),Z2999,Z2999⟩⟩,⟨⟨Z544,Z4520,Z544,Z544⟩,⟨Z1440,Z5279,Z1440,Z1440⟩,⟨(R u45 Z2302 45),(R Z6480 u88 88),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3376,(R Z7113 u88 88),Z3376,Z3376⟩⟩,⟨⟨Z783,(R Z4839 u72 72),Z783,Z783⟩,⟨(R u93 Z1593 93),Z5633,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2508 113),(R Z6708 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3651,(R Z7398 u80 80),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3990 u72 72),(R Z7556 u64 64),(R u65 Z117 65)⟩,⟨Z1128,Z5049,Z1128,Z1128⟩,⟨(R u109 Z1906 109),Z6118,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2787,(R Z6832 u44 44),Z2787,Z2787⟩⟩,⟨⟨Z355,Z4196,Z7736,Z355⟩,⟨Z1356,(R (R (R Z5157 u14 14) u78 78) u103 103),Z1356,Z1356⟩,⟨Z2187,(R Z6354 u88 88),Z2187,Z2187⟩,⟨(R u60 Z3056 60),Z6966,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z565,(R (R Z4743 u72 72) u103 103),Z565,Z565⟩,⟨(R u29 Z1475 29),Z5438,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2325 109),(R Z6532 u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3463,(R Z7156 u44 44),Z3463,Z3463⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4896 u72 72),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1657 u80 80) u88 88),Z5700,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2527 49),Z6729,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3688,(R (R Z7423 u80 80) u88 88),Z3688,Z3688⟩⟩⟩,⟨⟨⟨Z176,Z4088,(R Z7613 u44 44),Z176⟩,⟨Z1171,(R (R Z5091 u14 14) u78 78),Z1171,Z1171⟩,⟨Z1967,(R Z6186 u88 88),Z1967,Z1967⟩,⟨(R u120 (R u104 Z2880 104) 120),(R Z6867 u44 44),(R u120 (R u104 Z2880 104) 120),(R u120 (R u104 Z2880 104) 120)⟩⟩,⟨⟨(R u65 Z441 65),Z4322,(R Z7780 u44 44),(R u65 Z441 65)⟩,⟨Z1395,Z5211,Z1395,Z1395⟩,⟨Z2224,Z6406,Z2224,Z2224⟩,⟨Z3195,Z7007,Z3195,Z3195⟩⟩,⟨⟨Z595,(R (R (R Z4766 u14 14) u72 72) u78 78),Z595,Z595⟩,⟨(R u93 Z1497 93),Z5521,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R Z2381 u78 78),(R Z6576 u44 44),(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3542,(R (R Z7201 u64 64) u80 80),Z3542,Z3542⟩⟩,⟨⟨Z980,Z4924,Z980,Z980⟩,⟨Z1753,Z5845,Z1753,Z1753⟩,⟨(R u49 Z2578 49),Z6758,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3756,(R Z7444 u80 80),Z3756,Z3756⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34866 ok34866)
