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
private def s20270 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1130504670935449612) (lf 57349) (lf 57349)) (node (lf 15503515783) (lf 96766418878476) (lf 15503515783) (lf 15503515783)) (lf 114912455614601) (lf 9445881521099197104318)) (node (node (lf 13490004103) (lf 891797948437413910) (lf 13490004103) (lf 13490004103)) (node (lf 97318524477583) (lf 127553416003606) (lf 97318524477583) (lf 97318524477583)) (lf 2056413) (lf 3211591)) (node (node (lf 97316511015049) (lf 16845766704) (lf 97316511015049) (lf 97316511015049)) (node (lf 135801968320663) (lf 129754184122416) (lf 135801968320663) (lf 135801968320663)) (lf 15638241477) (lf 105562780467216)) (node (node (lf 18143619768329) (lf 2097307) (lf 18143619768329) (lf 18143619768329)) (node (lf 12953559221) (lf 1153052362060709992) (lf 12953559221) (lf 12953559221)) (lf 7449976881) (lf 1474612))) (node (node (node (lf 2483200005) (lf 1107970729880502284) (lf 2483200005) (lf 2483200005)) (node (lf 15637815461) (lf 1044913185855111182) (lf 15637815461) (lf 15637815461)) (lf 183625824583750) (lf 3178761)) (node (node (lf 13624270987) (lf 138001057775648) (lf 13624270987) (lf 13624270987)) (node (lf 3288719377) (lf 882802288551657504) (lf 3288719377) (lf 3288719377)) (lf 761941) (lf 3473755)) (node (node (lf 14161207443) (lf 1071957876786708536) (lf 14161207443) (lf 14161207443)) (node (lf 101717107974297) (lf 108864805060676) (lf 101717107974297) (lf 101717107974297)) (lf 7986798631) (lf 7822230214356251344912)) (node (node (lf 237595) (lf 8707493781512778776584) (lf 237595) (lf 237595)) (lf 17114341567) (lf 16443547861) (lf 1835104))) (node (node (node (lf 1543577607) (lf 114359612325902) (lf 1543577607) (lf 1543577607)) (node (lf 15772000427) (lf 114359141662740) (lf 15772000427) (lf 15772000427)) (lf 64327135043605) (lf 3162407)) (node (node (lf 95118293049477) (lf 11007123492) (lf 95118293049477) (lf 95118293049477)) (node (lf 864788446912544912) (lf 127557308317728) (lf 864788446912544912) (lf 864788446912544912)) (lf 1843297) (lf 3375473)) (node (node (lf 99516339658901) (lf 1107993270875504708) (lf 99516339658901) (lf 99516339658901)) (node (lf 12953526425) (lf 13960265798) (lf 12953526425) (lf 12953526425)) (lf 1908967) (lf 95667980976156)) (node (node (lf 18143888220177) (lf 140746615422984) (lf 18143888220177) (lf 18143888220177)) (lf 1153027620231151792) (lf 140204310192311) (lf 9371846809433940754486))) (node (node (node (lf 13355901063) (lf 882790749048438804) (lf 13355901063) (lf 13355901063)) (node (lf 130303739076749) (lf 1153051256911921172) (lf 130303739076749) (lf 130303739076749)) (lf 135804116164807) (lf 3178809)) (node (node (lf 95667109314694) (lf 1044926383417786406) (lf 95667109314694) (lf 95667109314694)) (node (lf 134702591025301) (lf 1153029267886997542) (lf 134702591025301) (lf 134702591025301)) (lf 1990885) (lf 3539327)) (node (node (lf 84023517546404981246148614) (lf 127557308735592) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1564827) (lf 1071984268622545000) (lf 1564827) (lf 1564827)) (lf 130307833233580) (lf 95669054717996)) (node (node (lf 15369347237) (lf 127552476479496) (lf 15369347237) (lf 15369347237)) (lf 127008023060679) (lf 140753864818872) (lf 1130500272620437512)))) (node (node (node (node (lf 1138821) (lf 1130512367516958732) (lf 1138821) (lf 1138821)) (node (lf 11879637157) (lf 129751768203276) (lf 11879637157) (lf 11879637157)) (lf 128106595131529) (lf 141304358772929)) (node (node (lf 10268778629) (lf 16845553686) (lf 10268778629) (lf 10268778629)) (node (lf 7010555477762724118670) (lf 17181098006) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 2056415) (lf 3457357)) (node (node (lf 114910844559501) (lf 1071953478740197424) (lf 114910844559501) (lf 114910844559501)) (node (lf 9076626847213796245654) (lf 1153051258790969392) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 15906676901) (lf 123154966773776)) (node (node (lf 31338296188949) (lf 1130534363923857512) (lf 31338296188949) (lf 31338296188949)) (lf 12685058205) (lf 202317522337840) (lf 1490998))) (node (node (node (lf 10000343173) (lf 698140415144149006) (lf 10000343173) (lf 10000343173)) (node (lf 12416589961) (lf 936856484162600974) (lf 12416589961) (lf 12416589961)) (lf 15034097864) (lf 3162383)) (node (node (lf 1946263563) (lf 16846028832) (lf 1946263563) (lf 1946263563)) (node (lf 4362477585) (lf 1062946276330831904) (lf 4362477585) (lf 4362477585)) (lf 15101304989) (lf 3473761)) (node (node (lf 15944596496403) (lf 891820488761327684) (lf 15944596496403) (lf 15944596496403)) (node (lf 12953526455) (lf 1062963874422947908) (lf 12953526455) (lf 12953526455)) (lf 15638257863) (lf 85772107743256)) (node (node (lf 1269907) (lf 81372987424776) (lf 1269907) (lf 1269907)) (lf 1144019871287656622) (lf 69826975031351) (lf 7084360466799689891884))) (node (node (node (lf 4764852231) (lf 1130531059349127182) (lf 4764852231) (lf 4764852231)) (node (lf 1417261) (lf 936849887495389204) (lf 1417261) (lf 1417261)) (lf 121510330671253) (lf 3326247)) (node (node (lf 774704907278172292) (lf 1071946881670430756) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 16308936883) (lf 15838576672) (lf 16308936883) (lf 16308936883)) (lf 193520556818464) (lf 3162487)) (node (node (lf 117110136316053) (lf 13288824902) (lf 117110136316053) (lf 117110136316053)) (node (lf 1007677) (lf 130855172161606) (lf 1007677) (lf 1007677)) (lf 1925227) (lf 116558702215196)) (node (node (lf 53328528777233) (lf 1153012773199069192) (lf 53328528777233) (lf 53328528777233)) (lf 5704851525) (lf 16577896633) (lf 137998641618964))) (node (node (node (lf 13745036271623) (lf 10403086356) (lf 13745036271623) (lf 13745036271623)) (node (lf 8707709976289488486540) (lf 114359275880470) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 1108007568553951430) (lf 3359035)) (node (node (lf 26939175854093) (lf 1130534359494672422) (lf 26939175854093) (lf 26939175854093)) (node (lf 9002857885867424759956) (lf 17181229094) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 133056612319460) (lf 7379382255796850196496)) (node (node (lf 118207768879239) (lf 138005085552756) (lf 118207768879239) (lf 118207768879239)) (node (lf 2056371) (lf 140753461969006) (lf 2056371) (lf 2056371)) (lf 8523735087) (lf 116559775957036)) (node (node (lf 99517413499013) (lf 135249057988616) (lf 99517413499013) (lf 99517413499013)) (lf 126457260597382) (lf 1007723) (lf 1130531058946473992)))) (node (node (node (node (lf 1204363) (lf 1044920335097200652) (lf 1204363) (lf 1204363)) (node (lf 12416589991) (lf 675618011578810382) (lf 12416589991) (lf 12416589991)) (lf 1044949476249747592) (lf 3187075)) (node (node (lf 110511187435657) (lf 1130534358420930582) (lf 110511187435657) (lf 110511187435657)) (node (lf 8781505959783715618958) (lf 1071946878649925664) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 1728667) (lf 3457359)) (node (node (lf 7674638247921714299016) (lf 1130511270958104632) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 31339772813337) (lf 936857586492817464) (lf 31339772813337) (lf 31339772813337)) (lf 9003074085041038983332) (lf 7084324422609508073488)) (node (node (lf 101715094462613) (lf 1130538761970434152) (lf 101715094462613) (lf 101715094462613)) (lf 4362592311) (lf 16443662515) (lf 123158187999296))) (node (node (node (lf 11074117765) (lf 1130494775464869902) (lf 11074117765) (lf 11074117765)) (node (lf 1044936280432230564) (lf 127552879132686) (lf 1044936280432230564) (lf 1044936280432230564)) (lf 14430150867) (lf 3473693)) (node (node (lf 3020136461) (lf 138004682096672) (lf 3020136461) (lf 3020136461)) (node (lf 97318524526737) (lf 140749836845088) (lf 97318524526737) (lf 97318524526737)) (lf 794719) (lf 3162467)) (node (node (lf 46732801187861) (lf 16845930564) (lf 46732801187861) (lf 46732801187861)) (node (lf 12953526453) (lf 130855037943876) (lf 12953526453) (lf 12953526453)) (lf 16040911015) (lf 123155503644696)) (node (node (lf 85837127663781805736280076) (lf 7305586267904576503816) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 11806208975238779568176) (lf 16577880247) (lf 105564659515436))) (node (node (node (lf 9597689991) (lf 1130538755930636302) (lf 9597689991) (lf 9597689991)) (node (lf 59926403915789) (lf 936856484565254164) (lf 59926403915789) (lf 59926403915789)) (lf 1098999269653364884) (lf 3522861)) (node (node (lf 9961448974183116652550) (lf 882796796832153638) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1482805) (lf 96768029491236) (lf 1482805) (lf 1482805)) (lf 1153045214564942032) (lf 3187075)) (node (node (lf 6641530511650192507012) (lf 1071965573368102982) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 94905178124558540946620442) (lf 1153052359779008582) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 15772246187) (lf 139648446742556)) (node (node (lf 53330676293657) (lf 936856483759947784) (lf 53330676293657) (lf 53330676293657)) (lf 125358554284229) (lf 17248985321) (lf 138004682096667))) (node (node (node (lf 9740205143286557491204) (lf 1071941933398343700) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 26941189349415) (lf 96767089967126) (lf 26941189349415) (lf 26941189349415)) (lf 1108007568553853078) (lf 3375425)) (node (node (lf 18143082815497) (lf 140748629696550) (lf 18143082815497) (lf 18143082815497)) (node (lf 1499191) (lf 1153029268558086192) (lf 1499191) (lf 1499191)) (lf 7047258181) (lf 6641530507245635469328)) (node (node (lf 963870386017198226) (lf 15838961772) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 9224227824150015983770) (lf 17181769832) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 140203773452463) (lf 98967723868206)) (node (node (lf 1324087980348203014) (lf 78074720927756) (lf 1324087980348203014) (lf 1324087980348203014)) (lf 57729259987013) (lf 14093884496544902529118) (lf 698136016963354636)))) (node (node (node (node (lf 1409359877) (lf 1071941932861472780) (lf 1409359877) (lf 1409359877)) (node (lf 15637880999) (lf 882783596853854222) (lf 15637880999) (lf 15637880999)) (lf 7315431437) (lf 3350935)) (node (node (lf 1006739467) (lf 90170355646496) (lf 1006739467) (lf 1006739467)) (node (lf 26941189365777) (lf 114360349671456) (lf 26941189365777) (lf 26941189365777)) (lf 1810525) (lf 3424599)) (node (node (lf 1543675923) (lf 138002669436984) (lf 1543675923) (lf 1543675923)) (node (lf 1405154423445291032) (lf 129754720993336) (lf 1405154423445291032) (lf 1405154423445291032)) (lf 7047274567) (lf 7895990169053459496976)) (node (node (lf 101165338640532) (lf 1108016360619688046) (lf 101165338640532) (lf 101165338640532)) (lf 8523341879) (lf 9224480056519836713138) (lf 1736788))) (node (node (node (lf 13221798021) (lf 882790748645785614) (lf 13221798021) (lf 13221798021)) (node (lf 1044936280432214152) (lf 1153049057485979662) (lf 1044936280432214152) (lf 1044936280432214152)) (lf 14430134419) (lf 3227941)) (node (node (lf 95118293049483) (lf 1130504672546062372) (lf 95118293049483) (lf 95118293049483)) (node (lf 12953460909) (lf 13288128544) (lf 12953460909) (lf 12953460909)) (lf 1040479) (lf 3260777)) (node (node (lf 99516339626131) (lf 1071964473856475204) (lf 99516339626131) (lf 99516339626131)) (node (lf 1515701) (lf 8781695121958818873412) (lf 1515701) (lf 1515701)) (lf 9076870068535266164902) (lf 7379562404179991855128)) (node (node (lf 990878240020267148) (lf 828737101985218568) (lf 990878240020267148) (lf 990878240020267148)) (lf 11806208974138999439392) (lf 16577781943) (lf 7379517380278345973806))) (node (node (node (lf 10134610055) (lf 1130494775867523092) (lf 10134610055) (lf 10134610055)) (node (lf 130304007577765) (lf 127553281785876) (lf 130304007577765) (lf 130304007577765)) (lf 1761367) (lf 3211569)) (node (node (lf 79174434898054) (lf 114360350629926) (lf 79174434898054) (lf 79174434898054)) (node (lf 64325255864341) (lf 129753378816036) (lf 64325255864341) (lf 64325255864341)) (lf 140752589652176) (lf 3383707)) (node (node (lf 7822230220957683957892) (lf 1130538759688732742) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1548443) (lf 16376266868) (lf 1548443) (lf 1548443)) (lf 15906717924) (lf 7084360458003596869660)) (node (node (lf 1315106069726666756) (lf 108860778528776) (lf 1315106069726666756) (lf 1315106069726666756)) (lf 125358554259588) (lf 140753999134952) (lf 1130485978969063432))) (node (node (node (lf 9731907719) (lf 747682760361295894) (lf 9731907719) (lf 9731907719)) (node (lf 25841409253391) (lf 107762206408726) (lf 25841409253391) (lf 25841409253391)) (lf 12765696389844770111514) (lf 3547567)) (node (node (lf 10035244966473436872712) (lf 891809493645049904) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 93696104730989123407855638) (lf 1044949474571255856) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 7852564517) (lf 94567664025616)) (node (node (lf 1253401) (lf 16375832692) (lf 1253401) (lf 1253401)) (node (lf 4362575901) (lf 17181818990) (lf 4362575901) (lf 4362575901)) (lf 139654017663150) (lf 1425454)) (node (node (lf 12282355879) (lf 1062926485121400844) (lf 12282355879) (lf 12282355879)) (lf 114912455614661) (lf 141304358953199) (lf 738675560435449868))))) (node (node (node (node (node (lf 155653) (lf 882790748511567884) (lf 155653) (lf 155653)) (node (lf 100617059360903) (lf 936856484028383244) (lf 100617059360903) (lf 100617059360903)) (lf 128106595147913) (lf 9408965512754617893054)) (node (node (lf 84122371432581) (lf 1130512368188047382) (lf 84122371432581) (lf 84122371432581)) (node (lf 131403519221927) (lf 129752439291926) (lf 131403519221927) (lf 131403519221927)) (lf 1810587) (lf 3293511)) (node (node (lf 114908697059465) (lf 1044931880975925296) (lf 114908697059465) (lf 114908697059465)) (node (lf 7010591510958326464662) (lf 130853695766576) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 15638241445) (lf 109960827043856)) (node (node (lf 31338296188951) (lf 2097403) (lf 31338296188951) (lf 31338296188951)) (node (lf 12953559213) (lf 1153052362329145452) (lf 12953559213) (lf 12953559213)) (lf 7449944113) (lf 139650057355316))) (node (node (node (lf 4630683653) (lf 1130538755796418572) (lf 4630683653) (lf 4630683653)) (node (lf 12416491657) (lf 1062927584633028622) (lf 12416491657) (lf 12416491657)) (lf 183625824583694) (lf 3211529)) (node (node (lf 13624500363) (lf 138001863180320) (lf 13624500363) (lf 13624500363)) (node (lf 35737416605713) (lf 891809487940616224) (lf 35737416605713) (lf 35737416605713)) (lf 6241820701) (lf 3318163)) (node (node (lf 14161436819) (lf 1130534360702631992) (lf 14161436819) (lf 14161436819)) (node (lf 12416639157) (lf 1153030369411907652) (lf 12416639157) (lf 12416639157)) (lf 6912794663) (lf 100065222246416)) (node (node (lf 221203) (lf 78074452492296) (lf 221203) (lf 221203)) (lf 12819292335) (lf 16443547829) (lf 2080894))) (node (node (node (lf 2617319431) (lf 10403037198) (lf 2617319431) (lf 2617319431)) (node (lf 11745452171) (lf 9932374036) (lf 11745452171) (lf 11745452171)) (lf 12544308438262509879316) (lf 3211559)) (node (node (lf 702640716170477700) (lf 16845668388) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 3691421747) (lf 129756331606048) (lf 3691421747) (lf 3691421747)) (lf 193520556818524) (lf 3408241)) (node (node (lf 117108525703317) (lf 1130538759554515012) (lf 117108525703317) (lf 117108525703317)) (node (lf 1515673) (lf 1044949476047650886) (lf 1515673) (lf 1515673)) (lf 15638241481) (lf 98966515908636)) (node (node (lf 35736342732825) (lf 90169080578056) (lf 35736342732825) (lf 35736342732825)) (lf 1153027620231119024) (lf 9372058511608756486326) (lf 109964048269376))) (node (node (node (lf 13356032135) (lf 1130511268542185492) (lf 13356032135) (lf 13356032135)) (node (lf 6936768500368374268044) (lf 747680004065984534) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 118211661586583) (lf 3211577)) (node (node (lf 1187857) (lf 1130531060959739942) (lf 1187857) (lf 1187857)) (node (lf 134702322458773) (lf 13960003622) (lf 134702322458773) (lf 134702322458773)) (lf 1925351) (lf 5756068777307456864272)) (node (node (lf 100615582834835) (lf 130855843618926) (lf 100615582834835) (lf 100615582834835)) (node (lf 2056383) (lf 140753059315816) (lf 2056383) (lf 2056383)) (lf 15906668716) (lf 98967589650476)) (node (node (lf 12148056197) (lf 129751499767816) (lf 12148056197) (lf 12148056197)) (lf 118210990497927) (lf 2056315) (lf 1130511267736879112)))) (node (node (node (node (lf 1204357) (lf 114359612309516) (lf 1204357) (lf 1204357)) (node (lf 12416508069) (lf 17181016076) (lf 12416508069) (lf 12416508069)) (lf 1044949476249747652) (lf 17248821441)) (node (node (lf 110511187370117) (lf 1044920335768289302) (lf 110511187370117) (lf 110511187370117)) (node (lf 8781505959783715651750) (lf 1153051257046138902) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1826971) (lf 3490125)) (node (node (lf 114910844559497) (lf 1130534360165761072) (lf 114910844559497) (lf 114910844559497)) (node (lf 9076653869361651826838) (lf 1153052358302613552) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 16443547845) (lf 1179664)) (node (node (lf 31337759285257) (lf 1099005862830047336) (lf 31337759285257) (lf 31337759285257)) (lf 12684992669) (lf 7986913395) (lf 139650191573046))) (node (node (node (lf 11074084997) (lf 85221680873486) (lf 11074084997) (lf 11074084997)) (node (lf 15637815433) (lf 1153029266276384782) (lf 15637815433) (lf 15637815433)) (lf 14027391120) (lf 3522833)) (node (node (lf 24740957921293) (lf 1269792) (lf 24740957921293) (lf 24740957921293)) (node (lf 11215908654132681342992) (lf 1071953475719790624) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 14832803997) (lf 3490145)) (node (node (lf 29139004497941) (lf 1130512371275055172) (lf 29139004497941) (lf 29139004497941)) (node (lf 12416639129) (lf 1071971073677705284) (lf 12416639129) (lf 12416639129)) (lf 15638257831) (lf 7084252369413516525592)) (node (node (lf 1269899) (lf 6124994647185017716744) (lf 1269899) (lf 1269899)) (lf 1581121) (lf 13798700558169410289718) (lf 7822230229749414133804))) (node (node (node (lf 2617434119) (lf 1130533258372415502) (lf 2617434119) (lf 2617434119)) (node (lf 26941055082509) (lf 101165002326036) (lf 26941055082509) (lf 26941055082509)) (lf 134704470204565) (lf 3375405)) (node (node (lf 774704907479523460) (lf 1130537657895387172) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 12282388627) (lf 15972810784) (lf 12282388627) (lf 12282388627)) (lf 193520556802080) (lf 3252619)) (node (node (lf 99516339626117) (lf 16845946950) (lf 99516339626117) (lf 99516339626117)) (node (lf 516139) (lf 134153707094086) (lf 516139) (lf 516139)) (lf 16040960235) (lf 117658213859356)) (node (node (lf 53330676293661) (lf 96766150443016) (lf 53330676293661) (lf 53330676293661)) (lf 11953940565910847266820) (lf 17249001705) (lf 16844587035))) (node (node (node (lf 40133315338247) (lf 16845537300) (lf 40133315338247) (lf 40133315338247)) (node (lf 8707709974640019669132) (lf 10066591766) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 999917328870719638) (lf 3391803)) (node (node (lf 18143082831881) (lf 1130537658029604902) (lf 18143082831881) (lf 18143082831881)) (node (lf 9002839869819446395028) (lf 101166881374256) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 1876069) (lf 7822104113566684741648)) (node (node (lf 118209782161559) (lf 138005219770486) (lf 118209782161559) (lf 118209782161559)) (node (lf 1400987) (lf 129757942218856) (lf 1400987) (lf 1400987)) (lf 909359) (lf 123156845821996)) (node (node (lf 125906229502117) (lf 17180983304) (lf 125906229502117) (lf 125906229502117)) (lf 1035945575462789254) (lf 2089211) (lf 1130533257969762312)))) (node (node (node (node (lf 80273610948740) (lf 1130531059214909452) (lf 80273610948740) (lf 80273610948740)) (node (lf 11879637129) (lf 738668406630514702) (lf 11879637129) (lf 11879637129)) (lf 1044949476249731208) (lf 3219847)) (node (node (lf 13490069641) (lf 1130537656955863062) (lf 13490069641) (lf 13490069641)) (node (lf 8781505959233624260750) (lf 792724797103849504) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 2056395) (lf 3539279)) (node (node (lf 936845489248256140) (lf 891813891691561016) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 35737953558553) (lf 108863999754296) (lf 35737953558553) (lf 35737953558553)) (lf 1892455) (lf 94567664025616)) (node (node (lf 101715094462601) (lf 1130534364192292972) (lf 101715094462601) (lf 101715094462601)) (lf 4362592303) (lf 16577880275) (lf 1572928))) (node (node (node (lf 13221601413) (lf 792718756098211854) (lf 13221601413) (lf 13221601413)) (node (lf 1044931881714614408) (lf 129751902421006) (lf 1044931881714614408) (lf 1044931881714614408)) (lf 16309199059) (lf 3522845)) (node (node (lf 80999653353768227677749252) (lf 17181925408) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12953460911) (lf 114362363183136) (lf 12953460911) (lf 12953460911)) (lf 8523620447) (lf 3342691)) (node (node (lf 86321931657363) (lf 1044942876092203076) (lf 86321931657363) (lf 86321931657363)) (node (lf 106115288703129) (lf 134153572876356) (lf 106115288703129) (lf 106115288703129)) (lf 16577781959) (lf 1245208)) (node (node (lf 85837127663780156267462668) (lf 82472499068936) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 11806208975238779568160) (lf 17114783959) (lf 117659287601196))) (node (node (node (lf 10134560903) (lf 137998641659924) (lf 10134560903) (lf 10134560903)) (node (lf 90673421238059478307651596) (lf 936857584076898324) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 1098995421161226388) (lf 3359023)) (node (node (lf 96216999387275) (lf 1130511269750145062) (lf 96216999387275) (lf 96216999387275)) (node (lf 33538930286613) (lf 1153029267752779812) (lf 33538930286613) (lf 33538930286613)) (lf 123709958095056) (lf 3219847)) (node (node (lf 7822122132367603810436) (lf 1130534361642156102) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1564861) (lf 15570960488) (lf 1564861) (lf 1564861)) (lf 9224444023324234301610) (lf 6641602571436743295004)) (node (node (lf 53330676293649) (lf 107761266884616) (lf 53330676293649) (lf 53330676293649)) (lf 116561655931012) (lf 17248985273) (lf 130852286586990))) (node (node (node (lf 9740205143287027277830) (lf 1130534358286712852) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 26941189316623) (lf 936849887629606934) (lf 26941189316623) (lf 26941189316623)) (lf 778333) (lf 3408193)) (node (node (lf 26939175837705) (lf 1130504673351368752) (lf 26939175837705) (lf 26939175837705)) (node (lf 31339772698647) (lf 108863462883376) (lf 31339772698647) (lf 31339772698647)) (lf 7047258149) (lf 7084252365015470014480)) (node (node (lf 7896026202252887867526) (lf 16846258284) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1548349) (lf 130857722298476) (lf 1548349) (lf 1548349)) (lf 139654017663206) (lf 100067235512366)) (node (node (lf 1324114369164197927) (lf 8707502790911056789516) (lf 1324114369164197927) (lf 1324114369164197927)) (lf 40136939708425) (lf 14093884496544902398014) (lf 698139315498287116)))) (node (node (node (node (lf 2483101701) (lf 1130534357749841932) (lf 2483101701) (lf 2483101701)) (node (lf 15637733513) (lf 891790796242812942) (lf 15637733513) (lf 15637733513)) (lf 182526178721804) (lf 3449251)) (node (node (lf 9597722763) (lf 137999849668640) (lf 9597722763) (lf 9597722763)) (node (lf 3288719405) (lf 11140382752) (lf 3288719405) (lf 3288719405)) (lf 6510321749) (lf 3359067)) (node (node (lf 10134659219) (lf 12349300792) (lf 10134659219) (lf 10134659219)) (node (lf 1405158271937331224) (lf 130854232637496) (lf 1405158271937331224) (lf 1405158271937331224)) (lf 7047274535) (lf 95667175669776)) (node (node (lf 101165338640520) (lf 1130538762373087342) (lf 101165338640520) (lf 101165338640520)) (lf 8523341871) (lf 2007157) (lf 139652204838996))) (node (node (node (lf 7231862348606289805445) (lf 1130511268139532302) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 3154485291) (lf 6789077440436839301140) (lf 3154485291) (lf 3154485291)) (lf 1089988771796639890) (lf 3260709)) (node (node (lf 86321394720901) (lf 882795697320525860) (lf 86321394720901) (lf 86321394720901)) (node (lf 11879686289) (lf 1044943972181000224) (lf 11879686289) (lf 11879686289)) (lf 15101321431) (lf 3309929)) (node (node (lf 117108525670547) (lf 1130534361507938372) (lf 117108525670547) (lf 117108525670547)) (node (lf 12416622745) (lf 1153049061109858372) (lf 12416622745) (lf 12416622745)) (lf 1908841) (lf 7822284261949826400280)) (node (node (lf 990895282651873428) (lf 114358336356360) (lf 990895282651873428) (lf 990895282651873428)) (lf 141300197695665) (lf 16577650871) (lf 9371765740242601426990))) (node (node (node (lf 11208351879) (lf 792718756500865044) (lf 11208351879) (lf 11208351879)) (node (lf 130304007577741) (lf 129752305074196) (lf 130304007577741) (lf 130304007577741)) (lf 65426781003847) (lf 3244337)) (node (node (lf 783705509597364358) (lf 138002669289510) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 64324987297813) (lf 135250937036836) (lf 64324987297813) (lf 64324987297813)) (lf 1594336947366314084) (lf 3441023)) (node (node (lf 7822230220957885309060) (lf 140754334302278) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 2056381) (lf 16510484598) (lf 2056381) (lf 2056381)) (lf 130307833233580) (lf 7379562406379015110684)) (node (node (lf 1315106070263537668) (lf 1153030365385375752) (lf 1315106070263537668) (lf 1315106070263537668)) (lf 1630279) (lf 140753999134904) (lf 85221278220296))) (node (node (node (lf 110510650499207) (lf 1130494776001740822) (lf 110510650499207) (lf 110510650499207)) (node (lf 34637770711055) (lf 8707745990788493377558) (lf 34637770711055) (lf 34637770711055)) (lf 1827037) (lf 3195205)) (node (node (lf 79724190736521) (lf 1130512369932877872) (lf 79724190736521) (lf 79724190736521)) (node (lf 101717107957911) (lf 1062963873080770608) (lf 101717107957911) (lf 101717107957911)) (lf 6778560549) (lf 95667175669776)) (node (node (lf 18143619768341) (lf 16846323828) (lf 18143619768341) (lf 18143619768341)) (node (lf 4094074925) (lf 17181868148) (lf 4094074925) (lf 4094074925)) (lf 139654017630382) (lf 139649654702126)) (node (node (lf 11745419399) (lf 1071933684510359564) (lf 11745419399) (lf 11745419399)) (lf 128106595147973) (lf 141304358887647) (lf 747682759690207244))))) (node (node (node (node (node (lf 1161938600137375748) (lf 1130511268005314572) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 127005875364007) (lf 13959790604) (lf 127005875364007) (lf 127005875364007)) (lf 128107132035269) (lf 17249067233)) (node (node (lf 9731907717) (lf 114359612391446) (lf 9731907717) (lf 9731907717)) (node (lf 131403519221903) (lf 130851950936086) (lf 131403519221903) (lf 131403519221903)) (lf 1827027) (lf 3375437)) (node (node (lf 114910844559503) (lf 1130531061630828592) (lf 114910844559503) (lf 114910844559503)) (node (lf 9076653869361651925158) (lf 17181311024) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 16443613413) (lf 116557896908816)) (node (node (lf 31337759301641) (lf 1130533264412213352) (lf 31337759301641) (lf 31337759301641)) (lf 12953559197) (lf 7315726385) (lf 105565330604086))) (node (node (node (lf 4630814725) (lf 140747891376140) (lf 4630814725) (lf 4630814725)) (node (lf 15637880997) (lf 1071934784021987342) (lf 15637880997) (lf 15637880997)) (lf 1504262754990080014) (lf 3293449)) (node (node (lf 7453250302387237781643) (lf 108862053597216) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 4362477613) (lf 114361020842016) (lf 4362477613) (lf 4362477613)) (lf 761885) (lf 3375457)) (node (node (lf 7748434236364146507923) (lf 1130537659237564472) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953526455) (lf 13960249412) (lf 12953526455) (lf 12953526455)) (lf 16040927463) (lf 7379562399781945344016)) (node (node (lf 221195) (lf 8707502788712033533960) (lf 221195) (lf 221195)) (lf 17114325175) (lf 16443416757) (lf 7084333445201925619756))) (node (node (node (lf 4764803079) (lf 16845488142) (lf 4764803079) (lf 4764803079)) (node (lf 15772016811) (lf 140747420729364) (lf 15772016811) (lf 15772016811)) (lf 117112149942421) (lf 3260711)) (node (node (lf 774698310208405636) (lf 1044925283906158628) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12282405043) (lf 17181573152) (lf 12282405043) (lf 12282405043)) (lf 1585320401457348640) (lf 3457393)) (node (node (lf 99516071190661) (lf 140754334285892) (lf 99516071190661) (lf 99516071190661)) (node (lf 516157) (lf 127556637229126) (lf 516157) (lf 516157)) (lf 1908965) (lf 100066027552796)) (node (node (lf 53328528777241) (lf 1153011673687425032) (lf 53328528777241) (lf 53328528777241)) (lf 1153027620096901296) (lf 17249001717) (lf 9371846814931498893376))) (node (node (node (lf 7305658333200028598407) (lf 891797948303196180) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8707709976289488486564) (lf 792716001010778134) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 135804653068487) (lf 3227961)) (node (node (lf 9346855575561) (lf 1130533259983028262) (lf 9346855575561) (lf 9346855575561)) (node (lf 6936804533563976614036) (lf 127554489745446) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 1990887) (lf 83572547584016)) (node (node (lf 118207768879251) (lf 138004682899566) (lf 118207768879251) (lf 118207768879251)) (node (lf 1466539) (lf 1071986467645800556) (lf 1466539) (lf 1466539)) (lf 1957999) (lf 100067101294636)) (node (node (lf 15369412773) (lf 130851011411976) (lf 15369412773) (lf 15369412773)) (lf 126458200129735) (lf 1040507) (lf 10402988040)))) (node (node (node (node (lf 1138823) (lf 10403020812) (lf 1138823) (lf 1138823)) (node (lf 11208532105) (lf 8781695091172493295628) (lf 11208532105) (lf 11208532105)) (lf 936859236700815496) (lf 141304291655872)) (node (node (lf 13490004101) (lf 1130531059885998102) (lf 13490004101) (lf 13490004101)) (node (lf 8781442908838841073806) (lf 891802890870751264) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 1728715) (lf 3539277)) (node (node (lf 792713258540826760) (lf 1130537658700693552) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 1515577) (lf 936856486981173304) (lf 1515577) (lf 1515577)) (lf 16443547813) (lf 139647641436176)) (node (node (lf 31338296188937) (lf 1130537662458789992) (lf 31338296188937) (lf 31338296188937)) (lf 864795044384964764) (lf 16577896691) (lf 116561118134336))) (node (node (node (lf 13221568645) (lf 738675560569667598) (lf 13221568645) (lf 13221568645)) (node (lf 15637880969) (lf 13959806990) (lf 15637880969) (lf 15637880969)) (lf 15034097808) (lf 3277079)) (node (node (lf 1946296333) (lf 2056224) (lf 1946296333) (lf 1946296333)) (node (lf 11879702701) (lf 114361557778464) (lf 11879702701) (lf 11879702701)) (lf 123160135106716) (lf 3514795)) (node (node (lf 46731190542357) (lf 114362363895876) (lf 46731190542357) (lf 46731190542357)) (node (lf 1515703) (lf 127556503011396) (lf 1515703) (lf 1515703)) (lf 16577847527) (lf 7379400274593406222360)) (node (node (lf 1286173) (lf 6493929528659879837704) (lf 1286173) (lf 1286173)) (lf 35737953509409) (lf 17114783987) (lf 98967589650476))) (node (node (node (lf 4764917767) (lf 1071941932995690510) (lf 4764917767) (lf 4764917767)) (node (lf 59926672416805) (lf 8781478922788425629716) (lf 59926672416805) (lf 59926672416805)) (lf 1098999269653364932) (lf 3457325)) (node (node (lf 1171471) (lf 140748495478820) (lf 1171471) (lf 1171471)) (node (lf 16308953267) (lf 16509747232) (lf 16308953267) (lf 16308953267)) (lf 141302345490641) (lf 3342711)) (node (node (lf 117108525670533) (lf 1044943975603830854) (lf 117108525670533) (lf 117108525670533)) (node (lf 516123) (lf 17181491270) (lf 516123) (lf 516123)) (lf 15906726091) (lf 123155772080156)) (node (node (lf 35736342700049) (lf 1153018270757289992) (lf 35736342700049) (lf 35736342700049)) (lf 125908377215173) (lf 17249001657) (lf 96767426125872))) (node (node (node (lf 9739988966106397196292) (lf 1044920335634071572) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 8707709976289488437388) (lf 90170020102166) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 1108007568553951382) (lf 3522875)) (node (node (lf 26939175854089) (lf 1107976778201088038) (lf 26939175854089) (lf 26939175854089)) (node (lf 9002857884217955877012) (lf 936856486444302384) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 7315726437) (lf 85771570872336)) (node (node (lf 819738705199775878) (lf 15570526312) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 2056363) (lf 130857453863016) (lf 2056363) (lf 2056363)) (lf 8523735087) (lf 1409068)) (node (node (lf 1026919682631049348) (lf 1153049057083326472) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 126458200121478) (lf 2056435) (lf 1130534357481406472)))) (node (node (node (node (lf 1089541) (lf 1062934733606715404) (lf 1089541) (lf 1089541)) (node (lf 15637815463) (lf 747675606019473422) (lf 15637815463) (lf 15637815463)) (lf 15772246155) (lf 3285391)) (node (node (lf 13490135177) (lf 1130538756467507222) (lf 13490135177) (lf 13490135177)) (node (lf 1450033) (lf 882796790993436704) (lf 1450033) (lf 1450033)) (lf 1663131) (lf 3391829)) (node (node (lf 936845489248256136) (lf 1130512370469748792) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 35737953542169) (lf 13960151096) (lf 35737953542169) (lf 35737953542169)) (lf 7449944167) (lf 6715398548333900709904)) (node (node (lf 101715094446217) (lf 1130537662727225452) (lf 101715094446217) (lf 101715094446217)) (lf 8523358271) (lf 16577880243) (lf 139650862661696))) (node (node (node (lf 11074183301) (lf 828747553117241358) (lf 11074183301) (lf 11074183301)) (node (lf 1044936279761125512) (lf 130851414065166) (lf 1044936279761125512) (lf 1044936279761125512)) (lf 14295916691) (lf 3178789)) (node (node (lf 86321394720907) (lf 747687708499165220) (lf 86321394720907) (lf 86321394720907)) (node (lf 11879702673) (lf 13153894432) (lf 11879702673) (lf 11879702673)) (lf 778327) (lf 3178857)) (node (node (lf 99516071190675) (lf 1130531062973005892) (lf 99516071190675) (lf 99516071190675)) (node (lf 12953526453) (lf 135253084520516) (lf 12953526453) (lf 12953526453)) (lf 16577781927) (lf 139648178307096)) (node (node (lf 121506572181645) (lf 8559964864919107715080) (lf 121506572181645) (lf 121506572181645)) (lf 11806208975238779502624) (lf 17114783927) (lf 139649520484396))) (node (node (node (lf 11208302727) (lf 738675560972320788) (lf 11208302727) (lf 11208302727)) (node (lf 130303739125925) (lf 13959856148) (lf 130303739125925) (lf 130303739125925)) (lf 9003002017000365523092) (lf 3457327)) (node (node (lf 96216999387271) (lf 891803996086911014) (lf 96216999387271) (lf 96216999387271)) (node (lf 31339638464533) (lf 108862657576996) (lf 31339638464533) (lf 31339638464533)) (lf 140752589668572) (lf 3416479)) (node (node (lf 7822230220957885309074) (lf 1130537660177088582) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1548467) (lf 15839395948) (lf 1548467) (lf 1548467)) (lf 1941613) (lf 94568469331996)) (node (node (lf 1351717) (lf 1153029265873731592) (lf 1351717) (lf 1351717)) (lf 125357748953220) (lf 16443580601) (lf 138005084799003))) (node (node (node (lf 9740205143287027277828) (lf 1130537656821645332) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 61026184060967) (lf 101165136543766) (lf 61026184060967) (lf 61026184060967)) (lf 1007711) (lf 3506497)) (node (node (lf 26940249612301) (lf 882802294390292528) (lf 26940249612301) (lf 26940249612301)) (node (lf 65424767508519) (lf 1153030368069730352) (lf 65424767508519) (lf 65424767508519)) (lf 7315693605) (lf 7379400270195359711248)) (node (node (lf 963870386017198214) (lf 15973179502) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 4362575925) (lf 135255768875116) (lf 4362575925) (lf 4362575925)) (lf 1144045712696983726) (lf 105564793733166)) (node (node (lf 1324114368627269638) (lf 8707538819708075819020) (lf 1324114368627269638) (lf 1324114368627269638)) (lf 57729259986953) (lf 14093884496544365527102) (lf 698140415009931276)))) (node (node (node (node (lf 4630585349) (lf 1098963530625744908) (lf 4630585349) (lf 4630585349)) (node (lf 12416589989) (lf 114358739009550) (lf 12416589989) (lf 12416589989)) (lf 7449862215) (lf 3482023)) (node (node (lf 11476770955) (lf 96767425511456) (lf 11476770955) (lf 11476770955)) (node (lf 35737416622097) (lf 1044926379994693664) (lf 35737416622097) (lf 35737416622097)) (lf 794717) (lf 3391835)) (node (node (lf 12013707411) (lf 16845832248) (lf 12013707411) (lf 12013707411)) (node (lf 1405158271937314840) (lf 17181376568) (lf 1405158271937314840) (lf 1405158271937314840)) (lf 7449927719) (lf 9371729694952907980816)) (node (node (lf 101165338624136) (lf 140754334629998) (lf 101165338624136) (lf 101165338624136)) (lf 12953575607) (lf 16443662549) (lf 1753174))) (node (node (node (lf 1105927) (lf 891797947900542990) (lf 1105927) (lf 1105927)) (node (lf 11745468587) (lf 82473304375316) (lf 11745468587) (lf 11745468587)) (lf 1744981) (lf 3309861)) (node (node (lf 95117487743109) (lf 891802896575283236) (lf 95117487743109) (lf 95117487743109)) (node (lf 106114751766673) (lf 1062958370958917664) (lf 106114751766673) (lf 106114751766673)) (lf 17114603743) (lf 3342697)) (node (node (lf 117110136283283) (lf 1098986071620747332) (lf 117110136283283) (lf 117110136283283)) (node (lf 12953526425) (lf 1153052359644790852) (lf 12953526425) (lf 12953526425)) (lf 1621353597059760200) (lf 105563317338136)) (node (node (lf 990895282651873420) (lf 9127067656) (lf 990895282651873420) (lf 990895282651873420)) (lf 869299194305118384) (lf 140204310421687) (lf 9371810776238875213870))) (node (node (node (lf 13355835527) (lf 1130500273425743892) (lf 13355835527) (lf 13355835527)) (node (lf 103915460010125) (lf 130851816718356) (lf 103915460010125) (lf 103915460010125)) (lf 65426780905495) (lf 3309873)) (node (node (lf 95667176464522) (lf 11141341222) (lf 95667176464522) (lf 95667176464522)) (node (lf 101716973625493) (lf 17181212708) (lf 101716973625493) (lf 101716973625493)) (lf 1892581) (lf 3473791)) (node (node (lf 1237015) (lf 1704091) (lf 1237015) (lf 1237015)) (node (lf 1564851) (lf 2097360) (lf 1564851) (lf 1564851)) (lf 130307833233580) (lf 7822284264148849655836)) (node (node (lf 12148121765) (lf 13959757832) (lf 12148121765) (lf 12148121765)) (lf 5839069255) (lf 135256306679992) (lf 1130494775062216712))) (node (node (node (lf 10268778631) (lf 1130500273559961622) (lf 10268778631) (lf 10268778631)) (node (lf 61026049777679) (lf 108861718052886) (lf 61026049777679) (lf 61026049777679)) (lf 1810643) (lf 3293509)) (node (node (lf 97316511015053) (lf 114361021718576) (lf 97316511015053) (lf 97316511015053)) (node (lf 105015777091735) (lf 1071971072335527984) (lf 105015777091735) (lf 105015777091735)) (lf 15906709733) (lf 98965710602256)) (node (node (lf 13745439023113) (lf 16510050422) (lf 13745439023113) (lf 13745439023113)) (node (lf 4094074909) (lf 8781713156148537688168) (lf 4094074909) (lf 4094074909)) (lf 1144045712696983726) (lf 100067638165556)) (node (node (lf 15503581351) (lf 90169349013516) (lf 15503581351) (lf 15503581351)) (lf 110514274869385) (lf 9445881521099734106334) (lf 1130494775330652172))))) (node (node (node (node (node (lf 1106053) (lf 891797947766325260) (lf 1106053) (lf 1106053)) (node (lf 1035927981531652230) (lf 1062963870664851468) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 114912455598217) (lf 17249067201)) (node (node (lf 110510650499205) (lf 10403102742) (lf 110510650499205) (lf 110510650499205)) (node (lf 131403384938639) (lf 135249997512726) (lf 131403384938639) (lf 131403384938639)) (lf 1827019) (lf 3391821)) (node (node (lf 114908697043081) (lf 1130533260654116912) (lf 114908697043081) (lf 114908697043081)) (node (lf 9076653869361651925142) (lf 1153049059767681072) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 15906676933) (lf 117657408552976)) (node (node (lf 18143619751945) (lf 1071984265065775208) (lf 18143619751945) (lf 18143619751945)) (lf 12685058221) (lf 202317522370608) (lf 116560447045686))) (node (node (node (lf 9463472261) (lf 698139315632504846) (lf 9463472261) (lf 9463472261)) (node (lf 15637717129) (lf 96766553096206) (lf 15637717129) (lf 15637717129)) (lf 123709085524113) (lf 3244301)) (node (node (lf 1155085) (lf 138001997414432) (lf 1155085) (lf 1155085)) (node (lf 3288702993) (lf 11811553312) (lf 3288702993) (lf 3288702993)) (lf 15101305045) (lf 3408225)) (node (node (lf 1220629) (lf 1130538758749208632) (lf 1220629) (lf 1220629)) (node (lf 106115288719513) (lf 1044949475913433156) (lf 106115288719513) (lf 106115288719513)) (lf 16577798375) (lf 105562780467216)) (node (node (lf 1286299) (lf 6789068426640514777096) (lf 1286299) (lf 1286299)) (lf 17114325167) (lf 1103514964915290292) (lf 95669054717996))) (node (node (node (lf 2617368583) (lf 1044920335231418382) (lf 2617368583) (lf 2617368583)) (node (lf 15771984011) (lf 96766955749396) (lf 15771984011) (lf 15771984011)) (lf 134704470319253) (lf 3309863)) (node (node (lf 774704907479523466) (lf 1062939682415673380) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 12148170899) (lf 15570108448) (lf 12148170899) (lf 12148170899)) (lf 1585320401457348640) (lf 3482023)) (node (node (lf 117108257235077) (lf 114362498113606) (lf 117108257235077) (lf 117108257235077)) (node (lf 499755) (lf 129755660517446) (lf 499755) (lf 499755)) (lf 1908937) (lf 105563585773596)) (node (node (lf 35736342732817) (lf 7305658325498614562824) (lf 35736342732817) (lf 35736342732817)) (lf 1613893) (lf 16577896681) (lf 116561118134336))) (node (node (node (lf 1122313) (lf 114359612375060) (lf 1122313) (lf 1122313)) (node (lf 8707655931444491223180) (lf 828744798566613014) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 135804116066455) (lf 3277113)) (node (node (lf 18143082831885) (lf 1071947981182058534) (lf 18143082831885) (lf 18143082831885)) (node (lf 9002857885867424759972) (lf 129753513033766) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 1990891) (lf 6641512492847125954576)) (node (node (lf 100615582834823) (lf 134154378502260) (lf 100615582834823) (lf 100615582834823)) (node (lf 1466523) (lf 140753327751276) (lf 1466523) (lf 1466523)) (lf 1040495) (lf 105564659515436)) (node (node (lf 15369281669) (lf 134149546344456) (lf 15369281669) (lf 15369281669)) (lf 117661167575174) (lf 1007731) (lf 16845438984)))) (node (node (node (node (lf 1204359) (lf 16845471756) (lf 1204359) (lf 1204359)) (node (lf 15637733541) (lf 1153049057351761932) (lf 15637733541) (lf 15637733541)) (lf 1044945627757707400) (lf 3162371)) (node (node (lf 10268844169) (lf 1130533258909286422) (lf 10268844169) (lf 10268844169)) (node (lf 8781505959783715651726) (lf 114360215437344) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 2056403) (lf 3359055)) (node (node (lf 936828446616682632) (lf 882806692436803640) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 35737953558581) (lf 107764488110136) (lf 35737953558581) (lf 35737953558581)) (lf 15369543845) (lf 6420241635954756255760)) (node (node (lf 84122774184073) (lf 1108013062084804712) (lf 84122774184073) (lf 84122774184073)) (lf 1564735) (lf 16443662547) (lf 117660629778496))) (node (node (node (lf 10000375941) (lf 747682759824424974) (lf 10000375941) (lf 10000375941)) (node (lf 828759099600830600) (lf 1071971070053826574) (lf 828759099600830600) (lf 828759099600830600)) (lf 5839167571) (lf 3391773)) (node (node (lf 3020038157) (lf 138004547862560) (lf 3020038157) (lf 3020038157)) (node (lf 106114751783085) (lf 12348489760) (lf 106114751783085) (lf 106114751783085)) (lf 6510338135) (lf 3539297)) (node (node (lf 46732801155093) (lf 13154607172) (lf 46732801155093) (lf 46732801155093)) (node (lf 12416639129) (lf 129755526299716) (lf 12416639129) (lf 12416639129)) (lf 16040911047) (lf 105563317338136)) (node (node (lf 85837127663781805736280084) (lf 6789077433839769534472) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 96716463925156082222497824) (lf 16577880279) (lf 100067101294636))) (node (node (node (lf 4765048839) (lf 1130534357884059662) (lf 4765048839) (lf 4765048839)) (node (lf 59926672416781) (lf 1153022669609173012) (lf 59926672416781) (lf 59926672416781)) (lf 990909030104334484) (lf 3506477)) (node (node (lf 3154255887) (lf 792724804284579878) (lf 3154255887) (lf 3154255887)) (node (lf 1089971177462849682) (lf 2097184) (lf 1089971177462849682) (lf 1089971177462849682)) (lf 141302345474257) (lf 3449251)) (node (node (lf 117110136348821) (lf 1130531063107223622) (lf 117110136348821) (lf 117110136348821)) (node (lf 1007679) (lf 1153049061244076102) (lf 1007679) (lf 1007679)) (lf 16040943819) (lf 1277980)) (node (node (lf 53328528744465) (lf 101164197019656) (lf 53328528744465) (lf 53328528744465)) (lf 117111478853765) (lf 16577798329) (lf 107762542403652))) (node (node (node (lf 9740205138888510980100) (lf 1130531059751780372) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1433647) (lf 7305658333195195957270) (lf 1433647) (lf 1433647)) (lf 1108003719927611542) (lf 3350935)) (node (node (lf 26940249612303) (lf 1130538757541249062) (lf 26940249612303) (lf 26940249612303)) (node (lf 9002857885867424645268) (lf 107763951239216) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 7852597349) (lf 6346382602065745772560)) (node (node (lf 963853893275631750) (lf 16846225512) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 2056347) (lf 135255500439656) (lf 2056347) (lf 2056347)) (lf 140203773485231) (lf 139649520484396)) (node (node (lf 1368103) (lf 1153055654153191432) (lf 1368103) (lf 1368103)) (lf 1646665) (lf 2056427) (lf 1130538755527983112)))) (node (node (node (node (lf 872488965) (lf 1130533258238197772) (lf 872488965) (lf 872488965)) (node (lf 12416508041) (lf 792711602964267022) (lf 12416508041) (lf 12416508041)) (lf 15705137290) (lf 3293443)) (node (node (lf 7379382255801213173892) (lf 140754333909014) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 35737416622125) (lf 891803990382395424) (lf 35737416622125) (lf 35737416622125)) (lf 9224371956932425629850) (lf 3424597)) (node (node (lf 936845489248239752) (lf 114361558589496) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 1405158271937331252) (lf 1044949475108126776) (lf 1405158271937331252) (lf 1405158271937331252)) (lf 7986815079) (lf 7379481334988652527632)) (node (node (lf 84122707067016) (lf 1130537662861443182) (lf 84122707067016) (lf 84122707067016)) (lf 4228309039) (lf 16309182643) (lf 1638472))) (node (node (node (lf 13221666949) (lf 1130504671069667342) (lf 13221666949) (lf 13221666949)) (node (lf 1044936280432230536) (lf 17181032462) (lf 1044936280432230536) (lf 1044936280432230536)) (lf 16309215443) (lf 3195173)) (node (node (lf 95117487743115) (lf 792723704772952100) (lf 95117487743115) (lf 95117487743115)) (node (lf 106114751783057) (lf 1071964470836232224) (lf 106114751783057) (lf 106114751783057)) (lf 8523604055) (lf 3211625)) (node (node (lf 117108257235091) (lf 1130533261996294212) (lf 117108257235091) (lf 117108257235091)) (node (lf 12416622745) (lf 17181474884) (lf 12416622745) (lf 12416622745)) (lf 15503777959) (lf 7084360455804573614104)) (node (node (lf 846763051944411276) (lf 8707538817509052563464) (lf 846763051944411276) (lf 846763051944411276)) (lf 11806208975238511067168) (lf 16577781975) (lf 7822230230848925761582))) (node (node (node (lf 13355786375) (lf 1130493676355878932) (lf 13355786375) (lf 13355786375)) (node (lf 97318390243469) (lf 1044949472692207636) (lf 97318390243469) (lf 97318390243469)) (lf 1098999269653250196) (lf 3522863)) (node (node (lf 783705509597364358) (lf 1130512369261789222) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 64325255864357) (lf 13959987236) (lf 64325255864357) (lf 64325255864357)) (lf 140752589668560) (lf 3359103)) (node (node (lf 7822230218758660702340) (lf 1107994370387132486) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1548459) (lf 15973613678) (lf 1548459) (lf 1548459)) (lf 892973) (lf 9371729701549977747484)) (node (node (lf 1315106070263595045) (lf 936857583271591944) (lf 1315106070263595045) (lf 1315106070263595045)) (lf 1026937276696404100) (lf 17248886969) (lf 698134917183275016))) (node (node (node (lf 84122371432583) (lf 1130538756333289492) (lf 84122371432583) (lf 84122371432583)) (node (lf 61026184060943) (lf 8707691947592964833302) (lf 61026184060943) (lf 61026184060943)) (lf 778267) (lf 3522881)) (node (node (lf 26940249612297) (lf 1130511270421233712) (lf 26940249612297) (lf 26940249612297)) (node (lf 65424633159703) (lf 13960085552) (lf 65424633159703) (lf 65424633159703)) (lf 7852564549) (lf 7822122127965194256400)) (node (node (lf 963870385950048390) (lf 16846274670) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4362575917) (lf 17181802604) (lf 4362575917) (lf 4362575917)) (lf 131407344877742) (lf 116559910174766)) (node (node (lf 1324114369164140550) (lf 114358604791820) (lf 1324114369164140550) (lf 1324114369164140550)) (lf 57729259970569) (lf 115457101795695841518534718) (lf 85221546655756)))) (node (node (node (node (lf 2483134469) (lf 1130537656284774412) (lf 2483134469) (lf 2483134469)) (node (lf 11879620745) (lf 9529720846) (lf 11879620745) (lf 11879620745)) (lf 7449665551) (lf 3547567)) (node (node (lf 13624254603) (lf 138000520839200) (lf 13624254603) (lf 13624254603)) (node (lf 4362477615) (lf 1071947978161569824) (lf 4362477615) (lf 4362477615)) (lf 6510321693) (lf 3440987)) (node (node (lf 14161191059) (lf 1130531062167699512) (lf 14161191059) (lf 14161191059)) (node (lf 12416639157) (lf 936857587298123844) (lf 12416639157) (lf 12416639157)) (lf 7986798663) (lf 6715425569931664982032)) (node (node (lf 1269787) (lf 1130538762775740532) (lf 1269787) (lf 1269787)) (lf 12953575599) (lf 16443662517) (lf 139652339056726))) (node (node (node (lf 1006706695) (lf 1130512367651176462) (lf 1006706695) (lf 1006706695)) (node (lf 11611234443) (lf 828743699054985236) (lf 11611234443) (lf 11611234443)) (lf 64327135158341) (lf 3326245)) (node (node (lf 95118293082253) (lf 1130512369127571492) (lf 95118293082253) (lf 95118293082253)) (node (lf 12953460881) (lf 1703968) (lf 12953460881) (lf 12953460881)) (lf 17114587351) (lf 3285391)) (node (node (lf 86321931657349) (lf 1130537660042870852) (lf 86321931657349) (lf 86321931657349)) (node (lf 1581241) (lf 1153055658179723332) (lf 1581241) (lf 1581241)) (lf 15638257865) (lf 94568469331996)) (node (node (lf 8117414155484147122316) (lf 1062924286098145288) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 1153027620231151800) (lf 140204310323383) (lf 7822284277342989189172))) (node (node (node (lf 11208417415) (lf 1130504671472320532) (lf 11208417415) (lf 11208417415)) (node (lf 130304812884133) (lf 17181081620) (lf 130304812884133) (lf 130304812884133)) (lf 12618104422856248672278) (lf 3424567)) (node (node (lf 95667176464518) (lf 16845684774) (lf 95667176464518) (lf 95667176464518)) (node (lf 134702591025317) (lf 107763280150566) (lf 134702591025317) (lf 134702591025317)) (lf 1925349) (lf 3506559)) (node (node (lf 47832447000599) (lf 2056400) (lf 47832447000599) (lf 47832447000599)) (node (lf 1564843) (lf 1062977069367787624) (lf 1564843) (lf 1564843)) (lf 15906717868) (lf 116558702215196)) (node (node (lf 11611185285) (lf 1044949471886901256) (lf 11611185285) (lf 11611185285)) (lf 12027736550504451858438) (lf 140753999036600) (lf 792718755695558664))) (node (node (node (lf 110511187370119) (lf 1130511268676403222) (lf 110511187370119) (lf 110511187370119)) (node (lf 91277957943850287122169870) (lf 13959872534) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 1810635) (lf 3162439)) (node (node (lf 114908697059469) (lf 11812429872) (lf 114908697059469) (lf 114908697059469)) (node (lf 101717107859607) (lf 127555160834096) (lf 101717107859607) (lf 101717107859607)) (lf 16443580645) (lf 100065222246416)) (node (node (lf 31337759301653) (lf 16846340214) (lf 31337759301653) (lf 31337759301653)) (node (lf 4094009373) (lf 1153051262549065832) (lf 4094009373) (lf 4094009373)) (lf 7449976937) (lf 105565196386356)) (node (node (lf 15503646887) (lf 936845488911941644) (lf 15503646887) (lf 15503646887)) (lf 128107132035271) (lf 9445881521099733975230) (lf 792718755963994124))))))
set_option maxRecDepth 524288 in
private def p20270 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2f8e0318be28b1b10c423641618b1a142c27440038082058400180708d7f0bdc35f451f8a3e11741ef4c319832011435d862580e20c2e351862486130c241ae830a985f002c003816c985b001c0b74c2b83ea1b4c03846bf8a36012c0fb4119823205fc17981f702c21914316c6bf0c5930a602e83e885df16cc2da817085d70bbc1aa82ea984f129c612c4bb09a5308e0a184ab08a1308655781758316290a0b8c175001e05c260fca43155e05fc5354c1d823605422b1c4a709a5157e2b184df0abd1936363864c983706e408d8bac8ca319e43284c198a3214f260bc50f03d93056222849698270e8c1814c11823605ba517c0cf0ad628ba607c5eb0af12e6e13f85e51735303600f825103b1302e08d815695fb026c0624af995f62bf42bf8af8980f04ec6034c098a6a081a370c60b09ad1b3e25383d889b30cfc1e1415b82b6302226bc4d908f6135a336c6e106a219e433642f985f21b6c32fc6cf0cbd302639881c10e99301e25583b6980b143c5fa813b07b1300e6018c0503a61cba602c7311807073c0e68790837b069c0de4c01867e0ef25fbcbf7039a071c3944bf78e5e07043a34aab8136030a551c1ab034e030a219c4330b312a7604d80d88bf317e42b94a9b847e004a54cc2f503ed2a5e1cf83bc9527013c1ef4a8f858a0dc2546c35906d6098a532c53109d11b4e2bd86208d9701bc31bc6370da6188a32dc6cb0cb5298e2bd86b490eb249416a88748d2f1b3c34b459389d217b42c9849694770e4c1d84a258da219fa510c053012d28760c38181031a28ea50dc2890aed28660fd85768b1f17b42c78496942f0b54279802103b5198618c86410da21982065c11b02a5031e06380090195285626383b514271aac3568674878b12f42f58609074218020adc1cf03921ca20aac1550016056a1e1c3c506a60f0a508c03707a5199e2a784168c7f027c062461380c2184a30ac4c70bea2e54352461388ce2f4a140c3a70c0501ae28083d080d3010c022803f01c603c4079806914362a8c54b803d00d5037e27981d880d303cc07880e30082010c01f803d00d228445318a6500d70a0406f406981e603c40718043007e00f4034806b154a287430980de80d701a407980f101c6010c01f803d00d6184c54d803d0a6e037c51283e90aee0fe42a58a190832288a309c613142a0a1454f461385060a04512406b942e2a4c555828701bd01a654680f301e201a403580e3008600fc01e80010c7e2a9450e8a99050208545e78ac105fe082428a8aad151e13cc29e86b70d72184c30a86370cce076418d824907560b0231fc0f101c6010c01f803d17ee18fc54e8a13042a037c5104a9d97d62a72509c281042a288231fcbf701e201ac0718043007e00f4509863f01be285231fc0e3007a14dc06f863e94272fdc078806b008600fc54d82810a6e00f431fc3e907f2286431f820914252ffe29483ea97fb0b141824bfb806e055a331cbed0cc52fe6008816e97cf1b4435a4abd834e2f9a55dc11b02e5180e2f58602952b1afc3334a8d952a0bc407980f100d6010c022803f007a000450d8aa3152e0a0410384dd09c6144c295820915762a34279853d0d6e184c31b81d9049209442ae8abc952b2a5402180f115352a5617880f301e200fc01e8bcf152a2a941408a1c952b00f41788bcf0a6e03cc0788043007e2fe454a83f907d12fe6178803d179e03c4035803f17ee0a0c140821504122894510863f14252fde07980f1154d2fd601c801297e7141c1ec4bf1909e213424b4bef8a1e00e41ea467d8d4619f25f6c6d30c6d2fae1ff86bd8a520fa208ec11d06e118fe28a84f1000214f405786bd03b2186630c863e814b06ac0524be9814203625f3c49706b606fa5f2c53705152e8e0ef80128d232e8c3484aa18a9615ca54aca1915420a0454a4be38a6e0fa25f0c11b02d92e2e2548b8a97bf08f4156828e97bb0e2c0dd4bdb829a04ec0094bd9826e051c0094bd7847a0a3a0ddc4ab03752f5609f801297a714cc1f64bd18a6e0fb25e7c537040d189e36586269797069c5e54bcd8c961a3e36c868e8cf71b4c33d46998c5e1a9a30ec61d0d21186e30d869897970e140de4bc98cf61b4c35b4bc7835603625e2c54b0ab52ef61598bbc8d831b042c34bc38a5a15ca5e0c23d05152efe27284e70ae51b5e26e84df0ae51b0636b86d90d811b1630e86c48be3179425c85670be12ef619e83bc97270ccc5c94bbb847a09a25c7c5e50ace2e3a5d5c39117552ee6339862f8daa18ba5dbc1dd070e098a5dac42f08852ece2978bb180c20fa25d7c2c50e5b08f41c383708deb0e240a083b68dd31ba40e181cd0de91ba637481c70e592eb60de81b90712055a5d5c2c305f12ea6195819a974f05240ce4ba58a160f5a358c6350af71b4432045798af2138c2bd40dd81ba003406f46778dc20ec430fc61f0ced195e30f86568c23184435884da97372e6c2fa4ba38d8e1b725d0c32b173f01f45cec16703352e6e36e86558d8e1952329c6d90ca52e6608d8012972f10c42284b958db21b5a198c33117270e041de4b91870e09925c7c395097217d45c6c3b50dae1b643384b8b871606f21dcc4b1098d06ee0d3814303750ede0d381ba868b0ee41a283b69713068424f8379039606ba5c3c0950339132e14f856b0b111326265847309912e161898391076d) (ReplayFast.packedGroup 6 0x34ee05b80129a730aec0ee822e9a6f0b1417443d78a0e0f5a69ac4a917160edc01780b90266004a699c50b07a934c625483b69a570e2c6954d2f81aa0a22696c5670be934ae2548cfa9a5307741734d27886211aa692c14905d1348e02d80129a4315a43604cf589c233d268fc3410785347621584d69a370e8430383c09a3301845f046c18d8217d268bc687083532962968ca49a2b0e7419483bc8bef17942d482c30bed344e1ce8329077d344629983e49a1f15b42fa4d0d825606ba685c431089919b61af82648bef19b42fb45f38b5217ca684c4bb09a9341e1bd84a1016206ce09881b29a0b129c26a4d03867a340615f83c299ff0afc30584d88caf195c34946898d1218c267ec53318c133ee05f81bc99f309042ac4cf7806e30c267ac4e70ab12f2e0fc828894df12a45e549c7895206f24d8c06107cd26ae53789b1009e01344d549b194de271c02589b094df0104021804514dd33ce27d8cc2991f063c60844038806323a331cccd05ae198a678c03f01da01b22c7c18b198218dc039444788fa111c2c741b5805e05640d381b5092d317622c8c5c973301645cc4cef8a4607d2676ccc301e61b2a56dc05b15b5317602c8c5d02ed33ae08f815099d3006c07986cb19b9339e14380e080d301c4034807299cb12f42ff4ce380ba31fa27bc44109ed19a600e86d48cc31a7c17986608c97146c29e427b88b20f9213cc4f30036146c01f86230c422fb42bd80df03b61a8c62b81f705860dec13c827b0cd2192c1294c5989ca3162670c4f905b601b431b81da8b2316441674cdf80660f4a66ec4f31985336e287803907b1336604f866699af00740384c71802e00fc6384c3d861630f213ec27d18ad33561fc8c3a8d3713c434d4cd38a02101461d4ba5806e2e9234dc3cb094210bc20d86890d3530ce28e8c3299a314743504ccd85ae3332667c0610d7933162948cc49993147400b80e51991333627c81da8cc7198c18c4ccb8baa114a664c27d198f01bc36981f4998b0ffc6144cc3803e092c0ec4cc180460b540ed4c4d8096313234bc69708f132e601283f11972076a65fc47b08d932f61c38bba824b05940924cbb873e0cc265ccbed0d6e306265bc48509a532d6015826699670e0c1de835f04d1192602b864898ef0bcc63b4cb180a22a72657c28501f9326e2bd8bf91882004464d4bf98a46013c2bd8bf903e92b6e1438531040d29b656d8a6c864f0c9c1de4245848a13a2656c44b07b132ae2718558995312142274ca7889a055a652cbbf0b85328e1ab81bc98e7012c6394ca18a5e0fb264fc4a7089d3276278853c82c3152c0b04c9b85e205ca09ec13d02493266277853c89ef13dc1e54c97805a325628083d495b7117456d4c93890e134a5d2c44b1749324602b83e6991f015c5ff4c79917a22fc24b4c6d80a605ba62fc04718d9315e28d81f49863141c1ea4c2b816a004a60dc4a9071206f2602c60509ad2eb625481b89757127c26246d9808630aa36ac3f518611b460d38c1a8d8f069c5d646b38a3631e2356c04318bd1aae01c8c048d4700fc636445785ea115a350c043187d0bde02782f68d3f013c62b4175831a05d20d7c1a1035d06c60d081b0836706840d94679861e2eaa2fbc5e50bed17ce2f285f28beb17942fa46338cf218ca315c6790c551a7635686aa8d171ab434546178d46185a344c6c70d11183e36a860e86a31b541a846878daa1a1a335c6d90cd50016368800489b71acc26d44798d3e11e234dc6a108f119ae34d84788c1f1a7423c43518cd60d42002c60f0009185e30b800498a7069c6294c8d8a5e0f92620c04f188110ce2f68432981b13d46064b8b834e2e2a092c1a9024916662f685988bfb17ac2fe45ff8bd617fa300c5eb0c0106de0d381b68373069c0dc41bf834e06fa2a9c5ef0aa5318e2998c62979f018c5e74c8b86ca0d7c1824c89886211a263bc4f104db146c63b81f684cf099c1ab826c990f015c1f64c858a660fa2641c45907cd320602b8c7f8a5e0fa25f3c54b0ab1190628c864117ce306263ec50718752ebe1d18bae98f714c42b9467f88fa11a2320c6410cfe07dc1ef82f108b205ca140c4bf05010eae1d5831c8c2b12cc30a4c7980ea31de531853c8d2b1b5434a4c1597720eba2c7c58f092e048421d4bd180c62f42224c449182931d613e81f498e7146c6264c7181ca01ba637c05f06023022636c51b187d31ae02e83ec98d303cc0374c6789de30622fcc54b0bf131962a6849698932f2460c446588ca3122631c06108ce0faa08cc04b0231318602b83e888af010c290845698bf0bd433080748c531b443144c5d80220382334c6d90cd20d4262dc54509d13166273857698af0bcc620466f8052025a324c52908060fa222bc0750b1616ac337864888a7114c23e845698ab16ec2374c53895606e2628c4df0aed313e1ab8288989b0bcc0fb4c3b80660f525fcc26f01b51a0e5fc80d885ef0bdc28f8c4118761a0a625c4fd00660fec1ea4c4988c2125a366c16b033519be33786cc8d931b4436440fd813603f406d4a99808601d62908a9880e701cc0008074988f00741e54c458a9615da55dc1911575310e12283709883148c0fb4c3f84e607d261ec6bb0a7930ee3518646987313b429e4c378a5a170c273857c986b289435a4c3384ea07d2238c547082111be237848508e1)) (q (ReplayFast.packedGroup 6 0x1d4c037862317da1f6c0b081fb05111f6e4a688f9181a037c45e4161800a019c1198201007a25c43fb875302c21f6c416812919d220623edcc4512e1058600280670466080402f80e9007a1fe44b887f70ea601bc3108a250c462fb448188c51022211c4458cf319da107c28f893309f2261c4c7816113151d4e54687db199225341fb89290ea61fca664c3f512d904a609488f88fef001403380630fee08ca405c3f918611fde1b0800500ba0dac031828900c200f4074897112ba1f5c46687f7121223d4467883312061ffc1fb8cc88fef202c3fb884d0b06211a3fbc7f70c4215ec6cd86a319a2261a6cdc8e11b33160c47348cd87f22fba405c3ef17de0346466896c8133018402e8841101623643fb809904e603423fbc07318e21fda6cbc8d904e62102490c323067605c212dc25b018d20d641a89208fef1fdc0c087f4906b107c41a4d959082107c4b14d938a5a15da6c4c105178d20ae137857b03e9034606886208da709cc0c282f319e21b4c0f847f1835206ac03180128d9713ec01286cb03b118a6021806e81a318a406840e1800e03823efc8fd12c630cc46c47db92060fd447c47d78a5e3112074c0e9000a1f5c3ff80f101ce1f7c02888328faf03dc07a80ef0fae01443f840e9800a22743fb80e901e620ac02887da99cf24bc4b683f1129120b6464841f1059330e283802d080e0f5240cc5831031303624a848b09061244403824b18f122d645a8273105925861b5836112c12fd61f8879697cb13f45f348c7892a0dac2458361090612440d5828b118d26661b5835904c615724b3c06f0da630ca417c41f105d00161b581ab03520d640028ba304c525861458d9e9007005c00e8802800b157c00247f98036005c3fc4941806a3622487c92f07e62522466c3f7125d21b62c1893890d30dac1b081ab01c22f946144867883e20e240ec8ff0b0625d240ac03f10851fce2c189508ea7141c5e246ef8b06258a31cc0371839189e31385310a5a23b2313c9990a6a239a27ac04507bd11562a58a64888313c427988f5007222da176c1e904c507562d68d990b3104a6419841f121102ce20f88328153138c2b0400591fe25c46ca835906d609a400280b301521064016892e816700143f240a98fae00b40158029102a161440880a90ba22092054c7f30ff2200c1ac848306ce124440e82ed08aa1102002c80d1b26365400a80a903aa13d402280050b0a211c6cf826f050e238429181f5198e190c1f98bed1266303401c88c4800b0114079824f002a02642c28419126600e401b88c510da303431a86390c7a0014313830b016604a403644f589ea16144a644f58a5e0fa41fc84191b2d0756054858512c102a6079824f1b26365400a835906d609a40d38367119a075427a8cc30c6a18f4185894110d21bbc0228ced00da0fcc4968967006e0bb443382db0ea602a409480048ddf13d4661863d061618d4079824f00ce00541ac836b04d22fd41f7890f00da1bbc0888ce312911bbe00a81a70dde366c0548037000a04a4433490f807e243a5fac4f5198618f41858c711b3621044a383fb19c521a646684f5198618f41858d931b2a00540d58beb10d233b46388045008620f467388d490d313d4661863d061603cc00a8949008a0fcc036892f006e21a44c0818b0bae246a4a0c5d11301243e4208ce3128d2336079824f1b2a00541ac836b04d206a40d58da3119a2fd401a81e3044a369420c890f11a221840c5804300da18842bd80750b8e25026d2c419121e24f443082d90f592336033822f0bae23326d1c20f11811eae0d58ce68883110416d87aa9b2716044ba42ff85fe30ba463c0e117e120564638d931029231e125824f118d36866d0827704e6239a6d0c4950916120c248882f04ea2fc26cfc1ab01c1331e0d580e1178e09bc0718cc69b3b1b4c0374d9b901610644964d998ba217fa61ecc3d00dd365e2c289329b2b06a40d580129b2709343fc4b4383a62d0a6c8c0b10361363e0fc832b046d1a2624e80b103621a246c24d8d8a0e14142264d8b893e34326c4c2e31ae1361e121828e9b0b127420d4b9b8476033c5cd4d838826103429483ec9afb127c0e48d7c97370a641cd856d17353606258849f039235f434c84c68c5718ac3574d7f891a121c2364d7d86fe02ac0d84d7b89661e525a1c1c90e8d277e59389df07e62d0a6bcc54d082d35de15a81149a5f0d5c1a981fb1a5d35d629d85dc9ae7139c2d34d718a1a07b26b7c1fb045d35b61d382918b6612fc2ff428d85220d7c1464d6b8286314a6abc3891aad35a6217866a9acf07e41844d658286113a6b1c1f919160a2a6b0c1690335357e28181ec9abb0a942ab8d2c9ab712f430283a70c011bd625486f484ff15b413f4bbd873e2ef21dfc39f070a0d0430583be9a9b0d046a64d59873e0adc1de4d57828206da32bc27f0cae108a5c9c39f1725355617f805f17c1354e14d8d209aa30cd41df4d01867e34026a7c4a71a1135361c283be8ca7194c13f43c1873e0acc1e04b93856e2e4a6a5c23b0536094a6a4c4bd0c0a13526a3c5cd08dd351628685dc97ab023c1a1819b021a067408d805901a62f526a1c08f0339350625e84d49a5b0e542b384b90d81345e25c8d2c864f0e7419346df8dbe1a7426146c38b0e345c3614d3f83ba0b1c1724d3b817a34ea69ec1dd05c9) (q (ReplayFast.packedGroup 6 0x15ec002805b12ea30cc46e41d589fa152c29284e90ae6122c1b0836709220752094c4051861037e47f8007000a00c40178033002a0104094827905ee0bfc2418219092a011441a855d0b1e037c416458f90ce24e22aec007000a00bc438841f104d037e06f818b0c4a18f224ac92910ca22f441e891309f603b42c74483800e0014033803302520bfc54e80ff081a1e5a220c1cb0e510bfe00380050066243a17bc04117ca25c213cc279025225c402084fd17ce001c46a88e712c220ba13cc129000e0014019804112e207bc021890f17ca25846d082790c4215ec61981f50a46254213cc01500de03b4421419f808607bc076816180de18842bd87de825301040038beb12b9037e27d8cc081a30344373812d0de10346098812f0dc501064b8816100820fbc63e80d081af00c4009404192da05840338971034e06ac02080df002a007400d80190fe2035c06482790fb5037e020816112e2037c094819f08821fc4019892e833f058402080df033e1fc4019886d11e9067e0b0804101be04a44b8819f04f2258c2c188fc833f23d446882f7008623d441c80ed033e01ba13cc50719a9067e47a8da105fd04a64b880a7033e069c0d58007007a018c02e80c91546120c13080e3101622ec03787cf11a209e441c40df808205844b8836b034e0d840d580df0252001c01e805d05121f5c55180c901c60924130806f0d9622dc45a82fe890723f424188d88253037c020816112e204a4220c49511b2010c220449586d60d843eb85f90511110628d8440890721040768d9d0d4511064b8836b06c21f5c66382888253037c0b088ff05ee3684094803f05fe03b403742ff8c4215ec62b8d9a85ef0334094c5830251037e020816101be0bdc0718063178e20cc075889c85ef0bdc03180ed05fd0bde03187ab05ed1076076884085ef210c07688fe81bf058402087f1006200bc031897101be216c42a858310e21eac413803f0d9609242af40df80821fc40b0803105ee188c33d8bed09ee20744b888c112f2037c282824917890bfe17f81290b0620ca17fc0cd0252160c37742f780c601bc039803f030e20543d581290b062272094c4950916120c2488bf10bf2258a06bc8bb10c2142413081ed05ba08da020c16102520bdc0208015003625c40d381ab019209844604041834e06ac02080d701c6030a06bc04101ae0114037862317da25c40d381ab0192092413080df1181035e4b881a70356251c55180ff019220f41248261007e22f4037863701bd01064b8854b008200c40178033000e029c24a848b0906124412480bd01ae19ec5f680df18f222ec20e80f71131035e06b81a90c461a04037807101da03dc0bc88a50a320f7c22c8bc702de209c0be882881af06ac0228043007e235441e828701ad0106018802f0066029c0d380c701c61104311806f00e60114021804102f224a443288bd11aa2204278858f05fe244a220c97117da110443088bb09e6076c2ae82db0a0a24f2220c67b12921076278819f008a14640378621144a0f7c3fa85e70bd2184217bc971034e06ac47c804505ee1074037862306162fb435d867d0192110460c467d92e2092413080df116d10760d381ab0d410bde02281a70356038c17b801501850bde07181a70356030c07185190f9a029c0cf81a7006600c447a88b7018e092406f86350c7a289433e87f507bd04a60b0812901c60bdc47c8909008a2a8c00a85190f9a029c0cf81a7006600c447a88b7018e092406f86350c7a289433e83df083a1a6a17bc0e3092a122c241849101da160c5f88aa3000e2f1a094c16102521d4c3f98971034e06ac022851900de188c310867b17da28941ef85830fa60bdc06f824901911fd625a869a8fa71f4c25a80a7033e00cc34d89388fb7098456b475392e2005400d858305ef069c0d58627119104a617b81610ea604a2350c0150d411d4e02d86ef91fa17e607f8bc685ef05841b5836105160bdc47c8909083e17e441946a1803622dc313c261019117e647e80ff01b90bde17b804302c2029c0cf85830fa617e40038015006201bc4648279118d17e62c187d30086029c4b8819f034e06ac3778aa3019203fc130884d1192006c13c806e85ef36644674161800a058402d82f70bf2366c46745f9800a058402d82f712e21fdc2fc86270d42005c40c87fe8d43001401e80e900de18842bd8c570ad625d2313c005007a03a4481881111c2261c00b896685ef1fdc4b882f70bf31d4c66487f912990bde0b089710a96001402c805b0fee00f407482f70bf2201c46a8881002e01bc310857b18ae1afc1378d9312ad17e60748005007a1fdc0b0805b00b225c42a582f70c4e1a8429685f91049189e00b806f0c4215ec512888712e2152c28f862718ae09bc6c9897c8c4f15944b8862711da17e447842f7929a2044470888b002e148c17b806f131e18844158d928d4320443fa87fb10420fd417b41618fee0584350894d107a23e440389710ff231c4310857b18be235400287db0fe51fe61f783f717de24a2350c1610d42211c41987f90b0621323fcc5650ff1211e20f87f992e214245f389748d43001401e80e9120620444238017199201bc310857b0ff2222c02f88e10a461a823fcc847000a1fdc033815d00ca25c420f89870fb714c42a58a1882c31fdc002803d01d225c41b583610ff2) (ReplayFast.packedGroup 6 0xdf40d9492d8686066a0d9c4a3036520a61a08828925314142d348c582c6231233bc791038e1d322f4c6770bd1246e2d28d24829b12ac1c580c10299245e1c18d128ce319c45ca888a8b2714cc2c9435184760dec1a849138ada108a2f9c32d0be5243e004801102ad24262bc853892071b5c5f348fd83c2098a2a5c2630a9614242ac48f98022003c06d48f58b6a180a478c3830572346a2e0c5c10b1923b6017815091cf0b3418248e1855a07e41d18bc091bb100404b48d9889e11442d083d491ab004400580c291a3004406148cf873e0e0c1568c009193151c35e4679804e030a17cc15f05f10c1e16583068b5316a433c48c18462230411b4819874a2062463c547046d231616585f2918300ac6b842f9873216a417c85e8917b0acc1e148bb84060a22219c2cd0b3a10ca45bc37d094604c40d748b587220eca452c02902a122762d084e891331004235488b872a345a443c00702a52216147828b00b62a72440c00d000e031243ccbe1076d21c628184ff05d521b602f828c90d314242ad459f858a168c2cf820490cf17bc62148658c4208ba403c02f100d218621c849690b70ddc1da459b8b36049c5da468b8052054a327c2530c9e1a2c20d46318c62094a42ac05902d909fe1cd827e909b123c240844e908f08f415682648d870a842b486c28b33128c2cc484389460de42ccc12d035d15d61c381e9102114c62988574886f10dc2d7859f0b3121061f889d6907b0b14181483980a605b241ac027012d20ce21d8496905f2c74544818513d520b616285b5060920ae2a3823490530ae41e1482796062bfc2bf8b00904b0fbc29e4055847208c402a8c089023030413141eb858a07ac5d785ed102120861c8831307652076163811b05c920662e08602902b12dc3654811858a2ebc1d185ef040905262d2814905d5203e1548b8e901b14b42e1480783c60b92401c4b91a1d1ffe0b483e308dd1fee2b8856f09d107ae1c381eb0b460b9a3fcc1eb0b460baa3fbc431184519360d482c70e5918c63268630829704e40a580128feb152c13247f398de066a3f8c4dd18a11f960ee82ea8fbf0d941ab82e68b330b242cc47db8a8e17723ebc1f906090a062d982808fa70b1c00945bf8a0a13f42ee45bd8b7e16f23e7c03308251eae1db87ab03791f3602e840e8f5700bc0624753837a0edc0178afc8e530e9c5eb471980660f6238bc01102e51c562168ac48e1f104c643840a8b7b16f427447038c3e0ed2378c14908a5081627485b9040a0c122dcc5b10b7213a2377c389076d1b9e0ee82388dc70e6c6a94447891a111a010c02119c118562f286148da7010c369416182c221a2344c37f0d1113ee27d8cb88d970e6c68746a388623592350c1c51b151a6e25c8b9a8d030df46864069802e01a233ec3871a5109f6021827c8c4f011c61f44a586fe12922f4c3990bd1096e084825a8c4b013c67744f7856a34ba011c02309ed06460c88d548c43014c647451f871633ea026c04d0a3d18461c281ba8063142401841d58a160752204c409192d00e601c8c168bff127426344a5894a36422fccbef18fa098a0a6c14d037d17ce0fc8c128bd312dc2f945e7897a0e942ff4279894a09e22c7c4b3098915de1c58d348abb02fc6ab4495895e2eaa241c80f101a125a20ec1d1099110161d18bca85ff0d941aa81dd04c90bde145828f0136348a13cc0ad036100c6018826103d909b60218c5683ab00dc656419f80a6046c0c7817281af06a40d580d682c301746c441298a960446297857281bf001c1f4409985e609b2020c0410fca026403c8161000a037c4ae40e981261e5a04cc16101322a8c00240998102067c00280e906c201541b5805105121bec04c805712e21c0c6738cc3025102660cf800500ae122c248805308d625c40ea8099044e044204cc05701310446002805700a20d8402a836b051203a46d081110e2e1c641ee8c0c833f2a8c0b0c007004e0012094cd9711f90446074836b06b21c3c113826281bf041c55140b3804a13ec0ec409991f2242402880b2808325c406f809902220104487812912b9044604c83ef11fe037c020897106d6122c1b084910a521fc40b0800500c2017414482f71b42067c1f288d908da019c088836106d60a2407483670b9e0c0c38a888505e6245a0cfc0df0fe2237402088ff0132037c0b0800500c201744b8819f0a520fbc421803d0916124413c85cf08da0f9213cc8870da6246a0b0c97101be1fc40208067034e06ac0648261045e175c4c04099808202640b083ff0f2d026604c816182c2252204cc0df035606a40098099008225c462580df0fe223fc1b58361007a0174144827905ef14a46224279883a24b43ef801d1b3902660b088ff01be0014074803d128e1fc404c416182c2005c4068161003623044b880df034e06ac313419f803600740d381ab0252200c31388ba82c3011406f804112e2069c0d5827905ee05840948aa301fe0324071824904c220b4365858e82c30bdc47f80df02c236540d481ab1a450586022836b06c20a2c0cf80dd01c605820cfc841033e236213cc00512e2010413c82ff00b2016c27e85250a9613a402280e900de1884512857b0aee15cc1378cef10f2147c2d688ec85ff14942a5836b06c2286c27e854b041e266213cc8ff04f225d420f884284f30114074806f0c42)))) (q (q (ReplayFast.packedGroup 6 0x1adc33d80490a26146c0154049841a087c1118ad31202202c35c8a950af617b42f5804901b6317c0fa81f704de0bc4364819f0a66119c2e1419f944a15ec61981f705e21c5c0fa827104de317c24985ed06b612241b184810bd6123c2d5819f0b8614b44a987d117e221cc54984b5077a22c41d6818904ee0c7404a82d307321f122d5c5ef0bd611641ef85aa8e2f17b42f589230a5a170c22c846707be2452364c2f104462474569857b1866289403a8851133615f44ac8c5d152509de5128a9308b217dc049873881b7083446f402b841a00ac2f785ed0902123c4fe84e911a614340f288eb004628ac42c404981b6184c13b80488b57282c4a94049841a036c10f85ef06da0d8c2f5804917860a2a024c8d70f2e0124418809301b912e604a879681b7083406d88df04ef013c4a540db841a088c10f80db04ee15f41b1836d0516300c25c88da8afb088c11385ef0bda14bc6a284e88973300c48c82f512d509de06d820d043e088c56989010af609dc62f885105ea20da13bc8db08021e5a06dc36906c608341118305043e2b4c480857b0bde0db42f580db051212e413b8c5f04ea109442742778bde17ac4188277084a23a225cc1f30f72100446d40db841a2b4c2bd80db03e6237a06dc20d043e24042f785eb04de036c477827513361096297857c81b7083446f820d043e088c569890104ea09bc1b48363060a014c3648425012a024c2f785ed0bd6036c38b845907c216ac274857d0b1614344cb4425841a087c111890104ea0da41b18305019a0f6c2f587c10972200c36e861d08492b4e10f8901041a1ad440589ee9457063c08d8ca6941714b42be49fd8bde17b428784e893df089c4b749cd84de15f2405c02b0bde17b44e689ef0a1e13a429785850b06264c405896493df17bc2f689ef09d2144c2978c9d0b0624ea4f7c5090a1a27bc28d858511c927be2c28c99132927364e2894b042a24c24e4c5190a36235a4e2c5850da527062c189528da725cc661895e8d63237c4808c5f1089198e4a7893507e61fa231ec4f109de24fa31bc5230c4e185635880b28b9f003420b4527849a27f210ac4f107e230620f7c5690c2900862e581ef0042086c574402180420fbc2e785cb042a2cdc5e089ea842b172c010862303de149c10a8ae88c4730345a645278b96171c2e7802103de30345ae8637198a188c29389ef139a271401282d7199a18ec54a863d0639188e00e8a3716f62ba45828cf1041e188c56e8bed199918de59f8ae113aa2c8c1078215198a2b4c5788a2b003633c431b8ccc83df172c2e385cf004207ba31ec3ad138107be0f783ef166e2dec5ae863d181a27ac5a6801d1782318c6628a89146e0bcc369866304422b7231ec22704562b745828025199a18d42bd863d18c62d3429186250c4e09bc6018a368c7b333431a857b15121a7c179804b169a07c46628273146d149e113820f139100862e58b5d07de325401083ef0a4e037a010c409182e172c2e385450b9e282c0108ae916f60fbc1ea8bef002a2b74666863d06160054021806d01c610aa60bc5cb13d5282e2e58a0b0b9d008666983ef0436083c10a8add16f6008452fc03707a9282e4f5818d159d008660b89eb169a2c1452f8a0b008a03cc0104c1793d6062c52f46d3803a2ba458286d3151130364f583f3166d300e08180dc9803005c6344a938a462a4a2e7c5cf0b962c725ebc62f0d4e0ee25e5c48d08fe11325e3c4bb1a4d2f1624284d0910f003c4434bc187e606145a68c6315112ee625481be972f129c5cb4bb59b1a15642f78c6485f30b0c17c4bab854a216a1d8c2a507612e6e18783b0968714a41f2482d864620b20b0cce302c12b161bc8ac4918b0cac46248038736200a350c37d0d412cb61b580410aaa0d641344641809e19022fbc05919350e661cc85f6879f0164608413d879e04f40094b038b7611a2568c363092d2b161bf87b0807707a401d4149867605224ebc00d000e0322092c13502491e7e25984af0f3d274e259870c8aa714dc2744247848e154a4ccc99913a6275c4f04aa3891a11fc2284a9782820672509c4c914260d12546c011001603124fbc41913ed286e08f815294330e5430a4a0787022a5a09ec435027928061fb8b248297052c1db41b186f206c24ccc999165a0fcc5a249d787e227624ccc3f507ee2c82092c4390249263e126824b140d20ce5f783d11422142c17544ff89fe140c17346e586ee1db20adc4c102b61b940e286ec858f0b1c1b482c91065262e37c84a50dd9261e056873e827b0b1c09e4125858e0492054c4dd01511d7e24f849b0ebd260631784a48e5f2d045a983f513b91106220872f038a1d1a220c1d108811d8628383d08e33141c38c403b828a00ea3aac37906ee1d5214ec29d0ec120f602c805b107925f65a1870103961bb24bcc05702291d863b3877505321c0214ec9790ec20a7437c4979852e0a8c37d49759402094456849678982300c37281d10e011c5e00687168c9f08ec327489d801e001c0ac459d8b3a22724b1c4a51772216a4b0c08f1aed255e5ec819c92a314144a6cd730ab1080e0b38203061125260a181be8d4712ac3514947865a07e46458404927b017c103485591f22152408c1df102124e6060813f036d24ce004800701b124be0f68035033916562ca82ce922712e406789128367) (ReplayFast.packedGroup 6 0x1adc35d867b0616311c01180db087a21740bc803505ba055c08d887d0302227a04cc4f10bda0b7c28685a7087a0f2c5e4864a80e3000c10e8901008630cc038896500d209b41378c0e80e3010c61989fd00d2000c11280710a5a25da038c9fd013214bc038409993fa233429c407193fa09b413785eb121101a6001822512dd005e4a085dc8007005c001896e802f140c2a081f080070c7400b802b0a7608dc48e800302ba178c0388519008a0fd4034801d09e2085436a86b70d6a1aec0c6867b0af6289462383df094210bc25a809908f2186c22f8a99113502660d181a50c2d01a61fa851911a604644a1809907ea011428c85eb0d6a1aec2bd8a25061607d40fb83df04de0bc422c8c371276107c41d805901fa2014451818d00d1046654c8a63023101c600b80711261046628d80999872026449b4071923a000c27883f7023201c433d86b70a7a192c4e4861311dd01c61fb84f100e20c2c35d864b11bd01c648e807107ee079412c88eb0046216212cc04304f6036a0f2c4f107ee311c21e8003123a046401a811b11be010c06d8179031a055c0f288a70bde124c1b784890902164c4bf411987ee13c428b853d0d6a15ec54c88de80e30fdc278801d0bde17b428681190a2e14f435b86b50d7619ec2bd830b188e2a6421e85a703c60774171856110b223940c5841900e201cc3fe803f01c62bf441841198a1a0fdc27885ef092617b41b784890902252c27485930a2614f435b86bb0cf60c2c6238119087a0b8c2d3411991de21dc021818b01b502a60c688a2802f2474015853b046e046418e825900060eac08d88df0152005c27684ef0132265200bc01707ea192c36a86bb02f20c2c3208c7100b2211212cc3ab0896336a054c91d005614ec11b831d015209640c688ac815327f427684ef103e265412b80a884b32474015853b046e046418e88df07ea01141ed89fd0a26000c359864b0d6a1aec2bd830b03ea01cc13780cf01c6115c296827104b2095c40b857f103509c632586b9152a00e4168827088af14e4411885100b232ba1d5c8df04f627f428983ab003221aa1d5c3f50bd61b5436c84ed0ad609bc2bc8099132509ee0c5886a84e30eac1604119805614ec11b8099078e148c2bf89728007247413882210056000c18e84eb11c62234021852115320614323830b0afa24d400e807107de198c35682d10232156c6b881ed131a137413d84568233001c01a886f190604622bec22111c62a64323830b030a156c01c82d10d59156e11088e30086095c15682bb1026005c03680e501ba2122275c271000613ac04c855b0afe23922adc099063a010c54c8647061615fc44781850d5a0b442ad80db126d156e04c803904ae205c00b806d01e222ba275c00304e20c7428b809909d6239443d88e909da15f429e86b5144a01342ad457d87ea156e08888d689d7026428b804300ea15ec35a84eb1122223c61c83f50222220a04cc5ef013113ae02180750af61ad4323830b0a2e061435682d10ab61acc0388069187213ac00a81ed04b2095c40b455b830a010c03a86470616036c1fa8522822317bc2f581108a47252c49889770a5e27f218ec02b0fcd026612c8868800709c4110802b00061f9c46f80990a6625fa06dc3f719ad02662f785ed13fa13a427580db12de010c04c888881b725bc1fb8930800709c4110836906c60c0c015831d13fa036c4d5855b00061fa43ee8c770fc5000e2ad80030a45156e2f685eb111a2254441887f1392170c22c83df186a0852001c2f3030a000c34f8c73129d000e2f685eb0c8a191c316830b000601c422c801d0b86250a291c8e310f6235c4698185073313c4334431d91be144c01589ab04e2088418e852d13221fbc44a895907ea31cc0c286470af60c2c35a806900e232644118019133e095c4a08876863b144c01589ab04e208841b48363060614e418e82f3110622441cc86b50af615ac312431d8a2607dc2bd86b50c8a2a5426e8221005617bc4a58399063a09bc156855b0a4615f43f487ed0afe1faa291c5130056148c3f48c390fd5148e26e8513030a1b6429183188afb00ac0c283f50632198c16880388a470b4400a81ec87331f6444683f51932225c2e28892863b17ac18e87bb0ace25da18ec56b12ed09d64b783f50fcd09c601582370a8200ac11b850303e317bc2f684e881b71f9c4a583f3126100ae106821f044600ac1f789ef03e2036c67e836906c60c0c2f684890bd6123c23585c30a5a09c206dc9ef0056087c13a80da85a725f433b870884ef1104398879103861d320f8c02b07de07c4631827593de088c10f82270bde17b42ee850d09d214bc138c90103e7160c4bb41f1843e00ac06d89ee833f16dc23440db80962714480404b92960fc449840498b062672015c22700560124025894e809300ac1138ad30af6088c48f820d11c6087c4828049111a28942f5804f0a4618946208a931866189c13782f10d92116461b89888097089c106821f044600ac4828ad30af6247c4718049111a17bc249836f0912120402589890a3a09d40f980db05ea164c4c840db9312241428485811309012e309857c809317bc2f5804b189a0bcc619851303e227344c4402b95a615ec111821f0bde17ac480802b01b6146c444804b189a1afc0fa8c331246249c1378a0a8057083410f89011016)) (q (ReplayFast.packedGroup 6 0x8d2027c30f11690136034853b0046000c11880690046260c027861b03ea000c1b4835b0bd61204244804d05ca247446f886b142e0b5431a863b0af62a5408082f50b8a25fa080c8df0a3624741b18369188207dc4a5804718c62114182810106320c5c38f81cd115907d61b183690606247446f888905e61e22027c0031186008c0348983009e09f2026c029031e0132027c53b091212042f5848f123a237c0c9851b0bba318c4a5804f09f624c4016804d031e114443583d7142e25cc31a857b03ea15fc137857912ed09f6011806904fa015c29d8c850bb909f6011891d115a064c46f894b1112060c3304193832624720f9c5570f5901a64b785ed0bde01a20ecc5ef09fa15620c9c2d712f501c600180711172232c16c885680e321d416b82db10bd01a62a08c5a809b014c04b810b057e01a2011c0230b5625ba011c02303b20a5400185ab009a019c119404d83b2013408881f2809b076402687e70b0a1b4c025404d83b2008c4af85ab1306174c2e6807112fe09f4247848908d2000c29e86b70d6a2fb42bd804d117e235c66e8c5f0d7e202441f8883020e009c0288193012d0136512857b052a013446f86b11112040c0c985f684fb0a542f14023842e1f9c5f180230f2d0766480898312be186c30b86250f2e076411487e683b30fd400d894b022225dc0ec827d108a041421541d98c862fb40ec857f0492157c4b946258422237a30dc0031185185e2e9807086a30d4433945e3800608ca29ec64b0a7a145c47745ab8bae260a134c26904ca026c5d14593874608f41628baf0c9a06ac5968807002620f445d45538aa61daa2c4c0bb185515f62be8a67137205f451f457d943a269c0bd89ae8a13142422a40d781ae00122b0c00b1859156e5aa8a0508322c922a9c73f03961d9a29cc45d157114d61548a128a630aa450a452d847a0ac414743b386ea0c541d9452386a62f7a28cc6df0d95143e25e85fc81db0de4076450d85420e6c69041ef873607ba281c383177913d605f826289df0acc1ef44ed866a0acc50343f387e61e5a128cb6516be160c57d424b84a2092c57d44eb8aae1b8a21fc36d087d11e658b8b0d07e22c4222fc1ed0471115e2ac884688872acc4fb8ac2887f000c13244258aae1a221efc38507790f2e0c58a3c87570cb46b3431d87420c721ccc3f513a10c763038d4c86030f7421042ff93021a9a16fc5a50de10b760fc8283865a08c213dc091033909c617f867c84db1a1c6c2425986721f9210ec699099103ae1d2882c81cf039c07589a081e3269407889f2842b12ec234420f897611aa104c4a909a90806126863683cb092c50441a595de0fcc57941a3849618da08cc3f7108103f616283871a7903de15d81dd04cd03ce154858881db0e541d940db804e1f3a054c0a901b626f40768a1e81b703dc07789a28153289c4e580eb154d026634c84c280e700941e5406f87fa3242034c4d30c1901262f785eb050614c2021c94316ea1064411402387ea252a001c003041e008c024894f041223ec02189c08093000c01585090a6e08241078049120a241c2f785eb0afe15cc4854049800600ac28485370bde17ac02485850b0615cc4c9402b8bde17b42a940238056008c001820f0fd208243f085ef0bd6160c63d87ec8047008c024c003041e25ba021c5ef0bd631ea011c003041217bc2f6851907ea008c2878a65008617bc61c80490b0615644c940498bde156448340438086000c01189fd0a6a08040ff820912020fd428c86b5144a13d422c86bb06160124034807302f205cc08d827a80d303dc4564049911201344bf40438006008c2f785ed0a1e2994105820911e6160c491402387ea0114001820b0412008c02188f31222249403481e303ba085400e86bb061601bc07180f301da200457e88368087008c1fa85190bc6012404c87d50732062c021409989e2007403482e30daa0fd428c85e303161f24021c2150d6e1ad433d8a25008613d4250842f088612d434b40698a1a17b42d3843d042a2f240214049804624fc2868003041223dc2f68585126e160c22a893a806317b42f585350602170a011c3f50a32000c1058209004623dc64c86bb061600c403980f7114500c605489108047000c105802307ea14640228209003a010c21f8c670d6a1aec512830b09ea036c037803111e603dc4504031800608240c6889f031a03cc3e584b50942178c33586850b0a106a011c4ef07ea3122001c00311bd0066018811680070c740018069003215ec35a802307ea01240348c1900e313bc4bd40498ba6260a011c0190af61ad4321867b00d2000c10e80230092240431e864b07ee160c29140498bda0b7c28685a7087a174c4a2804389e20fdc6234023804601c448085d30091008e28d882517dd006602180690006087400c83f707ea008a024c0490222256a038c4ef12d223344aa4023920230cc291401980d2000c03880190ba6251400e8098803301a403880fd0232010c001821d00d201c401186bb0616300435a8a251866317c28d81f705e209b4137893b1076201404d81a30d7e21fc02c81a512562a4c5fc845901c62aec037801910c506962f785eb0849068e49d85ef0bd6282c4a14119800608740348071004603f435d830b04da0074150862881fb18f432540238a36010c47b801d09e20264486853d09e2) (q (ReplayFast.packedGroup 6 0x1db4357861f052d07fe06e829f0726127425f83b90d5e187c1d98b85068a0ed43c08789061a0dcc15d82c501d6077433e881903fe090420a462997de18a214bc393052e216a40dc29f17090a9e2b582a68f7f04b43df42a78aae0a9a409c79303a21cca16cc37705b1204669d8bb68f4b1b7c2fa42a78536161a150c2a1054e1e92405c5d31181105621b85a309d1091e20a8246901317342364807805a0f62402c49d03dd17e65f785f904c91fd654d8262848309043fa4801867a08da3ffc18514fd1ff66038650847f08fc05247f9805a00a422747f780a6015c69347ef98de11aa3f6cc2f01861fb20f0c1e104651fb6468816c8fd306743f2c1d5081d1f8e667846880b7016c02882368fc330844de47df89ba32aa2cac7df15f116462c885950bb91f7e3ef8b5f0b062d923efc5810b0a2d8208ec1a902391f762a685588fb307743eac7df176d1f4e2e5840e8fa311f43988d1908d118d621886348a572f3c2e5852b127a11ba06ec0dd0dc7130437147cf89821c523e5c43108d201842c647c9872a0e443c547c597ae06c23e0c78d0efe22dc3a3449b893e126c3ae47bb88da11a40b48c7e8e4300b461846f796c615fc5b346eb83522182068c0d10dee1bac09587208a1b17ac11e850c8f732f8c571479b8b4e1772211c4b108451e4602c8be08ed70e2c1db475b8142105a3a6c23519b6103a39cc6750d3a17fa392c7250d451cc623e8cbe8e4b34cc3fb471f872a0eca38bc23d055a098a1ccc5d905c2177a08cc9df02320e6458f45438a7e150c274470980d2125a378c23d055a1bc2381c32d045d1bc61c588108aeb08f41568bb70df615d437846fb866e0ab40ee807d1add013e1ba804e8db305a436c465181721942378c0b9002518d61c5847d087218d41db80c102ad1ba602b88dc8dc710b455f40dd8e160374364c1c90e9d037636480dd04fa259a364c70b01ba140c36446d380261ffc2e686d28db3059400940dd8d96037437d829113a61c3436ac49d0a310376365829101b91b4e009807f1ac1037626080dd0af210b451787788d971c2c364c1d30f251866131826709fa33e226dc61909b51afe007800702ad1aee0fc832b11cd194606080128b5b16b43fd425386ee1274057855708361a3430f865104a60d2c5d54253815e155c12946b9893a1a4a359c4b1019e1ac62b584228d5b0e2c49c43c187020f02299c40b0a661c3a348ccdf14222eb21a3c2a90ad60d1a1d0c4b10d2d0b364898691100509d61d086071aa109365dd826304ea0b3412646a1862a19c61ca8670873b181c68f4325873a0c941ef469f86761fe234cc395053e2e343654697853e0e4c50a456d8ada2862349c56714310bfe17f85fe855f0abc65d45b78c16344a2d7c5b70b5e13a2338c67107611a2603b8169125904960a081251aae16240b48077032d1a161a1819c82cf058c0b385888cf72f6c62946778c120952334c60b0411198e00f84968cc30f941f384dd000e0f5232bc379062a30543404653884e3012325c4a909a516ae0488196868f033c1c981d3096216ac50a83b9068e194c35246478746358a322c05d17fd190e2c48ca30149092e4c7824a8c8304cc2c4463d805e23440a9463b855a10121d8c377076118e6259879a8b1f12742c74635871606f2316c6050a1d09fe2548c24847708ec13f448b86c2122c300462b830a26f2314c03508a507a60f487d28c4f2f8c11b462587de192a2edc5db004217820b9c00b000e05ca30bc1a91a762cb22e0c6d714c9125625f85c08497092c4ff436786460d9a126c00304990c460e2849484fb0e7c13e42f986220be22e0c16b0b81111e24284468bfb070c42145f7894e342a0b0c05d02c107d630281f4887f0d6c21f459f88023202102c3a30409124615a8bd486cf0e8c2cf414b8712052a163c367058d07ae19181ea888f124422345e78676246a148c3a10c0e0a422f1c435089d16ae1c984730846195c34983470e0514361d3837089eb0e2c27a437d8966143213cc37d04f114f630282908a3718bc350417582ea273c0c489a882eb05d40c38a4a8a130ca40b644fb89f606040c38a3c89f726a40bd89b289df06340c08a7481e318fc24b40e781ce03c2241c3431a8511562538d48887b0cb43ed43fd94da2b521ebc3fd08d10c6604a882a862f02240ef822e8607155c38942f5851e115414440f981f218ac26340c3801a001c06142f38b76251a16fc2df17de0522174c2c506420ba216dc11b076d0b6614b8a3a85af181412a427d867e13ba13ac23d05122eec284826284bf114431c844c84ab12a46a0424d84aa097c1b8408b897a15e203fc08b00fe004a0fbc09b005e2e620fac5b50bcd075e02e83e6833f12ec6444193897610c40cf41018a9a01ce04f841680d30fa42718416809b12fc2d985fc80970c8c5fe40498dd21ce439281c10eb5008e01683d2803f01cc024804d00d2008c00184930912120424788c3123a13cc025894b18321adc5f68a1710d62e944bd8193199a075c00d801f0fce120c1098c7d120209344b9407380920134034802312622f8c00188c309e617b44a584fb18320b440c986b70cf62fb403980b3087a169c282855712e5012e5f1804c80930134034804b00d201345f1853b129609d4369857f0b0a25dc024890080972f8c025404d80d214ec0118003009a) (ReplayFast.packedGroup 6 0x90457d81d3060513fe27f85dc87430e843a744e9811e34e20b3c14102ce355a256c24709d10b3e2cb82ce858f12b4163429b85361a0210ec21d1af91a0625985690aae1b0233ec3390bb919ae04281168cd3130c211c4230d510e861bc81cb093e0e822d8c49f06f20dca219c5b10865191e19e8801045e15144974307833a25042f0416382c60c1a1a8c35105b118c6005800702ed18b6030816e8c0731643f885a681c3002407045e98576157a2dec17318390c9e15e83268b73023c5d4459b9b060184206451b865e1b321bfc37f0aae02c43588bcd1a950d9615f8d1484bf10c412f42f58c261772164c08f032d06de1ae836505920bd205bc337016d04d61c586ad017e06dc2b68133049902de28d81350c7501de05b8d3b0db201dc0cd4599872a17a20b3c16703310c5e15881f9118a111c19583168b130e9447a41e7865e16d4101808f056a251c0fc88c5045e1ae432380d303ce004a18bc0d501a60c5c00942df85be0cec0488ba68a370ac411e851a8b0f151c214456d811e0ad40864145826a0514009451b8df6204225ac4bb0cd1129625a8d68821f03240874301896a0c02211c6c5054d0ece1d181f9065a16e44734349894e1142121c35704861eaa1a2c3890dde04e42c481bc862316f4301430d87d230a44bc42598e561cec098873683d714bc5f1828c83d318146b641c58b6618b20dfca8d110205ba0adc3811a25053e0af8784823b16942f040eb82b607440d080af0ada056c07581d1093a07143ce81bf0d521b140e8830d023a1db43f785b5054a161c15a832d0aca191a08ec76d052e1de2075c0eb02b615b4057814f023a07160ad81d10dc5053e0e881a0823b0e2c0d381d10f3a053c3bc850d0562108c1a2856f0e52047406a80d303d21e040278788829f127425781d1098a1a9c34a83930766053c40d8788823b0ac42f583a50b6a07ac06a860308f604720dfc4af0989053e0a78780823b08f41c580bf068a034c0df8035023a004a0a7c38b063e053a0d0c4b10e7103ae3a781a102b615b405781c503a2127418886a70c5e1d54357861f1042129412c851b0f5e1e9c0fc80ea84b30744257849d0d2d07160e884c90d4e18bc25287b28343056c057879d093a12bc0e884c50d4a1a9c317874f03422e243408799024e1e042d2825882b7056c0e28792829f0774162859b05ca053c3cc41c5839e038c2b684c10c0e1c520adc15b06921e4c057856d0f3a07142af876d070a155c3038d1302e21e240af8a8a82b70d243c9815b0ada181c680442f898a1a9c317898a83cf079c3fd41c5838a1d3a1a4c79311e215b20d0c1a1085e0d242cc460f848610722cdc2c5063e0774172859b0cf9116e35286a7172a1a3c22d460d8e2212943794349869219aa2f8c15f0dfd1796259849d0bc9116e24e845a81f3033407c4325857e0c922f2c4c30d4a1a9c5ca868f08b717942b385f11a2e108422d834d0c1d15b63d185e5015e1e7c24e860d09861a945ca868f0be2345c2b3856c8c1b02bc3ce456d88420d3422d866a8697155c152834a89eb0a8c129434b86ee258c1a58630815f02bc39941ff867e0f7a076c3c9165d02be07680af03fe0a444b341ff81da0374260842d0abe1fbc561415b898210b427a40af81da07fc057896704fa056a057c7a301da1c2c24e84b3098e1a9c34380af01da03743b6452d872a2eaa27ac55f06062b0a220c1f9046902be0578557083510761d18a8e855f1bb405886f881db1eb420e87ad055e03b40ff86af0c3e1104140856f061a108e1c580bf05622eec211855888831abc30f86a5172a074424e8441062622d427a837711161dba27ac1d10f920ecc27a82b103ba0d1227ac88b0f051106349878a88470e2c11e80bf11f90d1611e84f4861b07443c483130dca22d2179c4b109850abe157841d0f590abe0ff86a50d1e16ec19682b505e6191c06686d4849b034c06a801283d70e8c0d3838b047a02fc158824d0a59044e19682b503f2024c46340ed855e110407684c90d4e18bc3a784a50ed903b615780ed08821322076c1ff056213041578441093a1a94353868f0c5e03b414085650f26108c0668113014e06c43a7411382260434049842881db0abc22087ad03d61abc30f87c907661e8c3a786af0c3e1a9c18680ed06261df20f5c7ad03fe0ac415784410d5e187c35384c10c1a1e8c0f588b30ada0d143a147ad855e1e4a1a2c323068917fe1bc874e83d718bc24e86810362029c59681eb0f010abe0ff827d055d146e34084a50f590abe14881ff0f461d3c25981c5103217fc15786a70a361e0240cc2ff0ed91b562b2842283ff07fc14887790f4612cc36a481389661462318c4a5016218c2401c0af130d15462a884168ffb275c08647ef8aae1db2198c2bf06611f863f784688aa315441b8477b8ace1dea32bc1c30cad0a8615482a08e3f05d43f046bb87161ff235cc3a30d7518ee1c38d3e8c570d0c5c3423b853608ea2c9c1830c5515b60e8871e8a6303743ce4275870209d2223c23d0c750ed6247844686e7074c2984345870e164a052c0a5002507fe3c9834503fe204c35c877a868b12741a288130ada0dca186c3870c5e03b42fe8b89061a0c4c09387891a6e16943cc437383fe1e8a1a2c49d102607fc6bd84c70d4a2e54401879483ff1de43c988130e6607fc24e82418772))))) (q (q (q (ReplayFast.packedGroup 6 0x1e4c258813506f2072c24f86970ef105160088144809b16cc3dd804c828b0cdc0a2863a826b04d402782bd0982094c14b808f017e045c21482bd011e02fc08681ef068232cc0cd87df00b2081c4634297809e04d415e839d04a612c424e87790a321d42129c04f0a0604d63c9874f009e157409a8bdd0a3e126423d808f0f021de414b82530a361e72129c29f0962094a14bc29f095e0a5c26182530d520cbc2da85890d8a180c6ba84ca84a7130c35782530f110a5e25785190f45094e30f8252852313ec5214167801a059a101c32d0405094e1ba8252849f13841d9424b83a614d2120c0bd056107be1c183268247048c16740eb82f203aa0f3c47b0fa1059e0088642816b15ac3ab404f809e1db204cc24b15ad013e02780990c2202d4340870a826f12743a78bd7035d01fe03f8b9d002502d602780b5093a04dc0f387a2826f04dc1a98099009e050426082b7067a023c27b89570012034c6c3896103de059c21441ef8dae07b209bc04f013205040b58d03057e0cf404783650c8e09b4241805f028e04dc0bb82070a56137422f41e790261de204cc76d009e02640f3870b063a1e8c0f7869b0ef107be027827d03cf026434a41e583ca25d4127852683cb2b640f28b0083431ac40ce4167857e0a4204cc04f02ce068404c814106820c9468182bf011e191c24182c50a56005c11c41678132013c0a084c106820afc047826d090605940ac802f006a045c2c3823881330264027831d0f3e059c0d0c38502d70d046ac409982821e0404c84af0f3902663a7849d01321e620b3c7a309d61de204cc0991a0d02d63038d028163046c0bb404f8f261db405881e7016a059c0d08297009e1e240b585bb03de1de20b3c0b10177074c38540b58282090437e40b18282079c3c0868903ce02c40b380bb016a190436c82c882cf02c424e816705e61abc30f82a305b212443bc42a38b720a8a0b3c1e7093a05ac0b382f285470c3c3c441678d5e187c0b387888537050c3518c53006602d439286d90b5509d61c9877883cf087413a879d093a05040f384f50e15079e25781e684eb1e740e9870b043a12bc24e814103cf0ddc26187810d521abc15286c50c3e094c3c482a703ce1de2129c3911735090615181d304a508766ae87a284070e9c2da87d6836715ac3bd40b1848212c4058827505fe1d9a058c241096209d40a0820312fa13042a9849f043a0334058855706fe106c3ba868d01a6035431981b317b2120a13cc11b02b109d6120874684db023c49642418e9e1db40e58424843b08744be826d09621d1c24f84c70d4e18bc3068279048109b610e874f12fa127c13684b1085d09b640187c484830504120421d843a1d1c24f87670aae02c4136839a82c716d40b1421d843a1db41a5874e843b09d40a084c10aa6080c0e5849d072e1d043648669072611d423b84af043a125414d82c3061e0d421cbc4c10aa6155c24e82f30d4e1a1c1d84275872e09d40a0849b17ae1f0213ac3970982154c0a08203093609d21cbc75f082a0504211874f072e10b431c82ff0ed110b645b862f0d4e0d2c2c7876e88471d8c1a58742872f0e5c1dc44158ebe13042a981cb082a1d0421182f2882b0bcc26085530d4e1a1c2ab83b18836029c2b642758e8e09d4683862f07371a9c17943978d4e1abc317861f116e013c3c38769052e079c3bb41b38e8e06cc13a4203872e1dfa0b1c32f04060e8c0b18012872f072c3a1437d828612ac611844f0b4230ea190c6130fa50ba60e5804e858b0d0404782bf0fe6191a0e4c375039109066c087a883df0cac6b341c9861e16620b3c30f07220ec20a0c33103de050419d81c8828305040b3824085371e140e5874484eb1d240e5878c848310b43c9421d84821e3a0f7c1670d9605020b3c33103de1db410e8b9302ce1de43c4839704ea0a6a10ec1ef0e1609d43d187ef06fa09f43bc41ef84ea07bc5c987790eda0e6c3d141ef8d72050624e81ef02821de43b68125095e1314357861f052e1e4a0f7c1410ef209d40f7414185d20cc410e849d058a1db40a0879d095e131c357861f17560a061c8878882830cc410e8141058a0ba43b6849d05021b5433a869d098e12cc3d142e989da1e4a162c1410712069c16283a30d860ba20b3c32102cd08763b6874f043a0cc43858b9306961e4a140c33b086e16cc14085710ade1fec20a88710bb91b8e04a819a8dbf0164436460f8356183a36ac7c917551076162841d00060b9a366c9e9136611744ec46c390ce0d9a274ca7f08ba2d021e5c827079616042c18b6a87972dcc2c28b6c85db2cd422e8a7885630ac411e838705d90f0e25786df10290e0627084dd0b850cce1e589b2866303ac39942918a8e08e2092c1250f3907260478a96824b04943bc86cd015e0ccc14883c30702072415e8327011e13a429586e685230724148876d05360e3c198429b85361e8a0e4c0dd0d860a4436481c913a61be4275870c8d870374057849d1aae029c14887a30e161fbc36143c387860372366c1250ef20a4440287a28d931cfc3a8839b87360a6a1e1c2bd07851ae6364870a8d6307dc0cd421d8eda08743a746958e161db4340cd810e9d165e39981cf0e1507be0f787a287432f3c3f0424183961d2a092c79d0ef21e4c0578241024a0e82216c1cb0e9d090624e829f09820374160842d0abe) (ReplayFast.packedGroup 6 0x526196820482470e142db4119886210e40ab406d8672177a022c04500d9044e0d289ca81eb272c57983f515fd03a607d81a081cf048c24b40e581ce26fc4fc80e5144502fe1998a7480b7155c3da405186d2000c172403b817a00ea024c0510f99008647082ad004201240a48355055a111c0fc832d0226151c02d8237012a06c2024c02111c20ab40a4835500921f7c1018aa0809300841568049017e099c5f78442817f008415688e1088e07e42158103017e077c0a68266817f111c470842b062e1ccc0818021055a05241c58355047a0ab45db832d0be6307438f404980422384156814906aa07e41d1804917ca099c11283050b8e151c2e585db0f2d012615681f90506012422388e100420ab40a48383071602fc0ae87970376109c13b40bf888e0ab40fc83ef0856040c0e4404980422384156814907160e0c1aa823d176e111c0fc824904de0bc405f81df00920fbc6718bef0232088c609847901d205e457b83ad0636199432d8a0501ea0aaa074c733183a06245288a5707e2294a024c0e902ba01240ddc35503f206ec0e4c32d046d06ee0408223036307e460983a301d61a0a0aec4b91b1d02fe15682dc8043057419680bf055a111c0fc8a9d00b2014402d83ab118e00843cb415d888e0ab40fc815d04ba1c0c0b5c09b01f619e20b1c79303861d3a0aec2ad11c2111c0fc823d0746057406a86171a760b2c28683710dae2f9c21f415d8136030c46a8aab0cf209a40ef814d97ce13f41194149847a152c5dd4141857619aa092c605024a04de1d38ce4824b16b46ad40f389521bba027c04f0f4204946a484a703ea03ca092c1250f3904ce4d883e7192222740cb41318c461e5a092c7a3096e222c2b386dd0c3a0c04210879707b6109c048847081e7120c103826c81db14e456640dd8f2601fc05782d701b308743b640bb93ba28045a940a787162a6c328826280ff00e43ce86ad015e12a46128577001a003c25d84d50da610aa01cc0390dea02ba01cc781015e029c1df8343015e00e422c807f01b2037434880b701da1c2c05d878881db157c3e1813101da1f1a06ec1431ad622045d68199151a05da06cc03908b2036431580950a8e04cc0cd817700be01843a6407f815e15dc03e80af0aee066c02f805902ba029c11e803905ae0ab411b82890dbe14ec1c7856500fe1e8c25b85f50db61b7432f86c50b5203cc391407f81521c9a01cc0af00720cbc0538d1d00fe0cbc0fc80950632151c1834039815e00e409280d9828618aa01cc0af00721a4405b832f014e0e8c16b84a908b207e45cf857707ce157c12180dd052a04dc0a0875301b20a141aa8247060a093c10285c50b9614420a0c4b7052615943c983950fde1b0209bc21f044204d64cc879681bb12a412181f90746101414589330ea62a7436b8355175a07b443285f2807302bc19780a700fe03744e383550071037605784a9014e0cbc03f824308b2220454e80dc8263155c3d8407f8aee2e2c35680b9001e01fa092c42b036212142b14039865e0e8c0fc8319012a17cc18280390641037619783a303f202542a3829319421d3205dc2a90391029e05380af0dea1dc406e82cd0175037605782d70dea029c3c140bb815e1bd437e80a78ef2029c13a829f015e02dc25b85690bea072436e87890caa0cbc5cf85770eda03e411d40b7815e0b5c3d140a78ef21c2c3c980af14de029c30887990942182c414876d0fde094a057c7a1009f04d402785970175013e05d80b703a604c402780dd0e0e02bc2f2870c81d716ec3eb40b781d602dc05d81cf0e66038c02780dd093a1e743c9812507861de2075c0b7017603ac09a8597026a12cc092849d0a321c6a075c0bb0e4e04c40b540bb81d61ccc05b80bb095e116c26441258a06013a05dc04f026214c205bc7a3015f04d405782590d9502be05d80af0662050412c80b701ba08f41c385eb074e193426081dd0aea0ab45db8847024a05244428555020217ec02082c70e59049612c8331016e1f3a057c0af0f0102ee09a80bb0ef20d1c38540bb826a03ac05d84af04b2127438084c70d4a1a3c3598778817702bc12c81250a62013c39b40af81d602bc12c84c1017609dc05b82d281f31c2c0678778817704d405782970e66013c05d84af0a6102ee0278375029a127438580bb026e0aa41408127065e067403380f9088d053613a80bb8e9e16c438540af826a0a5c1258259015e0e2c05d80dd0f3a12bc075814d052e0dd424e87330e161a5c1b982410ef20a0405c8162817706ec4b340af815e02ec3ce424b809e1ccc3858315049502ee14b80bb052e12bc24e84c70d4a0dd4385879906e60d3413c416b82d61cf214bc2590f2509e61a784a4815f02bc06e804e84b303ac12c40e981d2045a12cc8f1009e1cca129c37b0532193a120c4ab1291081e318827883df09643df81d1825604bc3ae41cb99220f9c0dbc05d021906c61be8d6a835b33ac226416b83a21e4a09ac3310263013c05b82bd073a1e8c02780b7057a0e0c09a849f073a12c41a083bd071e05ac0d987a4816f013c15d879303de04d41bc81cb009e06b40d88799026e04c405b8780836304d41bc81cb009e127c0d683b90d2604dc35386af0f46049c317861f0bd60e9c0d880a7040e1e041c382410bce1a7c65e864d049a06da103c135009e0ba418b878883df)) (q (ReplayFast.packedGroup 6 0x2e3a097c2bb0abe0cd45bb412d89520d1206cc06118221c7a05bc2bf025a036409787930f020aec3b680b70d42005a097c459002e05e4057815d0ea207d40a381710e8a0554097815f1479057615f8747002e1d0c18a82bb0ce21cfa06cc2bf0f2602bc0ae81f5057603620aec15d08b2005c0bc82bb02e21e24189815f0fde157c53b415d88b22484191801705761e240af87ef02cd04b600b815d02ca06bc093812d0f32169400b833905d6087c38f41af802e070c15d82bf158a0a54102839106260ebc339862f056a06ba102c2b5002e070c15d80af035e18bc3398274835f005c0e182bb057e2b142fe81af0f321de42398147040909d63b687890a5a07d43d141678abe2a0a0aec15d0f3205943c0801709460a5432b82b504e9059615f879282bb0ad40a382bb0af2157c3f781b316e5051e22a80ae821f04d4618810e802f02bc00b81f50e66005c195814704f602ba0a3c08f06560a9428d85b902ba051c50889b10269051e2dc808f06560a9428d82bb028e26c409a8c310fde043a0aec08f06560a9428d8ba1056a05745ec85790a82151421985e9095905765ff808f054a17a40b2410f96d602c65a382b713c502462eb80ba802f09e405787330576023c00b815d084e2e1c0cd80b1023618c4206829702ee14040ea800d00b20244087415d802e1ccc047815d0163066c152806101610576399808f054a005c15a82bb0abe05740a18165866a04120aec2bb0abe0afc0b28579066a041416f804f02ba2dca0b2c2bb0abe02bc22a87ef0209005e00b8732827f278c59782d916d504165088350802f0aec3f7834f020a02bc21382bb0abe023c0cd8169054a12ec15a80170952082414d813f0d221b640b3848d07420d2c11a89410bba119c1a84017857602bc2af8971069e109c15a82bf009a0ea4047819b02ca05a425d8017094e0b7c4ab8d4f08620e341d0834b046a164400180a38146125a00bc2a51422005c1a8c35113c5005e0d08bcf0c26005c11a4351965e0fcc5a3434f85760d362af833516a90d2e5f585cb08d10d1e36b8bbf101a1e6a19ec4df082d0cde2ab873e866b0aec3f7412f8f3204b40978742859b03ec166433394b6062458c4331959e133c55f432793960fcc577432595fe0c865778bf515e50c7e1a98c4e863b0d0c11c431b886a114218cc4bb16050ac62748b5a807300e43ce427986861cca0ebc279041d00ee64881d70229003e15d838703ba0cdc00780e9106600ec158427b8a8e09ea187c4bb094e13542188b97089e142c2e985c5054a0f5c18743178f960fa2188ca87030227a2067c15f019e1dca187c3d5174a1fe41524307895200e4684879c8603173426a42ff958e2ae45fa8ab485e70bcc38242f5894e236212ec47f04b90bce0e3878c85db0bb459042b185760ac216cc3f70f2d0ade1fa879683df0b645a240eb856e2b2a041c3a301d500ee041803a828302f40a0414586860c62023c04703dd003e007814480a30d6c02842f18576185a03bc0bd00ed08962548bad00521b1a0f4cc91168602ea0e2c50114bd044e2b08c1c81eb1e5c089806b01e9013605781e9038a181402685b31a9e342460282250e6201845f586030bb1013602680ae85cb168c27f41e7855e2c52036c58d08621f8a026c4bf0b6618140fa806d0732151c17284d104f201340f342e58b66181403683990a8e0bc4215406d8b66181429e835d06a60ce403682e5044e0a92178c1c50c0a16cc68482250ca62ecc39842e9838e1d3a16ec6e1015d024621381c9012209fc611813f07b2166a13dc4270122066c13d82970826075417a42d9950211745b740ed81da29aa16bc9d9031a2c4a169c551092d097e08d816d0b76304208ec11b0c16151c12f818f067e0b4c452811d0d15097e12f87e50c16046c30980610bbe0d04284425f8c1617841a08329066a097c169c4b5024605c212fc1550b7a129c12f42258976089205ac56701690b3e3678c2480c714dc03184bb07d90b360fb871e84b32fdc12c87008597159c2b5871c80f3021403c801283a715e40e98c1e858f0f9c4d8819b110d0a960ce871f0e6502fe2be82a5017d0b1608f812105790b0e4438268857b065c13440a18202105c050810c856f2a140c089e4856334ec3fa42af8ffe2772153c543047102ee05d84130f2d0a960bf818513510a8e5618ac10b0a2a9214fc48d087208fc009401d803a13c41fb8c3c814b021403c8103020e029214cc3dd0f2d07460bc81d0852f1044397879685230184650428b87921e5a142c8d511d90a0e2188bb48503183c487427988fa2f1213bc803055d09a60be873284bb121c26a425983861bb2074c42701d1094e10d828c8147028c1b841eb83d63182103c2070e65093e30582428497129c6548d0484870adc26c420782aa1c7a074c207012203a408a40dd81c603720f7c51d18e905ee0bd8a4e83a307bc0e8875884831bdc5b4423b906a32d2112c67f09a9088653e8b13030a276210ec57916f103f618f80fc840f02442138116840b1a643d14203840615ac3a04203838615ac3ba41ed83a606cc56541d38366073e58d81831509072623e8cb68377162c26d41b1874a0c420bec4fb02f90696557859314d505f614889bd02fa29aa0d0c6bd199e003c003819b032e0cec0ac415d8ace15ac3de415788fe324a0a6c7311849) (q (ReplayFast.packedGroup 6 0xd8c46a802704b60bdc0d98976818702bc244836f0926123c24084d501621004399842700060db42f5826b04ca235411482ad03a620e418c80c2824b157c4b981f3066e0704095885282031224240800306da0dbc247828502aa2ed413582770fde205a054c0af09260dbc24784890902135439980b1084e02a4080871f0ba621ac22880d08203000c1b6836f09121204247828502aa2ed413580e7860625ca054c0af0912120426a860b09260dbc24780b1084e100420380a910d60554452844d02360aec2e2879d0183096407640a9824e213406840a78ca20dda032c0af09762f841bf4021815e2e2c01081fd03f2029c03280a901ce170c273838107160304106845681cf02bc1c584a9034e17ac25e80e70a1903060578d2b00fe1ccc0fd865103f205c40fe838b09520a0410582190b92211c1b9871902760c6a054c0af004207e4695807f014e05c41c583770e660404423820b041a0a02053c065004207ec15686f1071608f402680a7018202a40928bbb11fa1f72092c0af0de200840fd8065009a029c06080a903f234ac03f838b09520404423820b10f202bc695807f02330a0439940c1855a10fc0ec80af000612ec2548301047102a605784bb1a5601fc1c584a9034e125c37581190ca22ee2053c0af097607f40fd82ad0de234ac1c5823d0952069c1068717108e029c21c8aa102022b44442406580ca0ddc05784bb004207ec0fc8d2b00fe0e2c2548651087221e42364065815e02a401081f91a5601fc0b881fb055a0e2c11e814f0e6602fc06080650a8e04920a7c0af015200840fd838b1a56086c10685dd0e2e211c28280b90ab2139c19e8928824b2ffc0f740c18bf207543ed40a9804207ec1c582170416086438b88470d761c64032cbd1026900f669880ae804302a417c803d046e0a04057838b095206f406080491a5601fc25d84d5046e00f417c817500420192054c0af05f2012425d803d046e0084695807f071612a40de83b709aa03040d2806597c2302c3e585cb0441012605780211a5601fc0b8803d046e1ccc02480af1a5601fc3998021119e1e742f8815f029e1df40e68315155d01260c289b2807b02bc1c584a9076e02bc254803d1a5601fc01082ad046e0e2c0de84d7184a1ccc05c85d7052e02ec11986ab04c20174054403d815e34ac03f88cf00420ab411b838b09520df42a381e104661ccc0928003037a02e4130803d19b61aac22283f900921e445e3879d04f20bb407685cd159d01260578d2b00fe12a40d38065051a05c466c8374807b02bc11b8d2b00fe0084156854704660e2c25481bd04c2000c39981a7007a01241468cd901520dd625d849681531e740b880a904f101260248a9c84f317c45388a810b0a2a0a01ec0af1a5601fc2a38233071612a40de82610e661214162863509aa19443ce81710b9a00f4024827906ea02a42f8838514e22a0400e858514f50e164db89ad0b0a26d21bfc11908d90df60578d2b08550d1e0e6814e85f302bc695807f0e6508de156823685db07343c2879505f21dfa11bc0af071634ac11e84a9037a32c414483a7015e0bb4695838b095206f4658828d06f6240c4238223015e0e2c25481bd018202e4695807f076e0bb4010823706fa025c5ed8547068d0df6040879d194a10ac158437b80ae3282176c0af004208dc695807f095212ec16d8029023211ac3748c2485b702bc1c58d30846f02bc695807f071612a416d883884430ab411b41ef88de08843ce86cd07e60bb2059c79d02e207bc1fe84f3104a1adc5f680b305d904d62078134850306141404377971602ba1bac5170a422b921b9c37307d604d21b9c3ed081d0dc60c289ce86cf14bc1b2c3e9036f005c02b81b686bb015c0298d46837713e40dd8ccc869f005c08a434d853229f200cc017003208ca14dc017005a0a6a1a2c009000e009c33d433d8cf6009c35d80c485030a044d94307815e048c18343358af206cc13a811b18da2792183c335015e0c1c399867702e20acc19f857903d90cd625a80ae865715e42af87ef0366264a183c0af01c60c1a193c22f046e00d46af43078c160c1a188c57905e706cc075418589de2abc0c28a6a85a7141c40342bf8bde0db41b7835b06460d9c20e42bb8872083a15ac6d70b2906b664a81ad08a50a6e019811684b30964399429595ea2fd457842818b26273a13dcaef0cc22bca13cc311159909d60e78aca8147028c16940c3818623540b741e580220024218811902a60e24140416584ea089c2cf81070206005c10d8b0103ca059213ac59f0126070a102c017022d070e5978b6b17ea2d1a0d7c58116f1059e1a9866c82cb2cbc56c8b47146618dc573415d937a2ad41f98ab8826f273c58783f3162504be5998b4b07e6279a085cb2513ba0fcc5a04109864e2bca082c2f30e9102de25d8461016208243fe40b1899e198a036c50f026e1fc200bc017016e1e7202dc78f03861d2a00bc2bb015e04bc00b84cf0699005e15d87ef015e12ec269810900b606e460d810b084e0aec2af812f002e05e40588b6b0b9601b435f8beb020902c615d80af0976157c26984270216042402d81b9025e14ec058813f17c61a445f78a5f046a10c426e8bb11011003626e833d001a0fa202dc2bb0abe0a54026816502ce2b240ae805a82cf005c14a8335038634b43a8415d8eaa) (ReplayFast.packedGroup 6 0x8c4132828902b20e0c0828aad145a2b8c52a82d50f6e09cc57b40ef812a07c401b808f0046031c2ad407d80fa280c133880280fb2bb40b580ef1451011e04a802300fa011c63f821481df03bc5594047812a008c01b81f1008e05ac2ad4047812a008c047819915ae08e40238be30429011e5ab855b15c628b406380470492185211ccb2b165215fc5934199843e16520cac111041625740048708831f04940888282806f06640958037047202ec0c787df032a0724092846b01761b8c63042398182172c0a681c9024a11a403081c9024a03042e588c908d1066606081990b8a1a143ef8125039211a404a8c60833306641a182eb03ba157a0ccc685024a03040e481990b961924234419982562544342834303320b4c11c85dd18c6085211cc6850686066409582d30816119c2ee85bf129908de2eb80c0806f00dc5f94231818e02745c84225811e08841a180170c4d04ce0998159024a0b142364221811e005c09a8bef063905de318817707a60b141054219838616145b84215964a2d045fa8b52815f0aec05740b7816e02ba058c0b1015d01b603680ae825b04b40574213983602ba108c331015d083e18780ae83af075c057420d841e02ba105c2f5015d082664f80ae83fb0c64057400f801e02ba031c063015d047608e80ae83f7089405741f9869202ba0fac25d015d07ce67f80ae83e309fc05741ef849602ba0f0c24f015d03a607480ae829b05340574123824602ba0ecc64b015d075616780ae83930724057415782ae02ba079c0f3015d074610480ae837b3014057419f83ea02ba0c9c255015d06460cf80ae8117022c05741758bee02ba0b6c9c7015d053e68480ae8297353c05741499a0a02ba0a2cd2b015d04ee5d680ae8257309c0574127878a02ba092c4bb015d044625380ae820312f405740e78c1202ba072c427015d030e30280ae8183135c05740b989aa02ba059c4d3015d028626780ae80ff13340574071895202ba028caef05b2272a021c54d014100fe2c18b568063182c057402b842a02ba00ecd49015d006e564818713c5000e057848909021354249836f091e02c4213802b00360edc0de802f003a1d4c4408a8d000617ac1954003815e0d8c249836f091e122424084d50162157c21380030bde0db42f685eb00620eec10881450526173419c832d0e660444032816d0f3a03b417680e680630a242e0828e8057007400d802b06720082015c0af0902006c1db81bd09260dbc247848909aa02c4213807f003a02bc244848109aa1734399802f06720cb401582290062302c5f087cb02e100c62f58310805717ac19683390b9a17b42f785430af20924017800306da0dbc2448481091e09943ef8bb50e32302c35f880907da25bc4bb851501650076057801b09120dbc249848f09021354058842706c617ac00e83df05720acc183855f0af20b2c1818992803b02bc2f685ef0912120426a849306de123c05884270036150c1db81bd005e000c015803100fe0ab405c8733007e020419e801d0296302a00ec0af00ce1204244836f0926123c26a80b10bd60074399403f846a0a0408d805f0ca100c6057802b0912120426a836f0926123c05885ed0bde109c00d8543076e06f400187ab0ea6157c1608881151a00fc01884410086037407340438e6605b41404031815e0d8c244836f0926123c24084d5016217bc1b685ed0bd60da404a8401080e084c399890f0526113436b85730b8a05240c9816d006100fe0578489090213541b78493091e02c400d800306d21bd417382bf0e6617140b6828111321004018c79d123a03b40c18888805702bc244848109aa0dbc249848f016217b42f784270036150c1db800306d20a9c1188095080e020401587ab007e243c17385a3006207c201fc5ef0902123c226859d006307f414e8900805702bc249836f091e122424084d50e66019c00d83b7037a00bc058842700060db41b185eb04ca02e435d89030296302c442801d91320cd200dc01b068602bc00d848906de124c247848109aa02c400e85ed0bde150c0018481091e02540a2819b005611342ee83cd0b5e00c2015c7e90a6e167200ec0af003612241b78493091e120426a80b1084e000c2f785ed06c60da42a180510336067408d807107f2018430985dd003a0b940f8802b07c20c140bb401d8bda17bc2a1800306da0564494802f04d624cc054830300861fac4c289371096145c01f801c81531fbc0724071833a066c08d81350fd200dc173815880a302bc244836f0926123c24084d50162025400dc0af09120dbc249848f09021354058842700060da4038801b080202a402882e70052030c065846b0f3a182c2e280c08187000c1b485a505cd02a619c807080371f9c057849306de123c244848109aa1ccc03888ad018621ac16880b10c3606040c6801b11122474170897b09f2175c4b781db17da1adc312819111bd01c6057849306de123c244848109aa1ccc058842700060db40548071018621ac1428155176a09ac45681c1066e25ca061c8ad030e1f9a038c0af0152124c1b7848f0912120426a87330162109c001836d0bda101c080884d024a030c494812704c622b40578489090213540e681c1025601c43058758825702bc244848109aa0eec0e8886a824f02bc2f5849306de123c244848109aa02c4481842706da)))) (q (q (ReplayFast.packedGroup 6 0x2e0202dc0e500460f4400b804d001e1f7c5f38077052a160c035404d81ca013402d8165027d016e2c280e5002e01e4190404d802e0f2a011c01700461b5c026854500b61374072806d17022dfc3b080770087010c5a78103013b107c51c406d802e008c36b804d0a8a016c26e80e500da160c584876100ee0a52036c01700461b5c026854500b613740728b830ec201dc035cb3d17ea2d4202dc05b0afe1614585405b97021604583404d80461b5c0728017001e15141e540238046030c036848b002a005c080860106be0d4c47e805b01ca15142af804c80b7137c26e80e5002e30a46308d1107d2173c05b404d809a0864582404d80d60f2a011c07900461fc407280c3009a064c1218545026a023c17f87330f32016c1458b208047040400a80e5002e01ac0118a1107a600240038667000a31fc04f80b100da027417782bc813f03941e9800b09c2013421d4095828e1b5a03cc01501ca0d9a03bc01501ca0d92039c125022210c4057406989c613740d88be080830f4452f83d5057a0a94107832d02e500ce00b810304a50056072810700660054092807f00822d0c0984041802a01fc0204015802a028408880710066041c072806902621af466781a1058501a605080418066041c07289eb16e20b6459b401580820052021c079169e2c8c16c89da8083336400b8107008600cc0728041021201161a88581012901060fa807309c6336400b81070086027c01980e500d20f940308d7f0b9604fc0228041044a1cca020c10701c5005608380e5019202e42eb8015199e066c08c4015820e010405e80c901d602e400e803301ca005c08483510b02039408380330bae0a9401882c5012a2efc06b8733002a01dc3f7401581ae1ccc21d82df0286005204acb49012a2cc2075c0c901d600cc08380e5029e05742eb8ccf0336069439940eb819200cc08380e51686057206bc7ef028a058a064c0c90e6602f40208033020e039400b813f008a04d406b89b1191a038e2c080ea81af03940198107026a0b1409f843108c60af40178153028a1fba064c0e5044901e603c8bf5056e275205ec0e5001e02e2020c0e5002e02bc020855501ca02bc1b581a706c200cc08380ff002e02e400e80c9026a22ac5f182890af2035c4eb80bc81af005c07f836106d603945f182890062069c08382f100c209b40b540c981720394057836f0352069c0d58033020e005c2eb85d1054a113401781b504e2032205ec0d7026a2f8c11940af816202e2019ccd301ca337c00b80bd1876137c03984dd0066041c057810f0b0a041c0728cd3002e02f466f8c3b09be01cc04e873301fe27844b68a31168a2b1c4b7818714b2112420f81010dae2db205ecc3b09be01cc26e8c7d17de337c1f48661024a052c21880b1034e0d641b5826513ad02be57f83c71396044415b88ff120209ec579812508ca0c5a04ec0e5044101e64f683f31675016e14c805a80a31dac2af404f8ac22882022c05115fd007e0a2855e801f003c00f87df18c2007c0e48721042a172c0158104803f1f7c00f82a519ee003c05d810b0b960f94667814c801f003c215401f801e175c2158297017602743b0400f8aaa007c0a080a1026601e4090800f008a175c1108561021d011667a81410aaa005c020807f0242010c0588079015e003c21d855f028a00c415283b5008a18a40ee801502a101161528145002e08bc02f8d3b021a1f641e78015809e1e4a007c1410aaa005c020812100f202bc00f80a10266157c0a280e30492063c3b080f502ba04d42eb85d1054a04bc05e817902d201dc007810d02b2038400a81df04de04dc1d682ab0cb219745f6830b199a2b5402289c2817b0a940a2801702a6081c05e81e30fa904862aa80170082050403c80af0abe041c047810300a631b40908085053d04860a08079011e155400b8041015e31b400f80a1026607f441c40af80fe00440908d79016101e600f8141014204cc06189030abe051400b8031032a041c047810319861ccc0cc8079032e175c11386190a46074a03cc07f0206041c23580af091a08fc03c41998282065404787331986041c00f80a10266030c4818555002e01042af8145006206640cb818f015e1a2a0ccc0290142175c2e882270faa06b40aa419785fe0c9402d8299168a160c5a44195803e0504050813300fe155400b80410abe051467a804301620b140ca843b0332065c22284fd0269065e0cc8a5f026a172c0cb4199859209a20cbc03102ba04d42eb819b0e660614366805a832b007c0a080a10266155400b8041031e11bc3b085cb026904ce2aa80170082157c0a287df18c20f941f48043031e001c03084650586066c0cb833b026505ae399820301d5050600b87df061a05020b3c1670f3105060b58141042905ae14d8c308283157c27e85cb0bae17442ac81410a920f540858b15044e086c56b8b25004a2d6c5ac8ae30a4206ea082c1050f39003606f8661003e10c4092811112ba125c00683d514be001c0ca40df80d60f4401183d309ba037c14b416785162c92082c299168103be00b84030c8a045204ec12b0cc207a204ac3f313c900de01b8089812a023c21540378256023c01b870a80fb1c2c1748792808f00c42ef4037812a008c0478089006e07c4023822b044e08b410d8ad700fa0a2c077816704ce235433c816b013a) (ReplayFast.packedGroup 6 0x1403c81170032001c0218733005204ac05d80db01ae2fcc1284029802e001403c8115052e31ac26e84e30ab2165200cc0070126006400289ba803300d402c802b002e00140338117022a026c0148007052e02ec02e8719027a006202cc067005200d400b8005022e001c14b80bb01b62f4428381d4806b00ac02180050e6603042eb81848057019c0148017000a045408b81f7018200ac09582a50e320242015c0050392030400b8115022e01640fb80071b061c6403482a48053001400b80290545008e0028017022a0b3408b4015802a083200fc023000a022400f807903cd008e00f8089000a00d40158023162900ae003808700f6010c0028c11024a076412f802a806b00d40424023800a008c52a401f800e001400f8093052d021600289dc806b001401a8067003e0a5a01ac0430e660214002808f031a00d4534408f800a0214539803580ce001400b8115022e07dc01a4085810a02260218732810b00140c08abe80f3024c0034077806610040604075951201d40bf8183148901d60bd8ab0804f0114399400b8016009c0fd40738aca096409380730ace1c340e0875080e7159c39a406d82be17c43b280ab0e8901ae2af80c70fde09dc4fa40438686010a034c5d303f1016e0e48808808b0b740448044809b001c21582dc808b0d040cd819d00860b7408e842a8087005c074800680070d6c001404180e22af2006c0bb001a0a5a01fc07515bd00ae00a802a8053151c014403b868e17c201bc76b018a04ea01ac035149206345204035830e062c556403381820026002842a800f001400480df022202cc08080070e4200b41ea8029002e0ad2014c0090812001a00ac4311435001e00480050536081400a8007192a0a5a00ac11119bd00260028017002a03040e480090216045410280ef024a172c2eb846d03ee0a92004c0050182002407d800f0ab500260028009145900560028215000e04440028166801300a4002801715ee2c9400a8009044e2b5c0198b4104022d5400780c0806700a432480148053001400a821518c2001400b8af716a614bc01f402383122afa00ac0cd0029007e0028236801300143dc8008802b00141a74009800a042c10a821b15c5001e00280170166049401d40058046044400a80e5002e001408180070c9201dc0db81cb03d6167c67e803709ba1f7c09284310b1a1fe4105806907aa01340d98a0d167210645be4007800a001c204801719860f2c00380e5000a00b41ea80950045001e00280e5002e001c007808f0e6600240e183cb00b60bfa004c007000a008c088801f001214940a385d10a8a2efc2bc844d1796091421a80a4803f086c00240098046001400380090bae023c3998103002e0a340a385d108a618840f6400980fe10c43fb834a800f005c003806d000e008c0a58005003e0024047822d006607cc0f787330c4201ac13a4009802e03940038009000a040c0148bf5052a160c59e4029813a2e02004cb4f16a2160c57a4007800e008c00281650fbe051c5504007800e00142aa8015002e0212003c555002a013450784191675001600a80e5002e04340148005000e0424098800f0089001e011801501ca005c03b81cb02c2138c3ad8072800b00a400b80050a02141c1e540058052005c01180e514be0f5400480051af207d455185d10795001600a801701ca0f54003800514be008c03982a5057a00d41978176806b039452f8023002a005c1ea8007000a002c039816f057900a601180e5005200d42a28483054a0104665403580f2005400b810d01ca00d403c8015002e043407287f1026a03841ea402980f2039401480430fe2297c09a404380f200a400a8017021a039401ac28704662fbc09a402980f2005400b810d004603940e2854517ce051c0f9815d06a215e406980d501ae2f643994023802a039400b802307a200a4021826d011e0d0c24180790236043409880b7018608bc2bc80350499010e07280430052005400b80a1034e01c409d816d0426243c33380b10206086c0fd831f023e022c05740b1805201e400a821302760514072804300460f4400b810d016e02c419340b795b60a1c0cf857881430394014802317ce00540508155110e03dc63f80e50052008c5f383d1016e0394014802317ce0f443f78350816f1fbc0b240a1805201e4072804300460f4405082a50163175c09840a180520394021802317ce0f4400a801702ca021611382670fdd00a601487df00ee0394021802307a2005c0428109011e08b4050408580521f7c03b80e5001e008c1e88131011e010c072802900460f4400787df00ee04c41168085043600cc1138103002a007c0f9873300d609d45a480cb1636027c50f89fb15222a7c0d18ab6813f062452e406b8e66080c5674029808601ac04f804301ca008c1e880150162011404787330bae011405b80291592160456540b79636160458c4029831202dc2c082750052297205bc18306662a0c014c029023607ec06540b18086039401183d1002e04242eb808f01432bac399808f002e2a9c0c1818914e2291c0298029181604b4065409f802e01b658281af16ed01ae00a80170c923314086404380d6010c00b8079079501ae02180e500460f4400b81c304420c9417f873304320f2c02dc0d701ce07842bc40438fbe01dc072802307a22f9c007805b0086)) (q (ReplayFast.packedGroup 6 0x3b42e681ec801700040138071003a000c0598009001e1ccc003801f004215e420082f2800f0004002802700e202cc004800f001a004c20080530016005408d8621014e001c0fe87ef0abe006c0084015800a009c009800b001e003416d803d027600641aa8023002a1fbc008c2c105422aa2005c027000a014c007800b00e220e45f080108027004c00fc55f0fde2b22009c001004e004c0078071016600240d3838b06ee0b6c08d80a700be007c2a3823504ae231a010c1a70041007e000811b0172000c2eb85cd026a007c0c8833917f5007e000817112420bf417d86bf088a028a009c06100260b6c08d80a68027009c000806100e202cc00483f90172003c00180130ba6009400f8c11004604ea00fc0270002001400781a700e205d423180f1003d0096013800f065a30ba009c001004e00142af80610c2601c4059800907fe003c399801d034e000c38f85dd023630441f08463092e2fa40128013005700bc0544013804e001400780130c7e091c2ce801e805300a43d18211003900a60068793004e17fc4074027800a1c2a010cbaf004100962a78572804700140df401f80e21b4200dc48f03c900660388050802b0cb4041400b868a002a001c0031151003e02280dc801b0cfc0008031029200c445e800d000a03e2006c0010032011c0068031001e0744022800505de1fb442a8579146a0b2c05a80ad13e10036013800d000200140188019008e17840268027001e07440228155110e18f417183c11812015411a82b9011a1a2c47c8001000a047401881d1008a00543ce801b13e201b4544401b8002001401881d10e16033c035401580ee005200cc5470099003e0078001000a00c40e88917018d003e0188917000200c40e8855f001e1fbc504400f800a09da006c03100e90006000800d0062003c5bc400d800a00340008045020206cc1cf807300360064000401b800a000400680450202006c0d9827d00e5006e0928001004e006c0228171001a003c19f81ce80370014000800d05ba00c40078125004e0114194812302b601cc0e78113013e00ac0688a4c801f0014385800101160e7c0078019860e07fa007c00d0002009c0e0874e801b000400d82dc800300140008101024a00e400687510e8e1bb42ff82e9101d0036002870b0f260aa40e38379171e04043d14001824a11ec24280190002007c011800d001e0184316829118220fb42f1845109ba138c1fc85d30ab20902007c0190002008c0128733001e01fc0148ace804b049423d848500de11342e980768047007c000801900c61ccc092847b090a0094648806f080214cc2278621061204940114025803e000400c8733024a036401285e100fe079a012c0bf089602ec03f882e803f000400c8733024a11ec24285290c922d0c1fd83ed089a01842ea82808003006400f8001004a007c000802d00321ccc09280330e3e0b1c44383ed17a614fc2ee40338672007a016c0190e66049407981390c5a009419c8280804b0494648864900de1004299867c8003007c00c80630e66049400080f302720b8431682811922192403784010a660c24011c01714fd0006002801f0032018c399812504b200042b0817100c218b430989b11242032c02583ed0e3e0d4c271853f0802207407e821f10d20a8a000c00102fa0b840d2400185a2018c0928c910c9201bc20085330e1e030456685130ba62b1c60f8aaf05c62b5c27988250d6e1ad45f6857b03b60004012803e803f001400c8733024a008c00f825902aa00b40be8c1f192210042e980c0805b008c00c812500c200b200fc73308f600cc3b581b9006a007c0be4035800a00cc01e835706a611ec0dc876b004600640318125192219241bd84011962030414982c1101500ce0118019024a1afc016c3ed09ca13742d340238032049401186bf18220fb45e983e70a7e17742ec807f001d008e00c8733024a008c0be8c910c9201bc2008533001e1772011c019024a05c4309843d1361006600c8023157d00ae0028125090a082438f8407009d008e00c801a803f001409281be803701fc5674019800a1ccc09282590032007c03f8023005605c400d832d0a8e1f942f0401b88f61dac02887ef00362982015c023003e01fc3998029951206044f54023800a1ccc12c801f00fe008c092879d020200a41bb8cb11512060c01d8a37163a2d3410b8323083e012410e40298fde157c5bb4023800a049423d85610c4231b4008c011006d007e092879d0182007c2e682b1065a05c200fc733162a06240c68183024a29544ee862114fd006600681250f3a006414c8b12803300140068733024a1e740c18019009e0d3200cc1250f3a0a6416b40178f3a057c3c4400f86861ccc007833f065a1e7455f8005007629fa007c12500b62d72006c0090182001400b800d00120a5c1a1800f0f3a0854016809700a61734158400f800a005c0068009052e0d0c10a802d012e014c1ae81d6801b00142158017001a324400b81250686002400c801f0452088c02b81c9000a20d43378041018200143998835012e003c11d82a301321c4c0e0873e803f002400b800c803300240ab40178bae00ca003c08d0102004a002c0430e6600140de81f3000e006400280d7003e04a45aa400780f2010c00280070e6603042eb8023055e010c399807900460dc2003c1f3002e) (q (ReplayFast.packedGroup 2 0x14013800f0e66001c03880b3001210040be80030172173400883e3101210e4053855f06720194499802a8023005c535400b800200a400380710172002c2e68d4701da1e72005c0270052000c0078733001a1e4c3c48313155d000e0008027000e003c399807101720074001801f004215e40058c550f3a) (ReplayFast.packedGroup 1 0x2009c0068005001e000a002c027001a1ccc0e687928007001403e4001804e00040148071001e02cc0048733000e002c20081a50002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20270 : (runProg 6 (evenMask 217) (s20270,get4 s20270 0) p20270).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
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
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [12, 60] 0 1 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [12, 60] 1 0 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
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
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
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
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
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
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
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
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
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
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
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
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h15 h39 h44 h56 h62 h64 h79 h80 h84 h102 h103 h108 h120 h124 h126
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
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
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u17 := (R (R (R (R Z4245 u15 15) u62 62) u79 79) u126 126)
  have u81 := (R (R (R (R Z4246 u15 15) u62 62) u79 79) u126 126)
  have u33 := (R (R (R (R Z4247 u15 15) u62 62) u79 79) u126 126)
  have u97 := (R (R (R (R Z4248 u15 15) u62 62) u79 79) u126 126)
  have u38 := (R (R (R (R (R Z5283 u15 15) u62 62) u79 79) u102 102) u126 126)
  have u37 := (R u45 (R u39 (R u38 Z1873 38) 39) 45)
  have u40 := (R u56 (R u39 (R u38 Z2033 38) 39) 56)
  have good : Claims4 f s20270 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z6060,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z972 84),(R (R Z6975 u44 44) u108 108),(R u84 Z972 84),(R u84 Z972 84)⟩,Z1851,Z3261⟩,⟨⟨(R u84 Z177 84),Z6258,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1180,(R (R Z7377 u44 44) u108 108),Z1180,Z1180⟩,(R u109 Z2316 109),Z3644⟩,⟨⟨Z385,(R (R Z6468 u44 44) u108 108),Z385,Z385⟩,⟨Z1406,(R (R Z7668 u44 44) u108 108),Z1406,Z1406⟩,(R u113 Z2551 113),(R (R Z4773 u15 15) u79 79)⟩,⟨⟨Z570,(R (R (R Z6650 u44 44) u64 64) u108 108),Z570,Z570⟩,⟨(R u93 Z1527 93),(R Z7839 u64 64),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u56 Z2844 56),(R (R (R (R Z5245 u15 15) u62 62) u79 79) u126 126)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z6094,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z1028 84),(R Z7076 u80 80),(R u84 Z1028 84),(R u84 Z1028 84)⟩,(R (R u39 (R Z1998 u37 37) 39) u40 40),Z3351⟩,⟨⟨(R u65 Z233 65),(R Z6308 u80 80),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u56 Z1211 56),(R Z7424 u80 80),(R u56 Z1211 56),(R u56 Z1211 56)⟩,(R u45 (R u38 Z2334 38) 45),Z3738⟩,⟨⟨(R u65 Z447 65),Z6518,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1442,(R (R Z7734 u44 44) u108 108),Z1442,Z1442⟩,(R u49 Z2590 49),Z4831⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z6726,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,(R u93 Z1583 93),(R u124 Z2986 124),(R (R (R (R Z5305 u15 15) u62 62) u79 79) u126 126)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z6138 u40 40),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u93 Z1077 93),(R (R Z7194 u40 40) u80 80),(R u93 Z1077 93),(R u93 Z1077 93)⟩,Z2156,Z3498⟩,⟨⟨Z290,(R (R Z6374 u44 44) u108 108),Z290,Z290⟩,⟨(R Z1251 u120 120),(R (R Z7462 u40 40) u80 80),(R Z1251 u120 120),(R Z1251 u120 120)⟩,Z2435,Z3826⟩,⟨⟨Z497,Z6562,Z497,Z497⟩,⟨(R u124 Z1458 124),(R (R (R Z7769 u40 40) u44 44) u108 108),(R u124 Z1458 124),(R u124 Z1458 124)⟩,(R u124 (R u84 Z2663 84) 124),(R (R Z5059 u15 15) u79 79)⟩,⟨⟨Z788,(R (R Z6792 u64 64) u80 80),Z788,Z788⟩,(R Z1656 u80 80),Z3044,Z5671⟩⟩,⟨⟨⟨(R u65 Z129 65),Z6194,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1140,(R Z7286 u64 64),Z1140,Z1140⟩,Z2229,Z3581⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z6426,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨Z1349,(R Z7596 u64 64),Z1349,Z1349⟩,(R u113 Z2508 113),Z3886⟩,⟨⟨Z536,(R Z6606 u40 40),Z536,Z536⟩,⟨(R u93 Z1491 93),(R Z7804 u40 40),(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R (R Z2785 u102 102) u126 126),(R (R Z5208 u15 15) u79 79)⟩,⟨⟨(R u84 Z922 84),(R (R Z6863 u44 44) u108 108),(R u84 Z922 84),(R u84 Z922 84)⟩,Z1799,(R u124 (R Z3104 u108 108) 124),Z5984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z6068,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z1016 84),(R (R Z7017 u44 44) u108 108),(R u84 Z1016 84),(R u84 Z1016 84)⟩,Z1860,Z3300⟩,⟨⟨(R u84 Z181 84),(R (R Z6268 u44 44) u108 108),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1195,(R (R (R Z7382 u44 44) u64 64) u108 108),Z1195,Z1195⟩,(R u109 Z2320 109),Z3675⟩,⟨⟨Z395,Z6478,Z395,Z395⟩,⟨Z1410,(R Z7681 u64 64),Z1410,Z1410⟩,(R u113 Z2555 113),(R (R Z4779 u15 15) u79 79)⟩,⟨⟨Z577,Z6660,Z577,Z577⟩,(R u93 Z1532 93),(R (R u56 (R Z2865 u40 40) 56) u64 64),(R (R (R (R Z5256 u15 15) u62 62) u79 79) u126 126)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z6106,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z1032 84),(R Z7129 u40 40),(R u84 Z1032 84),(R u84 Z1032 84)⟩,(R (R (R Z2077 u102 102) u103 103) u120 120),Z3382⟩,⟨⟨(R u38 Z256 38),(R (R Z6320 u40 40) u80 80),(R u38 Z256 38),(R u38 Z256 38)⟩,⟨(R u56 Z1221 56),(R Z7429 u80 80),(R u56 Z1221 56),(R u56 Z1221 56)⟩,(R u109 Z2359 109),Z3761⟩,⟨⟨Z460,Z6534,Z460,Z460⟩,⟨(R u124 Z1446 124),(R Z7743 u40 40),(R u124 Z1446 124),(R u124 Z1446 124)⟩,(R u113 Z2604 113),(R (R Z4904 u15 15) u79 79)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z6757 u44 44) u108 108),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,(R Z1604 u79 79),Z3018,Z5432⟩⟩,⟨⟨⟨(R u1 Z101 1),Z6148,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1095,(R Z7240 u40 40),Z1095,Z1095⟩,Z2180,Z3506⟩,⟨⟨(R Z298 u102 102),Z6386,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u93 Z1287 93),(R (R (R Z7469 u44 44) u80 80) u108 108),(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R (R (R Z2460 u40 40) u44 44) u64 64),Z3850⟩,⟨⟨Z501,(R (R Z6574 u44 44) u108 108),Z501,Z501⟩,⟨(R u29 Z1472 29),(R (R Z7778 u44 44) u108 108),(R u29 Z1472 29),(R u29 Z1472 29)⟩,Z2681,(R (R Z5066 u15 15) u79 79)⟩,⟨⟨Z792,(R Z6817 u64 64),Z792,Z792⟩,(R u38 Z1723 38),(R u124 Z3082 124),Z5886⟩⟩,⟨⟨⟨Z146,(R (R Z6206 u44 44) u108 108),Z146,Z146⟩,⟨Z1145,(R (R Z7299 u40 40) u80 80),Z1145,Z1145⟩,(R Z2236 u108 108),Z3589⟩,⟨⟨Z356,Z6436,Z356,Z356⟩,⟨Z1356,(R (R (R Z7617 u44 44) u64 64) u108 108),Z1356,Z1356⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z4741⟩,⟨⟨Z547,(R Z6620 u40 40),Z547,Z547⟩,⟨(R u93 Z1495 93),(R (R Z7814 u40 40) u64 64),(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u56 Z2796 56),(R (R Z5215 u15 15) u79 79)⟩,⟨⟨Z926,(R (R Z6867 u44 44) u108 108),Z926,Z926⟩,(R (R Z1814 u97 97) u103 103),(R u45 (R u29 Z3125 29) 45),Z6008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z6078,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z1020 84),(R Z7053 u80 80),(R u84 Z1020 84),(R u84 Z1020 84)⟩,(R Z1869 u108 108),Z3318⟩,⟨⟨Z185,Z6280,Z185,Z185⟩,⟨Z1199,(R Z7407 u80 80),Z1199,Z1199⟩,(R u109 Z2324 109),Z3684⟩,⟨⟨Z402,Z6496,Z402,Z402⟩,⟨Z1416,(R Z7697 u40 40),Z1416,Z1416⟩,Z2574,Z4802⟩,⟨⟨Z594,Z6668,Z594,Z594⟩,(R u29 Z1554 29),(R u113 Z2928 113),(R (R Z5263 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6120,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1037 84),(R (R Z7152 u44 44) u108 108),(R u84 Z1037 84),(R u84 Z1037 84)⟩,(R u109 Z2110 109),Z3455⟩,⟨⟨(R u38 Z267 38),(R Z6336 u80 80),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1230,(R (R Z7443 u64 64) u80 80),Z1230,Z1230⟩,(R u45 (R u39 Z2384 39) 45),Z3765⟩,⟨⟨Z478,(R (R Z6544 u44 44) u108 108),Z478,Z478⟩,⟨(R u84 Z1450 84),(R (R Z7750 u44 44) u108 108),(R u84 Z1450 84),(R u84 Z1450 84)⟩,(R u113 Z2614 113),(R (R Z4932 u15 15) u79 79)⟩,⟨⟨Z695,Z6770,Z695,Z695⟩,(R Z1628 u64 64),(R u124 Z3029 124),(R (R Z5462 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z6164,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1114,(R Z7249 u40 40),Z1114,Z1114⟩,(R Z2185 u108 108),Z3534⟩,⟨⟨(R Z321 u15 15),Z6410,(R Z321 u15 15),(R Z321 u15 15)⟩,⟨Z1307,(R (R Z7505 u44 44) u108 108),Z1307,Z1307⟩,(R Z2482 u108 108),Z3866⟩,⟨⟨Z506,Z6586,Z506,Z506⟩,⟨(R u29 Z1483 29),(R Z7793 u64 64),(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R u113 Z2726 113),(R (R Z5072 u15 15) u79 79)⟩,⟨⟨Z796,(R Z6840 u40 40),Z796,Z796⟩,(R (R Z1759 u97 97) u102 102),(R u124 Z3089 124),Z5938⟩⟩,⟨⟨⟨(R Z165 u20 20),Z6218,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1149,(R (R Z7336 u44 44) u108 108),Z1149,Z1149⟩,(R Z2240 u108 108),Z3614⟩,⟨⟨Z364,(R Z6446 u64 64),Z364,Z364⟩,⟨Z1360,(R Z7651 u64 64),Z1360,Z1360⟩,(R u49 Z2525 49),Z4755⟩,⟨⟨(R Z561 u79 79),(R (R Z6634 u44 44) u108 108),(R Z561 u79 79),(R Z561 u79 79)⟩,⟨(R u93 Z1499 93),(R (R (R Z7822 u44 44) u64 64) u108 108),(R u93 Z1499 93),(R u93 Z1499 93)⟩,Z2831,(R (R Z5222 u15 15) u79 79)⟩,⟨⟨(R (R Z957 u17 17) u20 20),(R (R Z6894 u44 44) u108 108),(R (R Z957 u17 17) u20 20),(R (R Z957 u17 17) u20 20)⟩,Z1821,(R Z3232 u64 64),Z6030⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z6086,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z1024 84),(R Z7072 u80 80),(R u84 Z1024 84),(R u84 Z1024 84)⟩,(R u38 Z1943 38),Z3328⟩,⟨⟨(R u1 Z195 1),(R Z6294 u80 80),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1204,(R (R Z7415 u40 40) u80 80),Z1204,Z1204⟩,Z2329,Z3719⟩,⟨⟨(R u1 Z408 1),(R Z6504 u40 40),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R Z1437 u20 20) u60 60),(R (R Z7713 u44 44) u108 108),(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,(R u49 Z2578 49),Z4820⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z6694,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,(R u29 Z1566 29),Z2942,(R (R (R (R Z5296 u15 15) u62 62) u79 79) u126 126)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z6130,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1041 84),(R Z7162 u64 64),(R u84 Z1041 84),(R u84 Z1041 84)⟩,(R u109 Z2122 109),Z3491⟩,⟨⟨Z281,Z6360,Z281,Z281⟩,⟨(R u84 Z1238 84),(R (R (R Z7454 u44 44) u80 80) u108 108),(R u84 Z1238 84),(R u84 Z1238 84)⟩,(R u45 (R u39 Z2396 39) 45),Z3797⟩,⟨⟨Z491,Z6554,Z491,Z491⟩,⟨(R u124 (R u84 Z1454 84) 124),Z7755,(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,Z2626,Z5002⟩,⟨⟨(R Z719 u80 80),(R Z6782 u80 80),(R Z719 u80 80),(R Z719 u80 80)⟩,(R Z1632 u64 64),(R u124 Z3034 124),Z5522⟩⟩,⟨⟨⟨(R u65 Z125 65),Z6184,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1134,(R (R Z7272 u44 44) u108 108),Z1134,Z1134⟩,Z2189,Z3546⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R Z6418 u40 40),(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,⟨Z1323,(R (R Z7547 u44 44) u108 108),Z1323,Z1323⟩,(R (R Z2487 u80 80) u108 108),Z3881⟩,⟨⟨Z510,Z6596,Z510,Z510⟩,⟨(R u93 Z1487 93),(R (R (R Z7800 u40 40) u44 44) u108 108),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R (R (R Z2781 u102 102) u120 120) u126 126),Z5116⟩,⟨⟨(R (R Z906 u17 17) u20 20),(R (R Z6849 u44 44) u108 108),(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,(R (R Z1763 u97 97) u102 102),(R u124 (R Z3099 u108 108) 124),Z5968⟩⟩,⟨⟨⟨(R u84 Z173 84),Z6242,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1160,(R (R Z7355 u44 44) u108 108),Z1160,Z1160⟩,(R u45 (R Z2312 u37 37) 45),Z3620⟩,⟨⟨(R Z378 u40 40),Z6458,(R Z378 u40 40),(R Z378 u40 40)⟩,⟨Z1383,(R Z7661 u40 40),Z1383,Z1383⟩,(R u49 Z2531 49),(R (R Z4769 u15 15) u79 79)⟩,⟨⟨Z565,(R (R Z6642 u44 44) u108 108),Z565,Z565⟩,⟨(R u29 Z1503 29),(R (R (R Z7829 u44 44) u64 64) u108 108),(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R (R Z2837 u103 103) u120 120),(R (R (R (R Z5233 u15 15) u62 62) u79 79) u126 126)⟩,⟨⟨(R u84 Z967 84),(R Z6941 u80 80),(R u84 Z967 84),(R u84 Z967 84)⟩,Z1845,Z3242,Z6046⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z6062,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z979,(R Z6993 u40 40),Z979,Z979⟩,Z1854,Z3263⟩,⟨⟨Z178,Z6260,Z178,Z178⟩,⟨Z1181,(R (R Z7378 u44 44) u108 108),Z1181,Z1181⟩,(R u109 Z2317 109),Z3649⟩,⟨⟨Z386,Z6470,Z386,Z386⟩,⟨Z1407,(R (R Z7669 u44 44) u108 108),Z1407,Z1407⟩,(R u113 Z2552 113),(R (R Z4774 u15 15) u79 79)⟩,⟨⟨Z571,(R (R (R Z6652 u44 44) u64 64) u108 108),Z571,Z571⟩,⟨(R u93 Z1528 93),(R Z7845 u64 64),(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u56 Z2847 56),(R (R Z5246 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z6096,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z1029 84),(R Z7077 u80 80),(R u84 Z1029 84),(R u84 Z1029 84)⟩,(R (R u39 (R Z2001 u37 37) 39) u40 40),Z3352⟩,⟨⟨(R u65 Z239 65),(R Z6312 u80 80),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1215,(R Z7425 u80 80),Z1215,Z1215⟩,(R u45 Z2336 45),Z3756⟩,⟨⟨(R u65 Z452 65),Z6520,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u124 Z1443 124),(R Z7740 u64 64),(R u124 Z1443 124),(R u124 Z1443 124)⟩,(R u49 Z2591 49),(R (R Z4847 u62 62) u126 126)⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z6741 u44 44) u108 108),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,(R u93 Z1590 93),(R u124 Z2987 124),(R (R (R (R Z5312 u15 15) u62 62) u79 79) u126 126)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z6142 u44 44) u108 108),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1082 93),(R (R (R Z7195 u44 44) u80 80) u108 108),(R u93 Z1082 93),(R u93 Z1082 93)⟩,(R Z2159 u44 44),Z3500⟩,⟨⟨(R Z295 u102 102),(R (R Z6376 u44 44) u108 108),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u29 Z1255 29),(R (R Z7463 u40 40) u80 80),(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R (R (R Z2456 u40 40) u44 44) u64 64),Z3827⟩,⟨⟨Z498,Z6564,Z498,Z498⟩,⟨(R u124 (R u84 Z1459 84) 124),(R Z7770 u40 40),(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,(R u124 Z2668 124),(R (R Z5060 u15 15) u79 79)⟩,⟨⟨Z789,(R (R Z6799 u44 44) u108 108),Z789,Z789⟩,(R Z1657 u80 80),Z3051,(R (R Z5715 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z6196,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1142,(R Z7294 u80 80),Z1142,Z1142⟩,Z2230,Z3582⟩,⟨⟨Z353,Z6428,Z353,Z353⟩,⟨Z1353,(R (R (R Z7605 u40 40) u44 44) u108 108),Z1353,Z1353⟩,(R u113 Z2511 113),Z4733⟩,⟨⟨Z541,(R Z6614 u40 40),Z541,Z541⟩,⟨(R u93 Z1492 93),(R (R Z7807 u40 40) u64 64),(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R (R (R Z2786 u102 102) u120 120) u126 126),(R (R Z5209 u15 15) u79 79)⟩,⟨⟨(R u84 Z923 84),(R (R Z6864 u44 44) u108 108),(R u84 Z923 84),(R u84 Z923 84)⟩,Z1800,Z3105,Z5992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z6070 u40 40),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1017 84),(R (R (R Z7021 u44 44) u64 64) u108 108),(R u84 Z1017 84),(R u84 Z1017 84)⟩,(R Z1865 u108 108),(R u124 Z3309 124)⟩,⟨⟨Z182,Z6270,Z182,Z182⟩,⟨Z1196,(R Z7391 u64 64),Z1196,Z1196⟩,(R u109 Z2321 109),Z3677⟩,⟨⟨Z398,Z6480,Z398,Z398⟩,⟨Z1411,(R Z7684 u64 64),Z1411,Z1411⟩,(R u113 Z2556 113),(R (R (R (R Z4782 u15 15) u62 62) u79 79) u126 126)⟩,⟨⟨Z579,Z6662,Z579,Z579⟩,(R u93 Z1534 93),(R u49 Z2895 49),(R (R Z5257 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z6110 u80 80),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1034 84),(R Z7136 u64 64),(R u84 Z1034 84),(R u84 Z1034 84)⟩,(R (R (R Z2079 u102 102) u103 103) u120 120),Z3399⟩,⟨⟨Z261,(R (R (R Z6322 u44 44) u80 80) u108 108),Z261,Z261⟩,⟨(R Z1222 u20 20),(R Z7430 u80 80),(R Z1222 u20 20),(R Z1222 u20 20)⟩,(R u109 Z2362 109),Z3762⟩,⟨⟨Z471,Z6536,Z471,Z471⟩,⟨(R u84 Z1447 84),(R Z7744 u40 40),(R u84 Z1447 84),(R u84 Z1447 84)⟩,(R u113 Z2605 113),Z4910⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z6766,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,Z1606,(R Z3023 u60 60),Z5436⟩⟩,⟨⟨⟨(R u1 Z102 1),Z6152,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1107,(R (R Z7241 u44 44) u108 108),Z1107,Z1107⟩,Z2182,Z3527⟩,⟨⟨(R Z299 u102 102),Z6392,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨(R u93 Z1292 93),(R (R (R Z7470 u44 44) u80 80) u108 108),(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R (R (R Z2461 u40 40) u44 44) u64 64),Z3854⟩,⟨⟨Z502,(R (R Z6576 u44 44) u108 108),Z502,Z502⟩,⟨(R u29 Z1474 29),(R (R Z7779 u44 44) u108 108),(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u113 Z2708 113),(R (R Z5067 u15 15) u79 79)⟩,⟨⟨Z793,(R (R Z6822 u44 44) u108 108),Z793,Z793⟩,(R Z1736 u33 33),(R u124 Z3083 124),(R Z5894 u80 80)⟩⟩,⟨⟨⟨Z148,(R (R Z6208 u44 44) u108 108),Z148,Z148⟩,⟨Z1146,(R (R (R Z7300 u44 44) u80 80) u108 108),Z1146,Z1146⟩,(R Z2237 u108 108),Z3591⟩,⟨⟨Z358,Z6440,Z358,Z358⟩,⟨Z1357,(R (R Z7636 u44 44) u108 108),Z1357,Z1357⟩,Z2522,Z4744⟩,⟨⟨Z548,(R Z6624 u40 40),Z548,Z548⟩,⟨(R u93 Z1496 93),(R (R Z7818 u44 44) u108 108),(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u56 (R u39 Z2797 39) 56),(R (R Z5217 u15 15) u79 79)⟩,⟨⟨Z927,(R (R (R Z6868 u44 44) u64 64) u108 108),Z927,Z927⟩,(R Z1815 u97 97),(R u109 (R u93 Z3147 93) 109),Z6012⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z6080,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u84 Z1021 84),(R Z7068 u80 80),(R u84 Z1021 84),(R u84 Z1021 84)⟩,(R Z1870 u108 108),Z3320⟩,⟨⟨(R u84 Z186 84),Z6284,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1200,(R Z7411 u80 80),Z1200,Z1200⟩,(R u109 Z2325 109),Z3688⟩,⟨⟨(R Z403 u80 80),Z6498,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1419,(R (R Z7698 u44 44) u108 108),Z1419,Z1419⟩,Z2575,(R (R Z4811 u62 62) u126 126)⟩,⟨⟨Z599,Z6676,Z599,Z599⟩,(R u29 Z1555 29),(R u113 Z2933 113),(R (R (R (R Z5266 u15 15) u62 62) u79 79) u126 126)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6122,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1038 84),(R (R Z7153 u44 44) u108 108),(R u84 Z1038 84),(R u84 Z1038 84)⟩,(R u109 Z2115 109),Z3458⟩,⟨⟨Z268,(R (R Z6348 u64 64) u80 80),Z268,Z268⟩,⟨(R u84 Z1232 84),(R (R Z7445 u40 40) u80 80),(R u84 Z1232 84),(R u84 Z1232 84)⟩,(R u45 Z2385 45),Z3774⟩,⟨⟨Z486,Z6546,Z486,Z486⟩,⟨Z1451,(R (R Z7751 u44 44) u108 108),Z1451,Z1451⟩,(R u113 Z2615 113),(R (R (R (R Z4935 u15 15) u62 62) u79 79) u126 126)⟩,⟨⟨Z696,(R (R Z6772 u44 44) u108 108),Z696,Z696⟩,(R Z1629 u64 64),(R u124 Z3031 124),(R (R Z5497 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z6176 u80 80),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1119,(R Z7257 u40 40),Z1119,Z1119⟩,(R Z2186 u108 108),Z3536⟩,⟨⟨Z329,Z6412,Z329,Z329⟩,⟨Z1319,(R Z7530 u64 64),Z1319,Z1319⟩,(R (R Z2483 u80 80) u108 108),Z3868⟩,⟨⟨Z507,Z6588,Z507,Z507⟩,⟨(R u93 Z1484 93),(R (R (R Z7797 u40 40) u44 44) u108 108),(R u93 Z1484 93),(R u93 Z1484 93)⟩,Z2731,Z5089⟩,⟨⟨Z797,(R (R Z6841 u44 44) u108 108),Z797,Z797⟩,(R (R Z1760 u97 97) u102 102),(R u124 Z3091 124),Z5939⟩⟩,⟨⟨⟨(R Z166 u20 20),Z6220,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1154,(R Z7345 u40 40),Z1154,Z1154⟩,(R u45 Z2297 45),Z3615⟩,⟨⟨Z365,Z6452,Z365,Z365⟩,⟨Z1368,(R (R Z7653 u44 44) u108 108),Z1368,Z1368⟩,(R u49 Z2526 49),Z4757⟩,⟨⟨Z562,(R (R Z6636 u44 44) u108 108),Z562,Z562⟩,⟨Z1500,(R (R Z7823 u44 44) u108 108),Z1500,Z1500⟩,(R (R Z2834 u103 103) u120 120),(R (R Z5223 u15 15) u79 79)⟩,⟨⟨(R (R Z958 u17 17) u20 20),Z6896,(R (R Z958 u17 17) u20 20),(R (R Z958 u17 17) u20 20)⟩,Z1822,(R Z3234 u64 64),Z6034⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z6088,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1025 84),(R Z7073 u80 80),(R u84 Z1025 84),(R u84 Z1025 84)⟩,(R (R u38 (R Z1948 u37 37) 38) u40 40),Z3333⟩,⟨⟨(R u65 Z221 65),(R Z6300 u80 80),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u56 Z1205 56),(R (R (R Z7416 u44 44) u80 80) u108 108),(R u56 Z1205 56),(R u56 Z1205 56)⟩,(R u45 Z2330 45),Z3733⟩,⟨⟨(R u65 Z434 65),(R (R Z6506 u44 44) u108 108),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1438 u20 20) u60 60),(R (R Z7714 u44 44) u108 108),(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,(R u49 Z2579 49),(R (R Z4824 u62 62) u126 126)⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z6696,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,(R u29 Z1568 29),Z2946,(R (R Z5297 u15 15) u79 79)⟩⟩,⟨⟨⟨Z87,Z6132,Z87,Z87⟩,⟨(R u29 Z1044 29),Z7177,(R u29 Z1044 29),(R u29 Z1044 29)⟩,(R Z2133 u97 97),Z3493⟩,⟨⟨Z284,Z6362,Z284,Z284⟩,⟨(R u84 Z1239 84),(R Z7455 u80 80),(R u84 Z1239 84),(R u84 Z1239 84)⟩,(R u109 Z2409 109),Z3799⟩,⟨⟨Z492,Z6556,Z492,Z492⟩,⟨(R u124 Z1455 124),(R Z7758 u64 64),(R u124 Z1455 124),(R u124 Z1455 124)⟩,Z2628,Z5005⟩,⟨⟨(R Z720 u80 80),(R (R Z6785 u40 40) u80 80),(R Z720 u80 80),(R Z720 u80 80)⟩,Z1650,(R u124 Z3035 124),Z5531⟩⟩,⟨⟨⟨(R u65 Z126 65),Z6186,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1137,(R (R Z7273 u44 44) u108 108),Z1137,Z1137⟩,Z2203,Z3547⟩,⟨⟨(R Z349 u103 103),(R Z6420 u40 40),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1327,(R (R Z7550 u44 44) u108 108),Z1327,Z1327⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3883⟩,⟨⟨Z511,(R Z6600 u64 64),Z511,Z511⟩,⟨(R u93 Z1488 93),(R (R (R Z7801 u40 40) u44 44) u108 108),(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R (R Z2782 u120 120) u126 126),Z5138⟩,⟨⟨(R (R Z907 u17 17) u20 20),(R Z6855 u64 64),(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,Z1765,(R u124 (R Z3101 u108 108) 124),(R Z5970 u80 80)⟩⟩,⟨⟨⟨Z174,Z6244,Z174,Z174⟩,⟨Z1165,Z7357,Z1165,Z1165⟩,(R u109 Z2313 109),Z3633⟩,⟨⟨Z380,Z6460,Z380,Z380⟩,⟨Z1389,(R Z7662 u40 40),Z1389,Z1389⟩,(R u49 Z2532 49),(R (R Z4770 u15 15) u79 79)⟩,⟨⟨Z566,(R (R Z6644 u44 44) u108 108),Z566,Z566⟩,⟨(R u29 Z1505 29),(R (R (R Z7831 u44 44) u64 64) u108 108),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R (R Z2838 u103 103) u120 120),(R (R Z5234 u15 15) u79 79)⟩,⟨⟨(R u84 Z968 84),(R Z6942 u80 80),(R u84 Z968 84),(R u84 Z968 84)⟩,Z1847,Z3245,Z6050⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z6064,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z980,(R (R (R Z7009 u40 40) u44 44) u108 108),Z980,Z980⟩,Z1856,(R u124 Z3296 124)⟩,⟨⟨(R u84 Z179 84),(R Z6262 u40 40),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1184,(R (R Z7379 u44 44) u108 108),Z1184,Z1184⟩,(R u109 Z2318 109),Z3671⟩,⟨⟨Z389,Z6472,Z389,Z389⟩,⟨Z1408,(R (R (R Z7672 u44 44) u64 64) u108 108),Z1408,Z1408⟩,(R u113 Z2553 113),(R (R Z4777 u15 15) u79 79)⟩,⟨⟨Z573,Z6656,Z573,Z573⟩,(R u93 Z1529 93),(R u56 Z2853 56),(R (R Z5247 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z6098 u64 64),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z1030 84),(R Z7078 u80 80),(R u84 Z1030 84),(R u84 Z1030 84)⟩,(R (R u39 Z2002 39) u40 40),Z3357⟩,⟨⟨Z244,(R Z6314 u80 80),Z244,Z244⟩,⟨(R u56 Z1216 56),(R (R Z7426 u40 40) u80 80),(R u56 Z1216 56),(R u56 Z1216 56)⟩,(R u45 (R u38 Z2338 38) 45),Z3758⟩,⟨⟨Z455,Z6524,Z455,Z455⟩,⟨(R u84 Z1444 84),(R (R (R Z7741 u40 40) u44 44) u108 108),(R u84 Z1444 84),(R u84 Z1444 84)⟩,(R u113 Z2602 113),Z4849⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z6743,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,(R u93 Z1592 93),(R u124 Z2988 124),Z5420⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z6144 u44 44) u108 108),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1083 93),(R (R Z7201 u64 64) u80 80),(R u93 Z1083 93),(R u93 Z1083 93)⟩,Z2171,Z3503⟩,⟨⟨(R Z296 u102 102),Z6378,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u93 Z1281 93),(R (R (R Z7467 u40 40) u64 64) u80 80),(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R (R Z2458 u44 44) u64 64),Z3829⟩,⟨⟨Z499,(R Z6568 u64 64),Z499,Z499⟩,⟨(R u29 Z1468 29),(R (R Z7776 u44 44) u108 108),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u124 (R u84 Z2669 84) 124),(R (R Z5061 u15 15) u79 79)⟩,⟨⟨Z790,(R Z6805 u64 64),Z790,Z790⟩,(R Z1658 u80 80),(R u124 Z3079 124),Z5716⟩⟩,⟨⟨⟨Z139,Z6198,Z139,Z139⟩,⟨Z1143,(R Z7295 u80 80),Z1143,Z1143⟩,Z2232,Z3583⟩,⟨⟨Z354,Z6432,Z354,Z354⟩,⟨Z1354,(R (R Z7612 u44 44) u108 108),Z1354,Z1354⟩,(R u113 Z2512 113),(R (R Z4734 u15 15) u79 79)⟩,⟨⟨Z542,(R Z6616 u40 40),Z542,Z542⟩,⟨(R u93 Z1493 93),(R Z7808 u40 40),(R u93 Z1493 93),(R u93 Z1493 93)⟩,Z2787,(R (R Z5210 u15 15) u79 79)⟩,⟨⟨(R u84 Z924 84),(R (R Z6865 u44 44) u108 108),(R u84 Z924 84),(R u84 Z924 84)⟩,(R (R Z1812 u97 97) u103 103),(R u45 (R u29 Z3121 29) 45),(R (R Z6002 u44 44) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z6074 u44 44) u108 108),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z1018 84),Z7023,(R u84 Z1018 84),(R u84 Z1018 84)⟩,(R Z1866 u108 108),(R (R Z3314 u120 120) u126 126)⟩,⟨⟨(R u84 Z183 84),Z6272,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1197,(R Z7402 u80 80),Z1197,Z1197⟩,(R u109 Z2322 109),Z3679⟩,⟨⟨(R Z400 u80 80),Z6484,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1413,(R Z7689 u40 40),Z1413,Z1413⟩,(R u113 Z2557 113),(R (R Z4783 u15 15) u79 79)⟩,⟨⟨Z582,Z6664,Z582,Z582⟩,(R Z1552 u126 126),(R u113 Z2921 113),(R (R Z5261 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z6114,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1035 84),(R (R (R Z7145 u40 40) u44 44) u108 108),(R u84 Z1035 84),(R u84 Z1035 84)⟩,(R (R (R Z2080 u102 102) u103 103) u120 120),Z3427⟩,⟨⟨(R u38 Z262 38),(R (R (R Z6324 u44 44) u80 80) u108 108),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨(R u84 Z1228 84),(R (R Z7436 u40 40) u80 80),(R u84 Z1228 84),(R u84 Z1228 84)⟩,(R (R Z2381 u102 102) u126 126),Z3763⟩,⟨⟨Z472,(R Z6538 u40 40),Z472,Z472⟩,⟨(R u124 (R u84 Z1448 84) 124),(R (R Z7748 u44 44) u108 108),(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,(R u113 Z2612 113),Z4911⟩,⟨⟨Z671,Z6767,Z671,Z671⟩,Z1623,(R u124 Z3026 124),(R (R Z5441 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z6154,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1108,Z7244,Z1108,Z1108⟩,(R Z2183 u108 108),Z3531⟩,⟨⟨Z300,(R Z6398 u64 64),Z300,Z300⟩,⟨(R u93 Z1293 93),(R (R (R Z7472 u44 44) u80 80) u108 108),(R u93 Z1293 93),(R u93 Z1293 93)⟩,Z2469,Z3857⟩,⟨⟨Z503,Z6578,Z503,Z503⟩,⟨(R u29 Z1475 29),(R (R (R Z7781 u44 44) u64 64) u108 108),(R u29 Z1475 29),(R u29 Z1475 29)⟩,(R u113 Z2713 113),(R (R Z5068 u15 15) u79 79)⟩,⟨⟨Z794,(R Z6828 u64 64),Z794,Z794⟩,Z1752,(R u124 Z3085 124),Z5907⟩⟩,⟨⟨⟨(R Z162 u20 20),Z6210,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1147,(R (R Z7313 u44 44) u108 108),Z1147,Z1147⟩,(R Z2238 u108 108),Z3596⟩,⟨⟨Z359,Z6442,Z359,Z359⟩,⟨Z1358,(R Z7644 u40 40),Z1358,Z1358⟩,(R u49 Z2523 49),(R (R Z4751 u15 15) u79 79)⟩,⟨⟨(R Z559 u79 79),(R (R Z6630 u44 44) u108 108),(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R u93 Z1497 93),(R (R Z7819 u44 44) u108 108),(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u39 Z2807 39),(R (R (R (R Z5220 u15 15) u62 62) u79 79) u126 126)⟩,⟨⟨(R Z934 u81 81),(R Z6873 u64 64),(R Z934 u81 81),(R Z934 u81 81)⟩,(R (R Z1817 u97 97) u103 103),(R u109 (R u93 Z3150 93) 109),Z6016⟩⟩⟩,⟨⟨⟨⟨Z35,Z6082,Z35,Z35⟩,⟨(R u84 Z1022 84),(R Z7069 u80 80),(R u84 Z1022 84),(R u84 Z1022 84)⟩,(R u109 Z1917 109),Z3324⟩,⟨⟨(R u84 Z187 84),Z6288,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1201,(R Z7413 u80 80),Z1201,Z1201⟩,(R u109 Z2326 109),Z3708⟩,⟨⟨(R Z404 u80 80),Z6500,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1425,(R (R (R Z7705 u40 40) u44 44) u108 108),Z1425,Z1425⟩,(R u49 Z2576 49),Z4814⟩,⟨⟨Z605,Z6680,Z605,Z605⟩,(R u29 Z1557 29),(R u113 Z2934 113),(R (R Z5267 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z6126,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1039 84),(R (R Z7154 u44 44) u108 108),(R u84 Z1039 84),(R u84 Z1039 84)⟩,(R u109 Z2116 109),Z3488⟩,⟨⟨Z275,Z6350,Z275,Z275⟩,⟨(R u84 Z1233 84),(R (R (R Z7446 u44 44) u80 80) u108 108),(R u84 Z1233 84),(R u84 Z1233 84)⟩,(R u45 (R u39 Z2393 39) 45),Z3793⟩,⟨⟨Z488,Z6548,Z488,Z488⟩,⟨(R u124 Z1452 124),(R (R Z7752 u44 44) u108 108),(R u124 Z1452 124),(R u124 Z1452 124)⟩,(R u113 Z2616 113),(R (R Z4936 u15 15) u79 79)⟩,⟨⟨Z715,Z6773,Z715,Z715⟩,(R Z1630 u64 64),(R u124 Z3032 124),(R (R Z5508 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z6178,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1128,(R (R (R Z7265 u40 40) u44 44) u108 108),Z1128,Z1128⟩,Z2187,Z3540⟩,⟨⟨Z332,Z6414,Z332,Z332⟩,⟨Z1321,(R (R Z7532 u44 44) u108 108),Z1321,Z1321⟩,(R (R Z2484 u80 80) u108 108),Z3875⟩,⟨⟨Z508,Z6592,Z508,Z508⟩,⟨(R u93 Z1485 93),(R (R (R Z7798 u40 40) u44 44) u108 108),(R u93 Z1485 93),(R u93 Z1485 93)⟩,Z2734,(R (R Z5100 u62 62) u126 126)⟩,⟨⟨Z883,(R Z6847 u64 64),Z883,Z883⟩,(R (R Z1761 u97 97) u102 102),(R u124 Z3093 124),Z5942⟩⟩,⟨⟨⟨(R Z167 u20 20),Z6224,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1155,(R (R Z7346 u44 44) u108 108),Z1155,Z1155⟩,(R u45 Z2304 45),Z3618⟩,⟨⟨Z367,Z6454,Z367,Z367⟩,⟨Z1369,(R Z7659 u64 64),Z1369,Z1369⟩,(R u49 Z2529 49),Z4758⟩,⟨⟨(R Z563 u79 79),(R (R Z6638 u44 44) u108 108),(R Z563 u79 79),(R Z563 u79 79)⟩,⟨(R u29 Z1501 29),(R (R Z7825 u44 44) u108 108),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R Z2835 u120 120),(R (R Z5224 u15 15) u79 79)⟩,⟨⟨(R (R Z959 u17 17) u20 20),Z6927,(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,Z1828,(R Z3235 u64 64),Z6038⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z6090,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1026 84),(R (R Z7074 u40 40) u80 80),(R u84 Z1026 84),(R u84 Z1026 84)⟩,(R u39 Z1994 39),Z3335⟩,⟨⟨(R u65 Z226 65),(R Z6302 u80 80),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1209,(R Z7417 u80 80),Z1209,Z1209⟩,(R u45 (R u38 Z2331 38) 45),Z3735⟩,⟨⟨(R u65 Z440 65),(R (R Z6508 u44 44) u108 108),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1439 u20 20) u60 60),(R (R (R Z7717 u44 44) u64 64) u108 108),(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,(R u49 Z2588 49),Z4825⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R Z6700 u64 64),(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,(R u93 Z1580 93),(R u124 Z2975 124),(R (R (R (R Z5301 u15 15) u62 62) u79 79) u126 126)⟩⟩,⟨⟨⟨Z88,Z6134,Z88,Z88⟩,⟨(R u93 Z1070 93),(R (R Z7181 u44 44) u108 108),(R u93 Z1070 93),(R u93 Z1070 93)⟩,Z2136,Z3495⟩,⟨⟨Z285,Z6366,Z285,Z285⟩,⟨Z1241,(R Z7456 u80 80),Z1241,Z1241⟩,(R u109 Z2411 109),Z3800⟩,⟨⟨Z495,Z6558,Z495,Z495⟩,⟨(R u84 Z1456 84),(R Z7765 u64 64),(R u84 Z1456 84),(R u84 Z1456 84)⟩,(R (R Z2652 u20 20) u60 60),(R (R Z5010 u62 62) u126 126)⟩,⟨⟨(R Z721 u80 80),(R (R (R Z6786 u44 44) u80 80) u108 108),(R Z721 u80 80),(R Z721 u80 80)⟩,(R Z1653 u80 80),Z3038,Z5541⟩⟩,⟨⟨⟨(R u65 Z127 65),Z6188,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1138,(R (R Z7274 u44 44) u108 108),Z1138,Z1138⟩,Z2209,Z3550⟩,⟨⟨(R (R Z350 u79 79) u103 103),(R (R Z6422 u44 44) u108 108),(R (R Z350 u79 79) u103 103),(R (R Z350 u79 79) u103 103)⟩,⟨Z1347,(R (R (R Z7551 u44 44) u64 64) u108 108),Z1347,Z1347⟩,(R u113 Z2506 113),Z3884⟩,⟨⟨Z512,(R (R (R Z6602 u40 40) u44 44) u108 108),Z512,Z512⟩,⟨(R u93 Z1489 93),(R (R (R (R Z7802 u40 40) u44 44) u64 64) u108 108),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R (R Z2783 u102 102) u120 120),Z5141⟩,⟨⟨(R u84 Z920 84),(R (R (R Z6856 u40 40) u44 44) u108 108),(R u84 Z920 84),(R u84 Z920 84)⟩,(R u39 Z1770 39),(R u124 (R Z3102 u108 108) 124),Z5980⟩⟩,⟨⟨⟨(R u84 Z175 84),Z6248,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1167,(R (R Z7363 u44 44) u108 108),Z1167,Z1167⟩,(R u109 Z2314 109),Z3639⟩,⟨⟨Z382,(R Z6462 u40 40),Z382,Z382⟩,⟨Z1392,(R Z7663 u40 40),Z1392,Z1392⟩,(R u113 Z2549 113),(R (R Z4771 u15 15) u79 79)⟩,⟨⟨Z567,(R (R Z6646 u44 44) u108 108),Z567,Z567⟩,⟨(R u29 Z1506 29),Z7833,(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R Z2839 u103 103),(R (R Z5235 u15 15) u79 79)⟩,⟨⟨(R u84 Z969 84),(R (R Z6952 u44 44) u108 108),(R u84 Z969 84),(R u84 Z969 84)⟩,Z1848,Z3258,Z6052⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z6066,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z988 u81 81),(R Z7011 u40 40),(R Z988 u81 81),(R Z988 u81 81)⟩,Z1857,(R u124 Z3297 124)⟩,⟨⟨Z180,(R (R Z6266 u44 44) u108 108),Z180,Z180⟩,⟨Z1193,(R (R Z7381 u44 44) u108 108),Z1193,Z1193⟩,(R u109 Z2319 109),Z3672⟩,⟨⟨Z392,Z6476,Z392,Z392⟩,⟨Z1409,(R Z7677 u64 64),Z1409,Z1409⟩,(R u113 Z2554 113),(R (R Z4778 u15 15) u79 79)⟩,⟨⟨Z576,Z6658,Z576,Z576⟩,(R u93 Z1531 93),(R (R u56 (R Z2864 u40 40) 56) u64 64),(R (R Z5251 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z6102,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1031 84),(R (R Z7111 u44 44) u108 108),(R u84 Z1031 84),(R u84 Z1031 84)⟩,Z2074,Z3375⟩,⟨⟨Z247,(R Z6316 u80 80),Z247,Z247⟩,⟨(R u56 Z1217 56),(R (R (R Z7427 u44 44) u80 80) u108 108),(R u56 Z1217 56),(R u56 Z1217 56)⟩,(R u109 Z2356 109),Z3759⟩,⟨⟨Z459,Z6528,Z459,Z459⟩,⟨Z1445,(R Z7742 u40 40),Z1445,Z1445⟩,(R u113 Z2603 113),(R (R Z4857 u62 62) u126 126)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z6753,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,(R u93 Z1594 93),(R Z2997 u126 126),(R (R Z5429 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z6146,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 Z1088 93),(R (R Z7231 u44 44) u108 108),(R u93 Z1088 93),(R u93 Z1088 93)⟩,Z2172,Z3505⟩,⟨⟨(R Z297 u102 102),Z6382,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u93 Z1286 93),(R (R (R Z7468 u44 44) u80 80) u108 108),(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R (R Z2459 u40 40) u64 64),Z3830⟩,⟨⟨Z500,(R Z6570 u40 40),Z500,Z500⟩,⟨(R u29 Z1470 29),(R (R Z7777 u44 44) u108 108),(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u124 (R u84 Z2674 84) 124),(R (R Z5062 u15 15) u79 79)⟩,⟨⟨Z791,Z6809,Z791,Z791⟩,Z1712,(R u124 Z3080 124),(R (R Z5736 u62 62) u126 126)⟩⟩,⟨⟨⟨Z141,(R Z6202 u40 40),Z141,Z141⟩,⟨Z1144,(R Z7296 u80 80),Z1144,Z1144⟩,Z2235,Z3585⟩,⟨⟨Z355,Z6434,Z355,Z355⟩,⟨Z1355,(R (R Z7613 u44 44) u108 108),Z1355,Z1355⟩,(R u113 Z2515 113),Z4738⟩,⟨⟨Z546,(R Z6618 u40 40),Z546,Z546⟩,⟨(R u93 Z1494 93),(R (R Z7811 u40 40) u64 64),(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u56 (R u39 Z2795 39) 56),(R (R Z5211 u15 15) u79 79)⟩,⟨⟨(R u84 Z925 84),(R (R Z6866 u44 44) u108 108),(R u84 Z925 84),(R u84 Z925 84)⟩,(R (R Z1813 u97 97) u103 103),(R u45 (R u29 Z3124 29) 45),(R (R Z6004 u44 44) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z6076 u44 44) u108 108),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z1019 84),(R Z7026 u64 64),(R u84 Z1019 84),(R u84 Z1019 84)⟩,(R Z1868 u108 108),Z3317⟩,⟨⟨(R u84 Z184 84),Z6276,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1198,(R (R Z7403 u40 40) u80 80),Z1198,Z1198⟩,(R u109 Z2323 109),Z3680⟩,⟨⟨(R Z401 u80 80),Z6494,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1414,(R (R Z7690 u44 44) u108 108),Z1414,Z1414⟩,(R u113 Z2558 113),Z4799⟩,⟨⟨Z593,Z6666,Z593,Z593⟩,Z1553,(R u113 Z2927 113),(R (R Z5262 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6118,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1036 84),(R Z7148 u40 40),(R u84 Z1036 84),(R u84 Z1036 84)⟩,(R u45 Z2084 45),Z3452⟩,⟨⟨(R u38 Z263 38),(R Z6332 u80 80),(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1229,(R (R (R Z7437 u44 44) u80 80) u108 108),Z1229,Z1229⟩,(R u45 Z2383 45),Z3764⟩,⟨⟨Z475,(R (R Z6542 u44 44) u108 108),Z475,Z475⟩,⟨(R u124 Z1449 124),(R (R Z7749 u44 44) u108 108),(R u124 Z1449 124),(R u124 Z1449 124)⟩,(R u113 Z2613 113),(R (R Z4926 u15 15) u79 79)⟩,⟨⟨Z694,Z6768,Z694,Z694⟩,Z1627,(R u124 Z3028 124),(R (R Z5452 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z6156,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1111,(R Z7247 u64 64),Z1111,Z1111⟩,(R Z2184 u108 108),Z3533⟩,⟨⟨(R u39 Z310 39),Z6402,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨(R Z1304 u81 81),(R (R (R (R Z7473 u44 44) u64 64) u80 80) u108 108),(R Z1304 u81 81),(R Z1304 u81 81)⟩,Z2475,Z3861⟩,⟨⟨Z504,Z6580,Z504,Z504⟩,⟨(R u29 Z1476 29),(R Z7786 u64 64),(R u29 Z1476 29),(R u29 Z1476 29)⟩,(R u113 Z2719 113),(R (R (R (R Z5071 u15 15) u62 62) u79 79) u126 126)⟩,⟨⟨Z795,(R (R Z6832 u44 44) u108 108),Z795,Z795⟩,Z1753,(R u124 Z3087 124),Z5915⟩⟩,⟨⟨⟨(R Z164 u20 20),Z6212,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1148,Z7323,Z1148,Z1148⟩,(R Z2239 u108 108),Z3613⟩,⟨⟨Z361,Z6444,Z361,Z361⟩,⟨Z1359,(R (R Z7645 u44 44) u108 108),Z1359,Z1359⟩,(R u49 Z2524 49),Z4753⟩,⟨⟨(R Z560 u79 79),(R (R Z6632 u44 44) u108 108),(R Z560 u79 79),(R Z560 u79 79)⟩,⟨(R u93 Z1498 93),(R (R Z7821 u44 44) u108 108),(R u93 Z1498 93),(R u93 Z1498 93)⟩,Z2828,(R (R Z5221 u15 15) u79 79)⟩,⟨⟨Z936,(R Z6882 u64 64),Z936,Z936⟩,Z1818,(R u109 (R u93 Z3151 93) 109),Z6024⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z6084,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1023 84),(R Z7070 u80 80),(R u84 Z1023 84),(R u84 Z1023 84)⟩,(R (R (R Z1920 u97 97) u102 102) u103 103),Z3325⟩,⟨⟨Z189,(R Z6292 u64 64),Z189,Z189⟩,⟨Z1203,(R Z7414 u80 80),Z1203,Z1203⟩,(R u109 Z2328 109),Z3710⟩,⟨⟨(R Z405 u80 80),(R Z6502 u40 40),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R (R Z1435 u20 20) u60 60),(R Z7706 u40 40),(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,(R u49 Z2577 49),Z4816⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z6692,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,(R u29 Z1564 29),(R u113 Z2939 113),(R (R (R (R Z5275 u15 15) u62 62) u79 79) u126 126)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z6128,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1040 84),(R (R (R Z7157 u44 44) u64 64) u108 108),(R u84 Z1040 84),(R u84 Z1040 84)⟩,(R u109 Z2121 109),Z3489⟩,⟨⟨Z276,Z6354,Z276,Z276⟩,⟨Z1235,(R Z7449 u80 80),Z1235,Z1235⟩,(R u45 Z2394 45),Z3794⟩,⟨⟨Z489,Z6552,Z489,Z489⟩,⟨(R u84 Z1453 84),(R (R (R Z7753 u44 44) u64 64) u108 108),(R u84 Z1453 84),(R u84 Z1453 84)⟩,(R u113 Z2617 113),Z4980⟩,⟨⟨(R Z718 u80 80),Z6774,(R Z718 u80 80),(R Z718 u80 80)⟩,(R Z1631 u64 64),(R u124 Z3033 124),Z5514⟩⟩,⟨⟨⟨(R u65 Z118 65),Z6180,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1133,(R Z7266 u40 40),Z1133,Z1133⟩,(R Z2188 u108 108),Z3543⟩,⟨⟨(R Z347 u79 79),Z6416,(R Z347 u79 79),(R Z347 u79 79)⟩,⟨Z1322,(R (R (R Z7539 u40 40) u44 44) u108 108),Z1322,Z1322⟩,(R (R Z2486 u80 80) u108 108),Z3880⟩,⟨⟨Z509,Z6594,Z509,Z509⟩,⟨(R u93 Z1486 93),(R (R (R Z7799 u40 40) u44 44) u108 108),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u56 (R u38 Z2750 38) 56),Z5114⟩,⟨⟨(R (R Z905 u17 17) u20 20),(R Z6848 u40 40),(R (R Z905 u17 17) u20 20),(R (R Z905 u17 17) u20 20)⟩,(R Z1762 u97 97),(R u124 Z3096 124),Z5954⟩⟩,⟨⟨⟨Z172,Z6228,Z172,Z172⟩,⟨Z1158,Z7348,Z1158,Z1158⟩,(R u45 Z2305 45),Z3619⟩,⟨⟨Z370,Z6456,Z370,Z370⟩,⟨Z1380,(R (R (R Z7660 u40 40) u44 44) u108 108),Z1380,Z1380⟩,(R u49 Z2530 49),Z4761⟩,⟨⟨(R Z564 u79 79),(R (R Z6640 u44 44) u108 108),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u29 Z1502 29),(R (R (R Z7826 u44 44) u64 64) u108 108),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R (R Z2836 u103 103) u120 120),(R (R Z5228 u15 15) u79 79)⟩,⟨⟨(R (R Z960 u17 17) u20 20),(R (R Z6938 u40 40) u80 80),(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,Z1834,Z3237,(R Z6042 u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z6092,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z1027 84),(R (R (R Z7075 u44 44) u80 80) u108 108),(R u84 Z1027 84),(R u84 Z1027 84)⟩,(R u39 Z1996 39),Z3339⟩,⟨⟨(R u65 Z227 65),(R Z6304 u80 80),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u56 Z1210 56),(R Z7419 u80 80),(R u56 Z1210 56),(R u56 Z1210 56)⟩,(R u45 Z2333 45),Z3737⟩,⟨⟨(R u65 Z441 65),Z6512,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u84 Z1441 84),(R Z7733 u40 40),(R u84 Z1441 84),(R u84 Z1441 84)⟩,(R u49 Z2589 49),Z4826⟩,⟨⟨Z618,Z6704,Z618,Z618⟩,(R u93 Z1581 93),(R u124 Z2976 124),(R (R Z5302 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z6136,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u93 Z1076 93),(R Z7191 u80 80),(R u93 Z1076 93),(R u93 Z1076 93)⟩,Z2144,Z3496⟩,⟨⟨Z287,Z6368,Z287,Z287⟩,⟨(R u84 Z1244 84),(R (R (R (R Z7461 u40 40) u44 44) u80 80) u108 108),(R u84 Z1244 84),(R u84 Z1244 84)⟩,(R u109 Z2420 109),Z3823⟩,⟨⟨Z496,Z6560,Z496,Z496⟩,⟨(R u124 (R u84 Z1457 84) 124),(R Z7767 u64 64),(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,(R u124 Z2662 124),(R (R Z5058 u15 15) u79 79)⟩,⟨⟨Z722,(R Z6788 u80 80),Z722,Z722⟩,(R Z1655 u80 80),Z3043,Z5601⟩⟩,⟨⟨⟨(R u65 Z128 65),Z6192,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1139,(R (R (R Z7277 u44 44) u64 64) u108 108),Z1139,Z1139⟩,(R Z2212 u44 44),Z3575⟩,⟨⟨(R (R Z351 u79 79) u103 103),(R (R Z6424 u44 44) u108 108),(R (R Z351 u79 79) u103 103),(R (R Z351 u79 79) u103 103)⟩,⟨Z1348,(R (R Z7590 u44 44) u108 108),Z1348,Z1348⟩,(R u113 Z2507 113),Z3885⟩,⟨⟨Z522,(R (R (R Z6604 u40 40) u44 44) u108 108),Z522,Z522⟩,⟨(R u93 Z1490 93),(R Z7803 u40 40),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R (R (R Z2784 u102 102) u120 120) u126 126),(R (R Z5176 u62 62) u126 126)⟩,⟨⟨(R u84 Z921 84),(R Z6857 u40 40),(R u84 Z921 84),(R u84 Z921 84)⟩,(R Z1789 u33 33),(R u124 (R Z3103 u108 108) 124),Z5982⟩⟩,⟨⟨⟨Z176,Z6256,Z176,Z176⟩,⟨Z1172,(R (R (R Z7370 u40 40) u44 44) u108 108),Z1172,Z1172⟩,(R u109 Z2315 109),Z3642⟩,⟨⟨Z383,(R (R Z6466 u44 44) u108 108),Z383,Z383⟩,⟨Z1394,(R (R Z7667 u44 44) u108 108),Z1394,Z1394⟩,(R u113 Z2550 113),(R (R Z4772 u15 15) u79 79)⟩,⟨⟨Z568,(R (R Z6648 u44 44) u108 108),Z568,Z568⟩,⟨(R u29 Z1508 29),(R Z7836 u64 64),(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u56 Z2841 56),(R (R Z5236 u15 15) u79 79)⟩,⟨⟨(R u84 Z971 84),(R Z6974 u40 40),(R u84 Z971 84),(R u84 Z971 84)⟩,Z1850,Z3260,Z6054⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20270 ok20270)
