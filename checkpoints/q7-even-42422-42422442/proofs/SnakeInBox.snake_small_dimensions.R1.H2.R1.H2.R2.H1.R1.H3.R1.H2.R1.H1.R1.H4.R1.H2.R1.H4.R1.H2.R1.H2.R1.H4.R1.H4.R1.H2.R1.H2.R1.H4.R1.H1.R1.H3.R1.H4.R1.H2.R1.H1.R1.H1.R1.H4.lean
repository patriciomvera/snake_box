import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s17877 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 918829987938271278) (lf 57349) (lf 57349)) (node (lf 1098977826827436180) (lf 118758396182542) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 139104396091621) (lf 139646432993308)) (node (node (lf 42334217805837) (lf 9371864823832450269238) (lf 42334217805837) (lf 42334217805837)) (node (lf 2089151) (lf 1044953872617766960) (lf 2089151) (lf 2089151)) (lf 16980549813) (lf 16107503644)) (node (node (lf 1368227) (lf 1135039061855010902) (lf 1368227) (lf 1368227)) (lf 16309215443) (lf 141304359002353) (lf 139646433230876)) (node (node (lf 90673421238059478307651596) (lf 1130534359494672422) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 7852564549) (lf 3359067) (lf 810742497369554988))) (node (node (node (lf 872488965) (lf 819754094670823476) (lf 872488965) (lf 872488965)) (node (lf 1107989974220062870) (lf 738671708118220820) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 69826438291503) (lf 819749701120606252)) (node (node (lf 11812307080) (lf 131954817695808) (lf 11812307080) (lf 11812307080)) (node (lf 125357748953220) (lf 140753326932048) (lf 125357748953220) (lf 125357748953220)) (lf 16577781943) (lf 900815587817930780)) (node (node (lf 8412490009117514285188) (lf 138003205914632) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 135804250415255) (lf 3244301) (lf 918829992770109486)) (node (node (lf 61026184060943) (lf 1130538759554515012) (lf 61026184060943) (lf 61026184060943)) (lf 7047274535) (lf 3228009) (lf 94564442964012))) (node (node (node (lf 13221601413) (lf 7896125296833490157620) (lf 13221601413) (lf 13221601413)) (node (lf 2056383) (lf 140751985098774) (lf 2056383) (lf 2056383)) (lf 16040911023) (lf 98961684193332)) (node (node (lf 98966046916740) (lf 1135024762163740736) (lf 98966046916740) (lf 98966046916740)) (lf 15638012101) (lf 140753999134952) (lf 100059853537308)) (node (node (lf 127005875364007) (lf 137998775795726) (lf 127005875364007) (lf 127005875364007)) (lf 16980353229) (lf 3227943) (lf 109962437656640)) (node (node (lf 167129056133164) (lf 1130538761970434152) (lf 167129056133164) (lf 167129056133164)) (lf 1621353597059760200) (lf 3449251) (lf 1080981569856520236))) (node (node (node (lf 1368199) (lf 9372080995515052818484) (lf 1368199) (lf 1368199)) (node (lf 12685058221) (lf 1153049058962374692) (lf 12685058221) (lf 12685058221)) (lf 7852679219) (lf 139646432993344)) (node (node (lf 1543675913) (lf 963882476886474828) (lf 1543675913) (lf 1543675913)) (lf 44535388872717) (lf 9445872513900345131228) (lf 109956800512028)) (node (node (lf 1044928033423917192) (lf 1130538756333289492) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 1925349) (lf 3375425) (lf 138549740404820)) (node (node (lf 12148170899) (lf 9076861008551869251592) (lf 12148170899) (lf 12148170899)) (lf 15906726059) (lf 94568939094044) (lf 819750795330633774)))) (node (node (node (node (lf 77978150488493595035746308) (lf 963865983540953134) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7986405427) (lf 107757508788238) (lf 7986405427) (lf 7986405427)) (lf 139104396091565) (lf 98967322124340)) (node (node (lf 11610988677) (lf 1144014369366638646) (lf 11610988677) (lf 11610988677)) (node (lf 680003) (lf 9076861030542101807152) (lf 680003) (lf 680003)) (lf 2023543) (lf 810742494416699420)) (node (node (lf 10773348927598900822020) (lf 139654083887200) (lf 10773348927598900822020) (lf 10773348927598900822020)) (lf 64327135043605) (lf 3162371) (lf 810742502201393196)) (node (node (lf 130303739076749) (lf 1130511270421233712) (lf 130303739076749) (lf 130303739076749)) (lf 15638241477) (lf 3375457) (lf 7379517379178834346028))) (node (node (node (lf 1409392645) (lf 900818886352961588) (lf 1409392645) (lf 1409392645)) (node (lf 532535) (lf 1153018271562596372) (lf 532535) (lf 532535)) (lf 140203907735787) (lf 918828887084204067)) (node (node (lf 10134659219) (lf 963882476215304256) (lf 10134659219) (lf 10134659219)) (node (lf 1646727) (lf 9076870070726705397868) (lf 1646727) (lf 1646727)) (lf 140204310192311) (lf 131953072652316)) (node (node (lf 30239724199943) (lf 1130537656016338952) (lf 30239724199943) (lf 30239724199943)) (lf 14564384969) (lf 3326223) (lf 1144009974139043886)) (node (node (lf 91277957943850287122169894) (lf 138004547862608) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 1908967) (lf 3178861) (lf 9298059827641410191404))) (node (node (node (lf 1105927) (lf 9371864822732938641460) (lf 1105927) (lf 1105927)) (node (lf 1126004373065187498) (lf 1153012775078117412) (lf 1126004373065187498) (lf 1126004373065187498)) (lf 141303419363561) (lf 100066497396790)) (node (node (lf 98966046916740) (lf 139646433230912) (lf 98966046916740) (lf 98966046916740)) (lf 15638012041) (lf 140753864818904) (lf 100062001020956)) (node (node (lf 97318121824421) (lf 16844980238) (lf 97318121824421) (lf 97318121824421)) (lf 193520556818512) (lf 3375405) (lf 138549740404800)) (node (node (lf 11879702697) (lf 1108015258624950299) (lf 11879702697) (lf 11879702697)) (lf 15638257865) (lf 3391869) (lf 1135001672419639340))) (node (node (node (lf 13490004103) (lf 131953609670710) (lf 13490004103) (lf 13490004103)) (node (lf 1564735) (lf 9076590809066900946982) (lf 1564735) (lf 1564735)) (lf 16577880243) (lf 6443139139)) (node (node (lf 237595) (lf 131955086327884) (lf 237595) (lf 237595)) (lf 1062970472097464516) (lf 9335178535360133824700) (lf 131955086163996)) (node (node (lf 11745468587) (lf 138003206029334) (lf 11745468587) (lf 11745468587)) (lf 1990887) (lf 3547567) (lf 16107503712)) (node (node (lf 1482805) (lf 1153012773467504652) (lf 1482805) (lf 1482805)) (lf 68726792478797) (lf 100066497314844) (lf 9297978763947629002798)))) (node (node (node (node (lf 1138823) (lf 9371909855430677545006) (lf 1138823) (lf 1138823)) (node (lf 65424633258023) (lf 17180524558) (lf 65424633258023) (lf 65424633258023)) (lf 130307497500845) (lf 112161460944931)) (node (node (lf 918828891447050372) (lf 131953609932854) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 97926681079912863791333380) (lf 1044953873959944260) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 13798700558169410289718) (lf 963864884028997660)) (node (node (lf 99517145063557) (lf 137997836206088) (lf 99517145063557) (lf 99517145063557)) (lf 1761367) (lf 3293443) (lf 94569275064364)) (node (node (lf 8707709976289488486540) (lf 1130533260654116912) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 15906676901) (lf 3539297) (lf 819749696624312364))) (node (node (node (lf 4630683653) (lf 98962489475124) (lf 4630683653) (lf 4630683653)) (node (lf 417835) (lf 140751985082388) (lf 417835) (lf 417835)) (lf 16175194343) (lf 95668450885678)) (node (node (lf 945853788350218387) (lf 1144026463994478656) (lf 945853788350218387) (lf 945853788350218387)) (lf 1892487) (lf 17249001705) (lf 98960341893148)) (node (node (lf 10847144907794593103878) (lf 1130494775330652172) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 12765696389844098957338) (lf 3473693) (lf 131953476304948)) (node (node (lf 855780697969082534) (lf 17180524571) (lf 855780697969082534) (lf 855780697969082534)) (lf 16040911015) (lf 3342703) (lf 9298077842039919706156))) (node (node (node (lf 1543626759) (lf 1135006070466052148) (lf 1543626759) (lf 1543626759)) (node (lf 4362575901) (lf 1153029267752779812) (lf 4362575901) (lf 4362575901)) (lf 141303419314353) (lf 112161125400640)) (node (node (lf 3691175943) (lf 918844280784126024) (lf 3691175943) (lf 3691175943)) (lf 1679563) (lf 2072827) (lf 109955995140124)) (node (node (lf 128104984289447) (lf 138004682096654) (lf 128104984289447) (lf 128104984289447)) (lf 23623114832) (lf 3211569) (lf 1135017068535447624)) (node (node (lf 132503030833321) (lf 118756382720008) (lf 132503030833321) (lf 132503030833321)) (lf 15638241449) (lf 3506557) (lf 6715425586424339398702))) (node (node (node (lf 900812293645844612) (lf 1080973873946099766) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 4228309039) (lf 1071975469710950438) (lf 4228309039) (lf 4228309039)) (lf 68727329415221) (lf 138554572562556)) (node (node (lf 1279055281468424204) (lf 9372081008709192351820) (lf 1279055281468424204) (lf 1279055281468424204)) (lf 8707854107422429315212) (lf 14093884496544365527102) (lf 138546787287068)) (node (node (lf 15772016811) (lf 1130500274499485732) (lf 15772016811) (lf 15772016811)) (lf 1089999768121016482) (lf 3244369) (lf 783720897457799212)) (node (node (lf 7852171285) (lf 140746884251660) (lf 7852171285) (lf 7852171285)) (lf 13429788191944845590604) (lf 10939432988) (lf 95663149285422)))) (node (node (node (node (lf 1335435) (lf 819754092523339828) (lf 1335435) (lf 1335435)) (node (lf 855784546461073558) (lf 17181638670) (lf 855784546461073558) (lf 855784546461073558)) (lf 8855504637150434525356) (lf 16107503651)) (node (node (lf 148437156880390) (lf 1144046258962284598) (lf 148437156880390) (lf 148437156880390)) (node (lf 125907571875973) (lf 127557845188688) (lf 125907571875973) (lf 125907571875973)) (lf 17114783975) (lf 1144008871808172060)) (node (node (lf 125906229502117) (lf 882780298318929928) (lf 125906229502117) (lf 125906229502117)) (lf 1540295950055694358) (lf 3178761) (lf 810743601713020974)) (node (node (lf 26941189349415) (lf 138003206406212) (lf 26941189349415) (lf 26941189349415)) (lf 9003074085041038983332) (lf 3309923) (lf 900814488306450476))) (node (node (node (lf 11074084997) (lf 900818887158333492) (lf 11074084997) (lf 11074084997)) (node (lf 1548459) (lf 972868789043773462) (lf 1548459) (lf 1548459)) (lf 16175194287) (lf 819754099167117364)) (node (node (lf 3557007381) (lf 138546787287104) (lf 3557007381) (lf 3557007381)) (lf 44535120437257) (lf 17248985305) (lf 98962489376796)) (node (node (lf 127005338443943) (lf 138003205947404) (lf 127005338443943) (lf 127005338443943)) (lf 1728715) (lf 3195173) (lf 100066833203254)) (node (node (lf 1071961176731410598) (lf 138005219836022) (lf 1071961176731410598) (lf 1071961176731410598)) (lf 1908841) (lf 3277173) (lf 131952938745900))) (node (node (node (lf 11208302727) (lf 9371909858729212428340) (lf 11208302727) (lf 11208302727)) (node (lf 8389107765) (lf 1098968476817162276) (lf 8389107765) (lf 8389107765)) (lf 1153054011731837104) (lf 6442999872)) (node (node (lf 12282159239) (lf 9372081006510169096264) (lf 12282159239) (lf 12282159239)) (lf 1679437) (lf 2072701) (lf 6442975260)) (node (node (lf 128104447385737) (lf 137998642053140) (lf 128104447385737) (lf 128104447385737)) (lf 843843) (lf 3359035) (lf 1135019267558703180)) (node (node (lf 1466419) (lf 972885280778911752) (lf 1466419) (lf 1466419)) (lf 15638012073) (lf 3408255) (lf 810743596881182766))) (node (node (node (lf 1155085) (lf 7896125297933001785398) (lf 1155085) (lf 1155085)) (node (lf 1564855) (lf 1153052357631524902) (lf 1564855) (lf 1564855)) (lf 16980549875) (lf 100066832859164)) (node (node (lf 319523) (lf 138546787385428) (lf 319523) (lf 319523)) (lf 53331750395977) (lf 1153061709118619838) (lf 1135024762163740700)) (node (node (lf 26941055082509) (lf 137999850012710) (lf 26941055082509) (lf 26941055082509)) (lf 7047258181) (lf 3539285) (lf 6715425585324827770924)) (node (node (lf 134702322458773) (lf 140747420631054) (lf 134702322458773) (lf 134702322458773)) (lf 132507057873101) (lf 6442999836) (lf 1135002771931004974))))) (node (node (node (node (node (lf 286725) (lf 1080976072432517166) (lf 286725) (lf 286725)) (node (lf 9002857884217955877012) (lf 140748628738062) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 132507057823949) (lf 94569274638371)) (node (node (lf 9887797121270128132100) (lf 963870381587464246) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1441187619047702576) (lf 1062968271127281712) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 16443547829) (lf 138549740404764)) (node (node (lf 1400995) (lf 1144046261109768278) (lf 1400995) (lf 1400995)) (lf 14430134419) (lf 17249067249) (lf 138554572242972)) (node (node (lf 130303739125901) (lf 1130537658029604902) (lf 130303739125901) (lf 130303739125901)) (lf 7852564517) (lf 3391835) (lf 9297969755648862617644))) (node (node (node (lf 1409359877) (lf 1080963978207084596) (lf 1409359877) (lf 1409359877)) (node (lf 9076653868811560468630) (lf 1153012774004375572) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1648378493627318318) (lf 94562295316515)) (node (node (lf 1204243) (lf 1135017065582231616) (lf 1204243) (lf 1204243)) (node (lf 125358017388676) (lf 1108015265201700972) (lf 125358017388676) (lf 125358017388676)) (lf 16577650871) (lf 918829986595848220)) (node (node (lf 8412526037914533249156) (lf 1130531058946473992) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 14430134423) (lf 3162383) (lf 963865989043896366)) (node (node (lf 25841409253391) (lf 140754334285892) (lf 25841409253391) (lf 25841409253391)) (lf 7449927719) (lf 3260777) (lf 131952938582060))) (node (node (node (lf 11074183301) (lf 918833286473154612) (lf 11074183301) (lf 11074183301)) (node (lf 1466539) (lf 9076861016248450646038) (lf 1466539) (lf 1466539)) (lf 17114718383) (lf 963869287243235380)) (node (node (lf 10000416900) (lf 1144031961552699456) (lf 10000416900) (lf 10000416900)) (lf 13490495625) (lf 140753999134936) (lf 900819985864507420)) (node (node (lf 8486285992611741450374) (lf 137999849668622) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 6510338135) (lf 3260711) (lf 112161460944960)) (node (node (lf 167130062790702) (lf 140754334580840) (lf 167130062790702) (lf 167130062790702)) (lf 197919140266056) (lf 3187075) (lf 9298122878036193493036))) (node (node (node (lf 1122313) (lf 900819985864589366) (lf 1122313) (lf 1122313)) (node (lf 16980091061) (lf 9076861023945032040484) (lf 16980091061) (lf 16980091061)) (lf 16577896691) (lf 131955086876748)) (node (node (lf 188437) (lf 1080981572004003916) (lf 188437) (lf 188437)) (lf 59928820162573) (lf 9445872513900345131196) (lf 1144024264971190300)) (node (node (lf 1044931881915957384) (lf 1130494776001740822) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 1990885) (lf 3408193) (lf 131955758006358)) (node (node (lf 16308936883) (lf 1153051256106614792) (lf 16308936883) (lf 16308936883)) (lf 16040943787) (lf 95668450738204) (lf 7896026214343152943150)))) (node (node (node (node (lf 1106053) (lf 131953072963630) (lf 1106053) (lf 1106053)) (node (lf 3691307031) (lf 118760409694222) (lf 3691307031) (lf 3691307031)) (lf 132507057627309) (lf 100066833752118)) (node (node (lf 13758472325) (lf 1080981570527608886) (lf 13758472325) (lf 13758472325)) (node (lf 1613893) (lf 1153052358302613552) (lf 1613893) (lf 1613893)) (lf 69826975260759) (lf 819749693805658140)) (node (node (lf 99517413531813) (lf 1144052852273938528) (lf 99517413531813) (lf 99517413531813)) (lf 1531270608053633044) (lf 3187075) (lf 94569274802220)) (node (node (lf 6936768500368374268044) (lf 138000521101360) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 15638241445) (lf 3408225) (lf 7527091331768779194412))) (node (node (node (lf 2483134469) (lf 918833285130879028) (lf 2483134469) (lf 2483134469)) (node (lf 532533) (lf 972885281584218132) (lf 532533) (lf 532533)) (lf 16175194347) (lf 918828892922937388)) (node (node (lf 12013707411) (lf 112156629106752) (lf 12013707411) (lf 12013707411)) (node (lf 15503909065) (lf 9076897092324469669996) (lf 15503909065) (lf 15503909065)) (lf 9372058511608756486326) (lf 1135002771930857500)) (node (node (lf 56628540203047) (lf 1130538755527983112) (lf 56628540203047) (lf 56628540203047)) (lf 14564376776) (lf 3375389) (lf 98967321477172)) (node (node (lf 91277957943850287122169870) (lf 138004682096720) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 15638257831) (lf 3195245) (lf 9371846803936382615596))) (node (node (node (lf 1006706695) (lf 963869282075836468) (lf 1006706695) (lf 1006706695)) (node (lf 1548349) (lf 792723699739787300) (lf 1548349) (lf 1548349)) (lf 141303419363505) (lf 100061195821110)) (node (node (lf 12080816260) (lf 138554572243008) (lf 12080816260) (lf 12080816260)) (lf 128107668906181) (lf 2056315) (lf 131953609588764)) (node (node (lf 92919941079177) (lf 16846094350) (lf 92919941079177) (lf 92919941079177)) (lf 193520556818512) (lf 3457325) (lf 139649252048960)) (node (node (lf 132503030849705) (lf 1108015258960576620) (lf 132503030849705) (lf 132503030849705)) (lf 15638257833) (lf 3416479) (lf 1144008871808598060))) (node (node (node (lf 11342520453) (lf 1135007169977516086) (lf 11342520453) (lf 11342520453)) (node (lf 4362592311) (lf 1153018272770555942) (lf 4362592311) (lf 4362592311)) (lf 9224480056519836713138) (lf 16106815555)) (node (node (lf 10478020865789331144716) (lf 1135019264605683788) (lf 10478020865789331144716) (lf 10478020865789331144716)) (lf 990904631520952460) (lf 14093884496544902529118) (lf 1135019264605519900)) (node (node (lf 11611234443) (lf 1130531059885998102) (lf 11611234443) (lf 11611234443)) (lf 1892515) (lf 3195205) (lf 138549740404832)) (node (node (lf 3557187605) (lf 972885281047347212) (lf 3557187605) (lf 3557187605)) (lf 68726792478765) (lf 100060054863900) (lf 9371765740242601426990)))) (node (node (node (node (lf 1204359) (lf 131953073061934) (lf 1204359) (lf 1204359)) (node (lf 65424633159703) (lf 127557845188622) (lf 65424633159703) (lf 65424633159703)) (lf 139104127393965) (lf 112161461657676)) (node (node (lf 148435076464646) (lf 1135007169977778230) (lf 148435076464646) (lf 148435076464646)) (node (lf 97926681115941660810297348) (lf 140751985475652) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 17114783987) (lf 94564442800156)) (node (node (lf 125906229469349) (lf 1130485978969063432) (lf 125906229469349) (lf 125906229469349)) (lf 1540295950055694418) (lf 3416479) (lf 131952939434028)) (node (node (lf 8707709974640019669132) (lf 1130538758212337712) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 16443547845) (lf 3162467) (lf 1080963977670213676))) (node (node (node (lf 4630814725) (lf 131953475452980) (lf 4630814725) (lf 4630814725)) (node (lf 94905178124558540946620442) (lf 9076861015148939018260) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 132507192058031) (lf 131953073610798)) (node (node (lf 1220629) (lf 117653516222528) (lf 1220629) (lf 1220629)) (lf 126458200129670) (lf 17249001689) (lf 900818886352863260)) (node (node (lf 10847144912192639614982) (lf 1130500272888872972) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 1810643) (lf 3490077) (lf 1135006073419169844)) (node (node (lf 8781505959783715651750) (lf 17181925456) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 2023655) (lf 3482023) (lf 9371864818334892130348))) (node (node (node (lf 2617368583) (lf 1144013269855010868) (lf 2617368583) (lf 2617368583)) (node (lf 8389140541) (lf 118758262308900) (lf 8389140541) (lf 8389140541)) (lf 1153054011731837160) (lf 10939433024)) (node (node (lf 5838921751) (lf 9371864833728054919240) (lf 5838921751) (lf 5838921751)) (lf 13758980235) (lf 2089211) (lf 112155286831132)) (node (node (lf 128104447402121) (lf 138005219033102) (lf 128104447402121) (lf 128104447402121)) (lf 843877) (lf 3244337) (lf 963882481718313036)) (node (node (lf 16174686381) (lf 738665111048454152) (lf 16174686381) (lf 16174686381)) (lf 16175145161) (lf 3539325) (lf 810743594733699118))) (node (node (node (lf 1006739467) (lf 9298059833138968330294) (lf 1006739467) (lf 1006739467)) (node (lf 8523341879) (lf 140751985229862) (lf 8523341879) (lf 8523341879)) (lf 68727329169461) (lf 138554572243011)) (node (node (lf 1564823) (lf 131955757334612) (lf 1564823) (lf 1564823)) (lf 1062970472097415308) (lf 141304358887615) (lf 139646433132572)) (node (node (lf 8633859947400709554314) (lf 1130533259848810532) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 1876069) (lf 3293521) (lf 7895990184446622285868)) (node (node (lf 99517816152213) (lf 9076861010750892507148) (lf 99517816152213) (lf 99517816152213)) (lf 13429788191944845590572) (lf 5637693468) (lf 963865983540789294)))) (node (node (node (node (lf 1335443) (lf 7379517383576880857140) (lf 1335443) (lf 1335443)) (node (lf 1107989974220161190) (lf 1108015258624950286) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 9298226494919463764140) (lf 16107503779)) (node (node (lf 1155209) (lf 9372080996614564446262) (lf 1155209) (lf 1155209)) (node (lf 125358017413317) (lf 130856380121168) (lf 125358017413317) (lf 125358017413317)) (lf 17114783959) (lf 810743593928343580)) (node (node (lf 125905692565637) (lf 1130511267736879112) (lf 125905692565637) (lf 125905692565637)) (lf 14564384979) (lf 3211529) (lf 819750800967778350)) (node (node (lf 61026184060971) (lf 1130531062973005892) (lf 61026184060971) (lf 61026184060971)) (lf 1892455) (lf 3342691) (lf 918828887084367916))) (node (node (node (lf 13221568645) (lf 900818887963639860) (lf 13221568645) (lf 13221568645)) (node (lf 2056381) (lf 9076590800270807924758) (lf 2056381) (lf 2056381)) (lf 17114718443) (lf 98966985769012)) (node (node (lf 5704491029) (lf 139646433132608) (lf 5704491029) (lf 5704491029)) (lf 57729259970569) (lf 16443580633) (lf 131953475354652)) (node (node (lf 100616656707719) (lf 1130531059214909452) (lf 100616656707719) (lf 100616656707719)) (lf 2056403) (lf 3227941) (lf 131953610522678)) (node (node (lf 1071961176664260774) (lf 1130533264412213352) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 1621353597059760200) (lf 3162487) (lf 1135001672419541036))) (node (node (node (lf 1122439) (lf 131953475715124) (lf 1122439) (lf 1122439)) (node (lf 4094009373) (lf 1107975676206120996) (lf 4094009373) (lf 4094009373)) (lf 1153054011731804336) (lf 16107462720)) (node (node (lf 14429642887) (lf 963882476215369804) (lf 14429642887) (lf 14429642887)) (lf 59928551710789) (lf 1711436586065756220) (lf 16106651676)) (node (node (lf 128104984289417) (lf 138003206012948) (lf 128104984289417) (lf 128104984289417)) (lf 942187) (lf 3506491) (lf 1144026466813460556)) (node (node (lf 3691421747) (lf 118756383260680) (lf 3691421747) (lf 3691421747)) (lf 8855486620552901755048) (lf 3506559) (lf 9297969756748374245422))) (node (node (node (lf 24740957888523) (lf 918834385984782390) (lf 24740957888523) (lf 24740957888523)) (node (lf 17114325175) (lf 972885283463266352) (lf 17114325175) (lf 17114325175)) (lf 16443662517) (lf 112161460944924)) (node (node (lf 352291) (lf 1144052852273938516) (lf 352291) (lf 352291)) (lf 184723389907016) (lf 1153061709118554302) (lf 1144031961552699420)) (node (node (lf 59926672416805) (lf 138003206160422) (lf 59926672416805) (lf 59926672416805)) (lf 7047258149) (lf 3359063) (lf 810742495222071340)) (node (node (lf 846776247694688404) (lf 90165322481678) (lf 846776247694688404) (lf 846776247694688404)) (lf 132507057873069) (lf 16107462684) (lf 1144009971319963694))))) (node (node (node (node (node (lf 90119) (lf 9298077843139431333934) (lf 90119) (lf 90119)) (node (lf 1098981675319459988) (lf 118759067353102) (lf 1098981675319459988) (lf 1098981675319459988)) (lf 132507057823917) (lf 94569275613228)) (node (node (lf 11610988683) (lf 131953609834550) (lf 11610988683) (lf 11610988683)) (node (lf 565315) (lf 1071975470382039088) (lf 565315) (lf 565315)) (lf 139104664461493) (lf 139649252048924)) (node (node (lf 1466531) (lf 9372081014206750490710) (lf 1466531) (lf 1466531)) (lf 16309182611) (lf 17249050865) (lf 139654083887132)) (node (node (lf 97318390243469) (lf 1130538757541249062) (lf 97318390243469) (lf 97318390243469)) (lf 6778560549) (lf 3440987) (lf 9371756731943835041836))) (node (node (node (lf 2483101701) (lf 9297978767246163886132) (lf 2483101701) (lf 2483101701)) (node (lf 4362526773) (lf 8707655917696434176020) (lf 4362526773) (lf 4362526773)) (lf 1648386740300103726) (lf 94568939257900)) (node (node (lf 1543675923) (lf 1144024264971190336) (lf 1543675923) (lf 1543675923)) (node (lf 1761481) (lf 140753864687732) (lf 1761481) (lf 1761481)) (lf 140204310421687) (lf 963865983540641820)) (node (node (lf 8412526040113556504708) (lf 1130533257969762312) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 16577650839) (lf 3211535) (lf 95668786692142)) (node (node (lf 34637770711055) (lf 16846094416) (lf 34637770711055) (lf 34637770711055)) (lf 7986798631) (lf 3309929) (lf 1135001672419377196))) (node (node (node (lf 13221666949) (lf 1080976072835170356) (lf 13221666949) (lf 13221666949)) (node (lf 2056371) (lf 747687703466000420) (lf 2056371) (lf 2056371)) (lf 9372026984762366017710) (lf 98966986031156)) (node (node (lf 12080816274) (lf 16106913856) (lf 12080816274) (lf 12080816274)) (lf 15638143177) (lf 135256306680024) (lf 918834384642424860)) (node (node (lf 8486322021408760414342) (lf 138000520839182) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 8523620447) (lf 3309863) (lf 11275075648)) (node (node (lf 11879702701) (lf 1130534364192292972) (lf 11879702701) (lf 11879702701)) (lf 197919140249672) (lf 3219847) (lf 9371909854331165917228))) (node (node (node (lf 1188989884648439812) (lf 918834384642506806) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 16980091053) (lf 1153051257985663012) (lf 16980091053) (lf 16980091053)) (lf 16443662547) (lf 117653516222531)) (node (node (lf 188425) (lf 9298122895628379537484) (lf 188425) (lf 188425)) (lf 59928551661581) (lf 9445872513900345000124) (lf 963882476215304220)) (node (node (lf 1044931881915941000) (lf 1130511268676403222) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 1876131) (lf 3506497) (lf 1135024765116842070)) (node (node (lf 16308953267) (lf 738667310071709708) (lf 16308953267) (lf 16308953267)) (lf 9224444023324234301610) (lf 98959536447516) (lf 819750796135940142)))) (node (node (node (node (lf 1204357) (lf 1135002771931168814) (lf 1204357) (lf 1204357)) (node (lf 7986405415) (lf 140750642249742) (lf 7986405415) (lf 7986405415)) (lf 139104127590605) (lf 11275624512)) (node (node (lf 13758734477) (lf 9298122883533751631926) (lf 13758734477) (lf 13758734477)) (node (lf 46734412161093) (lf 118760409792580) (lf 46734412161093) (lf 46734412161093)) (lf 69826975162455) (lf 94562295316508)) (node (node (lf 95119098552453) (lf 16844980251) (lf 95119098552453) (lf 95119098552453)) (lf 1531287650685304852) (lf 3195139) (lf 918828893258481708)) (node (node (lf 8707709976289488486564) (lf 138003206242352) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 16443613413) (lf 3490145) (lf 819749695819005996))) (node (node (node (lf 4630618117) (lf 98961684168756) (lf 4630618117) (lf 4630618117)) (node (lf 1007677) (lf 1153029266679037972) (lf 1007677) (lf 1007677)) (lf 132507192090799) (lf 131952939393068)) (node (node (lf 12013723795) (lf 131955086164032) (lf 12013723795) (lf 12013723795)) (node (lf 1892567) (lf 1153056760375722092) (lf 1892567) (lf 1892567)) (lf 17249001717) (lf 1144009971319816220)) (node (node (lf 10846928735012479320070) (lf 140754333794312) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 778323) (lf 3391773) (lf 963869287578779700)) (node (node (lf 131403519221927) (lf 138005084799056) (lf 131403519221927) (lf 131403519221927)) (lf 16577847527) (lf 3162479) (lf 918828888426643500))) (node (node (node (lf 1543577607) (lf 98962489638964) (lf 1543577607) (lf 1543577607)) (node (lf 4362575925) (lf 1153018272636338212) (lf 4362575925) (lf 4362575925)) (lf 141303419347177) (lf 131953610481718)) (node (node (lf 1237015) (lf 139654083887168) (lf 1237015) (lf 1237015)) (lf 119310502109321) (lf 1024123) (lf 1135007169977434140)) (node (node (lf 128104447402149) (lf 138004279394318) (lf 128104447402149) (lf 128104447402149)) (lf 23623114846) (lf 3359023) (lf 918844286421270600)) (node (node (lf 16174686383) (lf 1130538762238869612) (lf 16174686383) (lf 16174686383)) (lf 16175145189) (lf 3441021) (lf 1135039059036438572))) (node (node (node (lf 13490004101) (lf 900819986669961270) (lf 13490004101) (lf 13490004101)) (node (lf 4362592303) (lf 118758396526630) (lf 4362592303) (lf 4362592303)) (lf 2007157) (lf 139646433132611)) (node (node (lf 1279038238836817932) (lf 1144026463994642508) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 1062962225558880396) (lf 14093884496544902529086) (lf 1144026463994478620)) (node (node (lf 15772000427) (lf 1130533258909286422) (lf 15772000427) (lf 15772000427)) (lf 1990891) (lf 3227973) (lf 138554572603516)) (node (node (lf 3557072917) (lf 1153029266142167052) (lf 3557072917) (lf 3557072917)) (lf 68726792429645) (lf 10939269148) (lf 900815587818078254)))) (node (node (node (node (lf 1335431) (lf 1135002771931267118) (lf 1335431) (lf 1335431)) (node (lf 135801968418967) (lf 130856380121102) (lf 135801968418967) (lf 135801968418967)) (lf 9298240007368016167116) (lf 117659019796566)) (node (node (lf 1215997189164187654) (lf 1144014369366736950) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 125907840344261) (lf 9076861041537218084932) (lf 125907840344261) (lf 125907840344261)) (lf 16577880279) (lf 131952938418204)) (node (node (lf 125905424130181) (lf 1130494775062216712) (lf 125905424130181) (lf 125905424130181)) (lf 1540282755446358038) (lf 3514795) (lf 1135001675372658732)) (node (node (lf 8707709976289488437388) (lf 138001863278660) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 16443547813) (lf 3195235) (lf 9297978762848117375020))) (node (node (node (lf 9463472261) (lf 1135006070465888308) (lf 9463472261) (lf 9463472261)) (node (lf 1564861) (lf 738672807629848598) (lf 1564861) (lf 1564861)) (lf 17114734831) (lf 1135002774548742190)) (node (node (lf 1946329107) (lf 6443139136) (lf 1946329107) (lf 1946329107)) (lf 1646665) (lf 16577798361) (lf 918833285130780700)) (node (node (lf 100617059377319) (lf 1130511268005314572) (lf 100617059377319) (lf 100617059377319)) (lf 1810635) (lf 3522845) (lf 900819992307105846)) (node (node (lf 1071953480082866342) (lf 138004280311912) (lf 1071953480082866342) (lf 1071953480082866342)) (lf 16577781927) (lf 3178869) (lf 963864884029325356))) (node (node (node (lf 2617434119) (lf 1080981570393391156) (lf 2617434119) (lf 2617434119)) (node (lf 4094074925) (lf 1044925280483409956) (lf 4094074925) (lf 4094074925)) (lf 9445818464107210014896) (lf 5637693504)) (node (node (lf 12282159251) (lf 1144024264971288648) (lf 12282159251) (lf 12282159251)) (lf 1925323) (lf 2056435) (lf 5637668892)) (node (node (lf 97318121808009) (lf 1130494775867523092) (lf 97318121808009) (lf 97318121808009)) (lf 876645) (lf 3277107) (lf 112161461108812)) (node (node (lf 16174686377) (lf 1153011673687425032) (lf 16174686377) (lf 16174686377)) (lf 16175145129) (lf 3359103) (lf 810743596075876398))) (node (node (node (lf 11476770955) (lf 9371846809433940754486) (lf 11476770955) (lf 11476770955)) (node (lf 8523341871) (lf 9076861025044543668262) (lf 8523341871) (lf 8523341871)) (lf 13724936101522781798452) (lf 94569274638364)) (node (node (lf 1556630) (lf 1135024762163740756) (lf 1556630) (lf 1556630)) (lf 1958091) (lf 1153061709118619886) (lf 117654187327516)) (node (node (lf 1417261) (lf 1130500274633703462) (lf 1417261) (lf 1417261)) (lf 7315726437) (lf 3391829) (lf 783720899605282860)) (node (node (lf 103915996881045) (lf 1153051256375050252) (lf 103915996881045) (lf 103915996881045)) (lf 13429720636300764741676) (lf 117653516083228) (lf 95663954591790)))) (node (node (node (node (lf 729663413244969092) (lf 7527091336166825705524) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 1107989974220161174) (lf 140753326931982) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 1957999) (lf 138549740724348)) (node (node (lf 1450125) (lf 109956800512064) (lf 1450125) (lf 1450125)) (node (lf 112163609419908) (lf 17181638736) (lf 112163609419908) (lf 112163609419908)) (lf 17114783927) (lf 819750793317302300)) (node (node (lf 125906229436549) (lf 137997836746760) (lf 125906229436549) (lf 125906229436549)) (lf 16577667287) (lf 3293449) (lf 95668786429998)) (node (node (lf 26941189316623) (lf 1130533261996294212) (lf 26941189316623) (lf 26941189316623)) (lf 7449944167) (lf 3178857) (lf 94563637657644))) (node (node (node (lf 10000375941) (lf 9371846808334429126708) (lf 10000375941) (lf 10000375941)) (node (lf 1564851) (lf 118757322784790) (lf 1564851) (lf 1564851)) (lf 16040943791) (lf 918833285130780707)) (node (node (lf 5704687637) (lf 117654187327552) (lf 5704687637) (lf 5704687637)) (lf 57729796874249) (lf 17248887001) (lf 1135006070465789980)) (node (node (lf 127005875314855) (lf 1130533258238197772) (lf 127005875314855) (lf 127005875314855)) (lf 2056395) (lf 3309861) (lf 1135007172930797622)) (node (node (lf 1450033) (lf 1130534363923857512) (lf 1450033) (lf 1450033)) (lf 197919140266084) (lf 3252619) (lf 1144008871808499756))) (node (node (node (lf 11208417415) (lf 1135006070466150452) (lf 11208417415) (lf 11208417415)) (node (lf 8389107757) (lf 140748494864420) (lf 8389107757) (lf 8389107757)) (lf 1153054011597586608) (lf 138549404860480)) (node (node (lf 14429905047) (lf 1135019264605585484) (lf 14429905047) (lf 14429905047)) (lf 42336231399437) (lf 1711436586065690684) (lf 138546787123228)) (node (node (lf 792726454291169416) (lf 1130531059751780372) (lf 792726454291169416) (lf 792726454291169416)) (lf 106994141370981130044981282) (lf 3522875) (lf 11275075668)) (node (node (lf 92487031301390908245950482) (lf 1044953869933412360) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 7449976939) (lf 11274575900) (lf 7379517380278345973806))) (node (node (node (lf 42333143932939) (lf 1080976072969388086) (lf 42333143932939) (lf 42333143932939)) (node (lf 1564847) (lf 118759067615280) (lf 1564847) (lf 1564847)) (lf 139104664576181) (lf 117659019165724)) (node (node (lf 417827) (lf 131955757416534) (lf 417827) (lf 417827)) (lf 1728595) (lf 1148555360443678910) (lf 16106913820)) (node (node (lf 59926672416781) (lf 1130531060959739942) (lf 59926672416781) (lf 59926672416781)) (lf 7852630117) (lf 3424599) (lf 7527082324569524437036)) (node (node (lf 1098981675319574692) (lf 140748494503950) (lf 1098981675319574692) (lf 1098981675319574692)) (lf 139104127639757) (lf 138549404860444) (lf 7527172397661583638574))))) (node (node (node (node (node (lf 548871) (lf 9371864819434403758126) (lf 548871) (lf 548871)) (node (lf 1499191) (lf 140749299908622) (lf 1499191) (lf 1499191)) (lf 139104396091597) (lf 95668787241006)) (node (node (lf 13758472331) (lf 1135007169977679926) (lf 13758472331) (lf 13758472331)) (node (lf 614467) (lf 140751985311792) (lf 614467) (lf 614467)) (lf 1135041812513980596) (lf 783720896249823260)) (node (node (lf 10773348923200854310916) (lf 138554572243040) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 64327135158341) (lf 141304291885296) (lf 1144052852273938460)) (node (node (lf 130304007577765) (lf 140754334040102) (lf 130304007577765) (lf 130304007577765)) (lf 15906709733) (lf 3318163) (lf 819749694476828716))) (node (node (node (lf 4630585349) (lf 9371765743541136310324) (lf 4630585349) (lf 4630585349)) (node (lf 450613) (lf 9002803822876323872788) (lf 450613) (lf 450613)) (lf 1648386740300070958) (lf 900814494413422636)) (node (node (lf 3422724115) (lf 112155823800384) (lf 3422724115) (lf 3422724115)) (node (lf 1892553) (lf 9076861061328427384936) (lf 1892553) (lf 1892553)) (lf 140204310323383) (lf 95663954444316)) (node (node (lf 1368103) (lf 1130534357481406472) (lf 1368103) (lf 1368103)) (lf 1108004270019068054) (lf 3244303) (lf 1135002774884286510)) (node (node (lf 61026049777679) (lf 138004279394384) (lf 61026049777679) (lf 61026049777679)) (lf 16577798375) (lf 3342697) (lf 1144008871808335916))) (node (node (node (lf 13221798021) (lf 9298077846437966217268) (lf 13221798021) (lf 13221798021)) (node (lf 2056363) (lf 8781397866791225835556) (lf 2056363) (lf 2056363)) (lf 141303419363565) (lf 1135006073083625524)) (node (node (lf 98966046916740) (lf 138546787385408) (lf 98966046916740) (lf 98966046916740)) (lf 14564270217) (lf 140753999036632) (lf 963870381587218460)) (node (node (lf 8486322024707295297670) (lf 138001863180302) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 8523604055) (lf 3326247) (lf 16107503680)) (node (node (lf 132503030849709) (lf 1130537662727225452) (lf 132503030849709) (lf 132503030849709)) (lf 16175145191) (lf 3375485) (lf 131952938844204))) (node (node (node (lf 11342520455) (lf 100062001102902) (lf 11342520455) (lf 11342520455)) (node (lf 138551150149804) (lf 972874287675736102) (lf 138551150149804) (lf 138551150149804)) (lf 16577880275) (lf 10939531348)) (node (node (lf 172041) (lf 9371909871923351961676) (lf 172041) (lf 172041)) (lf 121509793800333) (lf 9445872513899808129212) (lf 112156629106716)) (node (node (lf 3154485291) (lf 137998776270870) (lf 3154485291) (lf 3154485291)) (lf 1925351) (lf 3522881) (lf 1144031964371599446)) (node (node (lf 8929043885775664726162) (lf 1153011673955860492) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 1941613) (lf 98966985670684) (lf 1080963977804431406)))) (node (node (node (node (lf 1335429) (lf 1080981569990737966) (lf 1335429) (lf 1335429)) (node (lf 7986405399) (lf 14496169998) (lf 7986405399) (lf 7986405399)) (lf 139104127590573) (lf 109962438402120)) (node (node (lf 112711552835717) (lf 9371909859828724056118) (lf 112711552835717) (lf 112711552835717)) (node (lf 97926681115943860034904130) (lf 140750642348100) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (lf 69826975031351) (lf 918828887084204060)) (node (node (lf 125905692598437) (lf 1130480481410842632) (lf 125905692598437) (lf 125905692598437)) (lf 1531287650685190164) (lf 3219847) (lf 963864889532268588)) (node (node (lf 8707655931444491223180) (lf 1130531061630828592) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 15906676933) (lf 3514795) (lf 7896026213243641315372))) (node (node (node (lf 2483200005) (lf 963869282075672628) (lf 2483200005) (lf 2483200005)) (node (lf 516147) (lf 140747421122580) (lf 516147) (lf 516147)) (lf 140203907735783) (lf 819750800632234030)) (node (node (lf 14161207443) (lf 1135019264605519936) (lf 14161207443) (lf 14161207443)) (lf 1761415) (lf 16577896681) (lf 819754091852234780)) (node (node (lf 10847144912193109418018) (lf 1130493675819008012) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 778267) (lf 3440925) (lf 98967321575476)) (node (node (lf 131404458762415) (lf 138005219033168) (lf 131404458762415) (lf 131404458762415)) (lf 1958119) (lf 3285391) (lf 1080976072298299436))) (node (node (node (lf 2617319431) (lf 131953475616820) (lf 2617319431) (lf 2617319431)) (node (lf 4362575917) (lf 882795692287361060) (lf 4362575917) (lf 4362575917)) (lf 141303419347121) (lf 112155286831139)) (node (node (lf 3691175955) (lf 1144052852273938496) (lf 3691175955) (lf 3691175955)) (lf 1044953874296242312) (lf 1040507) (lf 1144014369366392860)) (node (node (lf 97318121824393) (lf 138004547862542) (lf 97318121824393) (lf 97318121824393)) (lf 193520556818512) (lf 3178801) (lf 131954818482248)) (node (node (lf 11879686313) (lf 1130538762373087342) (lf 11879686313) (lf 11879686313)) (lf 15638241481) (lf 3473789) (lf 9372080991117006307372))) (node (node (node (lf 13490266249) (lf 900819987475267638) (lf 13490266249) (lf 13490266249)) (node (lf 8523358271) (lf 140748629082150) (lf 8523358271) (lf 8523358271)) (lf 68727329415253) (lf 138549404860512)) (node (node (lf 1279055281468424212) (lf 1144046260438679628) (lf 1279055281468424212) (lf 1279055281468424212)) (lf 1062970472097464460) (lf 14093884496544902398014) (lf 6443139100)) (node (node (lf 11745452171) (lf 1130538756467507222) (lf 11745452171) (lf 11745452171)) (lf 1925283) (lf 3293509) (lf 1144052855092527228)) (node (node (lf 7852171301) (lf 118756651696140) (lf 7852171301) (lf 7852171301)) (lf 68726792233005) (lf 4496818204) (lf 918829986595995694)))) (node (node (node (node (lf 1204363) (lf 1144009971320225838) (lf 1204363) (lf 1204363)) (node (lf 135801968320663) (lf 135254426697742) (lf 135801968320663) (lf 135801968320663)) (lf 9298240007368016167084) (lf 11275624544)) (node (node (lf 148437156880394) (lf 1135039059707527222) (lf 148437156880394) (lf 148437156880394)) (node (lf 112713432342661) (lf 1153051260133146692) (lf 112713432342661) (lf 112713432342661)) (lf 16577880247) (lf 1135001672419213340)) (node (node (lf 99517413499013) (lf 1130500272620437512) (lf 99517413499013) (lf 99517413499013)) (lf 12618104422856248672278) (lf 3547567) (lf 1144008874627416108)) (node (node (lf 1433647) (lf 118760409694235) (lf 1433647) (lf 1433647)) (lf 15369543845) (lf 3260771) (lf 9371765739143089799212))) (node (node (node (lf 10000343173) (lf 1144013269854847028) (lf 10000343173) (lf 10000343173)) (node (lf 1548467) (lf 6494001593950499291158) (lf 1548467) (lf 1548467)) (lf 140203907735727) (lf 1144009973803499566)) (node (node (lf 1946329093) (lf 16106815552) (lf 1946329093) (lf 1946329093)) (lf 57729796874309) (lf 17248985321) (lf 963869282075574300)) (node (node (lf 96218610196615) (lf 137998105182220) (lf 96218610196615) (lf 96218610196615)) (lf 2056413) (lf 3178789) (lf 918834390816620598)) (node (node (lf 1071961176731410602) (lf 138004548747372) (lf 1071961176731410602) (lf 1071961176731410602)) (lf 1892519) (lf 3195253) (lf 94564443127852))) (node (node (node (lf 10134560903) (lf 9298122882434240004148) (lf 10134560903) (lf 10134560903)) (node (lf 4094074909) (lf 1071946878650286116) (lf 4094074909) (lf 4094074909)) (lf 1085498367919587504) (lf 117653516083264)) (node (node (lf 14429642899) (lf 9371909869724328706120) (lf 14429642899) (lf 14429642899)) (lf 1663115) (lf 2056427) (lf 117653516058652)) (node (node (lf 128104984289445) (lf 1130511268542185492) (lf 128104984289445) (lf 128104984289445)) (lf 876647) (lf 3326259) (lf 131955086917708)) (node (node (lf 1080961229026328744) (lf 972874285662470152) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 132506789159081) (lf 3383707) (lf 7896017207143898185774))) (node (node (node (lf 111062084059275) (lf 918834385179476022) (lf 111062084059275) (lf 111062084059275)) (node (lf 12819292335) (lf 1153051258119880742) (lf 12819292335) (lf 12819292335)) (lf 13724904574675183108148) (lf 98967321215004)) (node (node (lf 303139) (lf 1144031961552699476) (lf 303139) (lf 303139)) (lf 1949898) (lf 9445881521099734106302) (lf 131955757334556)) (node (node (lf 59926403964941) (lf 1130511269750145062) (lf 59926403964941) (lf 59926403964941)) (lf 7852597349) (lf 3424597) (lf 9297942734051098345516)) (node (node (lf 134702859460773) (lf 81369229328398) (lf 134702859460773) (lf 134702859460773)) (lf 139104396091627) (lf 10939531292) (lf 131953072799790)))) (node (node (node (node (lf 1089541) (lf 819754093865517108) (lf 1089541) (lf 1089541)) (node (lf 1107986125593821334) (lf 140753461166094) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 69826438324271) (lf 139649252352126)) (node (node (lf 1450121) (lf 109957605818432) (lf 1450121) (lf 1450121)) (node (lf 1026932878649892996) (lf 1108015258624950352) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 16577781975) (lf 95661806960668)) (node (node (lf 6641602578041397330052) (lf 118756382826504) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 14564384919) (lf 3326217) (lf 900815594260594734)) (node (node (lf 61026184060967) (lf 1130534361507938372) (lf 61026184060967) (lf 61026184060967)) (lf 7986815079) (lf 3211625) (lf 963864884029161516))) (node (node (node (lf 11074117765) (lf 918833285667848244) (lf 11074117765) (lf 11074117765)) (node (lf 1564843) (lf 140747555340310) (lf 1564843) (lf 1564843)) (lf 17114718439) (lf 98966985932852)) (node (node (lf 46732801187861) (lf 131955757334592) (lf 46732801187861) (lf 46732801187861)) (lf 14564270277) (lf 1153056760913527000) (lf 1144013269854748700)) (node (node (lf 100617059360903) (lf 1130534357749841932) (lf 100617059360903) (lf 100617059360903)) (lf 137453719142602) (lf 3162407) (lf 1144014372185554998)) (node (node (lf 35737416622125) (lf 1130537662458789992) (lf 35737416622125) (lf 35737416622125)) (lf 1621353597059760200) (lf 3277175) (lf 963864884700430380))) (node (node (node (lf 1237127) (lf 1135039059573309492) (lf 1237127) (lf 1237127)) (node (lf 8389107741) (lf 140751985213476) (lf 8389107741) (lf 8389107741)) (lf 7986913395) (lf 139646432968739)) (node (node (lf 963870385950048390) (lf 1144026463994544204) (lf 963870385950048390) (lf 963870385950048390)) (lf 59928820162629) (lf 141304224653501) (lf 139646432968732)) (node (node (lf 1044931881915957412) (lf 1130533258775068692) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 1892581) (lf 3350935) (lf 16107503700)) (node (node (lf 12282405043) (lf 140751984984072) (lf 12282405043) (lf 12282405043)) (lf 16040960235) (lf 11275624476) (lf 7527091332868290822190))) (node (node (node (lf 42333143932933) (lf 9298077847537477845046) (lf 42333143932933) (lf 42333143932933)) (node (lf 17114325167) (lf 140749300170800) (lf 17114325167) (lf 17114325167)) (lf 16980549861) (lf 11275075612)) (node (node (lf 1351843) (lf 1135024762163822678) (lf 1351843) (lf 1351843)) (lf 5839167571) (lf 17249067261) (lf 138546787385372)) (node (node (lf 59926403915789) (lf 1130533259983028262) (lf 59926403915789) (lf 59926403915789)) (lf 7315693637) (lf 3490135) (lf 810742496564248620)) (node (node (lf 1098981675319574676) (lf 91264834125838) (lf 1098981675319574676) (lf 1098981675319574676)) (lf 130307900154029) (lf 139648916504604) (lf 9371846805035894243374))))))
set_option maxRecDepth 524288 in
private def p17877 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5ca27ac4d309e913e626984f889f7134c27d41438202050a092c0ff0249048e07f8122824303fc09043e589ae0f92272c4d109c9138e26884e289c3134427041e7820a079a274c4d109d1168e12f84da8a4f0ecc5b6451d89a62c12166c06115b90886121823f0435084e28e8221059a147410983b700ae168c15942218a3a0884166c2c714a50886522851d146a088452d8a53059a149c4fd4a358426168e18f8a528a4f29541d08053168e2c82099c3a101f2148c09942138a3a295451a852714a62af452d820f042614745298a55157a296c1cf82cd0b7e16bc2d183bc832b07a4062418f831e08e40ca4a4b866a0bda293ca350a3a291404f8a4b13f6295428e8055074203e42934a5980e60252109c21314b12af6163831d0441295e13b8abc8a6714cc119858f0ab50b3628e8a5506e60de41664a4f81f22bd40cf8b1293a70b4417745c181f2067c58a45a79642148e58883c08a3b274c52a851d0576293c52982b50a460114150835f16ca28d42bac31f0b09148e5b489d28a3f172c2ba451d94a6274c5a8851c85270a14149451d93a6147c5b3851d169a274a28ec9d30a3a147e02589fa8a3b148c5258a550a3e14742af85870b4e15145b3805f0b82296c1cf8b21168a2914510c3b70565170652a83b316da2d141ce83a114ae170452249e581f204ca38cc0f907422d7a2e0c1ad00ba040410b8b268a9f03e45a5452394a6274c5a88b0f13a603940738a351442017c05480df04f227ec025854f05660ad45a989e5168601cc03285230125153e4fd81bd07360ecc1db83af043629140dc81df033a1c64115854e8b0b017c159457d866215f42e0858496e70e845aa4b7186f229761ce83be94b3296425c8a5c961f29540de83b902c9148e58785229657147c59583be96df110c57b45478a8e0d742af859a9667017c5994b6d80be0c941594afb808a0a822e2c34515f516ae2e285aa96d7170c291453f8a7e07022a7c0f90a9d2d8e01b80708a4f067409885410b7a149c04a807316c52da60738a208ab3175c2ac823296cf28d45b2c0e513a52d8e04d89e4859b0b345274b61813a064a5aac0f916a92b560808ad48a9f04c40e1853f8a9e14fa5afc20b02652d7616882f6964303e459043f587ba0fd2599c3a9058a2cca5adc49306e129565ad8a5485830b041ed45958b8a16541ae4145820205122ddc5c30b752d6e52984bd14b90b2e1c482ca96b3005c0484b5781f2013c590c3a516412c660b882488ad72c642b54b51863e2d42165c04505960a825aac19d02612d4e01e8b0682a306b40a84b47968e151a5a8c0e514690db61b68444969b2d340324b4f86ea0f025a6c023144202a400f80c29697067c09845c9858617225a4c3930599084e1cf845f09220c445298061076e0acc15a82bf168a0b1c52785a513a6161c02680270a3a0192102c21304092d1e2af85a707792d1615a82bf07820de45274b43804a00844f24b418b0e147259fc05700e108861d9805b0565087e10f823d04412c2607b8b08840b03e41024b3d80722cee02d8070967303e4106813316220f0a59bc541166b16f42934b33863e0aca102c3a100aa04ca100c205046e080256ac06115a92cc621a84f495bf09fc56f4af1866e09ec27c45cf893a2bc208fc0ff007e047a2d9c1810b9e152e2d9854a965f059c0d5414784f209f40a34b2d84ee08621b0c35f06c21112595c55f0b4d2ca605480c6964f0ed40a3455d846615a42ae4b25872e0a8a2dbc5c50b6d2c8e081816b00392c86106813289e700541b841af835e13cc22245b98b5e16e258fc04501852c7608083b106e12c6e2b385189633171428d4b178b42154e2de8552962b0efc589c1311623159c2ce45738b0e15ca2a7c5c30a9d2c3e2e185188aef17042bb42cd859a172601d82a088cf0dc426a8467067d144e2e48513161b162c1a64291850a0a42083c0f7020d119626a846496170a141bc82b705211486290853a88cb119419f4b0983da0dec0178108960f02a40614b05850213ea57ecafd06992c0e1e9845c95db09b45764b0184ba0fbc26e4aff869e2bf6141858d0b1e1592273c34109cd118e16a84d7087613ec11f83e48197134427284e708c60e341b840c5818a0034065450f808a0a72286c0090a1e143257dc34f09e22be62ea858895ef09fc27e4af5873a0f0a579c37b020d2bc613d800682a304041d5815102852bbe0ef821a95db094c1414aeb8152037a27ec4d309f916b62e185ac95d314e42cf429f872e011c14f456f8b0e15ba29cc5c50a712b9e0fc80c695cb0b441754ae389a6051c1d883b509f92b86080814695bf134c22184fa95bb04041db814695b715b4290c5bd0a412b6626884e695af17142b54ad5876e0512569c5890af7175c2bd4ad18a5a162a2bfcab70b1513de2c7857e800f134c27b4001800e00041bc829107822b3e2b585c50b3d2b3628a85d0959701e41f38ac69593040c0828248958f05a40c844db899a136a562c5630a5b172c2964ac3821609840c547a984a6093c3d44ac185fe0c5a55fc08f022e064a55ec1df157705a4130824881df03a40774ab9956e158a2c9c3930541159e2e1853e8a2f145c2b3450b8a16164c1ae454d8bae153255bc5cb0b9117562eb85d4956b01e40c84ab384c20632558c5d50bae158228ac5150a652abe074825101dd) (ReplayFast.packedGroup 6 0x2a8c1658aa70092298c01280f706f600941d0804b0a36146429c85670b0604242c38a4513ca076c12a81a3034a15642a4818080930c6c022815080430254553831b008a01242c98aab06ee00244f08a1b0042012c150839714c6038c28d80f786aa0192071c00913c2008429c80ab832a0422024c02314ea00244f08095154e0e8450d82b5009214642b3804b13ca2d042d2802314ea0e8418d80450416290c1e080a906f60ddc5318ae7155500be2b08282804700244f080f7001227840118a890156298c01283c3154e286c025853b0a3614e40738aa314660b2c54a8b53070a00bc4f940ab801227841e18aa7139a053405580e300860bd2064c03d01910f0e213800913c2286c02583c3152a009c54f43c38012278450d804b084e00244f083c3153f01945a08b38878700244f0801f004a298c0a8c3971546052615f82a08047008c0a48aa702a20174055c0ab1485052650d800913c20f0c1aa800913c2012c0a48a63004a01920a4c023035a0ec400489e10292050c02e80f68787008c0d683b1153e298c0a483c2953f00244f080250a3614e41c18aab154612e455643c380c2050a024c02100960192011c3c31612290c2b8802313e62aa45748aa7073a00244f08b1b0092013c53a8a9f14aa2a54551831f057e288258dc5710012278401185ad13e52c262b8800913c2008c4f98021009a01941e1c57115522ba4553839d168216941e14add872e011c15045ad804201922b8cae9154e109e004835513c1008e5748aa7001227840118355857a2a7a011cae9154e0d54531837b15520e742138b2b0045109e00489e10096286a011c023001201944f04355804600244f08a1b0096019450d8aa915d22a9c1ce85191682109c2d685a515120d541df442780122784025803f15d22a9c55485191682159c2d2842714ea153e0d38a4480472a7c5748aa7003e00244f0802514c6009c54a80231466153c555837715520e741df85a10ae20bec16c829f057e2a8a2a7c39703f20a8c0468124884f2aa45748aa7073a06140a4812106e60f02212c3a30a9d0e0e0f7838286af10941ab84268a7700244f08065153e0ae454a809595460b2c599809485cf0e8c01082e687070e0c08443ab870a2b721acc1df04390c6e519800901ce278217ac0e714650b9e0d381f180ca2c6c09840f781ca290a071c05d075502ae00480e513c102961db8142812b290c0718a3280a3014c04a402f805605e4083400980122ba45534009813e2a240048a75074201441de859d0ace00ba028caa306f20ddc54a8b49155500be5278a1a80132a8c16381f10296298c0048aa303de2aac5a48a9515d22a9c54f82b7078a167c56b8381166d00260558009018a28ca004caa303e2052c5318ae9154e14ec54a8b3f06f603dc02c89cd005e2c2429b85390b3e0ef41ac839d1552175c14e831b063e286c17a8a4300a20cfc052800905ce2cc20f8c0ab00b22d8c5198b4b03e207b45558a630072048e1ca8122969701645748aa700e22cfe01d8039152a14ec5314ae9954612f455640ab954602ac57484bb154d2ba655180ab16922a540f4853b167e298a29dc3790066042429c859f078a0adc54f40ab83d201645518aab1696298c1008383169a054c5538b51076e288418d831f153e02ac54a8033056e042457483c48157016410080371556298c1c181e9013e2a244e6850f05a20cfc17389f3018600ac0bc80ab021207f429d82350aa608740e0819715c12d461638aa2969b2a8c1638b6296972a8c59fc14b0072016416383b715aa2cfc0a181df04ee08725a2c197162f070458b83c496870e2c0904b398b4a0f1259bc09b13e52cc603989f287570eac1c581450286048c52b8120964f0e5c0914b25872e0482179c18502410bb6176833505e52c56205845694ab29541c04b1384f20872588c47906e1108e1a685550b150d561aa842282e305c41b8409986720bda04bc14701e9001604c8005012d108e0d0842280eb0f8c03a817295b70dfc039802d02fa020c56d8290961f0b7c5854b0585a20ba2580c27b04911c6602a87188b870ddc1e04381805a170a149c38105252bce13c80f4812b01cc0ce809491a30c24468414f829e01642de43c5878a0d4c1e14ae3871e274a2d7c05b0b5d0b4e16980768a8b14442a24add85c20a422b6c56d14b715c417d4a55959e28d2529c2d705ed293e0298b72948b0e840984a3586f20efa2ebc3af0565172e029819d02622cdc04c45c385c22c2a2e0c229104116fe1bb83c4812b025459b81308b7b06b41d881428b5f0ea415945a787422ce22cdc3a10b8116661d08a4e8b2f0e842d3458f808e2c922c6c10115c5161e0258b72835f112c0d7458381ee2bca2b4c4cd1601042607b810881e303a407840eb81d203aa076c0e901d90a3e142828e825b03e4096413181f204c2097c0f9025d13b626784ec89df133c27744eb899e13aa26ec4cd09b913c626784f08a6b15a429a455f8b1e16320eec55f03b914a62af85288a23161c28845558b961552198c5d7066114262d785088b0316bc2df45718b7a15c2004c5c300110d762cd835c8ab716641ae45578b2e0d72198c581066115562c183308467156c11941dd8aae0772284c55503b9002628480088a23144400441478202051a4fdc4d31661139e26884e688d7135423541738206)) (q (ReplayFast.packedGroup 6 0xdc2600c0d901aa00725ffc05d03612ff60fe8043160d04fe0da89cd027e00725c2c4d5170900f601e803f040105160db81b10762051254ac26309022a525fdc32515cd032e1a084e707fa032a5fcc2d1086a0bda5fbc303067d2fd6127828285930bdc16a82c8978b09e45e240f7868e123c0ca82ff01a603da5f9c1fb072a07fa5f8c1df17df09e410d4bed80be037a5f1c2d105ee10ac5f1413b84f204ea5bfc1df16fd2fae0fe839117152b860af816500b22b825f4c341080e13a25cfc2750a9a2e7a288c26f050504ae09581290a212ae655c82829787077c5e14be7890611ec5b64be587aa11725f1c2f708620dc41fc839305d1001e217800697c3036406a8b228a3b09441d6c0bb01dd032e5a4851d075a032a186c0bb06192f36130811717992f7e23681fc97bb0c0424a847b17192f6e28c8bd997120dc20ddc44303752f5e0ef82188407097c1014b3184be2cc25eac52d00612f4e06181fa97a3126458e84fa83e707cc1244bcf896e05825decbbd00ae037a5e6c03503152f2e5838b508277036409d4bc9893a2d225e3c1c702d22ede13e8bb6978b128c5e1c0dd0439173e21a85ce97830b8c26e4bbf8502140c5d54bb383be2e8452b84d51765080e07785a30166080a39cc2290e711636140858c977b078405481fa9777094c26d4bb9886a13f25dbc439036d2ed62048505167d2ece0ef8a5704ee135c5bb4bb1875a12aa578c4ff093a2bc42724baf8906044c1004bad8816063a574c51d08522ba25d5c43509f52ea620384e6974f10e45ae445587aa11525d2c105094d2e8e26b816d04912e861308119090607f25cfc21103512e7620e8456972f2e5c0774b9b8232120c10045cf8a06173a5ccc3d503a2042c0af454b83c22aea298c25f01de2b342d141818302152c2984295852a0bb20c9c193089e062a0a1c05d02852e5e5628282972b0f645a1458d8b1a017407a4b9380f200c25c8c41116f105c6121823902e12e3e121823903f92e360f1846a971707f40ff804302412bde24d8af697130b541f244a783c20072101c46d0405129625384a4970f01041674171959205c41244b8583c609225b9cb7304052e0e08c818e802f005c06f4b81850213f2252c4a506e12dbe24e8b6e96ff09e412442f3807e0bca5bec11302c92dee592812100720b3a5bcc29507312dde1b884a10282086a5bac1df05952dce121819288df11bc2ca44a1892e12841b84b6d885610c41b84b1383be2c4a219c10b02c910b6216843306e1171626785c496d30e845a742e780a60b9a571c2d115c52d9e1a18ac094c70e745a7437786ee298a0d2c25703490b2e13082ca8a9f013c2a743ab80560eaa5aac05316a9077607e81dc8a1303f42844b6584b6100a0cac27303292cfe1318b3e8063097c07840238752008a010c03100410526022814895630e4c5584b25808e2c92510c06114410b0612f852d156e03bc16085a296bf02ec5adc25f01dd2cb609a8b2c832b0d1c0ca4b59892e12841fc4b5184fa03d25a6c34506992b8e57182ea96970d0c1a64af38a06147249cc939067d0cbe06e8af28423175427884ed065e08442ac441385a20d0420982ee95f30d34277caf909dd025613b809496930a0427c4b3f8902138a59cc4350a39068e13081a303f92cde130810b03460b2a24cc43f093213d2598c0f10a6a174c26e4b2b8826139a58ec43b06e12c6e13f8437000d2c2624c8b5a95d30a0428e84f9085e2d6a573c28101e92b6e1c68a74819300f45ac80c895630114151452387121722098c52302612ab610581329557023420a4aa9813605722cdc04f0b352a9e1d083be954711ec2354a9f807e2a7a2b8c0470ae12a7e1c88189024115c60c385708a7f097c26e40a580c20292212c19f0a7e1092198c2dd06612a5627f84e4946711e423545218316043451940838a42020a4f0c04313c12a262cf83c494eb0f7c58e4a63873e0f0252ac2b714a915b62b68290948b0a442b5806494870b9456d4a3381fe0072201c08101e10fe61fc840306e1286e0818101036127ce06b80db003915561a284cf01d215524f0c1f9024927360b781b6890b10041fb837088fb11f4242837093970d0c1a288c293932b441a6433986720c9a0e5c1cb026a06d2186c2ff0619060612781bf030104961ca81248373126c27c41b5837208fc0da45db887207340db45cd8a06126c4fd45af89362dba149c2930ad106060b381808b272ac42774587860602c22c1c5271442086a29dc53b0b9915c61c88120858302cc160436d86d20db22adc43905ed152624084e48a7715dc186453985ae01da28dc13f16591446288855a8a3310141fd837089ef09bc277431784b211cc26d40f781ee0c5a1bdc08906f5109e0b481c5088609fc0db43c3821607ea1bdc08500390d560ef81fe827704ec10c43499572137218dc5d509e10bd612f83e709b90b2e08581fc85930ab41b842c188da07fa149c5d10abe0d220d2c0b901dd068e121818c832b123c277415184aa020405f80ea81ef13dc2ed40e3891213ba055c18b02da105204ac1350361012601c8120804b0b242d7402387120b02010c309052500262b8800913c2286c0258021152a009c032851b0a720c6c011804314c60e1405540238012278418d80e5160e290a010c31b004629d400489e11436012c4e489cb0042) (ReplayFast.packedGroup 6 0x10ac5f384a116da0c1400e4019803210e422580a100ea01e4023844902ca04445be816302c210ac2188447083a140c62c8061059a0a945f38b6d028e025c2508b8d170a03346008b5305fa092c04380ef04d20a9c1a186fb11ee239c40887c5120a02ec1f781bf14490a9e1a685890b1615ec2968315053303c437d4269939629c446140ef868a00f41a6826f04ea162c3fc8bd50d3d011e00c85030896028421c8079083a011c01e826f04ea1c72023c74b0e2e1dbc3948685006206fc5628aec807b0d1418d834c803300640e681d508a2113c0de8503013a14140528a4b13a62a0417b82d505ae05cc01e82a5055209a41678339008e09e407a8aef18020a64250404785ee0b5c15482a505aa05cc54080ef008e08d424182a68673177c30986050c1a314430f4269897212cc5f8804781de08f411a826903fe02cc0238b73067103be07a80cd01be0034253824b01de0b9c19ccafd05060d141a1856311ce1bec61487c485cf09bc136826b0fd503be4e5834d0b12162c2ea857b0a5a100c0778195062a0bfc45d40ef8f3e22a45b286d6807b029401e8c3d01de1314244852701ea08f411a827915f20b9c46982f90eb503be195831f01ea08f411a826903fe02cc0778b73150a2bf42b183450a5a2abc34240ef8e961d2438587410e860d142d8404793960d342c4858b0baa14b45ec80ef08060654460403d814a11b425c8483095a11ec2bf803d046a092c5778339008e1d2a19cc345069a162c55b84db15721d2201ec2f705ae0b540b98a8116fe13cc11e826901e60ce401e457f814a003400782c914da2fb407a823d046a09a401ec57f068a0d342c585910a2e2a145ec8748803314145ae801905ee028416a8c55007a106a00ccb5d003127664ec82b713b914a62738a01142a067c50244e78a52139c5334c5596ba0bdc16b809097b32adc16086d30ad21a32077c6df171603ba201c40310c92e2e12d8c54962b023458a840b05da063c1e98adc97130f542194b7b876612aa279c4a7170a0ac42794abb95022aec607403d890600f200cc457096e12c41e683c7013202845c58b8d007a08e40488b8900320dc2153c2a716f60b3c5ec8c5a98c72d943c34c5b956207ea55dc1df04ee2aec4e68090956b2b342b4444d8a5a00c403c82610322090c16043a9858200c41218ab4853b09842268099188a0ea41e684b1096e0a72540c33d05ed068e1308c4517ce068a50bc3b706e1284e5098a0113a22a0450b4bd9820a2f625c5c3d5096212dc5c68b8a97b3090c0f18bd88347098462281a303fe046462d4c618906318214ecb8d17b50106020829c98c304641cc4bdb86e205b45ed4a8d8e46034c38d4a6d83be09e42c18bd693df0d7c15942e795362a6454689ef141e276c53682bb05cd317e13184e889df13bc1a7431b86361622538c34d15a60c52469c8a50f5621d43718a7111a5317611e823503f9316e0f18b6c98b30b341978a20950b0a0c5fa82510ce92a0602785a694f70d141378afe93af06d454289d714f62a045028a670576069c38f4c4581fe311262bc26f0b89315612f87a498a70b340b14c5184de118a627c2bb151931360618200811f023c02082ec989712e40ff4c49868a0d3a623c25101e13116081818c8a23094c2884c438722106a620cadd05d92e2e1e383cd096e11345c5810504862f6261fc5690d5530f614f829b0a1e0e4c1004ab984de2bf22bfc0471396233c3d3834d04ba15fc26d40478452226c55c87ea8083011c0204af9868a2be41a6827504e6162c3f482c10d3930ee1a28af898730d04174416181fe04040b04c3381fe30ca61bc08b003901261c88048986b09840ff44038f0e1b04435825d080530ce080815c985314b45b2438f871e0a6a5b9c251049e094c34b4b1184a21a0a580c4d303be2c02020c261008201145b94ab984da0d5a538c26b08c516c617c8292894f2b2425382488a5306840ce8a7089cf069c542435784a62ae45dd431386ae001429485b0802f0d0c18940118022005a231cb6508832b145fa40cb8502032a1fec49908820ff4231444189ce2c4411a84f88283050422081b48443097c2968ab70062137403c8c28842b04d4110809483cf08540f34c31881e11a623f84e28197134c56480ca83cf02b423481e6949b07b452646ef81721bba60bcc170f9129ae0d38a6a985f03745a843a387460e94276454781f2151c09744678766119a595c265165530b6132824898570e4420a4c2987ce063a613c1db0a6512961b884a5087e13f2182c30508d5286e13e8a1a983710742754c1998322b3418b423181fe04040af41d98462076460d4c2584d609bc44a4b11961210361a0840c835b0b440d682f6824b057c0928162881b103423f84e089cf0d0427384e507fa10345884c2387520dc2610c341080e274a60fc2ff0615307627f8bc8839710e40e541258072049260dc21b024e06a25dbc239176d1bbe05e86ee8b0703642c14c1984ae02fc0774acb84be14b455b8aca982f0c5c3db4acb80622b2c26e4b27808e2c9a60ac5d10a2a0692091c191031a00fc0914bf3960e2fca609c1ff008607f239cc7390e893046168844305ed303e56a81b48a37036428d4c0d871a105a605c16f0a713026081810103652fce0fd8bf30241301e1c884169633135c58c4c05868e13c2601c43d0882))) (q (q (ReplayFast.packedGroup 6 0x13441ca82a9073e0f042ce856716ae121c0fc815485530e5426b833d09aa0cdc26880ff08ce0a740fc8486853b039c4b0415789ae0cf419b84671341055607389548297039c4ad40b180a2052c05889208297052c02883b902c602c44db81d502a9052e05882b1072e03fc19b84d7067a119c1ba839b137225ec094cb4716ad02c615f8adc80af0b94148405580ae055c05880550296015c058805502520f1410cc2b5057a0aec56e8994825316742b38b57025108164c0844b130d070e072896682b303944b6415589ae13440aa405582ae01444918915122608142b3859d00aa0e8402885a7077a0ad41bc80a282ab061c6034149856e2472058c05702ae0914120821900a2135426980b112560ecc255831d124102c60948149076602c20a4c04f09ae135426980ff05620dc41b9814902960564255831d02a90566556896e82ab013c5568968829703944b5414989aa134c0a489c109560c744da414989aa134c15d89a1133204b618e84aa825303944b140b181ca25ba051cadd1235015e0288163079603fc02881630716135c26a837080a304a40968051157a0ecc158815880a3015c09482b50676016c02883270539014602b812d025205540a5805b0072091c19e8245067603fc04d8077003a028c0588149038626844bb8989126a251c1cf805083870a1415b896712f224dc4a480550e3203e401680730a8905261cb814880af04a415a805703860c7c14ec5d71501070e094812d063605664cc82b7134904b60aa8159131e052c4be812d061225f44b5820b048a090410c824703622a0426b84d5066e03fc1d782b106e2269c4cd8391160a26ec16f87de825b05640a5897d025a150459a81c3129a014c04d8a591275070e0aa8159131e052c184897c825b05640a5897d02520ad429389c1074a05544c78b55129904a60aa814b02b20904122829d0ace04a44be898f025a25ac0e18abd058e270410d82a90ae9070e0ac8129136904b602a820b061204b2094c29d0ace05540a583050252070c52787191281070e094814b12c60914120821902aa0a7418285bb048e070c1d983af130a06cc4c0820f12f60b1c3ee82b38342250a0e1c34b00b6135c26a80ff06e20e544c181c3130a083c22f849106220acc163897a86970e7c0e1898482530f142cf8ad702520e6c1d0834a8253052c0aa829d060a159c26a84d302520e0c52789e5040e0e241d3c3b3064a12aa1c4c29d0ace2c844a94383878a167c56b834b075e2a021a5c14b0072135c26a80ff05620dc44bb83950226260c0108b2912a9070e55e897a825304a4037852682530d2c0a58155053a0c141e285a10aa604a411481c2825304a41c1434b848a09040a5821b02aa0a74182856709ae091c26a80ff03620d2c1c18a4f033e25441d782b106e2251c1c88001129e0b7c4a4438389ae135407f8943034226041d782b106e225dc1c8800112fe0b7c4bc434b80de1f72182c56712ea0c144c98b2100a6251218dc3970b910c1655e898c853b05540ac859d053a0f144c7429d8b3a0f1414e42b189ae135407f839706e10a760ac829d13822af44da429d82b2052c0aa829d13360a144be84d709aa090412280ff09120e94106821b05520dc41b98391072a26ec4df845f056226f41828309833a2532182c97d041a0e9402d812f0a8616042488311054e175a158c19f07ba151a154c97d041a091c12083af036626f40cf87dd054f0b1c4da429d92fa135c123833d09aa090419b824501fe0e5c161846706e2270410d83af041a06cc4de819f0fb907be26b84d501fe07bc1b8839b075e28d457a899e83df0e441ca815b074216fc4c1415b969e170c4e3415380a60674098c3a10261032602c83a707b502fe2af834c808b02ec5ad803b95a22d2a019c05716c5009625884b5095e009401d82b5053a05640ad81530a4e29cc5498aa514be2a1c5208033041601541c185370ace04b40ce8a1880770ad402c84b50962148c57d80be804b12c425a80c9004a011401d80bf93be039c5184025819212bc25a84b1053a00dc01c80250946080454982b5154a28c452f80bf03de0c2440f429d93be2a4c15c8a9c819312c425a829d056a032214ec2b5167509a60c28b24842309bc1a385930a210626114873a80b312c425a83cf00b203260c489de817f149c56a8a41041629ca02cc3d1079a1d1c257838b017e317410083cf006e08a439d807100ae01645eb40bf879a0f4439884b1096a12bc1e783cd070e0e241e880bf04221d7c2398aa4817f2cfc023840d0e9e1a04398875f0e261d5c05f8081051a28ac06489ea846f08d411b852714420862108c3d1079a1db20d1c34509dd062607285271481060e0768ad10695051e2408c5e81e713fc1fe40ef862e11cc29d409784ea30ea03ac2511715011e1328c30803309cc10840138a0a00640e98075088e028404480470026030c0d140478032074c0508085011201e403a84490866140c1308447188a10e420e80ef0e962e945d0804704521cfa03ac01903a62e2400c81d3053a00640e980a1010a022458a826108ae0fec2028189030601d400a8a81056213cc28c847b18b901d6050809915022aec05284f301e62e9413c8c5d03f612e42568ab1064e0b3c159839b13ae01d44e88a0b141e0ae4509407589ce172c5468a388033141400c404783be) (ReplayFast.packedGroup 6 0xebc52a893e829f135c26a80ff133a267c1c8812f875e0dc202bc0e700a203fc02b899d072205240c3829d131205d44bb819f162d015e1ce800100a20de403883bb0b3e2b5c1c08003067a0cdc19d805680e3016c01c800300e104b608d800101ce014400184d7048e135412080ff1376266c4918a9f0722052449d829d06e2263c170897d075e26f40d9819f054e1ff208dc051025204b408d899b129a027c04d898f148624ea08dc11b133e01440978977029e027c4c4414f86ea04c60a98946825f000c052814f032e26240288b1702fa026c49a411b80b600e4001811b026204bc099c5bd150104be028833d066e0cec4c6894b1486026c49c411b80020b7c1f380e700a2000c26b84d501fe027c08d83af06e20e54097897b1306016c1638b6311a22552097c3a105be04ba098c05b00e30b1c038412d82520f9c00080e700a2000c491892712360b7c096812f82662d3a096c92307420e7c48a892b00c216f43a68757025a0b3a094c41d1501046e22b8756805b013c0984021809e07c2000c0510006135c123833d09aa090419b84d109a603fc07389950162269c0ab800113520e4420a81490a320a74233898b07360ebc4bc81b3135e26ac0cf8b710e521c7c2ce82ab0ace1c8c247812e8003055c0ba89950162269c1bc828500a2000c26b833d066e03fc1f38129135a00044d583dd073a298c2cf859d0b562b5c1f9802d126e061422b86190a16117c23889af0e620464233400182ae03fc26a84d7075e0dc408d81190162269c0948175132a0de40288003078a167c2ce8ad7005a24dc0c2898b00020e844bc8b45014900064d6899515ae00844ac800102aa2692000c9a7135a26541bc828509a226bc22f815b15aa25e407c8597041a142c00083e90e79056e120824516520872094c0b1134e2654028800309ae0cf426a833701fe0e5414e846706e20e6c4d7897906f20904122821b041a04a439a891d058e26920abc9950162269c1bc80e700a2000c07f815b126e061c4d4802d15ae167c0ab89ad072a0a745b4897882af26541bc82e5050a070c0ab89a4838713443ac418789ae1344621415b8162269c001803f02420e544d68a9f135226541bc8285121a039c02884cb09a2134c4d281570ea21dbc3ac82c705b60ca448e876b0ec21d941a280e5060e15f418a41579366055c25989ae82af0ddc22f839f0b3a055c386860307d2142a0abc3eb07de18442854155896626ca0a5c4d709a230aa0a4c4d709a20e440c3841a825b12cc22e4057936e2a7c49c402d805a015a073c003067a0cdc1758a9f05d1028e073829e80a30ad402880a3022b000c59e405180a202c415a821915ba266a02ac0b101fe0e5c14e897d0006015459240e780060cf419b857104d20bba051c051056a028a026c927122a091c12081b3009a245a028c051056e0aec15a8003167a2472028c0030162045449182b5167901360cf871a8087135426983b30259000e0288043029a000c1db82b1009a039c49181158572269a073c2bb0291013648d814b1335000e07f8043053a044c08a839501ce0134001814d0386269c4d68b2912b20f14567802081cf039c026899481cf010c07f828e809b010c07f804d072a0a72026c0030086053407f815702b60edc14e82b106e6045408980e7009a0efc2cf8ad7055203944b2404d933625ac01382df009a2912073cb2901ce15cc2d28b4f02a9039e17d82df01ce255a154c027161d056e02180ff02b60a3e1cb829c82b70a3c0ab800305520e4408a8113133a271c0ad859f15ae0084072895f165225b2154c04301fe0a7626b84d5142d0a3e021814d09ae135407f89bb076e0a3a0abc0030086053426b84d501fe0e6c1588157053a0a3c4dd429d80860534001839b056203fc0ab84d709aa0e7c10b828f87220dc210bc00901ca26dc0fc896c82af085c4cd839f134203944b2832502ad085e1a9810f804e0b7c2b640038086053402884d7067a135419b80ff12460edc158837112360dcc1c88395021e044c142892512520f142cf8ad70b6e248448e82e9161e0b7c001828f053a085c1cf892d096624aa14ec4d106b60a7423a822b115d0a7623983eb0ef9085e2d5846f07e107e6190815789aa134c1da8217095504ce52d85a080ab0ac41d789bd02ea013c212898e80870144120824500aa010c09980b102c625f40ab821b03f22b7415f89b483f3055c4e0820d067a0cdc4cd81f903a2061c0c289bb05e224ec172887c83f3055405489e1098a0c7c5f64157936a12cc4e1415581ce2572058c0ff016104ce021805101fe248c058c38b09ae1354611404380aa01440588043122a246c0998053122104ce02883a109aa134c099859d0ace2c844f2892b040e0e9a099c37907420ef2021c0b100aa03fc0218977009e04cc2d3814b857a2652099c4d509a626840ab83250766149c1b984ab056a081c09940438576010c063cad71511010e02a815503f20aec021829d018e260c0108954818f0aec1bc84d509a6013c099820702960c845bd404386f20aec02a815503f203fc02180a90552013c0998207018e044c26b833d066e2fb4233831f13710aa6054804309ae0cf419b80ff130a119c08980c683f30aec1bc8241048a12241cf821b0782167c2ce8ad70ace2d5c4c1805f004225ec4aa831f15d5055615d837909aa)) (q (ReplayFast.packedGroup 6 0x17ec2fb82bb0bfe094c08180ff0252055c0de823707ce2acc15b42bb8a062f2411485e88567098415942b78456179a11bc1bd002a177a118c4b70461087e29681a484370404082827b043508361a284f0841706942f1417987aa115a04ac4d305022b22012c2e905d50056118810102060f5400a820d04fa06c200ac23107aa005432682290cb50056118802509620f5404a822300290256080821f04161932012c23107b20f546198101020603fc0bc8025041a06c404a8c5d056d00961188c3307aa0f640bc836f06ca04040828025082e10641a084e5029208d415b821b094608da012c23118660f541ec8179001e006c07f80250576313415b42bb846212d40808b33043d00961188c3307aa0f640bc809b09860aec0128626857708c41ec8365001e0a84261823107b20f5408282ed15060bec59f84e3056e2f1411b417981360dbc1b28101001e040c08284bb095e05e41598481046a105c15081b104360bb410682bb05f62a0a15dc625045218820bcc101020a05e426882bb046a086c15bc2db056e0c1215dc103020a092413c82bb0c9905e61b78365082e099c3168103020a05e415b824904f218e4182c22b0c910836319862d037e196a105c20b04190c0e20e81850342067c50141518a66054217dc67107de198a179cc150a7d00560808015003604145f780de85e309ac136862e85df0f9c14742238202041413c80dd0946088a175c5f1017218fa174c0bb017a179a172c2fd06150b861ea823085b70adc31c42bb85660ade11382290c750ace007801b020a03fc5e942b187ee13ec11a823f15b20cd41f242ab826a2bba154c26d037e118a153c06b01410a7e1f7828e853b0c0c06b8326851f094c1a4828283f305a40d88ac703f2062a107c43f163905ee15c817a8417083c1058a68841b28ec1068a3684d313e45648b08848b0d9c0ef836906be2dda024cb2500920bb2097c3df025d090617f8343062908ee16a843b05ed055e1a2815684670bfc0774179800205e44b8893302fe26420bec8d90dc620f460c88d482f70eac2b585ac82f300040bc817d12e505e60bd8179127905f60be892e843302ec0764217848608e40fd4205810e30da0fcc39114e907c60598aae83df141426041c382d2061a0dcc48916cd04a61378345025106de13e81b382d207140db418784fa06da0c2ca0714d62a2a0c1c3d508b5056e12d83ac82b30f4c22d41578a2613720aac0e90465054e13985c4829f01c40d2414b816601e4076414984c61522099c25b02fa03c2098c0bb146104b61a084168253094c57e412195a20eb208fc2810371046e56881a4822b099420484e2821f12241ac40e783be031a072c1210401031e240826303fd02c654782e513e1028e085820080e32b441a8406587aa1302031c26f1875015e05d8182806b00d45ad405583be09841e14051956a2d92027c58b0a5a2d7a026c1df0581012e0e7810b031d010e2978577061500fe12f852d156e2f040184035959a14fa016c46d016614c2013c035170d000e15e8379004e0a442b5800280430f7c1f081b680131cac05d86768007012c15e80648003000c00082c30229000e00082b1072e000c26b833d04820cdc12280ff0012008414e8467075e245410d892b041a0132010c00105620edc004800100aa002400082b100062c940ba839700a2135c19e833701fe119c1d7802112ea26041598b168043013c2d38993084a273a004c0090002000c0518571057e26da004c00300022c942c7833d066e0f9c04682ee8003000c0108061026603fc010829d06e60024058805700020144016810f133500b600480570002014401680c7055100b60048021000602940cb805700a208ec1228989162e05d40be893501ca00fc08f8bf312c9008600480b100ae00040288021005a0dd40218989026225da021c0010012014402b80b1005a0aa456b859f03dd008600480b100ae00040288021005b266c4be802706fe0b7c0278a448043002402b800100a2000c26b84d306ea00844bb83a1009e2da4016859d032e159c4f2804305c624d4179835f128e153c4cf84450896268a021c2070162015c03180e700a2000c269874d0eb60b3c02189a1091e0ca43a9402180a2015c004800105522b5c2cf8b6905be039c0018757146a0e7410240098162015c02884d709aa03fc004899d1376009c09489c5075e0dc41ca89c7004225fc1d0804f00ca2d042d285c28043002407f84d509ae04a44e283af06e20e544e38057133a009c05889bb00a2253c0258065168216941bb82168013002405880570002039c028800309aa03fc54f83910292052c0c38519053a0ebc01082e1127624fc499893106f2166a010c0ff07220a7407381490162015c028899b029e26244bb804f0b3100260738003048e090407f8009133a053c1c88149083a0a744c481b312ee067c39040098162015c073805109aa03fc013800913760e440a4814b030e146414e898f07360ebc4be89bd033e0082004c057004e018c058800100e20b3c028837916162b5c2cf800914ba054a004c37900a20024553897e8013015c02880ff053a0e544e38377001207e40ac407181ce0144001874c80af02c40008003023604b402b892512362a7c0a9890f073a295202bc057029e01c44db81538002000c26b84d501fe2a7c1c883710736) (ReplayFast.packedGroup 6 0x5e00b811f0a0619ac02d8017023e140c27f867304be016c1d680bb05e5005e140805b05d60a2418385890b1615ec296851f034a0a1432086550cca08a41a180170c960c5424482b2861304645bc430785d62d2c33282b10cad0a16142805a85f70994595829b071e0e4c271428785d6016c1448287099e03a41a28422850b02ec14241e583ca28ca134c4d1152a2cfc1318481066610041fb826902f608f423584f5085e0302179c52f0aee0a12178c49f092a0092175c6690cb20ac6158805a85d3304c10d42e38852082a16fc40f09d10b6e07f80f4850b0a14144830a8567077c066821c81c30a042548bc280b717bc02d85f5065e0aca02dc5f30bf20b6c1a38311050a0b7c02d899706560b1c070891880b70b6c16f834706220b8c195805b01c2247a171c2db05be0d1c17180e1869a0a1414485890b1615ec28f831501c20c2a171c2bf0586247a02dc05b13de172216fc347099e0a24143842285b70a242fc860106862d2c2c4857b062a033457342c995a62d2a081c45908f2040a159c2290bd50ac61428289008702ec021851c84ff077c5e241c784c61204578412388da2adc5dd40ef82d2071c0818455024502fe18b80ef0ba20cb405f424588f6009211bc07116bd08c60ef8c348447088c05c80bd0dc1088e35980bb1071003e00782b0825f003c097420f801e083a110c00f048908160078204833b003c0ce40f3801e03ca10dc00f1801066e007819a83db003c60141bb801e2f8a0d7c00f059106660078b6c8317003c5e84181801e06620bfc00f176505ee0078b0882c3003c5ac412d801e1462081c00f0859040600784a081ff003c4f940c1801e121204ac00f07f1020e007847c8057003c1bd4025801e0dc200ec00f0039006e1f38b9c802b0f4c150400f810600ac04a8015001e040c00d80ff02022b0c0c580c104ca0ba4012802b01fe29345144025812a040c015801502022b0c07f818b04ca0ba4007801b0182020c11880250446289c32e84730ca504060158095020203fc55440838056025400a8175010502c624d8b80812b025430f8bbf0c350256096860d0c2e187413780b1012a04a2096c60d02061344115860904c62dfc18440b184a600ac07f817501060a0c2b182210bbd0256302860d005606fc50d8606805f02040c08b6480570dbc1b2802f012a027c04e81af039e04b401580b1083100ae07f82ed0056198c17680ff04fe0bcc0b082e305be27b20b0ca1d13c627d454b805302f504b60d78365013e003c0b040b1825a2b92015c9f1042628445478aa100e60e140bf80b1005506be017861a812b027404a82d106de0dac0dd81af05ed06ee0dd80950682274c26884df159106ee01782eb005e07b40dd850683db00bc0eb809506ca0dbc0178417013e02741b2800f05da058615083d902c1025617d809f005e06f407f82b303da2dcc11b8507037602540eb826704360c1c178820101662e5a159c1cf056618320f6c1bd0c1a0b6c0e481ec85f713fc17d43098452182a183c10101fe2f3a17dc02f06120c6c0de831d0cb60c1c17d8282863b18b433185630a5a2d942fd431b837a072419c43098612040c07f826516c10c261b7836505d61062179c10105e50b6e31285ed010219420f6c6310c4a1974328816704ba0fbc2d98568805f074c0ea81cd037a181c302860d04da093c01781ed03aa18340e98605039a181c2ef809d0552308430941ed83aa18340e6860704da06f430e81ed0c160cbc11b861505b6185a0f6c1d50c3a17541848b390c3e073430381d30c0a059c306824f037a0dbc1b281ed032a107430a8b5d054a184c20d860f07de185c17c8aa08613075430681cd0c0e09b40e98605037a112c5ae86130a0a0a7c30e42f394ee29bc4f4817f05c618aa13fc21313ce0b8c53241bb8202040c13f81ba85c3098458042bb88b60f7c22e400b801a002c06f403b8076069215bcb2705d90ac66008b50848f094457e422f893613fc13f84f8827f09dc09f410783a6041a10dc49d0435082e28082b082e308fc0b8412b81f204aa0ecc22f03b107b62678b9e827f302409f4019899e0062020c38f008106765b68bda833709ec2524171848e05c20ccc50315d1041e0468bac820b06f41818a1f033a29e2041c107020603fc0de8083188a2acc13282e90446197415b85ec81070c24083810301fe06f41798083046a062c082809b1866186a082c1bd020603fc0c5807907ce10240de82371662066a041c103020a07ac0cc808283d713446164083837a020c130822283330f9c08180ff037a102411b81990c6a2cc429f80790ba2062c28a826104160ba20ccc409037a06640cdc2e10c3906661368409046e094407483e7020203fc266853f0b8e174428a82bb16b60ba40f581ed0ab206640cd8a49088e291a179c3e7020e0bcc03c831b0cba2cc42f6431b8812196a179c3e7020e040c07f81bd03160994130865d0bda0bcc31d4309837a286a15bcc190ca50ace11582b30c11041e15b860481070dbc1b2810301fe062c5558c44805700ac0418106860f093c12885e0860b09445cb42fb84de09b431b42eb839e186a174c2230c750b6e1a1825f15f9088e11b82db044608ac3234223845618fc02286430452088c31c42db846e19bc3228c190ccd0aee130810501fe07f401681fa856f06f400a42378bfa)))) (q (q (q (ReplayFast.packedGroup 6 0x1b8a194c2a500fe0be4023832f045221c2181c22b109d0a7e12982510dd506be136826f100d033e12981af0251011e02380cf04af22b42e688b104ab22bc1a2834d0b1614b43698b5f114d033e03f82a5008e0be445186d105f222842e688a5068a00fc586404784aa047c02387ef116209d426780d10f36059c068879b114e141419783810da6219441580e902b6096c613404784aa047c03f82f904ae011c1978381054a1fb444e88a510c61b443cc80cf1051020e131808309c9095e282825580fe22b4127c2f9054a2282126c47f08f2066419441e196ca1e9a0d7c1bd0035061638386850d321b3c35f8bbb0216077c1308bde82a31a1434c80ad0d9d053e136829e813321ac2b4878680ff0264197814f07220264197814f00fe054411b836a82a308a43f4414f8132053c0c281af065e094c0a882df046e1ef415488de835f06140a78099065e01fc5b981510f9e23c41548706830b053c19780990b9a09541c58264829f0264197807f029e061412981af02a20cbc020835a835f0cbc0cf8345069e162c1ca8393035d06160a7807f01320614197804103c2054412682510d7907861158860830b01fc04c832f017901065ee82a5055a01020a7c07f01320cbc0c2814e835f08ac0d1c229104506162e683950b9a08dc0d7414f865e173405ec229112d026603f80990ff21a7c11b87f0813301fc05e809900ad04b63d386df00a222c202bc057049e0d141a7858b0a5a04b434682930da504b611b8383114d015e45788cf0dba22e43d2834500ad02660f081d3017a0cbc03f814f049e09d42e281a3083a122404c82ad059a0c0c0c284bd0972006c22b825704be04b45c686b0849f1b7c11b88ba829f1b740a782a5069620d2020c0410691078603f8370817b01fc2e6837080ff02f408f807f065e093c1c683908113078404480c2871b0d141a7858b0a5a14741b5c2290fc1093e19781db84521faa05ec11f00fe136419781db074a0e342828381018a28bc05e8151049e093434440bd86d602f435f438d874e0e3434a43a78d3209541c543a580fe047c0ed80d1065e0e5216fc2290d9d09562b2855f06a1076e197825103b60954282815107020d6a12ac25104aa29ec138c1bf04cb08a43c9425584521e5c154888083b70cbc068819f068a0d3c2c5852d0a3a06be1148884833f08a444c415198ae29ec0cf81a1059a27fa067c4cf04ea059c0a8407f823e01fc3f787fb068a0d3c2c5852d074a1fec1a2834f0b1614b434f81a50fa612043f8821900f20b7c38e407f80fe047c19781af019e1b0436f868d0d6209c4267834502ce09540ed86db069e14142c489b10ab1033e0678505018a28bc05d80b9105906be0d780ed0db506be03f811f019e03b62828380819f1e8c4568b650a5a23342c58c4880ff01fc06880cf0db503462828046819f053c419407f823e0cbc5da86db10d209c41a8858b0a5a0ea407a823d01da034406788ad17ba06bc32f88bb0176086403e807f05e6149404989f7054a143c452828d141103b61a8858b0a5a09941d3807901da28f451f80b318950ea606b80db00560e9e5da84810e8e0b7e0e78364835f171420e8a4b05be06ba1d2c77116ca1a7a1d0cb65034a1dea1cfcc630d810a7e0df829e873b08a43e8439b90c209fc44d439784c20bd21cac2290d950e4e130826d04a22bfc11481bd05ea225a1c8c2290d390e3e1288369834a0da21c5c26d07150e3612781bf14f50e2e0df8bf4871314743de43858a3a06943ea438380ea2d941d6879c80af020402b4381967e2f740a484010332292a0a8c25b01d2076c0a8437f97ba120c012412f86c204ba1bdc89d114602fc414432988f211fc0d742f5956e0bd201bc039006e085c5e642f585ea0ca20c2c4e7141d0416082818486f3134c19f407781ea035c16d82d700ed0dde3b782c10d090b1616282c718a50dd61c680ab8156063a1b2c10b171e2b0a181c3030b8909661b6844503e60d9212bc25904ae1b721a5c04106950dc61a8829b8b1614b436d88b716be232a027c04f0699031e2408bfd018d07461308abe833b07445f2404185360e4c0204119823206721b7c11909060f3c5c8436b8de2047c3794369875a214a08fc4ff023d011e023811508f20ab40ce4367906e053c36f42df84ca11fc16f436582da06420f9c41107fe009207fc4ad03fd000600081f280ef036c07f8b2300ed0d761e483cf00490d6e114822b104d02fe05e80be86a70c04235434b97ba0ab41a4c12d033a0f34630433d886e2bda19dc489183606d202ec05d036103be282826508120454023847901dd06ee16884650375082e21a8bab13f612641058235092605ec0608468867304f40ce430984a2093435b40af815e2fb2056c48116e9016605684f900b2104424183088193130c06484c8865314b41d443278f86056c47a432584521e3a18ec37d063711dc095c5b90621005e00b812a862f005c2ca4315802e0d72188c0170aad0c1e00b850a85e7005c28642eb8452222a172c47b09060662159c2d1160a0cfc14582e4856308ac396428984521f8a06fc54b14ae037a143cb5f11e50a162818284831713fc02380ad89f2124c0c5405d815a017200dc157003600f202ec05d01bd0a164fd843509261264096819d079a114a02dc52b0b8e04cc29f4017850e005c33082b10cd9) (ReplayFast.packedGroup 6 0x8ac2c58ab700c6123c0aa82ab02f21e0c412838b03961f6a0bcc3d504de033a0aac01b0082052c5a6822b0b16055435e813110a105560e98b4d0456162c55b826f007a10742af8063091a122c1a284cf04a6055c26d83e707d20fb40aa83070b6a11dc02781790ced055607d80fd02aa17920a5c14b02a708ac42a414b84de0ac411583d5019e215a09ac30b045a0cc2098c51f0a5a0bfc05d82190aaa0b74185410d8322063c121816b021a086c10e412d8ee62d94352411b839204d419d821481330bcc292401b8036026446640df82160d940a5820081a31344130827903be2dfc5d1816b09022e84609810104360d6204cc01b00820d1445f834d0b1217540ca88690db60d141a6858b0a5a06941a2834d0b1614b45b2827910661e8c13081df01ea035406c82c1119607ac2408c13164501d65ff80de80c3240437b80510f81006e020801b039a01844e586df0dae0d342c4858b0baa2adc0ca86c1178e1a342b486dd0a0a10e45a8814102b21612030c9cb178e01845a585890b16175429683a103c206541cf81df01a201d42828149167e0ccc0f280c080eb14b45b281cd0f4a2edc160401b8082006c4e586df0dae1a7c04b834d091e1624360857b04f203d406682410da9006e020801b00ea230c5a5858b0a5a069404c81e080eb01d45a585890b1617542968195034a2d9404c87870ee20e8404b826303be12240638b12813314140e98bb508122c0c41680c5065604c203ac9cb00ea0186030834c80eb14140e98bb5081220bc58180c5065602e4518401b8082006c4618b4b0b1614b40d288cf03c2046c41b401b8082006c03a8b4b0b12162c2ea852d156e06540d2809910d6046c40c4075868a01040a940618b1614b45b2879e8037006c46188cf1696097c096858b0a5a2adc0d28b5b09b620dc059846d0461006e0cf8b4b0b12162c2ea852d156e06945b2801b0f4a01d43118771008a055c26d809707d20fb402dc48b008f123418d401b83a6016c0e9834504f209d404b84f10912006c13081df16262bbc06a80d9005601842c180a100da2f8200dc41d04ea20d412f803f0342011c25e801a833f0d140a9c8c1009e22ca08dc1d3072d044648280510f89016e3fc83970fa5015e2b0805b17e9010602b8111065e054c020811b00ae067c2d788ee833f04441978057033d06ce0c1834c8223010402b86d3036608bc458827d065e03d406b80db0222056a0d9c05704ad04460e2811082fb0694415411b8082015c19e811b01de0cbc0ad815302fa067e5a681838b1614b428e822910ed056e36988b10f36229c1a2815a8237010419e8057065e046c458817d8452220208dc32f04aa0a7c08d815384521b1208dc34504fa03d406d80d7065e0734115811b069a0516137858b0b2214b428b8283045221fc3c5813302ad046e0b4802b028a2b0c114881c82232194139834502d206cc0158145083a2b0c278882b043e176202bc0570b5e0102038c11102c9015e020832f00ae01c408d819f068a09941ca89c916c9046e13e80f501b6035c1978169038a06cc0158145083a2b0c111832f02d2071413e80f501ae036c015814515860d6a038c057049e015c466804100ae01c41a2834f0b1614b43d18b650db501c613e80f501b6035c1978169038a06cc0158145083a2b0c03882f9014201bc4504071865e046c1b3405780820cbc0c1807105f2015c020832f04fa03d406b80db178e054c21c82a505aa0dd4194817c82a70d14114832f054a21cc361804f10d901c602b8041065e09f407a8bc7039a054c149822900e203b2189c2290f2d0a4e1a28c57069e10742c581870a5a090c11c822b045209345b280c70d5d09363c6851d0d15054e02b8041065e09f407a8bc7039a065c0a98439063e2a6c1898a0e82a70d1462b834f083a162c0c3852d048608e4115822902a60a4c5b286cc82a71a2c3ca82c10ef1015e020832f178e015c17c8153030714140e6818282a7010413e80f501b6035c1978439054a0b541ba832906f5015e0208bc700ae054c03881e082a714140e6832f068a0d3c2c5852d073e054c20e81870472093452584e48447315c17c80a100de088a1c1c06f0141046e1a28153069e1b0408d8818870308a434541838872060c1ba42d5839a10e42ad845b08b20b541e6841a86eb073460743718d1615a436641e183c21b7a1b5cb6507121e9a1a5c439181d056e1a68ad102b5068653f81a1142101860528061005614e42904349880a2e0a194c01300d6294c00e41438762050a155c7090ad21cca13bc10b0056012c1ba8364835f1b2c5b2879281db1b3c5b2879680ff2a1c0d08a18808f2a6c53e81a1141d0106023804104ee06bc03f80ed065e08a4440887f0e6e0f5406742778b9a01fa076c041008e01fc076832f04d308a4115881c80830b64020412f86da04ba0fac31f15cd00060fa800081df2ed4077420b8a02082a110c4ff04d1079624b81e4834f09dc15540d184ee088203fc041008e0cbc114887c80830a9403f804706522efc06881a704de2efc0d382f9065e0d14020834904521f721a4c7a915fa08a40df878880830cbc0208223845608a440d41a785f20cbc114887481a32efc17c850501a20e041a4826f068a0cbc11180c5069a00f42c581a70a5a0e1435041a793f2069c1668a2286930be43ff87ab0552)) (q (ReplayFast.packedGroup 6 0x2d2c2c5852d16ca14745df87b880c32efc0304083987e1a1a03fc01b00fe0a040c5407f807e006c0208285010624041a1834d0b12162c296851f01be02ac213834300fd02ae1a1826d04c20d342c5852d0e061db41288c47155e042c57e807901662e6c0de80aa80ff1aac03f880c81bf0d342c5852d01bd020e00d803f050a020c1a1834d0b162adc5dd822908da0434088842700ea1f9a088c34d0b162adc5dd846d0b22145c1148aed037a01d409e410d86860d342c585890a3e14b411586bb00fe213a041c041003600fc1428427101e2b9c0a980830ac614b414386f68107098457682eb0ec606f406c80d504ed01d617080a5171d00fe01f801b008204341a1834d0b1614b42c4857b00ea020c5b28c1d0d82034c27f8b4903721b52041c343069a162c28f852d0b121a3403f879c80eb0d0c1a6858b156e14b403a8b650ad21b7203acbbf0f4500fe01f80830036010408b8ae700ea073c3a340758502134c088816900e90446130858d0e8e042c0884117977e006a088cbbd02b9020e00d8041021a0d0c1a6858b0a5a2efc041410d977e22fa06fc85f034a1c0a01fc03f0036010406f801b038e173c1a1829b069903b655b852d04050296269826116fe05ac08b821b15cd00fe00d803f06860d342c5852d014a2f2201fc01b008200fa06fc49d04f62ee445f40a58a06020e41981a50db501fe07482ff075a086405d8134807f0a1445f401b807e006c02080a500fe033c5a5858b0a5a08a4076407f8082006c01f80a500fe0d0c1a6858b0b222adc28b80830d3215a41c587070d5a134406f81df04c62dfc0b7868509020ba459640df84561afa041c03f00360104052807f06860d342c5852d06d501fe37d87c502220aa45b284d1102214b413c858b00fe077c1318b7f163205bc07a821b06a20be446b890300da073421c80130282292c04140a5814a0d6c067834305be0d342c5852d04a20eb408680df04d6222206fc251069a162c2968afd045206f424080df0e7d0436128834d0b160984086826b05ce226c0e28aca821b0d342c58afd045206f409e889a819f08a444740a5814a033c1a181df040e05d408d8151069a162c296810c82370d342c58ab703d205d40c2834d0b1614b41308aaf016607ec0858376819f1bec06780d11209033e13c80cf05f2235c48180f503a6035406c876700560e0a067c23711ed029603f8343069a162c296822b071e1afa03fc22b10b100fe00d803f014a01fc0208b4d0b162adc2968063091e1224067811b16ca15a40d786790d9a0f5424081ee82372d342c5852d0499033e5a685910a2e162c29680630912033c08d838b16ca1aa40d3868082372d342c5869502621ee2067cb4d0b22145c2c58ab70a5a09bc01e841d00c61224067838b17ea2d942b481bd02561204282811b098504ae35581a70d05033e0ef80630912033c09581df169a164428b826f007a10742c58063091207a45b98283037a07042a885b7025a069c33a8715030e08e4160412d96e62d342c58ab700c6122c3bb86871776137409883ed08ed033e0ef80630912033c095c2630902141460981fd098613045ca832a819f2d342c58063091a122c0f48b73019e1a5c09887ba819f09bc01e841f068a033c09583d5009e19d2095cb4d0b162adc1378bbb09ba033c1f683d508ee180c09540ad8a120c4201fc0a50036010401f832504521b1c5b2852d02a900fe03f801b008202b401f410d955e02cc07340ad84c6077c13c80c701e900fe01f8063169a12242c5852d156e04b40d387650ad21c3a01fc345015a158c2b2852d0abe0d3c0778b65007e1f0a077c691029e1be2056c34507161a443e1804f0f69029603f801b0082029405680ef00c6123c5a6858b176a14b439d86cb039e120406f40ef976a0baa056c0a500fe006c5da8b4d0b1614b405680e703e21a02052c07f0036010405280ef05d6018c5a6848f0b22145c0a581bd039e144439e40ef80fe006c05280ee81e32f8458940ef969a164428b826f01de03c40de81cf16220a0a078cb4d0b1614b4031848903be0984381876d04a203c413c8ba100f22e8c20a810c81df2d342c885170b162adc129851102ae2eec0de83e708da113459b8680814b01fc00d804101de02940e9814b969a162c031848f027a1b340988886827b2adc1298bbb09ba11b41f38b37089a19e2052c0ef00c6123424581d303be2d342c885170b1609bc01e841d00c6122413080a5029609e40e18ba115de2e8c393813d048a0b2a0a5cab704c205d412985111776137417a81c108da0fa41f685510596177418b40a583be018c2448197174202945cc814b0595029613c80a515dd03be077834504522234363804f110505562c58b4c829711ec19c40ef969a162c0e98ab70a5a077c13080ef021607f40fd846d01662eec55786f881df09843b282f50cf901fe00d8041029608ac0aa807f0d762d342c58131060501fe5a6858b0a5a09bc01e807f01dd046e0ac832a81df2d342c885170b1614b42c485d500c6123c1a280ef07162d94357869b023619da077c68902621dfa03fc5050812074c0778b03065601fc1c2869a82ab08ac5a6858b0a5a0c2435b83ad1095052e00d80410456052c283885f169a08ac2c58ab700c6122412984db08da130c260873107b20caa0a5c01b0082052c5a685910a2e) (ReplayFast.packedGroup 6 0x14b4623802900f602d4029841d16ba006a029c1a9035603e402940a396e62bf204cc1230001024e1a081488113023420582b7020d02060b98267049101a64ec89da80cb01b4034801c805f00bc0328080810702a458f4081810600bc04080d10e71020e01780810216073c2408b8f1586028c04482ca80a7014c04c8092810300bc040840903a6141458180c505f6020c41888ab116a227c377828d1459020e040802f0a0a0454236840903a62c0c11586b91086213441d851d01760a34069852e810303b44624065811a104a017c0c700ca00bc030c341080e051a017c02f00ca031c3d0806101bd00be063806500c200bc07388aa805f04b4017812f010208a445a40818102096c01780bb01d614ac2bd8083018e14140328b3f08020fdc240813117ba0bc406083c7098104c611488bc81070d1c041412f805e08a436c402f818e14140328149066a2cfc1f3806110ce1b24017855b0fc904b606380650442018444a8229119104a60e684390369005620385050682138423c840d18422c140cc808b002a114a003c3410a0a101c2708479175208d420682e302f6001c01240e397ee0812032c065025208ac03280e28253170441841038a0a07341a08407081a040c2704065825201943a2412b837e1c92094c06504561cba032c0c70a0a0192063c0c7118904461688c38821f0d0409440ef84fa2d44168810f015d029626785d50a9a156405284ec81c7089c43340c781de031c07188e90682045a063c0e311d20d04088812b0252031a095c1111122038c4748341044a2a5442d411181c623a41a08c1d022104a608d8146824b274c08dc12f16b9045e1978b5105a20bdc06c80d5040a175c6058ae5052e003a088c27901ea0b4417b80d901aa081409789d2821b0b44086410f86460cfa057c2d101ea02bc19f410d97ee03c65ae812f055e03c207dc34109a20b445ae8bf7055e0814571820f06020de2078c20513a5039e114887a81c703bc3e386fd01e224241378b650a56175413c822b10b6098c24081df01ce09fc60988fd160e0d1c071835881e33074077c229112103b6115885a81bf08a43c840d38aee0c3a030c50500c1031e42d8225112102b613d8aef06b2050c27e407582d614e2020c0fb01fa1562016c10b15860d940168216803702ac026801b00820d0c03a80d309fe2d242448b4b0b1215ec5608229114d01d602080750036219436282511696162c29683ad10ed02ae055804d003608a45df88ac8157006c03a80411696162c55b852d012e013443f88650d8a2eec557846d0166080439b8113030221f2020c07500360104055409780ea006c0208097015a09a441540ad80761b1411286d2814b12240ec4097812e22a203ac04d183a006c03a80c70dd101d6020801b009a01d45a585910a2e037c06380a5115e1d6424e8063034e02b2052c58b014a22b42c885170f5e0e2c401849d034e1d5a052c1df014a098407640df8082006c02680751696162c29681a5108a031e2e7804c80eb2efc471406383be01d4170816d174211ec0cd404d8036018c02688ee80c70134031801b008202ac43e8273091e30ea055c0f11151018e07780ab009a006c13c80df04c6077c068815b018e043c03140df80362d2c2c5852d01be08ac42240ab8082006c02688e3169616242ea81950b1614b408680ab10f9043637588af0a3a2372055cab7115a1ba414f822b01562eec42287af08da0002078c22910f103be00d804d0082238a056c7b10716201204bc22b1081013604b801b0082013405686e50dda018c24786c50456141435a8bb500c102b6020801b012e01340568b4b0b1614b455780b3034a147441f80e7030502b64738345045621042828bb500c206ca026c29f009a1b9437686eb1696018c0ab81290b16164424783e7037a2adc28b822b0d8a136c33d86b508da072c59b86a307161a3a026c0ad1696162c2c8852d0a2e14740d2822901de2124440804d0f660e2c40381cb0eb503be14f8b4b0b22145c114858b0a5a069428e8ab7068609bc0318afd007a122c24681bd01de03c443f813d028903c655b826f007a03bc02680f10f621d641c581cb100903c6137803d02ae02ac26d83dd0c520c72026c261009a2372077c63d108e055c26d83dd063902b647388e5068a013c46d40ab84de0d1457e8b4d02ae162c2968132812f02ac00d8b4b0b1614b404b80df176a056a04bc0ab1696162c55b852d0b1217542c8801b01de07a432788b10da622bc0ca80e904be2d6c018853f0b46219405a837d08da09e4026800104721e6c0bb83eb012e176c3f74097899e09d404b855d0916123405640ef81562d2c2c5852d0036037e0be86d28157006c02088a88107034c2478ac080ff073421c813e80cb0f540ea845b08ba0aec2008101098211e456d812480c3098c2408b3f03be10041fb8beb0202019201fc2c506550006130827903be0d5460981fd17462e84000810101e1006e01f801b008201fc030808309fe2b7c5e4838101560d0c1a685910a2e0e2c1c840ab84521b1a041c06100fe00fc00d804109fe082c56f8bc901062d2c2c5852d16ca0992041c32505520a22030c07f007e006c020806101560d0c1a6858b0b222adc28b822906e22f2424e85031702110c041838b0d2902ae07786a504522dbc363406180fe00fc00d804100c2))) (q (q (ReplayFast.packedGroup 6 0x140c0f484d305022bcc2e685cf16922b9c214803d00650096115806500e207a4012407180ca00ec45f811f11950196115801b01e6018e36e80bf0da9017e608801a80bb0d042688c2105a20abc0714059944204a2027c22b0011012e11588ce809308ac45d403d8816067404440338022079c0404025916e3064419402180121f6200fc08500e9004e28181cd086e2c6c2498032801f233c11988c2800b09bc01e4003803607a40048ba703d2002402f8adf03d20024010827f03be017c16c827d032e004c04e809f00962d445ae843d035a003c2c18aef003e0a5c15a849702020d741b9811d000a04240018212800b14dc29e8b6b0ade00141488a0c800727f453089d500062942009c1e9001209f401081df0a3609fc5a880d50b0608140258012804307a4004805903d2002402f8049039200841ec83cb004a0cac02e84c30956013c031814d17960802031c1e304fa06c411c8b51160e07fa027c1e9009e002202ec3d103d201cc004404f8116013a012c3d103d200245ee8064804301240f4800900be072413e806100c6008426484c106561224037838302c604dc07a807903d2002413e80cd00ba092c11c8187083a00941a182c9063100960128345019e272a012c34d0b12162c2ea852d09d60a62010c1c900c2024c241847b004201c409c817109560094263832b00de04dc26b838302ca021c0fb84a680e3058c0af809b00de3102031c27d01ea036c06b82db040a012a030c06b00e101260f4800900b2017c0f4800900ee2d44024806100162c1c0314061854a0c7c06440498992130419080490016018203bc1e90012120c039c47b00cb07b45ae406396860802030cb0701c9017e0f48009182207a400480530a0d017602e8aeb03fd014e268805280bb090c02e405984fa07140b48261038602345c281f88043008460640538682045c077404f83920a9a025c16f05a501261b1835f095500ce22c845b078e025200ac4d1068203ec086401380ca0282004c00900261fdc5df801300121f4c02680610ff21a7c3fd8345009e1fc2009c013001220cc00a8bf90035005600980091066004c004804d106e0d1400a882d106a013c35840138026002400d8b5d087e0a0407a805f0476134c0198261011a012c03180490b0a02bc005805906de0ccc5838ba501fe2a8c107404997ba0dfc03b4033803603cc5df80330db6232c45f8045116d00ce00d8b5d087e0a0407a805f04762efc5fd8bdd01ae0c7c1bf820f040a020c5d78048805304841a640138012004c02680230dbd004e039804d0012004c011c2750189004e46688cf16ba10c417288bb008a013c05d8b5f11860cb42978bdd0aee066404a830b079a0a2c3a581130731002600980090d36004c00480230fae2d2c568838480470cbc1ce40098026025c00480f3004600240098bf90d75008e004801317f2008c42f8855008a213a011c32f034500260268009002609b45ae80b50d7d0026026826d001209440098b5d083a00f442c8b4b15a20da2004c009068213441688bf7055e03c41028c20801309b400982a516ba10740148023011a00cc08d836105da172405081bd039e00241824033811a102c620810680471dfc3c18785068a013a009c01b0046014c0098033050203d4066880f169616242bd8241101500ce5df8013802600cc13c811b01ea2d741d7805f01aa1614222820507c60bb429c8297043500ce0198b5c80272d740198b5d08560b9413c81df01ea160c06a80d907a6081404784c509820b1c009408f82c20a5408040538046023c029828116ba2fec07a823b055a0abc0fa829d06fe2f74102820f01062ebc03b804983ae0284024820080ef0ab40f980768107020c17683870989023e01185cd00a72d741978033883a0b9c01e81da8047008c019826309fe032c00d4033815600cc5df809900a6018c1ca405380c60234029818880ef023404780768133018c05e4033977e02ac04c803304da02a405183430ded02a60df8694813300cc058828105a203d417b805f0bae02641a188f304da02ec0548305093a035405681bd040a0e0a04cc26d009e026412340b184da02c412882830ac614b41238343064d02c60df87cc815309b405d8271060902660df87b8806702c424d8bdd050203d421f843b041e0dfc18f803307a21312019c28101ea036c06b8205016210fc21d837f054a075c050804900660802011c02300e701cc087801a80e7098c00d834103762fa2029c1cf0059008e029807300461c1c05486fb169608a42c580990d9d02a613f82de8047006c039805304da008c063404b82d60b4a011c08d04c22d741d780a90a0e046c092836104b2111402582ed066e06f40b6802306ae2dfc0e8846d05420afc1b682a5176212fa054c08d0151031e47d851d0a5a08a42c5839b1696241205ac41d007902a620581d305da0d242e480a080e709b406280aa80a702a400d8b5d00a6107434a826d071615842ea820d0e09014e1368b5d083a014c01e869880a710c420e826d071615842b285d50abe08345a586fb04fe2f740cc83cd0d0a07540898ae0805309b40df816707160c142b085630a9a02d42968b2f188e01cc0148052818b00f4060c41d16b902a600d80a904da2d7420e803d0f9e03043e280450f79030613f8312815309b40df816707160c142b085630a9a) (ReplayFast.packedGroup 6 0x140ea81cd010a09b400c82830ac614b428e800503aa017a021c06303aa0012014c02f001e039c04982a901bd006e00d8051005100f60ea8382806701bc080402784ea029200ec0f10105005603580670039001e00382cf0029004620e8c04801700345a880110656002c00281cd005e072c5d38439038600f2008c00500b2009c005c011001600140e68ba70872070c1a580910705009e00283d3039a00cc0368027014100ce00280d500fd0056055800d0452005406781df04f2160c07a4031810208ac0434003800600c4032402d820e003a00cc25304ba0232002c0a9003200140248098800b010c07280a903be2f140588005009605fc0458051008a00b41378c11006500b605480e503be2f140588005009605fc0458051008a01ec60881df178a02c40198347018213c2002c0a903be09b403d802d091212740028032805b014c13c8aef024e2c4c06c80d5015209b4072802d0116014402b81bf02ce01142a680c1035100b6086802b005901ee07285d90baa0b0402b82610115012611580a8807b01dc041805f00a20172011c26f04da008a00ac10b002900c605d80a2802f08ac04b400d801a0cbc00b822b0452034200bc031002e038400c810e8063173400bc00d065e005c00cc2290079005e00b832f178e00641668b9880330cbc0764017802e0cbc006822901da036c01e83d503aa09f421c89cd00c20b6a00bc02f001a00e419780ef03d202cc04f80c9019602240cb802f16e601242b085630baa15642968ab70746005c06980ff00320304034401781f22d6c018853f0b46029c05b837d08c2005c04a81dd07d60c5200bc0f90032107c18380170b5201ec03e83f481970034197816701e5032601780ca813f08a40644089801a0cbc0cb80b3013e00bc5b980ef0092158c55b8089177613741be80d701fe01a206bc4610092158c29685610a9a03f407781e916b6029c06b8421083e0c44114850881af06a40df80f28113003419780490ac614b42b0854d16ba10740d481bf011201d2059c0e9015b08a4069409f805e2dcc01c80ef0ab21584024c38b01f500e626784cd004900d604f8073018e3064007400d865e0334017800f021e00ec0398111009200e4006808d02ce107412f80c701d209cc26783ad0a5617542ac820909d90036157801f021a0034015801d014201ac040400d803e0434054803908621074017800f00e6043c01d832f019a09cc00680d705b608f411a823f0b0e02cc01a8b5b0a620f9c295846d031a175427682270912027c1a9811880730cbc0888049015201cc017800f16ba0bdc15782d7059a02b40868105020603d411e8235047e00e42c380b3006a0f9c22b84bd09620a7201cc10d0056007405080390325040e086831f0a5102b6056802f0206003a088c0a9005e003c21c81b7174e041a087c5cd015102265af8088819708a4065410d83a6073c02940e5805e0392085c22b015504260178092820f02b4081c08d00a201ca080c3d703aa058a07fc0df00ea01340a7807281f70234079c2290129000e00186ee81e3000c095402f800600ba077c003184903b6001873881d7000c3ba40e780062052072c003120d038e00188ea81bf000c37f40db80061f92069c0030d9103460018820819f000c43740cd8006219a065c003112503260018894818f000c45a40c5800623e205fc0030f7d02f600186f48173000c47040b5800622f2058c00311f902be00188fe815b000c45540ab8006227a054c0031189028e001884c813f000c41840998006216a04bc00310b9025600187908127000c3e4408f80061eb2046c0030f41022e00187c68113000c3db408780061cba042c0030e49020e00187108103000c3a2407780061daa03ac0030d2501ce00186d880e3000c380406980061b9a032c0030d71018e001875c80bf000c33f405d80061d52029c0030ed1013e0018800809b000c353404b8006204a024c0030fe9011600188e88087000c37e403d8006224201dc003119100ce00189088053000c47640258006242a011c003102d006e00187ca802b000c41d400f8006231a004c003182e1e02003c069000e2a6415c8a90800f0af46274005868e13da001c003002a001c1a2802304be00a400d800f16ba1074002882c800f003c00a80230012001c41b802510b230bc1ad4025800e01144294023804a006c0078023106a030400240258012006c007800700a6218200ac009002a2e9c00d4015801e1aea009c46d0619003e00780230025003e0078023002a02fc11380071111008e00d80530011003e011800f00270d14012834c801f008c0098009017230bc115800e8047006c1a08009022e006a009c013000e002400d81030e090056003804a8027001c37980bf0e0d003e00388bb001e20da004c03b000e013400a8023001200cc02e8012802b008c003804d001200ec08d8015002708ac0094015800e013416884d106820cfc17e8015022220243f986a50516010a01dc023001200ec115869e804b162c29681a50456018a011c007009a008c0048025000e0134004803d0092069405c852f0aee08ac46788bb118613441a0805d02360aca024c007009a1bec383801580ba005201ec007001200ec02786de806708ac3f94025800e02fc024401380121fe405f87f0800f017c00480250036004c00d8025000e)) (q (ReplayFast.packedGroup 4 0x3a413c800b0036024c01280e7005206fc1c5816701c615845ae841d004d006e005802304f203d406a80d9000a00340ef801f003a00ac00d401d96620a3c03c801d006300f42c1402b800a09e407a80d901aa007c005800d03d20f9c015801d006201440df804e8063001413c80f501b2006400680bf068e0f5422b841d09e217642eb852d172600f2015c25101d20a0c1ab80430ac2158c1be80410a5a0eb4015808f017e0fa402d82108057094414185630a5a0eb4074856100820d5c1be805107d6059c05c855904221184023401f801600640068b5d040a175c050803d0586007417782ec802b09e400a8019003e03d406c80d5043600ac01b80a0802b09e400c801f01ea036406a802b014200540184043809e118c075401180e602b40088075003e006413c80f501b2035401580a1002a017a008c073008601c4137802f02ea002c02680ff071601a42b085d5001a2d7400880bc8087010c06980458b9e0012021c22900e500660218005039a075400c8049008a02140a7805c8093043400281d50105011600281d50101006600c8043805e003c08680930086037c28e852d00ee158c0e4838b01cd00660218045003214d45af80728033010c08680190ba613741f380450af201cc05d809d05da0a2c0068c1f016901160de810d0086) (q (ReplayFast.packedGroup 3 0x8a406d85d70a51004600080cd016a03dc063400f813e00ea004c00101d9001e00080ed07aa0012001cbbf0009000600280070002136401a800b000e000c000801109b208ac5ad80210a5a14d42b185d3002a0e2c004400780021364003801d0101001e13c80f50032077c09d8011000213642668bbf04f2037406a83d500c2030c02a8007065600f4102801b0059001e00c83d500c2030c5d7800f013608141518006801f077c0184001805e003c062801f002214742978577002e09fc0008013015d005e0178017001d007e0848011005e031400580e7177e009413a800f037e110428e401d802a011401c801104a2) (ReplayFast.packedGroup 1 0x203b4000800300160064006803e8007000400582cd0012001c00180050002002c00c803302c6019c007800d0022))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17877 : (runProg 6 (evenMask 217) (s17877,get4 s17877 0) p17877).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4125 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h20 h28 h44 h46 h56 h64 h72 h76 h79 h80 h99 h103 h104 h106 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u103 (R u79 (R u72 Z335 72) 79) 103)
  have u8 := (R u72 Z353 72)
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u78 := (R u80 (R u79 (R u72 Z805 72) 79) 80)
  have u96 := (R u80 (R u79 (R u72 Z811 72) 79) 80)
  have u112 := (R u80 (R u79 (R u72 Z812 72) 79) 80)
  have u92 := (R u28 Z1413 28)
  have u29 := Z1466
  have u93 := Z1467
  have u35 := (R u99 Z1765 99)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u109 (R u103 (R u79 Z2423 79) 103) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s17877 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5554 u112 112),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1357 u92 92),(R (R Z7100 u44 44) u71 71),(R Z1357 u92 92),(R Z1357 u92 92)⟩,Z2771,(R Z4187 u78 78)⟩,⟨⟨Z267,Z5679,Z267,Z267⟩,⟨(R u93 (R u79 Z1595 79) 93),(R Z7667 u44 44),(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,(R u124 Z2985 124),(R (R (R Z5084 u20 20) u56 56) u78 78)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5858 u56 56),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R u109 Z2121 109),Z3292,(R (R Z5186 u78 78) u112 112)⟩,⟨⟨Z1119,Z6436,Z1119,Z1119⟩,(R u49 Z2530 49),Z3733,(R Z5438 u112 112)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5593 u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1411 u92 92),(R Z7207 u104 104),(R Z1411 u92 92),(R Z1411 u92 92)⟩,Z2805,Z4322⟩,⟨⟨(R (R u72 (R Z402 u71 71) 72) u104 104),(R (R Z5713 u56 56) u96 96),(R (R u72 (R Z402 u71 71) 72) u104 104),(R (R u72 (R Z402 u71 71) 72) u104 104)⟩,⟨(R (R Z1762 u97 97) u106 106),(R (R Z7811 u64 64) u104 104),(R (R Z1762 u97 97) u106 106),(R (R Z1762 u97 97) u106 106)⟩,(R u124 Z3034 124),(R Z5105 u78 78)⟩,⟨⟨Z932,(R Z6004 u44 44),Z932,Z932⟩,Z2225,Z3375,(R Z5331 u20 20)⟩,⟨⟨Z1158,Z6564,Z1158,Z1158⟩,(R u49 Z2579 49),Z3795,(R (R Z5459 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5619,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1492 93),(R (R Z7382 u44 44) u64 64),(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u103 Z2832 103),(R Z4443 u106 106)⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R Z5741 u96 96),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,(R u99 Z1847 99),(R u124 (R Z3100 u92 92) 124),(R (R Z5127 u78 78) u96 96)⟩,⟨⟨Z980,(R Z6108 u71 71),Z980,Z980⟩,(R u109 Z2363 109),Z3501,(R (R Z5363 u20 20) u96 96)⟩,⟨⟨(R (R (R Z1224 u8 8) u20 20) u56 56),Z6668,(R (R (R Z1224 u8 8) u20 20) u56 56),(R (R (R Z1224 u8 8) u20 20) u56 56)⟩,(R (R Z2652 u20 20) u60 60),Z3861,(R Z5495 u56 56)⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z5652,(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨(R u93 Z1531 93),(R Z7556 u64 64),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u49 Z2902 49),(R Z4551 u96 96)⟩,⟨⟨(R u12 Z567 12),(R Z5802 u112 112),(R u12 Z567 12),(R u12 Z567 12)⟩,Z1937,Z3205,(R (R Z5150 u78 78) u106 106)⟩,⟨⟨(R Z1039 u92 92),Z6228,(R Z1039 u92 92),(R Z1039 u92 92)⟩,(R u113 Z2507 113),Z3614,(R (R Z5401 u20 20) u106 106)⟩,⟨⟨(R u93 Z1286 93),Z6876,(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u113 Z2714 113),(R Z4130 u78 78),(R Z5525 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5566 u106 106),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u28 Z1364 28),(R (R Z7129 u71 71) u104 104),(R u28 Z1364 28),(R u28 Z1364 28)⟩,Z2775,(R Z4262 u20 20)⟩,⟨⟨(R u72 Z285 72),(R Z5692 u106 106),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z7680,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z2999,(R Z5089 u78 78)⟩,⟨⟨(R Z907 u20 20),(R (R Z5865 u56 56) u112 112),(R Z907 u20 20),(R Z907 u20 20)⟩,Z2156,Z3317,(R Z5314 u20 20)⟩,⟨⟨Z1140,Z6456,Z1140,Z1140⟩,(R u113 Z2551 113),Z3758,Z5444⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5598 u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u28 (R u12 Z1419 12) 28),(R Z7237 u64 64),(R u28 (R u12 Z1419 12) 28),(R u28 (R u12 Z1419 12) 28)⟩,Z2815,Z4333⟩,⟨⟨(R u65 Z434 65),(R Z5719 u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u103 (R u99 Z1798 99) 103),Z7844,(R u103 (R u99 Z1798 99) 103),(R u103 (R u99 Z1798 99) 103)⟩,Z3044,(R (R Z5111 u56 56) u78 78)⟩,⟨⟨Z953,Z6020,Z953,Z953⟩,(R u124 Z2276 124),Z3390,(R Z5339 u20 20)⟩,⟨⟨Z1170,(R Z6612 u104 104),Z1170,Z1170⟩,(R u113 (R u99 Z2604 99) 113),Z3810,Z5471⟩⟩,⟨⟨⟨Z88,Z5624,Z88,Z88⟩,⟨(R u93 (R Z1499 u77 77) 93),(R Z7500 u64 64),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,Z2871,(R Z4470 u96 96)⟩,⟨⟨(R (R Z510 u78 78) u106 106),(R (R Z5746 u96 96) u112 112),(R (R Z510 u78 78) u106 106),(R (R Z510 u78 78) u106 106)⟩,(R u99 Z1854 99),(R u124 (R Z3104 u92 92) 124),(R (R Z5133 u78 78) u112 112)⟩,⟨⟨Z1016,(R (R Z6140 u71 71) u104 104),Z1016,Z1016⟩,(R (R (R Z2456 u44 44) u46 46) u64 64),Z3527,(R (R Z5371 u20 20) u96 96)⟩,⟨⟨(R u72 Z1233 72),Z6681,(R u72 Z1233 72),(R u72 Z1233 72)⟩,(R u124 Z2662 124),Z3874,(R Z5501 u112 112)⟩⟩,⟨⟨⟨(R u72 Z174 72),(R (R Z5659 u56 56) u96 96),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1553,Z7576,Z1553,Z1553⟩,(R u113 Z2934 113),(R (R Z4655 u106 106) u112 112)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z5807 u56 56) u112 112),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,(R Z1971 u104 104),Z3209,(R (R Z5161 u56 56) u78 78)⟩,⟨⟨(R u93 Z1070 93),(R Z6268 u44 44),(R u93 Z1070 93),(R u93 Z1070 93)⟩,(R u113 Z2512 113),Z3620,(R (R (R Z5408 u20 20) u56 56) u112 112)⟩,⟨⟨Z1307,(R Z6970 u64 64),Z1307,Z1307⟩,Z2742,(R Z4142 u78 78),Z5530⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5576,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1375,(R (R (R Z7151 u64 64) u71 71) u104 104),Z1375,Z1375⟩,Z2779,(R Z4277 u20 20)⟩,⟨⟨(R Z298 u78 78),(R (R Z5698 u56 56) u112 112),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1735,(R Z7748 u44 44),Z1735,Z1735⟩,(R Z3023 u60 60),(R Z5096 u78 78)⟩,⟨⟨Z923,(R Z5960 u71 71),Z923,Z923⟩,Z2189,Z3325,(R (R Z5322 u20 20) u112 112)⟩,⟨⟨Z1145,Z6476,Z1145,Z1145⟩,(R u113 Z2555 113),Z3764,(R Z5449 u112 112)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5603 u96 96) u112 112),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u29 Z1477 29),(R (R Z7277 u44 44) u64 64),(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u103 Z2819 103),(R Z4378 u96 96)⟩,⟨⟨(R Z455 u77 77),(R Z5724 u96 96),(R Z455 u77 77),(R Z455 u77 77)⟩,(R u103 (R u99 Z1810 99) 103),(R u124 Z3083 124),(R (R Z5116 u78 78) u96 96)⟩,⟨⟨(R Z959 u20 20),Z6052,(R Z959 u20 20),(R Z959 u20 20)⟩,(R (R u45 Z2312 45) u46 46),Z3455,(R (R Z5348 u20 20) u56 56)⟩,⟨⟨(R Z1195 u71 71),(R (R Z6625 u64 64) u104 104),(R Z1195 u71 71),(R Z1195 u71 71)⟩,(R u113 Z2614 113),Z3825,Z5479⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z5636 u106 106),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u29 Z1503 29),(R Z7530 u64 64),(R u29 Z1503 29),(R u29 Z1503 29)⟩,Z2884,(R Z4518 u96 96)⟩,⟨⟨(R u12 Z520 12),(R Z5754 u106 106),(R u12 Z520 12),(R u12 Z520 12)⟩,(R u109 (R u103 Z1899 103) 109),(R u109 (R u93 Z3141 93) 109),(R (R Z5138 u78 78) u96 96)⟩,⟨⟨Z1022,(R Z6156 u71 71),Z1022,Z1022⟩,(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),Z3546,(R Z5380 u20 20)⟩,⟨⟨Z1240,(R (R Z6741 u44 44) u71 71),Z1240,Z1240⟩,(R u124 Z2669 124),Z3878,Z5509⟩⟩,⟨⟨⟨(R Z191 u76 76),(R Z5668 u56 56),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u29 Z1564 29),(R Z7614 u44 44),(R u29 Z1564 29),(R u29 Z1564 29)⟩,Z2953,(R Z4714 u56 56)⟩,⟨⟨(R (R Z695 u16 16) u46 46),Z5816,(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,Z1975,(R Z3235 u64 64),(R (R Z5176 u78 78) u106 106)⟩,⟨⟨(R u93 Z1083 93),Z6356,(R u93 Z1083 93),(R u93 Z1083 93)⟩,(R u113 (R Z2521 u97 97) 113),Z3691,(R Z5420 u96 96)⟩,⟨⟨(R u28 Z1323 28),(R (R Z7015 u64 64) u104 104),(R u28 Z1323 28),(R u28 Z1323 28)⟩,(R Z2755 u56 56),(R (R Z4162 u78 78) u106 106),(R (R Z5535 u96 96) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5587 u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1407 u92 92),(R (R (R Z7157 u44 44) u64 64) u71 71),(R Z1407 u92 92),(R Z1407 u92 92)⟩,Z2783,(R (R Z4297 u20 20) u56 56)⟩,⟨⟨(R (R (R Z325 u8 8) u15 15) u39 39),(R Z5704 u56 56),(R (R (R Z325 u8 8) u15 15) u39 39),(R (R (R Z325 u8 8) u15 15) u39 39)⟩,⟨Z1754,(R (R Z7797 u44 44) u104 104),Z1754,Z1754⟩,(R u124 Z3030 124),(R Z5101 u78 78)⟩,⟨⟨Z927,Z5989,Z927,Z927⟩,(R (R Z2214 u35 35) u44 44),Z3351,(R Z5327 u20 20)⟩,⟨⟨Z1149,(R Z6544 u44 44),Z1149,Z1149⟩,Z2574,Z3773,(R Z5454 u96 96)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5610 u106 106),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u93 Z1486 93),(R Z7325 u44 44),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u103 Z2823 103),Z4422⟩,⟨⟨(R u12 Z471 12),(R (R Z5736 u96 96) u106 106),(R u12 Z471 12),(R u12 Z471 12)⟩,Z1831,(R u124 Z3090 124),(R (R Z5122 u78 78) u112 112)⟩,⟨⟨Z969,(R Z6076 u44 44),Z969,Z969⟩,(R u109 Z2322 109),Z3489,(R (R Z5358 u20 20) u112 112)⟩,⟨⟨(R Z1199 u71 71),(R Z6648 u44 44),(R Z1199 u71 71),(R Z1199 u71 71)⟩,Z2628,Z3847,(R (R Z5490 u56 56) u106 106)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5642,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u29 Z1507 29),(R Z7543 u104 104),(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R Z2890 u104 104),(R (R Z4535 u96 96) u112 112)⟩,⟨⟨(R u79 Z555 79),Z5788,(R u79 Z555 79),(R u79 Z555 79)⟩,Z1924,Z3158,(R (R (R Z5143 u78 78) u96 96) u112 112)⟩,⟨⟨Z1031,(R Z6204 u104 104),Z1031,Z1031⟩,(R u49 Z2497 49),Z3589,(R Z5388 u20 20)⟩,⟨⟨Z1254,(R Z6841 u44 44),Z1254,Z1254⟩,(R u124 Z2674 124),Z3882,(R Z5516 u112 112)⟩⟩,⟨⟨⟨Z247,Z5674,Z247,Z247⟩,⟨(R u93 (R u79 Z1591 79) 93),(R Z7629 u64 64),(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,(R u124 Z2973 124),(R (R Z5076 u20 20) u78 78)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5845 u106 106) u112 112),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z2041,(R Z3260 u111 111),(R Z5181 u78 78)⟩,⟨⟨Z1107,(R Z6420 u104 104),Z1107,Z1107⟩,(R u49 Z2525 49),Z3715,Z5431⟩,⟨⟨Z1353,(R (R Z7052 u64 64) u71 71),Z1353,Z1353⟩,Z2763,(R (R Z4171 u78 78) u112 112),(R Z5540 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5555 u56 56),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1358,(R (R Z7106 u64 64) u71 71),Z1358,Z1358⟩,Z2772,(R Z4253 u20 20)⟩,⟨⟨(R Z270 u8 8),(R Z5687 u106 106),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R (R Z1630 u16 16) u64 64),(R Z7668 u44 44),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,(R u124 Z2987 124),(R (R Z5086 u20 20) u78 78)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5859 u56 56),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R u109 Z2122 109),(R u124 Z3295 124),(R (R Z5188 u56 56) u78 78)⟩,⟨⟨Z1131,Z6440,Z1131,Z1131⟩,(R u49 Z2531 49),Z3735,Z5441⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5594 u56 56),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1412,(R Z7226 u64 64),Z1412,Z1412⟩,(R (R Z2810 u39 39) u56 56),(R Z4325 u96 96)⟩,⟨⟨Z406,(R Z5715 u96 96),Z406,Z406⟩,⟨(R (R Z1763 u97 97) u106 106),(R Z7825 u44 44),(R (R Z1763 u97 97) u106 106),(R (R Z1763 u97 97) u106 106)⟩,(R u124 Z3035 124),(R Z5106 u78 78)⟩,⟨⟨Z933,Z6008,Z933,Z933⟩,(R u99 Z2230 99),Z3382,(R Z5334 u20 20)⟩,⟨⟨Z1160,(R Z6568 u64 64),Z1160,Z1160⟩,(R u49 Z2588 49),Z3797,(R (R Z5460 u56 56) u96 96)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5620 u112 112),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1493 93),Z7390,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u103 Z2833 103),Z4446⟩,⟨⟨(R (R (R Z507 u76 76) u78 78) u106 106),(R Z5742 u96 96),(R (R (R Z507 u76 76) u78 78) u106 106),(R (R (R Z507 u76 76) u78 78) u106 106)⟩,(R u99 Z1848 99),(R u124 (R Z3101 u92 92) 124),(R Z5128 u78 78)⟩,⟨⟨Z985,(R Z6120 u71 71),Z985,Z985⟩,(R u45 Z2383 45),Z3503,(R (R Z5364 u20 20) u96 96)⟩,⟨⟨(R (R (R Z1226 u8 8) u20 20) u56 56),(R Z6672 u64 64),(R (R (R Z1226 u8 8) u20 20) u56 56),(R (R (R Z1226 u8 8) u20 20) u56 56)⟩,(R (R (R Z2653 u20 20) u56 56) u60 60),Z3866,Z5497⟩⟩,⟨⟨⟨Z141,(R Z5653 u96 96),Z141,Z141⟩,⟨(R u93 Z1533 93),Z7559,(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u113 Z2921 113),(R Z4606 u56 56)⟩,⟨⟨(R u28 (R u12 Z568 12) 28),(R Z5803 u56 56),(R u28 (R u12 Z568 12) 28),(R u28 (R u12 Z568 12) 28)⟩,Z1940,Z3206,(R Z5156 u78 78)⟩,⟨⟨(R Z1040 u92 92),Z6244,(R Z1040 u92 92),(R Z1040 u92 92)⟩,(R u113 Z2508 113),Z3615,(R (R Z5404 u20 20) u56 56)⟩,⟨⟨(R u93 Z1287 93),(R Z6877 u64 64),(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u113 Z2720 113),(R Z4134 u78 78),Z5526⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5568 u56 56) u106 106),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u28 Z1368 28),(R (R Z7130 u44 44) u71 71),(R u28 Z1368 28),(R u28 Z1368 28)⟩,Z2776,(R Z4266 u20 20)⟩,⟨⟨(R u72 Z286 72),(R Z5694 u56 56),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1712,(R Z7684 u64 64),Z1712,Z1712⟩,Z3011,(R Z5090 u78 78)⟩,⟨⟨Z920,(R Z5868 u112 112),Z920,Z920⟩,(R (R Z2158 u44 44) u46 46),Z3318,(R (R Z5316 u20 20) u96 96)⟩,⟨⟨Z1142,(R Z6464 u104 104),Z1142,Z1142⟩,(R u113 Z2552 113),Z3759,Z5445⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5599 u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u28 (R u12 Z1425 12) 28),(R Z7250 u44 44),(R u28 (R u12 Z1425 12) 28),(R u28 (R u12 Z1425 12) 28)⟩,(R u103 Z2816 103),Z4334⟩,⟨⟨(R u65 Z440 65),(R (R Z5720 u96 96) u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u99 Z1799 99),Z7846,(R u99 Z1799 99),(R u99 Z1799 99)⟩,Z3051,(R Z5113 u78 78)⟩,⟨⟨Z954,Z6024,Z954,Z954⟩,(R (R (R Z2290 u76 76) u106 106) u112 112),Z3451,(R (R Z5345 u20 20) u106 106)⟩,⟨⟨Z1172,(R Z6616 u104 104),Z1172,Z1172⟩,(R u113 Z2605 113),Z3811,Z5472⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5632 u106 106),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1500,(R Z7504 u104 104),Z1500,Z1500⟩,Z2875,(R Z4487 u106 106)⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u106 106),(R (R Z5748 u56 56) u96 96),(R (R (R Z511 u76 76) u78 78) u106 106),(R (R (R Z511 u76 76) u78 78) u106 106)⟩,Z1858,Z3105,(R (R Z5134 u56 56) u78 78)⟩,⟨⟨Z1018,(R (R Z6144 u44 44) u71 71),Z1018,Z1018⟩,(R (R (R Z2457 u16 16) u44 44) u46 46),Z3531,(R (R Z5372 u20 20) u96 96)⟩,⟨⟨Z1234,Z6683,Z1234,Z1234⟩,(R u124 Z2663 124),Z3875,(R Z5502 u112 112)⟩⟩,⟨⟨⟨(R u72 Z179 72),(R Z5661 u96 96),(R u72 Z179 72),(R u72 Z179 72)⟩,⟨(R u29 Z1554 29),(R Z7577 u64 64),(R u29 Z1554 29),(R u29 Z1554 29)⟩,Z2942,(R (R Z4659 u56 56) u106 106)⟩,⟨⟨(R Z692 u16 16),(R Z5809 u112 112),(R Z692 u16 16),(R Z692 u16 16)⟩,(R Z1972 u104 104),(R Z3232 u64 64),(R Z5163 u78 78)⟩,⟨⟨(R u93 Z1076 93),Z6272,(R u93 Z1076 93),(R u93 Z1076 93)⟩,(R u113 Z2514 113),Z3633,(R (R Z5410 u20 20) u112 112)⟩,⟨⟨(R u28 Z1310 28),(R Z6994 u44 44),(R u28 Z1310 28),(R u28 Z1310 28)⟩,Z2743,(R Z4143 u78 78),Z5531⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5577 u56 56) u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1380,(R (R Z7152 u44 44) u71 71),Z1380,Z1380⟩,Z2780,(R Z4278 u20 20)⟩,⟨⟨(R (R (R Z322 u8 8) u15 15) u39 39),(R Z5700 u112 112),(R (R (R Z322 u8 8) u15 15) u39 39),(R (R (R Z322 u8 8) u15 15) u39 39)⟩,⟨Z1736,(R (R Z7753 u44 44) u64 64),Z1736,Z1736⟩,(R u124 Z3026 124),(R (R Z5097 u78 78) u112 112)⟩,⟨⟨Z924,Z5968,Z924,Z924⟩,(R (R Z2210 u35 35) u44 44),Z3331,(R (R Z5323 u20 20) u56 56)⟩,⟨⟨Z1146,Z6488,Z1146,Z1146⟩,(R u113 Z2556 113),Z3765,(R Z5450 u56 56)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5604 u56 56) u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u29 Z1483 29),Z7285,(R u29 Z1483 29),(R u29 Z1483 29)⟩,Z2820,(R Z4406 u56 56)⟩,⟨⟨Z459,(R (R Z5732 u96 96) u106 106),Z459,Z459⟩,(R u99 (R Z1815 u97 97) 99),(R u124 Z3084 124),(R Z5117 u78 78)⟩,⟨⟨(R Z960 u20 20),Z6056,(R Z960 u20 20),(R Z960 u20 20)⟩,(R u109 Z2314 109),Z3456,(R Z5350 u20 20)⟩,⟨⟨Z1196,(R (R Z6628 u64 64) u104 104),Z1196,Z1196⟩,(R u113 (R u99 Z2615 99) 113),Z3830,Z5480⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5637 u106 106),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u29 Z1504 29),(R (R Z7539 u44 44) u104 104),(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R Z2887 u104 104),(R (R Z4526 u96 96) u106 106)⟩,⟨⟨(R u12 Z522 12),Z5760,(R u12 Z522 12),(R u12 Z522 12)⟩,(R u109 Z1906 109),(R u109 (R u93 Z3147 93) 109),(R (R Z5139 u78 78) u96 96)⟩,⟨⟨Z1025,(R Z6164 u71 71),Z1025,Z1025⟩,(R u49 Z2490 49),Z3547,(R Z5384 u20 20)⟩,⟨⟨(R u72 Z1243 72),(R Z6798 u104 104),(R u72 Z1243 72),(R u72 Z1243 72)⟩,(R u124 Z2671 124),Z3879,(R Z5510 u96 96)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5670,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u29 Z1566 29),(R (R Z7617 u44 44) u64 64),(R u29 Z1566 29),(R u29 Z1566 29)⟩,Z2965,(R Z4715 u56 56)⟩,⟨⟨(R u80 (R u79 Z756 79) 80),(R (R Z5839 u56 56) u106 106),(R u80 (R u79 Z756 79) 80),(R u80 (R u79 Z756 79) 80)⟩,(R Z1976 u104 104),Z3246,(R (R Z5177 u78 78) u106 106)⟩,⟨⟨Z1091,Z6384,Z1091,Z1091⟩,Z2522,Z3694,Z5425⟩,⟨⟨Z1341,Z7029,Z1341,Z1341⟩,(R Z2756 u56 56),(R (R Z4163 u78 78) u106 106),(R Z5536 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5588,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1408 u92 92),(R Z7165 u71 71),(R Z1408 u92 92),(R Z1408 u92 92)⟩,Z2785,(R (R Z4298 u20 20) u56 56)⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z5707,(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R (R Z1759 u97 97) u106 106),(R (R Z7799 u44 44) u104 104),(R (R Z1759 u97 97) u106 106),(R (R Z1759 u97 97) u106 106)⟩,(R u124 Z3031 124),(R Z5102 u78 78)⟩,⟨⟨Z928,Z5992,Z928,Z928⟩,(R u99 Z2217 99),Z3352,(R Z5328 u20 20)⟩,⟨⟨Z1152,Z6548,Z1152,Z1152⟩,Z2575,Z3774,(R Z5455 u96 96)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5612 u112 112),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u93 Z1488 93),Z7341,(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u103 Z2827 103),(R Z4426 u96 96)⟩,⟨⟨(R u12 Z472 12),(R (R Z5737 u96 96) u106 106),(R u12 Z472 12),(R u12 Z472 12)⟩,Z1834,(R u124 Z3092 124),(R (R Z5123 u56 56) u78 78)⟩,⟨⟨Z970,Z6080,Z970,Z970⟩,(R u109 Z2323 109),Z3491,(R (R Z5359 u20 20) u56 56)⟩,⟨⟨(R Z1200 u71 71),Z6656,(R Z1200 u71 71),(R Z1200 u71 71)⟩,(R (R Z2649 u56 56) u60 60),Z3850,(R Z5492 u106 106)⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),(R (R Z5643 u56 56) u112 112),(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨(R u29 Z1508 29),(R Z7544 u104 104),(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R Z2891 u104 104),(R (R Z4538 u56 56) u96 96)⟩,⟨⟨(R u79 Z556 79),(R Z5796 u106 106),(R u79 Z556 79),(R u79 Z556 79)⟩,Z1930,(R (R Z3181 u46 46) u64 64),(R (R (R Z5144 u56 56) u78 78) u96 96)⟩,⟨⟨Z1034,(R Z6208 u44 44),Z1034,Z1034⟩,(R u49 Z2499 49),Z3595,(R Z5389 u20 20)⟩,⟨⟨(R u29 Z1255 29),(R (R Z6856 u44 44) u104 104),(R u29 Z1255 29),(R u29 Z1255 29)⟩,Z2677,Z3885,Z5519⟩⟩,⟨⟨⟨Z255,(R Z5675 u112 112),Z255,Z255⟩,⟨(R u93 Z1592 93),(R Z7645 u44 44),(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u124 Z2976 124),(R (R Z5079 u20 20) u78 78)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5852 u106 106),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,(R (R (R Z2053 u8 8) u39 39) u56 56),(R Z3261 u111 111),(R Z5182 u78 78)⟩,⟨⟨Z1108,(R Z6424 u44 44),Z1108,Z1108⟩,(R u49 Z2526 49),Z3716,(R Z5432 u96 96)⟩,⟨⟨(R Z1354 u92 92),(R (R Z7087 u71 71) u104 104),(R Z1354 u92 92),(R Z1354 u92 92)⟩,Z2764,(R (R Z4174 u56 56) u78 78),(R Z5541 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z5557,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1359 u92 92),(R (R Z7111 u44 44) u71 71),(R Z1359 u92 92),(R Z1359 u92 92)⟩,Z2773,(R Z4254 u20 20)⟩,⟨⟨(R u72 Z276 72),(R (R Z5689 u56 56) u106 106),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z7669 u44 44),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2990,(R (R Z5087 u20 20) u78 78)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5862,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R u109 Z2128 109),(R u124 Z3301 124),(R (R Z5189 u56 56) u78 78)⟩,⟨⟨Z1133,Z6444,Z1133,Z1133⟩,(R u49 Z2532 49),Z3737,Z5442⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5596,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u28 Z1414 28),Z7233,(R u28 Z1414 28),(R u28 Z1414 28)⟩,(R (R Z2811 u39 39) u56 56),(R Z4326 u96 96)⟩,⟨⟨(R u1 Z408 1),(R Z5716 u96 96),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u103 (R u99 Z1796 99) 103),(R (R Z7831 u44 44) u64 64),(R u103 (R u99 Z1796 99) 103),(R u103 (R u99 Z1796 99) 103)⟩,Z3038,(R Z5109 u78 78)⟩,⟨⟨Z934,Z6012,Z934,Z934⟩,(R u99 Z2235 99),Z3384,(R (R Z5335 u20 20) u112 112)⟩,⟨⟨Z1165,(R (R Z6604 u44 44) u104 104),Z1165,Z1165⟩,(R u49 Z2590 49),Z3799,(R Z5462 u96 96)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5621 u56 56),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1495 93),(R Z7493 u104 104),(R u93 Z1495 93),(R u93 Z1495 93)⟩,Z2835,(R Z4450 u112 112)⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u106 106),(R (R (R Z5743 u56 56) u96 96) u112 112),(R (R (R Z508 u76 76) u78 78) u106 106),(R (R (R Z508 u76 76) u78 78) u106 106)⟩,(R u99 Z1852 99),(R u124 (R Z3102 u92 92) 124),(R Z5129 u78 78)⟩,⟨⟨Z986,(R Z6124 u71 71),Z986,Z986⟩,(R u45 Z2385 45),Z3505,(R (R (R Z5368 u20 20) u96 96) u112 112)⟩,⟨⟨(R u72 Z1230 72),Z6676,(R u72 Z1230 72),(R u72 Z1230 72)⟩,(R (R (R Z2654 u20 20) u56 56) u60 60),Z3868,Z5498⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),(R Z5654 u96 96),(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨(R u93 Z1535 93),(R Z7560 u64 64),(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u113 Z2927 113),(R Z4651 u106 106)⟩,⟨⟨(R u28 (R u12 Z573 12) 28),Z5805,(R u28 (R u12 Z573 12) 28),(R u28 (R u12 Z573 12) 28)⟩,Z1943,Z3207,(R Z5159 u78 78)⟩,⟨⟨(R Z1041 u92 92),Z6256,(R Z1041 u92 92),(R Z1041 u92 92)⟩,(R u113 Z2510 113),Z3618,(R Z5406 u20 20)⟩,⟨⟨(R u93 Z1293 93),(R Z6951 u104 104),(R u93 Z1293 93),(R u93 Z1293 93)⟩,Z2731,(R Z4137 u78 78),(R Z5527 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5570 u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u28 Z1369 28),(R (R Z7136 u64 64) u71 71),(R u28 Z1369 28),(R u28 Z1369 28)⟩,Z2777,(R (R Z4270 u20 20) u96 96)⟩,⟨⟨(R u72 Z289 72),Z5696,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1723,(R (R Z7741 u44 44) u104 104),Z1723,Z1723⟩,Z3016,(R (R Z5091 u78 78) u96 96)⟩,⟨⟨Z921,(R Z5922 u104 104),Z921,Z921⟩,(R (R Z2159 u44 44) u46 46),Z3319,(R Z5318 u20 20)⟩,⟨⟨Z1143,(R Z6468 u44 44),Z1143,Z1143⟩,(R u113 Z2553 113),Z3762,(R Z5447 u106 106)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5601 u96 96) u106 106),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u29 Z1472 29),(R Z7256 u64 64),(R u29 Z1472 29),(R u29 Z1472 29)⟩,Z2817,(R Z4354 u56 56)⟩,⟨⟨(R u65 Z446 65),(R (R Z5721 u56 56) u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u103 (R u99 Z1808 99) 103),(R Z7848 u64 64),(R u103 (R u99 Z1808 99) 103),(R u103 (R u99 Z1808 99) 103)⟩,(R u124 Z3079 124),(R Z5114 u78 78)⟩,⟨⟨(R Z957 u20 20),(R Z6028 u64 64),(R Z957 u20 20),(R Z957 u20 20)⟩,(R u45 Z2302 45),Z3452,(R Z5346 u20 20)⟩,⟨⟨Z1181,(R Z6620 u104 104),Z1181,Z1181⟩,(R u113 Z2612 113),Z3818,(R Z5476 u112 112)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z5633 u106 106) u112 112),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u29 Z1501 29),(R Z7511 u64 64),(R u29 Z1501 29),(R u29 Z1501 29)⟩,Z2877,(R Z4498 u56 56)⟩,⟨⟨Z512,(R (R Z5749 u56 56) u96 96),Z512,Z512⟩,Z1859,(R u45 (R u29 Z3115 29) 45),(R Z5136 u78 78)⟩,⟨⟨Z1019,(R Z6148 u71 71),Z1019,Z1019⟩,(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),Z3536,(R Z5373 u20 20)⟩,⟨⟨(R u72 Z1237 72),Z6684,(R u72 Z1237 72),(R u72 Z1237 72)⟩,(R u124 Z2665 124),Z3876,(R Z5504 u56 56)⟩⟩,⟨⟨⟨(R u72 Z180 72),(R Z5665 u106 106),(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R u29 Z1555 29),(R (R Z7605 u44 44) u104 104),(R u29 Z1555 29),(R u29 Z1555 29)⟩,Z2946,(R Z4671 u106 106)⟩,⟨⟨(R (R Z693 u16 16) u46 46),(R Z5810 u112 112),(R (R Z693 u16 16) u46 46),(R (R Z693 u16 16) u46 46)⟩,(R Z1973 u104 104),(R Z3233 u64 64),(R Z5164 u78 78)⟩,⟨⟨(R u93 Z1077 93),Z6276,(R u93 Z1077 93),(R u93 Z1077 93)⟩,(R u113 Z2515 113),Z3635,(R (R Z5413 u20 20) u56 56)⟩,⟨⟨(R u28 Z1321 28),(R Z7000 u64 64),(R u28 Z1321 28),(R u28 Z1321 28)⟩,Z2751,(R (R Z4146 u78 78) u96 96),(R Z5532 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5579 u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1402,(R (R Z7154 u44 44) u71 71),Z1402,Z1402⟩,Z2781,(R Z4290 u20 20)⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R Z5701 u112 112),(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨Z1750,Z7761,Z1750,Z1750⟩,(R u124 Z3028 124),(R (R Z5098 u56 56) u78 78)⟩,⟨⟨Z925,Z5980,Z925,Z925⟩,(R (R Z2211 u35 35) u44 44),Z3337,(R Z5325 u20 20)⟩,⟨⟨Z1147,(R Z6540 u104 104),Z1147,Z1147⟩,(R u113 Z2557 113),Z3767,Z5452⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5606 u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u93 Z1484 93),(R Z7312 u104 104),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u103 Z2821 103),Z4414⟩,⟨⟨(R u12 Z460 12),(R (R (R Z5733 u96 96) u106 106) u112 112),(R u12 Z460 12),(R u12 Z460 12)⟩,Z1818,(R u124 Z3086 124),(R Z5118 u78 78)⟩,⟨⟨Z967,Z6064,Z967,Z967⟩,(R u109 Z2315 109),Z3458,(R Z5353 u20 20)⟩,⟨⟨(R Z1197 u71 71),(R Z6632 u44 44),(R Z1197 u71 71),(R Z1197 u71 71)⟩,(R u113 Z2616 113),Z3842,(R Z5488 u106 106)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z5639 u56 56),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u29 Z1505 29),(R Z7540 u104 104),(R u29 Z1505 29),(R u29 Z1505 29)⟩,Z2888,(R (R Z4527 u96 96) u106 106)⟩,⟨⟨(R u79 Z550 79),(R Z5773 u106 106),(R u79 Z550 79),(R u79 Z550 79)⟩,(R u109 (R u103 Z1911 103) 109),(R u109 (R u93 Z3150 93) 109),(R (R (R Z5141 u78 78) u96 96) u106 106)⟩,⟨⟨Z1027,Z6184,Z1027,Z1027⟩,(R u49 Z2491 49),Z3559,(R (R Z5385 u20 20) u112 112)⟩,⟨⟨(R u72 Z1246 72),(R Z6805 u64 64),(R u72 Z1246 72),(R u72 Z1246 72)⟩,(R u124 Z2672 124),Z3880,(R Z5514 u106 106)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z5671,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u29 Z1568 29),Z7625,(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R Z2968 u60 60),(R (R Z5073 u20 20) u78 78)⟩,⟨⟨(R (R u79 (R (R Z776 u71 71) u77 77) 79) u111 111),(R Z5841 u106 106),(R (R u79 (R (R Z776 u71 71) u77 77) 79) u111 111),(R (R u79 (R (R Z776 u71 71) u77 77) 79) u111 111)⟩,(R u103 (R u99 Z2015 99) 103),(R Z3258 u111 111),(R (R Z5178 u78 78) u112 112)⟩,⟨⟨Z1095,Z6404,Z1095,Z1095⟩,(R u49 Z2523 49),Z3708,(R Z5426 u112 112)⟩,⟨⟨Z1350,(R Z7030 u64 64),Z1350,Z1350⟩,(R Z2757 u56 56),(R Z4167 u78 78),(R (R Z5537 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u97 97),Z5589,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨(R Z1409 u92 92),(R (R Z7166 u64 64) u71 71),(R Z1409 u92 92),(R Z1409 u92 92)⟩,Z2787,(R Z4306 u20 20)⟩,⟨⟨(R u80 (R u72 Z393 72) 80),(R (R Z5710 u96 96) u106 106),(R u80 (R u72 Z393 72) 80),(R u80 (R u72 Z393 72) 80)⟩,⟨(R (R Z1760 u97 97) u106 106),(R (R (R Z7802 u44 44) u64 64) u104 104),(R (R Z1760 u97 97) u106 106),(R (R Z1760 u97 97) u106 106)⟩,(R u124 Z3032 124),(R Z5103 u78 78)⟩,⟨⟨Z929,(R Z6000 u104 104),Z929,Z929⟩,(R u99 Z2223 99),Z3357,(R (R Z5329 u20 20) u96 96)⟩,⟨⟨Z1154,Z6552,Z1154,Z1154⟩,(R u49 Z2576 49),Z3793,(R (R Z5457 u96 96) u106 106)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5616,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 Z1489 93),(R (R Z7370 u44 44) u104 104),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u103 Z2829 103),Z4433⟩,⟨⟨(R u12 Z475 12),(R (R Z5738 u96 96) u112 112),(R u12 Z475 12),(R u12 Z475 12)⟩,Z1837,(R u124 Z3095 124),(R Z5125 u78 78)⟩,⟨⟨Z971,Z6084,Z971,Z971⟩,(R u109 Z2325 109),Z3495,(R Z5361 u20 20)⟩,⟨⟨Z1201,Z6660,Z1201,Z1201⟩,(R (R (R Z2650 u20 20) u56 56) u60 60),Z3854,(R Z5493 u106 106)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5645 u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u29 Z1509 29),(R (R Z7545 u64 64) u104 104),(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R Z2892 u104 104),(R Z4546 u96 96)⟩,⟨⟨(R u79 Z557 79),(R Z5800 u106 106),(R u79 Z557 79),(R u79 Z557 79)⟩,Z1931,(R (R Z3182 u46 46) u64 64),(R (R Z5146 u78 78) u96 96)⟩,⟨⟨(R Z1036 u92 92),Z6212,(R Z1036 u92 92),(R Z1036 u92 92)⟩,(R u49 Z2505 49),Z3596,(R (R (R Z5398 u20 20) u106 106) u112 112)⟩,⟨⟨Z1278,(R Z6863 u44 44),Z1278,Z1278⟩,(R u49 Z2682 49),(R (R Z4125 u20 20) u78 78),Z5522⟩⟩,⟨⟨⟨Z256,(R Z5676 u56 56),Z256,Z256⟩,⟨(R u93 (R u79 Z1593 79) 93),(R (R Z7660 u44 44) u104 104),(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,Z2979,(R (R Z5082 u20 20) u78 78)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5853 u56 56) u112 112),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,Z2083,(R Z3263 u111 111),(R (R (R Z5183 u56 56) u78 78) u112 112)⟩,⟨⟨Z1111,Z6428,Z1111,Z1111⟩,(R u49 Z2527 49),Z3719,Z5434⟩,⟨⟨(R Z1355 u92 92),(R (R Z7094 u64 64) u71 71),(R Z1355 u92 92),(R Z1355 u92 92)⟩,Z2768,(R Z4182 u78 78),Z5542⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z5558,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1360,(R (R Z7117 u64 64) u71 71),Z1360,Z1360⟩,Z2774,(R Z4258 u20 20)⟩,⟨⟨(R u72 Z277 72),(R Z5691 u106 106),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z7672 u44 44) u64 64),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R Z2997 u106 106),(R Z5088 u78 78)⟩,⟨⟨(R Z906 u20 20),(R (R Z5864 u56 56) u112 112),(R Z906 u20 20),(R Z906 u20 20)⟩,Z2144,(R (R Z3314 u96 96) u112 112),(R Z5192 u78 78)⟩,⟨⟨Z1134,(R Z6448 u64 64),Z1134,Z1134⟩,(R u113 Z2549 113),Z3756,(R Z5443 u96 96)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5597,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u28 (R u12 Z1416 12) 28),Z7235,(R u28 (R u12 Z1416 12) 28),(R u28 (R u12 Z1416 12) 28)⟩,(R (R Z2812 u39 39) u56 56),Z4330⟩,⟨⟨(R u1 Z414 1),(R (R Z5718 u96 96) u106 106),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u103 (R u99 Z1797 99) 103),Z7835,(R u103 (R u99 Z1797 99) 103),(R u103 (R u99 Z1797 99) 103)⟩,Z3043,(R (R Z5110 u78 78) u112 112)⟩,⟨⟨Z936,Z6016,Z936,Z936⟩,(R Z2238 u111 111),Z3385,(R Z5338 u20 20)⟩,⟨⟨Z1167,(R Z6608 u104 104),Z1167,Z1167⟩,(R u113 Z2603 113),Z3800,(R Z5463 u96 96)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5623,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1497 93),Z7497,(R u93 Z1497 93),(R u93 Z1497 93)⟩,Z2868,Z4462⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R Z5745 u96 96) u112 112),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,(R u99 Z1853 99),(R u124 (R Z3103 u92 92) 124),(R Z5132 u78 78)⟩,⟨⟨Z988,(R Z6132 u71 71),Z988,Z988⟩,(R u45 Z2394 45),Z3506,(R (R (R Z5369 u20 20) u56 56) u96 96)⟩,⟨⟨Z1231,Z6680,Z1231,Z1231⟩,(R u124 Z2659 124),Z3873,(R (R Z5499 u56 56) u112 112)⟩⟩,⟨⟨⟨(R u72 Z173 72),(R (R Z5658 u96 96) u112 112),(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R (R Z1552 u78 78) u96 96),(R Z7571 u44 44),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,(R u113 Z2933 113),(R (R Z4654 u106 106) u112 112)⟩,⟨⟨(R u28 (R u12 Z579 12) 28),Z5806,(R u28 (R u12 Z579 12) 28),(R u28 (R u12 Z579 12) 28)⟩,Z1968,Z3208,(R (R Z5160 u78 78) u112 112)⟩,⟨⟨(R u29 Z1044 29),(R Z6264 u104 104),(R u29 Z1044 29),(R u29 Z1044 29)⟩,(R u113 Z2511 113),Z3619,(R Z5407 u20 20)⟩,⟨⟨Z1304,(R Z6958 u64 64),Z1304,Z1304⟩,Z2734,(R Z4138 u78 78),(R Z5528 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5573 u56 56),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u28 Z1370 28),(R (R (R Z7145 u44 44) u71 71) u104 104),(R u28 Z1370 28),(R u28 Z1370 28)⟩,Z2778,(R Z4274 u20 20)⟩,⟨⟨Z292,Z5697,Z292,Z292⟩,⟨Z1733,(R (R Z7747 u64 64) u104 104),Z1733,Z1733⟩,Z3018,(R Z5093 u78 78)⟩,⟨⟨Z922,Z5956,Z922,Z922⟩,(R (R Z2162 u44 44) u46 46),Z3320,(R Z5321 u20 20)⟩,⟨⟨Z1144,Z6472,Z1144,Z1144⟩,(R u113 Z2554 113),Z3763,Z5448⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5602 u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u29 Z1473 29),(R (R Z7271 u64 64) u104 104),(R u29 Z1473 29),(R u29 Z1473 29)⟩,Z2818,Z4374⟩,⟨⟨(R u65 Z447 65),(R Z5723 u96 96),(R u65 Z447 65),(R u65 Z447 65)⟩,(R u103 (R u99 Z1809 99) 103),(R u124 Z3080 124),(R Z5115 u78 78)⟩,⟨⟨(R Z958 u20 20),Z6048,(R Z958 u20 20),(R Z958 u20 20)⟩,(R u45 Z2305 45),Z3454,(R (R Z5347 u20 20) u112 112)⟩,⟨⟨Z1183,(R Z6624 u104 104),Z1183,Z1183⟩,(R u113 (R u99 Z2613 99) 113),Z3823,(R Z5477 u56 56)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5634 u56 56) u106 106),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u29 Z1502 29),(R Z7523 u104 104),(R u29 Z1502 29),(R u29 Z1502 29)⟩,Z2881,(R Z4517 u96 96)⟩,⟨⟨(R u12 Z515 12),(R Z5752 u96 96),(R u12 Z515 12),(R u12 Z515 12)⟩,(R Z1870 u104 104),(R u45 (R u29 Z3121 29) 45),(R Z5137 u78 78)⟩,⟨⟨Z1021,(R Z6152 u71 71),Z1021,Z1021⟩,(R (R (R Z2459 u16 16) u46 46) u64 64),Z3545,(R (R Z5378 u20 20) u56 56)⟩,⟨⟨(R u72 Z1239 72),Z6696,(R u72 Z1239 72),(R u72 Z1239 72)⟩,(R u124 Z2668 124),Z3877,Z5508⟩⟩,⟨⟨⟨(R u72 Z186 72),(R Z5667 u112 112),(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R u29 Z1557 29),(R (R Z7611 u64 64) u104 104),(R u29 Z1557 29),(R u29 Z1557 29)⟩,Z2952,(R Z4702 u112 112)⟩,⟨⟨(R (R Z694 u16 16) u46 46),(R Z5813 u56 56),(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,(R Z1974 u104 104),(R Z3234 u64 64),(R (R (R Z5173 u78 78) u106 106) u112 112)⟩,⟨⟨(R u93 Z1082 93),Z6288,(R u93 Z1082 93),(R u93 Z1082 93)⟩,(R u113 Z2517 113),Z3639,(R Z5417 u20 20)⟩,⟨⟨(R u28 Z1322 28),(R (R Z7009 u44 44) u104 104),(R u28 Z1322 28),(R u28 Z1322 28)⟩,Z2754,(R (R Z4147 u78 78) u96 96),(R Z5533 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5580 u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1406,(R (R Z7156 u44 44) u71 71),Z1406,Z1406⟩,Z2782,(R (R Z4294 u20 20) u112 112)⟩,⟨⟨(R (R (R Z324 u8 8) u15 15) u39 39),(R Z5703 u56 56),(R (R (R Z324 u8 8) u15 15) u39 39),(R (R (R Z324 u8 8) u15 15) u39 39)⟩,⟨Z1751,(R Z7762 u64 64),Z1751,Z1751⟩,(R u124 Z3029 124),(R Z5100 u78 78)⟩,⟨⟨Z926,Z5984,Z926,Z926⟩,(R Z2212 u44 44),Z3339,(R Z5326 u20 20)⟩,⟨⟨Z1148,(R Z6541 u44 44),Z1148,Z1148⟩,(R u113 Z2558 113),Z3771,Z5453⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5607 u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u93 Z1485 93),Z7320,(R u93 Z1485 93),(R u93 Z1485 93)⟩,Z2822,Z4418⟩,⟨⟨(R u12 Z470 12),(R (R (R Z5734 u56 56) u96 96) u106 106),(R u12 Z470 12),(R u12 Z470 12)⟩,Z1830,(R u124 Z3089 124),(R Z5121 u78 78)⟩,⟨⟨Z968,(R Z6072 u104 104),Z968,Z968⟩,(R u109 Z2316 109),Z3488,(R Z5354 u20 20)⟩,⟨⟨(R Z1198 u71 71),(R Z6636 u44 44),(R Z1198 u71 71),(R Z1198 u71 71)⟩,(R u113 (R u99 Z2617 99) 113),Z3843,(R (R Z5489 u106 106) u112 112)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5641,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u29 Z1506 29),(R Z7542 u104 104),(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R Z2889 u104 104),(R Z4531 u96 96)⟩,⟨⟨(R u79 Z551 79),Z5778,(R u79 Z551 79),(R u79 Z551 79)⟩,(R u109 (R u103 Z1912 103) 109),(R u109 (R u93 Z3151 93) 109),(R (R Z5142 u78 78) u96 96)⟩,⟨⟨Z1028,Z6196,Z1028,Z1028⟩,(R u49 Z2495 49),Z3561,(R (R Z5386 u20 20) u56 56)⟩,⟨⟨(R Z1249 u96 96),(R Z6822 u44 44),(R Z1249 u96 96),(R Z1249 u96 96)⟩,Z2673,Z3881,Z5515⟩⟩,⟨⟨⟨(R (R Z244 u71 71) u77 77),(R Z5673 u106 106),(R (R Z244 u71 71) u77 77),(R (R Z244 u71 71) u77 77)⟩,⟨(R u93 Z1590 93),(R Z7626 u64 64),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R Z2970 u60 60),(R (R Z5075 u20 20) u78 78)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5842 u106 106),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R (R (R u103 (R Z2027 u71 71) 103) u104 104) u111 111),Z3259,(R (R Z5179 u56 56) u78 78)⟩,⟨⟨Z1105,Z6412,Z1105,Z1105⟩,(R u49 Z2524 49),Z3710,Z5429⟩,⟨⟨Z1351,(R (R Z7045 u71 71) u104 104),Z1351,Z1351⟩,Z2762,(R (R Z4170 u78 78) u112 112),(R (R Z5538 u56 56) u96 96)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z5591 u106 106),Z35,Z35⟩,⟨(R Z1410 u92 92),(R (R Z7169 u64 64) u71 71),(R Z1410 u92 92),(R Z1410 u92 92)⟩,Z2802,(R Z4310 u20 20)⟩,⟨⟨(R u80 (R u72 Z396 72) 80),(R (R Z5712 u96 96) u112 112),(R u80 (R u72 Z396 72) 80),(R u80 (R u72 Z396 72) 80)⟩,⟨(R Z1761 u97 97),(R Z7810 u104 104),(R Z1761 u97 97),(R Z1761 u97 97)⟩,(R u124 Z3033 124),(R (R Z5104 u78 78) u96 96)⟩,⟨⟨Z930,(R Z6001 u44 44),Z930,Z930⟩,(R u99 Z2224 99),Z3359,(R Z5330 u20 20)⟩,⟨⟨Z1155,Z6556,Z1155,Z1155⟩,(R u49 Z2577 49),Z3794,(R Z5458 u96 96)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5618 u106 106),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1490 93),(R (R Z7376 u64 64) u104 104),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u103 Z2830 103),(R Z4442 u106 106)⟩,⟨⟨Z478,(R (R Z5739 u56 56) u96 96),Z478,Z478⟩,(R u99 Z1846 99),(R u124 Z3099 124),(R Z5126 u78 78)⟩,⟨⟨Z979,Z6088,Z979,Z979⟩,(R (R u109 (R Z2328 u77 77) 109) u111 111),Z3498,(R Z5362 u20 20)⟩,⟨⟨Z1203,Z6664,Z1203,Z1203⟩,(R (R Z2651 u20 20) u56 56),Z3855,(R Z5494 u112 112)⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),(R Z5648 u56 56),(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨(R u29 Z1510 29),(R (R Z7551 u44 44) u64 64),(R u29 Z1510 29),(R u29 Z1510 29)⟩,(R u49 Z2895 49),(R Z4549 u96 96)⟩,⟨⟨(R Z562 u76 76),(R Z5801 u106 106),(R Z562 u76 76),(R Z562 u76 76)⟩,Z1936,Z3199,(R (R Z5147 u78 78) u96 96)⟩,⟨⟨(R Z1037 u92 92),Z6216,(R Z1037 u92 92),(R Z1037 u92 92)⟩,(R u113 Z2506 113),Z3613,(R (R (R Z5399 u20 20) u56 56) u106 106)⟩,⟨⟨(R u93 Z1281 93),(R (R Z6868 u44 44) u64 64),(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u113 Z2708 113),(R (R Z4126 u20 20) u78 78),Z5523⟩⟩,⟨⟨⟨Z265,Z5678,Z265,Z265⟩,⟨(R u93 Z1594 93),(R (R Z7666 u64 64) u104 104),(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R u124 Z2983 124),(R (R (R Z5083 u20 20) u78 78) u112 112)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5855 u112 112),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R u45 Z2084 45),(R u124 Z3291 124),(R (R Z5185 u78 78) u112 112)⟩,⟨⟨Z1114,Z6432,Z1114,Z1114⟩,(R u49 Z2528 49),Z3722,(R Z5436 u106 106)⟩,⟨⟨(R Z1356 u92 92),(R (R Z7099 u71 71) u104 104),(R Z1356 u92 92),(R Z1356 u92 92)⟩,Z2770,(R Z4186 u78 78),Z5550⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17877 ok17877)
