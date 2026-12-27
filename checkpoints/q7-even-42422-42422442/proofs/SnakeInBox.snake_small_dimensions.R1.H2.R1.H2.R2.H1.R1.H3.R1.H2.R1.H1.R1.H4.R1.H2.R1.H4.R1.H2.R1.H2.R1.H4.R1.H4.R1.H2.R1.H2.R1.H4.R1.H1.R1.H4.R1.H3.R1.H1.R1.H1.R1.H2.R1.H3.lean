import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s41305 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326247) (lf 9076770944255903072278) (lf 57349)) (node (lf 1062944631225090188) (lf 123156577386536) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 53331750395977) (lf 8855256909476329340980) (lf 53331750395977) (lf 53331750395977)) (node (lf 139104396091597) (lf 1130522267014070342) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 11476770955) (lf 3244399) (lf 129749620490278) (lf 11476770955)) (node (lf 9002857884217955877012) (lf 131955086458956) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 5973401673) (lf 9298239989218691383372) (lf 5973401673) (lf 5973401673)) (node (lf 2007157) (lf 828739306377019400) (lf 2007157) (lf 2007157))) (node (node (lf 47832447049751) (lf 17046986878) (lf 1062977062656868432) (lf 47832447049751)) (node (lf 2056347) (lf 8855355976573503766558) (lf 2056347) (lf 2056347)) (node (lf 17114587295) (lf 1130534357749841932) (lf 17114587295) (lf 17114587295)) (node (lf 13872496543863466164312) (lf 8781623031379431981064) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 125905424130181) (lf 900819991971561526) (lf 125905424130181) (lf 125905424130181)) (node (lf 98531217821732469624815622) (lf 7527055302971760164908) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1108016365787996358) (lf 90170355662884) (lf 1108016365787996358) (lf 1108016365787996358)) (node (lf 141304359002305) (lf 8781623034677966864398) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 729663413244969092) (lf 3440955) (lf 1107975676205776932) (lf 729663413244969092)) (node (lf 104465350082702) (lf 139649520484396) (lf 104465350082702) (lf 104465350082702)) (node (lf 1777875) (lf 7527172402059630149686) (lf 1777875) (lf 1777875)) (node (lf 110621361578709332567834670) (lf 127553751547984) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 13758734477) (lf 3539321) (lf 108863999836230) (lf 13758734477)) (node (lf 135802102669463) (lf 138555109113976) (lf 135802102669463) (lf 135802102669463)) (node (lf 1117015867454570696) (lf 1130480481410842632) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 136905641205941) (lf 8707529810309797806088) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 5972877321) (lf 1116982328389730334) (lf 1153051262549065832) (lf 5972877321)) (node (lf 1564735) (lf 6715389554328785485864) (lf 1564735) (lf 1564735)) (node (lf 843843) (lf 137998239399950) (lf 843843) (lf 843843)) (node (lf 136905641238713) (lf 828752500785184780) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 2751782949) (lf 1080973872671359048) (lf 2751782949) (lf 2751782949)) (node (lf 48933166964745) (lf 7896107278036934131756) (lf 48933166964745) (lf 48933166964745)) (node (lf 132506789404873) (lf 1098968479434702884) (lf 132506789404873) (lf 132506789404873)) (node (lf 141303419248833) (lf 1062950677062189076) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 1220741) (lf 3375433) (lf 1153030367264423972) (lf 1220741)) (node (lf 1369155862459154472) (lf 117659824472116) (lf 1369155862459154472) (lf 1369155862459154472)) (node (lf 65426915254343) (lf 9298239977124063477814) (lf 65426915254343) (lf 65426915254343)) (node (lf 16040911023) (lf 1071975468972752984) (lf 16040911023) (lf 16040911023))) (node (node (lf 10671480971) (lf 100066497421366) (lf 140751985377368) (lf 10671480971)) (node (lf 136902151184565) (lf 7527046288075924013086) (lf 136902151184565) (lf 136902151184565)) (node (lf 1826971) (lf 1044920334828765192) (lf 1826971) (lf 1826971)) (node (lf 69826975031351) (lf 101164196872200) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 10551960982613777399822) (lf 783720904101576748) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12819292319) (lf 6715425583125804515368) (lf 12819292319) (lf 12819292319)) (node (lf 7852597349) (lf 137998641709076) (lf 7852597349) (lf 7852597349)) (node (lf 2089211) (lf 1062926485121794060) (lf 2089211) (lf 2089211))) (node (node (lf 127555698237604) (lf 1080987066810892384) (lf 127555698237604) (lf 127555698237604)) (node (lf 128107668906121) (lf 8855256906177794457646) (lf 128107668906121) (lf 128107668906121)) (node (lf 9150666052579048063144) (lf 138004279394342) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3547567) (lf 7305649325995941199894) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10134610055) (lf 3440993) (lf 1153051257985663012) (lf 10134610055)) (node (lf 64324987297813) (lf 112163071557696) (lf 64324987297813) (lf 64324987297813)) (node (lf 135804250415255) (lf 9371909865326282195008) (lf 135804250415255) (lf 135804250415255)) (node (lf 141303419347177) (lf 1071986461069115419) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 12013723795) (lf 13423108168) (lf 1107994367903793222) (lf 12013723795)) (node (lf 417819) (lf 9371756724247253647390) (lf 417819) (lf 417819)) (node (lf 16980353229) (lf 1130493675819008012) (lf 16980353229) (lf 16980353229)) (node (lf 140204310192311) (lf 891787498379329544) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 417827) (lf 963865988708352046) (lf 417827) (lf 417827)) (node (lf 614467) (lf 7896107275837910876200) (lf 614467) (lf 614467)) (node (lf 7449944167) (lf 101165472858134) (lf 7449944167) (lf 7449944167)) (node (lf 14093884496544902529118) (lf 9076536752677232869390) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 3020251173) (lf 109961766567966) (lf 3020251173) (lf 3020251173)) (node (lf 14832738445) (lf 8265105211006091182126) (lf 14832738445) (lf 14832738445)) (node (lf 68727060930637) (lf 129754721378412) (lf 68727060930637) (lf 68727060930637)) (node (lf 3490073) (lf 1062950677196406806) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 90119) (lf 3211569) (lf 1153051257046138902) (lf 90119)) (node (lf 1433647) (lf 139649252048936) (lf 1433647) (lf 1433647)) (node (lf 1513262256791060552) (lf 8855337974269622157364) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 139104127590573) (lf 1130533262130511942) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 13624500363) (lf 3457393) (lf 17180524582) (lf 13624500363)) (node (lf 65424633258007) (lf 123159664394326) (lf 65424633258007) (lf 65424633258007)) (node (lf 8120967257) (lf 9150666042126304673878) (lf 8120967257) (lf 8120967257)) (node (lf 13724918087124272316468) (lf 639585916427550728) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 100615985488007) (lf 783715955963707422) (lf 1099008059235991632) (lf 100615985488007)) (node (lf 4362575917) (lf 8855401012569777553438) (lf 4362575917) (lf 4362575917)) (node (lf 1585320401457348696) (lf 1130538755796418572) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 136905775554793) (lf 8781713103371979554824) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 8412526040113757855906) (lf 1080963977066709046) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 13490512007) (lf 9371729710346070769708) (lf 13490512007) (lf 13490512007)) (node (lf 57731139051561) (lf 891802896575283236) (lf 57731139051561) (lf 57731139051561)) (node (lf 141304358904033) (lf 1153052356020912142) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 2483101701) (lf 3375425) (lf 972878685588357156) (lf 2483101701)) (node (lf 130854635823246) (lf 109962840309806) (lf 130854635823246) (lf 130854635823246)) (node (lf 1728661) (lf 9371846809433940754486) (lf 1728661) (lf 1728661)) (node (lf 132507192090799) (lf 130852286480464) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 9961448981879698046982) (lf 3391869) (lf 1107994372333289542) (lf 9961448981879698046982)) (node (lf 1107989974287311026) (lf 6420223629252828135454) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 778323) (lf 738675560167014408) (lf 778323) (lf 778323)) (node (lf 16980549813) (lf 675614716265152520) (lf 16980549813) (lf 16980549813))) (node (node (lf 153937533648916) (lf 1144001175226966046) (lf 1153056760912593012) (lf 153937533648916)) (node (lf 8523358271) (lf 7895981175048344272936) (lf 8523358271) (lf 8523358271)) (node (lf 1925349) (lf 1130531059349127182) (lf 1925349) (lf 1925349)) (node (lf 141303956054201) (lf 8560027917512914272268) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 7046766631) (lf 963882476215304259) (lf 7046766631) (lf 7046766631)) (node (lf 57729796874249) (lf 9150503889449974857772) (lf 57729796874249) (lf 57729796874249)) (node (lf 128108608430249) (lf 140748494503963) (lf 128108608430249) (lf 128108608430249)) (node (lf 9482770506746634698944) (lf 8707754996888236507156) (lf 9482770506746634698944) (lf 9482770506746634698944)))) (node (node (node (lf 1543577607) (lf 3244369) (lf 1071946878650286116) (lf 1543577607)) (node (lf 3691421747) (lf 138550545711156) (lf 3691421747) (lf 3691421747)) (node (lf 103367511432038939215151174) (lf 7527172407557188288576) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7584211053) (lf 1108004265991782488) (lf 7584211053) (lf 7584211053))) (node (node (lf 11745353871) (lf 11274838056) (lf 140753059119208) (lf 11745353871)) (node (lf 1116998273120780468) (lf 9150359766565317345310) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 2056395) (lf 1071941932593037320) (lf 2056395) (lf 2056395)) (node (lf 136905775538359) (lf 1044909887320277000) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 14966579351) (lf 900814494413422636) (lf 14966579351) (lf 14966579351)) (node (lf 17114325151) (lf 7896026211044618059816) (lf 17114325151) (lf 17114325151)) (node (lf 7852564517) (lf 85222083919892) (lf 7852564517) (lf 7852564517)) (node (lf 14020088513050675347548) (lf 666610815545278478) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1044936279962452104) (lf 1117024659922944112) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 15772262603) (lf 7896071250339426730030) (lf 15772262603) (lf 15772262603)) (node (lf 9150666052578913616040) (lf 138004682096678) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3227913) (lf 8781388851895389683734) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1122313) (lf 3539297) (lf 12348686374) (lf 1122313)) (node (lf 101716973740181) (lf 136352327729216) (lf 101716973740181) (lf 101716973740181)) (node (lf 135804116066455) (lf 9298276011418640646208) (lf 135804116066455) (lf 135804116066455)) (node (lf 140753663541484) (lf 1130537662727225452) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 3556941843) (lf 14362001443) (lf 8781623065464292442182) (lf 3556941843)) (node (lf 1548459) (lf 9150404802561591132190) (lf 1548459) (lf 1548459)) (node (lf 6510338079) (lf 138001058463756) (lf 6510338079) (lf 6510338079)) (node (lf 9372063017957968232630) (lf 8781541966586139164680) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 1351717) (lf 1116988376039227438) (lf 1351717) (lf 1351717)) (node (lf 13758963845) (lf 9298059825442386935848) (lf 13758963845) (lf 13758963845)) (node (lf 7986864231) (lf 1130512368188047382) (lf 7986864231) (lf 7986864231)) (node (lf 115457101795695841518534718) (lf 1044913185855160334) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 7315234829) (lf 131951999451166) (lf 7315234829) (lf 7315234829)) (node (lf 13624729743) (lf 8855446057362144362542) (lf 13624729743) (lf 13624729743)) (node (lf 68726792429613) (lf 134152767889524) (lf 68726792429613) (lf 68726792429613)) (node (lf 3440927) (lf 7969885235038023893014) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1204357) (lf 3391797) (lf 101166075920420) (lf 1204357)) (node (lf 3154436111) (lf 105564659515436) (lf 3154436111) (lf 3154436111)) (node (lf 1728595) (lf 8855446060660679245876) (lf 1728595) (lf 1728595)) (node (lf 9298240007368016167084) (lf 1130537660177088582) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 9887797121270128132100) (lf 3277175) (lf 140751984590886) (lf 9887797121270128132100)) (node (lf 11437512784544503578662) (lf 139652339056726) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 16711885015) (lf 9298240000213807661152) (lf 16711885015) (lf 16711885015)) (node (lf 136905641320629) (lf 8559928836122088685576) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 819742003734659206) (lf 900809546275553310) (lf 140753998102608) (lf 819742003734659206)) (node (lf 8389107757) (lf 8855446048566051340318) (lf 8389107757) (lf 8389107757)) (node (lf 15101321433) (lf 738675560569667598) (lf 15101321433) (lf 15101321433)) (node (lf 141303956299961) (lf 1153055654153191432) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 30239724216359) (lf 900825489529700416) (lf 30239724216359) (lf 30239724216359)) (node (lf 14430036103) (lf 9150404810258172526636) (lf 14430036103) (lf 14430036103)) (node (lf 66527500509225) (lf 972867689868099620) (lf 66527500509225) (lf 66527500509225)) (node (lf 141304224751841) (lf 7305649324896429572116) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 9463472261) (lf 3522881) (lf 1107986674409717796) (lf 9463472261)) (node (lf 7583686701) (lf 131953073193006) (lf 7583686701) (lf 7583686701)) (node (lf 2007257) (lf 9298077847537477845046) (lf 2007257) (lf 2007257)) (node (lf 17114734831) (lf 138005219033168) (lf 17114734831) (lf 17114734831))) (node (node (lf 10671480971) (lf 3539325) (lf 129754720993360) (lf 10671480971)) (node (lf 1107989974220161174) (lf 7527028273677414498334) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1827037) (lf 101165472743432) (lf 1827037) (lf 1827037)) (node (lf 69827109511283) (lf 1153003977105915912) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 253979) (lf 819747502097350696) (lf 253979) (lf 253979)) (node (lf 4228243487) (lf 6715398561528040243240) (lf 4228243487) (lf 4228243487)) (node (lf 1990887) (lf 1130537656418992142) (lf 1990887) (lf 1990887)) (node (lf 9445854497302812229816) (lf 972878683977744396) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 57727112224777) (lf 1135019264605519939) (lf 57727112224777) (lf 57727112224777)) (node (lf 15638012103) (lf 9372026947921477763116) (lf 15638012103) (lf 15638012103)) (node (lf 136904835899593) (lf 16845832230) (lf 136904835899593) (lf 136904835899593)) (node (lf 3195139) (lf 140747421122580) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2617368583) (lf 3424599) (lf 8560262117887677497380) (lf 2617368583)) (node (lf 16308936883) (lf 112162400469046) (lf 16308936883) (lf 16308936883)) (node (lf 103367511432038939215052822) (lf 9298059838636526469184) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 62129722695761) (lf 1062977065811017832) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1155209) (lf 11677491246) (lf 140753461772398) (lf 1155209)) (node (lf 516157) (lf 7379481342685233922078) (lf 516157) (lf 516157)) (node (lf 6510321741) (lf 1130538755527983112) (lf 6510321741) (lf 6510321741)) (node (lf 136905775440087) (lf 891813890416492552) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 1581215) (lf 1080958479508570156) (lf 1581215) (lf 1581215)) (node (lf 12953575609) (lf 9297978760649094119464) (lf 12953575609) (lf 12953575609)) (node (lf 15638241445) (lf 1071941933398343700) (lf 15638241445) (lf 15638241445)) (node (lf 141304224719085) (lf 828752500919402510) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 7181017131) (lf 1144050655733727352) (lf 7181017131) (lf 7181017131)) (node (lf 1679437) (lf 9371810776238875213870) (lf 1679437) (lf 1679437)) (node (lf 15906726091) (lf 17180180507) (lf 15906726091) (lf 15906726091)) (node (lf 3244301) (lf 891795194289373206) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11342520455) (lf 3178857) (lf 134152767569958) (lf 11342520455)) (node (lf 134702859493557) (lf 117661166649416) (lf 134702859493557) (lf 134702859493557)) (node (lf 9076770979996205891734) (lf 9150548940839411433544) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7986913395) (lf 1130537662861443182) (lf 7986913395) (lf 7986913395))) (node (node (lf 98966046916740) (lf 15033720928) (lf 1153051260267364422) (lf 98966046916740)) (node (lf 1564843) (lf 7896071241543333707806) (lf 1564843) (lf 1564843)) (node (lf 15101321431) (lf 137998105182220) (lf 15101321431) (lf 15101321431)) (node (lf 2039929) (lf 1044909887320621064) (lf 2039929) (lf 2039929))) (node (node (lf 88255274378863047984037892) (lf 900818892459933748) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1876173) (lf 9150548923247225389096) (lf 1876173) (lf 1876173)) (node (lf 7986798631) (lf 972862741730230294) (lf 7986798631) (lf 7986798631)) (node (lf 9445881521099734106334) (lf 140749837549582) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 130303739125925) (lf 94569274638376) (lf 130303739125925) (lf 130303739125925)) (node (lf 16040648847) (lf 9150666020136072118318) (lf 16040648847) (lf 16040648847)) (node (lf 132507057873101) (lf 138005219573878) (lf 132507057873101) (lf 132507057873101)) (node (lf 3195173) (lf 1044917583902015510) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1335431) (lf 3424567) (lf 1044925280483065892) (lf 1335431)) (node (lf 25841409253391) (lf 123156845821996) (lf 25841409253391) (lf 25841409253391)) (node (lf 1728659) (lf 9372026952319524274228) (lf 1728659) (lf 1728659)) (node (lf 9298240007367613317292) (lf 140750776918086) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 11610988683) (lf 3408249) (lf 140753326932006) (lf 11610988683)) (node (lf 101717107957911) (lf 139653010145376) (lf 101717107957911) (lf 101717107957911)) (node (lf 15101272265) (lf 9372081028500401651824) (lf 15101272265) (lf 15101272265)) (node (lf 139104933028069) (lf 828743704423596040) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 963870386419851398) (lf 963857187447791646) (lf 1153051261475323992) (lf 963870386419851398)) (node (lf 12685058221) (lf 9298275992726942973982) (lf 12685058221) (lf 12685058221)) (node (lf 1153045214564942040) (lf 138001058480142) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 141303956283625) (lf 666609716033650700) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 88859811084653856798556166) (lf 1116998271643877440) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 48933703852103) (lf 8265006130714777223212) (lf 48933703852103) (lf 48933703852103)) (node (lf 108807751456828358694338600) (lf 1062939682415673380) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 141304224555201) (lf 81369229475860) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 10000375941) (lf 3227975) (lf 8560181053094384680996) (lf 10000375941)) (node (lf 4362444841) (lf 100067638165556) (lf 4362444841) (lf 4362444841)) (node (lf 1810581) (lf 9371909859828724056118) (lf 1810581) (lf 1810581)) (node (lf 140203773485231) (lf 1044953871208480856) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1171591) (lf 3441023) (lf 1044953873154637912) (lf 1171591)) (node (lf 106115288719529) (lf 9371702681051725103134) (lf 106115288719529) (lf 106115288719529)) (node (lf 1810587) (lf 85221278613512) (lf 1810587) (lf 1810587)) (node (lf 66528440279127) (lf 7969732104954111623176) (lf 66528440279127) (lf 66528440279127))) (node (node (lf 1302559) (lf 1080956280485314600) (lf 1302559) (lf 1302559)) (node (lf 12953575599) (lf 8855220874082240544808) (lf 12953575599) (lf 12953575599)) (node (lf 1990819) (lf 140754333843470) (lf 1990819) (lf 1990819)) (node (lf 2056315) (lf 7969885229540465754124) (lf 2056315) (lf 2056315))) (node (node (lf 128105521160357) (lf 1117010366271782998) (lf 128105521160357) (lf 128105521160357)) (node (lf 128106595147913) (lf 9150395804158429397038) (lf 128106595147913) (lf 128106595147913)) (node (lf 136905372803241) (lf 16844980262) (lf 136905372803241) (lf 136905372803241)) (node (lf 3326211) (lf 1153049057888632852) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4765048839) (lf 3391835) (lf 8781695104366632828964) (lf 4765048839)) (node (lf 8929043885775664726162) (lf 136351656640566) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 122610110881991) (lf 9150503900445091135552) (lf 122610110881991) (lf 122610110881991)) (node (lf 13577312605488510992464) (lf 1099005862830047336) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 3422740499) (lf 12215148598) (lf 1044943972181082182) (lf 3422740499)) (node (lf 516147) (lf 9371729702649489375262) (lf 516147) (lf 516147)) (node (lf 15101305037) (lf 698139315498287116) (lf 15101305037) (lf 15101305037)) (node (lf 140204310421687) (lf 1062950676256882696) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1335331) (lf 810743601377476654) (lf 1335331) (lf 1335331)) (node (lf 17248559293) (lf 7896071247040891846696) (lf 17248559293) (lf 17248559293)) (node (lf 2007269) (lf 140754333892628) (lf 2007269) (lf 2007269)) (node (lf 9445872513900345000124) (lf 8560027918612425900046) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 11745452171) (lf 95668115193886) (lf 11745452171) (lf 11745452171)) (node (lf 12249124504285601153036) (lf 9298059828740921819182) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 15772246187) (lf 12349300816) (lf 15772246187) (lf 15772246187)) (node (lf 3293455) (lf 891813891356016662) (lf 3293455) (lf 3293455)))) (node (node (node (lf 13490266249) (lf 3342697) (lf 972886377069330470) (lf 13490266249)) (node (lf 6936804533563976614036) (lf 138551887888456) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 53332287348809) (lf 9298276015816687157320) (lf 53332287348809) (lf 53332287348809)) (node (lf 16577880275) (lf 1130538762775740532) (lf 16577880275) (lf 16577880275))) (node (node (lf 5838725143) (lf 16644333688) (lf 1071975465952673872) (lf 5838725143)) (node (lf 1466523) (lf 8855337962174994251806) (lf 1466523) (lf 1466523)) (node (lf 17114587351) (lf 1130531059214909452) (lf 17114587351) (lf 17114587351)) (node (lf 66528306077785) (lf 1107960283043332104) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 95119098552453) (lf 1116991674574110772) (lf 95119098552453) (lf 95119098552453)) (node (lf 1630279) (lf 9150666016837537234984) (lf 1630279) (lf 1630279)) (node (lf 15638257863) (lf 1130534358420930582) (lf 15638257863) (lf 15638257863)) (node (lf 9408965512754617893054) (lf 1062927584633421838) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 130303739076749) (lf 105564391079976) (lf 130303739076749) (lf 130303739076749)) (node (lf 130855441318030) (lf 9372062977818008420398) (lf 130855441318030) (lf 130855441318030)) (node (lf 130307900154029) (lf 17181925560) (lf 130307900154029) (lf 130307900154029)) (node (lf 3162407) (lf 140747555340310) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 90117) (lf 3506473) (lf 1153040261929697302) (lf 90117)) (node (lf 1062952877763674252) (lf 131952670539816) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 62127843418185) (lf 9150404814656219037748) (lf 62127843418185) (lf 62127843418185)) (node (lf 139104396091565) (lf 1044943975603830854) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 13624254603) (lf 3260783) (lf 130849266335782) (lf 13624254603)) (node (lf 9002857885867424645268) (lf 136353133035596) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 8120901719) (lf 9372026965513663807564) (lf 8120901719) (lf 8120901719)) (node (lf 68727329415221) (lf 630578719991365640) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 100615985488019) (lf 17046683715) (lf 1071984262045827152) (lf 100615985488019)) (node (lf 9224227824150015983770) (lf 9150503881753393463326) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1843297) (lf 1098963530625744908) (lf 1843297) (lf 1843297)) (node (lf 1693419988264484952) (lf 1153040260990173192) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 99517413499013) (lf 963870386754863158) (lf 99517413499013) (lf 99517413499013)) (node (lf 12027736550504384708614) (lf 8264925065921484406828) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1908841) (lf 137999715450916) (lf 1908841) (lf 1908841)) (node (lf 141304358969585) (lf 1153040261392826382) (lf 141304358969585) (lf 141304358969585)))) (node (node (node (lf 1089541) (lf 3506491) (lf 140748494520356) (lf 1089541)) (node (lf 130854635823274) (lf 98967723868206) (lf 130854635823274) (lf 130854635823274)) (node (lf 16443449555) (lf 7896107283534492270646) (lf 16443449555) (lf 16443449555)) (node (lf 13503521126143666995246) (lf 138004279394384) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 918828891447050372) (lf 3187075) (lf 972886383511928902) (lf 918828891447050372)) (node (lf 135801968418967) (lf 139654620758136) (lf 135801968418967) (lf 135801968418967)) (node (lf 778333) (lf 698136016694919176) (lf 778333) (lf 778333)) (node (lf 16712114357) (lf 675614713446580232) (lf 16712114357) (lf 16712114357))) (node (node (lf 5972860937) (lf 1116979577060089886) (lf 9076870070726705397868) (lf 5972860937)) (node (lf 4362592311) (lf 7084324435803647606824) (lf 4362592311) (lf 4362592311)) (node (lf 843811) (lf 972862741193359374) (lf 843811) (lf 843811)) (node (lf 136905641107641) (lf 7305649320498383061004) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 22542605918217) (lf 1117002669690388552) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729259986953) (lf 8855337969871575646252) (lf 57729259986953) (lf 57729259986953)) (node (lf 132506789404841) (lf 1130537657895387172) (lf 132506789404841) (lf 132506789404841)) (node (lf 9482770506747171700960) (lf 1071957876316946452) (lf 9482770506747171700960) (lf 9482770506747171700960)))) (node (node (node (lf 1351813) (lf 3391821) (lf 972867685371740196) (lf 1351813)) (node (lf 1369155863667130408) (lf 123157382692916) (lf 1369155863667130408) (lf 1369155863667130408)) (node (lf 48934106488855) (lf 9372026953419035902006) (lf 48934106488855) (lf 48934106488855)) (node (lf 17114718383) (lf 1130534362850115672) (lf 17114718383) (lf 17114718383))) (node (node (lf 11745222795) (lf 10940039198) (lf 1071984267011932264) (lf 11745222795)) (node (lf 136901614280873) (lf 7895981169550786134046) (lf 136901614280873) (lf 136901614280873)) (node (lf 1728715) (lf 1130531058946473992) (lf 1728715) (lf 1728715)) (node (lf 113038991888536552793096246) (lf 891787497707978760) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 86441664369572064459407374) (lf 810742501865848876) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 17114325175) (lf 7084360464600666636328) (lf 17114325175) (lf 17114325175)) (node (lf 7047258149) (lf 101165472841748) (lf 7047258149) (lf 7047258149)) (node (lf 2056435) (lf 8707836057283482812428) (lf 2056435) (lf 2056435))) (node (node (lf 127554691563656) (lf 1117015863829921888) (lf 127554691563656) (lf 127554691563656)) (node (lf 1044953874296258696) (lf 9150404811357684154414) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 8855486620552901755048) (lf 129752774836262) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3383707) (lf 738672807629848598) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13355835527) (lf 3473761) (lf 9076897052742051069988) (lf 13355835527)) (node (lf 11363464594523139899412) (lf 117660629778496) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 118211661586583) (lf 8855446067257749012544) (lf 118211661586583) (lf 118211661586583)) (node (lf 1153054011731837160) (lf 1071986464089030764) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 14161207443) (lf 13422362691) (lf 140750776565830) (lf 14161207443)) (node (lf 94905178124558540946620442) (lf 7084369466302363254814) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1826911) (lf 85221546704908) (lf 1826911) (lf 1826911)) (node (lf 135805189939383) (lf 7969885227341442498568) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1351843) (lf 963865983540813870) (lf 1351843) (lf 1351843)) (node (lf 680003) (lf 8265042157312772997160) (lf 680003) (lf 680003)) (node (lf 7986815079) (lf 101165137092630) (lf 7986815079) (lf 7986815079)) (node (lf 14093884496544902529086) (lf 1153011674090078222) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 4094009381) (lf 112160789856286) (lf 4094009381) (lf 4094009381)) (node (lf 15906480269) (lf 8855401021365870575662) (lf 15906480269) (lf 15906480269)) (node (lf 68727060930605) (lf 138004548485228) (lf 68727060930605) (lf 68727060930605)) (node (lf 3522841) (lf 1107986673470193686) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244337) (lf 1153052356557783062) (lf 77978150488493595035746308)) (node (lf 3154468903) (lf 95669054717996) (lf 3154468903) (lf 3154468903)) (node (lf 1513271052884082760) (lf 8855355988668131672116) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 130307497500845) (lf 1071965573368102982) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 7453250302387237781643) (lf 3195253) (lf 1044953867785797670) (lf 7453250302387237781643)) (node (lf 65425170161703) (lf 131955757547606) (lf 65425170161703) (lf 65425170161703)) (node (lf 8120901705) (lf 9372026971011221946454) (lf 8120901705) (lf 8120901705)) (node (lf 13724936101522781798452) (lf 7305550239107557474312) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 118208171532423) (lf 810737553727979550) (lf 1108015258624950352) (lf 118208171532423)) (node (lf 8389140541) (lf 9150548917749667250206) (lf 8389140541) (lf 8389140541)) (node (lf 1585320401457348688) (lf 140754333827084) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 136905775554745) (lf 9076861008551869251592) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 8412490009117514285188) (lf 1116992774085738550) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 127008023060679) (lf 9150395803058917769260) (lf 127008023060679) (lf 127008023060679)) (node (lf 66528037642313) (lf 1130512369127571492) (lf 66528037642313) (lf 66528037642313)) (node (lf 141304358904001) (lf 828744804740546580) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 1409392645) (lf 3408193) (lf 1044936279626416164) (lf 1409392645)) (node (lf 1071961176664260750) (lf 112161863598126) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1810649) (lf 7896125297933001785398) (lf 1810649) (lf 1810649)) (node (lf 140203907735783) (lf 138004682096720) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1215988393071165446) (lf 3416479) (lf 140750777417798) (lf 1215988393071165446)) (node (lf 9076653869361651925142) (lf 6641584558137745408030) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 778267) (lf 1130493675550572552) (lf 778267) (lf 778267)) (node (lf 16443547829) (lf 7969669054559328321544) (lf 16443547829) (lf 16443547829))) (node (node (lf 1261056275651919880) (lf 774711505823563816) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 4228309039) (lf 8855211866882985787432) (lf 4228309039) (lf 4228309039)) (node (lf 1990885) (lf 1062934733740933134) (lf 1990885) (lf 1990885)) (node (lf 136904835801273) (lf 1153011673955860492) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 57727112241161) (lf 1080976071694614604) (lf 57727112241161) (lf 57727112241161)) (node (lf 57730333745161) (lf 8265105209906579554348) (lf 57730333745161) (lf 57730333745161)) (node (lf 136905372803301) (lf 140748495478820) (lf 136905372803301) (lf 136905372803301)) (node (lf 9482770504547611443392) (lf 1153030366190682132) (lf 9482770504547611443392) (lf 9482770504547611443392)))) (node (node (node (lf 2617319431) (lf 3342675) (lf 1098968476817162276) (lf 2617319431)) (node (lf 92487031301390908245950482) (lf 139650057355316) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 103366625961301253300994070) (lf 7896107289032050409536) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 62129856913489) (lf 1130538760896692312) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 9597722761) (lf 11544059948) (lf 1099008063799459948) (lf 9597722761)) (node (lf 1116994424628740264) (lf 9297933719155262193694) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 1663131) (lf 1130534357481406472) (lf 1663131) (lf 1663131)) (node (lf 140204444672231) (lf 1062924286098194440) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 12819095695) (lf 918828892922937388) (lf 12819095695) (lf 12819095695)) (node (lf 9371810785588483047582) (lf 8264961092519480180776) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 15906709733) (lf 1130531059751780372) (lf 15906709733) (lf 15906709733)) (node (lf 14020088513050675347516) (lf 6051207674188580175886) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1400875) (lf 1135039058432458864) (lf 1400875) (lf 1400875)) (node (lf 13758980235) (lf 8265006131814288850990) (lf 13758980235) (lf 13758980235)) (node (lf 1925227) (lf 134150821412902) (lf 1925227) (lf 1925227)) (node (lf 3293449) (lf 9076536757075279380502) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4899020807) (lf 3195235) (lf 118759604551718) (lf 4899020807)) (node (lf 99517816152213) (lf 138551351017536) (lf 99517816152213) (lf 99517816152213)) (node (lf 9076798002144061571270) (lf 9150503904843137646664) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 140753663541480) (lf 1108015261108060268) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 3556941829) (lf 14362632278) (lf 1153040265150922822) (lf 3556941829)) (node (lf 1548443) (lf 9297978755151535980574) (lf 1548443) (lf 1548443)) (node (lf 8523604055) (lf 891797947766325260) (lf 8523604055) (lf 8523604055)) (node (lf 9150697582724241866934) (lf 9002902895471056437256) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 29140078370853) (lf 1135002774548742190) (lf 29140078370853) (lf 29140078370853)) (node (lf 1876169) (lf 9371846801737359360040) (lf 1876169) (lf 1876169)) (node (lf 7449927751) (lf 82468741013526) (lf 7449927751) (lf 7449927751)) (node (lf 141304358953199) (lf 140747018125326) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 59926403915789) (lf 136350046027806) (lf 59926403915789) (lf 59926403915789)) (node (lf 16040681615) (lf 9150593962542034059310) (lf 16040681615) (lf 16040681615)) (node (lf 68726792233005) (lf 138005085356148) (lf 68726792233005) (lf 68726792233005)) (node (lf 3490079) (lf 8781541974282720559126) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1335429) (lf 3424565) (lf 891802890870767652) (lf 1335429)) (node (lf 7449468967) (lf 109962706092076) (lf 7449468967) (lf 7449468967)) (node (lf 12470512451469747699730) (lf 9150593965840568942644) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 8855504637150434525356) (lf 1107994370387132486) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1207006484530044938) (lf 3309943) (lf 1062977062656868390) (lf 1207006484530044938)) (node (lf 11437512784544503578646) (lf 131956428636256) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 123709622509769) (lf 9372026976508780085344) (lf 123709622509769) (lf 123709622509769)) (node (lf 16980549875) (lf 8707502788712033533960) (lf 16980549875) (lf 16980549875))) (node (node (lf 963857191810515078) (lf 900806791725080606) (lf 8707908156658962727000) (lf 963857191810515078)) (node (lf 12953559221) (lf 9150666011339979096094) (lf 12953559221) (lf 12953559221)) (node (lf 17248821471) (lf 1130493675953225742) (lf 17248821471) (lf 17248821471)) (node (lf 136905775456473) (lf 1153056753664835592) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 30239321546759) (lf 963875884313002048) (lf 30239321546759) (lf 30239321546759)) (node (lf 15503777927) (lf 9297978762848117375020) (lf 15503777927) (lf 15503777927)) (node (lf 108807751488355205487820872) (lf 1130522264732368932) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 141304224751809) (lf 738671708118220820) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 10000343173) (lf 3547567) (lf 140749837729828) (lf 10000343173)) (node (lf 4362461225) (lf 136351119769646) (lf 4362461225) (lf 4362461225)) (node (lf 1777813) (lf 9371864823832450269238) (lf 1777813) (lf 1777813)) (node (lf 140203907735727) (lf 17180524571) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 11745222795) (lf 3359103) (lf 130854232637520) (lf 11745222795)) (node (lf 106115288719541) (lf 8264898036627138740254) (lf 106115288719541) (lf 106115288719541)) (node (lf 1810643) (lf 138001058430984) (lf 1810643) (lf 1810643)) (node (lf 69827109511271) (lf 828752500516749320) (lf 69827109511271) (lf 69827109511271))) (node (node (lf 1302683) (lf 864783498371137576) (lf 1302683) (lf 1302683)) (node (lf 8523341871) (lf 7084333443002902364200) (lf 8523341871) (lf 8523341871)) (node (lf 1892515) (lf 1107970730014720014) (lf 1892515) (lf 1892515)) (node (lf 9187586568371679461560) (lf 1062950676525318156) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 7046766601) (lf 1144026463994478659) (lf 7046766601) (lf 7046766601)) (node (lf 13490512009) (lf 9372080991117006307372) (lf 13490512009) (lf 13490512009)) (node (lf 136904835899561) (lf 108862053597222) (lf 136904835899561) (lf 136904835899561)) (node (lf 3219847) (lf 8560262109091584475156) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4764852231) (lf 3490135) (lf 8707836070477622345764) (lf 4764852231)) (node (lf 12282388627) (lf 117659958689846) (lf 12282388627) (lf 12282388627)) (node (lf 119311441748167) (lf 9371846814931498893376) (lf 119311441748167) (lf 119311441748167)) (node (lf 7584194665) (lf 1130533264412213352) (lf 7584194665) (lf 7584194665))) (node (node (lf 9530605704) (lf 12080021539) (lf 1108019661100728436) (lf 9530605704)) (node (lf 499763) (lf 8264925058224903012382) (lf 499763) (lf 499763)) (node (lf 8389402717) (lf 140747891343368) (lf 8389402717) (lf 8389402717)) (node (lf 136905775440055) (lf 101164197216264) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 1843359) (lf 1116987276527599660) (lf 1843359) (lf 1843359)) (node (lf 141300197744825) (lf 9371765736944066543656) (lf 141300197744825) (lf 141300197744825)) (node (lf 16443613413) (lf 1130534358286712852) (lf 16443613413) (lf 16443613413)) (node (lf 141304224719037) (lf 7305649321597894688782) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 11745468587) (lf 1144052854756982908) (lf 11745468587) (lf 11745468587)) (node (lf 59928820162573) (lf 7896107279136445759534) (lf 59928820162573) (lf 59928820162573)) (node (lf 15906726059) (lf 17181138982) (lf 15906726059) (lf 15906726059)) (node (lf 3162383) (lf 82468741103638) (lf 3162383) (lf 3162383)))) (node (node (node (lf 13490004103) (lf 3211625) (lf 135252279214118) (lf 13490004103)) (node (lf 101716973625493) (lf 123158724870216) (lf 101716973625493) (lf 101716973625493)) (node (lf 9076798002144061472918) (lf 9150666034429723279432) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7986896979) (lf 1108016360619688046) (lf 7986896979) (lf 7986896979))) (node (node (lf 1237015) (lf 15033172035) (lf 1153056757825585222) (lf 1237015)) (node (lf 1564827) (lf 8855301933377975222302) (lf 1564827) (lf 1564827)) (node (lf 1843423) (lf 972862741059141644) (lf 1843423) (lf 1843423)) (node (lf 66528440393833) (lf 1062924286098538504) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 88255274414891845003001860) (lf 918833290969448500) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1679493) (lf 9371909852132142661672) (lf 1679493) (lf 1679493)) (node (lf 6912794663) (lf 1130531059885998102) (lf 6912794663) (lf 6912794663)) (node (lf 9445881521099734106302) (lf 891790796914212878) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 130303739125901) (lf 95668786282536) (lf 130303739125901) (lf 130303739125901)) (node (lf 16040845455) (lf 9298239972726016966702) (lf 16040845455) (lf 16040845455)) (node (lf 132507057873069) (lf 17181376539) (lf 132507057873069) (lf 132507057873069)) (node (lf 3227941) (lf 1062931982679932950) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1204363) (lf 3506487) (lf 1062939679260983332) (lf 1204363)) (node (lf 61026049810471) (lf 131952938975276) (lf 61026049810471) (lf 61026049810471)) (node (lf 16309215443) (lf 7379562420672666271798) (lf 16309215443) (lf 16309215443)) (node (lf 1957999) (lf 140754334302278) (lf 1957999) (lf 1957999))) (node (node (lf 13758472331) (lf 3424633) (lf 140753461166118) (lf 13758472331)) (node (lf 135802102669491) (lf 136355548954736) (lf 135802102669491) (lf 135802102669491)) (node (lf 16711950553) (lf 9372081032898448162936) (lf 16711950553) (lf 16711950553)) (node (lf 16980582645) (lf 7305577260705321746440) (lf 16980582645) (lf 16980582645))) (node (node (lf 7896026205551422750854) (lf 1008895937332641822) (lf 8781713156148537688168) (lf 7896026205551422750854)) (node (lf 16980091061) (lf 9372062969021915398174) (lf 16980091061) (lf 16980091061)) (node (lf 843877) (lf 891797947900542990) (lf 843877) (lf 843877)) (node (lf 141303956283609) (lf 6051207673089068548108) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 88859811120682653817520134) (lf 1144019869408149568) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 57729796874311) (lf 8855301941074556616748) (lf 57729796874311) (lf 57729796874311)) (node (lf 108807751488355205487591464) (lf 1130533259848810532) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 141303956250849) (lf 891813891221798932) (lf 141303956250849) (lf 141303956250849)))) (node (node (node (lf 11074117765) (lf 3260743) (lf 8707755005684329529380) (lf 11074117765)) (node (lf 7583670313) (lf 105565196386356) (lf 7583670313) (lf 7583670313)) (node (lf 2007189) (lf 8855446061760190873654) (lf 2007189) (lf 2007189)) (node (lf 16040943791) (lf 1130531064315183192) (lf 16040943791) (lf 16040943791))) (node (node (lf 11745353871) (lf 3473791) (lf 1071975470918910040) (lf 11745353871)) (node (lf 136902151184567) (lf 6420241643651337650206) (lf 136902151184567) (lf 136902151184567)) (node (lf 1827027) (lf 137997836746760) (lf 1827027) (lf 1827027)) (node (lf 66528440148023) (lf 8560027915313891016712) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 10551816850382935736334) (lf 1116985077504344104) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12953575583) (lf 9150368779262130241576) (lf 12953575583) (lf 12953575583)) (node (lf 1089999768121016482) (lf 698140415546802196) (lf 1089999768121016482) (lf 1089999768121016482)) (node (lf 1024123) (lf 8707754992490189996044) (lf 1024123) (lf 1024123))) (node (node (lf 128104447385737) (lf 1117010363385823299) (lf 128104447385737) (lf 128104447385737)) (node (lf 15638143177) (lf 7084369475098456277038) (lf 15638143177) (lf 15638143177)) (node (lf 132506789159081) (lf 118757658394662) (lf 132506789159081) (lf 132506789159081)) (node (lf 3416479) (lf 9076861015148939018260) (lf 3416479) (lf 3416479)))) (node (node (node (lf 9597689991) (lf 3318163) (lf 9076843009546522525732) (lf 9597689991)) (node (lf 1482805) (lf 138550679928886) (lf 1482805) (lf 1482805)) (node (lf 122610110881943) (lf 9298077853035035983936) (lf 122610110881943) (lf 122610110881943)) (node (lf 132507192107241) (lf 1130538761970434152) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 5570224147) (lf 12214362166) (lf 1062958370958999622) (lf 5570224147)) (node (lf 516123) (lf 7084360459103108497438) (lf 516123) (lf 516123)) (node (lf 16980386013) (lf 1130484879725854732) (lf 16980386013) (lf 16980386013)) (node (lf 135805995245751) (lf 1071957875511640072) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 303139) (lf 819750800632234030) (lf 303139) (lf 303139)) (node (lf 17248559289) (lf 8265006128515753967656) (lf 17248559289) (lf 17248559289)) (node (lf 16443547813) (lf 1130493676490096662) (lf 16443547813) (lf 16443547813)) (node (lf 9445872513899808129212) (lf 8707601871202370748430) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 15772016811) (lf 98966650126366) (lf 15772016811) (lf 15772016811)) (node (lf 15906480331) (lf 8265060175009817395246) (lf 15906480331) (lf 15906480331)) (node (lf 9224444023324234301610) (lf 16845832272) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3326223) (lf 101165136740374) (lf 3326223) (lf 3326223)))) (node (node (node (lf 900812293645844612) (lf 3244397) (lf 1098987168514752550) (lf 900812293645844612)) (node (lf 9002857885867424759972) (lf 139651399532616) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 66526963769431) (lf 9372062992111659581512) (lf 66526963769431) (lf 66526963769431)) (node (lf 16577880243) (lf 140753864188020) (lf 16577880243) (lf 16577880243))) (node (node (lf 5838921751) (lf 16643981379) (lf 1098997064119550032) (lf 5838921751)) (node (lf 2056371) (lf 9150485867354883948574) (lf 2056371) (lf 2056371)) (node (lf 14967038111) (lf 1062934733606715404) (lf 14967038111) (lf 14967038111)) (node (lf 13872496543863466164312) (lf 140746615816200) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 125905692598437) (lf 1135006073083625524) (lf 125905692598437) (lf 125905692598437)) (node (lf 12027736550504451858498) (lf 9372062974519473537064) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 16577847527) (lf 1130538756467507222) (lf 16577847527) (lf 16577847527)) (node (lf 141304359002361) (lf 1071934784022380558) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 130304812884109) (lf 109962437656616) (lf 130304812884109) (lf 130304812884109)) (node (lf 130856783528078) (lf 9372080992216517935150) (lf 130856783528078) (lf 130856783528078)) (node (lf 139104396091621) (lf 108862053679174) (lf 139104396091621) (lf 139104396091621)) (node (lf 3211559) (lf 8560262110191096102934) (lf 3211559) (lf 3211559)))))) (node (node (node (node (node (lf 286725) (lf 3391789) (lf 1153049058022850582) (lf 286725)) (node (lf 8707709974640019669132) (lf 136350717116456) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 62128917192781) (lf 8855301945472603127860) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507057627309) (lf 1130531063107223622) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 11476787339) (lf 3285391) (lf 134148203872294) (lf 11476787339)) (node (lf 1499191) (lf 138552156323916) (lf 1499191) (lf 1499191)) (node (lf 66526963769417) (lf 9298276018015710412876) (lf 66526963769417) (lf 66526963769417)) (node (lf 68727597867061) (lf 7969624018563054534664) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 118208171532435) (lf 756694358199435294) (lf 140753058463824) (lf 118208171532435)) (node (lf 1548349) (lf 9298077834343338311710) (lf 1548349) (lf 1548349)) (node (lf 12986944728738600517712) (lf 1130537656284774412) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 1693419988130267224) (lf 8707908112678497615880) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 125906229502117) (lf 963870381587324982) (lf 125906229502117) (lf 125906229502117)) (node (lf 14430052551) (lf 8855220876281263800364) (lf 14430052551) (lf 14430052551)) (node (lf 62129454227529) (lf 101166076878884) (lf 62129454227529) (lf 62129454227529)) (node (lf 141304358969569) (lf 8707908115977032499214) (lf 141304358969569) (lf 141304358969569)))) (node (node (node (lf 872488965) (lf 3522875) (lf 891813892295540772) (lf 872488965)) (node (lf 130853629149326) (lf 100067235512366) (lf 130853629149326) (lf 130853629149326)) (node (lf 14564352149) (lf 8855337975369133785142) (lf 14564352149) (lf 14564352149)) (node (lf 140203907735787) (lf 129752774836304) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1171471) (lf 3219847) (lf 1044943977549987910) (lf 1171471)) (node (lf 135802505322647) (lf 139654889193596) (lf 135802505322647) (lf 135802505322647)) (node (lf 761939) (lf 1130481580922486792) (lf 761939) (lf 761939)) (node (lf 16980549861) (lf 828744803935240200) (lf 16980549861) (lf 16980549861))) (node (node (lf 153933104447496) (lf 1134996726899245086) (lf 9076897092324469669996) (lf 153933104447496)) (node (lf 4362592303) (lf 7379472340983537303592) (lf 4362592303) (lf 4362592303)) (node (lf 106994141370981130044981282) (lf 1130522263255973902) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 141303956185305) (lf 738667310071709708) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 57727112241189) (lf 1135017068199903304) (lf 57727112241189) (lf 57727112241189)) (node (lf 57730333810761) (lf 9371846803936382615596) (lf 57730333810761) (lf 57730333810761)) (node (lf 136904835915977) (lf 1107975678689460260) (lf 136904835915977) (lf 136904835915977)) (node (lf 9482770506747171700928) (lf 140749837598740) (lf 9482770506747171700928) (lf 9482770506747171700928)))) (node (node (node (lf 1105927) (lf 3490125) (lf 1044925280483409956) (lf 1105927)) (node (lf 1369155863667114024) (lf 131953475846196) (lf 1369155863667114024) (lf 1369155863667114024)) (node (lf 65426915254295) (lf 9298276005921082507318) (lf 65426915254295) (lf 65426915254295)) (node (lf 9372026984762366017710) (lf 1098997066737025112) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 10671480967) (lf 10603749406) (lf 1099005864776204392) (lf 10671480967)) (node (lf 136902151184553) (lf 8264916051025648255006) (lf 136902151184553) (lf 136902151184553)) (node (lf 2056403) (lf 1062934733338279944) (lf 2056403) (lf 2056403)) (node (lf 140204444672243) (lf 74772159709192) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 10671546511) (lf 819749701120606252) (lf 10671546511) (lf 10671546511)) (node (lf 12819226783) (lf 7084369471799921393704) (lf 12819226783) (lf 12819226783)) (node (lf 7852630117) (lf 138001058529300) (lf 7852630117) (lf 7852630117)) (node (lf 2056427) (lf 1153040261258608652) (lf 2056427) (lf 2056427))) (node (node (lf 1044936279962452104) (lf 1135030262339436640) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1663051) (lf 9371765740242601426990) (lf 1663051) (lf 1663051)) (node (lf 9150634525732254580904) (lf 138004547862566) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3178761) (lf 7969732112650693017622) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13355901063) (lf 3490145) (lf 1153055656032239652) (lf 13355901063)) (node (lf 11363716799950764785700) (lf 123158187999296) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 135804116164759) (lf 9150666030031676768320) (lf 135804116164759) (lf 135804116164759)) (node (lf 1153054011731837160) (lf 1130534364192292972) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 7748434236364146507923) (lf 13691543628) (lf 8560262136579375169606) (lf 7748434236364146507923)) (node (lf 1564861) (lf 7379517371482252951582) (lf 1564861) (lf 1564861)) (node (lf 6510338135) (lf 137998104838156) (lf 6510338135) (lf 6510338135)) (node (lf 9372063017957968363734) (lf 8560181037701221892104) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 1400995) (lf 1008901984982138926) (lf 1400995) (lf 1400995)) (node (lf 1679561) (lf 8855337967672552390696) (lf 1679561) (lf 1679561)) (node (lf 7047274567) (lf 138001058545686) (lf 7047274567) (lf 7047274567)) (node (lf 14093884496544902398014) (lf 78070694592526) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 3020201997) (lf 117658348077086) (lf 3020201997) (lf 3020201997)) (node (lf 1062970472097464460) (lf 9150548926545760272430) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 62129722466349) (lf 130854233006190) (lf 62129722466349) (lf 62129722466349)) (node (lf 3359007) (lf 140749837615126) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1106053) (lf 3277107) (lf 1153055655092715542) (lf 1106053)) (node (lf 3154468879) (lf 98967589650476) (lf 3154468879) (lf 3154468879)) (node (lf 1513271053890756684) (lf 9150503893848021368884) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 139104127393965) (lf 1130534361642156102) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1155085) (lf 3277173) (lf 1062968266563715110) (lf 1155085)) (node (lf 65424633159703) (lf 136353804124246) (lf 65424633159703) (lf 65424633159703)) (node (lf 15101272279) (lf 9372062999808240975958) (lf 15101272279) (lf 15101272279)) (node (lf 139104933028083) (lf 639585919246123016) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 118209782210711) (lf 819744752982736926) (lf 140753326932048) (lf 118209782210711)) (node (lf 4094074925) (lf 9298122870339612098590) (lf 4094074925) (lf 4094074925)) (node (lf 1585320401457315920) (lf 698140415144149006) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 141303956300009) (lf 1153051256106614792) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 8412526037914533249156) (lf 1135007172595253302) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 118210990497927) (lf 8264961094718503436332) (lf 118210990497927) (lf 118210990497927)) (node (lf 66528037642281) (lf 90170356006948) (lf 66528037642281) (lf 66528037642281)) (node (lf 141304358772929) (lf 675621313334919188) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 2483134469) (lf 3440961) (lf 1062950678135930916) (lf 2483134469)) (node (lf 3154485289) (lf 117659421818926) (lf 3154485289) (lf 3154485289)) (node (lf 16443482329) (lf 8855355989767643299894) (lf 16443482329) (lf 16443482329)) (node (lf 16175194343) (lf 134150821412944) (lf 16175194343) (lf 16175194343))) (node (node (lf 1215997189164187654) (lf 3441021) (lf 118759604551760) (lf 1215997189164187654)) (node (lf 1107986675685277846) (lf 6715371534432717832222) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 680011) (lf 85221278269448) (lf 680011) (lf 680011)) (node (lf 9298276040563618513076) (lf 8559964864919107715080) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 153937533648904) (lf 783718705078321192) (lf 153937533648904) (lf 153937533648904)) (node (lf 4228309023) (lf 9371720700947792756776) (lf 4228309023) (lf 4228309023)) (node (lf 1876131) (lf 1071941932995690510) (lf 1876131) (lf 1876131)) (node (lf 9445854497302812360920) (lf 101164465307660) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 2751766537) (lf 1080976068271767619) (lf 2751766537) (lf 2751766537)) (node (lf 12101532535098593321030) (lf 8855401020266358947884) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 132506789388489) (lf 140754334023716) (lf 132506789388489) (lf 132506789388489)) (node (lf 9482761497348356702400) (lf 972858889278717972) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 4764803079) (lf 3359063) (lf 1107975676206120996) (lf 4764803079)) (node (lf 12282405043) (lf 105565330604086) (lf 12282405043) (lf 12282405043)) (node (lf 103367511432038939215151126) (lf 8855337980866691924032) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7584211049) (lf 140751984877656) (lf 7584211049) (lf 7584211049))) (node (node (lf 1171597) (lf 11543273516) (lf 1108015263054217324) (lf 1171597)) (node (lf 1116998273120780456) (lf 9371720695450234617886) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 9224371956932425629850) (lf 1098963530357309448) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 140204444672215) (lf 1071931485487153160) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 122608365592727) (lf 963864889196724268) (lf 122608365592727) (lf 122608365592727)) (node (lf 1581121) (lf 8855256902879259574312) (lf 1581121) (lf 1581121)) (node (lf 16443580645) (lf 1062934734143586324) (lf 16443580645) (lf 16443580645)) (node (lf 14020088513050675216444) (lf 828744804337893390) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 3154485291) (lf 1144046257687216240) (lf 3154485291) (lf 3154485291)) (node (lf 1925323) (lf 8855301942174068244526) (lf 1925323) (lf 1925323)) (node (lf 7449976939) (lf 138005084799014) (lf 7449976939) (lf 7449976939)) (node (lf 3326217) (lf 1153011674626949142) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4899282953) (lf 3260771) (lf 127555697704998) (lf 4899282953)) (node (lf 103916265447589) (lf 139650862661696) (lf 103916265447589) (lf 103916265447589)) (node (lf 8191327264458147414166) (lf 9298077857433082495048) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 140753663525096) (lf 1130538762238869612) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 12147925139) (lf 14362001475) (lf 1153049061244076102) (lf 12147925139)) (node (lf 2056381) (lf 9371765731446508404766) (lf 2056381) (lf 2056381)) (node (lf 6376054815) (lf 1130512367516958732) (lf 6376054815) (lf 6376054815)) (node (lf 9372063017957162926262) (lf 1153030365385375752) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 88253503491431971867082756) (lf 1144009973803499566) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1646725) (lf 7896125290236420390952) (lf 1646725) (lf 1646725)) (node (lf 7449927719) (lf 85222218137622) (lf 7449927719) (lf 7449927719)) (node (lf 141304358953151) (lf 101164599869454) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 90673421238057828838834188) (lf 138549069316126) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 16040845511) (lf 9298167915131978907694) (lf 16040845511) (lf 16040845511)) (node (lf 110016382146554406048989228) (lf 135252279214107) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3522847) (lf 1153030366324899862) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1138823) (lf 3359031) (lf 90165322498084) (lf 1138823)) (node (lf 4228243471) (lf 112161729380396) (lf 4228243471) (lf 4228243471)) (node (lf 1761491) (lf 9371954894725486215220) (lf 1761491) (lf 1761491)) (node (lf 9298240007368015970476) (lf 1130538759688732742) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 9887797121270128132100) (lf 3342711) (lf 140753058463782) (lf 9887797121270128132100)) (node (lf 11437512780695877238806) (lf 136354475212896) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 136904298930391) (lf 9298276037806919712880) (lf 136904298930391) (lf 136904298930391)) (node (lf 139104664576181) (lf 8781289765007005958152) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 963870386419851410) (lf 918821190502998046) (lf 1153049062452035672) (lf 963870386419851410)) (node (lf 12953559213) (lf 9298239963929923944478) (lf 12953559213) (lf 12953559213)) (node (lf 17248821469) (lf 85221680922638) (lf 17248821469) (lf 17248821469)) (node (lf 136905775456441) (lf 6051171644292049518604) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 88858040197222780681601030) (lf 1008911880586788928) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1035945575462789254) (lf 9371765739143089799212) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 108807751488355205487820840) (lf 1044925283906158628) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 141304224686305) (lf 8560027921910960783380) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 11074084997) (lf 3162439) (lf 891802891542118436) (lf 11074084997)) (node (lf 7583686697) (lf 138550143057966) (lf 7583686697) (lf 7583686697)) (node (lf 16443449493) (lf 9150548930943806783542) (lf 16443449493) (lf 16443449493)) (node (lf 16175194287) (lf 17181139024) (lf 16175194287) (lf 16175194287))) (node (node (lf 1171595) (lf 3383707) (lf 135252279214160) (lf 1171595)) (node (lf 101717107974313) (lf 9150341752166807830558) (lf 101717107974313) (lf 101717107974313)) (node (lf 1810635) (lf 891797947497889800) (lf 1810635) (lf 1810635)) (node (lf 69827109511255) (lf 7305649318299359805448) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1269907) (lf 900812295390167080) (lf 1269907) (lf 1269907)) (node (lf 8523341855) (lf 7379481348182792060968) (lf 8523341855) (lf 8523341855)) (node (lf 1990891) (lf 1130538755930636302) (lf 1990891) (lf 1990891)) (node (lf 9445854497302006923448) (lf 140749837533196) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 10920940888539839889416) (lf 1080981569252753494) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 128107668906183) (lf 7084360467899201519662) (lf 128107668906183) (lf 128107668906183)) (node (lf 128108474212521) (lf 138001997414438) (lf 128108474212521) (lf 128108474212521)) (node (lf 3227907) (lf 8707836061681529323540) (lf 3227907) (lf 3227907)))) (node (node (node (lf 2617434119) (lf 3539287) (lf 9076770951952484466724) (lf 2617434119)) (node (lf 16308953267) (lf 123157516910646) (lf 16308953267) (lf 16308953267)) (node (lf 135804250415315) (lf 7896125303430559924288) (lf 135804250415315) (lf 135804250415315)) (node (lf 7584194641) (lf 1071984265065775208) (lf 7584194641) (lf 7584194641))) (node (node (lf 1204243) (lf 12080930868) (lf 140753864425588) (lf 1204243)) (node (lf 499739) (lf 8855220868584682405918) (lf 499739) (lf 499739)) (node (lf 8389369933) (lf 140754333794312) (lf 8389369933) (lf 8389369933)) (node (lf 136905775308983) (lf 972878683709308936) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1843393) (lf 1135001675037114412) (lf 1843393) (lf 1843393)) (node (lf 17248559295) (lf 7379562412976084877352) (lf 17248559295) (lf 17248559295)) (node (lf 1941733) (lf 1130538756333289492) (lf 1941733) (lf 1941733)) (node (lf 9445872513900345131228) (lf 738668409583337486) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 11611234443) (lf 92369580261406) (lf 11611234443) (lf 11611234443)) (node (lf 12249124504285802504266) (lf 8855337970971087274030) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 16040943819) (lf 17181925414) (lf 16040943819) (lf 16040943819)) (node (lf 3211535) (lf 1107967979624382486) (lf 3211535) (lf 3211535)))) (node (node (node (lf 11342520453) (lf 3228009) (lf 17181376550) (lf 11342520453)) (node (lf 134702591025317) (lf 131954818023496) (lf 134702591025317) (lf 134702591025317)) (node (lf 9076798001593970114710) (lf 9298239987019668127816) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577896691) (lf 1130538762373087342) (lf 16577896691) (lf 16577896691))) (node (node (lf 5838659603) (lf 16107462768) (lf 1044953867785797712) (lf 5838659603)) (node (lf 2056383) (lf 7527172388865490616350) (lf 2056383) (lf 2056383)) (node (lf 17114603743) (lf 1130522263121756172) (lf 17114603743) (lf 17114603743)) (node (lf 66528440393817) (lf 1071931485487497224) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 88255274414894044026257412) (lf 1008905283517022260) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1876101) (lf 8855446054063609479208) (lf 1876101) (lf 1876101)) (node (lf 16040927463) (lf 1062934734277804054) (lf 16040927463) (lf 16040927463)) (node (lf 9445881521099733975230) (lf 972855590743834638) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 103915460010125) (lf 98967321215016) (lf 103915460010125) (lf 103915460010125)) (node (lf 130856783528134) (lf 9372026949020989390894) (lf 130856783528134) (lf 130856783528134)) (node (lf 139104127639757) (lf 17181376667) (lf 139104127639757) (lf 139104127639757)) (node (lf 3260709) (lf 1098960780235767830) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1335435) (lf 3359035) (lf 1071946878649942052) (lf 1335435)) (node (lf 61026049810447) (lf 136350985551916) (lf 61026049810447) (lf 61026049810447)) (node (lf 14430134419) (lf 7896071254737473241142) (lf 14430134419) (lf 14430134419)) (node (lf 69826572574767) (lf 118757658394704) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 11610988677) (lf 3449251) (lf 1108019656671526950) (lf 11610988677)) (node (lf 105015777091735) (lf 138554572243056) (lf 105015777091735) (lf 105015777091735)) (node (lf 16711885001) (lf 17181925403) (lf 16711885001) (lf 16711885001)) (node (lf 139104933028021) (lf 666607517010395144) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1543675913) (lf 1080953531370700830) (lf 9003074085033454960744) (lf 1543675913)) (node (lf 16980091053) (lf 9372080983420424912926) (lf 16980091053) (lf 16980091053)) (node (lf 876645) (lf 1130512367651176462) (lf 876645) (lf 876645)) (node (lf 141303956283577) (lf 828744804203675660) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 88859811120685952352403462) (lf 963880277192015939) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535120453641) (lf 9371810775139363586092) (lf 44535120453641) (lf 44535120453641)) (node (lf 108807751488355205353373736) (lf 1071946881670430756) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 141303956250817) (lf 101165002522644) (lf 141303956250817) (lf 141303956250817)))) (node (node (node (lf 1155205) (lf 3293511) (lf 9002902910864219226148) (lf 1155205)) (node (lf 7583834157) (lf 109963242962996) (lf 7583834157) (lf 7583834157)) (node (lf 1098999269854691476) (lf 9371954895824997842998) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 17114718439) (lf 1062968269717995608) (lf 17114718439) (lf 17114718439))) (node (node (lf 1302671) (lf 3506559) (lf 1098997068683182168) (lf 1302671)) (node (lf 136901614297257) (lf 6715389548831227346974) (lf 136901614297257) (lf 136901614297257)) (node (lf 1827019) (lf 972862740790706184) (lf 1827019) (lf 1827019)) (node (lf 69826975260759) (lf 8707601867903835865096) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 10551960965571011592206) (lf 1134999476013858856) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 17114341567) (lf 9297942731852075089960) (lf 17114341567) (lf 17114341567)) (node (lf 1876069) (lf 738675560972320788) (lf 1876069) (lf 1876069)) (node (lf 1040507) (lf 972854491232206860) (lf 1040507) (lf 1040507))) (node (node (lf 128105521160329) (lf 1144031964036055126) (lf 128105521160329) (lf 128105521160329)) (node (lf 14564270217) (lf 7379517380278345973806) (lf 14564270217) (lf 14564270217)) (node (lf 136904835670185) (lf 138003205521446) (lf 136904835670185) (lf 136904835670185)) (node (lf 3449251) (lf 738672804811276310) (lf 3449251) (lf 3449251)))) (node (node (node (lf 10134560903) (lf 3375457) (lf 1153049058962374692) (lf 10134560903)) (node (lf 64324987412501) (lf 139650191573046) (lf 64324987412501) (lf 64324987412501)) (node (lf 135804250415303) (lf 8855401031261475225664) (lf 135804250415303) (lf 135804250415303)) (node (lf 141303419363565) (lf 140753058881640) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 10134659219) (lf 12886237248) (lf 1071965570347958342) (lf 10134659219)) (node (lf 1007679) (lf 8264952079822667284510) (lf 1007679) (lf 1007679)) (node (lf 1810637) (lf 698140415009931276) (lf 1810637) (lf 1810637)) (node (lf 140204310323415) (lf 1107986672530669576) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 319523) (lf 864786796906020910) (lf 319523) (lf 319523)) (node (lf 1153027620231151800) (lf 8855301938875533361192) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1876133) (lf 85222217793558) (lf 1876133) (lf 1876133)) (node (lf 9335178535360133824700) (lf 8781388847497343172622) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 8633859947400709554314) (lf 100066161770526) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 13758980237) (lf 9298077843139431333934) (lf 13758980237) (lf 13758980237)) (node (lf 1941613) (lf 138003206307928) (lf 1941613) (lf 1941613)) (node (lf 3375385) (lf 972878684648833046) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1006739467) (lf 3162479) (lf 118753162035238) (lf 1006739467)) (node (lf 9002857885867424759956) (lf 117661435084876) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6510288983) (lf 9150548943038434689100) (lf 6510288983) (lf 6510288983)) (node (lf 16309182643) (lf 140754334679156) (lf 16309182643) (lf 16309182643))) (node (node (lf 30238650327059) (lf 16912769148) (lf 1108004263508508752) (lf 30238650327059)) (node (lf 1400987) (lf 9371846796239801221150) (lf 1400987) (lf 1400987)) (node (lf 2089183) (lf 1130533258238197772) (lf 2089183) (lf 2089183)) (node (lf 1693419988264583272) (lf 8560262102494514708488) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 99517145063557) (lf 1144013272338382900) (lf 99517145063557) (lf 99517145063557)) (node (lf 12027664485213765386246) (lf 7084333445201925619756) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 16040911047) (lf 140747891458070) (lf 16040911047) (lf 16040911047)) (node (lf 141304359002353) (lf 1098956382189256718) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 846771849111306380) (lf 112161460944936) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 130856783495310) (lf 7084369478396991160372) (lf 130856783495310) (lf 130856783495310)) (node (lf 132507057823949) (lf 138001997496390) (lf 132507057823949) (lf 132507057823949)) (node (lf 3227943) (lf 8707836062781040951318) (lf 3227943) (lf 3227943)))))) (node (node (node (node (node (lf 548869) (lf 3178801) (lf 9076861016248450646038) (lf 548869)) (node (lf 1062952877763625100) (lf 138549740404776) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 62128917192777) (lf 9150449850652492824628) (lf 62128917192777) (lf 62128917192777)) (node (lf 139104127590605) (lf 1062958374113345606) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 13624270987) (lf 3342703) (lf 135247849717798) (lf 13624270987)) (node (lf 65424633258023) (lf 139651667968076) (lf 65424633258023) (lf 65424633258023)) (node (lf 6510288969) (lf 9372062994310682837068) (lf 6510288969) (lf 6510288969)) (node (lf 68727329300533) (lf 1152998479547695112) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 118209782145171) (lf 774708756708950046) (lf 1071986461069115472) (lf 118209782145171)) (node (lf 4362575925) (lf 9371864810638310735902) (lf 4362575925) (lf 4362575925)) (node (lf 12986944728738600517712) (lf 1107970729880502284) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 141303956300021) (lf 1153049057083326472) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 125906229436549) (lf 1008906383028650038) (lf 125906229436549) (lf 125906229436549)) (node (lf 15503794375) (lf 9150368781461153497132) (lf 15503794375) (lf 15503794375)) (node (lf 66527500738633) (lf 138001058660388) (lf 66527500738633) (lf 66527500738633)) (node (lf 141304358969537) (lf 9076861011850404134926) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 1409359877) (lf 3350935) (lf 101166076264484) (lf 1409359877)) (node (lf 1071961176664260750) (lf 105564793733166) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 2007251) (lf 9150485880549023481910) (lf 2007251) (lf 2007251)) (node (lf 16175194347) (lf 138004547862608) (lf 16175194347) (lf 16175194347))) (node (node (lf 25840603750411) (lf 3375485) (lf 1071965575314260038) (lf 25840603750411)) (node (lf 855785096552530070) (lf 6346436652957855711262) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 1007709) (lf 1130485978969063432) (lf 1007709) (lf 1007709)) (node (lf 139104664461493) (lf 7305586267904576503816) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1261056275651919880) (lf 1144003926154002462) (lf 9076897093423981297774) (lf 1261056275651919880)) (node (lf 4362592287) (lf 7527046293573482151976) (lf 4362592287) (lf 4362592287)) (node (lf 1892581) (lf 1044920335231418382) (lf 1892581) (lf 1892581)) (node (lf 141303956185273) (lf 7969732107153134878732) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 2751782921) (lf 1144024267454660680) (lf 2751782921) (lf 2751782921)) (node (lf 48933703852041) (lf 8855355984270085161004) (lf 48933703852041) (lf 48933703852041)) (node (lf 136904835915945) (lf 1130538757407031332) (lf 136904835915945) (lf 136904835915945)) (node (lf 9482770506747171569856) (lf 891794095449096212) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 1006706695) (lf 3178833) (lf 1062939679261327396) (lf 1006706695)) (node (lf 1466419) (lf 136351522422836) (lf 1466419) (lf 1466419)) (node (lf 65426780905495) (lf 9372080996614564446262) (lf 65426780905495) (lf 65426780905495)) (node (lf 1974385) (lf 1130537661385048152) (lf 1974385) (lf 1974385))) (node (node (lf 11745222791) (lf 11275624488) (lf 1108013064030961768) (lf 11745222791)) (node (lf 864792845495992488) (lf 8855211861385427648542) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1728667) (lf 1130533257969762312) (lf 1728667) (lf 1728667)) (node (lf 136905775538391) (lf 972852292208607240) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 12819095703) (lf 864785697394393132) (lf 12819095703) (lf 12819095703)) (node (lf 17114325167) (lf 7379517376979811090472) (lf 17114325167) (lf 17114325167)) (node (lf 7315693605) (lf 1130512368053829652) (lf 7315693605) (lf 7315693605)) (node (lf 2072701) (lf 9076861010750892507148) (lf 2072701) (lf 2072701))) (node (node (lf 127555698237576) (lf 1144037461594194016) (lf 127555698237576) (lf 127555698237576)) (node (lf 1679563) (lf 7527136368864564609070) (lf 1679563) (lf 1679563)) (node (lf 9150666052579047833768) (lf 130852286480422) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3211529) (lf 8560027923010472411158) (lf 3211529) (lf 3211529)))) (node (node (node (lf 891795199122014343) (lf 3514795) (lf 108863999754278) (lf 891795199122014343)) (node (lf 101716973740197) (lf 131954281152576) (lf 101716973740197) (lf 101716973740197)) (node (lf 122609976533143) (lf 9372026958916594040896) (lf 122609976533143) (lf 122609976533143)) (node (lf 132507124990184) (lf 1099008061853302892) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 1220629) (lf 13690830915) (lf 8707836089169320017990) (lf 1220629)) (node (lf 1548467) (lf 8855256897381701435422) (lf 1548467) (lf 1548467)) (node (lf 8523620447) (lf 101165472776204) (lf 8523620447) (lf 8523620447)) (node (lf 9372063017957968363702) (lf 8707754990291166740488) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 1466531) (lf 1080959579020197934) (lf 1466531) (lf 1466531)) (node (lf 15369609417) (lf 9150485872852442087464) (lf 15369609417) (lf 15369609417)) (node (lf 7047274535) (lf 891797948437413910) (lf 7047274535) (lf 7047274535)) (node (lf 14093884496544365527102) (lf 972855590743490574) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 7315234853) (lf 123155906297886) (lf 7315234853) (lf 7315234853)) (node (lf 16040681671) (lf 9298122879135705120814) (lf 16040681671) (lf 16040681671)) (node (lf 68726792429645) (lf 138004682702958) (lf 68726792429645) (lf 68726792429645)) (node (lf 3408159) (lf 891795194960723990) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1138821) (lf 3375413) (lf 1153056754604359702) (lf 1138821)) (node (lf 7449468971) (lf 100067101294636) (lf 7449468971) (lf 7449468971)) (node (lf 1513271053890756680) (lf 8265105214304626065460) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 9298240007368016167116) (lf 1098987171132375110) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1206988890263601156) (lf 3252619) (lf 1071975465952673830) (lf 1206988890263601156)) (node (lf 11437260579116744491030) (lf 138552827412566) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 14564384969) (lf 9150666047623862812768) (lf 14564384969) (lf 14564384969)) (node (lf 16712114419) (lf 7969633025762309292040) (lf 16712114419) (lf 16712114419))) (node (node (lf 118209782145159) (lf 864780749256523806) (lf 140753461166160) (lf 118209782145159)) (node (lf 8389107765) (lf 9371909846634584522782) (lf 8389107765) (lf 8389107765)) (node (lf 1585320401323098192) (lf 1130485979371716622) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 141303956299993) (lf 1153052355618258952) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 8412526040113556504708) (lf 1144014371850010678) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15503909063) (lf 8855256905078282829868) (lf 15503909063) (lf 15503909063)) (node (lf 62129453998121) (lf 137999715794980) (lf 62129453998121) (lf 62129453998121)) (node (lf 141304224751857) (lf 828752501322055700) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 2483200005) (lf 3506497) (lf 1098979475154960420) (lf 2483200005)) (node (lf 4362461229) (lf 123156980039726) (lf 4362461229) (lf 4362461229)) (node (lf 14832836757) (lf 9150503894947532996662) (lf 14832836757) (lf 14832836757)) (node (lf 132507192058031) (lf 138005084799056) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1215997190170861574) (lf 3506557) (lf 127555697705040) (lf 1215997190170861574)) (node (lf 1107989974287310998) (lf 7379454321087469649950) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 104576584825608356753915930) (lf 137997836402696) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 2023543) (lf 8707538817509052563464) (lf 2023543) (lf 2023543))) (node (node (lf 153937533632520) (lf 810740302842593320) (lf 153937533632520) (lf 153937533632520)) (node (lf 8523341879) (lf 6641611585233067819048) (lf 8523341879) (lf 8523341879)) (node (lf 1925351) (lf 1130534357884059662) (lf 1925351) (lf 1925351)) (node (lf 9445854497302812360888) (lf 76971182964748) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 7046766629) (lf 1117004868713644108) (lf 7046766629) (lf 7046766629)) (node (lf 14564270279) (lf 9150666019036560490540) (lf 14564270279) (lf 14564270279)) (node (lf 132506789388457) (lf 12349300774) (lf 132506789388457) (lf 132506789388457)) (node (lf 3162371) (lf 1062930883168305172) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1543626759) (lf 3408215) (lf 140748494864420) (lf 1543626759)) (node (lf 12148170899) (lf 109963377180726) (lf 12148170899) (lf 12148170899)) (node (lf 103367511405016791359471638) (lf 9150485886046581620800) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 7584211025) (lf 140754334449752) (lf 7584211025) (lf 7584211025))) (node (node (lf 1171593) (lf 11678277678) (lf 140753327554668) (lf 1171593)) (node (lf 1116998273120764072) (lf 6715398556030482104350) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 1810525) (lf 1130537656016338952) (lf 1810525) (lf 1810525)) (node (lf 140204444672183) (lf 140746615472136) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 8191210140077751713934) (lf 1008900885470511148) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 175926223028284) (lf 9150404808059149271080) (lf 175926223028284) (lf 175926223028284)) (node (lf 1908965) (lf 1130533258775068692) (lf 1908965) (lf 1908965)) (node (lf 14020088513050138345532) (lf 738668406764765198) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 3020251147) (lf 1135043456478969976) (lf 3020251147) (lf 3020251147)) (node (lf 1663115) (lf 9298023799943902789678) (lf 1663115) (lf 1663115)) (node (lf 16040960235) (lf 138005219033126) (lf 16040960235) (lf 16040960235)) (node (lf 3195149) (lf 101165136396310) (lf 3195149) (lf 3195149)))) (node (node (node (lf 9740205152082650513412) (lf 3342691) (lf 130854232637478) (lf 9740205152082650513412)) (node (lf 103916265447573) (lf 112163608428616) (lf 103916265447573) (lf 103916265447573)) (node (lf 9076798002144061571222) (lf 8855401035659521736776) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1990771) (lf 140754334613612) (lf 1990771) (lf 1990771))) (node (node (lf 12147925125) (lf 15033172003) (lf 9076861042636729712710) (lf 12147925125)) (node (lf 1564851) (lf 7527136360068471586846) (lf 1564851) (lf 1564851)) (node (lf 8523603999) (lf 85221547048972) (lf 8523603999) (lf 8523603999)) (node (lf 9372058511608756486326) (lf 972852292208951304) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 88255274414894044227608610) (lf 819754099167117364) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 15369576581) (lf 8855401018067335692328) (lf 15369576581) (lf 15369576581)) (node (lf 7986798663) (lf 82471627128854) (lf 7986798663) (lf 7986798663)) (node (lf 141304358887647) (lf 1107986672933322766) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 95119232770189) (lf 139648580960286) (lf 95119232770189) (lf 95119232770189)) (node (lf 14966907023) (lf 9371954891426951331886) (lf 14966907023) (lf 14966907023)) (node (lf 139104396091627) (lf 135252279517302) (lf 139104396091627) (lf 139104396091627)) (node (lf 3178789) (lf 972859988790345750) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1204359) (lf 3408183) (lf 972867685371396132) (lf 1204359)) (node (lf 7449468943) (lf 117659287601196) (lf 7449468943) (lf 7449468943)) (node (lf 1990867) (lf 9150666023434607001652) (lf 1990867) (lf 1990867)) (node (lf 9298226494919463764140) (lf 140750777180230) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1207006484530044932) (lf 3375481) (lf 1108015258624950310) (lf 1207006484530044932)) (node (lf 11437512784544503480342) (lf 138553498501216) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 136903762043081) (lf 9372063014101892137072) (lf 136903762043081) (lf 136903762043081)) (node (lf 16443662517) (lf 1152999579059339272) (lf 16443662517) (lf 16443662517))) (node (node (lf 963870385950048390) (lf 963857187447529502) (lf 9076861052532334362712) (lf 963870385950048390)) (node (lf 16980123837) (lf 9372026940224896368670) (lf 16980123837) (lf 16980123837)) (node (lf 17248821465) (lf 137998239055886) (lf 17248821465) (lf 17248821465)) (node (lf 136905775325369) (lf 639588118269378572) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 88859811120685952419553314) (lf 1080969474624847936) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1646665) (lf 7379562415175108132908) (lf 1646665) (lf 1646665)) (node (lf 108807456308923179341512744) (lf 1130531060825522212) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 141304224686273) (lf 8707601874500905631764) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 1122437) (lf 3211591) (lf 7969885242734605287460) (lf 1122437)) (node (lf 7583834159) (lf 139649654702126) (lf 7583834159) (lf 7583834159)) (node (lf 2007261) (lf 9298122883533751631926) (lf 2007261) (lf 2007261)) (node (lf 17114718443) (lf 17181925456) (lf 17114718443) (lf 17114718443))) (node (node (lf 11745222791) (lf 3408255) (lf 17181376592) (lf 11745222791)) (node (lf 136901614297269) (lf 9297915704756752678942) (lf 136901614297269) (lf 136901614297269)) (node (lf 2056413) (lf 1130512367248523272) (lf 2056413) (lf 2056413)) (node (lf 69827109511223) (lf 738665111048454152) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1269899) (lf 1008898686447255592) (lf 1269899) (lf 1269899)) (node (lf 12953575607) (lf 8264925063722461151272) (lf 12953575607) (lf 12953575607)) (node (lf 1925283) (lf 140747891392526) (lf 1925283) (lf 1925283)) (node (lf 9445854496202495295672) (lf 891789697402585100) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 101716168319113) (lf 1080981565829988419) (lf 101716168319113) (lf 101716168319113)) (node (lf 119310502125705) (lf 8264952088618760306734) (lf 119310502125705) (lf 119310502125705)) (node (lf 136905372803273) (lf 10402529318) (lf 136905372803273) (lf 136905372803273)) (node (lf 3293443) (lf 8707908119275567382548) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4764917767) (lf 3359067) (lf 8707908128071660404772) (lf 4764917767)) (node (lf 16308920467) (lf 131953610063926) (lf 16308920467) (lf 16308920467)) (node (lf 119311441748119) (lf 8855355995265201438784) (lf 119311441748119) (lf 119311441748119)) (node (lf 7584161873) (lf 1130534363923857512) (lf 7584161873) (lf 7584161873))) (node (node (lf 1543675923) (lf 12080144436) (lf 972886377069412422) (lf 1543675923)) (node (lf 1007677) (lf 9150368773764572102686) (lf 1007677) (lf 1007677)) (node (lf 1843421) (lf 698136016963354636) (lf 1843421) (lf 1843421)) (node (lf 140204310421719) (lf 1044936277747367944) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 15033958558) (lf 1144008874291871788) (lf 15033958558) (lf 15033958558)) (node (lf 12953559225) (lf 7527136365566029725736) (lf 12953559225) (lf 12953559225)) (node (lf 15906676901) (lf 140747891441684) (lf 15906676901) (lf 15906676901)) (node (lf 9445872513900345131196) (lf 7969732108252646506510) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 15772000427) (lf 94568603549726) (lf 15772000427) (lf 15772000427)) (node (lf 100344827939109294114947084) (lf 9150485876150976970798) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040943787) (lf 138001998348358) (lf 16040943787) (lf 16040943787)) (node (lf 3244303) (lf 140747554996246) (lf 3244303) (lf 3244303)))) (node (node (node (lf 13490004101) (lf 3309929) (lf 108857020432422) (lf 13490004101)) (node (lf 134702591025301) (lf 136352864600136) (lf 134702591025301) (lf 134702591025301)) (node (lf 1777753) (lf 9372026963314640552008) (lf 1777753) (lf 1777753)) (node (lf 16443662547) (lf 140754334629998) (lf 16443662547) (lf 16443662547))) (node (node (lf 3691241495) (lf 16107044931) (lf 1062968266563715152) (lf 3691241495)) (node (lf 1466539) (lf 7896107270340352737310) (lf 1466539) (lf 1466539)) (node (lf 1827031) (lf 1044920335097200652) (lf 1827031) (lf 1827031)) (node (lf 66528440295513) (lf 1098953083654373384) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 99517413531813) (lf 1080962877555081268) (lf 99517413531813) (lf 99517413531813)) (node (lf 125358017413252) (lf 9371954888128416448552) (lf 125358017413252) (lf 125358017413252)) (node (lf 16577798375) (lf 1071941933532561430) (lf 16577798375) (lf 16577798375)) (node (lf 9445881521099197104318) (lf 1044913185855504398) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 130304812884133) (lf 100066832859176) (lf 130304812884133) (lf 130304812884133)) (node (lf 122059348295822) (lf 9298276001523035996206) (lf 122059348295822) (lf 122059348295822)) (node (lf 139104127639725) (lf 17181376635) (lf 139104127639725) (lf 139104127639725)) (node (lf 3309861) (lf 1107967979624726550) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1335443) (lf 3391803) (lf 1098968476816818212) (lf 1335443)) (node (lf 61026049777679) (lf 138550008840236) (lf 61026049777679) (lf 61026049777679)) (node (lf 16309182611) (lf 8855301946572114755638) (lf 16309182611) (lf 16309182611)) (node (lf 69826438324271) (lf 138003205521488) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 13758472325) (lf 3506553) (lf 140753863868454) (lf 13758472325)) (node (lf 135802505339063) (lf 139654083887216) (lf 135802505339063) (lf 135802505339063)) (node (lf 136904298930377) (lf 698134917183275016) (lf 136904298930377) (lf 136904298930377)) (node (lf 16712114405) (lf 8559955857719852957704) (lf 16712114405) (lf 16712114405))) (node (node (lf 5972877333) (lf 1080950779504255006) (lf 9076861061328427384936) (lf 5972877333)) (node (lf 1135012671898681516) (lf 6420241649148895789096) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 942181) (lf 85221681266702) (lf 942181) (lf 942181)) (node (lf 136905641238745) (lf 738667307253137420) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1384489) (lf 1008916278633300040) (lf 1384489) (lf 1384489)) (node (lf 57730333745223) (lf 7527172396562072010796) (lf 57730333745223) (lf 57730333745223)) (node (lf 136905372803303) (lf 1130534359360454692) (lf 136905372803303) (lf 136905372803303)) (node (lf 141303956119745) (lf 972878684514615316) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 11074183301) (lf 3342663) (lf 9076689887159191650340) (lf 11074183301)) (node (lf 7583834153) (lf 112162266251316) (lf 7583834153) (lf 7583834153)) (node (lf 1761367) (lf 9150666024534118629430) (lf 1761367) (lf 1761367)) (node (lf 140203773452463) (lf 1130533263338471512) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1433743) (lf 3539327) (lf 1108004267937939544) (lf 1433743)) (node (lf 106115288703145) (lf 7379472335485979164702) (lf 106115288703145) (lf 106115288703145)) (node (lf 2056415) (lf 1130522262853320712) (lf 2056415) (lf 2056415)) (node (lf 69826975162455) (lf 1153011673687425032) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 10551960982613777399830) (lf 1144006675268616232) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12819292335) (lf 9371729708147047514152) (lf 12819292335) (lf 12819292335)) (node (lf 7315726437) (lf 85222083575828) (lf 7315726437) (lf 7315726437)) (node (lf 2072827) (lf 1044912086343876620) (lf 2072827) (lf 2072827))) (node (node (lf 101166412497032) (lf 1144031961552699459) (lf 101166412497032) (lf 101166412497032)) (node (lf 15638012041) (lf 8264961095818015064110) (lf 15638012041) (lf 15638012041)) (node (lf 9150666052579048063176) (lf 127553751547942) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3482023) (lf 828752501456273430) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13355786375) (lf 3408225) (lf 9076861023945032040484) (lf 13355786375)) (node (lf 33538661720085) (lf 109964048269376) (lf 33538661720085) (lf 33538661720085)) (node (lf 119311441649815) (lf 9150548936441364922432) (lf 119311441649815) (lf 119311441649815)) (node (lf 141303419363561) (lf 140754334580840) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 12013707411) (lf 12885450816) (lf 1098987168514834502) (lf 12013707411)) (node (lf 417835) (lf 8855247890182446678046) (lf 417835) (lf 417835)) (node (lf 2072797) (lf 738675560435449868) (lf 2072797) (lf 2072797)) (node (lf 140204310323383) (lf 140749837500424) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 352291) (lf 900815593925050414) (lf 352291) (lf 352291)) (node (lf 581699) (lf 9150449844055423057960) (lf 581699) (lf 581699)) (node (lf 1892455) (lf 137998775926806) (lf 1892455) (lf 1892455)) (node (lf 2089087) (lf 9002749776382260445198) (lf 2089087) (lf 2089087))) (node (node (lf 1417261) (lf 105563719991326) (lf 1417261) (lf 1417261)) (node (lf 15906611405) (lf 9371864819434403758126) (lf 15906611405) (lf 15906611405)) (node (lf 68726792478797) (lf 138004280049768) (lf 68726792478797) (lf 68726792478797)) (node (lf 3424537) (lf 1044936278686892054) (lf 3424537) (lf 3424537)))) (node (node (node (lf 9597722763) (lf 3211631) (lf 127550328799270) (lf 9597722763)) (node (lf 9002839869819446395028) (lf 123158993305676) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 66526426882121) (lf 9150666036628746534988) (lf 66526426882121) (lf 66526426882121)) (node (lf 9224480056519836713138) (lf 140754334695542) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 47832446984211) (lf 16912449603) (lf 140751984590928) (lf 47832446984211)) (node (lf 2056363) (lf 7896125284738862252062) (lf 2056363) (lf 2056363)) (node (lf 1826975) (lf 1071941932861472780) (lf 1826975) (lf 1826975)) (node (lf 1693419988264583256) (lf 8707836055084459556872) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 125906229469349) (lf 864791194952532022) (lf 125906229469349) (lf 125906229469349)) (node (lf 12027736542807803314182) (lf 7379481350381815316524) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16577781959) (lf 140754333909014) (lf 16577781959) (lf 16577781959)) (node (lf 141304359002337) (lf 140747018469390) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 1062952877763674276) (lf 117659019165736) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1071978770662473870) (lf 8264961099116549947444) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 132507057823917) (lf 972886381565771846) (lf 132507057823917) (lf 132507057823917)) (node (lf 3309863) (lf 8781623039076013375510) (lf 3309863) (lf 3309863)))))))
set_option maxRecDepth 524288 in
private def p41305 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x105421c83dd08ce1332953c3f104223d52952c727209d4a8e0ed8302a54315e41da839508be4a7e94c8fc2a51b05742b8828d033549ae8229035251a49aa94ec15d0ae6066a239c47320914a3680a804d25364a34037529b804e4a5a94cc11d252f10cc7c95295804e47a2949c1451ea94a4632f904ea51f08440cc526ba086409c9459035208640549478715054249ac166812302a245d47c9526b8ae60134946926b00dd4a3e81a857302ba410c026904d251220f442d87ff03360a1414681231f863e4c06e9175022e0524214846aa51b1f34413883f23fd4a2e0908fc2a5130d7c2b7844107014a1e92d8198a50b105423a52838a2e128292dd25b10014a06218904aa4ff1bc42309275a4ea128293ec1231f2549ee07d8380a4f3216c3ff52778e52413a93ac517209d49ce0ae819b24ba0664142904d041249c62bd876b241a49be29a864488b714fc2cc445788b6115c266526d86fe001e8eb8870800b405403290350ae601847aa8003000200140038211248e066409c8801104e20fc1c0843f08820454150904ca4d7009c7c980dd0006067c81382a1202a044409c8145248e3d52934c2130331499e3e69265904e20fc1bf44738ed6413a1bec35f06f911c623884bb08e5498e20a846ea4c319d492fc5590a754976146923aa4b7209c43c8594a4b300a40128f24a4af15bc2238380a4ab216c3e5525380ba01ea928c57f055f017c1ca42ad855a0bbc157524f809e01f4005523b82ba48ea926c0352497017c03d5249817a0452923c15d0422066405492458ffa490e44787d6a483117c1ca523f80220034088523d801a044a91dc56700aa066a385c6750e161baa141c17d01de09fe14182e704fd48e6098873d09ce0cd43b2912f027d48de27b838508d548d627e86310ee145ae1a3916a823312dc25883430ee9045608c8017022948ce367919ea4630f1c1fb461981ba03c230ac6190a521852917c5650b3148b62ae818ea4570a840e0522988521332913c5cf0c89489633a86aca44719d414fc5590d590a6e14f829b0605488619f82a6a43f0374089521d8a4e14a4322521b904e21e290cc8a3106a0dfa0f5c5650ace41da0b8c15b005a07ac0b852178cea4832376c7410e7e1e9a374c6e90a621bb2454c2e31152229a90ac33922dd484e45f882585c620cc41252118526483e45c8819913a2062906c57b0ed61b9a905c4170cfd4826452888aa40f09a4078520582ca075401052038ed619128f4c04d23d1480600c853aa3ff15cc1bfc35f06fd42fe86986f9217d1fd61af8059070105d62a481750d161fd4446c885111947f61268302a3f71bd485c51f990621f128eec39d23b947de27983f6a3eb01bc3f8c7f1114a1f1a8f9c8751017223c40551f18b2e47be0cc91ed906221c28f2c8a3100d47768ee91e500dd47ae8eb8846a3d30d7c1bf91e780de20d48f2c8a30f89478e1d4839b196d47860e98220a3bf14ec3a18679099947761af815d0ff220d40cd86bb0701476e1dd85bea3b315d42e048a9916a20723ddc8a90f76217c284489b915a1bfc3dec7bd11350dee1af837aa3af228c41a51d582b605c23a5c73b0e951d2639d8748a3a71cec187874a8cef1d0c33b476f8ede109c26646778cee13328e8c6a90eb1473e28083490eed47363a084f90dc21dd28e5c131065a03dc09f51c98b6e19b28e3c6a50d2614ea8e2c73d0d6a1d828e1c3110bd61d3a8e0c86510ce20ba3adc741067a13d43c687750af60c5c26d875b237f173c8d851bb89ea46ea8dec73f09be1a6c3ae51bb8e821e348dcc33d0eed46de22691b590a21fa28d9c4e10eb546c639f87590eb619d42a9853aa35f058c01a855b04ea06dc0c651ad80161ece3d987b0a3571d043628775097619fa8d4c50b0ece469e459885c8fbf22743ef51a5868e1de28d1c64d0ac2166a8d0c54302e1467e1a18772a33b11741ca519b884e10dc266451f8d86147c2cc519984aa0c0a8cbc4dd07c946563518732a327093415451918036044a8c7c8a310e1463606e81168ef31d043bc518b82c6010c0105189882a13328c3c4dd099921f6451887c9a5b34bc69684cca30b460443951838aba010c1bb5181914a1fc28bfc25b059145f606f8302811704dc045517182f200823f2d1710fc945ee30d82268f871f943e1885d0a1545e62ab8612a2ef0384088517581ba04428b9c0c9044d45c645a885ca2df074c113516da2ca142a8b5c74109fa190c3bb47d1911e1f428b4c7810f0e321243dc88f10f52e663c0860d1731459e39f875a909b22d44264805915620128b2d13510bd214e433885290a31ef44285163862a45523b9c7410ee54586342830f0e99457e2e78610a2bb204c44e88aca2b7074c11145c98aee16fa2e3c5c70a4e1722444c57b0dcd1efe3df8888a2b322cc453422b85620bdc115515782ca059c181515583a6080a8a9c3cb0999454639f831d0c1a1d728a7c3232279453689f834ea29705dc18c81fc902322ac408514984ce450a8a3c24d228545161858a78a287074c18c8302a283039c094513fa26a20aa5dec32506462ef289ec249052544ee3f7883191461fe23e0c7c1106144e606e8020a26f105421e5135915622a2899c829226322d43f2512f917a1fae43387ea916722d4459450f863207fa286c50f09461432896c5db05fa1332895c3cd07e9) (ReplayFast.packedGroup 6 0x1475b83a3254206cc94c8fc3255a4134973928125d31504379922ea5cf013400283a324db159493652ada5ce09ba94cd2991d6d4a962e884cca54300142c181c2a4ff0d94051527d804e01ba920d27f2099486e42d87cb00dd46763a8860ea08b1f3490d85968faf486c3e644578c864692002d045204e4a9481380051d6e115c9509044800b40540d3904508ae15e400283971b1e36343eb8fc300ca0e5492084f708c6410c2a7927c8faf1f5c80a828d233a41323ebd0450a9e1f5a953c0652481109621284cc8faf411422b8579000a0e5c6c78d8d0fae410c0908fc300ca0e5427b846324fb20ec93e529187de13323ebc457252240540ae804b254e41342b8819b1002209c4438005072e411422b85790b7e191c6c78d8d072a490427b84531f8604747c9842f099a0fa41f38f55209208443eb52a7800a0e5c82284570af24a7c7e1919da33a4ab294fc06508d20e528ced04508ae4674948c065253d46a626e843c9103084c955483b80820ddc21c83fc903b139c8d447d78fae188a22bd045206a0d7c40e804508ae1bc44408eb700ba3f0c80a8573204e1cac38a8721208641348258443051a19c4361883b1121220622b9035000a41141d092a72085115e40e8045206a0d7c82284571d6e017402d8fc3202a3d540ae8573110215d42bb9049209a087c223828d25e9220622b8eb7204e41140029035037a0e5c2e2854b208e171c40e805b1eaa405402e8fc3008a4a44108857302ba0d7c9748881110e223c41388390ffa1f6c1c1819d020202ba974c5cd0c92188a3ebd04f0cbe19849784457903a01140069035000a0e5c8228d8f1b1a0e84821854f08660ddc7c984dd08424ba42af8575202a41240ae81a7042604740cc8fc30ffa01844478f550fae02b403e8f2507ba115a974d035000a0e84821881d001a41142a7839708420ddc26e84331f2601146c78d8d0b8a16fc0cf8647202a15cc08e8fc300c23d54108928f0ff2228c403824108ae0f741ed92e91e49207681a8005072e411440e90270e564bf297ad2f503390ff61e384cc87f30fe425e83fc903b40d40028397208a409c40e92fda0860e8497e8eb69077221441d83828fa7228c3e952ff911e220240ec005072e411440e92fd837a4bee01b807a903b3adc822800508663e4c97e9015034e04747e1855f009a05742ba9049042606643fe888f0fae153c1cb92fb007a3c9440e8139028a3d5403e80a8903b00141cb8eb7208a153c97e90150aea41242198f93034e04747e192fb0022157c026815d042606644008827107e207297eceb7253e411400283970a9e17140cf804d25f600f40698011202a15cc1af8145247e044c142843f25ea4a7297dcd8f1b1a0ddc26e8421078e115a97cd1e50481115e22b92c709994bde08e8fc2a5eb2004413883f0705090e0ae8242a5e700cc03d52ef8c4620044138886a5530514089529b842206643fe888f0fae02b403e929a903b0d7c089843f070500c645a881d05c50016018800500be3adc0328fc325324ab294bc5b30a75224e2bc92a8800b00c40229045206a409c002805d1f86405494b85730de21cac38a8721208641348258443251219c41468892a52f405402d8f550422011402e8fc30ae605740de835f252e410c2218381107a216c3ff819d051a41342bb92b4a53703447925297a02a016c7aa805d1f860344792929b252d4b9e1ad904ea537035c01592e6800b00c481a90150ae63adc81392ef00c23d5402281a7251e1fe445187c500de4a6c0029042a5e341242e69046a51f05740d3928ea5df3adc7e1812120864a6c81a9015008a069c037857306be1f343e5882710b620fc3ff838101f64a72961c4f30a314ace33a86e4a4b3152c2e7865b0c2500c692c8eb7208a00c495992c2a5db491405652c3a04e4a860de92b680634114959903524b23adc8229027077e00c47e19015037a01ec0de857300b2057495080cf050a3d5410892c280630efc0de807b004600cc0188f931e4a035c0678f5525ce4052975c43f02294ba60f49046a5434a8491f52e78ae601640ae835f00fa084492787b90f6e1ec4413885b114a20fc3ff87d50702067408080a8a5cb02b4971d24310714b8626184bd08d54b7e17b8220a5bb033c7aa42438332090c8f2d1e50ff14b6e1748220a5b314ac3725291a522412295ac3bf25694b2e01e92ca912720f444986c2a5af1184150811484df0a84166426984de09a418152d5878e0fea969c43f0dd149062bc83b524814b462998020a59f0a64181525786be0a3492b929d24f349e441e52cd8a9600f41d892cb87c60dda1f0c3e107ba1332954c54f25514b2627b84cca58f1444250519d8aee0ed48ce52c58ad60dfa961c19d24cb499440052c18d8a14ea95fc04d25114af627e8778a577146c8f452b980964052957c06f0242048c01190271f863e4c13b8618a4b34abc92c486b914a21ac292489390b6224a95bc57907624ad62a785c4a5674a9481352b1800602b2957c1a720294ab60909042a55741241f88f54a5530ec42df52a78e56409a950c15105994a2e21f8285022d49ae2b991e8a4b3411493592a12086405402592590f96216c3ff83b1009605742bc8395251641342b88199254e084c824528b88d24a2a92cc5791b1e363403781210246008c92c8fc31f260ec42a78377072a)) (q (ReplayFast.packedGroup 6 0x1fb641987ec8fc720cc3f1484590ce2192413c86710891f8643387e08f73209c3dc47db904e1f6a3e6c8270f9920f642d883c8fb3216c3ec4813913a204a40fc8ab103d1ed645587b4908722ac42144af916a12ba40ac8b51029092e442824a909322144484823911e21223e7c8a50f9d1ebe45187ae8a4b21bc292482190da1492257c857095d207e42c84ae8827212c20942e390460b8a406c82105c51ed640f82e284972034125400b8f6a002a3d7c7af00151ee63dc800aa09b014c962504b80b24a72824c3a1257d411e0b1922ca0871d0c90541718a8e05c281ac7412469409e02c91fea02b1cfc8d94fc38e8246e2072c13501c919fe3a1867e83bb05940ee47718e821dc23bac7410ee91dde3a08776831f058c0c7418d82c606320c4c1630311062e0b1818a8bb71d142ed47598e7e1d623abc73f0ead1d5639f875484b3059c12c414f8266053a3aec73f0eb9115e27e84569f2715fc94f4f5586864732792c741239d200627091508e17014c02c8f4e88b70bdc17882a8800b0524002903508b6014c96e43b7882a11aa103cb710e6a2dbc3ce8b58800b052440080050de2081c82183b71f2500160a483b3202a00140d4930910023d54792846308ce1c2a792cf5500a200142b38149100201741ca8f250afa147482482110c9a4bbc9734f9388be49d241ac0b100411c2e028870b000a159c0ae8211106a4a1a792c149100201741ca857d209200142b38f5500a206a4326925b25cd363e28e86229b1b1eac34d87a88e1736340a480051b1e150421b904a840f200400286f70df2409c826904b08d215fc150870a8337159c0ae92f70335080610082e9040d222e25a83fa886f00dc2ac8377086e109c1fe48798c6a199a41ac149006e36340028d8f0ca6193482390490aaa0f9c8c3837690033f0c80a93091eaa00140d4814900aa159c0ae929a8ff300dc1d9807a83f707ec18147b780fa02b2310c1a923e111ce1db845d24a1116e002903508b61edc2398397073e410c218904b0de64902239c7b708b61bc481a8005204e11cc82186f70df24134825904f054219d4310901488e7116c0028473209a1bcc94047cb8b9e183a239d267204e1edc22d86f1000a40d42b284610542405437481a923e211ca3dbc45b0de2001481a856506be05247e187f91f26035c08f90430f960e5c2c8843120961bcc826904f202a057406780d11eaa3c94015924f0f6e216c3ff93028f973f0c3fc8f93023e410c93387cb20291fe681a80050ff20e7c95647f99f86001480a92ab0f9740d400281a908b61bc42b2835f0f96209c400929d01f60e0441e885b10ee49cc82747b1828e04423b7c56510f2463c917445b800a40d43d89043073e40542b28d8f1b1a06a48f79049204e1fe445188710b32166c22d8881209e14f4323904720961d441ad85cf0e3a183c3d283df07b61dba3fcc7b12086405400281a90ff23f0c81a839f02ba15941af92928ff3001481a87b120860e7c80a811f0ff24aac7c947b188661ec47c947b38aaa4b2a3d8c149000a40d43d99015035210c4825902724ce05742b2835f01a2033c7928f55005601f41089247033204e43fd92d7114a41343d88671001603a444547b3a02a00140d4815d206a15941af81491f86035c06780d11eaa3c94108802b0332493c3d987fa8ff305742b2835f245e21c445187f9106a49ec0cd5147867e451a986c0cf07f1499e93380049117222c3445303800a48ec142930ca4e700142b281a923e2165c8248647260649ca945c8271001221e3b586e890f305741af87f9106a066c94583808c430014906904902ba15941af81a90c9a084c8f881990a3a2004413883f110e0e0443c8620a3df06a40ae91a3042647ba43cc43f10f14c360a4803702ba00140cc8213042241247aa9273241a19742958377019610ac985c3c707c94c260678148912b15ec44a51f182ba084c32691f0a3db47b42cb5307806e0ef492953058b9e44aa981c0052603159493252938ff220d40cd819907020a14108843f25254bf61ad82cca5ef47b42cc52f5800e165a95cc3c707e94a0e3949282a5274a4c08a529986be4a62914c43924514abe0ae821f033149de0ae819aa4cf15049404eb78aca499a44ac76b0dc921e63af86e88f9720fc002851f8aca0dfa0a4ceb7000a06cc93b83ab029210fc9579035257240542b381211f860194234904d0dee1f2c0918f930a3e0a148ba8139028a3d54923800300dd147e2b3815d033620044138879112a147a978c51d0b2d4abe00283ab03660d7c2b2804d070220f441a885b114621dc3e28881255e412a440c5410df248ba0a4c0051d6e49dc1d581b30292409c95c81211f86019480a856711022004413887902463e4c8c682a1209a1bdc2cc92ab8a8210ec8254881800a159c0ae81b303324a8444047cb800a06cc3e687cb104e216c43c87ff23464a849554149800a3adc93b84770b0640d41e19027038600140d983ab16c2110482684431f860a8423b8115090611f45b38b6302921c44974c4d70a314a662218380a4ef410c94c9277204d4b9e2be9015209249a60ae9268a5334a648218eb7255a3e4c973845f25ed4b9e8219299075e49d2956c43320854a862b3928e8107020c2665299a0863adc00281b3206a0e8c94c90270e2e1c8c826904b25ce4ba294cd027206a) (q (ReplayFast.packedGroup 6 0xdfc25088390a06495a5e9d1f10202413a2cdd03920263c8c2b3920681af002c06a800500be494492783950abe166c06b8fc92536309494d80051f8e4164637866b06b6312c11c823317422f4c0e982249f933f347c78aae9f8f3f1c0d48fc89f8f4144222905a81af3f1c7de81a901ad2abe5b080f9155d3f365b080fb168d166e02f83950abe493c00580d5000a067c06b859b0382309682c92830cd631bc07d80f9184a3e3c57c459b833e166a7e4d017088a40827c7c4ff1ebf0d040a7459b800a0354005805f249e0e542af80d7009e149c928803706ee0f4482c840b108e208c41888751156405c80c90210dee166a455c2110331035e7e38fbd1f92014410f864b03321ff441892ff10e24bc4311400b80163d3c06a800b1e9622ac002805501ae49ec7a985730a9e3ca41e88f5f1f1e1cac96284a10b8e3d842818647088e0e0c8f5840c9f1f002c7a84f5f81aa002c7a580051156035c07fc1bd1ea1035e9238f5900be49449278567006e10c47b08f5d00f63d7c14686f30c96067c2a0925b2475002e45580d5001603fc06b872b094205541678f8f05993f162b9821122c13e3e12684310a9e10cc962828105ca0ac206bd01111563f1400580d523ba03447e6920b06be10cc0ae804f04223c847c7807d01ae00ac94980aca417477482051a187a23ca601b8b998a9e0dda07fc00b037a22ac8ee903280173f1445580d5000a482c02791a102ba47fc92080d11e523c5403e821106be02b492188390ffa0e0c0ce80ff001600ac2198b98a48347fc00280d52416013c0688f29240f01f482a51ff8ace15cc81c51a1a0260e6c80c4f299e520e6c7914fc580be4bec455805f249e0e5495685271f89415610891a09f8b00dc1bb83c707f613cc27f84a1058a055a455c0051156481c7ab927b07323d4a455c00501aa49048ff88ab1f8a153c0de804f01a249e403e92c5257e0e6480b90550ae6084422380ad25c60e0a95fc54f258a013c8098211257e40fc1469160a58b15dc38a85c4a57f157c2b885c50e2a40fa8ffc03700be22941ca807b0abe067c06891fea483001492092ad806e017c45281c100f54aae29e8376a5433ef40288fc11f8e06a48d9529f8cbe16fa94ec5770e124aca94dd02b03524042949d24300154a3e1bb855908794a1e438859d8b3a146c2cd52818aaa4c2a93dc05f114949e679183991e4d49d6280814ea48340941cc90289f8b3f141cc8fc0a46b0f2c0454d899b12362c266520b9f8e0e6c7e0422b867e08aa8fdc2f70561035601b80d48e171c2c7a791f1204e15cc41c883f10464a2c20582350339413e02990271072490c10880ae9e2b40e40d4901281ab017403d805d01aa22940cf81bd20223d448128573042201440cc87fd248602b403e80d11e41035602e8069000a01ec068923523f6067c06a920b1e2a413c28186f109424742827d20b09123c568278f590cae3c52827c70b209e46cc78a9018a3f703cc00283951f26493c2af8527038241648fd84772482145c0aa81530cd62be46378c4d025a13b419387dd226204fa8fdc19f20b2070493c91fb1eae3d6493a8f60a4f3405c80c902124eb1bdc2cd887510460ddc939c3d1081547ee0cf8051042247ec0cc81390ffa0454921829d057a02b4114807d17a62f5c2418f26a46b017403d819f01a2001491a924701aa0e6c385901923b63ca291ac00500ba034403d819f072a157c8ff81c10a4e493c9208511246947fe90391ff00a208440cc87fd248602b403e8f29074a3c9a905d2731eb23d4c7a786572416409a939d04f081e211c41891d724e640e48139018a4e7499c809870b0a3d499e02882110ace0662827d1510cae40642b991fb209e47c292bc823081d493e2be8394a48f3d641cd8f52a48b1bcc2ca524189420af408a84ff246b0fec1e38376a45b159432b837f241747ac20752079eae0e947ac51ffa02e0e9480c51fb80a208440cc9245015d416632b864f20b147c681391efa4f2412a8eec5170e4a12828edc21100fa15cc8d040d59ea63c8c03e90130422014406a80ad01ba490c08b87fd050a06528e8c70b1eae46cc80b51cf80a646ca8c7d18f204d3c562b2859b10e221d48eb882306fe102c02983d11e2a0f4c7ad91cd8aaa0dda8e2c6570caa415a8e1c4bb09860fda8ddc33f055103567a990131f223c8c0ae821100a200ac03e80ad0faa490c3fe819503320a14290811701aa46b28dcc3cf004146ce81385730422463a8d0c0ad248a0662455c8ab206e0e6c828518f907e4a2c0cc48a38962228a8b0d2ed0339454632b9038a25b13cc918504f82723e56142811497333e541cd8f90916b4bfc31148ab874a0e6481c48a58af20e52451c4b507ed10de2b891dc82eb0ecc21b415b82b605d244ec77f173118862b3862091231d148964881873e2202447c04725412216025928e90df016492b486d81be481a433c6f323f521960ad91a090b71cec8e148598e7e47423adc75b2375215e27591c49097153c8ed413b826204ea0a0c131028105be0ad816e82db056c0b6417382b605ca0a1c131028504fe098813e827b04c409e419d82ba06720cac15d03290e061af8380833305740cc419782ba065a3b1c73d0ec51da639e87688ecb1cf43b247618e7a1d82419c73b22c11d3639d874c87070d7c1c1474f8e761d3a3b3c73d0ecd) (ReplayFast.packedGroup 6 0x45461ce910a9ec331bc78581a7212d31be0688c6f033e433484b8f61200e01540de911f0ace06dc82f8f47005a079443287ef106222ac7c381990426448c8c0887322a20fc4877910b1f8b195c1cd859698df3d1c6378fc523b600dc1de807aa3b7011402f805b21de425c8ed8f869f8b3d1c63790cd006e0ef403d804500be016c87790971f0e06840d4807d20be447c7e285510e56171c14285c5059a15d41ad86689ec33d1c6378f61260d47ce411840a9ec343340cf81b7037a417c88f90970a8607942b391ad0fde1fcc8c08831101621cc9338f872216195c2cb824107363d828e8c051240d46b601681e523a9468621a9124a33b10fc1c15161850a49228a8cc6f0a8210c4892504d8ab606327e6c24123e61672637cc6f076631bc02f904d1f9a417c82cc03500f5413e18c9154a09b3f3482f81b7219931be88b90ef18de447c1cf80d1209a067c84b91cf209d413682c8fcd20be00d48a8818d063241328a8cfcd0aba417a826d05922aa445c8778c6f223e0e7c8269097209e06a41088b3498df43bc88b8c6f0732442a637d04f1f9a417c0dd80350aa2063482c904d21de058c06883191e8e080c03e82f703ae31bc89185750b8a14ec3519042a0b341348778fcd20be00d488b80cf1f0e442c029839920b2447c0dd905b8aa2062a82cc5650cae0dfc41c882324e6460a826d04d21dd413e0678f86a09b0e5c1df911f0aca033c7c3805306fe20f443b904d0352425a826cfcd20be445c4409125235e4332812d18110e6165a7e6c0cf22163f347c39117204a41348778399239e425a826d11701a20ecc2438489212e03fc88f90211e5140968128051212d4096812904f209a447a827d117074a195c20788471062499c84b504d9e52410626e83c7207f03441f25039882a4b22812c39707660efc877922d223d408626e930aa03f01642b99268a03303542cb4fcd8342425a7e4c0510422159c1214fc78aea4a7a7b0c2131ec243ba7e0c55d03193ef617882029f2b15740c54f9189ee4b527b1c4f708d53d861f891229ebb159c0d581989eb7205c1494f598ae60164109918e9eaf181433348b58aca0e6c45a837e9ea3037441a921e885f0d041554425885e10927a7c05725313d2e09c81569e3707cc057c5d3015d3c561e8860e99130cdc1ae459b8a12207c42f451d8a3a166a637c053209a085c9724bd3849a09e25d0c43b04f52bde12a904295cb076c29d48878976130c1fd470b8982132c1fb459b842e188a2c9c52f0c1d14f627f814e825f175c057c08103b9002e0578f4f000a002c2cd83b31ea604bc1df8f588a471224443412f872e04bc0d4902723e2475c14288711ec616747a886f125f904be32b86550c9e3d647ad8f631eba2bdc3938f50815f002c057812f077a405a097c00b077e002c1cb812f000a02bc1bc9019204614f437b86f92042148c80f453da03214f403e80d11e3d14f602985650cae0dfc41c91d72486208c43880ad08161c2c2c9821707a2406c29e8541203a408c2e7901f0cba4672057c12f00a6002c1cb9027107e4a2c2b98211033a20e492180af01ee04bc029800b072e409c41f928b0ae6084441c9243015a01f45d08bd3015d04be005812f0766404a443c47d191104be002800b0b360ecc1df821100a20e5c81c8f1522a247fc572926704861bc4418834d10e2165c2a08887207a409437b82cf059a04bc13b82a11f22047c9504c4b8272308e281815697a704e47ca819c95ef15d42a5865b0b812b9678a8ae481ff06a407f4ae581fe40e2443c3bd076640da401c34306051f8645192c28e1714fc328859285330a6408b459b80f2002a291c0d707f106d63888886825f01448d9903e81ff499c32b8831250d03d61bf864b25e9035e33a87071129035643891d7204d02ae07680e4801702ac06b927b1ea63d3c06a8f4b001600148138839104603fc7e491a10e16102c14280fb047e166c0a88c4a8157035c2c1800b01aa01a40028ae515ee0d7c0298bd31f7a3f240688f1f00fa06d440187e1184602ac3ea924310720dfc1be8523088603d48d6802b025d308e03e805301f20df441c9243104602b411a92731e512f4e57b805301aa002c2b99027107e4a2c611904f01ee2f4a611d0271072490c0298211015a01f45d0c0d11e352bde06b927b2026084406a8fc1009e00140058ae5204a0344791807d234202b43e988470816191c82087270b8d2b960cf81bd15ca473c8084ae5a4f606f4812459b8b362bdc07b8c228b3703ec07c8ae481af002c06a800501ae3d2c7a78f5900aa159c32b81a90b363d4c5d08b61155e03ec221815324ee3d5c25088310de24a1a5d0c0d701aa3d3c0058f59174200122cdc05f0b35309607d8380974306a432b85671e9601d4038859b1ea6409c45ac83923ae208c4388fc68b3706a42b3805524a2493c7b08f5d24ba084c31087fd0a3a22d206bc00b01aa001406b859b01a24a840278fc91e2a309480c8f1f0aca01f432b837f1072490c41180ab015a102c07c822d07a20f4c6378ba1006e406c2ff8376984b013c8ff9027209e20fc07b928b17a708440ce459b81ae002c06a80052542013c0e0819f00ea03442cd8bd306fa20e48eb882310e2309480c85650cae3f1e205859707a24aaa612d1f101ee413a5e9c04f088e110c8e88bd3203240842b287170cae)))) (q (q (ReplayFast.packedGroup 6 0x4e4e2fd85ef0a751a9e34a86a70a754e462739097234e1422630c4e509ce318284bc32f212d4e3e3f2850ca71b130c25e846ea71705049c4c7e50a110ffe4599131066a4d8c0a0861b014a0ffa9c3c41509ee0e14247923708da1abc0799238a70b0cec1a487aaa70702e41c883f8a7033af482b81ab20354dfe2ad818ea6fb190c11242298d9a13e43ba422584520bc4112537b817e18d411353798f061b3481a537780c60e529bac78926e718cc9b7537188b6088a9b7c3470eed4d6e26d935aa6db134c419536b883a03929b4c39124614d9e18b9166a6cb18749b1c33509de1d9a9b0c58d0e094d7e1e7808aa6bb155c0c5535b8f32459a937c53124dd4d6626a874ea6af1cf435b824924261d929aac769225e050a8bdc0a522f506262ab8188a6a71b3c3ba53518f6a205c147515da2ba09929a7c2e905ca0b9c111934d8ed60aa29a5c24904c94d267c983f8a12f139c84b485b89aa216a9a3c2df03c209929a2c635017e0fea9a1c5b903914d063c8933f8d3a1d6299ec3cf016a022a99dc6d90dbe4ce62ff85f30a754c562759314a66f0ca43b2533590a6113244fc845113d4cce0bb824f04f14c5e18e9316a6570274995533183a602fc3218347044d4cbe0bb8278a65b18743b3532b81320082994c177037d4c9e126827ca64b12f41f253238d5e03cc156532189de43ba413c82707a9483e149920f0ec94c7e40c87e8a62f136c98b531d91661d9a98dc0b704414c663e088a0a62f1e5498153158d6a1d92989c1fd0aae0632988c17704f54c3e20a846ca6130e3c29d4f478a563d1a981c60322cd4bfe45788450a094bf630280a104054bde199833515a14bd619a876525e344bc0a052eda26a20ca973c281257f0bdc0ff52a185e207fa94fc5eb15394a668ac874ca52b1bfc93dc7bd1171108e21184cca2731b043b2510b81f60a4a877c32f212f1adc3b24fd1849200c2429c8531179209e41388ae9f77156c0c44f87808247327a3c5350c1d3c2e07986af05553a8e7858f4700b2015c7514f479e163b0c02a8ea69e170124025804d1fa139b62a88035031531be1dc927a907715347c3451d8a9e20ea21cc06122710fce21c851d18de3c2c7368e6b07e60fac7a3802724523eea7a3d0970a3a10e41f890ef18de3c2c885839d1e8e4afa84bc51d08720fc48778c6f1e16442c1ce87c523ae409c84b524380c2454606e918aa24b15cc0cc511fa3ea46b27a3c51d087231bc785804d1e8d445e378859ca19b00a48fa92dca0bf159c2a190078cae165a7c3c5750cbe1c642e04f6189ea1dd27a3c3f121dd046e0a2811a887345440208f4708724a7a7a3d151212e31bc78581a30356417c8669299223d10e68a8910b254210e48a8804118de3c2c7c3804700de04840149007219a4aac82f4439a12e31bc7858f870f8a20c421c888f223d10e63e291d708723d1c8a88041212e14747368e6b0a9e442c950902721de47fc1ee83ed245110e68a890971f0e31bc7858439223e06ac2b3843b224a15047b0911707561be489187d70b313d862199150887331bc785802522a2425c2199117087243bc2b983a11ec247a221cc54f22a201048ff83c722a2153c020843923fe02341f25151a2a24332905c03b031546862a891d8a2a33eec6378f0b22a2490a8bfd17f02e545466378f0b023a454488f8c6f1e16425c0d591a10ace4a54877851d200e019422f83af249d45466378f0b004e425c7c3804725ce417c0d1920b21de15cc45587ff24aa454403752e78372154428e857518de3c2c01390971f0e011c0d3920b024643bc88b85730e5622142e2921b8ffe0e5c90d52e3807e4a6296ec54323594b2e4058240a59315941d180290a86411292bc1dd060540962a185610c9a40948d65123804a011c037451d8a3a1f1441891231ec231bc785909723b7012c903451d98de3c2c92b91db18de3c2c28e8f47004a4afe7b0806ea08b411403751dba3b6447c8d0cc6f23423c2a229c45908a6133228ed1db223e31bc785851d23430ea4885451da3423d846378f0b019a3e1c023806f019a3e1c89191db223e15847b087c524aa21f443b864d0a3a165a10fc21f1eb94ab61f483ef2451468688591db223e008c6378f0b0052417c0138fbb087644942a091a121de448c2b08f610c96165c43a882308160f448c183af222e048480390cd25570374948c27301e1468689191db223e15847b08c6f1e160de402691e90046009c7dd910b0c9603d445a854123420f0a07ac56101e9476e6378f0b23b643bc8a8912323b643bc7b08f59212d476e6378f0b23b6495e0259096a3b7495c8ed910b00c631bc7858e6d1cd64a849488029004a417c7a383b12306229421c83dd20714a866378f0b074e4a7e2199116a523448c885864f1ec231bc785806f0f92208c020840b07a24a1e2a791fea4d30fa494852078ada49a28edd12318de3c2c7c391db10624a1c84b51dba19a4a7c6378f0b008e3d843e2806f18de3c2c8ed90ef24163eec2199207222d4a7e6378f0b004600a4013905f1f764a660dc8551252709cc0c652878ada2212941c54d0e3216fa93cc56b004a47a2939c24d22ed496e12682aaa4af482c7dd525180de491e8fc8198a487048c88b52418af21cac1da85c4a41731bc785811d0246401c9539116a40f0e9c88551ff87620dda8edcc6f1e16) (q (ReplayFast.packedGroup 6 0x7f465481e5035e409466485cf1b4a19746694da58aaa04d409b86131972195c5d189511a770da40104ccd814e0bf409a82eb026e34ec64f8555231607f465481af25ba40948c08cc910e6173c6d286f9199a334c3a8865d0c21369609b8135231632a40d793d90b3934ee69d81b3014e0bf409a82eb026e462c0fe8da519be150c0148dcb10e646040b9825b0242048c66e8cd927b7010430c4dcb8b3a195c6774da58aaa369409b8135231606cc6e5925510ee167432b80049b970094037804b1b01369601281b303ca4b7486690250fe61fdc8c08009009a1f4492a8873012216741e886470cae184c9ed85cf1c1534ee0d980a7026a04dc37886f90dee462c6998d3b1a063684866804b1b9534ce0d98d071b4a4334812804d008e39cc70983f11a6534ee21d93df1a7637d29efc43b0cea04dc09a918b0aaa0bac17c87510d5a09e469dc135026604840918d3b054204429eec04d07014f6e6778e2922460fc468f53d98cae32e29ebc5630dee16629eac1350266117c08953a58a2e0d6c0ab471f8e3e4e929e9c69b0eb14f4606783faa5a304d409b92d0a79f14bc30b53cd873a47a29d2c7250eb10e0e3ff883d070541161dd872b0b890606052870a82e313041fb40a7814e05c40c04e6783664ea2425c1a71b8517b60dc8de082e3008c021803700824e946cc8cc51a9a06b40b881231c7a04746ba85ed1ca221943f78831026a04cc91f8113050a117c703904b1b8517b6011811d1aea4a9c703804d00de0e747124171835a1f1c8c091d50a92399c21881231c79029e0c0803702e20604053884b0bda41129e5c07d012117b665e81e905d60bf410184cb09720f9465c83d301a60db45cf83f1073232d20b8c2eb05fa080c0c080a7109641140f484cb097200dc1f28cb90caa0f4c5d380d30bda05c45cf83f1196a0e6c660865f19a505c62a383bb075e330465a81af0aca3f148c28170a79310c41405045806e327a38fc54d0e3e16fa425c84b208a33ac03493bf014d41164258181278e41141ce8ceea08b008c026806f0f8e46049de8cdf0a8e41129e3c1a719c541169d291d519bd21ee02686530a7e06cc1d185652089212e03480a710f6212c1e993c39bf64efe1f880d2909721ec26584b907ca212c03480a703020bac17e820301a64efc0f493c11c5b0ea41f88e0290f7132c25c83e5109607a40c082eb05fa080c43d8e2d073a4f061b68b9e9c5b013409a81371c42194c0d992c92316001243dc04d07a63884021865303664b24002484b83d2029c0c0802305d60bf410182f910f605a42a381ad2786212c026911f073a38b402082811a920984506484ba78615d403480d307e2212c32f8e1690974f0442587251c2d4f0625c84c727814f0e0d68547235a1fcc3e881e900464f0c0488009223e0e5c2a6806901a60fc49e2871f1f8e38d41ce8e16a78b4f146fd83a71bfd4f161ce83a11c394f0e02083d3086235240918e1ca77f0fc46fd487b814e04d409b918b03d20bac17e820310f64efa9e0c04108794efe26584b907ca001432a8ba70cbe36aa696c06901a5029e17e82f3014e02fc11345ed808600dc65440a783020bac17e8203277a4e9405386491a5a17b465493b523ca36028edc4e9271521ee1e980048bdb34b49de93b523b60bac17e820303024ef405385cd274a19242a381710fe621ec2f683d3275f202c9e08240a3b734b417582fd040606049de80a7274a008c66f8c9f0a8e06b48ea87ef1062476c67152ef99b2047466e4d2d806e0602053d3a51b3a029c01b8cc8814f33fc01181ad02e21fcc3e880a700823542053ccff099612e41f28e2907a6132c09a84c10972131c0998b81158202440538d2d024604747208d7707ea117c95451e5842615b4025824123ca0662731d2ef0331060609a81372316060417582fd04060bcc9d78223274a4e9c9df93c31cc6084c6e153c3a74e4edc1e98e292783084c6db53bfa74e33fc1098ce2a74b4efc9d28cfaa77f07940f48d98a7634ec410b82111b8d4ec626584c10972131c68a93ad842634b20c0c135026e462c17982eb05fa080c0c08221276204d409b93bf275a00829dfcce319ae337c10881e7274d4eb69d881e905d60bf410193b103024efc495852d099613049d683f6a77f132c25c93c107ca4efa9e0c19f278106069d882eb05fa080c26584b907ca06040cf93bf2783338c0d081a919be416c67b53bf826a04dc0f493b707a6462c6db81a1000906061f88135026e06040f493b707a6462c6db8dfb004200142b980590a5a05c41bb87ef24330e5c90c4181826a04dc6778655277a337c0f380210a7214b42998537125625441bb807903014ef609a813723154eee8fc806ea7730c9c1a753b7826a04dc4a58020a76b4ed40d081ad19594ed66c081a719514ece9d981af035236029d9cd95034236fa9d8c2eb05fa080c09a813719f6370c01081630a5a36640f281a112564eb4703857319f6058c6cc81e5125600b429693af06ee0e5c8f4807919894ebe26584b907c94eb626584b927560f941bb53ab87660ec40e153a98aca47a29d3c135026e250401053a583ce337a9d1c0f90279216626f831b10b106062dd81c302c600840c0853aa74317c42fe853aa73f134c8a6874ea73b2064416539b8e8a1754266539982ca08829cbc105021600829cac1d9044d) (ReplayFast.packedGroup 6 0x1ebe2b385711ca239ac290c3b11f2506561ce83a9074e381c72892a71c7903f63e291d7026a04cc8138e0700ca0442054c15d0fa620c40cc81950152148407e87aea5a313bc0a052cb80b6029a716c39d1c594a4629f81ab0b2d39066bb81211c8149ae899834ea483132c26080492482479c069522d873648b2920c0b90091479e02f83f6a23f13bc990912f2395415605c80d29f93084458f4e67873a49e2707c0491c1e02e46514e5d84264be49034e0f814a034a6c7c2750879354609a8027199a4a4466c4d378a5a008266fc05120a9335e5ea8b3504762dfa664cdcb19534b2c3f9489d8cc21702024ce671aa20bac17e8e0f03fa363c02480a705e608846548cdf27623f249d9911f005a079472e8dcb0fe61f442aa8037199201e41bb83d12796346c01b92d119ae15541d98949113a197469b4e5d9a4e08446df489d8b9e184432289510cae08dc203889d1cb9447e6c082111a213f262e784cb05d6130425c854b0cb615d4308864507ee447c4494cdf85e60bf411088cf0092335e09a813719ad32a60248135026e32a466bc037004132a605384c1099601246c782f305fa08846a88ceb1c1e337c67181a119ae08441fd85cf19520bac0fe84b90a5a24b403c924f12be3f2467b865b11261844322911f8d361dec3ac4fc982660e9432b8fc919e60d34246815682e3132c1bc81709c1f012409a81371c1d399e06780489b1f012409a81371b1e383e0b180350041363e6db8cef00920bf417582f303fa00140f281a1019e088468f8211163e01d49d34d5186f2012469fc4cb098234ee06783f6999304d409b892b004132a6024803725a1327e06782208ac30de49ef4049993e32e42b08dfb1952132c26083f5009234346db40498ac2327c65c80491992029c17e813505d604dc1cb93c50e3e462c0fe4d0d834e49aa654c135026e462c6664c9f993e0f4402485611992029c26582fd026a0bac2608137231607f469f4c9f826a04dc64f8d0d231632a2048c7cf012134ce05f80d29a1b158426584c107ea0bac17e816903fa029c02485611992152c2e7865b0aea4964308836505d612e42df85c31a1a06fa38fc54b0e3d327e05380490ac233242a582fd026a0bac09b8c9f072e0e749e2918b03fa34cc705871f8b9e196c2ba86110e3e16fa699c4cb0982186c1fa4c9f8ac2327c67593c7026a04dc699918b19bd34ce026802900de1f148eb902719c5327e6998d51035a0bac17e816903fa34ec64f93c1276d327e17582fd02d207f405380490ac233242a58135026e0dcc0108537129216ec3088c9f035a00946d98e1700961d4488f85491c1d327e0d68025009a327a69dc135026e24ac5938d3b164935462b084cb098212e426393bd1b124ed4026802500de1f148eb8d509a6715840f28d330f8a475c9de8d8e9ba7193c2054d8f8996130425c84c71b1235468138d809a7f49641fa4d338ac234cc02693e29a67009403781a703ca04d409b918b1b01332667b8cc11c42380c026839d004a04d409b918b1b2a06b464fd2bb223d21f627792f48ac304d409b8561193e32e46568d33277e3324109856d0c9e462c654802d03ca09044048807230221f46c791d49a6704d409b918b276915860538d330a9615840cf81a7276a36bc97192411a7e048c6dd45619aa21584671804b026a04dc8c593bf199a33fc6d2c06f23f2481a6a8c56119de34cc1d38cf308664a9c97745619a6635442b08db7074e36ec21992a71a7e04746ae45619aa20e5c6998579277e0e546d28e29074e390421992a70ac1369602582eb05fa04dc09a918b03fa0bcc099861b042615b490382230ffa202c6d283a70c9e090c120834d03ca055c2468d909b4b04dc09a918b000a07945054d519a66029c17e813505d604dc8c583b103fa4efc6a8804b1b49354609b8135231635446d2cdb71b8e360432781e5174619846e94d51804a01bc3e28831026e04d48c592071b3a07945094d33809233dc6608e211b7e34cc9df8e549a67012c0d38135026e193c10992070ffa202c12081e523163652686c7270e421d6238fc2eb09721c7a666c029004a337a122c04d23ce4122024c2450092333465c839b277e32d2666c049048a0ea41d193c2848b04d409b918b009204cc6668c9f199232a465c864d03ca06bc96e83a50fe632f44058245069a055c28b8cd2999b06cc1d48cef1c52001432681e525ba4ebc3f945619aa204746bb40499b4a06cc666804919e633bc32b8560809304d409b918b1b4a333473393e51a1a01249f04d0d9b4a399c9f28d0d036633342c18d91000a195c1d781c316c934366d281b3199a34cc0128d0d277a4ea49f2c1b30996130425c84c71b1243349f1c04b1b6534366d28ccd1a6604d409b8d0d27c2462c6c853e18366433481280471c820fc46914d0d814e33346d28d330b0604cc0248d0d0cd64ef428b815706b63612686c049026a04dc32e918b1b5501260d990cd204a011c02493d51aee0fc46864d338c8e06cc6798561a7c24f9466f854300524f8c92a88770b2e15842b183af19fe34cc22e924ea7c701bc02493e2a7cb06cc9f08135026e058c010803f19b204749f1d3d519b94f8609a813723164f82733c0251ccd4f8666f8ceb2593013496453df899613041fa53d980b218826e5c1af25b9369664f80a705fa04d417581372316))) (q (ReplayFast.packedGroup 6 0x88406383fa81ff02a41cb87b3014d02a607f8cff015103fe0548001259a029a063c0190af2152c2e7865b0c8a14ec1c48d030b7d02a66cc819501fe158402480a90f92011400c80a70002152c675802500de1f144188db3240e382c2e7865b0aea183c063853a815301146fd806500c602a46ec47c987a201240348cd91ada01240228561000206540538ceb1a0e009403787c91046333266cc3d1009201142b08001032a029c1d88ceb004a01bc3e287c91062208c66685750e1601846d98d671c2e33749468e12999b374c70545618002158401280271a22333466c92e319cd15862b08d1186f233fa063c0c70b9e0bac25c8e510ed646c22b0c04900020de42b0870b00c201340ca806f0f8a475c0268d0d06fa357422183bb1b75158602483790002029c2b08d078032152c2e7865b0aea14ec2df80c71a07130417982f9098e1b143ba92830cfd031e26584c1018e191267fc4cb0982338e06683f699bb132c2608e25018f031c1fb488f8e5607e40df47f7819a01223d7c0bf044118862b9918e81ff003401e80488003029c3d78001072e1eca000c00101fe1eba0a4c1630076008207fc195014e04dc01e83e30f66028c0ef81f91b2a36fc0148069009601bc3e387c5230220c48ea92070a36152472a88851cb2349c21883f1078500063d78069014e04dc00080ff004600a41f1814881ff000467f87f719fe00043108135026e462c0028e291b6e150c07f4621832a011403186211b6d1fde6db804b032a0fc4310cd1f2776223a07fc04b0c4100063d7803d0f5e029c1f18cff00021ebc0ca81370146077c07f88650fee4954037804b008e033468a40ff814e04dc05181f903be06546c08657009639740378d9d0f8a20c44478ce2800333fc3d78195014e04dc00080230052009c32b83e30f66028c1d781df03f2364469e8d81087639746d08cdd0df203fc671c3f119c533fe3d78069014e33fc0118029004e0f8c09b80a303f234f43d984330785052605181f9029133fe6818cff1bf5340e01e81951a061f1c037804d008e033468d4d03a30201a40ca80a70996130425c84c7026e0f8c3d980a3078610c40ef81f910ca36246d0804d0aca150403787d71f8933fe0ca93a899ef077c0514cdd826e33746ce4ce3826e344466ec3e303f2028a3d7c1951b3233746f087af19c636cc93c8dc68f5f06546e18cdd1b32378467b87af004a009c6758cff19b24f642a0843b1a051ebe0248045032a01bc3e288311eba084c0248045032a159c03787c5106249dc14291d705e601842608e0b1aee390443783811ce610fc6f287170dd21ebc3bb4cf78092011467b8dbf1caa00946d24cdd9b8636647038cdd1c0633dc6df8cef804a343266ecd991b86381c0248061008a065467787ff24aa20f40378025004e33ac66e8cd9086615947a78cf299df06546cc8dc31aa2381c71680a70b9e0124030804500320bac25c8e3d0aca47a41bf8025107215546778d071046195c2bd8e2523623c542054e3d832a36646e18e2d014e01240308db31ace4974709857b1c4a385a716c0b70091381e7168e21074637ea683ccf719ba338c68383a310dd3546024800d1c0e00946a88ce69c0f3664053865d1c2e38f47038d0d1b7d394626082f305f2131c33f87510ee938f62b283a3032a47a2712c5cf0ed619743224de19bc20e8c703c39d1c41378670183a91bf5370e3858d9980d201246b6c06301a502a668f8d6d19de36dc6cc802500fa02a26ccc06f224635426bad16d0e9d0656053819f032a33ec9204d4d856e045267dc03b19f506560ca93b4913b152c393889c9a6f0f8c0514d2b8dc20ac267dc55703f2062a662c135026e34da612c135026e14dc0104195832a212e0688048832b132c260818180b6479a07ed13b23a9029e71280fd014e034467d40fd998a065417e81811b3206b407e8d2b008e00a4179806f0f8a20c44258e071b86088493382111ca20ec45144b3587623f1a425c1811b3206b407e8d2b008e46cc6e147af82664e922f6d1f523a9060609a81372316029c67d85ed0302033469545ed80ca35d40318d2b00be331402287af1b860bf417985ed044208440d38b35075e048471e45ed9a561ebc6e180a719f600ec0cf85ed1ca23784108888f0cae1ff43ff880b24aa090403781df004e411c1398d4c8f5f212c6628195874e065471e8d7508661eba425d3bd072e029c67d803b00be381c1cd8e510376416c0508f288f5f04746a640fd814e033467d40a79096370c7358cc5034e1ebc7358cc501fa34ac0468c251ca2029c012804b00de1f148eb88310266018c0308e071aea37842b9904b070206e408089d4984b39ac6628025009601bc3e291d710621ebc07e8d2b026a04dc2b392772316018c0308e07184a35d23d7ce6b198a36643d78e51075206c46e1804b21991ebe6e18d99109639ac66281a30f5d212e7358cc5011a212a3d7ce6b198a012c2a78025099612e404683e500de1f148eb92cb0f5e0dda965c3b1204e381a8ffc1a300dd39ae07e8d2b011a4b2a07ec4cb011a03f466284c1014a0fdc02f80a681fb370c0d3808d01fa212e26584b907ca0e741d48e071ca2153c8ff87af801a029a07ec07d008e370c07e8d75004a448c054c7c5042202a207ecdc3008e212c0ca91230f8a475c8138e070f5e20c493b828501f9) (q (ReplayFast.packedGroup 6 0xfe2a37c41b0d8e1a449db546da67251ae9d2853aa8d33c9493387110f594ff619a84ef27fa4d8a897c335225d519e12682a6a52301749485465818a14f2a31c65f07f15186351827aa8bf168c29d545da3b21704a2dc5770ef151661c2945789ee0fd2a2ac2f703f94d6627b9358a8a715dc3735451977e2f845f78ad3289f13b419a8dc302024ff2a26c3332629512ea13944980ba045aa23c57b24de1b9aa22c6af0ed1510e30d9363288322f43f59430a25f074c110915b014a186c89792d0a87f0614688543d872e1662897d12f26c54e7e1a3939ea8771b3c69e541f83a6507aa1cc3452285411e2ff9046a83f0d14a0f54378daa0434155543581ee0a4aa19c4f706861b84a10543189de472aa17d1c308d950b61a4878327c950ae191834ea853045ca13c24f01ba09e2a12c30b0e99508e3708778a84318c43bc44ab89561d92a0fc63522e550761848a18a837180c3c78d1ea80f186ca03421b84361d8aa0cc6af0c361da2102c319040a09e2a0bc1770401505631f91a4a73f18fc31c939ea82718141004cdd9e4a189466e5359a6b211b2a08c16904f5503e3a8827ea7cb18c49f2540d8efa45aaa05c4fd25a950263009014a80f029496a5405a36622faa01c38507f1500617793d8a7ff371c9fed12f027d4fee6e38f0b027d4fe627f863501924b529fbc16727454fd60e983470c66088a9f9c6331e4945ee9b1917b25a14c962589324a753190c9d453f18e8a075c18153ef86320614350827aa7db186c0528f90a7d7186c33353e98d9e4f0a9f3c2f704f94f9627e8776a7c71a0479448358f0648ca062c0c510694f861d190aea36f16e40bb81c08523091c018421b85be086c1484cf5a36e33d29efc135049e450a8c6c4bd23194f6617b8222a7ab1a0437f53cb864e49ac6b653c78b9e07fa135c31905ee09ac0fe52bd86864af29e2c0fb02514f0e27e8774a7830bdc17482fd15c94eee17b82e904f54ede128867ea76709ec13e803f03154ec64e0853aa75f135453f53a9868e4e9e064916ea74b0f342ed53a3849e00829cfc3192286455c128853aa6b71f7c09651ed8dbe47b29acc4c307e94d261a387410dbe1b64572d15715ca0c0a9a3d1cb13cd4cee1b3853aa0b700ec82d532d8c6213f41a1933b0ef11f8e3f188a0a6230b3497ac17703854bbe1288302a5bb0e241e152cd8a56149c37552cb84a20a02964c20505014b06181915703ae14ea93ac31924e94afe0c28200a55349ac8e5401b8036045a33cc6790a754a4602d83dea293074c18c8001229207f2946c0f30525021604281dca4f3060c100527583fe099e1338302a4cf14041a48778824b03cc09251f58c7e14ea8f6c6d90a75479e3c1916aa36f1b3c22b514d864645328d9c7c1069d463e1a08302a31b075c2ed516d820213b409f51398bc24d62892c1d30a1d448e1268f28840b0bdc10246d38d921b4c29d50cd848e09f285fc6270c5a14ea217c24d085d42f60bb81c8a0bf13dc1fd504786320614317c1d303fd18a6314862f0a75207639e881c81eb0e6c07a50458ace4a42812c30b273d09161d082449f8b0c349a34f95835e417a7c7c5651f893da6199932c8c43150431041958a92065259ac54f16693d7627693a29e9f153c8224f2986324c4278ac1af20493a460d892c891570184954421f8096087a14cc0e10531104e02888aa84970d8c209416182c2092a6e3c4ef1b8d370e1978dc29d1313cc96a4e7389e6366268fc31b1a3d341e27e8d069cdb13649854e258af63892735c0592249396602e921e9cab06a49334e41a17e1bcc37b90bc9b6f13fc6db42d98aae0b6271ec0431f2938b618b935a9c5306ec7364e13877e3ca2707c043208d382e19a9131116613bc6e3813f0d5e03cc2374e0789a210142854e03a3061ecc0fe4de589de229c89888b30282378610b93629b8f0cd43b24dc389d644e26dfc4f506861dd26dbc3450192053a6d9c4e70a1136963c58fc29b4313f41a480bd0ef24d241ef4cf58f5a45aa679ccf519e613326cec10d1f1d366626c85189b2b46dc09f4d9185e2360617281fe9aef0fec25a85189adb13b407c813e9acf11f42864d5d89d21cf4285881d10ba186c8989215014a05026a8c509234e1d9269fc33f044134f628083490ee9349e8e0850a9a3f1a743ab4d1b8c623c9268ac2f705ce05dc0ff4d1186324afc13d4d078c7a1b2c3b84d038c1a405267fc7c3028133ae2ee866899cf1b2c9604cdd8692140479287750c564b021efc34924e90b6601d81f9031d0a5e1ed83df09990a5614b82d90529336663784f707723ca426e841507f9333626e83c7207132d62bb87130b8932b602e918c9947328c0d981a71ed1328e74481a91d21052609a813702911f2622e86e88c43158c3798598832b09840b940f580b203d20b8c06527a9031e8f681988003029c00086211c1e065406392cd1969031e0638170832b00043108cb91982195c0638ca31c1e065405381370f9232b410892670ffa0f8c40580a3111f077c12047c9807a383a063c001018e1886310805f10951c7e050860e8c4334fc0008cff1c1d158602d83f681ff016431040c7819a383a054c135026e24b40104001814e000405480c7278a0e5c2a5806901fe196c2ba8d070e3e170c2df888f009103fe9ef80c78002029c26582fd09820bcc07f804900c6) (ReplayFast.packedGroup 6 0x371a5f6c2b914a92e0ead98b8315320c5c1ae833902a243445494b8395260544a2882e505d20bac18a8b83017e089c30d8a9913ce4d8c2778bec97072e0c54c545186ba0ce48688a98843344c440a80310276086414750d193ce13bc5f68f69145d2fb645e87eb239629525c1c9e7170643441188bec970713bc5c18b8d28823da2868c5e321a2532ca2855b7882a382aad9d533066e0ba418a87af2b6556d68ac874eab672a4cad8ca192b5f08c451755ad84925612acfc54b0aa61cba5dbcbb715a62efcacf8be0ab5709241498baaab130cb4ac4455b8ab61ab2ad4c2bd08b634faad3c061022556962ab818eab470d24a1d8229022d3c667418f3d02463c6233cc67909991a6630486990ead56860798142ab3f0924149c32d052549ee09889e6a2bf49ec38150d1a1a2457c867551f81ee547aacec31d27a5543627d92629f770cfca8641899f7606243ab559b8daa044aaa2c3372a89551e18b83372a8d566618b93d2ab03178cac0559789ee382a255c10d1b6d086e459873d0956086aacac10b0722019aac9c30b0e9d5646363841b08d5563e36386d126715636105828ea3bf15fc8ef558ba8621adcac4c7e92b0f2064a1a5585839a0c343da558389aa20caac0c6850e9550d61249434aaff155c0e0557d879a184aa4fc335293d54fe89a9138a7ff0cfc19a84ef24424ffc15454cb9bf2532c867515fa2be173ca9f557b8daa12443984d03863a340aabcc31d0d1a1d62abbc31d060555d607184cca8bf16bca2f5573843200c2ab8c5570c1d55be1a184fd2a6a18dc3bc556d8bee18248f6556b86921d04099915722ce17dca415569826633327e8c32b1fa1559e2c1806903854f1624193c4aa6b13f429d91ed0c7a1de233ec33d0f0e54d212cc67d083a0962ab2d5030ead44ce19a9132aac709541545561867e44ba445c4b11115557e19f915aa4230ca4a6c441f883e19fa3b4c32f0ed21b0407d9210aabb0d140649398aab744c4459917aaab30c5430187972aaf137c8b3555583a6032469f5553860e54f23b4c4eb0ed155461c283c2aa9f1a6c400554d861e44e2aa5c6050cd955260b181c0aa8f1e4caa2c2bb06b94f4e26f93d2aa87091c15455418f3a54d2a9fc5270c89545e07d9516aa7b0ca41a7553b905222cc98a55378d6e54da61ec323065230f2a9cc0f902514dfe0e0937f038d54de197813109de21f49ab80a503960882a9ac2c506b9508e1a19422aa670cdc15c835caa6315e429d552f89c21804985552d8d361d52a95c77d1a3554a63bd943aaa4f137c8d8552589be1d62a8ecd3f044a0bdc9a65371867e0ae4a8e87eb117a371c9b186af0c364dc2a8ec2b9066a13bc968813f014a03cca8e8d3eaa470d0c36795218f0e1dd29ecc13d01e60ab4910876b27b14fa61a193e8aa3f0cb4898813b014a0882a8ec2f724414f0e1a186cf0f0e4f0aa8dc78328754dfe01a937eaa331e1c8b55517865e1b049088dc2aa1f155ca87551583fe063601d85510319544e12a95118d1e410aa87c0350319543689888b327f60bdc8bd50d18c3a4342a85c4152a1545ee19a917aaa171abc237516d865a45b2a84c68521a94c7e1a294c49f83010c7e04293820213b4149931f027d541e2a686acaa0b0ce41ae469f8d3e14eaa81c20303fe540601d904ca9ff06b476b54fd807600e413c53f38efa4fca8fac63923e953ee18d94a30eb953e618d86a729ef09f401f827aa9eb1e048b554f389de0cd409f54f186361aa4a77c4df0eb94b4619a92d0a2670d3c8999430a9db18d496a54eb894a1132a74c3c70c860feaa73c5510a9a09faa72c385285f13dca1754e181925382a71c61b014a0892a70c6350449537e29a852f0dd553762a98610a9b7061c13f54d9a80a1d9a9afc1d926bd535e0b28222a9ab48840308224a9a70f3481c54d189f21de2978d363066a13bc97854cf84f252c40c547698d821da2951c745254518ee31d86410a75533606e827ca997333430a54c9916651dc39e832d026244c445992d10512029401881cb044d531e084810300415316064822085130cbc2778dc7051204fa977c74325dd530e01c803b04fd530654a8a550d6e2a628c4c4dd231152fe1ef846907f152f61e3863107f5442e35d910aa977214c22454b9883a1332a5bc7e90fbe04a2a5ac16302ce09ea984c3fb07f20f349845437868250da905d4b1241609e2a59c8a70e9d4fee2778335226222cc9fd535386864d4aa58c2790ab609f2a57c6af08e952b61e683faa9570f3430b54a980ca045a92fc3c707f6189c92f518f849a463aa53d1311eb952963f582e2a94709ec2ab93b2a9431384300875ca93f4c5445e87eb1ad952763cb8858a9370184088421b865622cc40a821b00615266076827ca92f124489b549589f6053a348c6a10d2242faa49c4ff25a952462bf86e6a91f0cf43c5835ca91b16e4336548b867a522a92bc4c9010e0f3492b525f87f618b492f548b8f164f92a2dc57528b5522620e846c9b2b13b46ca547d8c6e51f2a43c38508d9521602d8220a90734f4792857b23614a86950835ca4eb1cfc18c927503fe12e413a875ca9031e0442c547f89fa1ddc3ba863723d951f631e86a6a8f713bc19a824d0552519c9ffc6af01e64ffaa3cc1b3034e41b2a3bc61b26c54d6e9ad87e8a8eb22e43de86fca8e71a0413d5471870e))))) (q (q (q (ReplayFast.packedGroup 6 0xed48ee92a72c6a13dc82f80ab06260d5496a84cb079e455caea82512ced02be0698503015e1e7438d94c32373055c27f92d507f62c861e780a2815f071c1fc85030cce034c445826f19f602bc3d3831b0ea258e4a7d94b52c92530c1268157237252a4a3240af87f2140c33385dd0002034cb29847704de0c4c3cb815106aa58e48ab80af0136027c666802107121282057d6530bba00048ab96392bd60894a3c80af15720c0c9778509049a217442f88b3226a59dca538b20acef0fe427b91b926121aaca61567580261a44a614ab989ce13a455c5673ac7e14248d39362a8f72824a3d89d4ace3216c5084393ab864bbc1c99200acdf005400680a2ac3f1a84a6153a58cce1c6438685ab0b3e221c069961f276e530c17480a3274a007429d4b81a31a180c3334b7f846608e45c0840116fd2c3e27384e909ca2c3ab36c4bf07ed2e865d08278acd710c413e5669864e35b2b33ca3327222892b32ca0f21de2872b2bd6010b8946e682f83912371463618c866128c6221cb1185792cae46343d356578b561c3438c9656aca712fc26483faa31b197c44585790cc2594c8c68b2cacc713dc2364d118632588c3488d10acc301941ca565f8fca142ab2ec16728d5587e2dc870d0e324edcb0f565b807a0ddab2cc489090e31eab23d05f072951ae17b825128d5344618c96231a2209f40c29646acaf4edca36c53b03ae51b2b2ac2131ecd594e30183190af20fecb1184b5079a2cb2845d08b1dfa06a47635651898612d421e564f86361d7298ed31d10b959362739336ac970f3c1fb564985de0b9413d564784a242fab22c1a1035a3b12b11c1632c45590e1e1843308620db49fb827cac830ca440e563f956a2ab49c88ab8ac7b12fc26483f4ac77134c53c56398022093c07694ceac6f058c0b281fcac6b53c43d356338b8a32d42bc9284ac632b3455e939115913c561d48f14ac5f1064055562d80da04b2af4c2512bd110b6216836d0e8a174cae1518f8266463ab15c7a72c53180ca785627996606cc6ef56259dde3fbc08e8facac4705940ff562190921b0ab0fc59f0b561c6433093b302ce0bdca35561d8bba0002b0dc48513d5529ea53885b14b62a9484b8aa0ac33216c51a5617878e0f94af18b289e83079c0f28f40ac2b3b540d990b8ac27122463556118a9a154413d4d2789ce349a845c1a70366422ab07d1650e99400635d9000a593010c964560d8d6e294ab05ca59289e2a32b04c9eb27222772b03cb3f2b762ae2b01c4d12721574e1ad87a6a94f2a0c543939114a12f3e0098b2d86361a9c3ae4b2989622f3a590cb21165a2ca4a278aa69aa3139c6a85479a8f2529c0d48ec0a94f51e476b54298e3a0a0280bd0171d8e068475c5017835a069c80b4c3989d2476c2848335065a2174a538c3884df140c13795d30c621e2ca14863109fa0fec1e683f90efa16ec333960308594f26077817d27915816198826ca84f0c64a1355dfabbe1214af2560382ee4eaab00c163037d57fe8c1827e8f8713a43e1813cabfb0ddc009853aabab53f405154299b42055a137c7830f161df4ae9850304de055a996d025127a08cc4b5426f8c6213f41fd83cf079a132c1fc92d50e820d249338da107be0e241c2826f256e199caea85550c2e0c649969428abf7027c01040ab849e02aaafcc4d3140d57de29685370c2d4f3e29393ceabeb00f4051538989d24e2409e55f3806e0ddaaf8c6ab04f557be00f853aabdb108c13f55eb89a6134454255e98d2e410a638c48908fa121c63855e781da0082216c36506d6185a211c42d08454cb618c932ca9331a5ca4c52c186324b02af2c48914ed578e95b8666abc324b4117892aabbf29dc2008a82abbb02f40ab55db8a76576600f8110abaf435c87a83a31ddd57560b185572746185a973c31925cd4e8e18c81f103064e8a996c7410686455c996556386861b64ab155d3817a140c3c58156aba30c2c1a754ff86120c2c50f47e58fca04fa136c4e9271204fa133c26d04cd200e3a0824d100540ae81594ff034a06c476054ff9d6606ac808502ba9fe40aa828d0512ba206940d88ec6aba33ae40d59016a0a3414477e81a32115573e244848716cd4b2618c803d00824b22ae6c2f705d20a02ae5c06128cd57262aa8616ab8f134ca124c5b89a6134462d55c5a262472aae1d15727474e8c181508f842e084484755c1832241a25e7c4b507e92f1e1168bcf10b62f1aadfd13510b556f62438b7eab770cc48ed55b9a0d6084c85d55b389d20c9c9c555b1908a1432ad5c4890e0554b623e848918bd006e00a801aa84f05dca13517b916644c40e9833f22f50866198813104311a7e347869ea32f0f1c0509196aa4f0fec26684170c7553ae26f952ca68f0cc46b64b83a9d620ca562cb83158a2a4c9a383392a4d4d1e9a38a00aa4f02fc8f054cb847628029a3c235145d2e0e5498ac517052ede26f91c70eb12e3632082249707280411d8a18958b290c0a88b8309fa0cf43ba8fc30c7a18dc8b58a9329962b145c6831711e2549a5c6ca97145e279c357833114aa2a54a1a8817103644d43f5883309464d1a562c6af067a08a433e8315176e08c45c695ab1589532e8b58a932a660c54ad854c18906434607c94b71ad92fb67b4915922712e0e54c8b8302a20b1415c90d117d95146197958b152943464f394412982) (q (ReplayFast.packedGroup 6 0x11f44ff4c8d815616b42818de504de1e9c1c9865d0632588c99580ed1a212ae62f88a088b5b02ac1c9865f217a0c6432e96230c4e18b431a861b04de1e740a885ad014257ac646835528f22ae423b92dd2b9d2ae6a3d8ab8991b026404e8151217a0c64a3c8c8d2b9e4cac9fb836b293214ea646c61b217a51e405095eb0132027418c835526564fdc55c919328ce49fc08386e48b5b054485e83192c46034c1008203014a02e41f8835503060614a3c8c8d05ee0c649e4853b24fe48121c9c0ab0726140c1378797170203346f243938156140c2d68de504de0e4c066918c872702ac28185ad1bca026404e826f0632199c2ee85f30bfe07e40f980010a0637943d380cd07253d5e191902487270fe4b2983930d4659226f2d5dd01a516b6055920b0b5a19846f280cd282d379690580cd0f3a02ac2d686612c2e0c6410182f70402460c2d685a10156060c18c86612c46379490580b5017200847ab946ca4ff464ca33867529993d5e18c94988b5b482c0558f572bd6033405580b5017202fc05283192c6e49fc055947906aa199c2ee8001217a05443ce831904de4fdc01092870b5a0e1ca4c93388b5b573c2d6938aa50f4fdc18c963d2b864e8ca5393baa4ff02ac18c818303fa0bdc0778278a4170fe4055965301a60d5404e809907da199c05092869bcb1534a1f43ed863217742f985ff03e600041c940ab81561974a7880ab0cbe071c1f64c51a17e107c0104691864a37922f8d2b306520ccc51343ed8a0617c4aee80ab0a0609bc2f887a701a659d431a812f07da055c590813309fe0f9c71e927f003a1a44b24827f18a20bb49144f8186520ccc59943ed8be2140caee80ab0cbe3e04a3c83e707da034c281826f0be21e9c0ab95f90266282498e82ef05ca0bd4914920aa63b186c316931d0cbe14f47c99194a63b11dc93992b3064214f2959c4e7263a1422939c45f2cc1495e2438b549f0302ac281826f0be21e9c06996751643055c27f923116420fda646c4770786573a2f8c3130156197c2f88c8d017202d41f89642991b17c41aa83130156034c31a812f007a49fc628c01d026e4bbc1b590be8be30d540a8879d015618d432f861b04de31442f880a528f2573cafc947b27153146a3c85ad2b9e57e455ccab92c7e59cc2848b532b8a21722f8c0ab0c6a034c097835502a20c4c2f8809b013e48c425f84c109ee0c0cae1824d022a019a2f8c0ab01a605443ce865f04de51e4afa83cf07ee13dc95945ada3263e4ca33442d8d460db4af3843c82fb0ca41928323178902be2438c50815702bc055850302fa055c27f80bd01a60fec8dc83cd0026530c35387510af2199a0bec0ab0a0605f40ab824f89fe02f496a417d8a0602ac13787a702fa055c27f80bd07f6034c1e691b92c3e185a0bec15709fe02f496a93a4815f0fe405e8c230157093c05585dd000219847c080b5017202fc0a8879d0f2e0c4c057826f06aa10b4a3c81c72bf2029418995cf02fa4f248c9846928cd093eb1e80ab0bba00043308f81016a02e405f81510f3a1e5c18980af04de0d5412785f1010a0ed61b995c2849f0f0c2ee8001014a57ac0e3817d28f213dcae783f52716093492b417d838e02946389615049e519c9c540ab81563e0406690208157199c939857902a21e743cb831304de02ac2dd85ad070a59749d98681253a0d54154817d076a122423e8b0a876b1224b05847d191905f6af58b0f076902ae33392730af23e0405c8395016a02940a8879d0f2e0c4c13792b72c0216bca358ba102fa008420e80ab01e6041ca5a95d52bbf586caf255d5abd6577c3e154b5abd64e24b0489eea94f10ec13c52739f022ca493980cd261549ce333831324e616ec2d085ad1c7a59745d052739f0203347c080b9017e054418980af00920d54a5384f726b20fd49399256a94f1e5c1aa8f81017e05443ce80af04de529c8c181bea94f31c40528313049e519c9e48e3d202d093e45580dd0022093ca674f819f02198406983f902a21e7413787b3070a071ca3c92b394122754502949f13fd3e06069831307f2199c2bc879d2bc616bcb2e94fd0b760ddc1fc86670af202bc3cb879d06aa578c2d7965d0b76054413783c720be31c4b308225054e4acca538f67a11e3d9c1098f80a94f599c51b52b389a6296c5528a8f289e27b21dac50910be44d442e88b3076a30e45508a5b27222a9261cc3110e990ed6b328a20815f0ed40578661038d02be61c80af0a06577261cc3b50bba000433080af016a02e405f80bd014a11dc137850306261e5c3ce8c3928f20d549e4824d2326528c22e857f25654f26afc938b9572581cb1f8335271530e6b1e96392c86128427b8ccd225657dc30b80210d560fbe07795fe876b09bc28186670e4a58d43338725015e02d405c850306260ed42d196010b7616bc25084f7082a59741f792a701564f2401043efa2560fd429d83c70d2e57fc14195e6876b0c4c3338725015e02d405c850318720fbc1da92a7094258ccb1c852d29ce03bc0104c39815e03343338725015e02e4b0b80492c7a0c4c1aa91570f2e02e439280b5017a029413785032c7252d4b1c95eb08ee008407794e72cba17149d9848f253a2c3c8c985091872217442f9631116644d4a5354b58b4215dc250919309ee044494240af84de140c1fc88872ca6034c05786610e4a) (ReplayFast.packedGroup 6 0x51aca4c54a78752376a824d449036e32cc0cf83792b32377c2d385a30aee15d46f894a70ffe20f48248ddd287e37e2accc1b72b2b160c0e3552188623772a80ce011c86530e2be9448a96b475c28f4d65851a3592a1fc73f0e82145c3d141bb8d8237c20dbc1b7287e06eca6194b50afe5122a5ad4ad08e652d2a53cdb11bce529c90354c3a98606dca8084bf098a11d46f882fb05ea0a9c6d88d651bae0a342238a52a95b52b46eb5501a98650fc1cb84bf098a017ca80846f249e545e0679652aa03530c02f803505fe132417d84c502c60344067808b004210cc07254c3a87e0e5c0db82f505f60174a618f930552540422f947b249e594aa80c1b71bba50fc0db81bb29b30e946ed54cd8dee37c25d7cbaf17e208bc63254c3837650fc0db94b59bae0e6c6ed54ad873e37720ddc1bb036e377aa1fc1b7037650fc6ef54a79bae01646d8543f819e06dca1f88311b62395468c54998dee3772a3dc45f249150fe43881b70376067ca1f8ddea8931d143a181630aba14eaa1fc74509920c0425f84b702c650fc2ae91df289151ae2188deaa87f50fc3a2874302c6157429d857b289351246f886f70b3a195c6ed54499bba37c421886211bd550fe6eb8de71eb236c23ccc3170f3150060f391d4818f01440d48211018d3c9e0f38f26a7ef156489b53c9880a178401d45998ace16629d7c5750cbe170a063c567018d4e9e6d993a5a38250aa9d1c32909a646329cfc61d10394e2e3028668a6830c442f1803aa6771d049cf518789d200ea813c31b09b64d027d2c33d2a413cd61e391868a4309d4a80440b88161c54386871321820e5c2908edf074242ac7c9933a8a4337d46fc8cd921560e6485b440b8e2a1c2438690d51bea37e438985211dbe384c66c90ab08163f9402e9027033e06ec81990750a923e9406e938b1e6a46b43f7883123ae412c3fa8285087e51229c5cdf91bea336485580cb239e3dc27d2c4dd21aa3e948d49497032a106408b87ef25f70a14418904aa04f01741df92fa88171c3438a8df91bea148476f8cd92156153c38990c10e1243541df8e1307a215dc22190270b86191c83a87f51072208c20590b6a04f110c0cf81bb206641d42a485730fea20dc41f9181251646b42098f3501963dc2442c2111ee11486389870d0e2a430499d87150e1a221429090aa910b1c3438a90750e2a1c3438990c1110a20fc8135357804a4d5a442c57325164e2c4428f70a3ff00a48ff538b80c24a2c0a281a70246412c7d2828522e94d7e0259357834e01ba99dc1211fc91fd62b987f4a65b501499b531d85ca0b9c7c982a6a5bb13a428591a71b8d4a96278930ea54312ec28c5287890e43da93fced9035a40b292bc315254148b60508200a42f0c5c3ab521389121432905c0f7065a09b23ccc7990eb144de26b848d226d46e62aa860f0e8a4a928dbc2492a2d46ce19490510a15463618590bd9b6641468d988689f03226ca124f5184a218eca004de58f264d9a6bac69d2c9d35763008bd09947328c1a74d11862e1e5ca044ca3ab6220ba646c7932b3131461a3877297a31e3ca754bcf8c0e1a943ae4b9d866a4c525c0c307069d2dfe3c08f5496431cf40e692131ed111ee272847b0a112ae6b2383f890f30ccc6a8476f858646da34cc345274d189e029922c8be30c7434c45ad8e0e485a20fc4d3275d065601781948187030c9af425784ae107a17ec2fd00021774175820288f300a4002443780b21dba216c3351ab90ffe27783fe87db0cbc9ab429980c23d42055c059086d00ee2698d748037140c2d68de5019a006c28185ad1bca026404e8319015609bc14c803b0cba197cb11962b0e3a1c441f683c307124fdc1b58c5087db09bc05585ad0036140c6f28157283e0a6401d861b0cbe028432e962b0f1e0b0caf583ed0632026404e91832c4607fc178853d272e027c6888233145a11e451443ed8be2422c504403b8a0609bc05585ad0036055c27f8299283e379404c809d01420c645c0918d07f2222c443965307f61e9c33383ed079a1c7416187110bba17fc0fc81f30642051c9db846f085a380ca38838926724cb401d442d8bba4144216853b28e21eca216d32d12650a66394962a842b0a749c640af86da58bc010403b885a11f44c9401b8b5a140c6f28c8d017a006c32e803d2371006e055803b0e4e1ca438882b705861c743c78c8d09fe02f409985030b5a379413788790cce186c316862700360bbc17282f51c7a0a0401c8b2107ce48a204fc48714bd006e2818de5157202f429e809f07865544032801b022e0a6401e80a3003e107c99d409f813e282492b84e71f0253fca6c409f89fe02f42818de519462e740578b7f09a6085404d809f246259849cb848713212e7611982392b792dfe5ce822d17a108565bf8329042a2f1e1978bba96ff139c3b3881d116e2dfc89a8bc714212ae684595f9157100ee64680bd09fe140c2d68de504de1e9c376831b0076463c04094e103ba04bca56403b8a0616b413787a7191a02f427f8de501560b3401d865f0cc2168c1fd888b23720f345e7403b8b5a02ac1668503191a02f46f290bd0cba46e401d81c2a17b16b4281826f2c69323628181570b5b0d6c0554393835e068483f40ab815658a405583930cbe42f431a861b04de140c2d68de5014257ac64680b902ae5654a3c8ab91a23))) (q (ReplayFast.packedGroup 6 0x16e2c2805b097e067426483f68b0b0e5c08d9058833b0e5c2c287c903391f5e1098b388f93046c92645858b0a161e2ad8dc1023638f40d395e48b0b0ea41d585850f92161c0d58db88f931bc43e486f328d635a471747c9897e058c25b874509920c042ae91df1c6116263a284c9060212fc25b81630aba477c2188e750de639c22c3d4490afa36e471594490abe34bc025887110620de43fe458582363f043eb82752a4106762ad83970236330c71e8fc1230606742c4853f0a8216142c38cc7199e18143518b78833b058c2ae8caf289215f466584bf096e1d14264830123be33442ad8cc3197651242af811b1f82096c1d2864b197e10c466786f30ce21a249048873035216520aec15d0ce20a34292928b0339156e0b185512a61090e219966a836f1d0c3a087170ab5046e0db811b195e4124121819f0f9236d46dc82d9a89215f46e4864d097e058c2ae84b70e8a132418091df1b9e0ea44478dbd05b20ebc6e691830c420f448f98874911f010c09081231abe4aac6a047c9808606dc08d8caf2092090c0dc819f06f201340cb83c31b72195c45a41979b720b646e68541074601347c7887724aa01bc01384331a81046e12181b70236065c6b9811b036e090c6aa8871032e32dc02c94b4832f046c0db82431aaa21c44188e55194a0fc408d81b7199641240cf8d550426090c3268197058621d4405888f1c1d065e0cf81b70486159c08d8d5510e220c472a8ca5032e0a146bc91d70f9232fc6538cb71af60e9465d4d7ba8920a1470a8cd105fe0bd42be8223199635ec109838b17ad38563a187412921329e3a08059073e4a243fa92d319a11f2612181b7023641240cf85671aaa21c44188e55194a065c6bc91d70f92334492e8ca71c2a32dc02c919d22c1385622f83f11af70bfc17a87410446332c1098bf90d822f920cbc1972096084caea8cb69af335544388831036e412408d8243033e1bc46b48ccf0de61be46688cbf0f931f2414282a12476329a3e4c7430e821f244448cb7203e332a6aac1b72092046c1218567033e1d142648301097e12dc0b1855d1aaa1bc438e8d69199e1504379859719a2477c6b9d1e3197535a63a1873f1ae5355608d81b70486067c6aa871d0b39355608d81b72092090c2b3819f0e3a16542a08ccf05b232ec1d28cbe8e3b195c65d455b8afe1174372411b8486046c2ad83a300964c022adc11b106221c412185672092067c3a1873f1aaa354c13a855b08761bc438e8d691c3e54041d491a29ad3048c6ac4d53a89215743a284c9060212fc25b81631aa615043eb8e111c8e0ea432b91df0b3a1bdc73c4d55823620c443887ff24aa090c2b39049033e058c16c855d2892354c025853f0a821f5c7088e6907524d5c1d787b31a09354e6a983a9200d354e3a284c9060212fc25b8dfd1c5e477c2be8e311c561bcc697c64d0b29046e0258243033e046c1d483a30ffb39549038e2b1bfa0fc469047d78a8238ba16cc7430e7e09d4391855a8237012c1218567209206e40cf9207023638ac32b82d904ea09cc7388d530a82009c1f1c5970fae4d7a16cc04b240e3954697855d0ace49dc142874509920c0425f84b70e82058c3fe8e7523be38346a593571a020b64732904510e2475c3fa80fb1af201841f14d4b8f8a49548eb88770fea167421f86f10dd11ff602592071caa34bca2487430e7e1abc92e85811af2018c1f18d0126ae495443b86210b3a39c4378855a87c7012c16c807f1cca462c82280dd10ee354c92a927c8237090c72a9449033e159c025927720921d0c39f857b1a963adc9ab811b1aaa1ff431083e31af60b646788d691a0935ee3a1873f1c4e39a46b4c657222e156a1f1c55d0e8a1cfc13a81771cd234141f186169aab090c0cf9049009649b46a5411b80964d5c1428d351c62342432b806f004e355413982d907e6411443891d70fea10fc07d811b1af5352ea24857b0afa39543a1873f1a3a38546fe925d0cae35a46a5925510ee18842ce8e110de235ce13a855a9a970184025935700de33b4013807f22a2351a3fec65320891bb61ad86ec848749248e79049037206dc6618dc10096067c3a187411c46530c1218e5707e238148f88d0d050a0094013888919f2352c72d807f051a490c6b942438e7e1d042b68213240e193c12187fd069a208c20785030f4e397aa61c4c9097e594ca6183f6a4930e5c82481b9036e330c92495f5230651248e79049037237040db8cc3033e12dc26295e50afa383c13a82b504e610f422f8115094205147445249a09206e46e081b71986067c6b995f91c0a57947078273249157e60dc81b719860e8471d8433249304746a551cfa09206e46e081b71986067c16191cf1ae6492470795e52beb38141ce8e22a4930b0c0dc81b71986067c70795e51c0a21bc9248e5aa39f412415e82c3037206dc661819f239e383a924c7111cbd473e6e095e51c0a012cafa8cf91c460e749ab91cf0f8a34a48eb87f5087e4922afad5e51c0a010c0b18e23073a473c694806100fe008406e8d4b004e3432af3c6491cb95796a24857d1cae077c0258e5d0c9e388a08dc06101ba046aaeec7430e821b94373843f050a5772af1c6b51cfd57768f787f4aa631d143a19530abab0fc466555c58746013493655bd804a009c66d5049836e51248248dd72b3315e40e3546b8de6) (q (ReplayFast.packedGroup 6 0x56d49b152ab80b607fa949c335256549f618d933ea4db0c5c3c0835ca4a30c2c89c524d860e50aa924c4d32415468e18991a2a48754fc41547138e4a1c4c69e523b869a055a912c47d01f209b28f9c2b51e51478e13793e4a3bf180caab51cf869208a28d3d2ed10bd468e160835c92670acc499519d8d6e0fca3abc31d0c061d5a8b0c31d26054566b3480f9296d45463c08ac4a22f1e5c3019366a08b45649b1501f8c0618ba80cd13f2771401e18393ca9d6f0ca475b4c89856632227e6c30b2795379e18986a31bcd3d661898de69e870c6c13e4eb7860e398ea9d953c9c8f092435d82929c231adc0c890729a2b34547944de7849a0acc13e4de3861650aa6ebc325069d374e12682b31af70cdc1534d79858605dc13f413d814a04f26b4c333256535561948d509aa71e1c1ae4d4fa34e14126a5c4db09ea1dfc28c4d4789e211b26a0c33923c133ee2a3940099df136c674c4f10a311c762b5871c99a30d0ca8e4ccf81a2080265bc1e51e8532a6ad888ae96cf13e426649338626523a447c4fd1f491f5e05f95a88f9313a4196965e8f330c2c9d2850c8e3b01641098e628ddb093418c932e8cfb0c5433e46518e421ab22f6cf3d03ca0012113c5cf0ba6089a297c5270a5e184a2cec04d005217b22c4d6011265161e18885e309a61d3a290c7070aa61d4491243bb8cce08045d142d983d2579a121c54903ca32a48d6411ba306028471e40ab89b61e6202dc05b1bb602ac08d8fc10aba12dc2628275200d0636368846a815702ac08d8fc105da0bec12140ab81aa38dc02dc11b0086132425f80ab00b60ef40c0807a80b7512402d857f0af658f202dc2d9031a160ca24811b1f82016c25f84c5232a0eec290856116e22d9c1c5846a8ac35264a668e4a87770eec290c2d9032e06321ddc18d05b21624a66811b1f82160c8ca80ab0a42157402d874302c62d9c2c383b306ca0eec2b090bf1ad116266ee82d98156157408d84b7098a0b622c3c61b2a2e02aa2b0ce0908820fca2adc2b723290eee7068e750882390a0cbc1a91b610636055811b0aba12dc262818d077a065c16cd1af200d065e055818d077e377a0c6c0ab031a046c02184c9097e158403d418d87661f22055c55d023602ac0c685a5032e0b642c394490abe016c7028d470aea009c7068e471b690b660cb811b0aba06342d28fc104ea02ac02d82d91c22351c2a08027035636d216cc197031a06cc16c94490afa195c08d8fc1032e06cc0c68275015614842af8e3d03be016c0258cd100de495443b8d530b3a39742c4419782363f040c68275015638f40ef944900b632dc667855b0afa330c6578657199635ec0d48d791f99063665980ab0a42046c6f18cfb1bae51242af805b0afa19446f38e471b61035628b86ec8157512405580d50e3a193c661857519950356055852100b6046c32b864f01aa39946e4901f19f633bc3eb40d5a892016c08d85751ca6370467d8cef19f102ae02d944901aa065c290855f023602ac2ba8e531b8233ec0d3865123d102ae02694490abe016c0558dc11b920dfc6d8883925c6208c6a08dd302460f446de83bb230502ae29094490aba046c71e805b0e8a1d0c0b181a71eb2399472b8cfb0aee1f5c73a8025015606348c1860516c9065e1bc8d551985035602d80d5032e32bc66581a91eb1065e2c1837928921604290811b00b61d0402681b3032e33a403780250fae33ec4474ce98f8a4bec6a547d79eb234020cbc521023637146e48cfb1cce339206ac5212892046c2bd80d503661f5c6e28dcf19f619441228dbd032e36c23ebc52119a2013402d87d726bd33462ae811b004e194467d8d4f0b4a378a3ebc05b1d6d19462ae811b004a56f42d28ce881ab51242bd811b1f82016c6578cd1035232cc13a8ccf01aa1882290d4490abe016c08d85dd0a42411488b8cc30ca214fc3eb8cb7195e06a480c47d799860bfc17a857d195e199c665822303521f5a88bc11b1c7a177417f82ed0406445c26484bf01960fda687cd171a1e0a3469a5117823638f41d980a12305411682294489cf311b437445218bba1484a248e790ab615f43334e79a892355473c501f834e372273cc55d0e86058c85f86668a4339e403485dd2892407c2c386551aaa0f0c29050498096069caf350458ab6355280fce7900d21774a2485830ca214841c383c28a43157402d811b099212dc262918316ca0f94b1385210b4a46a2803c5a5087939e608d8e791c7a177417f82ed04060ebc0668d5e9cf3177408d8e3d099212dc8c180a107c9396e24493a287c737140d5c1ab0ace195c1f14e47842635ca6bdc6f30df2334465f81b7196535e61098cae9ae7069c02592509ad31d1439f95709abf1324b36451f80a6147a6aac5752c7934be32f963c831b329c0c68b78994f168429d488f9eb23992376c7290dd9169601f9292833b397c3798e7c831b169429d405b872e460c0c6805b033a10cc6aa8cb71bfa0e9c700418d911e15441cb811b05da12dc39f874105f6131469785c70b8a15d46538cfb031a19a46af843d04fa145cae94d5f80b6067413a84311bae35566aa8cbb073232fa6aac39d0742387a653c11b194e38f2697c88f02363f0417684b705f61314351843d0e5609f2653c4c9096e18141f2488f911e016c0ce95f51985223e0ce805b0b0b478c65d83a31bf9) (ReplayFast.packedGroup 6 0x88c4cf81a90355267e02d8caf1b06372478a8ce48357016c2b3899f035632ac6cf8ce10752084c0128d728357150c0f281ab1941267e5928b1f0752084c665493580b6365c6618cf91cae370476481e523c921be02d82ff05da07f43d992aa8feb365c3e6c1a11b811c8e0d48d828c4303546c941ab875200a40d5419d83d233820cdc0070e8a0bfc17a8741033606742bc83f10cbe0884322419d8e4e4adc06a805b05fe0bb417a873f0e8206f40ce822303fe18846658e431c56399422283a70caa25243918ba28c43016c3fa87cd1b2636f465f86211c7d1fd602d80051b72389c0f382130c921fd23e6c05b0c9e1f346578cab198e084c0f387f5970a250439147cd833e016c1d387cd1b8a366c109856d0096491c8ff47cd8f9a153ca9847cd80b625244af81e70426360a391c5af2a6118860f390488337001c393873f0e8258f432f819a8b3334bc2e3444580b6367c0f38e64833b1c9c330819b86b61e92003d5e5000e397c2228e1b1bf212fc262819b033a1c54395859908d6393c31083a119aa06f421bc03724a506760cd84451c36067449a8df9088a386c0038e5f03361f340038e5f1bf2111470d819b0a9e12fc3a084c5258a39fc3918d7f08ea111c5b9419d800e397c2228df9097e131421b857728a60674150846d0fea3d3a21bc19b088a386c25f84c5086e11ac23a87f50e474c1c39147f5888a386c0cd80070fea397a21bc4371cfd18866bf8e7f05ea0bec1d08cd51baa0ac40de828d169110de310819b088a386c6ea886f16e21adc82587fb230210dc49ad5f51c9d10de02d84371b5921be0038e5f088a386c3facdf90f9b06f4391ccd5073a38da310c0071cbe111470d805b1b5a10fc6ea819d1cfe11043608e4f20961fec8c08437886210cc73e81951ab106763a187410aee1b920cdcdf9088a386c0038e5f033616643a287430e82067473b85750a9e14ec21b89a68b331c543958e7f0882393a21bc43f0e861d0437295e313450676222861b2c79066e222963d000e397c2228e1b1bf21d143a18575033624d42a7853a8337016c6d681bd1baa33543fa802901eb20fc3e6935e800f016c6d681af1baa111470d80071cee016c6d6854301e9001e2228e1b033a393c6ea839f00b636b42a181a500b2066c73f93d7000e4a220cdc05900b636b40d2839f0aca150c2bd95dd0de216640cd8871050a475caf3419d888a386c4cf819c853f084c5c2419d9bf2067438b8dd50e46016c6d68543088a386caee857b1cee03d607a8e36833b111470d829f19aa0e8c02d8dad1cfe1c8c2a185832b8a48bc218819c853f39fc391886f088a386c6ea8df90e46268402e805b1b5a150c2c184311cfa0674310843710e603748c0829f1ab12686222899f1c3521be73f84451c3635fc6ea886f133f0e6c71b472380b606bc6d64445abca37e42228e4f0e46397c2bc92a708663d3c6bf8d59037a047466a4723888a393cafc8e7f1bf2016c6d685830a86158c4cf8d59053e46044398e370862067432b8594853f016c6d6802f0e861cfc0b9819504b639f4391829e933f11142198e4e932b084c6644445932a15e472f95ff2bf226542bc844500b636b472f8543134239fa222ce7f1cbe1bdc6ea8477097e0bd417d84c51afe11bc1588445051a30d408f95fb0e592656afc8e7f00b636b44ca8e5f0a86267c9eb8871106227046bf925d1ba92706afc8e7f132a397c02d8dad0a86267c4d0d3d710e220c443991811342335402d8dad1cfe397c2a193d710e64604014817304b6048c9ed8d589343016c6d68dd51caa372c69c80cb1a15267e4ca95ff1cbd265623b95f91bf21d143a184bf098a153c900853b2bfa0e54739846f133e265495b81bd1c6e0e9c66a4995803e265408882bd090e24da4cac487126e16e4162955d1382265411b8964933f007c6fc8935133e12244d182bd0b720b1408889a11322557411b895eabf337e40db8f931c9e35fcafc8e5f08164adc0de812119a957e66fc81b71c9e57e4affc3a51c6d57e6aff8cd51baa016c6d681a50a86581c2cc8873230257e2b03cdf91f2635fc0db8e4f0df239f408f95faabff3e4c6bf8df9036e048472755fb88763562a29c7430e82514aafccdcb01a2342aafac3991c6d579e2bd87430e822224377843f07020e7c2058e5eabcb016c8b8cdad0342375203fc20303fe01fc8b855cb83a634fc19f83032442000403085dd277a07faa7ec33f03a609348a393df026e0bf4a7e80212b960882a68c33d29a1575617b82e904f133260d781e51991574e04d95faab7b3b4476b839b1da548f6008923cab6b1ad499b55b390524ee28b9c34522e556a63e093b8aae356cc10b92b2aaaf13d43b8553f8b6e199aa9dc3430eed548619a8d6d08fa4e3aa8ec85d0a19526619b9498aa2f0acc8c9550189ce3da29cfc333273d49b619e926ca24f449c109909ca99b03dc3e454c38672456a6a7cd4f212d52d63c08fc2a9330acc92d5491866a35b29a1c2c5268551ae2698c38a5370d6c0e4506da53606bc0d0906c96430ccc5905449867a1dcaa00c0bf04494e962db866aa6af1e74334533f8f761d3a997c05b03ce0012955c2ff25554c0eb2280049d9306b40d081af1d914c0680881a71d6532261898c889e57079c795505da0ba06a481152fb89ce1d82978c32f10394bb605292f0a5a7)))) (q (q (ReplayFast.packedGroup 6 0x11bc01b886f0e8a12dc39f82fb0876537407280cb295a017c1ca85332ba64c2a2c4ce151cf106ee3a08b6b05ea0bec1538b47097e131423781bb16c1161602d8583038210da222c707244506aea6c8ddc822f06ac08b84448a8f5804a2f4445800e00242a3854f088916062c08cb2888b1d0c3a2844500b60bfc17682f5275e161429994d70b8619843ce81ff0b12159c2c08caa8b1357842c445858e861d1422293af2a6258f22c0c05b035a361a222d6010889151e00380090a9e016c3a287430a8e54c429d8581037e171a2c0c5a30b31151e299965684831c64a8341b780b6361c6f582611a89045e0d580070012151c2c082ff05da016c06881fd0e8a13243a182f5096e1cfc17d811705521c340db865f1f8e171c2968240836f001c2a380090b02045c17d82f505523e4cb1e4117899212fc39f8741022e06dc3d1865f27a106de08b87450e861cfc3a081b700ba01ec0aa81530f4a04442d185af2bdd045e02e87450e86045c0db807b0b4e16cc0a995da836f054c91f4117836e01743a28743097e1cfc3a084c50b0a0044009923f022e11aca9885ab02a21ea22c2c05d00f6169c2dc85b30f5214ec0a895d88b03034426484b70e4a50fc33083e51c25151e0038009099212fc17a82fb098a151c39291dd287e197c15381b708ea15e402f80cf1571151e004800705ea0bec2a382a7036d151e06785468acf06846d84547897e13142378c6f1abd14fe3308610888b169c94b42418a9e384c29d85a30c220f920dbc70d28a506ae0048dde833706b40c0c0290489035602591fe818f18b42c0409580b606bc3914091ab7e20aa004c19b000e1d1439f886f035600dc06385550f66473430883d10c8e1974222805b05fe132417684bf05ea12dc17d84c50446002467c8ce119ca33c4680853f04260e946798729036e10c42198d090502341466d86f304c22ee2004c05b0a8e00240028d97074a1882004c181005a079404a8dc10426397412080090122202204ac0d51b961fcc3e887ef106207940169207001202522a3c05b1cae38ac6cf8dc9035e150c1d2839b1b96159c7218e0d230206dc21888731cea4914738453f99f233c41cd8cec888b066c06387b3000e1d14437873f0aaa184432e81ab088a0bfc17a8223019e28a410b83bb1a2d147e8ba82b50c31111602d8e571c56367c6808dc91b9646147ca40c78356031c43780d1033a284a0c0c1af0f99031e0d584c9097e0604003819b018e06aa1f1cd21073634721e9cdc11b6a0e6c6dc40c7818e132425f8d3a853f2414484822d120d032e25b84c5251d031e01b807b018e21bc17f82f5033e032c7118e531b82079c32a83d307e2199c72b8223053d0f4e7118e530caa151c0f38dc11a52084402882411012201c8c087d325624752065c0cb01ab36e41d280d51b79032e063819f10de1d1417f82f50e820bec06582212ca615f492786450c8e0f4c1f182111a420e946928729036e10c422f8d351a620ac468786f317210f8e3a28743128214ec2ac83e31a4234c41d28d250e5206dc5c386f31a690f8e97c8e5487a71ff40f383a501aa38fa1ddc4c9097e12dc26282112759032e17f82f507e2199c11180cb0776195c3298e268777132425b83e5033a2e9c5c282131cca38ac1e98d00818f00dc437805b099212fc25b84c5000a47146cb8d9b0a7e0f8c6c4805f018e0e946c98729036e10c403d8da71b46067c2b186f31b0616544388831082649746898d5b07e202fca3d866705722eba063c4c50992016c25f84b71b2e0f8c6c48d9b0a7e00148e282ff05ea360c0638d1307e20eec33384450446084c5ea43e380b61c8c02d80050736366c29f8f8f10e2475c28f8d130776032c0ce43bb80b6366c00284c9096e032c1f28ce107a62e7a0d5c86f0336001c02d81ab07760f8c2c28005238a365c6cd8cab1b1606cc026887b004622d22c2c05b10ca16140d7880a90cb388c7298cc31c0a151c0d6839d0b390f8e43787450e7e1554308865d2c790eee437805b0e8a1cfc1dd85550f661844323865d07c600146cb8cab1b1633846cf81b31ccd0f8e0f28cf919423a4467643bb80b61ff443283bb1b36394c70486571d210eee432819d007a016c0f386551b2e362c0d9804d116906ae0cd800700b606ac1dd886507c6365c0f38e5290cb016c65581e7198d0f8e003819b03560eec3fe805b075221946cd854300520f8a432c7fd075206cc32b805b0a7e079c0e18d8316ca031c33383f11a251ff69978e2687770de402d83bb126a001465d81af00521ff443249358776016c43781ab126a32ac0d78657132a0fc433381c3165526561dd805b10de24d465581af194a016c17f82f5038608847e48cae926b016c1d481b31017070c59243bb877606ac02d8d971c46394c66186550a8e06b401491d50fe6202c1208935019a34a249ac2111b810eee0d5886f099212dc1f2819d0776388c7298cf90caa0f4c5d393bf0ccd0eee0d5819d096e13241f2886f00b624d44ca81af0776331c65083d303862c9a1ddc65707520eea4cac05b1b3632ac67083d307522e7a0cec05b132a06746cd499583ce079467e43bba77e0eea49ac37900b6001465d8cf1035e372c3fec7ef106236e402587fc835721bc02d87450e7e15543d986110c8e19740e18935035600146788e2b132a36e20d5c2ff05ea) (q (ReplayFast.packedGroup 6 0x240441495b711d51c6e26b8ce884c3135c24d851884bf1e44391420b8b7255220a6c69b292d052e59388d5003e004c59380f104c205340a588dd041637e48ab420b8492006400f816306420cec19c833d0222230c4678901026203dca18873d1f163f3c7df87e704be082c3da414b829a007c13081650032059c6fc8303029624041a483470222230c46780f71f9e064446382372a9216e447a414b860e44cc461830704920d141a4814b119e240438d93d311f91c6e39e83231bc637cc83a8f712ae620a20a6c01f00262c9c078826102ca059c38d83030e6605344804733867a1cca0a6d1b711d60c8438d82490a6614b4009841509220534a4b9137235212c4478837709ce2cbc1d880cb03892cbe235846d0d5e03cc907414d89221054299852d0e0e1c640e280cb0032007c238846b029a04420e2c163205607144634b2b91621f045c0471b898a1d0425f8d45036e001c383871b120237748db812311d632cc1d9846a8e670d243c2815684c3004c00c801f02662c9c078873302222cac130890b01ee3582130c01f003204cc399811102c636bc6c28d611a860a341308def1bd21c1c6fa4b2b91b21cce17981330032007c0b38732964f059c0b19460964b14cc29c8167054e0ab41a186e4934b268c4b8868513492c7e3d591669573254c4a1868512a92ad638685c0934313d49b949358dc2115a399c2a72b360aa22edc6cb0d8a4e4c5e844b58bde12d43bb84b1097a459c17485da896b0b941789167096a176a350d1ed233d132e36e873285f305e40df426b80c201944514227826a04dc01087f72731052619c831303a609ac11382f90982132c17e8279029224d4671465d9fb63e7408e8ed2844f1a84135833906260d74113865d03f2503a32ed4f1044f0ce432e91430626455c0e982270a1e06147a842278d42028413586a103f209fc2a989a10672183c06682269383527c62349a18d420ce40e9831325de19748ab90470c52033490a49958c1a1e8a350c31303a607f419c865d209e155c97791570c76530a135c1d30cba0c4c19c86a104d60bf4181493580c60882350c33903a6265232ec31305f6016c13d833906ba001c3a282ff0e861cfc3a081550d421a8c3d189350cba26540ce89a129ae329c33349a180b61d0c314865f133f0704836892a932b0334110465d85fe197249ac2ff2556197632e82228d430bec02d827b099212fc39f87410d424d143d148b589ee0e14918486fa4d604fa432c61b1039202ea9e8e0b10512026a1783f901e6186c9fe48078c8648523fec47d0a111fce1f187748fcb1b7436b853a8fa7190ca5f84568fa313845e7873f026613fc79a8417078e0fec91883b7084e1d723e6c3852cc51dc620a92368e6713e43b8472389b64b0a387d4b7027d1bbe27a84db0eea0f8c3bb46eb8d0a3e020fbc63d0c6e14ea07ec0290346012c07e927683e307c40fb83028c43135c28c84bb0b874f6c21e45b38aee19ec29d45a78aee170c2df8715037d03d62b980f527b916668e192368b13069c9034507863a55e42f891670bee14ea1f1c57b237e459a1e9c6cf1b7d0eee0e98d8122b50ede2e7857d0a750a2e9e98bd105ce0b948d587730c564e4a103c4ef066a44c445992d10ece029430d8e88837713c41db41ab89d21f9428341978cea1c1c375411789fa0f3431b83fa819700dc02f83b3072a33341bb40099aca36c2003c0070376002408b80cf294e32ca003c28b0376032c08b85830012001c02d82ff0e860bd40e08221040e065c0d58d17042e372444a845d07a506ae3a182110776225422e83e2832f1abc0048117032e032c23b800700b60bb439f874105f62cfc59e8b3b035609ec59786850b12145c59b458989a6139c6a8850905a2583a103c43105ea0bfc110805b0b0607040cb8207167636c41088d188517002408b8197019611dc2c1800700b60bfc17682f50e7e1d0417d870f0e360aa413d81c104420a2c6d88d190a2e084459f8b3d166e2cbc5988b3309a60c3c9d3428b85fe0bd4110805b0b06070417d82a9032e1e7c3ce85891b621cfc3a08df11a320a2c1088b3f167a2cdc59c84d30c9a4aca2c4c05b05f60bb413d873f0e822d045a88b53169a2d2c18786530b0906ee08b85830012016c0e080090376045a2c2c4d309ce4cfa2b0c0cd0339081e6f586f31be1032e08b80090196081c6ee83ab196510de185914d2849081e08b85830012016c06581c50377065c4fd41ab887609e491140cb8012016c08b8583038210dc103800900b6045c2c181c1032e032c00382f50e7e1d0417d82a70ac21e6c0d58b4716d22dac0dd8b6316aa1abcb26830b117e1f04a1541ab801206ac08b456185ea0bec153805b0b0607040cb84bf0e8213142c2856108de06ec5bd8b4f16e21b0472583a51c61081e06580070f3a0d34004805b022e160c0e0864702a210dc02d85830382065c25f82f50e820bec26282a70b0a1584237820716f62ad4a278b4e8b0b12fc3a084c50b11032e08b85830012016c17f82f5032e070443780cb16ca2c941188c9f19ad032e01b82f505f61614153805b0b0607040cb84bf098a032c2cc924b08d9166617d803710de0bd415387450e861cfc3a086ef0a4e0ddc30884c9096e40fa065c583097e1d04262856108de032c3998b4f16f62de45b886570d8238c2065c4c5097e) (ReplayFast.packedGroup 6 0x9240e682f50ac2229c3a785dd01521d9c45b958503ce36a22b0c8b300621d9c1098dd085eb242449389070a6e14cc29686110c8a247417a861d0bc6398229fc35500111316188873b131e27344b682490b0e073445442f584920c4439d832105ea0bcc0e69585164200c445b88a71b8626ac66689b4844f02ac399800906720cdc19e833b0642253c4e3891b130e25940db897483c3323405541b7849204c439e95850fce50c2055c68100120cdc19e833b0642089c05581b712ae250c4a98907128a253c35b90972b0e22e20dbc2270a72002419e83370a661b9c47c868105ca549419d833d066e0ce434080ab036e1e5c1a981e107db2734118896c83c307844c4823112b5078627381630d6e0fb46f681e087db2564120c23112ed078635b830d07da078481841b7938e246c4c38965036e25d2113c00906720cdc19e833b15720904afb8227067a0cdc19c833b098a1a1446a44c58ace04c439c831112f215844e8448585ea0bcc20a84f1052d090629c833d066e14cc3738339067609044e284850622159c39c85e302620fcc29f897913a225a412484ef16411216118896a84830cec19e833706720c8417a82f3098a269412082270ace19444e18739090a25f434289d08e73262c342896e8ca31e847398e6d09e6160621083e08acf2484342890a890b134c188833902621214342856192d207342b04485890a25e22b0c73b06420bd417986850492209445f8dc3199a26e2242c485272113161b282418a7214cc37382270e760c4426284d50bd60fcc29f89791242262c4b4813104920734120453f8d0a25f435b896e898b26bc4b944b789324b0a113c9d3139e25ec492898d12d606de186813109de06760e683ec8153186c334400981521cfc47e80a9044e002425b819d036e004c0b1801d1b5a07940f38d0b1a6e39ba0dbc01f002603c40a8852d0a721cfc356874106b606dc4bc897512fa242c2698489066a447c136896f01e62d3a25bc22701520024003852d0a721cfc35684b7098a12645a9843c833b089c296853901521cfc00486ad0a6e2ae473e819d0f4218444a88e690caa38ba0cec163044e14b429c80a90e7e00243568ab91b4637340d0892b12a625543a089571cfa001c4a1894f0f46134c27385bb1066552445382b9116643bc4a2400981520024162819d0a7e1584495453f81520674113873300120b1415d853f0ac3058c8b8453f8e721cfc3a08163125e24f449f893712620c3c2698249065e32746d681e103ce090601894b2833b0d6c004c2270e6602a4176873f0e8214dc296835d0f3a184400480952a92267c49e893f126e24e427385e32682195c72940098a6e14b439f8611000e004c29c816704821c342de82a90a7e06742b0892f126206dc6f886190011158606885808a7f058c49585671b0d089e05482ed02ce058c3fa822705820d7438c827a844f1fd405482ed0e7e14dc2968561057e58041ae853f01a2089a2b0c0a905da059c0b18ba10fea14cc29685c101520acc3288b6112a6059411689690442088c32d856096c302a45b08741131e255c299852d0b82059400c801f045a25b411082230176197c088892701ee35fa5b0c5390e8214cc373852d0b82058c8b8873f0a6e14b40b281630cbe14fc1118b611b3e360c6d382130d6e256a5b0c1a11b9e371435b81e712891946159865112751fd64a587f50151252e15f95488feb02544634651926214e43a085330dce24fc35b835b1cfd02560b180950fe90d5e244920a844f067446540a986ae004c00e801902ca059c18b83030092028c68884b9000217743ae90150a6602a41b29282815305940b38357062e0c0c25c80010bba1d746f28013003a006402480a3202a1e046888e2d0a6e14cc0b1835b01a2089c94d902b0c8a02a449d893708621224adc4357929619440b2801902ce0d5c5bd494b8ca22d842ee8b8516ca25545cf89510bc241044a54b9f933e0c4c2968539173e1ab455c8ba2973f16e42db8b9e933f058c4cf4ba386b243525b2c65116ca2e124d7c685135d2e7e009801900f52e160b2801902ce2dee425830296cb0d643288b6101a2058c0f48f2a8ca32d8432883572c020c4c5bd892b16ca250a5bdd601118e058c0f3930096e3079c8324b6b9d7e069c811465196d62d8429681650a72059c0b1830306ba4ed45b888c703860afc32881631b5639ec0f38ab896e30b144634b6b82ca059c1ac830306b6058c9da9601118d2d860008b6122ad2da60b1905c96c740b40f28f3296c3004c00c816316c2067c1ab906d16c60efc03d4b6386262d841ab8b6316cb0d5c0b1930102d6232a5b1c94302c641b40b2822d047625644bb82210446033c32d927e96c32d844638313060a14dc296853906ae0d64aa48b630d5a1ccc2dc85bd0c2223c447a8b6511c12d8e5b1954896cb101c8864b6391aa23f403c815102aa238446188f12a1223e42dc88f5080e461a5b0c163118e0d5c0df49cb82ca059c18a96232c3a0c0a4e2c97713921a144e549c3938625d434289c496ab059c8dd49ab92a2216c4d54b3f89e62cfa5a9c013003e03c25a8d37911d52d3e0b38d7a969b001c79a4b4989364b0a5a3c3270652249a59fc79b0a312cf69b195a9117d1cce0aa815311aa2374461849b060e1ccc38d8b3ba79623aa399c30709361e1428993b92796))) (q (ReplayFast.packedGroup 6 0x1f7c416822f2856256a0f1c0f30b061abc117896912ca122cad587e30259078618480f32c0200640678165003e059c08981111a7e078c15486e1168e078410541e38686078c105c22f1211078e190830903c308bc4b684ef10dd06de9ad94f282b3580406780d12a92056446e82ad0a6614b41cb85bf0b06058c18481e30916078410581b7044e03dc11789090c660892113c2ad0a6614b42df81570f122684117895a836f236407b89270d6e06da105c165045e233c1a2822083c70ab40b28163131608bc0f0896901ee08841a2892082b3580406780d12a92160c0b281670d5e078c69f82a7164a1b84190834104160564107c22f12d10566184848b02b20d3a105c6af0b0626644cd890f0916457c6e341e38d5e14cc29c81630dce0f7c0f1897f0416243a0f1c16303c624844c5820b81ee07820f1c309091606da0f0cfbf03ca3c720dbc70311421f04a1593b91219056698c8702815355242dc9601001205940b180cf02b202a411083452c921ccc0ab41598d460024399815702875574054412b89d202ae18893c8815302a44a0895d047a259a054c0a9128e08dc4a840a9845e08c44cb4009815602a4160800905ca2c9a055c0ab0152002419c8337067a0cec19082e50a6614e4373814312ae25b44e88927026207340b38163045a24fc15f960100f209e40348159134e039c07b848b1f9e3efc7f18d6302560a1c0f187df1019050e29c8009067a0cdc29986e7015602a419c833b0642006400f8143057e044414f84ef036e24b449d86b701ee3f54108821326a906de0b181b70d6e03dc7e581a11fa906de4a9822d12d1056600c95d88287002429c833d066e14cc37380ab0672050c0ce815912a63844495419d82c625a449686b720e606848184159845a231a0a1c16300120b94054816704f61a04055833b0642252c2c188c309de23e435b94750ec902ae004833711b102a60048339066e050c0ac814300120ce419e80a90416255a054c52d0a7202ac3a381b70d5a002419e83370a661b9c0a180a906720cec0b1819d128225644b4892d02d61adc831419d8a5a14e43a386ad03c22414495893b125e04c42778311033907860c8909d045a1adc4a941b781561cec054800906720cf419d83210e6607840db89571286241c4a0894f061e092409884ef09a61d3445388b30062083c3b341b78286002419c833d036e082e4b6822d127d06de055831103c21ccc0a180a900120ce40db8959125a2594124816b22ba51aa0dbc22d03c2050c004833b120a06dc49741e18286002419c833702b325144ad822d1261050e0048339066e050c4a2895b02b20784118898882b3002419b83390286256c19e898f128a05640558747015214cc29685390d5a082c1a995492c02089c03c85be844f552410581630cc240bc0f390ca84170c440b1909f16e2084c822874a828702ac3a380a900120ce419b833d0a6614b429c820b03c21b9c3568227028625a435b90d306a644a20a1c159044e13bc296853901561d1c10581e10d5a1cec0548009064209044bc8953049204c4ac287e7102e03dc14782110285090629c833d066e14cc0f086e70d6e44a489383530cbe5522113c009067a2402105c0ab0e8e02a40048339066e0cf429b85330a5a14e4322820b0dce1ab411383ed12ad089e29b852d0e8e1844113894112ce25a42f1919c844f449c35b895304622722105c159026202ac054800906720cdc19e83210e660b14113954909de16f4262820b1286253c4a8830f1ed2134c94c420b84160902262c009067225044b2896712be0bd618885e3080e00ea113c9c712fa13144ab420b84920c3c39d85370a6614b429c81cd2b0a209445b88b128d63da49d841e1858a082a0dbc009064206da0acc0090676230a055c00906a2002419d80ab0672242448380a9066e24341168905067a249c118891d0a6614e4aa482270b721b9c49081590d6e3dba055c0ab00120cf419c896d12ae02a41168231127e27340f08351044f14dc29c9549019e151a0f0c33d067225b44ab8231139a0cdc4c780f7003e006419d811105ca0d447a6814b02b102ae0548009067202ac4a083370672256c4ac873d026203dc0f087e729e5078619b833912b60924186832110223f143da40ab80120cdc05581e111b2007c19b80190676044429c833d0a661b9c190822712f21adc07b83511fc5089e39e813104925614ac5895283c302ac39e813100120cdc19081e1191a2554ad6897a83c332344c640ab89de002419088b70fce02ac0a04159802614b429c8163003a084483888cb0d5a3444051901103ca3cb2055c0a506421d9c1aa86508153002419c8337067a0cec19081e1015225544e9897b124a26340db896a8153089c0048339066e0cf4190873b015204c427480ab12fa255c4c7896d061e073412487b50fce472a055c0a90a7e002405583370672256c19d8019003e044407b83511fc902ae11380a909d214fc26980ab0de2002419b833b0642056400c801f05ea1d949b18f690ce215a430d861f0ace1a1c08887391182208491296208e73084c07b8fd68ca3085c1098f6a8acf02a429f822709a602ac004833712de25dc9d289710ac3121c90542f58152002419b944111b102a629f822709a61cec0f0800906720cdc19e833b0642058c483890b124e2434484831109ce) (q (ReplayFast.packedGroup 6 0x8240b281672aba043439f831d2c4617740008303068e240248dc33f0f5d24461a38302921b03340fe490789aa564a465c009128e0074495823f046625444a0955d09891fd60b288ca898b00244a38147168e255c48381650fea254c262833f1197088c110861b25d91fd6486894d09de059c465913310de251407986d50fe9243646593ca92173784968471f8a6e14b40b2816303fa1c7cb1148cb8612232a480c8cf1186240419f80bf11b2510c11248f5846e23d2484c02902b524165b488eb834206bc84a48e182c6230698081a1035a3b02454c9cb00112286301962291130c7480f482589860f9c2354811882a521a2ccc3850b31203613b82c88feb0cfc15847e386360b22343d0270e651a0e30e93fc8a4b1a1c34185248ea7135c96146918f0a08a2308c78509ea4ba20f1c2b5232507860a98112821b23f418581e111f20434480832903c6398c47541e383c6043420a84f1120223f4246830b06520d3c4148e0b02a6230a086c61111d61d4c08688d90646078c47e830b069e20ac89a81330e82333447291390d2223d23a9c61111d6078c27a88fd0616230c9dc882b091a105489a870111ea44e44728753094608f4ac988cb0eef17748cb4753a77220a4898832710de472c07988d90dc211ba380c4d7091a13d43c485188c2323f418586112796230a348c7891a3518460a981e28acf13d49ba41e391fa078447c830b11e2134c0f188eb279611ec46188690f820d3c192955d119d078e47e81e111f223c424493a312020c2c0b381e311b204341a186e111860ac419380f30c21078e47e81e111f223c40f188d509124e8c480874109a6378c905882b118644d409981590632232c42d8ccd11c9078e24493a31202134c41985671162230c3e0810d1bc623620f0c8fd03c223d434888f10e0224043a988d903c611dc243847d11c223ac3b8c4150daa48da0f1c32909a60c2c0b281631b66161443481e30bba1f042878b8111a91d4e27384d30616378c9d3882908ee121c23e88b311c223ac99b84150e731abc91b470191e2006400f87830e02230c1a48d3d2b4650ec11488d911d603ec23e8fe50e2e400a380c34d1e951a4634884d909362cfa348c733061605940b188e509aa054c461870112021ce4467869110b6564c46585dd0a1d1ce638d88290a7f44c4459853e8e370c2c9dc4701a7962d420f0c1e10e6608fc0f188c706320b0c59341e191fa0c2c0b188f1046e078c467955d11860c9c27493c911ca02840f082008dfb1b343b841e383c6232a308c4e910dd159e26983ed86164064419420fa2ca11ea0f1c239003a231a0a1c4e92395007600e8142815356dc414401d803a1a0405480090a5a14e437881e30d5a0ad410788dd0d0253fc193834f105220ac89891351196236447e91cb094630e2107c20f11b90a7e2449390841f53fc461815311962364a15882b226a23f4a3588f08417120c35d86fe82b304cc0ac41e3853e230c10580a907da0ad40f1820f003e006414f81130012055c378801d0d0214cc29c8167064e232c2b387950efe0d3c9e586e5105226f44da82b1116613bc7b4833f12c1159e00f80190226055c2b38343067e08bc4b6949f12c1159e37885330a72059c0b182b10d5e1b9427a8777047a08bc2b3966901f2120c3f487df0f7a04b4ab387008acf26d4319896087db007405486f100120fb2107c29f0012055c143801d0d52083a29fd2d129c64d8a262c945120e447c4ab44859186236488f8900841f0a7c10580090152007437881570efe2d1c28b87950ea613c426d873f0d02059400c816303c60b241a78415105a1ef424281c301a201248ab820f09991216378858311261bf435781ba853f002414f88dc87db1aa4164401d8416007414fd55d053d0c7e05e8d9c853f232c11788ce821b0d040b3810d1a55050e0a188f8853744d49b6401d9186050c00e88f8850f123438d424189d2122410ac4d30a11083e14d8214803b082c05480090a6e14b400981650032007c0b38163003a055c10782b50222135c143873f0636593c42c82810bba1e543bf80e70002184c12095c3090a260c88f89bc850f082ca7f93cb277220a441691310fbe236407b91cb09c623ac0b19137091a039c98781292756122c470424189064562107c20b03c6007c00980f10012055c89b8b3a8417002446e4143801223740a180a905861ccc004815683c70c1c18489428287232c0a180a904160c241618733057a058c0f185b90f1e070c067866b0c3623c4107834f10522404459822789ce1d9a107c165064208840be41e383c623c2105c019003e058c3bd95a31a7a0f7c38a80cf0385078e184955d02fa0d3c41488b3119e23d4a808900828700240a18133001202a4161831f0e6623c40b2816702c616e40e180d100f2001c181832111fa0c241a7882b226a409442d85dd204223920f0c5dd204905663a0834922ad051e1a3816526f502a6b008009028e02a403c899081530784054814702b25804aa485330a5a059403c80cf0b7e268c117895f044a2d54110863313020d144d3911f12210786054814702b25804aa485330a5a01e406785bf03c208bc4af41e182ca14e41128d3f0c6622220acd60100f225220a3c0a90012232cb0080cf00d255240b2816702b203cc46e830903c2054c0a3822103c60aa4107848b025a) (ReplayFast.packedGroup 6 0x213c4c4475f8f1212644cd84ed0ebe0c9c18588f711da0d3c4158415226a264c89c83c711cd1d7e3af878c93371d7c3c684f509320c9c18593cb10de23b407980f724c61b8446d49998d9a48da4cbc36511cd264ea2c876b246d26461c288ec931f1354473478d91be1e344814809870a20224c6c4f50f0a1462429c6bb065a04046ca44498892214c5ce498b86860d424c4c36306be03e42254987862647f24c1c1291e161bfa07ec28d01f9260627e942092ff05ec2d781c883df07bc133497d8d2e007a4bdc57907f1253624a894c921744c4459890a92f309347a1497786c20d8c40f4449894a128c35a844892eb018c452497389b61d724b8c4df119d25be31886030cd11fce19e831709c21fca4b6c34722b5257605d822492971e14aab494789e64ae24a0c5770e1a16fa49ec1af02e500260048940851700241454939801224f23f9c0090fe5232e00488ca919f002446748d580122352490c0091271236600488d88fa300243e846a180121a821dbc009076d07de00481f68fcb00243f243e380120f8a283c0090a0d0d460048350923b0024a7e407f801201fa487c0092ba510e60048438920b0024a9840af801202ba480c009123923960048b2c8cf3002433c48e180122eda46ec0092a4d1a7e004869e918f0024ab648a98012531a44ec00912011fd6004958e8eb70024ab7463b801218ea38fc00923e91b4e004947c8d4f002492f468780122482314c009217d14ee00494648a73002447240c580120312299c00911b914b600491ec898b002467343c180124ce21ddc0090c510ee600486d286a700249cb429980124e4a0e2c0092741058e00486a682970024995414780120a62088c00924c1043600491c6812b00243ad4021801246c200fc0090a75007600480208033010c13a40138bba4faa004c013001202544b981c500320cfc0a3955d13361fd448740138012025400e819f059a004c00c878f021900660a58009012a006400e4009802600740b1906d003e197c004814b003325cc11d89968013004c00e816320da007c32f801900121e4c18a871e803f0d4c00e8225019e238200cc539003a058c83685830026067c299852d0032007c2e085c506a6198432f814716aa535c1dd832106720d1408884c511c208e41dc83c108e2252a29cc01d02c641b4009819f0a6614b429c870d0b82197c1a9814729ae0cfc3734353829607140ef8008838b25cc4b84095802600740cf853300120c540e29623113a02520e2c01306a622a2009c97312ee14cc009801d033e14b448285c10d0e25b44cb81572aba08d44ae4013802625dc0e2800912e6251c00e822d12de231c4ba401392f200740cf8013003201ec2db890492f300744bc81a1035a3b3a4bcc01d02c62daa4bbc10d12db25b40044975803a058c81981a120e925ce00e8239029525c600e895d045a052a4b7c01d033e14cc296814b120a08e411685c1028e2572463c99b12ba5574487801d033e0b3419f87f4803b231c00e896d83be052a4b5c6cd24cd252e4cd89991296264a137c307226506c61378d1a834b4e040d2909303463c120d2c1b1034a3b2a4b4c48f0b31259e26b84990a312596318940a92b722cc89884ef12b604fa4b0c3191005257e07994ae92b74c8c6e34959882a1234237462f82f618ba4abd22906ea33124aac415092213dc1c7818c92a7135c59f49518c6a50024a7c66b0b9e19b24a6c79b19d1252e35a93150906457a4a4c1c7006a07024a2c25326d516962ae85a49287149c1bb47318d461cc24a0c4df0d361e3c5e885fb0bde1d6439682e70b3e410c29d493f882e3cd244dc4d30d0a226c419427584ea413249ec13526560bf249dc47d256524e6a638db68bb70cfc8f0428b8ef6176c34d828a904b3e7c08e8ed482b30564a4144bd897a20920f8c05b03e124de27395b4926304cca1c45b385de4b7a25bc4d7096d16260258588896b1df425a416782ce16ca0a6c4df029906ee24681ba925f0cdca8b492d80721862495c4e1179d0bfe17882fe87a71e141e9492785da4aaa492c05b1955086e195821a924313dc984491da17e51b2486c30d2b0124061a1953491fb152cabf48f9802653e2133c05b04cd23d6196943491e30c74ab548e5868651fa17fc2ff278123763c18cdc91b333343858137026a0e441b9802091ab13e43f28774919f13e4465c317067a1fca461c2550cfd228620a848f0f991fce3c087f329691cce27b94ec8ddf1dec9e945378efa5022114c33d0f0e08a2242d0510a110d463bf86ee838b0c7445041658142504a0a5c8cb0a6e14cc0b2816702c6240446783152c4607f42ee800111aa0714301891d0c8a0d4419b8355029603340cec6511f12084484d414b862a588c2ee800111aa05940b181fd0a6614e44b6895b01a2052cb0086e70339071639983152c46177400088d502ca058c0fe871f1186121464482b30cc203440e2448591f2054424248d582ca059c3a0833d0605230e18a82c1164d1cce47e816502c60c540fe96230bba2354187871f0142239426a874f114e22bc89888450e6623e40aa88f102a209044614733862a1e74399954502a223c446c81431185233e46588cf2c460c74086c10d11b9233e48088cb11ba243447a88ce923b1cfcabb490d8c060432480c901119605940b188dd062a24346a049019196)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x93415a93fe91ef1f9c45b8dc729e61abc079949891e71e74aa248ed8936254a473c0f324b5238e20c94a891c31b84a4c48df8a9e07da3afc4770ebd236e36a949891af0c5c470475589be04343aa48d18d3e1cbc2d59513003d233600485fb0bde232e36886c7003d23260ec88a8918b1054acb48918e7e1d4a42ac41b276d17462e89166896b189425a481f879a17dc4484811817a0f7a16ec37106e607dc16e92d48f1b0e141e3945685af13f416b429b916614ea103c207053623ca1b1c38923850d8627d8353029d0b86595959285370a6c23b8487091211f447188fb11da1054170899912050b86273873d053611f44768415091223ec24388e308ee0d8c1b084f7070a48dc36a88db065e14ec45b899709a2207c1708b2e8ebf4e3482f453b870a1d9c3b2861b0d5e1e32265c3490a7512be8e08de286cf56441b3862888ff49a423a42db8dc20b6ca11435f891e12f216dc3e708e90b5e3ba87790c621eb214dc20711e60a6c26988ff0e7e134447382d70ea623b216ac0bf11b10a6e10388f30536139c39e836306c20b5416d815111bd0b5610388f30536139c16a42db85b6231214dc2d711da081c479836306be0d8448184f90536231409884e9095e237c19e84cb08fe23fc3c087750b36386422e8e4c88ff240c16b88ed09f212bc46f84cb040e23cc14d88c509d211fa265c20711e6133c26988cb11fd12be10388f312060a6c46282d711da26d447b84af11fe1df49f2863105ca12d426588e0895f13a4257429b85ae23b427c820711e6054446f8811053623dc202840711ce238c05e899124610a6e1a4820711e61d7c9bc952b23c620ac47d88ff0536235a408c20711e60b5c476815111be143443487c110221d7c47b481182a226bc46f475faa5650cc47f8de311b511fe39d847e895f04c41b083630e76134c40f885f042911fe1b1836105b704c42cd42d788fe03e407d80f311910b561b183610a120b6c42e82d705aa12ba107c4d3041e20ca16ec75f1e690b6e1b18361090a0b6c16e859a88ff11fc491475f8832031223fc75f06be0d8c272844b10a2218421f881111be085447f8855120611fc6d988fb09a21a6c47388011aba233411e88f690ab13941af836308962144430881111be085447f84df118a21544d788f690ab1df49f988f111a208bc46647ed89be232a3afc35f06c6139422588550fda04c44c4813f29e60b743af84d109a6240c46f88e711fe1fce27e87f2925313f44654923840e23ca48fc05f249d245615b89789193231446d84ff017a3d7a103c20702aa237a420c6af045520460a888c48ebf0d8c1af881088ff240c4d388ec8893516c2df43ad8efe2162103c75f11c6081c4d5422b89e22562103c327075a08ac27988c9040e26b448a84d70a321e243ca89b3136211fc4d289a8840f23241d6875f123e081c22489b7091a001c4914207923e081c1438840840f1e243ca890311fe081c4d0491f89160eb2464c22b11ce0eb42c583270916210448f823d047e2e0438d88cd1192235c47f80a10c1a505a48fc3c709b21d7c00383ad105a1ef438186af2072236448f81ba924713641e3835f091640e446c8dff123f018c3fb491588ee08ac2468914875b0eb447d49198d5220021d6c49b09ae26341d68902922b26244d443ad84560eb447349138f220a1a1d6c9ab075a1d7c48f8840875b054c115875f09ae0eb448a89130902246448fc0070ea7333446c80b90fed0eb61d6822b0ebe001c3a9830b2266239c46d86d50376333446c83910fed1d4e23b83ad09e214643c888fe875b1d7c476848111c508ae11588f70ea61e241438753075a1d7c3c484f50c6240d46bb8519165215fc9bb480b860e202a3a9c91f0ea6135c1d687952585247e11588f688ff11fc4bb475382a6240c47f875309de23123a9c4d5118a1cf44d143ad891a0eb43a989bf08ee26240a989289083262447647538ea6145c246847711da262468d88c48ea708ac23b848d136e11260a98989123d0eb623b83ad093612340a98923134e24621d6c49b091a1122115c75f135626d43a98477093612341af8989133a26ec201911f0b1626141d68841226222cc96894f326c6371c9b280a501e6186c357822b12c51d4e4d583d10ea526262768989236a59a24dac903135f08dc11e88d126622332413c79127a51d4e41388e711fe1d4c3af88e308061dfc3c8890311f6162c279835f0892122c20a83ad1c1621024c7c2f305d60d42413c98f06161d7c1b088e311ce44e42f08403104d26ae0a988c48ebf054c3af88c4934f0ca44bb499b85a6442a4bbc36306be13ac35a94bb26291076126943686df0e14b319359285e106c20e862906de0312408c977109e112a3afc75f0932352c408499381e64c3a408c811120521f63069196902312643af84db25861d7c3c8849910221126476873d089223ea3afc75f096d204627783350f3f2024052814110fa1fac35788bd28ee0e143c6d2e128b11d7e47f875f0f1a13bc481478d934e1e7c1a6878d102223ea224c35f090611244c948118932266ca4f80f311da13c440849a78ebe237c481830b0932144c9e588ed134b105470589a0934704c41b18361095e2686414871a933f0c2c437c32710dd266e39d813129e64ff4a4f87e70c3625dc4c884d5128e239a4c9c13106c60d842768483103e) (q (ReplayFast.packedGroup 6 0x35941a480bd1396060c6c4400f80ea003a6c4c31d03fa080417b860905021d445d74ca38912328a6c3c237153a378c52b4d85946a378c5124d63864a2e0452582331412505c0bb809d013236446b14d83846e2a026c0ca31047a282a6bdca25249a288a6bbd67114d535ce5358a6926da28ea6b2c349013a02646b1c0cd06c13586533939f14d9353e6a78a6c9abf34f405283df08c243fa466c491119a2f426adc3851985356668f946f24fa17ec314888a9a9f29345348d458912350e2738d4e9a772ec42f08bb29a73539c2e049d1a2ea45dc4e843b7a43a0eda69bc7110e5211ba69ac213211134c62bc846a9a5f186ca014d2ba0ea069c76f4d29814a03cc3e1439387260012692c61d1ad134863a294d285f313e40e3822905f1311e1c2870b188d34768c18e0303fd346e8478f74988f0e1427b9403128a470c62340fd8ae203f2683c6251a0d3466329910c9a2f1644ad5489b954a226c5254d13890e12245eb4d0fa40a07f2685c5cf0aea196c3224d099f623fe408e8efa9a0f0cf446a4d0583ae4f1a0d5d28508d603cc23b81aa9787472c5e14d0189f21dac23a4c29a39630a267fc06122ed2656302899499fb099c0fe4cf38e7e33ca67cc6e1125d33ce26f903896cf1d045b34b318d5e186c97d4aa99552050c59849cb8a7a04141b083cf1395094612886c499e313e4a114ced878633a62a791d899cf15dc9704cd5870a1c2c16d8cd499cb4db4503425584aa1b6c371890084ab4a14155838f04a9335e66b8a3299c7473421d875c99c3017402f930e99bb2b849b68b1a99b713e40e382f9a8b62d92007c00f05f248fa66bca351066288a4e1c4f728461b844e181f69187106c46142f985f20d8216dc4f7128a0fe41fb91c308ea0b6c3718c4699ab13dc1fc91c324e211d212ac255120125161c288a284b3041c4a240e58402080c0bb817b05ee481412c80e4999756645b24cc389ee0fe41fb92e1079a330a461c6db1185331647e85cf0c1e1e043224b65838e2d940df4551838e06fc2a88fc6998715ec9014445888a10f2396c471083648320c6c4150cd61cb42be818c8feb5454101472d8cda253c3fa869f0e5932ee25984b1031932ce1c7857528ad164e2938592995f32ac880864d220d32ae32486532205329e09a917c994b05dc9dd914a994313dc24b85b7070a19ac33695910c5a0f0264fc6511039327678181a721213146178914a988f4e6c32248db81e6236a61cc2030aae07f261ad089034e3bea5eec9b10bf113262649459000d2f3e26984d117b9096620d825927e2007a5e3c25908d611bc1c89176976f0c3c5354baf9e4a34f436b81f68da70fe445181170c7a1b4c47288550d892e9e33586690b3e0f025d1c4f90bee182499d87e523492e7e314838f2571268616189a0973b15fc2bb83c2970b0e149ac4b7b882a11ac032926296e31224643438b92aa24020a6c49128de1054a78814d0d8a0e2c0c64b4786520c8c57649c589c223922e8c5d1004120065b0831d082a1a349e98b471389053618e869b029a46f44008f8696d7134c53549c78922271ca864b698f06473a5b2c5510b7d2d863bd91ce96ab16bc333468d8c062f421b3c49706cd19963ab868d120218a42cf86648f1b1244060c36d01810dbe1858aa486cf13dc1c283670f1903061c284f706de0d4c060964a96a744c445992d1280e4d8a5a7c0372399207e18e84df082a13dc36b86dd0ed61b1440f8b4e96a3137c20a84f708de11ac2e1838f0d4a1a4c08681f7103d2d3e086875c968f1ea46c684df0b852cee1f38452965f04d4a5c49118e82074c48848df870a516446f83c2965b3b4c0d39068965720947ee407f85ee01fa01fc203040200fc9024b2780c245d2592c4e919fd0b6e27c82da95734cec11149d3821e041c00e441d856e1072305c24d056117e630585f9003d2746383871104f9273e1998bc6939b07f417b94292ba9272e0858353240a022a4e4c12121592716a8689c52379271e1b888ca938b18242fb88ca8cff106c33f49c3883648da4dfc60322a926f6247853a9377074c0fe4917892e14ea0c8c24903220a3a441c177229608043a893ba90ff1abc4b1486ba7f62172353c3cd021919de1e386770d4d13162f884c490930c1c52046cb8ef617c428395790e3e1b2c62846f589a229f2362c6090bee007a361c2bd0d3a448a338c4d1273d188e2dc87831a0e40d431886c5078219920afc8b30a8a59343b386f50ce215a42e6862310fe220c435884902be245c14486c2927f2a2c2c38a1685bb1d04280893f05b926e689a8990936f1e2c9b949b589a6142c8b2885a93672a34b068a90911b16e439746898d12223441049b18e864662292c743127d081e103852482bb081c0ae47b9840e1ee2435c20710d520861038820935f108479a49ad862a23ca4d5c00724d126a68e58a52934f0d0c3c493e4934b43d487b84498a96112224fc49f2585268e30d9210934316e48ca499193222a324cec30f2791265e3ce91a292071e0c4814991906629024c4c2b919a202949ec498589a6469c12049798fce1fa43da88192b1925de18e835092c756248e5401389a6161400992b28f771eec4194959858205224a9c6492c81248e2db88a4920740d431886c51a0e0f0448085ab0cc523fea38890085130cd439e8131226222cc144803091f7) (ReplayFast.packedGroup 6 0x29d405e8d9d280625a4634c38509ee02f41fb83df079e0db41a94969a88e25a262dc32314ad316607988a097bf134c5ef4c5789a6313a629c32716a1313e18584849893022c00e4c0186162a125efc30b16a31224242475f864a0ca45ef46fd89d222dc3f3885f1b8e4d8ca7992d10a121abc30d80f3014a1d7a011ca61001e008c2008a5e8047140c011815686bf125c37e40238046125c00787e306be30048e747e3892e232a011ca610a06008c0ab4475866a11d2011c7e30a06003c60d84af0f4e123c5a884f7070a02f41fb83cf072e43aca7283532122008c03b8d0d1e05306e2028a668fc71f8c6114bfda3b609b405280f317f911d61c284f7226222cc0a0813f014a03cca0191c30c36511423a49cfa3b64acc0528d2e8fc7298462488cd001e1f8c20084d1017a367460d80bd1b3a1f8c26894030c3629b44e78a69189b12249594c1b989e314c14f8c1a98931f8c007835f1845310e68f927d1976489c5944c0981e6029416d435f89f6302462b8407189202f41c28c4728060fdc2bd835e981313ec200840509a2313463380bd070a3674623940307ee307c2bd84bd08ee125c9c88c64980302f46ad47e38fc6308a4a2c26d23b603cc0528cd48fc754ac007834909f230043f18c570802313405e838507ee0f3c1b683608fc73d547928d3d06922d84203840518b2312424480bd0a7a18dc4a2846121821f8c0ac4c019812315c2008c011899302620384051892300605e848f1ab5232e20a84f7070a48dcac8836b119618a48954bfd89ee0e14a0191c307c611d25e7c5e12b252ede1839210975f13445154b8f861228524c1caa51412288452e8a4b284a05dc161824d063251ca4b5ca0914421b0c52e4801abaa1a0407389828d0f18a434342db870a1c2c16d478d814a085c1ba467186164142007c00f184505f6248809f9eea084483e400f813e02f46ce817d001e2f3c3388d851a4e28da338c0bd146a12bc6ce8a2b061636149218a3082fb027c0be86710f1a02f42698bfd1ab11e364b5867182fa02f46ce809f001e53fc25786710f1a473c11b8801105e21142868477090e356c53a4801845e378c5c7478d864a328c11b8a9a8ce353fc1928ca3095e02f455091cf069e20bc422850d08ee121c6ad8a78895f0d2405e867082fb027c19280bd001e57ac0be8baf0616328c2578bfd15461e341a7882f108a14342438a7a895f57ac05e8d9d095e2004273850b10d21f046c34801846e310c6f1882f108a1434243880118ed12be192830b19462edc273939f0a1612bc61f4bb7990e325c2f09024975f05f44b5c00f2bd6027c05e84fb026625ac5db878d000e147430d8bae976f140c3d38f7f042e2ebeb208aa492d7003c04f881d846e2a72400c955188d1e6604e86d3a306080228ec49112aa105482f83cd0d3e594428e8f870ccd0dd67bd8211210505f6007809f064a02f46ce83491aca272c400817d26f21b344b5841509221b4c91b82370f322e041ba8a748f33302460084870f31200605e83491aca272c6ce817d26f21b3420a8491246e361c53c8375905e121cad8417d817a0f7c1a4850305ae11840be87ad06ea2eba369d46f06ea07da04fc09f144d19c631894bf1301027e40086d3017a19c40078c5b09221e345368333103a186c04f8d1a972f3dfc4ccc21121112006369800f18b63582369c671001e4de453086d30c2a1054248899914d6299c11885e1250e2e5a369c0bd12d60d246b289cb0c364de420a8491133229ac53386d3013e1432369c5e110be218c89a87bf227219645db82350b0628ec4fc807525e919c600780bd1b3a19c462d8d4e8ce302f400784fb0266140c1a483df05ae1194230817d0f5a19c42438489189e31646348c65128a17848dc910c8ce3357c7c1417d8c6203046d0400f801e1b4c3388801017a36740be8a3709ce28ac2688d631416142c18490509ac702f46ce84fb0d1a28c470388690f8205346bd48018ce21b4c05e8d9d146e28cc2448a2b2c062892338c6d3001e19c440088cd1ab2358c2688d83942a08f45404d63a73e08bc50d4d59845e2882400c67109f6140c0a68491100119c605e8d9d001e1b4c3388d59045e28726acc489045e288450a8a0f09a2350a338c0bd1b3a1b4c00786710c0635645518a8309a22ff26acc3250912328c119850d060e217443488b30f82356484b8d629ab3367451c89f7282e05dc6c8809d01320d82338cd5915462a6c3388a829ab312246c1823709a22a7c9c88a5697fb5904478c213042e3d92369c6d32a56003c6c08b61017a36741ef80f31466484c244886110d21f7c3e081291af6039c6c446d3801e54ac369881f845e08dc50d46d3817a36745b0873f0266137c67988f1103e499c25e8b3b0da60b2483482111ed9003e5138bfd001e02f46ce8d5914c229345368a1114761344195873d09ce073418682491ac2353c285878f10ba38cc0184d59817a36740078a6109a235846a7878f1ab12ff600780bd1b3a2ff43468a6109a235825feca6109a2353a2e8c5030f562162007ca272a56003c2e84b51891229a22e8ca6704622842007c34916c204cc6b280bd07be36744e580f31b160b2400785d10a1a36345fe95c11685174618e847716a2137c67986dd103e17426c6c85d102a29344fc8191865606426c5c0bd1aca0d244e580ef1b13))) (q (ReplayFast.packedGroup 6 0xcc48ed850d10c61efc9058a5704621d7c509821717210966155825905ee3122211c33d09f21de422e83f906b6033c17c409f882a027a0bac07501a5049e00784150a0600843d1833d09f2001c18982bf024e257c31b863d084634044d28071019e01d438583f7079e0074ae1942703b9049e09384150a0600843d1809f89f20f8c3b5846b07e2027a093c00f0a0600843d1833d057e0c4c20a850d10c21f7c27c800702ea257c31b863d0846340407989a500d201c40678075024e1c2c1fb80e7079e0074ae18b4703b9108e15f831307ce0e44939962f16ca034403a8049003a109421193e72679257e19e82bf09f21de422e930d05f105d600784150a1a21843ef850300421e8c19e84f9000e134470e895f0ed611bc23580f3057e13e44d28069024e039c8c1817504fd269615f833d05f1257e27c8cf121f225a4324864d1349235e4f4823113ad228e89a885b04622a723c6c5e10bca2b2a3afc5e10bca2e4a027c4d119ad0086007804f0f2e0c5c39f802108ee137c8b387590bba17bc2fd869311ae000481c8629071e339c3354021801e013c010875f0f1a10045148a7b02a21e5c26883332566194405291db13c11e363c6800f009e1d7c3cb831709a2054426f87590fb627bc1988b25014a268a3edc4d10f6f0ccc69a92b28f1b003c027875f146e143442e81510f2e38d467983cd11ae0e3c1ff89d8809f003c64680210ebe1344007804f0ce6166e0a8859a8ce71004202848918e5166eb2c847709ce142c42e88c51a264e7c1ebc48715f1013e010835f09a21e340078151009e28c44f484e70a12092e485885c809f054418b804f192d036e13d85dd000207c2027c4d1273e139c284885d22621cf421f813125264b7458994f325a20e3c02780a507ae0f1412580db0b350f5e30d905e8497137c268850910be210c1e283cd0b360434339875d049617743ed87b707ad1e363af8a370f1a2a7a0d5c33103551e363af802111461e3471a8cf31a6a443c1f58b968f1b003c3af802111460544268878d13de0cc48ed895f1546162c53d478d82a213444f783310f1a476a10bc58b042e19624afd21d1f8e084483f48a38802101463b47c3a11e59521f1d0f9042641f2010c021191a003a010c00f062e1f0c3cb88a308ee137c20a9167246e17bc1f180210b4219aa451c00f09a21d7c3e1895f070a228c273850910ba0ffc4de833313b126f6273850910ba22cc4de48a3946e13443cb8317114627ba4afc151001d2196199886518310ffe459913109ee0ffca79895f1b8d2c4e273850b10ba44c427b83ff25ba53cc4afc4c312bd1f0e3af800f02a21f0c635840519c611dc5898c4698d7139c0a884d10a16217423a8c6a962702945898333066a2b52589c47709ce14ec45e84890fd64b445894ce3880a139c0a884d10a122174459847515aa335619989bc9957054464bc4d118d727a49cf89d88f87003c0a8875f062e13443e18c6b080a325c58b8bf50912228a635ce3517fa11dc62384df082a34840679237173a235a5fec48f21fd228e1c2833117fa476c05288a28f87003c0a8875f09a21f0c2028c97162e2fd42448c6a8f87003c0a8875f070a13dc2688a37195611dc661930f014a03cc3e189ee995713444f78c6b86622512634c163276d310e1099090983334d488745d98bb20c0a4b4cad524162f023afc971001d05363c086c527aa485a060c4872c25008e580840715e9003e0608c190fc6008c0a689690ebe003c60095eb069e20bc4228a6f150e121c6d94c19801e008c0a68969150a2a1c72d8a8292d3030428184af02ad003e00788cd12d105760208ce280ab01540ae414d87a205321dbd26f076d2ef63c58d06976319546554b558bfe2d52262c77b09890b7609982dc968f0c64999493d8a8624f24c3c337130d25be3be896e93a30c9c5a349bf863a26fa0f1c33f03c505762b8815c923b0c6448e400f829a003c4658bb112d2125c6238385017a105434d88a109be48dc2e180610daa0c6c4e88c42976325a42818b6102ad25a6281896902ad2b7e18e86030eb9268e34986a50d0d25a60a68a830046053406080bd2a561d7c6ce8a2b150e29441179097142a22fcb1487c1170228fa060c00f029a0304465ca6f080e2a0228ecc6b080e31fa060cc23018202f4634848f188d0536007802312d2053428e835f1196268c248840115be23148a295b295bf10044f049a3a6f22b7a465c969001e0534466835e8a3b05344b4800f0046232c466942d15be100405e84e70266001c27b851d228a268a56fc40114f5232e0a6800f06bf10142008a74829b25a40078023092e33541af88cb177a125c2688405188e02940a68adf09d205043f391310fd644d441488bd170214ec5fa8c99045e08cc6f1898295bf125c58b8b1509ce14ec1859404829b125c62380a5177a13dc56f84e9028244c43f58829117a2e0429d8c1917ea08bc0a68bb095bf2ef424b84f715aa2c5c273853b117e1f045c0822f15be05345634cd5892e1f8c65d86cd017a166265dc0bd188f500c623857b0b312ef61928329064e2b624b4c9691845022604481dc92d3003c200802312d232ec25780bd018236745de8a77080245142688b5109ce29ea65dc969001e100465d952b017a367453b84d1091229ec9c88a4e997725a4060c48f018125a600784050802) (q (ReplayFast.packedGroup 6 0x13a4285885d10be44c489a817b17f6216c8e58b89135a2f120bdc4d109d2142c42e91310f3a05ec0bed431144905ee19b82bb2a8a0b9c9fd409f801e006c11484d1013e05f40bd82ab273e05441eb417b88ee134427483310a162174898813f01e605ec27b92630daa13a42438c2882f713a4285817b10b905f6114879d0c6e05f4155c151090e2bf20bec79d10c9027e007801b013e0aac007809f02fa32aa155c229049505f6007801b09a2027c114817d049705444f7417d8f3a1eda04fc4d106622c94052817d0037003c00d82ab001e134404f801b09d2142c42e948b0495006e00784230036054423789d880ff44d4027401b8846143443087bd10be44d400d800f013e00841f787db00fe0c4c0a889ef09f20cf47e1948f0eea2ef415f86af085611b42cd885b13d9166e5538abf1a2e2b22236c5ff257d10ae0668b9680ff0fbc3ed850d10be44d403f84f91f862ef4215815108ab27b442d89d688570c542ff948f059610962d7866c80ff143442f913509a2054403f44238a1a217c89a801b001e027c01084d11912335c0a88c891eaa143442f913509a20fbc4f6807f04b20ccc1fad2b30b0a186c67543ef89a218da00dc09f09a2003c3c5801b2cb2139c285885d04960aae0a895de849759640bdc4771189006e0bd800f013e1e2c125801b0556054456c42ab89a205445678d4315ad01fe58d807f1639006e0078021013e05ec00d824b035705443c589ee80ff20cc570401b8496134419992b30c3601fc0d5801a80ff01fc072c15113d901fe26883332566186c43c86af0a1a217c89a885b02a20d641ad82ab04b2275c340858500264e0c2ee83ef16aa168c48082570cfe01fc07243ef87ea03940678b2c8497092c23742f990be44d466b424b8f16092c2688217a41629720bdc00f013e1e2c268815102f6344cb2c84e70a162174aef833306b6256a0bdc217001e054404f878b004205ec1f782f90a1a217c89a81510f1613444f6885b13ae33740a88259062a21e419986af06b6004c330845b0fe90fbe10b850d10be003c04f878b00421344b0280f31ba60fbc5518aa5226a4db452543ef8a1a0cc41ad895b10b905ee10b850d10be44d40078151013e1e2c01084d1057205ec1f789ed10b6275c18a8cdd10f20ccc95986af055a043c083814b08b6080c33088f1019e071a1f7c1510f160be64f7825589a221e4357892e82f7003c010809f042e1344b0280f30a1a0ae442f83370f160be427b83ef04aa25fc0bd85ff199d0fbe89a8aa510b6288217cc2170497092c2864217801e054404f878b001e0d6c51b89d90a1a217c89a885d001e0cdc01084d127f6093466b409f89a2003c04f81510856085c23b8d130b360fbc20a84f91f8603cc17c846c842f1154007833d013e13e43ba86af1f86186c10b842b02a2008426884230c6e27545cb80cf1869108e28688610f7a218c3df84d1084a25a421187030cb217845fb44558856003c04f815109a2049c31b84d106ea049a215c00f09a2027c7aa859b0a1a217c89a815100423224093804f0662581459280f3014a13dc64f819d05f24a1455186af1135085e007809f02a2134410b84771a26166c27c8fc31eaa0fbc4c982f987e22e5a10bc00f0c7a13e404f8fc3067a1dd417c850d10be44d4003802102a2085c1ae82bf009e43fc71a8455172e0fac21584cc842f143442f913506260c5410b804e8c7b003c04f8151024e0be4268846f0c6f0cc44cc8b2488df13441bad20b14490be6286885f226a21740078021066e3d54a9982b919120b9c18a804f0c2a054409393fb219e228c69d4127992e27ba04fc02109a2003c28187a3013e11dc17c85c72b9e0dd409380f302a20fba093c4f924c61dac093437589f21b845bd835b0726416459642f9801e054404f84151a2611dc28180210f4613e4268800f06ea1dac23780f305f20fbe244848715f61f2461342f98a061e8c27c8477001e344c1ba876b16f61054237810705720cf417c845b00ea0074068933c86eb1e8c19e835b05f206ae06780e591e20dd204fc00f02a2039404f85c7082a143442f91350a0600843d184d1001e0fbc1ad81ab0c6e0fd2212c85d22622aa20d5c3ef084a140c3d1876b0b8e105427c81ab0c6f0e4c596803524a601ec1c88d008357105400384d113aa58140d580f307220f9c931863701a201ec9798049006a57b231bc4d12c0a03cc219865c884b171c286885d226213444b48aa9084642ba1f7c5030f461dac286885f226a0cf467c804f06b61344156845b055203cc087810705ce581446b89d5029607f4596950f0405039628180210f46027c67885c70a1a217c89a84d107de0fd416580e487eb28146728aab24162d021f7c4250a0600843d1800f06b60cf427c877927060f8c22e846122560fd4b1787e5079e1aac1f7801c8b1b1aac07794da884b140c01087a3001e027c67885c70a1a217489881271551108e2c7858d17ad049e1ad80e5a0da51e401a938300f5027e0078151001e1054286885f226a140c01087a309f21344093804f013e108c3b580e50356235c1ad833d0c7a331466d80d10da50aae3a68259861e276a072c00f06b6140c01087a3001e143442f9135024e013c003809f084618f493983f107220f9c3b5833d09f20d6466580d100ea01242128259198a039410bc8d709a2) (ReplayFast.packedGroup 6 0x44d45bf86e10556320217cc00f02a2006c4f1809f00362a04a8088bd108a0be412a850c85f3101c0be42aba9324db4605418d8c3a313204fc01b1456003ca45801b150e003c0c6809f05373234af5409f831a003c0a8801b013e0aac3f1848715e9027e007818d0f3a027c00d817b090e32349c38c6c831b027c0078151003606344f1829b099e13dcaf58a830e7e0c5c8b093670eb2105488f85dd0bde04344d18a5100021b8c23f8085066e4b3c1ae429b8f2e57aa0c6c15113c606349c380c0831b0cccadd92b3014a186c4458a85062e1e5c4d18758813f003c00d809f0f3a134c3a3815105360aac2438af5031a108a155c79d06660544959861b0cd616e46218ab10e5619440678d2a85371e74269817b04ab121c0bed38714dd05ee19995bb2566049e0528650813f05444f184d30dfa44d41998a830912447c9b68d5104da1abc0798a510043526451f401b82f6006c20284010042003c04f812717aa2fcc1c2885b02a2229c4578ad507fe21145fa824104522fc2093c02102f6027c00d840508021344007812702a205f464c8c75162a08a41eb8c9482fb0544202840109a2216c45388af226221141af822918ee05f458b4127813e05ec00d840508020084007833302a20fdc27384d10622216c2f588a7226a161445986fd08ee14ec57c409f801e049c14d8127001e05ec0ef801b080200840a8809f0f3a108c5ec92f707dd027e0a881df09a20aac37e8335226a092c12a809e824f003c0bd81df00361004010812729160be43ce842314f50be6a4582f902a2134442d88a7115e44c4422842b13de05f62748331028204fc28480a501e605f2215cafd048231ea093c00f02f6077c00d840100420ccc0a881270f3a0fbc53c84238b6e47244a795c887df139c268885b114e44d445986fd122e2782093c15106661344093824b89ce1344188885b0bd6229c89a858511661bf423b853b2bbd05ee00d840502f628c40bd800f04960a6ea458a368497003c0bd801b08020544125879d05362aec6508ad08537003c00d817b0496054419a829a8497092c155425584aa2f62125c40109a20cd45198255145105ee00d8405001e05ec1258229153e05ec00d83ef001d0fde63a938716290fbe0a8840513d2101420083e3a70e29d2125c17b0036003c125835e87af1224198894524163d54620435f82a210141c589e906620d7c20283d709122a6a1ebc40509a225149058f5514ad0e2e2028a9e849705ec00d800f02a20ccc202840109a2092c4f489cf14e905ee00d8021001e05ec1c5822908020f5c3f18ba487af1e741148401194229ea1c5c00f02a20ccc0078021003605ec14dc00f00360a6c1eb89d7031b11dc27b879d135a06342d5838b28de1b1c3478bc70cfd0f5e20083d70fc6284a1ebc47709ee1e744d68ca1149e03dc9fe92390c361abc9318b7b174e45dca88429b89ce1e7420084d10a124acc42e861b22624e9450989e1135a50c4527417b880213440bd829b05f3522c552429b82a2049a12ac489139d049e12a8127270e122463c425593da0ccc4e78a7882f705ec0a8829b0912095214dc255291627bca4584d109d2581428480f310be44d49b682171ba6292a12ad48b154505ee0bd8151049712244f5840103574e1c53b417b8802054426884e70a12217c89a885d116605ec84b936d0356277412a89da8357139c284885d22620ccc959861b10f21abcb0292d101e60294a018a4f293228f20bdca7708ea27aa093c4891631027e5fb885b170d01fe50e8d43141d006e00d809f0556003a00dc00f00fe08a404f801b02a2125c26881270a16139c4f7412790ba22cc4f784e7066614ea03fc09f001e01fc0a8848913d501fe04f807f0036003c0938415091e48dc1f1876b21fd049e0a88126825f27b412c913913d1027e00d812f013e1344274850b10ba44c40bd84970ee104be04f84d109d2142c42e913100fe006c09782f908ee13440d586e11eaa0e146ad8d2908e106ae26884e90a16217489883ef25a23024a79412f813e1344274850b10ba44c409784e902f7472c512412f813e1344274850b10be44d403f801b0042003c0bd84f919e23d541c281ab01e6043c0839389014a1c2c1fb83cf003a01dc0698359029604bc401804e83571b84a4c804e82f7140c3d18c8907ad027e04f801a80ff006c010800f02f601fc155417b801e008400d807f09a205ec114879d10ca092a0bdc00f0042006c03f84d102f606ac0a8829b09f236941b58bbc8537122458d41ab88ee139c199850b053621720bdc00f0042006c03f817b03562ff20bdc01b09ce143442e88b319a901fe26884e90a162174459809f00fe08a43ce93a50c364d8c51b407f80fe027c0bd948b07df12245fc417b80fe027c26884e90a162174898817b05f313a42448bc282f721744598dc70d5e44c4a7980f329320be203fc17b013e01fc51b878b1eaa11ba03fc09f08de1344274850b10ba22cc6e386af226253cc079809f10be526403f417d88ee53920bdc4970f3a43fa04fc4d109d2142c42e91310662316409f401b8036003c04f82aa8037003c00d809f045228dc04f817b09a213a4285885d226205f20bdc4d109d2142c42e88b31b8e1abc89894f301e6003c010801b013e05eca4c83d789d228c451a899d144505ee0bd82ab82a227620bdc22909a2)))) (q (q (ReplayFast.packedGroup 6 0x6e19392a8801f006c007812b00fe02ec010834523c2360a1ebc73f067e074c18e838b194e03c2010c01b0042298212ac5dd2a7d05f62db855a81570c24a9e407f8042308a011c79324f900860a8801b0042008c1148a868047006c4f1800f003604ac01080bf0536008c03f817d080e095430d80ab119509569fe929301e603dc23b94e5184105f603f829b09ce142c42e91312396294203fc29b09ce0aec7dd885d04aa1422011c12b00362a02010c00f017e01fc095801b00422c04583916b0c861e0440380ab160a2b04011842a8043006c03f800f025605f4244801b0042482c0078a51126a2a1a0bec0bf190e2c0c8b58643100e13a4055851d190e31fc8b49341175101fe007801b00fe278c095801b1502101c00d817c80ff278c541848907ae143200dc07f0036003c05d87d280ff006c007834501763674a4a812b00fe123c23f84b9080a316c2cd8405143603048128a9c8973003c00d812b091e11fc03f8345017652546ce84b90a76166e39f84fb0266105424884df0d3613342e18d750aaa55f229dc53b047a2a7a29dcd3b172a3d5c5d944b989a20a7cb20448f8256006c0a88c1b00360544536800f0036054405d8d9d09a22934978829f8c36257203fc12b0036003c05d81511b3a0a7c247807f080a2a7c2688a1b061211c454d448f801e006c23fc34508eb02ec8f0429f89a2353c2028c1f18ca0a7c633446f80f2034a03fc4d100fe0c2423a846f154511d618484d109ce46ca03fca21143a122403f447189ce0ca45a8446f994611b61918a5c8857161c457884508561432234c2bf2a09118656385eb162904f615682a901e604f42d9442d867e47f2215c3572bbd108e2cf866a87ff47ec69f401b8036308a1fbc30914190fbe507885b14b50e2e15b891c86bf0c2c4f64189868e13e49b7863911aa1dd436b863f03a60c740c486c50c5e55921abc643015509662029212849728444fc823b14cd062618e834703a6062425c80010bba143c3ae8223030a1a5438f4189868e074c5d1850f030a2ae2055c0bf2805006e055801b001e04ac12c822903120ce41af82f7191a13a454e8e0710ba44c412591cb14b5096664689ec8313323455240f5862e541419c81d30eae2224301838b2a0606e433640ab8036003c05580f513d227ac4f6810f29ea27ba087c489080a13442738d450a0a277442e88b3017e176c4eb823b13aa0ae469f82251662116a07ac0ab0036003c268818904b203d41ab83f7091225c410b40f589d20ffc5bf8a21153e2a8c703848910c21f7c3de823b14120ae448d82f703b2076c22d80f524421b8c525810f020e0fba07ac43f05ee116c91086af01e611a42308703025204b4851906b0b1603ac07a43ff89d20ce45528a1f153a3d54703885d047644c44c48a0684b313a4268800f03560d5c1fb8489042e142444f825887ef134454d8a59080a53321abca5b06ae2a820c4c0ab001e0f5c0c443ef91f200721f1d3df24ea17748a4931b0295096619c84f90f0252d43ba863f0d5e1b5c0a641ab817e176a0c4c4e909a2142428593870ce502ae00782ab003613440d589ef13d627b42449391062e1e5c4ee8c89015654cc4ed89d713aa06240b58005080209644f041ab801e0aac00d84d103562a8c5528489062e1e5c10b8c89015654cc5258a21141206240b580050802096453d41ab89d213441f18509090e12240d543e3801e0f5e29f885c8717180c93a4259817e18d4a0140ab8bb603344df401b8256006c0078229015627bc4f484e7080a4f249a0825912b2275a055c22909d20e2c1eb913123960f8c15d8fbb153e02ac51043e394ae02ac50743d790ba229c703885b14350e2e27482290672074c4ac835f153e2674525435f89d21344aad885d1c0e142424383e284970aec9fd412b92a2003a00dc00f04960d7c095848926620e2c4f489d7080a006a1c5c48906721344120920b10be44d442d936d141e28347aa8cf1049a0acc9a6412ba6622a6c4f5812b14390d7e281874704961e8c00784d107de12241c5885d10be44d41af885b07ae275a1afd13526da0d7c4f789db272232244ee438b89a2142428684e707150fbe1f78aa309ce2a6c0558a1c87df13445518a9b13d61014216424b801e092c155c4f9136d092e007824b055602fc31a940307ae27bc4eb89e109ce10044da43d789121344120920b10ba217c89a885b26da28845078a0d05663eea1afc1d30672556c10b8a4b05f30acc0a4424b801e0aac55189eb143a0cd412542ab8672074c9bd413f89ee0e14a2c94031652130c05295a108fd03062f2929e813f01d40e1408989be33cc69080888043133caf588cf150d006e6548586801f006c515801b05f20084267800f150e24a4af540218042006c007815113c50086007802104520be400d8a868043003c00d809f05f20aac19884e902a213dc010847716e212240608741067a0e1420a87ed114211ac64280f30d5e1b8436b86dd027e30bc3f38963226a30342c38ba906be02e467f893906d64b021afc4f7070a105423586d728060dac0fb4021a416008417c800f09ee006c1af8c330fda30c21afc00f00360be45438b7f15090086274850910be581400d835f14a244d49b680f305f2006c0078a870dc200821afc01b15050aae2748c83045231fc24485092416581442f8c2d01e6) (q (ReplayFast.packedGroup 6 0x2a44272847d0257142443487c11702292a055c013053e057c09584d108fa36cc43487c11aaa1b0412580ab141d092e268847d1aaa1abc125838b045e08f4518823903c6280a1c5c24d09a211f46aa86af0a3a0fdc1c5873f06360f5c34e82b729ee275c505842f1192463a1fbc4d108fa36cc42e88b32a02286a125c4d108fa36cc42f91351aaa1ad435783f7045e216c11c8401049628140f18a32880328d40f18a0687ef0e2c12583d789a211f46aa86b514390e2e23e94ff07ed0a7e0af8013001e0a7c19484e7105222cc3b3861b02fa5004516429f8156285a12ac23d1515092e3c7885882fb08bc50b415f8256004c007815f02fa092c268847d1aaa1b046d9885d11660ca4959861b04aa28940e991730ab50956268847d1aaa1b046d9962910ba22cca808a56849758a427384d1151610147039641273e217430d8a2d22621a644d489e482fb057c0958013001e58a4268817d08fa36cc42e88b31aaa1ad4126873f06320d3412582552a02174434e86c3056e04f4a7b83d713e509561a685d10d86280a125c233047e28c41c58a9a82fb58a42688255091205f412589ff049a1cfc18c82b52b961b0c5f2417d849a139c119817d117a21147038b6f0d5247ca12ac3291b664acc42e861b116605f4aaf8a2c849708fc545417daa022a2a0afc013001e057c0be840109ce092c41788451c0e2a2a0bec12b0a06004c1a6815f0f52003c12a817d09a211f46d988690f820ca4959861b0a3a0a7c23e8db310ba22cca808a9c82fb11f40be42558496139c2688829105e22cc422964d1b66381c35784770a460adc398415f8256004c007815f04aa1006268847d1aaa1b0419484e7189e296a0bec4d102f90956268815f08fa355435a851d09a236cc43487c106524acc30d8255053f0ca41a7830b146a1a644f6425589a23554357823302fa2a8415b876f156e0d048c9417d865246320afc4d102fa09541258829105620bc4228db30652139c45987670c36191c0af940117cd057e19484e711661d9c30d913506164094ae3815f0d3228b212ac4d1049620a441788b3108a59346d984770d5e134412a8a8d046626844ff42558652139c2448bdf272230da0bec4d1049620a441788b3108a59346d986af08ee121c2448a8d02fa29c2125c329069e05ee1858a8e8257004c007812b02f6092c12a829e87ef134410b429f89a211f46aa86b50d820ca4959861b053e1abc51c8a45080a4e7c11f8a230fae27d214fc4d1182e300c202939f047a2ee4aaf8b8a84ab134423e8d550d6a291c34684d108fa36cc43487c106520fdc1a7424b948205ee19484e709a20c1caa98485105e11f44228e071516554c41488b32c9a1abc273832909a20c1c24284770012134427383070652121423e8471151904ae009800f0256134423e8db310d21f04aa98a4909a211f46d988690f82554c42f91351aaa1afc35e86b5061616143a685df0bce234c344412b82f604ac268884908e22a340bd840109ce29041949211151e29c430d825505c1085e19490bc82f7139c268850b10d21f04aa98a40827b1a7448a410f8d824cd2019c47d2a71004e009803314da13440078151161e2a4423e850910ba44c454f89ef244a01fc7ae821706420b4451b80a527922a9418b95470bb6288411d8a092a660ae409e891b044a22540ed80d70a56184ca77403380261344007850309ce043c0ab8a6308fa142442e88b31b86293426884e708fa142442e88b314ce10149cf8a27017605ec0198a6912360764490824b057a1f5c03a840b038d05ee20284d1273e176c513410f89ce13440a8817b08fa142442e88b30ab61344273851d13d210149cf89d9017e176c4eb89b513da043caa389ea82f7054427384d1151627942028e07273e217429f8a2c829f134452980f70f9204ae2028a8a824f370c567944d15d100d605c807301a5004e4a8801280670a7c42b401389a2003c093812b02a231845368a63144e11f419988790a124acc360885f0c36293489a834109fe02f41fd814f07f20f3c08181091152248c009878f0cd5004e53684d12566186c535885b1422052c009866b01a60c141878033006a273451d412b89a22c3c29d817b097211f4095850910ba22cc31a855b8a3a370c4ee453b94da298c28e89de89732c3c268817b08fa142442e885f116644d425c84d11b8614744f689dd10b626b44eb451d866a48920bdc79d09a227945488a2d02f611dc2438a710b6e4e944a7861b0c5a4ff434f80f70e6e0aec529442b97a200242fd85ef077104ae18b88f2824f1344007812b0a761224093815114da10ac53141278a7614742448b0f0a1221744598127293e51344ec4127961e142442e88b313ca298c51695bb26c61e5c093453b8a7616ca095c4d1001e04ac2f5853b0912156c2cd45eb961e16cc244850910ba22cc2f58635842e27ba2f5d391144a513452945b394662a3403f89ea8ab7139c9c8850910ba22cc2ad944d02a22eea2adc151183910ae2158a2682571344007812b0ab6166e0a88a6c8ab7139c29d84890a122174459815114c65134513453b82a229a2095c4d1001e04ac28eca91097328dc03f89ee825704ac4f289d9091f27ac241842b8d6a21e2095c335244a2a3c5468a63145a090424488792c0a217c35780f3226a52644c8407f86624892010c4070a19) (ReplayFast.packedGroup 6 0x9ec20082b503b22c8c11a8b7c829f13440a74159984605360a880130252013c0a69481002605640cb420b8f0e468a0cbc4d108fa1394284885f226a2174426913108aa03e47ae80a5032e0fda0a6c129009e004ca408013001e522c0a6419788ae190c0b3403381ce00ca0b3c3f90d5e0de4228412f817e4df2094c04f00261344007812f02a2059c53184e508fa142442e8861109a1f7c3de8a3b142254ac53380bd07be03cc0cb916b08ae1dec3578a6908a256ac11d858b025204b42b280eb23d1065e5088a670462289a097c503025e055a0b3c4d114c6053e272847d0a12217c89a8d76825f013c009829f09a2003c009948b029e11f4272850910ba44c4097922500fe3d7416880a526fa09620a7c29f029b279454584e91c0e217c89a893f151d013e027814d029e004c0078c2302ce204418c819702ee0b0c1eb419789a2298c272847d0a1221843ef824b13f204b4034819728f21c4c0d3906a832f01a40cb8d3d0e2e32720cbc0690e521c9c84541678026308c1a48475001e54b42368013184614041a4831909a211c425c84e50a1221843ef820b02ee092c096812900d2039c97a945b02ce34140b1825125cd059e1a4850128b6499c792819729be4b340b38280849703cc408420b89a2139428488610f7a1f7c42e8815059a132c07d824b16662d7c19593c50416442c07386812199092e096812900d2039c12544cb983e2eec11a8b44897354b4280834906322f2462e8c5f080a484c11a886116b21f7c0bb80bd07be03cc094812d01ce01a497a86a929e2516c128c251050111c66118013001e54b423684d10a061eb469e8f2529be4b342bd801f0c1e02f433a867b07be03cc53184e50a1221843ef847102ee4504973447186320b344fc827d195a34aa236c0130362308a1ebd44b037d0e2e3be8757096a34f4792857b02c5092ea3c945b1a71053e0a880132662003c08a84d1029e11f4272850910c21f7c009833d063211b44ee80fb04960d7415f812d13aa069c7eb424b829e056423689dd01f6003c08a835b1fb610144f44159a916004a0a7c1510026003ca45814f13c905360278013001e092c2688a63029a11f40e98347149a482ca6289de829b134453184e508fa142442f9135029a0f5c0ac83758ef656720acc14d09a2139423e8509149a03ec43087bd0fbe217440a82c9025a01a40ac8c05180e2ed435d82352b5656545a1415981f60dd435d8a68829b1344272847d0a12217c89a814d285a05621bad13d0656289a125c38b009e134400780130496522c238878102a204541ba89e9080a277407d8ff888e3003c009824b291611b40a8812f89a211f4272850910be44d4097446d89a20dd623e807f06e90a7e27e87ec8497522c0a7815113c9013e00987410a06013c126824b05f224c40ab424b8496013c007829f14c510be1268343056a10ba200c24d0d5211b4140429f80261004354829f29e1100620083190e82140c238918f03060754126846d04f20a04a3486970d5607da238c4d1029911b607780ed1152132a0c1c7410632463c0ea8343049a04cc9f88185030614b4454860a885f3ca40b186df232510061a191e28497013c12584d108fa1394284885f226a0acc126801324da24cc0a883f713b227a44f685e1046a1d249f189d487ef1344272922500fe0b4412cca35279228c2125c04f0566004c007815f126605441fb824b09d209621fbc4d1001e28b4546848907ee58144f243f7801e2a342448013068603cc92d86af145a21843de824d09a216cc54586ff046a1a0479489fe809f013c1c5d331002504ae315862511a1013e009800f009e04ac26884e508fa142442f9135009e14040a8838b2a524d4c3c183d79476299caa68a6a8717013c23e84d109ca142442f913502a235cc26884e508fa142443087bd14d20e2c34086a50d261bfc357875a87170c7426f875d053f18242fb88c715ee22720accd73063a12d43be84df02b104ae0a88a62809f1344095814d02be013a0a6c9df00fe289a027c04f09a2139423e850910be27ac18a913513b2053409789e90f0254cc11a89d4829b0c543c5814d23be27b20a6c20f13b5013e26885b309a2139423e850910c201fc3de885f226a0d0c0a6804e825704ac12584e309d22bc4a45952304b32c2412c8b0a849713442848e070496057c4818c5c82bf0c540af424baa5a522c291412b90be218489a87bd14c60c54095815f8f0e5512095c343151a1224095814d8f0213f429c87750a56149c357814c82572a3c2688990815711f42424013801e004c05584d102562a44272847d0a1228841178a3710ba44c4b3489ef047a538454f412b89a2057c0958a9109ca11f4284885d226259a412589ef08fe28da125c4e508fa142442e8815064a08cc12582d314ba2824885823715461dbc54f424b8a1221a43e08dd682572a44272847d08da04aa0afc4d102be093454884e508fa142442e91312cd2092c14f873f13de24c451b429f89a2139423e850910ba44c4b34824b10be44d412689ef146e2a94498830b0e9e1774493424b8a1221843de87df049a0c6414281df0466092c39f89ef141225ac1a0918f02ee0ad479488011545092e2848233064a217c89a825b03be2a944c18bdf1545057e548815f09a2139423e8509146e217489896692aaa27ba0afc4d1064a))) (q (ReplayFast.packedGroup 6 0x59a44f1813304aa0a6c5408587046e28548a38a2a8537004c09e800f02be29f453095eb01922174898966913c62a14272951b15062f7c192814f1455095654295eb0192217c89a95c70d02564c2ee885d226259a44f188690f8228fc1ba8b8115060c94a1d86cf2a3628ac9338af715021c7c2c3823f142a27f431782bd269d057e0a895eb001e004c09e8a7d0192217c89a815f0566095454289e30b0e01fc50a82f91455095618995eb1502278c3c5950500fe28aa0afd5eb001e004c09e8a7d0192217c89a89e300fe28ac12a813d00262a141ba85871506057c50a425595020dd43c5863324662a0a128c15115fd04f60098a87027a004c0078a7d14a2043e23e84e7065e1b0408784a51aa104f60c182b704a2095439f814d002604f4099834105360d0423e84e700260f7c2678a61150228fc34d9553060e20bc11b9211108a2ebc30d850d0176232c29e8887093a170a1efc0c910d21f045309553147d04f623e84e707be04f407389e301f20cd438743df93c629848038a3e856f094412a814d0026140c3d5885914c22a0c75b8a3e85370c6c126918f056e53c435485d304f607c48bc425989be1aa4a7d425182a2004c0c182510536096212ad5eb001e004c0a68a7d0192217c23e8255150a44d454083df14c109560a8825487bf0ca4ac9864925650f5e19686bb1b29043e6e180fb021d0b5e24487ba829b004c00782d7029a128c37a95eb150e0ca41eb88592c521e3c5c78a83280a24da1ebc329147e0c1caa991b71d6e48444148a511506186c459878f17a21a6c3b286af15ee108c14c414d85ae004c00783d714fa2a1c23e80c90652355443486b50d821f045418a5117021e3c51f941b02990f5e6008a7d150e139423e832909090b5e00982d702a229821baca85041e28fa16bc18300260b5c128829b14c10b5e0c18013150e0966541949f13c509560c180132bd60946064885d2262278ca488a868307003c0098a7c82fb0c54aa2415981f603e45714119896a445c30187570232056429641678b720af4336894f0bf60ee49bf872e829b0c6c34e8d1f056e09342fd85ef29460ee444640c989ca1ff2027c2b528cd004e027801309a2003c0a6817d01921dec145916b27d2059c184825509ca11f428488690f8208bca158a2482cf286c11b8a0a819305f40a6804f0026134400781670306139423e850910ba44c44269669045e0944a9580c91b01094611789d9281a08f44f4418386121344128952b04a9059e2688a17143a11ec42e91312cd2275ca958a1b046e3604321895c819336dc22b8643019203cc0b3417d829a013c00984d1001e53fc12c817d09ca11f4284885d10be21a489891350f8259a422a942b07de50ec367878324ce190c40f818282fb53fc1a6850302fa28b450b8a8f10b622c43e0942b23ce33d45294259829a013ca7f834d00261344007850304b20d2416b84e508fa142442f8869226a1f04a1583ef06ea060c0a78cf486eb0c941178b5114390b5e1a6850305ae1abc268817d145a2a34547916b09121bac3d691e314810966a7f84d104a2139423e850910ba217c89891352cd21152128c9e5151a13a46294183ac32282a0a7c63312b905360278013001e05341ba84d104b211f4272850910d21f0443087df10ba20540c1823f029e04cc1a493a9046e09446bd80bd07be03cc0848103025a052c696418384b2134423e84e50a122174898966912de27a40998349275228c423e84e50a1221a43e0885d102a0c941198b8107ae0b4c54d8a451406442c0c18a5687af0c945c0823316a250ac5bc8c17030630fa12cd33104b208dc516425992de2a2a128ca3313e6060c1258a2483070c740c1424b8646266ca154183849a4fc421741598a9a19b20a6c04f002613440078159029a2a3c272847d0a1221748989669103a28d49d489ec829b003c009804f02b21344185824b09ca11f49e4850910ba217c4349131226a1f04b3495c71bc61a041eb8251029a27a49d4818317810946185834d0a061eb48b5825104b10f5e26884e508fa142443487c110ba44c4b34830b279227a49d48a31064a2e04522429f8d46060a125c013001e013c0ac9331049628b4128c3252ba1092e268882b226a2f3c545415989a2092c54784e508fa142442e91312cd205640d889ec82b31344272847d0a122174898966910d21f044f693a9146a0564524424b8c62134412584e508fa142442e886922621f04b348de304a24fd4a168623106a2ab41198ace84a30d34281825126621344272847d0a1221a43e0885f226a335c1928bdf1702291a125c34d0a064cc4481824b04a306c40ab424b861613445168325069e26e441541838266258415b81832775065e43487c114b649345244159864a2e020a7c34d1845053628483250ce104a67fc835b1fb5013e0278013001e04a40a6815914c6053c18d81972a56299c1258a4d04a21bbc534425181f61344272847d0a1221843de87df10ba213440a823b0d7608c414a95ab025a114402585731cd6162c932424b86360d240998741049a463c11d89f9056a20441188a2703b24a8c0f188a90dbe23e20cbc14f06361344272847d0a12217c421885d109a1bbc42c94f114d21df42ee8b9b080a065c52680fb0d76113425683d4832f21643be8b9b29e21aa418d8741049a463c2e986130aae) (q (ReplayFast.packedGroup 6 0x46216dc089085e046422a8339153244bc4f34119811210bc08c87930be20a9c3018664823302242179559023210bc16d840117fe304460a81510b662b72200c119085e11740a8840088bb0b6c54c440188f6295216dd151085d0466044842f2ab210bc0a8811901120c7454a8a7f152628bc4f38a99293e13bc30e8a891ed24ff445c88bb117a03cc3de87bf0fd64b4405282db14e6122c2c584010e0a177422e4119811210bc3c08119158910be044842f03a64c7c0ab4537817e18ec11244b9a662022224bc497197510be532842f0112137c56f86a50972180c7a589e7017a2404314897b0ccd10be2178a928973137c3498ade88bb1a04a77429981421834985428b9a22055a0b1c0bd01a5022650c808902c61e3c145831b27a5058e1458089293a2994145885902ae156c54a84b90112058ca708a2e82c70c24194834f105222cc52a86b70ec614dc30d828b011202f4a01905f110e0fe44458a73079a0e3c472848b0532058c9db845d0f85156e0ab84b9045e28bc05d8d9d152a14de1948309069e20a44599315151112e6044877d153112d6300877d096a14dc3aa82e50c561dcc2bb8662884b137c25c42cb81664e5214dc4f7165e243a145c28b191a1094044828b02a20a6c1658a430a7f11ec54c42cb8f2e137c9b385ef062e1d64086926d0c560b2c2d1866a88f751444f3442585362952145ca19148629940ab829b011210943c788cd05164f4c1748a5504922a2454c87690c3608bc8b98a2e884b295421280bb08f512e630084b888f70d149f98249064604e454a847b0a7e3adc35b88291512205494694948a7f554c54c429b81120a6c29f8797062e137c9b387590aa61a4c1dd94008a7f022414d8a190a7e08b4517453f8f2e0c5ca998a008537022414d94e102ad0a6e5328a19053608e41178b36863f0cd489888b325a253cc05280f3044a50641ff429b85362544044429b8112059c14d831f14c914f605e853c863f2a54194941d02ae0d3c41488b3262a109418f8baa884b08bc51741678f1e059a14dc08915321df425a829b02ae34f436c852d0532109229dd11f191d02260448a92893b02fc27b853a890b138426840898112054424e442d89061212044c089143107b600083170e7e10b412682b3171a072c0ed81ec8113279c24e8c8d0112156c29f45b3a8621fac45e911f26ca2faa2adca95223e2952044c49d0112093415995af0a7e4dc412c41ed83da058ca08453f8a7e2a62044c49d0a7e022454c93712995022624e8089054f1e4c56240898112127429f8a991122156a044c49d0a7e2a642ad8a43061a2b14277833702620c5c1ad808917b6187459093fd048e03cc1534089861a13bc098873f0bca00040448303048e2c84517455b866a1cf419b81310ab618749b293fd116e03cc07c8c0f2b0a2b14123835b054d0dce05a80b906e600722adcbe1293e2faa2a6c0f927f914fe29f9481093b1274532453f893a4544532453b878e3e44266841b0c75133e1a282d5099d13462688539817a13fc96a83b72461030e05d8d9d09fe36dc1e383fb0212040c918890f249e030c1b489208a470d0405e84ff0a7a0f1c1fd8109020648c448783b72615142e18d80bd0fa1134618d8d75163d132e1e384ca899f13fc09983c7017a14f426688e32385132e59783e589ee3e4491883b7072212e208bc4f909c21cfc1e392d524622cbc08b8391121e0f9494081f70fca106c7288b66898b13f405f94e88973243c98544b18c0e271224eca19047a2a4a1ffc33f07fd121635a9295289911ee54c93f313cd11d605c801c88db1dec2364471808210e2236c3470d9612c49b787750c72131222ac1d3068e0c742ed80cd016e1fdc61c89b10e3e25b2217c237145d108e3f2885484ff08fc11b8b3683ab075499e420584fe1d44102440589da040435d829305a621ba200c4030b1619621fbc61d25a50fbe4ba83fa87bf135c21e40f58f2e03d21c5c24d05010dd639f86a723350af68a580d125e9060e366894a82bf0a8c9a4412b8d9e0aec09592328027065c125831b027a1bbc0af818309ca0af415b824b032e04f40098a8314c20c8c1ba8a15171e08f41178b5115024fcc5d7437587164ea4540823714550af661182b784960dd40cb424b830657ac125801302be2a1406488690f82004c6f18a608497092c0cb813d04a30cf4105424b8026003c1288a7d02be57ac06488690f82217440a8a83049629820afc01302be2942128c1512bd6003c009815f057a30ac63e8489241609420cbc15f027a004c0078197056e0f7c3bd81511a7a1abc53e8a3f14a2298407d924d273a453a1efc197027a0adc280815f0026003c1ef8a7d147e29441248a610646493441483ef15050ade15b819687af0f5c252920a87df20548854197abd60fbc0af80130306032443487c102a229840cb8de314a10fbe0af8013001e57ac53e82bd88fa278c9058a508537149c14d415f82be04f415e850100260f7c53083ef150208f411b8a152aaa28aa1f7c77d096a3c9469e852d0c5617ec3aa43df8fda04f215ec15f0a060af40ab8375a90204f215ec15f056f04f4009800f14fa278c51f900714c20adc2678928856f28fc8038a610f0201fc8b58a2a853718ac3504255a91604f20afc13d0e82004c00795eb02be29f4064885d10be44c489a8a8514c2) (ReplayFast.packedGroup 6 0x4c0508605151e2a44546932504822d4c42e40d9806606340078523029a09544f2948b08fe0c4c50b88e9151e2a4406c8a8d05821e74479811514a603dc7f240d989120362291c033029a06340078523151614e44f2801308fe14ec54881611a4914ee23f833104a22a341e384fd0912476c136920b014a03cc52983fb29321dac644453990fa004a291c033001e142e5458231142d0bd65528a2105ea29ea282c6290a01036618880d888bb11744f445018cd219ac2cf81c4801f0c0400744d18e821d4a0b0c48706ca29c206cc1cd0e760cc427481310a1209b49c88d512566161442e86b30d62187c2f48031104203640b044cb85e20b9497e449789a627b223fc4d3151d11764eb858713d90fde2f1831107ed0c060d883010ea5045e27b873f09c2045c265445589ee4da2212cc8d14690da6327865525a50a662698587080e4bfa12acd1104a900ce511814d0066063415b802304a2276414c8369056d0a6651a84d309d2142414c885d05820cdc12693fb146d107619e8d52806705340c6803314660adc688948b13b2107451a8a37066e0934159886b04810a664ec8a3524922892019c14d00660632042d29327da476a019ca330a06276401980850f46322420e4085856e138414c873f091253c42ee85f5083a0cdc12682b304b200044c380851e3611bc5188a3714524fec203951c883b289488f8a3680670adc4ec84890e821074269920b144a00cc3a98a2c8067090443087df10be44d4269922505a21d3434080331eb11076a408a3487cb101c2c590f487af03e424483d6873f4e3c0a1418d984605360a6818d02a2289a011c4e10045085610a8012831b05440c6814d1475063625c818c867703ec35d844c82ff05fcaf8431b86ca31c20c6c14d02a20632135c6b514b1063609e850304d604f4536833314d6134c18d8a6906ce0634533431b89a604f4536831b14ce540445e884506760324531433b94da139c19d8505090e0d9452f433b94ce101c24b8a5e86370d9c09e42a78666540498a8a9a84d7138418d8133017a13fc15384d0836333341b2800682c70cec4cb414d82c6053451141978c36093a0b1c14d032e0b741358163029a04f419281b1069a1bc428187ab1a06291414fc23d141909ae135814d042a065a135c14d027a0c9409981b11496139c05e84ff25aa0a9c30d8305242106c60d8829e82c705340b18196842b140405e94bc82c70b7409e814d042a291c52581631482043c51c8d5d04d508561928215053f02f427f92d51492292c520861b09a624ea10ac325036313ec05e88b525aa29245258a3d0c36134c24392b282c7138439f84fb017a0f1c9188b2f072210941f2414d829a058c00982dd042a1bc41a685030361085616e845483630c6c22e4163802605345198163145a139423e839f036228c42858a3501560854512885f053e44d42c38a0a873f058c516847d09ca28dc0878a2504d60ca41cf8c571469058e20e946f144a11fc1a48b6116d228d451884d3047a10dc505868102c511fe20e84fb069a04cc51b847f1462140c1b28491082a28a40038297090e101ca7887a921fd11fe2738a2506460e7c51a8c5706d3121c1b28a2884d70d0405e84ff2462148c29e92d50afa09ac08196610c8a243c2eb933d06d222a223dd62f01da038c8d44367826602f427f9493049714941b8862882c713ec05e9231071e17e423d414d8496004c16e813d02c611fc0a6816306360d9a0b1c13d02c6207c29c919682c71bc41a685030f4e14ec0a680a10c0a4e2ca0b866d0aea4ad40b1453b845e288472d8a1e8497092c25cc2dd002511ee05080bd2592272a125c47b04951216a808a571b862a2a23fc34d0a06121223dc47b069a140c242801288f70c6c009836789c2528409980bd09fe19da153c4e10cee5282125c367049604cc05e84ff25aa0a9c91843678026207c05e83252926186c1178a1f143a288426992b3090e11f45098367142d1176354885929421eaa22aca351cb628da217c4d3149110060878c4487c71b24a89439f8f1e138493e40ab89ca0c8c18584d30155083609880f712f204ec108820d26a105967e0816485b7092419595851eb50a4614893fa857b1a1437f88971132213489a8b82854f15f4149d1970a4a17e213fcef12bae0e7c770418980820dda06dc065022501de03b807300390226044887d01b503d685d8fa302463b6a06dc08901b611fc06d815101e9046604e927881eb022407a96290232022407a831d0e7e05dc13f869d058635e49dd9649194e062213fc0f510b2022407a9629011203d406d8133063a1eac9c2850129e20a4c0f992ef04fe0af2149c6a902ee0c748a582f7050203bc07680c5240a4a44069427fa8b61b1206dc0f501121cfc0ab80db03a6052419c83e281b703d442c808902ae036c07a827f0f261e5c3c08293054e2b4a149c2db0526324c5f7823516ed0b6e5df8c3b046a2d2a153cab3046a2c42149c5b30a7509fe15f888301a24ca20c4c18910b1091e2bd801e8313220c0a580712651036e04480f5049a055c1598337063a1aa406d94f08233046413f8be904662dd208ccbcb18c608d45ad40f5811210bc08c80f502a20a9c217808902320c7416d840117fe304c56e911f182a1e040c48c0f0d760a4c12387ed09822442200c2db080214fc52a44018972))))) (q (q (q (ReplayFast.packedGroup 6 0x50410e936287af16ac336415d89be057421e43cb970244fc9b6433b950e21f45524299813211d201dc30b09a613a414c8953007502de241833a80cf02dc03343b78a56108a1dac53118d1052626e8148830f1aac0c341d58172115206cc25b01b1026604c81d4812f0c94ab84093812e000c049439f9e8200121b4c9d9045a275218dc31b03d23c9a18dccb720a50bd6186816b26950a66269836885070924a52916c84db221c1db91c284d712ec26388dc84b3287475b8a2084a34fe40a64241884a289a105c325065228da0d9c1b314b5078e40f8d8083672a3c6e18aa482bf1b041354149826a10640ee41278bba000414b40b38f064dca045c421052d013e2698aa08017140c12d80d9024e002c00981570632074c19c814901420bf467e4023860211fa005c00b04b6254406c400b8026049c2818157009e096c06c81270016022c01180b313d22a7454f84d30a3a2a2a059c04f04b60364005808b153e049c0058023009e27a419a8a9d09a602cc243836514e902ce905826d11b6295a027c25b01b2002c027808b8672082a027c023009e022c0598a21143e134c28e8a168167022c01180b3154a134c2c388af108a032454840b38116013c01180b311ee24bc89a86af0b0e48e407c8a8e81670cd412d80d9067202cc26985870622489445394c914a502ce059847f021e296a059c335244a2a3a045c04f0116288412d80d900160b0418980b300460d9450f84d3141e1584509408b809e008c04584e906ca0bd2045c00b04b603641608313011602ce12680b326e2057a045c00b00460d94248808b0b0e2314453408b811658ec52d8487080e0e7a045c299090e29e2027c023024e013c4eb8497011627b2027c04f049a002c160831304b6036436a81e30166057e35193b281671b5412682c1062658442489194809f049c0118497001e013c0458ac3157a043c566408b8b0e22bc42280c913c9013e1eb8b0c8047004c0058023024e308a005c013009e049c12d80d90a06055c12083650b8e002cae78e3d0909002e12d80d9009e140c093815704820d942e3808b041202cc08a84a1200644540af8f03019e034471e800b1e8a43fc32b8cc882bf06cc55783a921fd02ce12d80d906ca001c16a409b8352337a045c33f06260acc1ae404f8a060944093825b01b2055c234809b009e0c6c059404f849a0d6c19c83130116078c0278cd102fe057c0f6c0b70fed022e12683390626022cb1c892f0ed61b6436f94d5121e012400e858d15c902ce281825b01b2049c0ab8469013609341ad833906261e8c58794f10d5224ac12c85dd264e0a0c0f1804f028e39640e382250d5e2504079846f0c36023405993ff076a12945488a21089a365442782d1100a07b21dac50904da217c168880503da2882059cb0f13ca02cc252844d13d627bc42888b910ad02ce284885d11661d844f7409b849a0d6c19c831301160ed467888e1093a18e41fe89d28117076405983cb0136022a234c12704b6036428181570626123c26287a30dd224acaf48536853313a49058a5b14ae0a6452743b584a21e8ca7886a90bba00041da825929ee09f418180ed03b2007405b807108d208921dad4f10bba000417b92df016602dc1da44cfa47a533a247c25b01b21314247449d8c7e1b74a68448f8a06094412d80d90f461384247849d017e04d422a84b1921e0122247c5270a5212c2242c8eb20b911a645a8550830f03bc0c395cc80cf01c403341278026096c06c813309fe14941b8846882170e74872410581760d14a4a810b020a0d84487812688d318ec1274435abd2007a200c5a90b6a007a1fed4f70b1a25f2128c7410e7e1e8a120c31308d1063606184ce824f076491a41018202400206cc0d908fa0634019814d024e09441fe82411bcd0ff623e80f9066201fc2528d950d5e134c00981270046223c52d810f154909460c6814d0066036409382512786004c011847d125e125c357887913dd09460c6814d0066036412889dd021e27ba1ebcaeb021e2c72128c251024d07763a084fd07f9049e23e8313024e0cc407c807f094a134c6ca86af03ba0934159824129624c9c35486970eb62a94a4f8aa083bb11f409380f900fe134c009843f0a0604540ee8d11086a0f5c2008c9a87af0f5c4e044358f16400c1b284a083bb01fc26981dd10b21e041988d6d0fd622f421f848514ba0f5c55141dd94b60f5c5504127824e004c0ee8d111266125c24789ee824f004c0ee8d112916125c064885d1166049c4f741dd8026140c291843503ba246429c41dd886a148c009843f0a06077429cc7a31911077639f94f10d5217742fa8f591ba6487c00a81dd0002261a21ac523002611f421f8503022a1ba429d853f0a721e8c21a84d31a4a2bb407d86bb201d14e600989190a7114fe574810f163514ee573810f162d14e629c810f13b914e61188acc8a47148c26980c90a72217ca40913508ba24bc00986df0db217e48cb453993d6134c06488610f7a1f7c42f913510ba213440a847d09ca277419580fb0d76442c9e2812d08a21c0c169802710f61d3a291d48113d910d621f811515d603ec118823515962adc05082bf02ee452c6528fdd086a5752265c63107f107262de81c88483039c19884e501f21c3a06cc00f029a063429180d9291609544f282410f3a468c26580128483) (q (ReplayFast.packedGroup 6 0xb444f64023804201fc08b809709ce004c02780c305763eec42e80230a11030e04b811700fe013c09c801306020a6a027c02109ce039402782bb1f762174284850d09a62a7407c864f27f9013e28e949f009d01fe08b8097004201fc62584ab092e032203fc0c3022e025c23f807f14c5030e0098117012e008409e80c302fa125c10e413da00e2dac28e4117822e05340b08151027a004a0b0c14d0026045c68880210256025c0b0830115150586010937102c2004a086c10d15ed05861808a17047627fa0a6c11702a2004c04b8117191a34440a689eb13d20584203836513c1058635a850d10ba218445987bd10ae1934ad5414daa4203e4a4f93fd0c9e2a6a09ec30113c9045e00980210186308a042c335010a004a064c07f13bd025e009817d012e2a940ea830f09a605f400980e501922a7c42f91350e9e161c2ee91971441025e0be801300421cfc08b817d012e29b464680131a220c5c4958021087e02fc0be8a9f1546004c0108503171a0d9453d84a10b7e0f9204bc17d0042004c39f8097022f0b54548409782fa00840099007012d03660c689ee812f030c4f7407f860e085a019c1d3067e26c41dd955e804300cc0a8817d027a00840198133036228b40be8197144d0086010817d027a0d9c01940218066054401984ff02fa04f403f8333029a04e405e824f2462186c2be82270c8a22f445f8745108a1f04aa98a67056e0d9423e802114bd01fe019815102fa04f4019813300fe06c4548407f82fa082c536403380662764019809700fe004c18080d901ca279206cc4d313d2279423e8d24812f140c91d8013006627b443e89df13ae095411889e880ff00cc0be89ee806701fc04b803309a60362019c07f012e00cc0098301145a401ca4f8241146503660098301066a4894516409780fe05f451b407f80fe045c06c825d09a61474009830114820c3c00984d30a3a0cc4107828b14c6058404b428b8026134c28e879d06ca29c424383f484bb045c03f80d909a6004c12e8a45273e0d942038a3c84bb134c28e8013061e0c04545861d07ee4b4c3bb8a1680ff045c269807f002605f40eac3011521045e009811701ca0a9c00985030515045e08b801303aa0974153c301151d097639f80130ea6004c43e850a83ab03649a380f90fd64ff445e861d054e291454e8c8d200e299a08bc01302fa2a9408b80e503aa2a4208bc17d154a004c54f81171546553c1188a20822f05f454f8aa501b2292c00983d10676288412e8a910362045c09a837284bb122419884e9026201fc9a380f92982129c25287e70fd244c46ca80eb2b0a1f7c42887bd10ba1ae412e812d08964d849e6850c84ab09544f642d189a6139c16b417d897205f215bca632ad2277a0becc2302fa1314009429b841e2a3a0c8c1d3062a458c17e8bdc82fb05f43f9801282fb0adc06c817d029a00cc21789db00fe1344520417d82fa06440a882290f0e279427484fd27d23e9443f8a52832305440c8817d056e1344107ca8d130a27920c8c17d151e134415b417d82a20a6c26980c929160a6c26982d1041e1e1c23e885f226a161c0c889d91416482c0be8a248323217c89a885d102a1e1ca45807f08ba19f40be89d513ba03ec0c842d1946201fc4f4420f841e0a6e15b8a3502a211f427289ed066201fc07c8d6d094a1fa427e814910a20dcc22583792461083e269820f0845057e0af89b2850704cc26e8d2112aa105424889c70d3e170a12cc131050509461f584cc83ab138439f952f078e075414d4215817e1cca0afc15f15461aec52e420b80260b740cbc14d060e065c272801304162e0441788451ace101c127861b24220d9453d4197897203940a684e500262a7c0a8824f14ce186c5db412b8142183418e915481cb0944072812b08fa13940cb84d30a12217c89a821500160964912807f05a200cc3a786330bba19a43c58a3a84b3522c56d425181ca04ac23e84e504a2065e10a819701ca002c524421581ca08540058a4b01ca04ac269800b0a3a276a128c4d30a122174898800b2cd2276a10ac0e50256002c00982151aba292210ac00b029f276c525949f148d04ae009825101cb0964072830f09a6096c23e801309ca083c284885d10be44c489a874f0bba053c192878b0cd218cc211812b291a0ff410a91cb06d2275a211c9eb00fe28ca192cc23029f054412c8013029e0dc4299414f81ca134c23e84e50a1221a43e0820f04b229a45c08325029e28ca12cc0e5061e134c23e84e50a12217c89a874d0d021d3c2ee88610fbe2174898820f0846087412c879d239219b4334948d0b5610944f78a7b141203e4b1644258c3611f4272850910ba22cc087851d0ec235a44ee86af13b22bdc1dd425993d65244551421d84b211f4272850910d21f0428e955313bd08565128a0f045a27da072c0e5032e08544f69007291629aa10ac21501c9065e25a801281cb03940098197084a09543ce8aa5021e296c0a888f313da0b9c07c923927fa1abc30d95110a01065e07284e500260c1c803821d154a27b40cb9210884b3574535425994da401c4f740e584b209545508aa5293e039212cc25914d62a8475b8aa484b3004c211887d04b20c342128a6d279627ba212c425293e401c534442593be3adc4f5442386ce004a12cc25914210ff6302948d02c908766ae80128283) (ReplayFast.packedGroup 6 0xc5e07c8a62861b15644b9410d821a007a113ca6715362a2c37881d5861a0c5c00581d51f9a089a18bc30d062e295c54d840513d10c5e1868a9b13d2120c193966922621fac41488bd262a2a7c18b871b15390c5e26b834309ea1d0407c8327131e1dfc1a889770eea54ec17486af1b2a078c20884cd07d634fa186c153022d0c1635a82fb86524cb2169c829082a1234705419782a605d20a4c00913ae054c0cb412b89260362004c19700120554508400980120c3417d4009943a0524510812b141a447c5078009143608dc18b8a0a801328740a48a21293e285c0cb848d0011052650e819705a6285c1918a1b0f120522169c327032e59a49e587e905a60c14a7f88192216262c5074323832e1d04192877f143e1c6c415913524a21d4c50a42fb832e0bec50b832314421e141924323864604ac50642fb85f6401c510832314190c961438196825713bc1838327032e401c5c0886f142e20a407988b302550c8e1868a1b09de065c81394ff046e006c5058a0f062f23ec11f89f082930524004430d8012065c3cd814880130c34508819709ae0c5c50e894d142e03e4b3487e910320c8c813800908562834357914f141d0c8ea7f93ca862f0c345088327032e0c5ca7f93cb069e285c41484f1082a382c3808a20862f0c3450881970f2a21645068d4b050e288475b8a168293065c1868a11064e11dc143849b0932285c50e8a1309da03e4b3487e70fd21fac42187df10a222f409693151442269c0a490350c62283c50a86af0cd2214c22885dd095a12941ce83d4861b05540cb42fb832e13d43c29353141e13b4b34913110521c6c50f9027141a258c357809703c50b8e3ca8722847708ec08b42dd9fc23e8408e8ed885b73a947ee81231f150b5e50a85e315090b563c68ac10bc62c1213cc4611601030650d80c11501016e17d805b04f105260a4837312c90b460cb8139045e063215bc54f0aaa19b2153c34913010a7e09c8237022d0a6e93480d285172ec4657864f0cae446a141c5c123b251c20d1c2e728a902261d08029034603542a482450b3a1f1c3e29181106205cc73582db2095002e005808884df002c562425d801649ea12ac00b1879093e00586268483002c20442278016324210ec00b152d085e005840e842b002c52a420f80162a22105c00b13cd07560058b10832f002c50c418d801629920bec00b153105d60058a7282c3002c477415d801629fa0a7c00b148505360058a948287002c500413d8016103209cc00b145d045e0058a928187002c0618a4d02aa2952061c0c314ba04e408b40c38016030c52d841514aa123409e813913b904f6005832914aa13c470582371052229c512823f047a2e0492889f7141e28e45288177063202844dd41398016054c52a412b9082371a061c00b14aa05540a980c3149a045e4ee81170256289206cc4ef0f3d030e0058a5d14aa05540a989dd01b2030c5298a39293e409c52c40d980162954278815302aa29344e88a5d027a036409c413d801629540a98155149a274452e84950273002c52c8a5502a62774a4f8a5302aa293439f8139144a02fc24682d5082a2314404882917024ee451c83050d52057209cc00b14aa527c529823714ae1e54143412b825608bc507412b822e289409c834d02ae04ac52d9317046e295a095c30b09ea4f2c9dc8a531056123426b913509a21464528878924a2295a08bd33102720d340ab856714ae08f450740338bba17fc0008032821f00541e78956820b1b74a0a40e58a961f2a06cc4db0f221462064c7430e8a007a055c785096d003e26d800e812f0d1c7b0408585ca3ef203fcb6303ce07a4790404f87d2114a01dc2570039008e8bd88288043008472090c480431a044338e41218d004e27984cc801f1e44283400b8016008c010800f009e004a007c023148a00ec51d800f02a2276a007c023001e10bc0be8a4b002614741808a408077008c0078a4902fa292c0098021007608f44ed823f141a02fc12784ff068a27d405081d30c8248c40ba846f01a652140828394801f008c0098021001e2914027c0e5042a2902007c023009e28ec0a88023009e28ec03f800f148101fe011817d1496043c0a795471471013e0118021002604ac14f40238046121c23e8013009e0c04538404f86ca004a011c08509ce01fc01180130042025c06c80ab065e05444f68497009e0c3c2c285092566177442f861b019244d49ab845c81b3008c03f8085012e139c00980d9065e043c1808a8f18ae298a06cc4e714b629341948c56815705444ee4097812e043c007801309c2008439f818d13c9025e00984e10e7e00840c689dc810b01fc0be89ef0b3602140be8aa50046297403f89ef002602ac19183cb15220a0c551408580fe004c270873f004205f406c407f8046004c03f8097010a134c52d810f054d0216905851d010a294a04bc07f0046312c64684e902fa045c0078096822f46dca4f8a588187030c529826f14c5030e8db90071499025e52989b312c501fe011807f02fa29749248aa480ff0084009812b09d204c40be8a5d144209249058143065a03dc18684a70fd60b8c43781cb14da0ce43d74023812e045c03f802302a2030c15d84e7002600844f68497061e161428485dd10be44d43a6868101921174072879d2af62792064c0a122c5030e0a8804f93d6))) (q (ReplayFast.packedGroup 6 0x4847f54255a3e2074c0af8f1f000a399c80e41d39d9a193c762415f8b3a00a495d407780b60e5c2e082cf0abe2e741548ea3043609541a6837f1072208c10b838b02be0684839402186260c74005887d061a12dc3a88499104e055404c81ed00f201dc1d980cf077e034420c83f9087a03b4167950f03fa074c712906d00422812189c31d001621f418689730d520c4c03c80d11f820802189c00b09e60c7443e830d12e60c7c24c86a900b60c4c05c87f7019a0dd410085a91f810c7e3498559070e007c1ba838918490c4e02d83f90e1615d41ba430da39a0c341bb41e1801a00440f042d391fa1f2a0f4ced11fb204747cd41e783d23c8c0f38f3a83d307940f4903a82cf56f41998167214101b6036800880b70f0c02d8008849f0a5c8e6423982a602eca708116832f1144254844e82eb0d541ac830282cf0ea41ce90a481671e44130409789664a8204ac74707aa1e3c26d8b4880473d347ec8fdf049e3f6a004c19713c20b4c53c8175012e29dc0118a7b09ea025452f816714ea4c5c00480b3045e28a20b3c2d314f205d404a8a5f012e29dc11e8237142611b45144023832e27841698a7902ea025c53b9027147a0cd41a38a5f0626293c0b38a75046e08f45c08a290046284a0b3c19713c20b4c53c8175012e29dc8139317001208e40b389fa86270b4c53c8175012e29dc8138a3d068e297c18381972266278204bc17506b605d4189809714f6447c527831f14ea08dc11e8a292ac2284a18fc4ef05a629e40ba931702920c2411793b914520c7c414409782ea0d6c1698a7902ea025452f877f0de20c9c1a48a3d060e2e04803882914e220547aa8a4f0592092407b88f51bee1abc10c809714510d261698a79075a05d215ec4ed01f2120c15e434782aa05d2169c17505a60c4e0aa8a5e85a70b4c1a4430589d60c12169c17502a62784278831314f61d1c8a282d327710c4e0ba8313149e0d247aa81530f12278453a871b105644d49288346869305d45388fcd06b50c4e1a48175062629d43c4819713c23f341438a70869305d453d834906b7054c4f043498e8e451489943138e8e45140cb89e1062644cc53d4347860229ba189c23d046e284c9988a2885ff195c89040918652024217cd3f706ed0bde1f3836085d313bc4cf42cba16e195c864427fa916045a137c14f042a082c723814c84774c4c0424221a91605f20edc78704dd07661eb850483231e54677418f8d525732085c32d026200c40e5951e80b709fc1a3810b06923b8a019c15512a2002c019805b028608ec0a440d78c9e430a02dc0d7025e016a06bc2b9067206441ae405b8572002c06b805b0066063c3d1870d1c1e07020c7c2b90672035c16582f7244207640ed8359001600cc0a8805b2a82088411280cf038e06fc2a385af0db648f40c742218af608840e08949031e274c96c42cb801634fc11180cf038e0886386865f0f450646174891a8067035c19c831503a635048ad80cd0af6458c61c819100661f2a0f6c4db0015035e0aa895101ae088415c8143067e08ec0a88149041607b4897817c83db074c18a833f03da24e44d894491a7e1c7c0668c3884430d6c06b401389b20f1c00941ed867e4c6a06bc33f08b61eba02dc92f00b60554005815119120acc126831305f20cfca3380dd03da0b2c3b582ff01ae396491e88ab04f608842eb83bb0f4615741dc43bb8ed61e7432f86e5038e14ac0c542ff8ed6002c12686d50db61e8c1dd855d17410b2e12682b302a2016c16581ed8af61b8ca6a921e80b70544159831305f20cfc497805b0af60894067857707e9016e189824d125e0acc13e86752962016c19f8ae505fe07b411043f5849a1b8ca3381c7099d0b2e12682b329aa0c4c1fa824d056653540a8833f0596487c1fbc0ef13a50fd6126833f00b62f4c13e94b1277a1a5c57243e59e623c740908e8087830d9c1bb438f8ada4aba1b3c041226d0d8626b903885a33ab408f8e9e84ab40a47df81211d65086e8518fd902423b420e2c1c50ad615b483341c5a14e15cc83740c78bfa2e7c0e2409f8016087404f80bb022e0d9c0ae409f813e053c1e88151031a02f40638d9d095e095426a830b09f605f410a8249086e2e0417080910d0a20a42ee8149029a507c04c84910fc604e43cc821b06a6542a063c0bb022d027e04f80bb095e045a04fc0bb022e02f4168809902a2002ca0f80c702ee1dbc3d38139033a027c6858d9102320d8204fc17725ea027c0688c5106c1031e05e82d1283e36740a883e528de0f042cf838f0da2031a1e0c099063202f448083c1030a07fc08c82f106c10f9600587a702720f94166888485a302ec08b82d112a204e2168c15104120b421f2c7a7059a41d2048c30901220d3a14fc68109aa10da149c23d029102ee32383e501760a7a099c2b50dd902ee1ea83e507ea04cc05d815d24a222c43e08de30bb60852099c6990c8213fc099829287eb052411e83e582a206321eac00b04390f3e2ee922c840b081442c43cb93c659a453e438b93f208dc4f94205840a0b34354833a86d30a0c2e34351a00a3c1c08e8fb8869b3f6c4e48ed286930d1c1cd8efc868f09fc08583a507323b92085c3a9074e042a13fc27f2bae0eac1d090d8868b0b3c19dc31907150a06140824d05990cce1ce93e0865f48f4929432581c6044a191c4ef17d9) (q (ReplayFast.packedGroup 6 0x3cc08c814f061e0c0420f8833114e44c445981410369046618a837d0f1605f4011814d293e083c15c824d29321b8c36d817f12010256105817d004605340198139066e0254644824d0566527c9fd820f114e04fc08c841f132a465a09fc2b3049a0c5434088c31eb209eca7b80ed030a0a64343411981321d242ee811913a6374a04ac14309de0cc40a781650d0a107c2168833041e229c456913111661ef46e393630d5e186c9c184c9127204fc0f982790e09008e3ce89ad0292025447982bb02a200cc1058139045a050c2dc81b1291a253c10782e70c2e03e42ab959f03064d0c915931d019e008a173c5fd07c614120d8c8f305ce0cdc36a82a8826705341be878b02fa527c10784ef27fa53cc30d87e70fd64e0c89a88bd12721d943578099001606c409983f7293106c610e814d029e20cc0d8841e8443053410a911f04410e1e1c3815d02a2082c110949f07130c041074387806604e4005821d02a2082ca45817d10b6242c453438381760e0610a80f704150dfe09a957485ff195417f42fd89e6028417e89ae85cb0b9496d437d862a54ca1bdc56b0c9e085a1aec2b72cb50d6ea3187e086b30704224820085e33a247398727062509a60018592810347bc16a403981ba00e4496801d010209a417887b0842f085c15840d58ae603521aac4f123110d2e04b8d46842f47ac10b43218ade0ac2120d1eb04810bc614e826885df0104056427d9dae3b4c0fc84331da9065e241819682c709e4096411b8f3a058c3b791a305820bbc9f7811b0be609f42db832084fb1e748d1831505e209f2190c7370e6a091c335427da5fa347208dc79d24ae02148e4811a82c711dc3ce83152346055419082ef0582058c351849104fa039c10590d1041d0d26249819086230c440a443478a5a10d2199d1ef056106660cc831f8ffe20f4158431d80ee07c487a43138a9e3f1a123c675048d0c3601b82f883cf0e7c18d820903cd0bce18c820284770bc4172823a80df0e5c03742db872e165a120c3970481085e1cb821685ab0e5c1c042b1872e0dfa14ac39706f50a461cb837c8013163c004427989160022035c06b001109b61d3800884d7120400442598746002212ac3a1001108a61ce8008841b0e6c004420987320022102c3ab001107f61d4800883f30e9400441f38b2200220f8c58b001107b61968258818f13dc0634183858a060a065c0c901950146028838e81cb196c07241d58a6a0eda082c4f90209074e0f6964e8393409c00541c580820ddc2148b4c836b04c414841a3865608320c7c0c9258106260648678830701e40e441798a9e06220b3c1670d220bcc0c184950d9a1d0425e836082cf027c0b3416f819e237a0b3c22902ad057e2bb8ab482b70b5413c4107827208cc0c640ffa6220b22077c1072c5d037e7ef90b902423b5a06bc46308ce0a5a027c04f0729035602c838280eb01d4038801c8187018490240b397c607545e640af8296343a056c2db104a047c0908e98811b5894046811f02463aa204ec155001502367d68f8d02423a72033cfef0c9e3ffa001c003013a019c0bc8201001613cc0f6836d011a1d442188518811b000c0338179063a02740fe808d0016055441380750402182498b81bf05920bc40d1815306ce48f40e185a705610236077818e80cf000c020800b063a000c04e815500ce1bc4021820102a613cc0f68037011a0b3c05685190ea20db41b38009247a122c59540ad8a2e10c43ac408d80060274005815500ce1bc4021820480cf000c0218003001602740aa9317011a02b406980af059e0db400485c702ce0fc4033947916f102be0778204815b00dc001408d801613cc059407788060022033c06701ae42ba033c6570c9a42ca010cc6f004100ee57980f918b900862ba83f88007002c0aa887d262e0c74186882702a612646a58003044e299c4f48a9f06520362001c3130bba000439f800b09e621f430481ed262e0c7418684991a9612dc3a88077019a019c91483c5085207cc0fc808d0042054c41385f7072e077c3a3803b01e6170c06e825b02960114032805b07f20a0c200861b1a16067c0df866f076a4bbc10485db0d5e06d4190843f000602b41be88391046030c057824081873b140af8004815f030c14a88171036206442187eb11720f643b184a3239627ba056d0131d86242483d400381fe000c3ea87d9230248243ff81990a360352001c0ff015a066428d80af00061f1c8c0920901ab05bc345903c815f3bac75a8e8b2562056a056c0ff0ff61ffc904925500063bac75a85490d15000e07f806f01aa000c0568f5280cf10f4b28826b04d900ee18e800b10fa0c34189860909e601dc06680210932209c2ee800102aa026498b873f245200ec141805b07120f9c05782cf069a193c32b90c280770c74005887d061a0c4c450807703f2033401084b70ea212646a588270bee070c04c83b108020fe468585db00ce1ba401d407780420c4c18e800b10fa0c3430484b70ea212646a584f302a6209c2ee80010bee0e5c0aa8099262e07b439f8d3301a60a6420c84cd087a49a41f580ed0872037c02d88a100ee07c47e081b90696067c0e2821b050a47c411381d323d200941f2407780b60e5c0ef81fd05e201dc20090430dd20a14113819f04aa0c7c774864f1dc10c7e18f864f21ae04847f3431fa1d2) (ReplayFast.packedGroup 6 0xafe308800a85770bc400542b385fa002a156c35500150aae1ad800a854f0b8c005428f87be002a144c7e1001507860f0800a812f025c005428786ce002a140c2f9001506460c8800a84ff0f04005427ba3ee002a137c3610015004e009800a84c30984005412b8256002a134c913001502ae055800a801f003c0054265931a002a115c22b0015098e4a3800a84bb44b4005425392ce002a124c8ed00150906143800a847312dc0054235967e002a116c3d3001506ee0dd800a844718840054221a586002a10ecd4b0015086689b800a842b3a24005420f9b32002a105ce730015081e98b800a840713c400541ff8932002a0f6c4930015076e279800a83b31e5400541d58f12002a0e8c4f50015073e3cd800a839b1e8400541cb8f0a002a0dac519001506c628a800a8347144c005419789b2002a0c9c2690a5d063617f8d1922090616288800a830709b4889417f801613cc02f884b135d054e0a9800a82fb0b0c15f87a482ef145c0054175891a002a0b5d2a50015059624d800a82c7127c00541618016145c02d415d8e4a1c9c05641578a9e16fa0aac59510ea208c09e41519d7a069c80d414f856e57ca0a6c8a5001a2e62062cf0d221a08a487840b189f602c406283532911050e12082b0827f32d4156413b8a9e1722081c103027638841028cb8827709b40fc8cc08207040c65e413983ae0ee422d413380b20cca098c2f7249d012e0d3804b2436162208dc029035a01ba08cc5730825045e22c92c680470554011410b95e203dc60e410783fa041a084c04700dd041e7d9811d1ff5041614082ce820738740fe8e3881d744d4074c85b0291031e03b81f1063a145c88240bd817a3bfa060cfe91fde08a475540bd8452439a05dc79129d502de85a8edd045242a204fc0c10292179416b4099875e10cc17c8394812b0c240a44075a1ee436c9398ff28067135c005403186865172005c023031a002c10e830b00620854a158033105202ec04f80bd1166213408b820f1b8603ec0be942d054e132c0a686af06f2065a018c02302ae00c40a48099004608e41a080bd0a7a0424081814b01a601d40838142806300c4019c02302ad00c6011818d047208bc09c402380460854005821d006205241888033027208e41058095029e031c0a6911f02fa522c07b911f02fa03a445381170bc6000405b40e9865a44c409d80a526f902de88f817d0e82216c3a5874f02ba1a0425184a523961fa442880b7041e041427c81d523120f241b8801e818f00cc09c82390416008c10a8095029e03dc19c800b043a00c4188814923461e1c0be94c9289e4ff4453820f0c36216c05f8f9102b9025601981390472082c063951902fa13bc04a40c780460854124825b006604e411c820b0672002c10e80310622052439d814d04de083ca9b817d0556045c08588a7121902560118215049200cc09c823904160cb412e833900160874018831102921cec0b080f712c6472c08587e70fd21fac40787b5103222f40e581d1039e0a3c2b88223012a186c0a19363058a05f43c38167022a3f9204ac24902d60bd40c98263040e03ac07487b88067008c10a8033029e09240188149039a0cac005821d06221cec04a814d02a2097410595851fa222dc4539321121a09fc0be40958066053c005821d00620c440a4873b0046085404a81510415025612481cd065604c40f69585041e1f9c0b3943102f900ce0118151041600cc0a6809523461e743c3811702fa0e0c3414095867a05f4019814d02a2082c0188149039a002c10e831100460854a278289041e229c118946f10b6045c0ae879d018e0762019c6f102a2082c01881490046088404a403182a2008c10a8031029a082c88f817d00664cc409c403380460e04105821500620534005821d0e7600cc0a78249061e1a1410c880f114e4d2c419874b02d20f3c20f40338062008c1058221022e046415f80310416008c1108117029a085488f817d067a08d40a1811b00661fa208dc215029a045c11a814302ee082c88f817d2396138c99480d100f20d62019c14d07021f7c994806900f2058a018c3150046054410583810062046c4ac82c1022e04e4341841d02f900c601181510416002c10e873b042a053c124830f0062068c09c4031806205f49fa81da806308e41058339225d008e0058023006604e2011c151043a008c08b8031023308d40a1403182a208740118117041604fc0a7830f006205f430e93fd064603e41c4815c8063087409f814f061e0cdc15c813302920c54a9981510046045c105825d0f0e053434281650062229caa691d30eee0572018c331043a1cec89880311ada04620b2c13f0266052418a95330f0e053c0a6821d0d0a1d04187815104160cc4011811703960b7c0b280010e9605d445388ad04a644c44098d6d04ca083c0b48cf1060202640ff80e500ea4a6a0b2c5dd0bc2080c050815c82835874287413f8266052418a9533066e0544105821d00460ae41268f29027e1e1c0a686810662045c49786af0dc2083c07c934709061f9c3f48d95226a1ef425286fb0ca61d2209fc11702fa1e8c30e93fd0e0e239a099c151043a008c04a4119841e1b84aa140958462045a011c023029a02541c38148812b0464a4580948233082c019813906621cec011814d066e0df415c878b02fa527c277820f0266)))) (q (q (ReplayFast.packedGroup 6 0x1440cb81db078e024c06d854f0af2071481c89752cc20aec16e405180ea014406bce530a9e2412028c1db019601d4053805104de029c0a68033220213341368421222501468c180cb00ea0fa41f380d7029a44040d2826d222610c421990571f0a446c849911d1f6e014489d819481b7060c88040cb80ea3c142a780cb06ee003445280d782ea0042065ccc7014e004c210801080eb01d405ac011015b05dc786407583fa01b405a80ad230610cc019843108423ebc08e81fd040a0de40538e2721020014884807524d206542be8f790fde441c418821e815b029c05640b583fa081487b40ad9c4e024a005c05f006e002a049c421002501fe87681fd1dd9007607b8a528023007400880cf00fe085448f825c80ff00440688037003a460c1bb8b4f0a4e080415781e7029101ee0d090f680c700740088e1318de0bc200ec011003a0c047094055800653c4707401d8022007418082d6803b080c0088037082a33840a9807b000e00748c181c10a3e598c0088037040610541208ce100f6054c003801d2306070428f8d37169e0344100884b02620a2c3338149063609e454d401d84063384425803706e204ec04c89d322e9005e03f814880230044069803d00aa005c01981db036a001c46c828107220ddc087801d01ba255c1f387b3230603b45cc828b0cce105401181c300c60b3c1a680df03fa09f2031cd3728f2280a02ac05b04ba2e6200bc01101a600cc0ed81b50f6600f4011805523062e641bb81c30a4e1564b3083952cde005cb2892e7015a0fec16782c7046a099438883ff2439005e00880d300aa00f41bb8527072a59bc00b8b990206460c0e181db000e1ecc011922901e20f9c892828b0cce018c1358f67202e2ce2031c1c316de31741198be280ab0044069803303b606d40038153042a02841b880630afa036c0498b350e321c9c9d7870d037e383c056834d2bd2071400f85cb00aa09b46584055800239147248d231b7635c42a2821100a9024e00880d307ba0f440ed80070f66040c914808d01260684083813d1d1e3b1c77e884710623952049c1f904da0b42035c7a529e20b3a031c13508320f82008c01107d202fc05a81db019a018c02483f100d6008c01981b5000e1334137841912ea0dcc00e80ff0f3209ac1458667045e2f8a008c06b019a054c02d854f0172032c024837700220a1c01981bb1a4215dc088401180b6153c1bb8179002248f417e826d04123a6c08f8ea680d7035c049805b0a9e01ac65e80cd02a6032c1bb827f002200cc0dd816b1a42526c371811081af024c02d854f02a6035c1bb8179247a00cc110815d05ed035e04980cd0197016c2a782632042082c189865b041d024e0358cbf197a3bbc06683f100c63c04327809312ea3b1c05a82130536460c8c580c18832004a049c06b197e32f4060406b8126018c0a9806b03fa032c06b8975022638ec0198419039d035e066806300920fa406b854f120a09ba06bc3e9019a018c0248e3b04dd032e03580cd0126018c02480cb006610544d540cb80c625d41ca81070a4e076c0e2406b80da01ac066809300c601241f88e1f1e7a43e483e82d901964ab404640cba1ee387c06680630092032c12080d701fd032e019806302a60c940e740c187d209ba049c21b045241f4066821b04520a5c2f6800500b60c3415f8f3d009a153c0a985730b4e43f406090ad0126080c23580970e4e032a049d23d022a2e6414283d124ee1fec3e7809281fb06ec90f40c18182023407e843b0a9243ea14bc0cd2306408410d82292306387470f83db055a0c3c14b922908320bf2187c1a321fd0c360d3907c857f086c11480cd1e7a016c15f822921ee013483e82d921f20bd632f82fe857f198487f421b80b6435c17a80bd04361984875421ba1ae0bd405e80cd1e72016c2a7806d043640dc0f2830d057e083e2ba85cf0612007c0e881cb043a083c7a3430d85de0afe874864f23ca41e210dc06d21ae0bd405e805b019a054c8c190790436171c0dc90a2843737fc70083db055a010c86b805b057e0c24874864f23ca077c9ae95a503721a8c10d847b2b4d0c266998d0a85eb03342ee902123060bd217fc1db006606d217cc9eb05d22a82177c57502ad0a6e7428eb919923bf2117cbad045e317207bc0fb01ee2792121c2b706ed00860108156833b01a468481fd06a102ce1208023072a493c452821503260a2c112819d0165073e03187f724d1002e4a1800a82c3084c121404f80c6013a07fc0ff02c2152c33081a3260a184c001860e81ff2d3c07f82f9036205dc00381030f66109c14d40ff8aaa03fa0e6d0f51eea395483e40ff85f205dc17f81cd039e076413f80ff279e0e5402f966f20a903fe5a791831f0e47340e181e105de0d1407f42ffa39a09fc006819307290bf6455808c85f315e433092830a96473413f800d114905865a7816085ef05dc17c805b23062e6417b803d05e90be60bb80d1230600dc8e682f586360bd217bc6610326055a17ac20102910bc6067825c85cf054c19742e38aea098a16fc72d2cc5068632b8655222505460a881ad03423b2a09dc197026e454a065c0cb02ae130c65940cb8406055c09d8d30813305ac115857f0195002e04c800a818f031c00541318262002a05dc0bb0015097e12f800a85af0c3400542c58696002a160c3490015) (q (ReplayFast.packedGroup 6 0x1ce00880730132061406a80df124a039c1068cb9014e0012073c9251982029c75d40df813201cc008800902d2070a06ac09900e600440048185045209647118e210386029e00891830116029a060c0d520950266008800901320614210854f0b46032409380df239a19840a9923d2306196c2198431002201cc004819f0c8e34241148f111d7e3a1c76781611e1d02660088099017604c204cc0110012153c2d180c9030a0de4810858107ba041c0884073819e00440c28379246205dc0a74049854e008c02489de807f03b418c8035007d012609f804902a20ca4008813d060a0d3c5868829082a22cc0608739065234bc3b1404982a2056409f832906160d3c41687df105644d4182801113ca0904060804901a20264039838d28c6016a04cc41501da0d94077828f13c60a7c4ee4073921e052c07589e2809310540198011028a034c340806900e610f402480e706d6049404c4159827e05444ed868506160ca4008834f105644d40a241518022036c4f7413f849227aa060c0cf058207b40a8813f01810546124815313d607b40a9813d06520d3c4159135006610540a286810d0a0a1c1b2843d13b6278c076829901d5051609e874d09aa0d944f1413f828a27b209ec095040e0d7a09dcef91dde1104770413182ee19a2096c19f28f24684460411f82ee42da085c1590215046e1df80090021017e02f87f8822304d4258410f83a2072c130410583fe087207fc553048d03de2bc8156817715d417a854f019206140ff865f0066384c5cc835d08420034024825101a502e617a81ff0a9e054c91e83768157087439f83850156191462385d5017202ea055c1db017e0b94385837529dd015600180551c5202aa02ac00f000649646748055037d02ee3fb826e8157000c92c80d1002d018e0ed84cc801f018c00792590175018e00780ab02ca018c2db80f702a6056a07bc00f24b202ac205816500c603dc1df80fe820710547b140ff8e4e054c0b280630b7a38f493f89d481ef0fcc0b280630b7a44641df83b11c7a3c34878819b20c102ae0b280ab0472018a055c16500c616f405585b7001e1c340b2802301ee186c05f859901fe29b418b93fc81ff025459e93cb191608fc5b940f783c629ac1888a6114ce29b41918a2681e32a3c4f6854d1549003e0b280630aea003c07280ff02060db42d885bd020a1c3438c828f01e257a4076801f0baa075c07b814b020f02e413d40f1851e00cc078813504ae007c0d1939a820b0594031803302c5040e0b283b100c503fe0b280630aea003c07285b10b7a106420b801f03ae03dc0668363029503de10082f31f81037e0ff87b281bb028cb37919081b707540e8825281af130425f82a505460c0a063c4d5150d03161858aa081831f345c295510cbe025a05bc173230a0b6a050d0f3222208a4789407f882e19d4147407783261702036c07700fe01b41148f0680ef441487182591df501b6106807e801305940ff81850012008c0bb806d086210cc05b80a10b8e3d3c2ba8669271601da050c00903fe001c15981ff02ea05940048177016e008c0508007086610c40c28e3d020a0bac04580b5831a089a050c009016e10cc218806d02ee008c0c281650cda552c03bd2411c7a022c176810480db008c004818502ca07fc0508431086638f405b8105000e0bac2c0401d86e604d4060400982ee07fc004814f001205dc011818502ca07fc0198431084210cc8c1801d06ba0adc16782cd020a034c42c833b05d60bb426683eb295619a201dc05f018900260bb8153004605940ba81ff08ee01dc05a803b00da00240f88b5e80db07fc0b2807702ee171c882403b8b8e00ec6328b5d00da07cc77882e71fe102d601182270b8e054c01180b50b8e031c11f8a04816b0b2c1678859047e036a03bc16503fe05d406b80b500ee08fc0ba81650046089a03bc02302a6036c03b822681b730045b693cb156102d60b281ff0b8e008c23b80b516be2d5c0638b5c816b008c0b281ff0b8e05dc0a9817500da02d403b800918aa2bbc07c8f0705ce401205ac1ff00da0594011815302ea11dc62e8af30076319409681b703e61f7463380b522624cc49a38bcc81af05940bb802310b20b3c00e40b582ca07fc0bb801d00460b3c42c8615013e171c890401d82ee008c0ff816502ea00742e382cb044d00760ff843302ee054c0ba8243001a48f401b865d003a053405a40b7816e035c0b2802302ee0b2c0ba8226816f0dc40b281ff0b8a4adc171401d886605940ba81ff02a605dc15b8243247a00dc0f4820d04523b5c752813f016e111c00e40d782ee0614065c66d0cd61774000824a816f153c95b8cb5016d031663780b5a49e19aa056c05f1676493a014c02919f61fc408d40a782ee19b2028c0bd015a02f477980b51e1a3bfc028811f1d5e068c0d88ecb02a215cc02c837b1e12029c749831f0825029e0a98cc7014e01841f584cd01c6105408940bd816a01340138051017a03140378177034e4262062c0bd023a05dc867900900a2054c3e291d7009a4b5c19083f2817b048c08e804d004e01447fe8153211a15cc0d3806f0f8a20c48eb904b05aa0a1497540b59dce02d409190e6816b05dc8784051817a02d4114825521ee014406240bd80a202d486d826d017a03160bb80c480eb00f42c08b9880a3029c03a80cb01ae) (ReplayFast.packedGroup 6 0x1f483f80258ae600da010c565000e01e401081af005200142d280248043001c01391af000a372c2a18020805300ac2b28007035e06a4002855d0316077c7b2805300fa0ac441b87cf011d009e2b28007004e3df44408f6510e2016490c40278aca001c02991d1056220f443b8881210900967a4807d01363e62010c5650fde46048eb8873052a120ca1e40198012002c00e8ec500b215cc00382850542006409d8080803b002c0bb801380263bea005c02102ee0084014800b00d2002402d8727003a35bc6b58fef011a011c9718129000a20347fa80891fa50076010802900d2016c3938009009a001c00e8011000a11e4981806f0f8e1f148c091d7000e054c08a843f05aa008c28d917e802306e4008401d80d20a1414e82a10032007423c8025004e06e49718f191a9200e47e04019853a067c9818fc100864b8c00c8e3d051e131c071803904ce030c06940218052002c0348009001a016c04b8045050a011c150802108f24c0c00ec01d20fa09148434047850a01a404692e3000a11e40d6801d1fa50116034800d00b600a4005800900763fbc162808d25c6001423c8033035a09140da8ff703a21c54374403b82a6090408a401d809a0074003403983de416a014c069165a002c03480071fb637646ed8029006607fc1b6836506d6016c85685bb02463e7430c843b085200bc0d19229007246e48588d15013d00e6001957d03a500be11c80068053001c014800b1fb6376c6ec806903fe0db402d90ad02463e7485b865f03460fe49148087087100a60058fdb00d2001c014816500b642b40918f9d06da0d94007840b0376051c1fc402980d2002400381ff06ca0dac02d8ced00ee42cc85890690b9a192438e400b81e601a4005811f0699007690d904a8017001c0ff800b035a001407980690039002e0798069001611e4006801d80b64b8c046400b800e0024026806f0f8a0484005800d20f9004601182cc801b07fc003400ba3ae20c42b9800c8013001c0048ee100163f9c09081ff21ad002e0088fa700123b8400580cd1ee6011c6fe8dfb000e24b40ff836500b6428401c827320ee59bc00284792606012c001802921ba039486d4011801603347b9815300123b840038123023a009c86b90a11fce4b5c87090770ae2069c20991f90211002e00480d30016054c0048ee121ae048409190a11fce3e9c0309175054203f2005c17721c5002600981770016436400481a920ed002600590d90012437c2a090d70022438437b8563000e50f44388831019e3dcc72a90768013002c86c90d70022438437b8563000e01e400e8fc1000a06bc2a1943d10e646046e58008803b428412d800b21b2435c00890e10dee158c00391af04ee00147d381af0a8600bca1e91851279004600590d9000e004486f801d04b6428421d91af03d60e4c7d38005005e00ec326865321ba029c86d401d8022437c33a80070ab2004c38380790d5a148410e809d03b201ac85040118016436486b86f90a82001c83b81eb035250f443888311caa033c7b9400b877e001a004c0d11e6d001e0088009000e460c00e81c3002205dc0094007808a001c005801d002205dc009806c808b0614008400b80221084022819702ca05dc0e780b300ca002a022c01d002205dc065401d808a153c00880090b4603240ba8421030a0074330812702a62e6491e800a803b00440bb8045002219a405d854f030a004c00485a30192108400e80d307c248c40088171001501160088175008a2e640bb81e1001501160088165112602d201dc543016d00de158821125c9004e0098011019e0ecc144400d801a49da009c3bd0016001c009803b00ba212c01b4013801600ec02e80071096004c709403b80ba059422f803b019e02ca010c05b006606e49718d8f1f81003607d82d480170904006800700160114008816500e6008c067802100e1002e008817f001501160038e17008a00de1208011006e1084011818500e2093c3364045823606f4855400d802200342c1804f008a460c0e18008808b334c2c1804500d9013e2c18092808b001c0b28117135d0036008805f00ea3c1c00685790aee3b3c77680a1088e0a34004819f0181003603a8cd31e0e00440b2800702ae191c027808b1dda045c1208009114a25d40cf8015001a011474b8ecf015a0f9c787856d23a2397467b8e86815b153c01983ef01ce1332045c24100e5013e03a8f070022334c003804f0027153c009404f802201d47838cd3000e013a03ac011011610cc684404f832e05942bc8075022e013c96a408b815a08a4008800700be10cc2a780df0116385c009c16504c6004c17780e7882e18a2045c2290866037c08e8165022e03dc21980071aae022c03ac165022e03dc0cb865b00ea4c2a06fcb99001a090408e88a51f5502b600880938866067202fcff901be35f46bf80e700be3fb4104809280bf017c0738d7d1afe3364758826d0127024c801408b811619a202fc0e7032e0f446be8d7f200a07f410681f91d623fb4801843108e6017c056900d201e067c80585410de615a4325815481cf07fc10540df85fe08e406f8eb103fa08a48028fed0482053206fc23900163fb41068e13200903560b2801100f216f40e340b585de098a038c165000e1084004818502ee01b401b80711096093c05a40a78b9e03fa04cc31713bd))) (q (ReplayFast.packedGroup 6 0x5940138a45021e2a7c012820301522e02012c02314ce009c52283070049009e013802314ce059400a832702ce002a013c02314ce072454e830b004b00549e58a8a803f008c0a98167045a072c085811500bd001600381ed070a007c17f8cc3019e001416f8b84802700540098006803f001c1ab838503da3d5437089c319864b84295816e8033041400340178f4a090200ac01d02a6001c0ff8049002a27a44f1801700060d7c4f6913911621f046f1823713ba06ac4ec401782a6001c0ff804913d20a4c00ac1530046277a009c3350255004611b93311469003e16180d48017001c06c8a9e80133c6c0fd4005800a0024030825c8013001412e802102a6044c07180050222016c0cb80cd03ba098c184930a800b00440a9805b0376003c00287270e423534111400580b6002c15580d3004600440078015007a054c0dd80dd000604542a78033000a004c0e892bd003e1f2c0cf81b90012005c32a8226802f02f41f98fa91f6a06047cb401380b60aac0118016801f002c069803d02a6004400381bb01ba000c02d82ab0046003c2de8013002f1e94144401380b6054c00881bb022a153cab1875a801f002c003805b0556153c141800b00b6003c1fc400b8022016c0a9806100320084089803301c610f400587190441002e00980110016033403081530042044c0708007247a016c019802d004a168405c822100520aa43308fc10476005a012c05b0a9e01dc15480851c7a005a009c01100c2054c010811301c604d402d854f006600b400385a90192004c1f580628027001c02d85a90b7616f400880128017016c0a980210066018408980e30022006421e802d0e42009415c800a804b008c02d872100220b3c02d8007004a08842d0865f0051008600881ba803f001c06d82650061004600881b105fd0046008802108ca080c030805b0a9e001c5ce80c90fee133404384710a9e001c5ce807f1a42007a010c06100b6153c0038b9d0192054c089921f0066038c03f843d003e4a740e883cd0055004600e8007173a016c2a7815301a60044155803d0066009c08a80dd05460a9401084bb0986131c04b818927e2057c0fa81be8043153c01980210e121c3409c85c3036a0c6406b40218006153c0198007173a170401093292446088a013c0d3000e2e740648203048211940af8021014604dc041402181a6000c994892d088900761b280068013054c02d8007001200740108b9d05421c54a29803b022a2c9ca4d8cff0406119409a8033099a008c16682c90e2a514c03f82190dce1004138876d0bb1008600e8009004e00b415c8009003a009c00c8021001500b608a949b01c63d8a005c00700b616a42dd802d001600a4164402d83b6016c2a780070b5203242dd806107d600ac7b18097083603340fb830901561e92015c11300660dfa013c009003a0064010805b000e009c01185a1059e076c014865f04a500a60ed805b0a9e44ac21a40278046002400e8019004200960038ced059a4af402d854f03b6098c594807700d606d2010c05b0e4e1c8404b828e803b002402d8033003a1c9c110401d8012004401981530042045400e822080431664003401d8346002402d8011003a06e415580d3004600540a9829d04ba00f402d854f000a06ec06e80030f4a1de43e582270caa0144750401d80b60aac2a78368802b054c003892d01fa040c1b281151a9a59bc15a829d000600bc67687a503461de2008c15301a600f4011805b0a9e001c5ce82a10e2a00ec08a82cd059200442dd801d10da147c00a83650146000c0be86d70eda1f940c781d702810076003805b0e2a008c15082cd0b76054c08a803b00220b24661822505ca16b4965920c8033010408181468027008c005d2bd00b6153c0ed912b165206d408687a480133b4402d8005000e0024760857300b20dec10b81431db6191c1e8800f02590026760805b000a001c2b98059026600a4109821702860a1410886470caa0f44004800b01ea01040a380b1164d002e02d8007001e015467682d31db1002674a8e9300aa0392002c00b004e3b4c0058027000a3a0c0668e8d0012001c00980191d8a067c1088028802700240058027000a3a0c0668e8d00a6007401280071d52110c148883f2516004c0cf81191d89004e00e8027001600147418021019a153c00381db24620fe4155800f0505001600e80270042002c7698013000a06e497180190119004e005801d004e3b4c0098ef7001200940038169005a07942a4802b00323aa402b8443052220dc8c093032359006601380210046006401d8727059900ae01380210046002c0048037000d004e0138021001600ac002802d002500ae0218ed3037209d2009c027001600840118009000e05a40f2802b002600de2de819f02d2001c76281bf0ae6016409982b1050a20dc164918104b605b2009c00b004e008476282131dea20ec009402b804e002c00480071d8a4c0c014c57300b20662013c007077e0082012c0071dde033c0688f751e7a014c03e802520f9008600e8009000e016c067802121ea3dd42b28053056220fc94581cc8043001c00e805b01a2033c1b68009004242bc004801d000e016c1b680cf01a200842b280071eda014c158883f251639548344021800e008479f8f170aca014c1588f2f107e06a494584128043001c0108f7700a6) (q (ReplayFast.packedGroup 5 0x5240018095002a001c00080db277220ac0048aa5226a001c00080db003a216c5434009802a000c0028095003a4ee441491310012052427782fb29e61abc079822b0016024453e400b80122a3a002c00b00120034002800703fe000c00a8a8f1492080c20a880a800b00542778003003a00140a9830b0e360ba417d8829105603cc3579131226a08ac1e5958314810036001801d000a001c00080db002a003406383ed14950036003800101b62a92005c00b0006001c00080db002a003438d8016801b002c20a82030002001c001801d03fe036c00a88291056382c89a8aa5150e241c26a85dd284a1a0410c80ed007e03440a5838d00424c3a005c001000e0dac00180db002a0024547817b15221c6c27782fb242220a4357861b226257a496880a511fd00260028003000e000406d80152796527c1b74005800e07fc00180010492036c00a8153000a2a8c54680f9054e0be2002c00703fe005400183270002092406d820303221054062834f1052382c5514003800e000412480db002a008c5368a69293e004c5314001803a008c0018a61001600540a98007000229b419a812b14c60264a48949f289e4ff434187e714d2293430d8a27226a059412f833f017e29ac8b780e88003000c00f800500160074011800314c2000451d800d043a29acaa688a72262007c534801514c60af49a386af08ae289a000c00703fe000c011801f14d2003c531848302a6026400580150002293408a810100be1dac0334001801e000c011801f14d20074531848314c2002c00c8a6b0bc200040e88741000e0d0c12680110632450c4b093f10066006c8dc860f0aae002420c8187006a02ba00dc34303a2002c03d945b0a9e0d1a008c0230006002c0a48231025e289a007c003003e0012001c00b002a007419380110006059c00d8025150e031c11f85e105c228240078a4a804b004c001401b8022000c1348167002f004c55240038022002c012823d0292000c00b83071492003c11f8a06802f002c00a8017047a052400184ed004a0044013822d0036296a013c015002e59a43f588bd001608f40a48003004a054c07881b3046e186caaf8a34802f0094008816504be2a3a008c011004a009a008c0230022009c3a38016804f002c0088015004608f40a480030f4a2a84552949f04822a3a008c00b002a001400c8027151e4f2c0088094804f0014012c00b003a054c0128829105644c489a92510795009638d8014800b001c1ab80048017005400e8023000e299c5408025044e07b4005821d153a1c6c41580eb26620012005c0070046009411381ed14ce0054193800a804b00540118a67064e) (ReplayFast.packedGroup 0 0x2001c0ff82a7000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41305 : (runProg 6 (evenMask 217) (s41305,get4 s41305 0) p41305).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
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
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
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
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3927 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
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
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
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
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5950 := (m.poolC false [63] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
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
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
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
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6251 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6261 := (m.poolC false [10, 39] [12] 0 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6263 := (m.poolC false [10, 39] [60] 0 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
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
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 63] [12] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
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
  have Z6445 := (m.poolC false [18, 63] [12] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [27, 58] [12] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [12] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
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
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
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
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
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
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [53, 54] [12] 0 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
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
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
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
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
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
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h12 h14 h24 h28 h64 h72 h76 h78 h80 h83 h88 h98 h103 h104 h106
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u34 := (R u98 Z1712 98)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s41305 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3506,Z7381,(R u1 Z3 1)⟩,⟨(R Z1144 u88 88),(R (R Z5083 u14 14) u78 78),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2041,Z5594,Z2041,Z2041⟩,⟨Z2774,Z6576,Z2774,Z2774⟩⟩,⟨⟨(R u65 Z226 65),Z3821,(R (R Z7607 u83 83) u104 104),(R u65 Z226 65)⟩,⟨Z1358,(R (R Z5161 u14 14) u78 78),Z1358,Z1358⟩,⟨(R u12 Z2251 12),Z5812,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z2946,(R Z6720 u28 28),Z2946,Z2946⟩⟩,⟨⟨Z531,(R (R Z4186 u14 14) u78 78),(R Z7803 u104 104),Z531⟩,⟨(R u93 Z1498 93),Z5281,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2424 109),Z6088,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R Z3076 u28 28),Z6865,(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩,⟨⟨Z925,Z4474,Z925,Z925⟩,⟨Z1789,Z5422,Z1789,Z1789⟩,⟨(R Z2626 u83 83),(R Z6350 u83 83),(R Z2626 u83 83),(R Z2626 u83 83)⟩,⟨Z3294,Z7154,Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3593,(R Z7499 u83 83),(R (R u65 Z34 65) u97 97)⟩,⟨(R (R Z1195 u83 83) u88 88),(R (R Z5101 u14 14) u78 78),(R (R Z1195 u83 83) u88 88),(R (R Z1195 u83 83) u88 88)⟩,⟨(R u106 (R u98 Z2164 98) 106),Z5663,(R u106 (R u98 Z2164 98) 106),(R u106 (R u98 Z2164 98) 106)⟩,⟨Z2809,(R Z6606 u104 104),Z2809,Z2809⟩⟩,⟨⟨(R u72 Z289 72),Z3864,(R (R Z7697 u28 28) u104 104),(R u72 Z289 72)⟩,⟨Z1396,(R (R Z5190 u14 14) u78 78),Z1396,Z1396⟩,⟨(R Z2293 u76 76),Z5956,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z2987,Z6759,Z2987,Z2987⟩⟩,⟨⟨(R u12 Z574 12),Z4242,(R Z7836 u64 64),(R u12 Z574 12)⟩,⟨Z1553,Z5315,Z1553,Z1553⟩,⟨(R u49 Z2497 49),(R Z6140 u104 104),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3093,(R Z6948 u28 28),Z3093,Z3093⟩⟩,⟨⟨(R u24 Z990 24),Z4574,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1827,Z5467,Z1827,Z1827⟩,⟨Z2660,Z6390,Z2660,Z2660⟩,⟨Z3310,(R Z7243 u28 28),Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3652,(R Z7538 u64 64),(R u98 (R u65 Z70 65) 98)⟩,⟨(R u24 (R Z1224 u8 8) 24),(R (R Z5121 u14 14) u78 78),(R u24 (R Z1224 u8 8) 24),(R u24 (R Z1224 u8 8) 24)⟩,⟨Z2197,Z5703,Z2197,Z2197⟩,⟨(R u103 Z2832 103),Z6638,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u103 Z341 103),Z3927,(R (R Z7717 u28 28) u64 64),(R u103 Z341 103)⟩,⟨Z1452,Z5213,Z1452,Z1452⟩,⟨(R u109 Z2321 109),Z6006,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3018,(R (R Z6807 u28 28) u83 83),Z3018,Z3018⟩⟩,⟨⟨(R Z748 u16 16),Z4314,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1591 93),Z5340,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2524 49),(R Z6184 u83 83),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7011 u104 104),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R (R Z1037 u83 83) u88 88),Z4694,(R (R Z1037 u83 83) u88 88),(R (R Z1037 u83 83) u88 88)⟩,⟨Z1864,Z5528,Z1864,Z1864⟩,⟨Z2676,(R Z6428 u83 83),Z2676,Z2676⟩,⟨Z3339,Z7311,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3760,(R Z7560 u64 64),(R u65 Z125 65)⟩,⟨Z1327,(R (R Z5139 u14 14) u78 78),Z1327,Z1327⟩,⟨Z2225,Z5742,Z2225,Z2225⟩,⟨Z2877,Z6673,Z2877,Z2877⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4150 u14 14) u78 78),(R Z7774 u104 104),(R u65 Z446 65)⟩,⟨(R u29 Z1478 29),Z5246,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u109 Z2363 109),Z6048,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3044,(R Z6848 u104 104),Z3044,Z3044⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4398,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5376,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2576 49),(R Z6250 u28 28),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨(R Z3232 u64 64),Z7093,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u24 Z1096 24),(R (R Z5063 u14 14) u78 78),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R u98 Z1968 98),Z5572,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨Z2748,(R Z6514 u28 28),Z2748,Z2748⟩,⟨Z3437,(R Z7348 u28 28),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3546,(R Z7391 u64 64),(R u1 Z8 1)⟩,⟨Z1148,(R (R Z5087 u14 14) u78 78),Z1148,Z1148⟩,⟨(R (R Z2052 u8 8) u39 39),Z5613,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨Z2778,Z6584,Z2778,Z2778⟩⟩,⟨⟨(R u65 Z239 65),Z3829,(R (R (R Z7611 u64 64) u83 83) u104 104),(R u65 Z239 65)⟩,⟨Z1376,(R (R Z5178 u14 14) u78 78),Z1376,Z1376⟩,⟨(R u12 Z2261 12),Z5857,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨(R Z2970 u42 42),(R Z6735 u83 83),(R Z2970 u42 42),(R Z2970 u42 42)⟩⟩,⟨⟨Z555,Z4198,(R Z7809 u104 104),Z555⟩,⟨(R u29 Z1502 29),Z5299,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6096,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3080,Z6874,Z3080,Z3080⟩⟩,⟨⟨Z931,Z4498,Z931,Z931⟩,⟨(R u103 Z1798 103),Z5430,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨Z2644,Z6366,Z2644,Z2644⟩,⟨Z3298,(R Z7169 u64 64),Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3614,(R Z7515 u28 28),(R u1 Z38 1)⟩,⟨(R (R Z1199 u83 83) u88 88),(R (R Z5105 u14 14) u78 78),(R (R Z1199 u83 83) u88 88),(R (R Z1199 u83 83) u88 88)⟩,⟨(R u106 (R u98 Z2171 98) 106),Z5671,(R u106 (R u98 Z2171 98) 106),(R u106 (R u98 Z2171 98) 106)⟩,⟨Z2817,(R Z6614 u104 104),Z2817,Z2817⟩⟩,⟨⟨(R Z321 u8 8),Z3874,(R Z7703 u28 28),(R Z321 u8 8)⟩,⟨(R Z1408 u83 83),Z5194,(R Z1408 u83 83),(R Z1408 u83 83)⟩,⟨(R u45 Z2302 45),Z5974,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u106 Z2991 106),(R Z6771 u104 104),(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),Z4251,(R Z7852 u64 64),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨(R u29 Z1557 29),Z5321,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2507 113),Z6148,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3097,Z6953,Z3097,Z3097⟩⟩,⟨⟨(R u24 Z996 24),Z4599,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1837,Z5478,Z1837,Z1837⟩,⟨Z2664,(R Z6397 u64 64),Z2664,Z2664⟩,⟨Z3314,Z7260,Z3314,Z3314⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3691,(R Z7542 u104 104),(R u1 Z90 1)⟩,⟨(R u29 Z1255 29),(R (R Z5125 u14 14) u78 78),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2210,Z5708,Z2210,Z2210⟩,⟨(R u24 Z2844 24),Z6646,(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨(R u103 Z346 103),(R (R Z4127 u14 14) u78 78),(R (R Z7722 u28 28) u64 64),(R u103 Z346 103)⟩,⟨(R Z1462 u76 76),Z5219,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u109 Z2325 109),Z6014,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3029,(R Z6812 u83 83),Z3029,Z3029⟩⟩,⟨⟨(R u80 Z757 80),Z4330,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u93 Z1595 93),Z5357,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2531 49),(R Z6202 u104 104),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨(R Z3179 u64 64),(R Z7045 u104 104),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R Z1041 u88 88),Z4710,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u109 Z1905 109),Z5536,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2680,(R Z6436 u83 83),Z2680,Z2680⟩,⟨Z3353,Z7316,Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z141,Z3764,(R (R (R Z7580 u28 28) u83 83) u104 104),Z141⟩,⟨Z1336,(R (R Z5145 u14 14) u78 78),Z1336,Z1336⟩,⟨Z2235,Z5750,Z2235,Z2235⟩,⟨(R (R Z2890 u88 88) u104 104),Z6680,(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨(R u12 Z462 12),(R (R Z4165 u14 14) u78 78),Z7778,(R u12 Z462 12)⟩,⟨(R u93 Z1486 93),Z5255,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2386 45),(R Z6060 u28 28),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3048,Z6852,Z3048,Z3048⟩⟩,⟨⟨Z883,Z4410,Z883,Z883⟩,⟨(R u98 Z1751 98),Z5380,(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨(R u49 Z2586 49),Z6260,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3237,(R Z7101 u83 83),Z3237,Z3237⟩⟩,⟨⟨(R u24 Z1111 24),(R (R Z5069 u14 14) u78 78),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u103 Z2016 103),Z5577,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2752,(R Z6522 u28 28),Z2752,Z2752⟩,⟨Z3463,Z7363,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3564,(R (R Z7490 u28 28) u83 83),(R u65 Z21 65)⟩,⟨(R u24 Z1154 24),(R (R Z5091 u14 14) u78 78),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2083,Z5643,Z2083,Z2083⟩,⟨Z2782,Z6592,Z2782,Z2782⟩⟩,⟨⟨(R Z270 u8 8),Z3855,(R (R Z7617 u64 64) u83 83),(R Z270 u8 8)⟩,⟨(R Z1382 u28 28),(R (R Z5182 u14 14) u78 78),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u106 Z2271 106),Z5864,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z2976,Z6742,Z2976,Z2976⟩⟩,⟨⟨(R Z559 u76 76),Z4214,(R (R Z7817 u64 64) u104 104),(R Z559 u76 76)⟩,⟨(R u29 Z1509 29),Z5303,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u80 Z2468 80),Z6114,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3085,(R Z6882 u64 64),Z3085,Z3085⟩⟩,⟨⟨Z941,Z4514,Z941,Z941⟩,⟨(R u103 Z1809 103),Z5451,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2648,Z6374,Z2648,Z2648⟩,⟨Z3302,Z7206,Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3619,(R Z7520 u28 28),(R u65 Z62 65)⟩,⟨(R u24 Z1205 24),(R (R Z5111 u14 14) u78 78),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R u106 (R u98 Z2176 98) 106),Z5678,(R u106 (R u98 Z2176 98) 106),(R u106 (R u98 Z2176 98) 106)⟩,⟨(R u103 Z2821 103),(R Z6624 u104 104),(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R u72 Z328 72),Z3879,(R (R Z7707 u28 28) u104 104),(R u72 Z328 72)⟩,⟨(R Z1412 u83 83),Z5199,(R Z1412 u83 83),(R Z1412 u83 83)⟩,⟨(R u109 Z2313 109),(R Z5986 u28 28),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3000,(R Z6778 u64 64),Z3000,Z3000⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4266,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1567 29),Z5328,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2512 113),Z6160,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3101,(R Z6985 u28 28),Z3101,Z3101⟩⟩,⟨⟨Z1005,Z4615,Z1005,Z1005⟩,⟨(R u98 Z1847 98),Z5505,(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨Z2668,(R (R Z6408 u28 28) u83 83),Z2668,Z2668⟩,⟨Z3319,(R (R Z7271 u64 64) u104 104),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3719,Z7546,(R u1 Z100 1)⟩,⟨(R u93 Z1287 93),(R (R Z5129 u14 14) u78 78),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2214,Z5715,Z2214,Z2214⟩,⟨Z2852,Z6654,Z2852,Z2852⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R (R Z4135 u14 14) u78 78),(R (R Z7729 u28 28) u64 64),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u29 Z1468 29),Z5225,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2331 45),Z6024,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3033,(R Z6830 u28 28),Z3033,Z3033⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z4354,(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u80 Z1638 80),Z5361,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2552 113),Z6218,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3195,(R Z7084 u28 28),Z3195,Z3195⟩⟩,⟨⟨(R u29 Z1051 29),Z4726,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1924,Z5541,Z1924,Z1924⟩,⟨(R u113 Z2713 113),(R (R Z6445 u64 64) u83 83),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3375,(R Z7323 u83 83),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),Z3793,(R (R Z7585 u28 28) u83 83),(R u72 Z173 72)⟩,⟨Z1346,(R (R Z5151 u14 14) u78 78),Z1346,Z1346⟩,⟨Z2239,Z5776,Z2239,Z2239⟩,⟨(R u49 Z2895 49),Z6692,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R (R Z4170 u14 14) u78 78),(R Z7790 u64 64),(R (R Z506 u76 76) u78 78)⟩,⟨(R u93 Z1490 93),Z5262,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2409 109),(R Z6072 u104 104),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3052,(R Z6857 u104 104),Z3052,Z3052⟩⟩,⟨⟨Z906,Z4430,Z906,Z906⟩,⟨(R u106 (R u98 Z1755 98) 106),Z5405,(R u106 (R u98 Z1755 98) 106),(R u106 (R u98 Z1755 98) 106)⟩,⟨(R u49 Z2590 49),Z6266,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3258,(R (R Z7127 u28 28) u64 64),Z3258,Z3258⟩⟩,⟨⟨Z1128,(R (R Z5073 u14 14) u78 78),Z1128,Z1128⟩,⟨(R u103 Z2022 103),Z5581,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2763,(R Z6528 u28 28),Z2763,Z2763⟩,⟨Z3489,(R Z7371 u104 104),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3575,(R Z7495 u83 83),(R u65 Z26 65)⟩,⟨Z1160,(R (R Z5097 u14 14) u78 78),Z1160,Z1160⟩,⟨(R u109 (R u106 Z2116 106) 109),Z5649,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨Z2786,(R Z6599 u64 64),Z2786,Z2786⟩⟩,⟨⟨(R u72 Z276 72),Z3859,(R (R Z7626 u64 64) u83 83),(R u72 Z276 72)⟩,⟨Z1389,(R (R Z5186 u14 14) u78 78),Z1389,Z1389⟩,⟨(R u106 Z2279 106),Z5871,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z2983,(R Z6753 u28 28),Z2983,Z2983⟩⟩,⟨⟨(R Z563 u76 76),Z4231,(R Z7826 u64 64),(R Z563 u76 76)⟩,⟨(R u93 Z1531 93),Z5310,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R Z2482 u104 104),(R Z6128 u28 28),(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3089,(R Z6909 u104 104),Z3089,Z3089⟩⟩,⟨⟨Z959,Z4542,Z959,Z959⟩,⟨Z1823,Z5459,Z1823,Z1823⟩,⟨Z2652,Z6382,Z2652,Z2652⟩,⟨Z3306,(R (R Z7219 u83 83) u104 104),Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3645,Z7533,(R u65 Z66 65)⟩,⟨(R u24 Z1212 24),(R (R Z5115 u14 14) u78 78),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u106 (R u98 Z2180 98) 106),Z5697,(R u106 (R u98 Z2180 98) 106),(R u106 (R u98 Z2180 98) 106)⟩,⟨Z2828,Z6630,Z2828,Z2828⟩⟩,⟨⟨(R u103 (R u72 Z333 72) 103),Z3883,(R Z7712 u28 28),(R u103 (R u72 Z333 72) 103)⟩,⟨Z1444,Z5207,Z1444,Z1444⟩,⟨(R u109 Z2317 109),(R Z5998 u104 104),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3007,Z6799,Z3007,Z3007⟩⟩,⟨⟨Z724,Z4298,Z724,Z724⟩,⟨(R u93 Z1581 93),Z5336,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2519 113),(R Z6168 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3105,Z7002,Z3105,Z3105⟩⟩,⟨⟨Z1030,Z4682,Z1030,Z1030⟩,⟨Z1854,Z5518,Z1854,Z1854⟩,⟨Z2672,(R (R Z6420 u83 83) u104 104),Z2672,Z2672⟩,⟨Z3327,(R Z7282 u64 64),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3735,Z7553,(R u1 Z104 1)⟩,⟨Z1304,(R (R Z5135 u14 14) u78 78),Z1304,Z1304⟩,⟨Z2220,Z5722,Z2220,Z2220⟩,⟨(R Z2861 u64 64),Z6662,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4142 u14 14) u78 78),(R Z7770 u104 104),(R u1 Z420 1)⟩,⟨(R u29 Z1473 29),Z5234,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2357 109),Z6034,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3038,(R Z6834 u28 28),Z3038,Z3038⟩⟩,⟨⟨Z830,Z4370,Z830,Z830⟩,⟨(R u80 Z1648 80),Z5367,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u113 (R u98 Z2556 98) 113),(R Z6232 u64 64),(R u113 (R u98 Z2556 98) 113),(R u113 (R u98 Z2556 98) 113)⟩,⟨Z3207,Z7089,Z3207,Z3207⟩⟩,⟨⟨(R u93 Z1082 93),(R (R Z5059 u14 14) u78 78),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1949 u34 34),Z5549,(R Z1949 u34 34),(R Z1949 u34 34)⟩,⟨(R u113 Z2726 113),(R (R Z6502 u28 28) u104 104),(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3388,(R Z7344 u28 28),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u72 Z186 72),Z3800,(R Z7598 u83 83),(R u72 Z186 72)⟩,⟨Z1354,(R (R Z5155 u14 14) u78 78),Z1354,Z1354⟩,⟨Z2247,Z5786,Z2247,Z2247⟩,⟨(R u113 Z2933 113),Z6704,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u12 Z519 12),(R (R Z4178 u14 14) u78 78),(R Z7799 u104 104),(R u12 Z519 12)⟩,⟨(R u93 Z1494 93),Z5273,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2420 109),Z6080,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3066,(R Z6861 u104 104),Z3066,Z3066⟩⟩,⟨⟨Z921,Z4458,Z921,Z921⟩,⟨Z1765,Z5412,Z1765,Z1765⟩,⟨(R u113 Z2604 113),Z6280,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3263,(R Z7147 u104 104),Z3263,Z3263⟩⟩,⟨⟨Z1140,(R (R Z5077 u14 14) u78 78),Z1140,Z1140⟩,⟨(R (R u103 Z2026 103) u104 104),Z5585,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨Z2770,(R (R Z6532 u28 28) u64 64),Z2770,Z2770⟩,⟨Z3498,(R (R Z7376 u64 64) u104 104),Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3514,(R Z7382 u64 64),(R u1 Z4 1)⟩,⟨(R Z1145 u88 88),(R (R Z5084 u14 14) u78 78),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2042,Z5595,Z2042,Z2042⟩,⟨Z2775,Z6578,Z2775,Z2775⟩⟩,⟨⟨(R u65 Z227 65),Z3822,(R (R Z7608 u83 83) u104 104),(R u65 Z227 65)⟩,⟨Z1359,(R (R Z5162 u14 14) u78 78),Z1359,Z1359⟩,⟨(R u12 Z2252 12),Z5813,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z2953,(R Z6723 u104 104),Z2953,Z2953⟩⟩,⟨⟨Z550,(R (R Z4187 u14 14) u78 78),(R Z7804 u104 104),Z550⟩,⟨(R u93 Z1499 93),Z5282,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2435,Z6090,Z2435,Z2435⟩,⟨(R (R Z3077 u28 28) u64 64),(R Z6868 u64 64),(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨Z926,Z4490,Z926,Z926⟩,⟨(R Z1791 u39 39),Z5426,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2628,(R Z6352 u83 83),Z2628,Z2628⟩,⟨Z3295,(R Z7157 u64 64),Z3295,Z3295⟩⟩⟩,⟨⟨⟨Z35,Z3595,(R (R Z7500 u64 64) u83 83),Z35⟩,⟨(R (R Z1196 u83 83) u88 88),(R (R Z5102 u14 14) u78 78),(R (R Z1196 u83 83) u88 88),(R (R Z1196 u83 83) u88 88)⟩,⟨(R u106 Z2165 106),Z5666,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R Z2810 u39 39),(R Z6608 u104 104),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R Z298 u78 78),Z3866,(R Z7698 u28 28),(R Z298 u78 78)⟩,⟨Z1402,(R (R Z5191 u14 14) u78 78),Z1402,Z1402⟩,⟨(R u45 Z2297 45),Z5958,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u106 Z2988 106),(R Z6766 u83 83),(R u106 Z2988 106),(R u106 Z2988 106)⟩⟩,⟨⟨(R u12 Z580 12),Z4243,Z7844,(R u12 Z580 12)⟩,⟨(R u29 Z1554 29),Z5316,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2498 49),Z6142,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3094,Z6950,Z3094,Z3094⟩⟩,⟨⟨Z992,Z4578,Z992,Z992⟩,⟨Z1828,Z5469,Z1828,Z1828⟩,⟨Z2661,Z6392,Z2661,Z2661⟩,⟨Z3311,(R Z7244 u28 28),Z3311,Z3311⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3672,(R Z7539 u104 104),(R u98 (R u65 Z71 65) 98)⟩,⟨(R u24 (R Z1226 u8 8) 24),(R (R Z5122 u14 14) u78 78),(R u24 (R Z1226 u8 8) 24),(R u24 (R Z1226 u8 8) 24)⟩,⟨Z2198,Z5704,Z2198,Z2198⟩,⟨(R u103 Z2833 103),Z6640,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u103 Z342 103),(R (R Z4122 u14 14) u78 78),(R Z7719 u28 28),(R u103 Z342 103)⟩,⟨Z1454,Z5216,Z1454,Z1454⟩,⟨(R u109 Z2322 109),Z6008,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3023,(R Z6809 u83 83),Z3023,Z3023⟩⟩,⟨⟨Z750,Z4318,Z750,Z750⟩,⟨(R u93 Z1592 93),Z5341,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2526 49),(R Z6190 u28 28),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7017,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R (R Z1038 u83 83) u88 88),Z4698,(R (R Z1038 u83 83) u88 88),(R (R Z1038 u83 83) u88 88)⟩,⟨(R Z1869 u104 104),Z5529,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2677,(R Z6430 u83 83),Z2677,Z2677⟩,⟨Z3341,(R Z7312 u104 104),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3761,Z7564,(R u65 Z127 65)⟩,⟨(R Z1328 u28 28),(R (R Z5142 u14 14) u78 78),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z2230,Z5743,Z2230,Z2230⟩,⟨(R Z2887 u104 104),Z6674,(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4151 u14 14) u78 78),(R (R Z7775 u64 64) u104 104),(R u65 Z447 65)⟩,⟨(R u29 Z1483 29),Z5247,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2382,(R Z6050 u83 83),Z2382,Z2382⟩,⟨Z3045,Z6849,Z3045,Z3045⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4399,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5377,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2577 49),(R Z6251 u28 28),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨(R Z3233 u64 64),(R Z7094 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u24 Z1106 24),(R (R Z5064 u14 14) u78 78),(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨(R u98 Z1969 98),Z5573,(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨Z2749,(R Z6516 u28 28),Z2749,Z2749⟩,⟨Z3439,(R Z7351 u28 28),Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3547,(R Z7394 u64 64),(R u1 Z18 1)⟩,⟨(R u24 Z1149 24),(R (R Z5088 u14 14) u78 78),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R (R Z2053 u8 8) u39 39),Z5621,(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨Z2779,Z6586,Z2779,Z2779⟩⟩,⟨⟨Z244,Z3843,(R Z7612 u83 83),Z244⟩,⟨Z1378,(R (R Z5179 u14 14) u78 78),Z1378,Z1378⟩,⟨(R u12 Z2262 12),Z5859,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨(R Z2971 u42 42),Z6739,(R Z2971 u42 42),(R Z2971 u42 42)⟩⟩,⟨⟨Z556,Z4202,(R Z7810 u104 104),Z556⟩,⟨(R u29 Z1504 29),Z5300,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6100 u64 64),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3082,Z6876,Z3082,Z3082⟩⟩,⟨⟨Z932,Z4502,Z932,Z932⟩,⟨Z1799,Z5440,Z1799,Z1799⟩,⟨Z2645,Z6368,Z2645,Z2645⟩,⟨Z3299,(R Z7177 u28 28),Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3615,(R Z7516 u28 28),(R u1 Z40 1)⟩,⟨(R Z1200 u83 83),(R (R Z5106 u14 14) u78 78),(R Z1200 u83 83),(R Z1200 u83 83)⟩,⟨(R u106 (R u98 Z2173 98) 106),Z5674,(R u106 (R u98 Z2173 98) 106),(R u106 (R u98 Z2173 98) 106)⟩,⟨Z2818,(R Z6616 u104 104),Z2818,Z2818⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z3875,(R (R Z7704 u28 28) u64 64),(R (R Z322 u8 8) u39 39)⟩,⟨Z1409,Z5195,Z1409,Z1409⟩,⟨(R u45 Z2305 45),Z5976,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u106 Z2992 106),Z6772,(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨(R (R u12 Z589 12) u28 28),Z4254,(R (R u12 Z589 12) u28 28),(R (R u12 Z589 12) u28 28)⟩,⟨(R u29 Z1564 29),Z5323,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2508 113),Z6150,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3098,(R Z6958 u64 64),Z3098,Z3098⟩⟩,⟨⟨Z999,Z4606,Z999,Z999⟩,⟨Z1838,Z5494,Z1838,Z1838⟩,⟨Z2665,(R Z6398 u64 64),Z2665,Z2665⟩,⟨Z3315,(R Z7264 u64 64),Z3315,Z3315⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3706,(R Z7543 u104 104),(R u1 Z91 1)⟩,⟨Z1278,(R (R Z5126 u14 14) u78 78),Z1278,Z1278⟩,⟨Z2211,Z5711,Z2211,Z2211⟩,⟨Z2846,Z6648,Z2846,Z2846⟩⟩,⟨⟨(R u72 Z380 72),(R (R Z4130 u14 14) u78 78),(R Z7724 u28 28),(R u72 Z380 72)⟩,⟨(R Z1463 u76 76),Z5220,(R Z1463 u76 76),(R Z1463 u76 76)⟩,⟨(R u109 Z2326 109),Z6016,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3030,(R Z6813 u83 83),Z3030,Z3030⟩⟩,⟨⟨(R u80 Z758 80),Z4334,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1604,Z5358,Z1604,Z1604⟩,⟨(R u113 Z2549 113),Z6212,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨(R Z3180 u64 64),Z7054,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z1042,Z4714,Z1042,Z1042⟩,⟨(R u109 Z1906 109),Z5537,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2681,(R Z6438 u83 83),Z2681,Z2681⟩,⟨Z3357,Z7318,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3767,(R (R Z7581 u28 28) u83 83),(R u12 Z150 12)⟩,⟨Z1341,(R (R Z5146 u14 14) u78 78),Z1341,Z1341⟩,⟨Z2236,Z5758,Z2236,Z2236⟩,⟨(R (R Z2891 u88 88) u104 104),Z6682,(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨(R u12 Z473 12),(R (R Z4166 u14 14) u78 78),(R Z7781 u64 64),(R u12 Z473 12)⟩,⟨(R u93 Z1487 93),Z5256,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2394 45),Z6066,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3049,Z6853,Z3049,Z3049⟩⟩,⟨⟨Z894,Z4414,Z894,Z894⟩,⟨(R u106 (R u98 Z1752 98) 106),Z5381,(R u106 (R u98 Z1752 98) 106),(R u106 (R u98 Z1752 98) 106)⟩,⟨(R u49 Z2587 49),(R Z6261 u104 104),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3242,(R (R Z7106 u64 64) u83 83),Z3242,Z3242⟩⟩,⟨⟨Z1114,(R (R Z5070 u14 14) u78 78),Z1114,Z1114⟩,⟨(R u103 Z2019 103),Z5578,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2754,(R Z6524 u28 28),Z2754,Z2754⟩,⟨Z3465,Z7366,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3566,(R Z7492 u83 83),(R u65 Z22 65)⟩,⟨(R u24 Z1155 24),(R (R Z5092 u14 14) u78 78),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R Z2107 u42 42),Z5644,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z2783,Z6594,Z2783,Z2783⟩⟩,⟨⟨(R (R Z271 u8 8) u14 14),Z3856,(R Z7618 u83 83),(R (R Z271 u8 8) u14 14)⟩,⟨(R Z1383 u28 28),(R (R Z5183 u14 14) u78 78),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2273,Z5865,Z2273,Z2273⟩,⟨(R u106 Z2978 106),Z6743,(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨(R Z560 u76 76),Z4215,Z7818,(R Z560 u76 76)⟩,⟨(R u93 Z1527 93),Z5307,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u80 Z2471 80),Z6116,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3086,(R Z6883 u64 64),Z3086,Z3086⟩⟩,⟨⟨Z944,Z4530,Z944,Z944⟩,⟨(R u103 Z1810 103),Z5452,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨Z2649,Z6376,Z2649,Z2649⟩,⟨Z3303,(R Z7207 u104 104),Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3620,(R (R Z7521 u28 28) u64 64),(R u65 Z63 65)⟩,⟨(R u24 Z1206 24),(R (R Z5112 u14 14) u78 78),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u106 (R u98 Z2177 98) 106),Z5679,(R u106 (R u98 Z2177 98) 106),(R u106 (R u98 Z2177 98) 106)⟩,⟨Z2822,(R (R Z6625 u64 64) u104 104),Z2822,Z2822⟩⟩,⟨⟨(R u72 Z329 72),Z3880,(R (R Z7708 u28 28) u104 104),(R u72 Z329 72)⟩,⟨Z1440,Z5203,Z1440,Z1440⟩,⟨(R u109 Z2314 109),(R Z5988 u28 28),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3004,(R Z6795 u28 28),Z3004,Z3004⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4270,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1568 29),Z5329,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2514 113),Z6162,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3102,(R Z6987 u28 28),Z3102,Z3102⟩⟩,⟨⟨(R u24 Z1008 24),Z4619,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u98 Z1848 98),Z5508,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨Z2669,(R Z6414 u83 83),Z2669,Z2669⟩,⟨Z3320,Z7272,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3722,Z7547,(R u1 Z101 1)⟩,⟨(R u93 Z1292 93),(R (R Z5132 u14 14) u78 78),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2217,Z5716,Z2217,Z2217⟩,⟨(R u24 Z2853 24),Z6656,(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),(R (R Z4137 u14 14) u78 78),(R Z7730 u28 28),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨(R u29 Z1469 29),Z5230,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2332 45),(R Z6026 u64 64),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3034,(R (R Z6831 u28 28) u104 104),Z3034,Z3034⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z4358,(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨Z1639,Z5362,Z1639,Z1639⟩,⟨(R u113 Z2553 113),Z6220,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3197,Z7086,Z3197,Z3197⟩⟩,⟨⟨(R u93 Z1070 93),Z4730,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1940,Z5545,Z1940,Z1940⟩,⟨(R u113 Z2714 113),(R (R Z6446 u64 64) u83 83),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3382,(R (R Z7324 u83 83) u104 104),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u72 Z174 72),Z3794,(R (R Z7586 u28 28) u83 83),(R u72 Z174 72)⟩,⟨Z1347,(R (R Z5152 u14 14) u78 78),Z1347,Z1347⟩,⟨Z2240,Z5783,Z2240,Z2240⟩,⟨(R u49 Z2907 49),Z6694,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z512,(R (R Z4171 u14 14) u78 78),(R Z7796 u64 64),Z512⟩,⟨(R u93 Z1491 93),Z5264,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6074,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3054,(R Z6858 u104 104),Z3054,Z3054⟩⟩,⟨⟨Z907,Z4434,Z907,Z907⟩,⟨(R u106 (R u98 Z1756 98) 106),Z5407,(R u106 (R u98 Z1756 98) 106),(R u106 (R u98 Z1756 98) 106)⟩,⟨(R u49 Z2591 49),Z6272,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3259,(R Z7137 u104 104),Z3259,Z3259⟩⟩,⟨⟨Z1131,(R (R Z5074 u14 14) u78 78),Z1131,Z1131⟩,⟨(R u103 Z2023 103),Z5582,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2764,(R (R Z6529 u28 28) u64 64),Z2764,Z2764⟩,⟨Z3491,(R Z7372 u104 104),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3578,(R Z7496 u83 83),(R u65 Z28 65)⟩,⟨Z1161,(R (R Z5098 u14 14) u78 78),Z1161,Z1161⟩,⟨(R u109 Z2121 109),Z5653,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2787,(R Z6600 u64 64),Z2787,Z2787⟩⟩,⟨⟨(R u72 Z277 72),Z3860,(R (R Z7629 u64 64) u83 83),(R u72 Z277 72)⟩,⟨Z1390,(R (R Z5187 u14 14) u78 78),Z1390,Z1390⟩,⟨(R u106 Z2280 106),Z5872,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨(R u106 Z2984 106),Z6755,(R u106 Z2984 106),(R u106 Z2984 106)⟩⟩,⟨⟨Z564,Z4234,Z7833,Z564⟩,⟨(R u93 Z1533 93),Z5311,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2490 49),Z6134,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3090,Z6918,Z3090,Z3090⟩⟩,⟨⟨Z960,Z4550,Z960,Z960⟩,⟨Z1824,Z5460,Z1824,Z1824⟩,⟨Z2653,Z6384,Z2653,Z2653⟩,⟨Z3307,(R Z7239 u28 28),Z3307,Z3307⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3647,Z7534,(R u65 Z67 65)⟩,⟨(R u24 Z1214 24),(R (R Z5116 u14 14) u78 78),(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨(R u106 (R u98 Z2182 98) 106),Z5698,(R u106 (R u98 Z2182 98) 106),(R u106 (R u98 Z2182 98) 106)⟩,⟨(R u103 Z2829 103),Z6632,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u72 Z334 72),Z3884,(R Z7714 u28 28),(R u72 Z334 72)⟩,⟨Z1446,Z5208,Z1446,Z1446⟩,⟨(R u109 Z2318 109),(R Z6000 u104 104),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3009,Z6800,Z3009,Z3009⟩⟩,⟨⟨(R Z745 u16 16),Z4302,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1582 93),Z5337,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 (R Z2521 u97 97) 113),Z6170,(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7004,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z1031,Z4683,Z1031,Z1031⟩,⟨(R u98 Z1858 98),Z5521,(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨Z2673,(R Z6422 u83 83),Z2673,Z2673⟩,⟨Z3331,Z7285,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3756,Z7555,(R u65 Z115 65)⟩,⟨Z1307,(R (R Z5136 u14 14) u78 78),Z1307,Z1307⟩,⟨Z2222,Z5723,Z2222,Z2222⟩,⟨Z2867,Z6668,Z2867,Z2867⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z4143 u14 14) u78 78),(R Z7771 u104 104),(R u1 Z421 1)⟩,⟨(R u29 Z1475 29),Z5236,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2358 109),Z6036,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3041,(R Z6835 u28 28),Z3041,Z3041⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4374,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u80 Z1651 80),Z5368,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u113 Z2557 113),Z6240,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3208,Z7090,Z3208,Z3208⟩⟩,⟨⟨(R u93 Z1083 93),(R (R Z5060 u14 14) u78 78),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u98 Z1956 98),Z5554,(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨Z2731,(R (R Z6504 u28 28) u104 104),Z2731,Z2731⟩,⟨Z3390,(R (R Z7345 u28 28) u104 104),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R Z191 u76 76),Z3813,(R Z7602 u83 83),(R Z191 u76 76)⟩,⟨Z1355,(R (R Z5156 u14 14) u78 78),Z1355,Z1355⟩,⟨Z2248,Z5787,Z2248,Z2248⟩,⟨(R u113 Z2934 113),(R Z6706 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u12 Z522 12),(R (R Z4179 u14 14) u78 78),(R Z7800 u104 104),(R u12 Z522 12)⟩,⟨(R u93 Z1495 93),Z5274,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2421 109),Z6082,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R Z3073 u64 64),(R (R Z6862 u64 64) u104 104),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z922,Z4462,Z922,Z922⟩,⟨(R Z1786 u39 39),Z5416,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2612 113),Z6288,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3291,(R Z7148 u104 104),Z3291,Z3291⟩⟩,⟨⟨Z1141,(R (R Z5078 u14 14) u78 78),Z1141,Z1141⟩,⟨(R (R u103 Z2027 103) u104 104),Z5586,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2771,(R Z6570 u104 104),Z2771,Z2771⟩,⟨Z3500,Z7377,Z3500,Z3500⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3528,(R Z7387 u64 64),(R u1 Z6 1)⟩,⟨Z1146,(R (R Z5085 u14 14) u78 78),Z1146,Z1146⟩,⟨Z2044,Z5604,Z2044,Z2044⟩,⟨Z2776,Z6580,Z2776,Z2776⟩⟩,⟨⟨(R u65 Z232 65),Z3823,(R (R Z7609 u83 83) u104 104),(R u65 Z232 65)⟩,⟨Z1360,(R (R Z5163 u14 14) u78 78),Z1360,Z1360⟩,⟨Z2259,Z5814,Z2259,Z2259⟩,⟨Z2959,Z6724,Z2959,Z2959⟩⟩,⟨⟨Z551,Z4190,(R (R Z7807 u64 64) u104 104),Z551⟩,⟨Z1500,Z5283,Z1500,Z1500⟩,⟨(R Z2456 u64 64),Z6092,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R (R Z3078 u28 28) u64 64),Z6869,(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨Z927,Z4491,Z927,Z927⟩,⟨(R u103 Z1796 103),Z5427,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2640,(R Z6358 u28 28),Z2640,Z2640⟩,⟨Z3296,Z7158,Z3296,Z3296⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3596,(R Z7513 u28 28),(R u1 Z36 1)⟩,⟨(R (R Z1197 u83 83) u88 88),(R (R Z5103 u14 14) u78 78),(R (R Z1197 u83 83) u88 88),(R (R Z1197 u83 83) u88 88)⟩,⟨(R u106 Z2166 106),Z5668,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z2815,(R Z6610 u104 104),Z2815,Z2815⟩⟩,⟨⟨Z300,Z3868,(R Z7699 u28 28),Z300⟩,⟨Z1405,(R (R Z5192 u14 14) u78 78),Z1405,Z1405⟩,⟨(R u45 Z2298 45),Z5960,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u106 Z2989 106),(R Z6768 u28 28),(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z4246,Z7846,(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R u29 Z1555 29),Z5317,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2505 49),Z6144,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3095,(R Z6951 u104 104),Z3095,Z3095⟩⟩,⟨⟨Z993,Z4582,Z993,Z993⟩,⟨Z1835,Z5472,Z1835,Z1835⟩,⟨Z2662,Z6394,Z2662,Z2662⟩,⟨Z3312,(R (R Z7247 u28 28) u64 64),Z3312,Z3312⟩⟩⟩,⟨⟨⟨Z88,Z3677,(R Z7540 u104 104),Z88⟩,⟨(R u24 (R Z1227 u8 8) 24),(R (R Z5123 u14 14) u78 78),(R u24 (R Z1227 u8 8) 24),(R u24 (R Z1227 u8 8) 24)⟩,⟨Z2199,Z5705,Z2199,Z2199⟩,⟨Z2835,Z6642,Z2835,Z2835⟩⟩,⟨⟨(R u103 Z344 103),(R (R Z4123 u14 14) u78 78),(R Z7720 u28 28),(R u103 Z344 103)⟩,⟨Z1457,Z5217,Z1457,Z1457⟩,⟨(R u109 Z2323 109),Z6010,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3026,(R (R Z6810 u83 83) u104 104),Z3026,Z3026⟩⟩,⟨⟨(R u80 Z755 80),Z4322,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1593 93),Z5352,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2527 49),(R Z6192 u28 28),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7021 u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z1039 u83 83),Z4702,(R Z1039 u83 83),(R Z1039 u83 83)⟩,⟨Z1871,Z5531,Z1871,Z1871⟩,⟨Z2678,(R Z6432 u83 83),Z2678,Z2678⟩,⟨Z3351,Z7313,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3762,(R Z7565 u64 64),(R u65 Z129 65)⟩,⟨(R Z1329 u28 28),(R (R Z5143 u14 14) u78 78),(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨Z2231,Z5747,Z2231,Z2231⟩,⟨(R Z2888 u88 88),Z6676,(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨Z455,(R (R Z4154 u14 14) u78 78),Z7776,Z455⟩,⟨(R u93 Z1484 93),Z5248,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2383 45),(R Z6052 u83 83),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3046,Z6850,Z3046,Z3046⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4402,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u106 (R u98 Z1749 98) 106),Z5378,(R u106 (R u98 Z1749 98) 106),(R u106 (R u98 Z1749 98) 106)⟩,⟨(R u49 Z2578 49),(R Z6252 u28 28),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨(R Z3234 u64 64),(R (R Z7099 u83 83) u104 104),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u24 Z1107 24),(R (R Z5067 u14 14) u78 78),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R Z1974 u104 104),Z5574,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2750,(R Z6518 u28 28),Z2750,Z2750⟩,⟨Z3460,(R (R Z7352 u28 28) u64 64),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3559,(R Z7396 u64 64),(R u65 Z19 65)⟩,⟨(R u24 Z1151 24),(R (R Z5089 u14 14) u78 78),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R (R Z2054 u8 8) u39 39),Z5622,(R (R Z2054 u8 8) u39 39),(R (R Z2054 u8 8) u39 39)⟩,⟨Z2780,Z6588,Z2780,Z2780⟩⟩,⟨⟨Z247,Z3847,(R Z7613 u83 83),Z247⟩,⟨Z1380,(R (R Z5180 u14 14) u78 78),Z1380,Z1380⟩,⟨(R u106 Z2269 106),Z5861,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z2973,(R Z6740 u104 104),Z2973,Z2973⟩⟩,⟨⟨Z557,Z4206,(R (R Z7811 u64 64) u104 104),Z557⟩,⟨(R u29 Z1505 29),Z5301,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6106,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3083,(R Z6877 u64 64),Z3083,Z3083⟩⟩,⟨⟨Z933,Z4506,Z933,Z933⟩,⟨Z1800,Z5449,Z1800,Z1800⟩,⟨Z2646,(R Z6370 u104 104),Z2646,Z2646⟩,⟨Z3300,(R Z7180 u104 104),Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3616,(R Z7517 u28 28),(R u1 Z41 1)⟩,⟨(R u24 Z1202 24),(R (R Z5109 u14 14) u78 78),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u106 Z2174 106),Z5676,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u103 Z2819 103),(R Z6618 u104 104),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z3876,(R (R Z7705 u28 28) u104 104),(R (R Z323 u8 8) u39 39)⟩,⟨(R Z1410 u83 83),Z5196,(R Z1410 u83 83),(R Z1410 u83 83)⟩,⟨(R u45 Z2306 45),(R Z5978 u83 83),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2994,Z6773,Z2994,Z2994⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),Z4258,(R (R (R u12 Z590 12) u16 16) u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨(R u29 Z1565 29),Z5326,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2510 113),Z6154,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3099,(R (R Z6960 u28 28) u83 83),Z3099,Z3099⟩⟩,⟨⟨(R u24 Z1001 24),Z4607,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R Z1839 u34 34),Z5495,(R Z1839 u34 34),(R Z1839 u34 34)⟩,⟨Z2666,(R Z6400 u64 64),Z2666,Z2666⟩,⟨Z3316,(R Z7265 u104 104),Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3716,(R Z7544 u104 104),(R u1 Z92 1)⟩,⟨(R u93 Z1281 93),(R (R Z5127 u14 14) u78 78),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2212,Z5713,Z2212,Z2212⟩,⟨(R u24 Z2847 24),(R Z6651 u64 64),(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),(R (R Z4131 u14 14) u78 78),(R Z7725 u28 28),(R u80 (R u72 Z381 72) 80)⟩,⟨(R Z1464 u76 76),Z5221,(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨(R u109 Z2328 109),Z6018,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3031,(R Z6814 u83 83),Z3031,Z3031⟩⟩,⟨⟨Z769,Z4346,Z769,Z769⟩,⟨Z1606,Z5359,Z1606,Z1606⟩,⟨(R u113 Z2550 113),Z6214,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨(R Z3181 u64 64),(R Z7057 u28 28),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u29 Z1044 29),Z4718,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5538,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u49 Z2682 49),(R Z6440 u83 83),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3359,(R Z7319 u64 64),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3771,(R (R Z7582 u28 28) u83 83),(R u12 Z161 12)⟩,⟨Z1344,(R (R Z5147 u14 14) u78 78),Z1344,Z1344⟩,⟨Z2237,Z5759,Z2237,Z2237⟩,⟨(R (R Z2892 u88 88) u104 104),Z6684,(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨(R u106 Z495 106),(R (R Z4167 u14 14) u78 78),(R Z7786 u64 64),(R u106 Z495 106)⟩,⟨(R u93 Z1488 93),Z5257,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2395 45),Z6068,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3050,(R Z6855 u64 64),Z3050,Z3050⟩⟩,⟨⟨Z904,Z4418,Z904,Z904⟩,⟨(R u106 (R u98 Z1753 98) 106),Z5384,(R u106 (R u98 Z1753 98) 106),(R u106 (R u98 Z1753 98) 106)⟩,⟨(R u49 Z2588 49),(R Z6262 u104 104),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3244,(R (R Z7120 u28 28) u104 104),Z3244,Z3244⟩⟩,⟨⟨Z1120,(R (R Z5071 u14 14) u78 78),Z1120,Z1120⟩,⟨(R u103 Z2020 103),Z5579,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨Z2757,(R Z6525 u28 28),Z2757,Z2757⟩,⟨Z3467,(R Z7369 u64 64),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3572,(R (R Z7493 u83 83) u104 104),(R u65 Z24 65)⟩,⟨(R u24 Z1156 24),(R (R Z5093 u14 14) u78 78),(R u24 Z1156 24),(R u24 Z1156 24)⟩,⟨(R u109 (R u106 Z2110 106) 109),Z5646,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨Z2784,Z6596,Z2784,Z2784⟩⟩,⟨⟨(R Z272 u14 14),Z3857,(R (R Z7622 u64 64) u83 83),(R Z272 u14 14)⟩,⟨(R Z1384 u28 28),(R (R Z5184 u14 14) u78 78),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨Z2274,Z5869,Z2274,Z2274⟩,⟨Z2979,Z6744,Z2979,Z2979⟩⟩,⟨⟨(R Z561 u76 76),Z4219,(R Z7822 u64 64),(R Z561 u76 76)⟩,⟨(R u93 Z1528 93),Z5308,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u80 Z2477 80),(R Z6118 u83 83),(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3087,Z6887,Z3087,Z3087⟩⟩,⟨⟨Z957,Z4534,Z957,Z957⟩,⟨(R Z1815 u97 97),Z5453,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2650,Z6378,Z2650,Z2650⟩,⟨Z3304,Z7209,Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3642,(R Z7531 u104 104),(R u65 Z64 65)⟩,⟨(R u24 Z1208 24),(R (R Z5113 u14 14) u78 78),(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨(R u106 Z2178 106),Z5695,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u103 Z2823 103),(R (R Z6626 u64 64) u104 104),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u103 (R u72 Z330 72) 103),Z3881,(R (R Z7710 u28 28) u104 104),(R u103 (R u72 Z330 72) 103)⟩,⟨Z1441,Z5205,Z1441,Z1441⟩,⟨(R u109 Z2315 109),Z5994,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3005,Z6797,Z3005,Z3005⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4274,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1569 29),Z5330,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2515 113),Z6164,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3103,(R (R Z6991 u28 28) u64 64),Z3103,Z3103⟩⟩,⟨⟨(R Z1013 u28 28),Z4678,(R Z1013 u28 28),(R Z1013 u28 28)⟩,⟨Z1852,Z5510,Z1852,Z1852⟩,⟨Z2670,(R Z6416 u83 83),Z2670,Z2670⟩,⟨Z3321,Z7273,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3724,Z7550,(R u1 Z102 1)⟩,⟨(R u93 Z1293 93),(R (R Z5133 u14 14) u78 78),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2218,Z5719,Z2218,Z2218⟩,⟨(R u24 Z2856 24),Z6658,(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨Z406,(R (R Z4138 u14 14) u78 78),(R (R Z7731 u28 28) u64 64),Z406⟩,⟨(R u29 Z1471 29),Z5231,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2337 45),(R Z6028 u64 64),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3035,(R Z6832 u28 28),Z3035,Z3035⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z4362,(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R u80 Z1642 80),Z5363,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u113 (R u98 Z2554 98) 113),Z6228,(R u113 (R u98 Z2554 98) 113),(R u113 (R u98 Z2554 98) 113)⟩,⟨Z3205,(R Z7087 u104 104),Z3205,Z3205⟩⟩,⟨⟨(R u93 Z1076 93),(R (R Z5057 u14 14) u78 78),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1945 u34 34),Z5547,(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨(R u113 Z2719 113),(R (R Z6448 u64 64) u83 83),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3384,(R Z7330 u83 83),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u72 Z179 72),Z3795,(R (R (R Z7587 u28 28) u64 64) u83 83),(R u72 Z179 72)⟩,⟨Z1348,(R (R Z5153 u14 14) u78 78),Z1348,Z1348⟩,⟨Z2241,Z5784,Z2241,Z2241⟩,⟨(R u113 Z2921 113),Z6696,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u12 Z516 12),(R (R Z4174 u14 14) u78 78),(R Z7797 u104 104),(R u12 Z516 12)⟩,⟨(R u93 Z1492 93),Z5268,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2411 109),Z6076,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3055,(R Z6859 u104 104),Z3055,Z3055⟩⟩,⟨⟨Z908,Z4450,Z908,Z908⟩,⟨(R u106 (R u98 Z1758 98) 106),Z5408,(R u106 (R u98 Z1758 98) 106),(R u106 (R u98 Z1758 98) 106)⟩,⟨(R u113 Z2602 113),Z6274,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3260,(R Z7145 u104 104),Z3260,Z3260⟩⟩,⟨⟨Z1138,(R (R Z5075 u14 14) u78 78),Z1138,Z1138⟩,⟨(R (R u103 Z2024 103) u104 104),Z5583,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨Z2768,(R (R Z6530 u28 28) u64 64),Z2768,Z2768⟩,⟨Z3493,(R Z7374 u104 104),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3589,(R Z7497 u83 83),(R u65 Z29 65)⟩,⟨Z1164,(R (R Z5099 u14 14) u78 78),Z1164,Z1164⟩,⟨(R u109 Z2122 109),Z5657,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2796,(R Z6602 u104 104),Z2796,Z2796⟩⟩,⟨⟨(R u72 Z285 72),Z3861,(R Z7630 u83 83),(R u72 Z285 72)⟩,⟨Z1392,(R (R Z5188 u14 14) u78 78),Z1392,Z1392⟩,⟨(R u106 Z2282 106),(R Z5950 u64 64),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z2985,(R Z6756 u104 104),Z2985,Z2985⟩⟩,⟨⟨(R u12 Z567 12),Z4238,Z7834,(R u12 Z567 12)⟩,⟨(R u93 Z1535 93),Z5312,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2491 49),Z6136,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3091,(R Z6921 u28 28),Z3091,Z3091⟩⟩,⟨⟨Z962,Z4567,Z962,Z962⟩,⟨Z1825,Z5463,Z1825,Z1825⟩,⟨Z2654,Z6386,Z2654,Z2654⟩,⟨Z3308,(R (R Z7240 u28 28) u104 104),Z3308,Z3308⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3649,Z7536,(R u98 (R u65 Z68 65) 98)⟩,⟨(R u24 Z1216 24),(R (R Z5117 u14 14) u78 78),(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨(R u106 Z2185 106),Z5701,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u103 Z2830 103),Z6634,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u103 (R u72 Z335 72) 103),Z3885,(R Z7715 u28 28),(R u103 (R u72 Z335 72) 103)⟩,⟨Z1448,Z5210,Z1448,Z1448⟩,⟨(R u109 Z2319 109),Z6002,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3011,Z6801,Z3011,Z3011⟩⟩,⟨⟨(R Z746 u16 16),Z4306,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1583 93),Z5338,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2522,Z6178,Z2522,Z2522⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7009 u104 104),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z1035,Z4690,Z1035,Z1035⟩,⟨(R u98 Z1859 98),Z5522,(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨Z2674,(R Z6424 u83 83),Z2674,Z2674⟩,⟨Z3333,(R Z7307 u83 83),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3758,(R Z7556 u64 64),(R u65 Z116 65)⟩,⟨Z1317,(R (R Z5137 u14 14) u78 78),Z1317,Z1317⟩,⟨Z2223,Z5739,Z2223,Z2223⟩,⟨Z2868,(R Z6670 u64 64),Z2868,Z2868⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4146 u14 14) u78 78),(R Z7772 u104 104),(R u65 Z434 65)⟩,⟨(R u29 Z1476 29),Z5242,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 (R u106 Z2360 106) 109),Z6038,(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,⟨Z3042,(R Z6837 u28 28),Z3042,Z3042⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4378,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1654 u88 88),Z5369,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 (R u98 Z2558 98) 113),(R Z6242 u83 83),(R u113 (R u98 Z2558 98) 113),(R u113 (R u98 Z2558 98) 113)⟩,⟨Z3209,Z7091,Z3209,Z3209⟩⟩,⟨⟨Z1091,(R (R Z5061 u14 14) u78 78),Z1091,Z1091⟩,⟨(R u98 Z1957 98),Z5557,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨Z2734,(R Z6508 u28 28),Z2734,Z2734⟩,⟨Z3432,(R Z7346 u28 28),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3818,(R (R Z7605 u83 83) u104 104),(R u1 Z195 1)⟩,⟨Z1356,(R (R Z5159 u14 14) u78 78),Z1356,Z1356⟩,⟨(R u12 Z2249 12),Z5804,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u113 Z2939 113),(R Z6708 u64 64),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z524,(R (R Z4182 u14 14) u78 78),(R Z7801 u104 104),Z524⟩,⟨(R u93 Z1496 93),Z5276,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6084,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨(R (R Z3074 u28 28) u64 64),Z6863,(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨Z923,Z4466,Z923,Z923⟩,⟨(R Z1787 u39 39),Z5420,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2613 113),(R Z6290 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3292,(R Z7149 u104 104),Z3292,Z3292⟩⟩,⟨⟨(R Z1142 u88 88),(R (R Z5079 u14 14) u78 78),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R (R u103 Z2028 103) u104 104),Z5587,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨Z2772,(R Z6572 u104 104),Z2772,Z2772⟩,⟨Z3501,Z7378,Z3501,Z3501⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3545,Z7390,(R u1 Z7 1)⟩,⟨(R Z1147 u88 88),(R (R Z5086 u14 14) u78 78),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2047,Z5605,Z2047,Z2047⟩,⟨Z2777,Z6582,Z2777,Z2777⟩⟩,⟨⟨(R u65 Z233 65),Z3825,(R (R Z7610 u83 83) u104 104),(R u65 Z233 65)⟩,⟨Z1375,(R (R Z5164 u14 14) u78 78),Z1375,Z1375⟩,⟨(R u12 Z2260 12),Z5815,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z2964,(R Z6730 u64 64),Z2964,Z2964⟩⟩,⟨⟨Z554,Z4194,(R Z7808 u104 104),Z554⟩,⟨(R u29 Z1501 29),Z5284,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R Z2457 u16 16),Z6094,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3079,(R Z6873 u64 64),Z3079,Z3079⟩⟩,⟨⟨Z929,Z4494,Z929,Z929⟩,⟨(R u103 Z1797 103),Z5428,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2642,(R Z6360 u28 28),Z2642,Z2642⟩,⟨Z3297,Z7165,Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3613,(R (R Z7514 u28 28) u104 104),(R u1 Z37 1)⟩,⟨(R Z1198 u88 88),(R (R Z5104 u14 14) u78 78),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u106 (R u98 Z2170 98) 106),Z5669,(R u106 (R u98 Z2170 98) 106),(R u106 (R u98 Z2170 98) 106)⟩,⟨(R u103 Z2816 103),(R Z6612 u104 104),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z314,Z3873,(R Z7701 u28 28),Z314⟩,⟨(R Z1407 u83 83),Z5193,(R Z1407 u83 83),(R Z1407 u83 83)⟩,⟨(R u45 Z2300 45),Z5968,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2990,Z6770,Z2990,Z2990⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4250,Z7849,(R (R u12 Z587 12) u16 16)⟩,⟨(R u29 Z1556 29),Z5318,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2506 113),Z6146,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3096,Z6952,Z3096,Z3096⟩⟩,⟨⟨(R u24 Z995 24),Z4586,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1836,Z5477,Z1836,Z1836⟩,⟨Z2663,Z6396,Z2663,Z2663⟩,⟨Z3313,(R Z7257 u104 104),Z3313,Z3313⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3689,(R Z7541 u104 104),(R u1 Z89 1)⟩,⟨Z1254,(R (R Z5124 u14 14) u78 78),Z1254,Z1254⟩,⟨Z2209,Z5707,Z2209,Z2209⟩,⟨Z2840,Z6644,Z2840,Z2840⟩⟩,⟨⟨(R u103 Z345 103),(R (R Z4126 u14 14) u78 78),(R Z7721 u28 28),(R u103 Z345 103)⟩,⟨(R Z1460 u76 76),Z5218,(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R u109 Z2324 109),Z6012,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3028,(R Z6811 u83 83),Z3028,Z3028⟩⟩,⟨⟨(R u80 Z756 80),Z4326,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u93 Z1594 93),Z5353,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2529 49),Z6200,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3158,Z7029,Z3158,Z3158⟩⟩,⟨⟨(R (R Z1040 u83 83) u88 88),Z4706,(R (R Z1040 u83 83) u88 88),(R (R Z1040 u83 83) u88 88)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5533,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2679,(R Z6434 u83 83),Z2679,Z2679⟩,⟨Z3352,Z7314,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R Z139 u83 83),Z3763,(R (R Z7579 u28 28) u83 83),(R Z139 u83 83)⟩,⟨Z1335,(R (R Z5144 u14 14) u78 78),Z1335,Z1335⟩,⟨Z2233,Z5749,Z2233,Z2233⟩,⟨(R (R Z2889 u88 88) u104 104),Z6678,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨Z459,(R (R Z4155 u14 14) u78 78),Z7777,Z459⟩,⟨(R u93 Z1485 93),Z5254,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2385 45),(R Z6058 u28 28),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3047,Z6851,Z3047,Z3047⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4406,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u98 Z1750 98),Z5379,(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨(R u49 Z2579 49),Z6258,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨(R Z3235 u64 64),(R Z7100 u83 83),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u24 Z1108 24),(R (R Z5068 u14 14) u78 78),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u103 Z2015 103),Z5575,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2751,(R Z6520 u28 28),Z2751,Z2751⟩,⟨Z3462,(R Z7362 u104 104),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3563,(R Z7397 u64 64),(R u65 Z20 65)⟩,⟨(R u24 Z1152 24),(R (R Z5090 u14 14) u78 78),(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨(R (R Z2055 u8 8) u39 39),Z5638,(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨Z2781,Z6590,Z2781,Z2781⟩⟩,⟨⟨(R (R Z268 u8 8) u14 14),Z3854,(R Z7614 u83 83),(R (R Z268 u8 8) u14 14)⟩,⟨(R Z1381 u28 28),(R (R Z5181 u14 14) u78 78),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u106 Z2270 106),Z5863,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u106 Z2975 106),Z6741,(R u106 Z2975 106),(R u106 Z2975 106)⟩⟩,⟨⟨Z558,Z4210,(R (R Z7814 u64 64) u104 104),Z558⟩,⟨(R u29 Z1507 29),Z5302,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R (R Z2461 u16 16) u64 64),Z6108,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3084,(R Z6880 u64 64),Z3084,Z3084⟩⟩,⟨⟨Z934,Z4510,Z934,Z934⟩,⟨(R u103 Z1808 103),Z5450,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2647,(R Z6372 u104 104),Z2647,Z2647⟩,⟨Z3301,(R Z7204 u28 28),Z3301,Z3301⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3618,(R Z7519 u28 28),(R u1 Z43 1)⟩,⟨(R u24 Z1203 24),(R (R Z5110 u14 14) u78 78),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u106 Z2175 106),Z5677,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨Z2820,(R Z6620 u104 104),Z2820,Z2820⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z3878,(R (R Z7706 u28 28) u104 104),(R (R Z325 u8 8) u39 39)⟩,⟨(R Z1411 u83 83),Z5198,(R Z1411 u83 83),(R Z1411 u83 83)⟩,⟨(R u45 Z2312 45),(R Z5980 u83 83),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z2999,Z6774,Z2999,Z2999⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),Z4262,(R (R (R u12 Z591 12) u16 16) u28 28),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨(R u29 Z1566 29),Z5327,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2511 113),Z6156,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3100,(R (R Z6963 u83 83) u104 104),Z3100,Z3100⟩⟩,⟨⟨(R u24 Z1002 24),Z4610,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u98 Z1846 98),Z5503,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨Z2667,(R (R Z6406 u28 28) u83 83),Z2667,Z2667⟩,⟨Z3317,(R Z7267 u104 104),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3718,(R (R Z7545 u64 64) u104 104),(R u1 Z99 1)⟩,⟨(R u93 Z1286 93),(R (R Z5128 u14 14) u78 78),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2213,Z5714,Z2213,Z2213⟩,⟨(R u24 Z2850 24),(R Z6652 u64 64),(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),(R (R Z4134 u14 14) u78 78),(R (R Z7726 u28 28) u64 64),(R u80 (R u72 Z384 72) 80)⟩,⟨(R Z1465 u76 76),Z5223,(R Z1465 u76 76),(R Z1465 u76 76)⟩,⟨Z2329,Z6020,Z2329,Z2329⟩,⟨Z3032,(R (R Z6817 u64 64) u83 83),Z3032,Z3032⟩⟩,⟨⟨Z776,Z4350,Z776,Z776⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z5360,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u113 (R u98 Z2551 98) 113),Z6216,(R u113 (R u98 Z2551 98) 113),(R u113 (R u98 Z2551 98) 113)⟩,⟨(R Z3182 u64 64),(R Z7082 u83 83),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u29 Z1050 29),Z4722,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5540,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u113 Z2708 113),(R Z6444 u83 83),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3373,(R (R Z7321 u28 28) u83 83),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3774,(R (R Z7584 u28 28) u83 83),(R Z164 u8 8)⟩,⟨Z1345,(R (R Z5148 u14 14) u78 78),Z1345,Z1345⟩,⟨Z2238,Z5775,Z2238,Z2238⟩,⟨Z2893,(R Z6688 u64 64),Z2893,Z2893⟩⟩,⟨⟨(R u106 Z505 106),(R (R Z4169 u14 14) u78 78),Z7789,(R u106 Z505 106)⟩,⟨(R u93 Z1489 93),Z5259,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2398 45),(R Z6070 u104 104),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3051,(R Z6856 u104 104),Z3051,Z3051⟩⟩,⟨⟨Z905,Z4422,Z905,Z905⟩,⟨(R u98 Z1754 98),Z5404,(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨(R u49 Z2589 49),(R Z6263 u104 104),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3245,(R Z7126 u28 28),Z3245,Z3245⟩⟩,⟨⟨Z1127,(R (R Z5072 u14 14) u78 78),Z1127,Z1127⟩,⟨(R u103 Z2021 103),Z5580,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2762,(R Z6526 u28 28),Z2762,Z2762⟩,⟨Z3488,(R Z7370 u104 104),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3574,(R Z7494 u83 83),(R u65 Z25 65)⟩,⟨(R u24 Z1158 24),(R (R Z5096 u14 14) u78 78),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u109 (R u106 Z2115 106) 109),Z5647,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨Z2785,(R Z6598 u64 64),Z2785,Z2785⟩⟩,⟨⟨(R (R Z273 u8 8) u14 14),Z3858,(R Z7625 u83 83),(R (R Z273 u8 8) u14 14)⟩,⟨(R Z1385 u28 28),(R (R Z5185 u14 14) u78 78),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2276,Z5870,Z2276,Z2276⟩,⟨(R u106 Z2982 106),(R Z6747 u64 64),(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨(R Z562 u76 76),Z4229,Z7825,(R Z562 u76 76)⟩,⟨(R u93 Z1530 93),Z5309,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u80 Z2480 80),(R Z6120 u83 83),(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨Z3088,(R Z6893 u104 104),Z3088,Z3088⟩⟩,⟨⟨Z958,Z4538,Z958,Z958⟩,⟨Z1818,Z5454,Z1818,Z1818⟩,⟨Z2651,Z6380,Z2651,Z2651⟩,⟨Z3305,Z7210,Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3644,Z7532,(R u98 (R u65 Z65 65) 98)⟩,⟨(R u24 Z1210 24),(R (R Z5114 u14 14) u78 78),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨(R u106 (R u98 Z2179 98) 106),Z5696,(R u106 (R u98 Z2179 98) 106),(R u106 (R u98 Z2179 98) 106)⟩,⟨(R u103 Z2827 103),(R (R Z6628 u64 64) u104 104),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u72 Z332 72),Z3882,(R (R (R Z7711 u28 28) u64 64) u104 104),(R u72 Z332 72)⟩,⟨Z1443,Z5206,Z1443,Z1443⟩,⟨(R u109 Z2316 109),Z5996,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3006,(R Z6798 u104 104),Z3006,Z3006⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4294,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1580 93),Z5335,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2517 113),(R Z6166 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3104,(R Z7001 u104 104),Z3104,Z3104⟩⟩,⟨⟨Z1029,Z4679,Z1029,Z1029⟩,⟨Z1853,Z5516,Z1853,Z1853⟩,⟨Z2671,(R (R Z6418 u83 83) u104 104),Z2671,Z2671⟩,⟨Z3325,Z7278,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3733,Z7552,(R u1 Z103 1)⟩,⟨(R u93 Z1299 93),(R (R Z5134 u14 14) u78 78),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2219,Z5721,Z2219,Z2219⟩,⟨(R u24 Z2859 24),Z6660,(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4139 u14 14) u78 78),(R Z7769 u104 104),(R u1 Z408 1)⟩,⟨(R u29 Z1472 29),Z5232,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 (R u106 Z2356 106) 109),Z6030,(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨Z3037,(R Z6833 u28 28),Z3037,Z3037⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u78 78) 80),Z4366,(R u80 (R (R Z826 u76 76) u78 78) 80),(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,⟨(R u80 Z1644 80),Z5364,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2555 113),(R Z6230 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3206,Z7088,Z3206,Z3206⟩⟩,⟨⟨(R u93 Z1077 93),(R (R Z5058 u14 14) u78 78),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1948,Z5548,Z1948,Z1948⟩,⟨(R u113 Z2720 113),(R Z6500 u28 28),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3385,(R (R Z7331 u64 64) u83 83),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u72 Z180 72),Z3799,(R (R Z7597 u83 83) u104 104),(R u72 Z180 72)⟩,⟨Z1349,(R (R Z5154 u14 14) u78 78),Z1349,Z1349⟩,⟨Z2242,Z5785,Z2242,Z2242⟩,⟨(R u113 Z2927 113),(R Z6700 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u12 Z518 12),(R (R Z4175 u14 14) u78 78),(R Z7798 u104 104),(R u12 Z518 12)⟩,⟨(R u93 Z1493 93),Z5271,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6078,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3060,(R Z6860 u104 104),Z3060,Z3060⟩⟩,⟨⟨Z920,Z4454,Z920,Z920⟩,⟨(R u98 (R Z1761 u97 97) 98),Z5411,(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,⟨(R u113 Z2603 113),Z6278,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3261,(R Z7146 u104 104),Z3261,Z3261⟩⟩,⟨⟨Z1139,(R (R Z5076 u14 14) u78 78),Z1139,Z1139⟩,⟨(R (R u103 Z2025 103) u104 104),Z5584,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨Z2769,(R (R Z6531 u28 28) u64 64),Z2769,Z2769⟩,⟨Z3495,(R Z7375 u104 104),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3591,(R Z7498 u83 83),(R u65 Z31 65)⟩,⟨Z1167,(R (R Z5100 u14 14) u78 78),Z1167,Z1167⟩,⟨(R u109 Z2128 109),Z5659,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2802,(R Z6604 u104 104),Z2802,Z2802⟩⟩,⟨⟨(R u72 Z286 72),Z3863,(R (R Z7631 u64 64) u83 83),(R u72 Z286 72)⟩,⟨Z1393,(R (R Z5189 u14 14) u78 78),Z1393,Z1393⟩,⟨Z2285,Z5954,Z2285,Z2285⟩,⟨(R u106 Z2986 106),Z6758,(R u106 Z2986 106),(R u106 Z2986 106)⟩⟩,⟨⟨(R u12 Z569 12),Z4239,Z7835,(R u12 Z569 12)⟩,⟨(R Z1552 u78 78),Z5313,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u49 Z2492 49),(R Z6138 u104 104),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3092,(R Z6946 u83 83),Z3092,Z3092⟩⟩,⟨⟨Z989,Z4570,Z989,Z989⟩,⟨Z1826,Z5464,Z1826,Z1826⟩,⟨Z2659,Z6388,Z2659,Z2659⟩,⟨Z3309,(R Z7241 u28 28),Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3651,Z7537,(R u65 Z69 65)⟩,⟨(R u24 Z1219 24),(R (R Z5118 u14 14) u78 78),(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨Z2189,Z5702,Z2189,Z2189⟩,⟨Z2831,Z6636,Z2831,Z2831⟩⟩,⟨⟨(R u103 (R u72 Z336 72) 103),Z3886,(R Z7716 u28 28),(R u103 (R u72 Z336 72) 103)⟩,⟨Z1450,Z5212,Z1450,Z1450⟩,⟨(R u109 Z2320 109),Z6004,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3016,(R Z6805 u64 64),Z3016,Z3016⟩⟩,⟨⟨(R Z747 u16 16),Z4310,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1590 93),Z5339,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2523 49),(R Z6182 u83 83),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7010 u104 104),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R (R Z1036 u83 83) u88 88),Z4691,(R (R Z1036 u83 83) u88 88),(R (R Z1036 u83 83) u88 88)⟩,⟨(R u98 Z1860 98),Z5527,(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨Z2675,(R Z6426 u83 83),Z2675,Z2675⟩,⟨Z3335,(R Z7309 u28 28),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3759,Z7559,(R u65 Z118 65)⟩,⟨Z1324,(R (R Z5138 u14 14) u78 78),Z1324,Z1324⟩,⟨Z2224,Z5740,Z2224,Z2224⟩,⟨Z2871,(R Z6672 u64 64),Z2871,Z2871⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4147 u14 14) u78 78),(R Z7773 u104 104),(R u65 Z440 65)⟩,⟨(R u29 Z1477 29),Z5243,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 (R u106 Z2361 106) 109),Z6046,(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,⟨Z3043,(R (R Z6838 u28 28) u64 64),Z3043,Z3043⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4382,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5370,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2575,(R Z6244 u83 83),Z2575,Z2575⟩,⟨Z3211,Z7092,Z3211,Z3211⟩⟩,⟨⟨Z1095,(R (R Z5062 u14 14) u78 78),Z1095,Z1095⟩,⟨(R u98 Z1967 98),Z5558,(R u98 Z1967 98),(R u98 Z1967 98)⟩,⟨Z2742,(R Z6512 u28 28),Z2742,Z2742⟩,⟨Z3434,(R Z7347 u28 28),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3820,(R (R Z7606 u83 83) u104 104),(R u65 Z221 65)⟩,⟨Z1357,(R (R Z5160 u14 14) u78 78),Z1357,Z1357⟩,⟨Z2250,Z5811,Z2250,Z2250⟩,⟨Z2942,(R Z6712 u64 64),Z2942,Z2942⟩⟩,⟨⟨Z528,(R (R Z4183 u14 14) u78 78),(R (R Z7802 u64 64) u104 104),Z528⟩,⟨(R u93 Z1497 93),Z5279,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6086,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨(R (R Z3075 u28 28) u64 64),Z6864,(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨Z924,Z4470,Z924,Z924⟩,⟨(R Z1788 u39 39),Z5421,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2615 113),(R Z6292 u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3293,(R (R Z7151 u64 64) u104 104),Z3293,Z3293⟩⟩,⟨⟨(R Z1143 u88 88),(R (R Z5082 u14 14) u78 78),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u103 Z2029 103),Z5593,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2773,Z6574,Z2773,Z2773⟩,⟨Z3505,Z7379,Z3505,Z3505⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41305 ok41305)
