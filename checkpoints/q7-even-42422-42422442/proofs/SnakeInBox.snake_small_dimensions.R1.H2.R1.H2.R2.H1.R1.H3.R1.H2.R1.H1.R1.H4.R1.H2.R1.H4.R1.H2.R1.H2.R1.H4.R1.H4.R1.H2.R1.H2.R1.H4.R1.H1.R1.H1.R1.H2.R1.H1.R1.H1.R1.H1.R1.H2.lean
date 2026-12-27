import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s23052 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 89620801110044) (lf 57349) (lf 57349)) (node (lf 7583686673) (lf 117660629778496) (lf 7583686673) (lf 7583686673)) (node (lf 1761367) (lf 1098986071620747332) (lf 1761367) (lf 1761367)) (lf 66528440295513)) (node (node (lf 42333143965709) (lf 1080963977066709046) (lf 42333143965709) (lf 42333143965709)) (node (lf 35737953558581) (lf 100060658843676) (lf 35737953558581) (lf 35737953558581)) (node (lf 15101305045) (lf 8560262102494514708488) (lf 15101305045) (lf 15101305045)) (lf 3211543)) (node (node (lf 10182981046450943836164) (lf 783705503086903312) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12953575583) (lf 7896017207143898185774) (lf 12953575583) (lf 12953575583)) (node (lf 16443547813) (lf 9076861023945032040484) (lf 16443547813) (lf 16443547813)) (lf 3440987)) (node (node (lf 319525) (lf 983068) (lf 319525) (lf 319525)) (node (lf 127557845983428) (lf 1130493675819008012) (lf 127557845983428) (lf 127557845983428)) (node (lf 16040911023) (lf 1153055659521900632) (lf 16040911023) (lf 16040911023)) (lf 1080953530431176720))) (node (node (node (lf 1335443) (lf 13087260700) (lf 1335443) (lf 1335443)) (node (lf 16308936883) (lf 15033172044) (lf 16308936883) (lf 16308936883)) (node (lf 66526426882133) (lf 127553751547984) (lf 66526426882133) (lf 66526426882133)) (lf 14020088513050138345532)) (node (node (lf 25840603750407) (lf 116559171977292) (lf 25840603750407) (lf 25840603750407)) (node (lf 499763) (lf 6715389548831227346974) (lf 499763) (lf 499763)) (node (lf 1826975) (lf 8707836057283482812428) (lf 1826975) (lf 1826975)) (lf 3326247)) (node (node (lf 118208171532435) (lf 7822194185559232315408) (lf 118208171532435) (lf 118208171532435)) (node (lf 680003) (lf 963869284357554228) (lf 680003) (lf 680003)) (node (lf 132506789404873) (lf 972878680488017976) (lf 132506789404873) (lf 132506789404873)) (lf 3359083)) (node (node (lf 1400875) (lf 10604232734) (lf 1400875) (lf 1400875)) (node (lf 100344827885064449117683724) (lf 140754333843470) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 1153054011731837160) (lf 13087522846))) (node (node (node (lf 13221666949) (lf 107212987940894) (lf 13221666949) (lf 13221666949)) (node (lf 134702322573477) (lf 131956428636256) (lf 134702322573477) (lf 134702322573477)) (node (lf 123159866671304) (lf 1152999579059339272) (lf 123159866671304) (lf 123159866671304)) (lf 141303419248833)) (node (node (lf 10671480967) (lf 117658683899990) (lf 10671480967) (lf 10671480967)) (node (lf 1400987) (lf 9297942726354516951070) (lf 1400987) (lf 1400987)) (node (lf 1153045214564942040) (lf 738671708118220820) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3547567)) (node (node (lf 10478164998020038606860) (lf 7379517363785671557136) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 954873085387358340) (lf 117656200593484) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 68726792478765) (lf 1107993268392165444) (lf 68726792478765) (lf 68726792478765)) (lf 3391869)) (node (node (lf 130303739076749) (lf 105564793733166) (lf 130303739076749) (lf 130303739076749)) (node (lf 62128917192777) (lf 1130537657895387172) (lf 62128917192777) (lf 62128917192777)) (lf 68727597867093) (lf 12885450816))) (node (node (node (lf 110510650499205) (lf 94568939765804) (lf 110510650499205) (lf 110510650499205)) (node (lf 65424767508503) (lf 86869874556956) (lf 65424767508503) (lf 65424767508503)) (node (lf 1728715) (lf 140746615472136) (lf 1728715) (lf 1728715)) (lf 3482023)) (node (node (lf 9731940489) (lf 86871082516496) (lf 9731940489) (lf 9731940489)) (node (lf 12685058221) (lf 8855220876281263800364) (lf 12685058221) (lf 12685058221)) (node (lf 1990851) (lf 140748494520356) (lf 1990851) (lf 1990851)) (lf 3490125)) (node (node (lf 123158188507280) (lf 1080943083460100112) (lf 123158188507280) (lf 123158188507280)) (node (lf 57730333745223) (lf 882790748243132424) (lf 57730333745223) (lf 57730333745223)) (node (lf 1080994218402152620) (lf 140751984590918) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 79169333723152)) (node (node (lf 131404458745999) (lf 12080578612) (lf 131404458745999) (lf 131404458745999)) (node (lf 64327403610181) (lf 17181925414) (lf 64327403610181) (lf 64327403610181)) (lf 1135041811574325428) (lf 16107044899)))) (node (node (node (node (lf 1106053) (lf 107214061027356) (lf 1106053) (lf 1106053)) (node (lf 4362444817) (lf 138551351017536) (lf 4362444817) (lf 4362444817)) (node (lf 65426915254295) (lf 10402529350) (lf 65426915254295) (lf 65426915254295)) (lf 66527500640313)) (node (node (lf 81000834017446539126980612) (lf 107215269232704) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 66524816023607) (lf 109956263641116) (lf 66524816023607) (lf 66524816023607)) (node (lf 1826911) (lf 9076861008551869251592) (lf 1826911) (lf 1826911)) (lf 3440925)) (node (node (lf 98966046916740) (lf 1134986279256293392) (lf 98966046916740) (lf 98966046916740)) (node (lf 864796144030826654) (lf 819750798149206062) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 7047274567) (lf 972878680487821350) (lf 7047274567) (lf 7047274567)) (lf 3318163)) (node (node (lf 319497) (lf 95668115193886) (lf 319497) (lf 319497)) (node (lf 1663051) (lf 1130511268005314572) (lf 1663051) (lf 1663051)) (node (lf 7584211049) (lf 9076897092324469669996) (lf 7584211049) (lf 7584211049)) (lf 107212048367632))) (node (node (node (lf 872488965) (lf 900806791725080606) (lf 872488965) (lf 872488965)) (node (lf 1482805) (lf 1032268) (lf 1482805) (lf 1482805)) (node (lf 53332287332425) (lf 138005219033168) (lf 53332287332425) (lf 53332287332425)) (lf 9445872513900345131196)) (node (node (lf 9961448981879765196806) (lf 123158389325900) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 94905178124558540946620442) (lf 7895981169550786134046) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 12986944728738600517712) (lf 6789140487533087719438) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3424565)) (node (node (lf 819742003734659206) (lf 774698309201002512) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1613893) (lf 1080963973643862070) (lf 1613893) (lf 1613893)) (node (lf 128108541542600) (lf 140749837041720) (lf 128108541542600) (lf 128108541542600)) (lf 3244399)) (node (node (lf 15772000427) (lf 105564659515436) (lf 15772000427) (lf 15772000427)) (node (lf 15973728458) (lf 1130531059751780372) (lf 15973728458) (lf 15973728458)) (lf 140753663525096) (lf 11677319203))) (node (node (node (lf 1543626759) (lf 864785697394393132) (lf 1543626759) (lf 1543626759)) (node (lf 134702591025317) (lf 16107110512) (lf 134702591025317) (lf 134702591025317)) (node (lf 778315) (lf 6789140484234552836104) (lf 778315) (lf 778315)) (lf 141303352131776)) (node (node (lf 1140973581) (lf 131949449314371) (lf 1140973581) (lf 1140973581)) (node (lf 4362575925) (lf 900806794946347038) (lf 4362575925) (lf 4362575925)) (node (lf 1892581) (lf 9076861015148939018260) (lf 1892581) (lf 1892581)) (lf 3293509)) (node (node (lf 10551960982613777399822) (lf 8855337954478412857360) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 56630687899719) (lf 963886876946251860) (lf 56630687899719) (lf 56630687899719)) (node (lf 68726792429645) (lf 1153040265016705092) (lf 68726792429645) (lf 68726792429645)) (lf 3506557)) (node (node (lf 1062952877763674252) (lf 117659421818926) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 12396716465226405969936) (lf 138001057775654) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 68727329169461) (lf 622627))) (node (node (node (lf 109960827576454) (lf 95668451344430) (lf 109960827576454) (lf 109960827576454)) (node (lf 93696104730989123407855638) (lf 94563100622876) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9224371956932425629850) (lf 8560117987306438590472) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3178761)) (node (node (lf 3422724115) (lf 100065222246416) (lf 3422724115) (lf 3422724115)) (node (lf 4362592311) (lf 819749698637578284) (lf 4362592311) (lf 4362592311)) (node (lf 7047258181) (lf 8560118002699601379364) (lf 7047258181) (lf 7047258181)) (lf 3244369)) (node (node (lf 417827) (lf 10603446300) (lf 417827) (lf 417827)) (node (lf 57729796874309) (lf 85221278613512) (lf 57729796874309) (lf 57729796874309)) (node (lf 1957999) (lf 1071975465952673872) (lf 1957999) (lf 1957999)) (lf 774708755769425936)) (node (node (lf 1071961176664260750) (lf 109963377180726) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 102762974726248130400632900) (lf 1130537659237564472) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 66528440148023) (lf 983075)))) (node (node (node (node (lf 1597573) (lf 116553870237724) (lf 1597573) (lf 1597573)) (node (lf 925761) (lf 117661166649416) (lf 925761) (lf 925761)) (node (lf 1108007568621101266) (lf 138003205521478) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 1040507)) (node (node (lf 79174300680324) (lf 963880284506996808) (lf 79174300680324) (lf 79174300680324)) (node (lf 8120639541) (lf 117653516156956) (lf 8120639541) (lf 8120639541)) (node (lf 8523604055) (lf 738667310071709708) (lf 8523604055) (lf 8523604055)) (lf 3359007)) (node (node (lf 116560313360516) (lf 6715326490739862650896) (lf 116560313360516) (lf 116560313360516)) (node (lf 17248559295) (lf 963865983540887598) (lf 17248559295) (lf 17248559295)) (node (lf 7986798631) (lf 118753162035238) (lf 7986798631) (lf 7986798631)) (lf 3473761)) (node (node (lf 7046750217) (lf 109961766567966) (lf 7046750217) (lf 7046750217)) (node (lf 1663115) (lf 1130531059214909452) (lf 1663115) (lf 1663115)) (lf 7584194641) (lf 89619862372368))) (node (node (node (lf 9463472261) (lf 963877533244899358) (lf 9463472261) (lf 9463472261)) (node (lf 64325255864357) (lf 14228062292) (lf 64325255864357) (lf 64325255864357)) (node (lf 12691900403601495457864) (lf 1130533264412213352) (lf 12691900403601495457864) (lf 12691900403601495457864)) (lf 14093884496544902529118)) (node (node (lf 96216999387271) (lf 13087260748) (lf 96216999387271) (lf 96216999387271)) (node (lf 1548443) (lf 774706005782396958) (lf 1548443) (lf 1548443)) (node (lf 1585320401323098192) (lf 9076626824669780443150) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3391803)) (node (node (lf 963870386419851398) (lf 8855220860888101011472) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 97926090784102505085681668) (lf 1135012667535753280) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 109412288176133265261412394) (lf 1153055657374416952) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3482023)) (node (node (lf 1417261) (lf 117659287601196) (lf 1417261) (lf 1417261)) (node (lf 15973728398) (lf 1130504672546062372) (lf 15973728398) (lf 15973728398)) (lf 16577896691) (lf 12080021539))) (node (node (node (lf 4765048839) (lf 963864889196724268) (lf 4765048839) (lf 4765048839)) (node (lf 6936804533563976614036) (lf 1032312) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1810643) (lf 9002749773083725561864) (lf 1810643) (lf 1810643)) (lf 3227907)) (node (node (lf 1140957193) (lf 131949851967555) (lf 1140957193) (lf 1140957193)) (node (lf 4094074909) (lf 86869874933790) (lf 4094074909) (lf 4094074909)) (node (lf 1876131) (lf 9076861016248450646038) (lf 1876131) (lf 1876131)) (lf 3260743)) (node (node (lf 8191210140077751713934) (lf 963849490866470928) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1646665) (lf 117656200872022) (lf 1646665) (lf 1646665)) (node (lf 132507057873069) (lf 1153051260133146692) (lf 132507057873069) (lf 132507057873069)) (lf 3408255)) (node (node (lf 3154468903) (lf 138550143057966) (lf 3154468903) (lf 3154468903)) (node (lf 14430150867) (lf 16844980262) (lf 14430150867) (lf 14430150867)) (lf 139104664461525) (lf 14227767363))) (node (node (node (lf 11476770955) (lf 95668451393582) (lf 11476770955) (lf 11476770955)) (node (lf 135802102669463) (lf 1135001672419213340) (lf 135802102669463) (lf 135802102669463)) (node (lf 8389402717) (lf 7969876220142187741192) (lf 8389402717) (lf 8389402717)) (lf 3211535)) (node (node (lf 12013723795) (lf 116557896908816) (lf 12013723795) (lf 12013723795)) (node (lf 4228309039) (lf 1008900880974053420) (lf 4228309039) (lf 4228309039)) (node (lf 15906709733) (lf 90165322760228) (lf 15906709733) (lf 15906709733)) (lf 3424597)) (node (node (lf 3557138469) (lf 12214255644) (lf 3557138469) (lf 3557138469)) (node (lf 48933703852041) (lf 1062934733338279944) (lf 48933703852041) (lf 48933703852041)) (node (lf 69826438291503) (lf 1108013059601662032) (lf 69826438291503) (lf 69826438291503)) (lf 819744752043212816)) (node (node (lf 4362461229) (lf 123157516910646) (lf 4362461229) (lf 4362461229)) (node (lf 134704738771093) (lf 107762542051396) (lf 134704738771093) (lf 134704738771093)) (lf 135805189939383) (lf 16912449571)))) (node (node (node (node (lf 1597575) (lf 13087211548) (lf 1597575) (lf 1597575)) (node (lf 3691421747) (lf 138551887888456) (lf 3691421747) (lf 3691421747)) (node (lf 1108007568621101206) (lf 17181139014) (lf 1108007568621101206) (lf 1108007568621101206)) (lf 2056435)) (node (node (lf 94567664820356) (lf 1135017065582231619) (lf 94567664820356) (lf 94567664820356)) (node (lf 12416630964) (lf 138546787581980) (lf 12416630964) (lf 12416630964)) (node (lf 1843423) (lf 1153029266142167052) (lf 1843423) (lf 1843423)) (lf 3522847)) (node (node (lf 47830836371463) (lf 6420241635954756255760) (lf 47830836371463) (lf 47830836371463)) (node (lf 1153027620231151800) (lf 8855446057362144362542) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16577847527) (lf 1108015258624950310) (lf 16577847527) (lf 16577847527)) (lf 3228003)) (node (node (lf 3825508361) (lf 123155906297886) (lf 3825508361) (lf 3825508361)) (node (lf 59928820162573) (lf 140754333827084) (lf 59928820162573) (lf 59928820162573)) (lf 141303419363565) (lf 548892))) (node (node (node (lf 10000375941) (lf 1134996726899245086) (lf 10000375941) (lf 10000375941)) (node (lf 93091568025198314593222676) (lf 131955757547606) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 123709622493385) (lf 140754334679156) (lf 123709622493385) (lf 123709622493385)) (lf 115457101795695841518534718)) (node (node (lf 11745239183) (lf 1135023667417153620) (lf 11745239183) (lf 11745239183)) (node (lf 2056383) (lf 7379481342685233922078) (lf 2056383) (lf 2056383)) (node (lf 141302345474265) (lf 1153040261392826382) (lf 141302345474265) (lf 141302345474265)) (lf 3375425)) (node (node (lf 1269907) (lf 7822230214356251344912) (lf 1269907) (lf 1269907)) (node (lf 125908377215173) (lf 1135017065716875336) (lf 125908377215173) (lf 125908377215173)) (node (lf 16040943787) (lf 140750642266180) (lf 16040943787) (lf 16040943787)) (lf 3449251)) (node (node (lf 90673421238057828838834188) (lf 138550008840236) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 44535388905489) (lf 1130531060825522212) (lf 44535388905489) (lf 44535388905489)) (lf 9224480056519836713138) (lf 12214362166))) (node (node (node (lf 1122313) (lf 94566053601324) (lf 1122313) (lf 1122313)) (node (lf 9002857884217955877012) (lf 819741997224149020) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1827027) (lf 74772159709192) (lf 1827027) (lf 1827027)) (lf 3318163)) (node (node (lf 10035389073414974177288) (lf 138549404876924) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 8389107741) (lf 8855446048566051340318) (lf 8389107741) (lf 8389107741)) (node (lf 1892515) (lf 972867685371396132) (lf 1892515) (lf 1892515)) (lf 3375437)) (node (node (lf 15101075601) (lf 79173293539344) (lf 15101075601) (lf 15101075601)) (node (lf 40136939708425) (lf 85221278269448) (lf 40136939708425) (lf 40136939708425)) (node (lf 139104396091565) (lf 127550328799302) (lf 139104396091565) (lf 139104396091565)) (lf 9663963152)) (node (node (lf 7449468967) (lf 12080218164) (lf 7449468967) (lf 7449468967)) (node (lf 14430134419) (lf 138004547862566) (lf 14430134419) (lf 14430134419)) (lf 1135041812513980628) (lf 14362894422))) (node (node (node (lf 1155085) (lf 1080971125033140276) (lf 1155085) (lf 1155085)) (node (lf 1107986675685277846) (lf 963865983540641820) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 6241820701) (lf 1044909887320539144) (lf 6241820701) (lf 6241820701)) (lf 3457297)) (node (node (lf 46731190509587) (lf 9664659472) (lf 46731190509587) (lf 46731190509587)) (node (lf 8523341871) (lf 94566456328236) (lf 8523341871) (lf 8523341871)) (node (lf 16443613413) (lf 1071946878650286116) (lf 16443613413) (lf 16443613413)) (lf 3490135)) (node (node (lf 1026919682631049378) (lf 14227767324) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 128107668906181) (lf 140754333794312) (lf 128107668906181) (lf 128107668906181)) (node (lf 16175194343) (lf 140753326932048) (lf 16175194343) (lf 16175194343)) (lf 107212048007184)) (node (node (lf 385041) (lf 12214845494) (lf 385041) (lf 385041)) (node (lf 9003002018649834406036) (lf 1044942876092203076) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 135805122822326) (lf 1032227))))) (node (node (node (node (node (lf 90117) (lf 107212987154460) (lf 90117) (lf 90117)) (node (lf 532525) (lf 123158187999296) (lf 532525) (lf 532525)) (node (lf 65426915254355) (lf 1130537660042870852) (lf 65426915254355) (lf 65426915254355)) (lf 66528440295481)) (node (node (lf 42334217707533) (lf 100066497855542) (lf 42334217707533) (lf 42334217707533)) (node (lf 3825655861) (lf 1135007169977434140) (lf 3825655861) (lf 3825655861)) (node (lf 16980386013) (lf 8707836055084459556872) (lf 16980386013) (lf 16980386013)) (lf 3277079)) (node (node (lf 10182981059645083369476) (lf 900799095143366672) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12819292335) (lf 7379517380278345973806) (lf 12819292335) (lf 12819292335)) (node (lf 15369543845) (lf 1153055656032239652) (lf 15369543845) (lf 15369543845)) (lf 3473755)) (node (node (lf 3825524773) (lf 16912449564) (lf 3825524773) (lf 3825524773)) (node (lf 118760746287240) (lf 85221546704908) (lf 118760746287240) (lf 118760746287240)) (node (lf 1080995317913796782) (lf 1153056759033544792) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 1080943082922860560))) (node (node (node (lf 1597587) (lf 878296495940796446) (lf 1597587) (lf 1597587)) (node (lf 12282388627) (lf 16107044940) (lf 12282388627) (lf 12282388627)) (node (lf 53332287348809) (lf 138004279394384) (lf 53332287348809) (lf 53332287348809)) (lf 114852565098911132447113276)) (node (node (lf 81604190059559036492267526) (lf 116561319460940) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 499739) (lf 7084324430306089467934) (lf 499739) (lf 499739)) (node (lf 1843297) (lf 1153040261258608652) (lf 1843297) (lf 1843297)) (lf 3457325)) (node (node (lf 100615985488007) (lf 8855211853688846254096) (lf 100615985488007) (lf 100615985488007)) (node (lf 1614019) (lf 963869284760207412) (lf 1614019) (lf 1614019)) (node (lf 132506789388489) (lf 1044936275599687736) (lf 132506789388489) (lf 132506789388489)) (lf 3195245)) (node (node (lf 7181033515) (lf 95669054717996) (lf 7181033515) (lf 7181033515)) (node (lf 100344827939109294114947084) (lf 1130493676355878932) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 132507124990184) (lf 11543085091))) (node (node (node (lf 13221798021) (lf 783720904101576748) (lf 13221798021) (lf 13221798021)) (node (lf 134702322573461) (lf 15033368672) (lf 134702322573461) (lf 134702322573461)) (node (lf 778333) (lf 9002677715489687502856) (lf 778333) (lf 778333)) (lf 141304157569248)) (node (node (lf 11745353871) (lf 1135024764781297750) (lf 11745353871) (lf 11745353871)) (node (lf 2056363) (lf 783713205037154334) (lf 2056363) (lf 2056363)) (node (lf 843877) (lf 9002839851673342902292) (lf 843877) (lf 843877)) (lf 3178821)) (node (node (lf 1302559) (lf 819734302119346192) (lf 1302559) (lf 1302559)) (node (lf 1026930679425286276) (lf 131949449314380) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 68727060930637) (lf 140750642348100) (lf 68727060930637) (lf 68727060930637)) (lf 3416479)) (node (node (lf 846771849111306380) (lf 109962840309806) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 53331750363153) (lf 1130538757407031332) (lf 53331750363153) (lf 53331750363153)) (lf 68727597867061) (lf 13087801408))) (node (node (node (lf 79174032212100) (lf 107213927465004) (lf 79174032212100) (lf 79174032212100)) (node (lf 65424633258007) (lf 783720896249823260) (lf 65424633258007) (lf 65424633258007)) (node (lf 2056403) (lf 7231952413996934955016) (lf 2056403) (lf 2056403)) (lf 3514795)) (node (node (lf 79724123619464) (lf 94567664025616) (lf 79724123619464) (lf 79724123619464)) (node (lf 16980091061) (lf 9297942734051098345516) (lf 16980091061) (lf 16980091061)) (node (lf 1990819) (lf 7231952429390097743908) (lf 1990819) (lf 1990819)) (lf 3539277)) (node (node (lf 15033958544) (lf 9298239956233342550032) (lf 15033958544) (lf 15033958544)) (node (lf 48933166964745) (lf 1130511267736879112) (lf 48933166964745) (lf 48933166964745)) (node (lf 1135039063399415980) (lf 1108015258624950342) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 107212047613968)) (node (node (lf 104465350082702) (lf 138550545711156) (lf 104465350082702) (lf 104465350082702)) (node (lf 48933972254741) (lf 138001057972280) (lf 48933972254741) (lf 48933972254741)) (lf 2023543) (lf 16107462768)))) (node (node (node (node (lf 1138821) (lf 109955995164700) (lf 1138821) (lf 1138821)) (node (lf 7583834157) (lf 12885934144) (lf 7583834157) (lf 7583834157)) (node (lf 65426780905495) (lf 8255045702) (lf 65426780905495) (lf 65426780905495)) (lf 13872496543863466164312)) (node (node (lf 95117487743115) (lf 1080969474624847936) (lf 95117487743115) (lf 95117487743115)) (node (lf 8120639543) (lf 109959216431132) (lf 8120639543) (lf 8120639543)) (node (lf 6510338135) (lf 639588118269378572) (lf 6510338135) (lf 6510338135)) (lf 3473693)) (node (node (lf 116558232961156) (lf 79173293146128) (lf 116558232961156) (lf 116558232961156)) (node (lf 1581121) (lf 900815588086579246) (lf 1581121) (lf 1581121)) (node (lf 7986864231) (lf 1044936275599491110) (lf 7986864231) (lf 7986864231)) (lf 3375457)) (node (node (lf 860199) (lf 98966650126366) (lf 860199) (lf 860199)) (node (lf 7181279307) (lf 85221547048972) (lf 7181279307) (lf 7181279307)) (lf 7584211025) (lf 1134996725959720976))) (node (node (node (lf 1409392645) (lf 900827138461597726) (lf 1409392645) (lf 1409392645)) (node (lf 31339638579221) (lf 117661971955796) (lf 31339638579221) (lf 31339638579221)) (node (lf 66526963769429) (lf 17181139024) (lf 66526963769429) (lf 66526963769429)) (lf 9445872513900345000124)) (node (node (lf 87420906365067) (lf 131954482479180) (lf 87420906365067) (lf 87420906365067)) (node (lf 1564861) (lf 8855211861385427648542) (lf 1564861) (lf 1564861)) (node (lf 1585320401457348696) (lf 738668409583337486) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3359031)) (node (node (lf 963857191810515078) (lf 6641611572038928285712) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 46734412161093) (lf 8855401025763917086774) (lf 46734412161093) (lf 46734412161093)) (node (lf 131957033582792) (lf 8560262128882793775160) (lf 131957033582792) (lf 131957033582792)) (lf 3285391)) (node (node (lf 11745452171) (lf 109962706092076) (lf 11745452171) (lf 11745452171)) (node (lf 14899822734) (lf 1130537656821645332) (lf 14899822734) (lf 14899822734)) (lf 7986913395) (lf 11678277678))) (node (node (node (lf 2617368583) (lf 900827139401121836) (lf 2617368583) (lf 2617368583)) (node (lf 134702591025301) (lf 138554572243056) (lf 134702591025301) (lf 134702591025301)) (node (lf 778267) (lf 738665111048454152) (lf 778267) (lf 778267)) (lf 1157563658807279808)) (node (node (lf 44531361898509) (lf 131954482544752) (lf 44531361898509) (lf 44531361898509)) (node (lf 4362575901) (lf 900806795349000222) (lf 4362575901) (lf 4362575901)) (node (lf 1925349) (lf 1153055654958497812) (lf 1925349) (lf 1925349)) (lf 3162439)) (node (node (lf 10671546511) (lf 900799098364952592) (lf 10671546511) (lf 10671546511)) (node (lf 12027736542807803314182) (lf 116556689244244) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 68726792233005) (lf 1153049061109858372) (lf 68726792233005) (lf 68726792233005)) (lf 3539325)) (node (node (lf 8707709974640019669132) (lf 123156980039726) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1728595) (lf 138001863180326) (lf 1728595) (lf 1728595)) (lf 139104664576213) (lf 622659))) (node (node (node (lf 109960827576452) (lf 95665565229102) (lf 109960827576452) (lf 109960827576452)) (node (lf 135802102669491) (lf 963864884028997660) (lf 135802102669491) (lf 135802102669491)) (node (lf 1810525) (lf 1153022668803866632) (lf 1810525) (lf 1810525)) (lf 3211529)) (node (node (lf 5570207763) (lf 105562780467216) (lf 5570207763) (lf 5570207763)) (node (lf 4362592303) (lf 900814488574951468) (lf 4362592303) (lf 4362592303)) (node (lf 7852630117) (lf 9076626836764408348708) (lf 7852630117) (lf 7852630117)) (lf 3162451)) (node (node (lf 1351843) (lf 11543085084) (lf 1351843) (lf 1351843)) (node (lf 44535120437257) (lf 137997836746760) (lf 44535120437257) (lf 44535120437257)) (node (lf 62129856929839) (lf 1108004263508508752) (lf 62129856929839) (lf 62129856929839)) (lf 774698305241579536)) (node (node (lf 130854635823246) (lf 12214435894) (lf 130854635823246) (lf 130854635823246)) (node (lf 102762974726248130400632852) (lf 140754334187576) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 69826975260759) (lf 1335416)))) (node (node (node (node (lf 1138823) (lf 116561319460892) (lf 1138823) (lf 1138823)) (node (lf 925713) (lf 123158724870216) (lf 925713) (lf 925713)) (node (lf 999917878962176150) (lf 127553751547974) (lf 999917878962176150) (lf 999917878962176150)) (lf 1007731)) (node (node (lf 774698310208405636) (lf 1080973869248479299) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8120705081) (lf 8053686300) (lf 8120705081) (lf 8120705081)) (node (lf 6376054815) (lf 1153011673955860492) (lf 6376054815) (lf 6376054815)) (lf 3408159)) (node (node (lf 1237015) (lf 711647914015047696) (lf 1237015) (lf 1237015)) (node (lf 12953559225) (lf 1080959575597350958) (lf 12953559225) (lf 12953559225)) (node (lf 6912794663) (lf 130849266335782) (lf 6912794663) (lf 6912794663)) (lf 3490145)) (node (node (lf 466981) (lf 10603823134) (lf 466981) (lf 466981)) (node (lf 59928551710733) (lf 1062934733606715404) (lf 59928551710733) (lf 59928551710733)) (lf 7584161873) (lf 79173293465616))) (node (node (node (lf 10000343173) (lf 1080950779504255006) (lf 10000343173) (lf 10000343173)) (node (lf 64325255864341) (lf 138552693194836) (lf 64325255864341) (lf 64325255864341)) (node (lf 123709622509781) (lf 1130537662458789992) (lf 123709622509781) (lf 123709622509781)) (lf 14093884496544902529086)) (node (node (lf 9731956871) (lf 963886881576763476) (lf 9731956871) (lf 9731956871)) (node (lf 2056381) (lf 6641611579735509680158) (lf 2056381) (lf 2056381)) (node (lf 141302345490649) (lf 1153022669206519822) (lf 141302345490649) (lf 141302345490649)) (lf 3506491)) (node (node (lf 237595) (lf 783705508053106704) (lf 237595) (lf 237595)) (node (lf 97926681079912863791333380) (lf 1080973869248512072) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040960235) (lf 107757508804676) (lf 16040960235) (lf 16040960235)) (lf 3391859)) (node (node (lf 3020201997) (lf 123156845821996) (lf 3020201997) (lf 3020201997)) (node (lf 130856783528078) (lf 1130511269615927332) (lf 130856783528078) (lf 130856783528078)) (lf 16443662547) (lf 12080930868))) (node (node (node (lf 9597689991) (lf 1080958479508570156) (lf 9597689991) (lf 9597689991)) (node (lf 9002857885867424759972) (lf 16912466044) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1810635) (lf 1153011673687425032) (lf 1810635) (lf 1810635)) (lf 3260675)) (node (node (lf 44531361882121) (lf 131954482593904) (lf 44531361882121) (lf 44531361882121)) (node (lf 8389107765) (lf 954849990877544478) (lf 8389107765) (lf 8389107765)) (node (lf 1925351) (lf 1153056754604359702) (lf 1925351) (lf 1925351)) (lf 3293511)) (node (node (lf 12953313425) (lf 1080943082922934288) (lf 12953313425) (lf 12953313425)) (node (lf 44535120453701) (lf 1080987064327864416) (lf 44535120453701) (lf 44535120453701)) (node (lf 139104127639725) (lf 1153052359644790852) (lf 139104127639725) (lf 139104127639725)) (lf 3441023)) (node (node (lf 3154468879) (lf 11677974574) (lf 3154468879) (lf 3154468879)) (node (lf 16309199059) (lf 127553751547942) (lf 16309199059) (lf 16309199059)) (lf 139104664461493) (lf 14228676692))) (node (node (node (lf 11476787339) (lf 954862087988478004) (lf 11476787339) (lf 11476787339)) (node (lf 855785096552530070) (lf 94566456066076) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 6510321693) (lf 8560172030501967134728) (lf 6510321693) (lf 6510321693)) (lf 3244303)) (node (node (lf 7748434236364146507923) (lf 117657408552976) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4228309023) (lf 1080958476085723180) (lf 4228309023) (lf 4228309023)) (node (lf 16443580645) (lf 972867685371740196) (lf 16443580645) (lf 16443580645)) (lf 3473749)) (node (node (lf 99517413499013) (lf 12885426204) (lf 99517413499013) (lf 99517413499013)) (node (lf 57729796874249) (lf 1130533257969762312) (lf 57729796874249) (lf 57729796874249)) (node (lf 13503521126143666995246) (lf 140753058463824) (lf 13503521126143666995246) (lf 13503521126143666995246)) (lf 864780748316999696)) (node (node (lf 3154485265) (lf 131953610063926) (lf 3154485265) (lf 3154485265)) (node (lf 134704470204565) (lf 138001863278660) (lf 134704470204565) (lf 134704470204565)) (lf 135805928259798) (lf 16912769148)))) (node (node (node (node (lf 1204363) (lf 138546787147804) (lf 1204363) (lf 1204363)) (node (lf 92487031301390908245950482) (lf 13422805064) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1108007568553951382) (lf 17181925446) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 2056427)) (node (node (lf 1171471) (lf 1135017070347386952) (lf 1171471) (lf 1171471)) (node (lf 12886417590) (lf 8456699932) (lf 12886417590) (lf 12886417590)) (node (lf 15101321375) (lf 972854491232206860) (lf 15101321375) (lf 15101321375)) (lf 3211559)) (node (node (lf 47832447049751) (lf 6715389541134645952528) (lf 47832447049751) (lf 47832447049751)) (node (lf 565315) (lf 7896026217641687826484) (lf 565315) (lf 565315)) (node (lf 1908841) (lf 140753461166118) (lf 1908841) (lf 1908841)) (lf 3309923)) (node (node (lf 466953) (lf 131951999451166) (lf 466953) (lf 466953)) (node (lf 59928551661581) (lf 85221681266702) (lf 59928551661581) (lf 59928551661581)) (lf 141303419363561) (lf 1597468))) (node (node (node (lf 11074117765) (lf 1134993975838007326) (lf 11074117765) (lf 11074117765)) (node (lf 101716973740197) (lf 14362280022) (lf 101716973740197) (lf 101716973740197)) (node (lf 123159866687700) (lf 140753998405750) (lf 123159866687700) (lf 123159866687700)) (lf 141304224686305)) (node (node (lf 96217938911371) (lf 116561319805012) (lf 96217938911371) (lf 96217938911371)) (node (lf 1466539) (lf 783713201681711134) (lf 1466539) (lf 1466539)) (node (lf 15101305049) (lf 9076861011850404134926) (lf 15101305049) (lf 15101305049)) (lf 3408193)) (node (node (lf 1269899) (lf 810727105817378832) (lf 1269899) (lf 1269899)) (node (lf 117111478853765) (lf 963886874261880908) (lf 117111478853765) (lf 117111478853765)) (node (lf 9224444023324234301610) (lf 972885277557784644) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3187075)) (node (node (lf 130303739125925) (lf 11543756844) (lf 130303739125925) (lf 130303739125925)) (node (lf 62128917192781) (lf 1062939682415673380) (lf 62128917192781) (lf 62128917192781)) (lf 2007157) (lf 13087719478))) (node (node (node (lf 4899086345) (lf 107213927415852) (lf 4899086345) (lf 4899086345)) (node (lf 9002857885867424645268) (lf 900806791724777500) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1827019) (lf 972852292208607240) (lf 1827019) (lf 1827019)) (lf 3326211)) (node (node (lf 79724190736521) (lf 138546921832515) (lf 79724190736521) (lf 79724190736521)) (node (lf 12953559221) (lf 1080950780444147742) (lf 12953559221) (lf 12953559221)) (node (lf 1990891) (lf 1044925280483065892) (lf 1990891) (lf 1990891)) (lf 3391821)) (node (node (lf 12886196368) (lf 954842293893496848) (lf 12886196368) (lf 12886196368)) (node (lf 48933703852103) (lf 137997836402696) (lf 48933703852103) (lf 48933703852103)) (node (lf 139104127590573) (lf 129749620490310) (lf 139104127590573) (lf 139104127590573)) (lf 10939924496)) (node (node (lf 7449468943) (lf 117659824472116) (lf 7449468943) (lf 7449468943)) (node (lf 16309182611) (lf 138004682096678) (lf 16309182611) (lf 16309182611)) (lf 1135041812513980596) (lf 15033172003))) (node (node (node (lf 24740957888523) (lf 98966986227764) (lf 24740957888523) (lf 24740957888523)) (node (lf 1107989974287310998) (lf 1080959575597105180) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 8389369933) (lf 972852292208951304) (lf 8389369933) (lf 8389369933)) (lf 3195157)) (node (node (lf 29139004465157) (lf 138548129792016) (lf 29139004465157) (lf 29139004465157)) (node (lf 8523341855) (lf 1080958477025542188) (lf 8523341855) (lf 8523341855)) (node (lf 15906676933) (lf 1098968476817162276) (lf 15906676933) (lf 15906676933)) (lf 3277145)) (node (node (lf 1026915284114751620) (lf 14362001436) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 119310502109321) (lf 698136016963354636) (lf 119310502109321) (lf 119310502109321)) (node (lf 132507192058031) (lf 140753461166160) (lf 132507192058031) (lf 132507192058031)) (lf 954870333050617872)) (node (node (lf 925743) (lf 109964048269376) (lf 925743) (lf 925743)) (node (lf 9002984002601856041108) (lf 1130531062973005892) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 66528440393833) (lf 1335422))))) (node (node (node (node (node (lf 90119) (lf 94568939094044) (lf 90119) (lf 90119)) (node (lf 368657) (lf 131954281152576) (lf 368657) (lf 368657)) (node (lf 65426915254343) (lf 140750642962500) (lf 65426915254343) (lf 65426915254343)) (lf 66528440164409)) (node (node (lf 42333143932933) (lf 100063611740214) (lf 42333143932933) (lf 42333143932933)) (node (lf 66524279136309) (lf 100064014286876) (lf 66524279136309) (lf 66524279136309)) (node (lf 16980353237) (lf 9076770936559321677832) (lf 16980353237) (lf 16980353237)) (lf 3375389)) (node (node (lf 117110136283283) (lf 954842291477118992) (lf 117110136283283) (lf 117110136283283)) (node (lf 12819292319) (lf 819750794793762862) (lf 12819292319) (lf 12819292319)) (node (lf 9003074085041038983332) (lf 882806686598234150) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3490139)) (node (node (lf 2617548809) (lf 1032220) (lf 2617548809) (lf 2617548809)) (node (lf 127556839309448) (lf 137998104838156) (lf 127556839309448) (lf 127556839309448)) (node (lf 1974385) (lf 9076861061328427384936) (lf 1974385) (lf 1974385)) (lf 1080971122617221136))) (node (node (node (lf 7158066364012550996100) (lf 878297595452440606) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 16308953267) (lf 983116) (lf 16308953267) (lf 16308953267)) (node (lf 66526963769431) (lf 129752774836304) (lf 66526963769431) (lf 66526963769431)) (lf 141304224719085)) (node (node (lf 9961448974183116652550) (lf 117658683621452) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1007677) (lf 7379472335485979164702) (lf 1007677) (lf 1007677)) (node (lf 53332690018385) (lf 9076861010750892507148) (lf 53332690018385) (lf 53332690018385)) (lf 3178801)) (node (node (lf 118208171532423) (lf 774698308798349328) (lf 118208171532423) (lf 118208171532423)) (node (lf 1663171) (lf 98964503199796) (lf 1663171) (lf 1663171)) (node (lf 1080992019110461640) (lf 1062950674377605176) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3244397)) (node (node (lf 11745468587) (lf 98967589650476) (lf 11745468587) (lf 11745468587)) (node (lf 100344827939109294114897932) (lf 1130504671472320532) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 140753663541484) (lf 11544059948))) (node (node (node (lf 1105927) (lf 810742501865848876) (lf 1105927) (lf 1105927)) (node (lf 103916265447589) (lf 138553498501216) (lf 103916265447589) (lf 103916265447589)) (node (lf 761939) (lf 7969669054559328321544) (lf 761939) (lf 761939)) (lf 141304157569216)) (node (node (lf 6420178585566483398790) (lf 117658683949142) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 9224227824150015983770) (lf 810734802801426462) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 876647) (lf 9002983966861419020308) (lf 876647) (lf 876647)) (lf 3195205)) (node (node (lf 10551960965571011592206) (lf 900799095412162576) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 8412670170696942895236) (lf 1135039055815114828) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 68727060930605) (lf 8560262135479863541828) (lf 68727060930605) (lf 68727060930605)) (lf 3441021)) (node (node (lf 1062952877763674276) (lf 11677564974) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 62127843385361) (lf 140748495478820) (lf 62127843385361) (lf 62127843385361)) (lf 66528306044981) (lf 13422362691))) (node (node (node (lf 900799099506311300) (lf 819750800632234030) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 65424633159703) (lf 810742494416699420) (lf 65424633159703) (lf 65424633159703)) (node (lf 2056395) (lf 828737103596027912) (lf 2056395) (lf 2056395)) (lf 3547567)) (node (node (lf 1204243) (lf 95667175669776) (lf 1204243) (lf 1204243)) (node (lf 16980091053) (lf 9297969755648862617644) (lf 16980091053) (lf 16980091053)) (node (lf 8929278100447367282850) (lf 828752496758816804) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3178833)) (node (node (lf 319523) (lf 1134986279257047056) (lf 319523) (lf 319523)) (node (lf 57729259986953) (lf 85221278531592) (lf 57729259986953) (lf 57729259986953)) (node (lf 1135037413930598572) (lf 1044953867785797712) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 711647910458277904)) (node (node (lf 130854635823274) (lf 12080627764) (lf 130854635823274) (lf 130854635823274)) (node (lf 64327403610133) (lf 1044936279022436408) (lf 64327403610133) (lf 64327403610133)) (lf 69827109511255) (lf 16107044931)))) (node (node (node (node (lf 1204357) (lf 109964249595932) (lf 1204357) (lf 1204357)) (node (lf 7583670289) (lf 13422395464) (lf 7583670289) (lf 7583670289)) (node (lf 103367511432038939215151174) (lf 16844980294) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 13872496542763149099064)) (node (node (lf 95117487743109) (lf 109956263641123) (lf 95117487743109) (lf 95117487743109)) (node (lf 4362543157) (lf 1135017065582231580) (lf 4362543157) (lf 4362543157)) (node (lf 8523620447) (lf 1152999579327774732) (lf 8523620447) (lf 8523620447)) (lf 3490077)) (node (node (lf 116560313360530) (lf 6420178585559972954128) (lf 116560313360530) (lf 116560313360530)) (node (lf 1441187619047702584) (lf 900815591039369262) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7449927751) (lf 1107986671322202150) (lf 7449927751) (lf 7449927751)) (lf 3408225)) (node (node (lf 3825524745) (lf 100066161770526) (lf 3825524745) (lf 3825524745)) (node (lf 5167996939) (lf 137998105182220) (lf 5167996939) (lf 5167996939)) (lf 62129722695761) (lf 1134986279256612880))) (node (node (node (lf 4630618117) (lf 107212987531294) (lf 4630618117) (lf 4630618117)) (node (lf 64325255864371) (lf 123159530176596) (lf 64325255864371) (lf 64325255864371)) (node (lf 66526426865737) (lf 17181925456) (lf 66526426865737) (lf 66526426865737)) (lf 9445872513899808129212)) (node (node (lf 9731956875) (lf 13087211596) (lf 9731956875) (lf 9731956875)) (node (lf 1548467) (lf 774706005379743774) (lf 1548467) (lf 1548467)) (node (lf 1585320401457348688) (lf 78070694592526) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3424567)) (node (node (lf 963870386419851410) (lf 6715398548333900709904) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 55531042086981) (lf 963870384271835190) (lf 55531042086981) (lf 55531042086981)) (node (lf 131957033566408) (lf 1153040264211398712) (lf 131957033566408) (lf 131957033566408)) (lf 3342703)) (node (node (lf 15772016811) (lf 11543347244) (lf 15772016811) (lf 15772016811)) (node (lf 15973564558) (lf 90170355662884) (lf 15973564558) (lf 15973564558)) (lf 7852679251) (lf 11677491246))) (node (node (node (lf 4764852231) (lf 94568939356204) (lf 4764852231) (lf 4764852231)) (node (lf 134702859460757) (lf 16107159664) (lf 134702859460757) (lf 134702859460757)) (node (lf 104576584825608356753915930) (lf 7969732104954111623176) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3195139)) (node (node (lf 1140973577) (lf 1135039060579942512) (lf 1140973577) (lf 1140973577)) (node (lf 8389140541) (lf 963857187447865374) (lf 8389140541) (lf 8389140541)) (node (lf 1990885) (lf 738672807629848598) (lf 1990885) (lf 1990885)) (lf 3211591)) (node (node (lf 14966579351) (lf 900799098767605776) (lf 14966579351) (lf 14966579351)) (node (lf 98531217821732469624815622) (lf 1080981566367072342) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 110016382146554406048989228) (lf 9003074065242245660740) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3359103)) (node (node (lf 1062952877763625100) (lf 131953073193006) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 5839167571) (lf 16844898342) (lf 5839167571) (lf 5839167571)) (lf 139104664576181) (lf 1597516))) (node (node (node (lf 1006739467) (lf 1135002774548742190) (lf 1006739467) (lf 1006739467)) (node (lf 105015777091735) (lf 1080958476085461020) (lf 105015777091735) (lf 105015777091735)) (node (lf 6510321749) (lf 882780298453483528) (lf 6510321749) (lf 6510321749)) (lf 3195149)) (node (node (lf 3422740499) (lf 109960827043856) (lf 3422740499) (lf 3422740499)) (node (lf 4362592287) (lf 954857684640301100) (lf 4362592287) (lf 4362592287)) (node (lf 7315693637) (lf 1153022670682914852) (lf 7315693637) (lf 7315693637)) (lf 3375445)) (node (node (lf 1400995) (lf 11677319196) (lf 1400995) (lf 1400995)) (node (lf 48933166948361) (lf 1044920334828765192) (lf 48933166948361) (lf 48933166948361)) (node (lf 69826572574767) (lf 140751984590928) (lf 69826572574767) (lf 69826572574767)) (lf 878296495001272336)) (node (node (lf 1071961176664260750) (lf 116560447045686) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 134704738771141) (lf 107762541969476) (lf 134704738771141) (lf 134704738771141)) (lf 69826975031351) (lf 983107)))) (node (node (node (node (lf 1204359) (lf 131954482479132) (lf 1204359) (lf 1204359)) (node (lf 7583834129) (lf 131954818023496) (lf 7583834129) (lf 7583834129)) (node (lf 9076798002144061571222) (lf 138004279394374) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 1007723)) (node (node (lf 94567664820362) (lf 1080973874818842696) (lf 94567664820362) (lf 94567664820362)) (node (lf 106115288719541) (lf 138546787221532) (lf 106115288719541) (lf 106115288719541)) (node (lf 8523603999) (lf 1153022669072302092) (lf 8523603999) (lf 8523603999)) (lf 3440927)) (node (node (lf 30238650327059) (lf 9297870661063897497616) (lf 30238650327059) (lf 30238650327059)) (node (lf 17248559293) (lf 95665967956014) (lf 17248559293) (lf 17248559293)) (node (lf 16040927463) (lf 17180524582) (lf 16040927463) (lf 16040927463)) (lf 3514795)) (node (node (lf 303113) (lf 116558836432926) (lf 303113) (lf 303113)) (node (lf 59928820162629) (lf 1130533258238197772) (lf 59928820162629) (lf 59928820162629)) (lf 13577312605488510992464) (lf 107212048416784))) (node (node (node (lf 11074084997) (lf 1080971123556745246) (lf 11074084997) (lf 11074084997)) (node (lf 64324987297813) (lf 14228111444) (lf 64324987297813) (lf 64324987297813)) (node (lf 119311441764553) (lf 1130538761970434152) (lf 119311441764553) (lf 119311441764553)) (lf 14093884496544902398014)) (node (node (lf 96217938927759) (lf 116559172272212) (lf 96217938927759) (lf 96217938927759)) (node (lf 1564851) (lf 6715398556030482104350) (lf 1564851) (lf 1564851)) (node (lf 15101321433) (lf 1071934784022380558) (lf 15101321433) (lf 15101321433)) (lf 3522875)) (node (node (lf 253979) (lf 9297942718657935556624) (lf 253979) (lf 253979)) (node (lf 97926681115941660810297348) (lf 109959619117128) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906726059) (lf 972885277557702724) (lf 15906726059) (lf 15906726059)) (lf 3252619)) (node (node (lf 7315234853) (lf 131952938975276) (lf 7315234853) (lf 7315234853)) (node (lf 53331750395977) (lf 90170355925028) (lf 53331750395977) (lf 53331750395977)) (lf 16443662515) (lf 13087703092))) (node (node (node (lf 10134560903) (lf 1080971124496269356) (lf 10134560903) (lf 10134560903)) (node (lf 9002857885867424759956) (lf 783713199668314140) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 2056413) (lf 828737101985267720) (lf 2056413) (lf 2056413)) (lf 3285391)) (node (node (lf 5435957261) (lf 138551552344184) (lf 5435957261) (lf 5435957261)) (node (lf 4094009373) (lf 9298122870339612098590) (lf 4094009373) (lf 4094009373)) (node (lf 1990887) (lf 828752495148056612) (lf 1990887) (lf 1990887)) (lf 3342663)) (node (node (lf 15100797073) (lf 79172890886160) (lf 15100797073) (lf 15100797073)) (node (lf 48933166964805) (lf 698134917183275016) (lf 48933166964805) (lf 48933166964805)) (node (lf 139104396091621) (lf 1153055658179723332) (lf 139104396091621) (lf 139104396091621)) (lf 3506559)) (node (node (lf 7449468971) (lf 100067638165556) (lf 7449468971) (lf 7449468971)) (node (lf 14295916691) (lf 138004279394342) (lf 14295916691) (lf 14295916691)) (lf 139104664330421) (lf 14362001443))) (node (node (node (lf 13624270987) (lf 963869287243235380) (lf 13624270987) (lf 13624270987)) (node (lf 1107989974287311026) (lf 810743593928343580) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 6241820749) (lf 74772159971336) (lf 6241820749) (lf 6241820749)) (lf 3293455)) (node (node (lf 1220629) (lf 123154966773776) (lf 1220629) (lf 1220629)) (node (lf 8523341879) (lf 94566053675052) (lf 8523341879) (lf 8523341879)) (node (lf 15638241477) (lf 1044925280483409956) (lf 15638241477) (lf 15638241477)) (lf 3408215)) (node (node (lf 125906229502117) (lf 13422362652) (lf 125906229502117) (lf 125906229502117)) (node (lf 57730333745161) (lf 1071941932593037320) (lf 57730333745161) (lf 57730333745161)) (node (lf 16175194347) (lf 1071986461069115472) (lf 16175194347) (lf 16175194347)) (lf 900799095143686160)) (node (node (lf 7583686701) (lf 12214796342) (lf 7583686701) (lf 7583686701)) (node (lf 9003002018649834406084) (lf 972885282054144068) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 135805928259766) (lf 16912449603)))) (node (node (node (node (lf 1335435) (lf 138551552344092) (lf 1335435) (lf 1335435)) (node (lf 12282405043) (lf 14227767372) (lf 12282405043) (lf 12282405043)) (node (lf 1777753) (lf 118757658394704) (lf 1777753) (lf 1777753)) (lf 2072701)) (node (node (lf 25840603766799) (lf 109959619084355) (lf 25840603766799) (lf 25840603766799)) (node (lf 12886417588) (lf 138546921832476) (lf 12886417588) (lf 12886417588)) (node (lf 1827031) (lf 1062926485121794060) (lf 1827031) (lf 1827031)) (lf 3227943)) (node (node (lf 10256777044238822162438) (lf 7379472327789397770256) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 581699) (lf 900818886621462580) (lf 581699) (lf 581699)) (node (lf 66528037642313) (lf 882806687403638840) (lf 66528037642313) (lf 66528037642313)) (lf 3342691)) (node (node (lf 860217) (lf 10604183582) (lf 860217) (lf 860217)) (node (lf 100344827939109294114947140) (lf 1130531059349127182) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 141303419347177) (lf 10940039198))) (node (node (node (lf 13221601413) (lf 1135014319085289502) (lf 13221601413) (lf 13221601413)) (node (lf 134702591025331) (lf 138552827412566) (lf 134702591025331) (lf 134702591025331)) (node (lf 119311374647496) (lf 7969624018563054534664) (lf 119311374647496) (lf 119311374647496)) (lf 141304224686273)) (node (node (lf 10671480971) (lf 1080981565829988419) (lf 10671480971) (lf 10671480971)) (node (lf 1466523) (lf 8855220868584682405918) (lf 1466523) (lf 1466523)) (node (lf 17248821469) (lf 1153052356020912142) (lf 17248821469) (lf 17248821469)) (lf 3506497)) (node (node (lf 10478164980977407000588) (lf 9297969740255699828752) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 125907571875973) (lf 1135023662652096588) (lf 125907571875973) (lf 125907571875973)) (node (lf 1941613) (lf 1044942872669454404) (lf 1941613) (lf 1941613)) (lf 3219847)) (node (node (lf 130303739125901) (lf 98967723868206) (lf 130303739125901) (lf 130303739125901)) (node (lf 53331750395921) (lf 1130533259848810532) (lf 53331750395921) (lf 53331750395921)) (lf 68727597867123) (lf 12885426211))) (node (node (node (lf 9740205138888510980100) (lf 1135001675037114412) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1499191) (lf 1080950779503951900) (lf 1499191) (lf 1499191)) (node (lf 2056415) (lf 1044909887320277000) (lf 2056415) (lf 2056415)) (lf 3416479)) (node (node (lf 9731956877) (lf 138551552360572) (lf 9731956877) (lf 9731956877)) (node (lf 12953559213) (lf 86869875294238) (lf 12953559213) (lf 12953559213)) (node (lf 1925315) (lf 1071946878649942052) (lf 1925315) (lf 1925315)) (lf 3440973)) (node (node (lf 15033680016) (lf 9298113855443775946768) (lf 15033680016) (lf 15033680016)) (node (lf 57729796874311) (lf 828747552714588168) (lf 57729796874311) (lf 57729796874311)) (node (lf 1135039063399416036) (lf 17180524614) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 9664225296)) (node (node (lf 61026049810471) (lf 123157382692916) (lf 61026049810471) (lf 61026049810471)) (node (lf 1744981) (lf 138005084799014) (lf 1744981) (lf 1744981)) (lf 1135041812513849524) (lf 15033172035))) (node (node (node (lf 42333143932939) (lf 98964100112436) (lf 42333143932939) (lf 42333143932939)) (node (lf 1107989974220161174) (lf 95665565057052) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 6241755165) (lf 1044909887320621064) (lf 6241755165) (lf 6241755165)) (lf 3277077)) (node (node (lf 46731190509573) (lf 9664708624) (lf 46731190509573) (lf 46731190509573)) (node (lf 12953575607) (lf 1135001672419835948) (lf 12953575607) (lf 12953575607)) (node (lf 15906676901) (lf 1107975676206120996) (lf 15906676901) (lf 15906676901)) (lf 3359067)) (node (node (lf 1026919682161262724) (lf 15033171996) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 128106595131529) (lf 1130481581190922252) (lf 128106595131529) (lf 128106595131529)) (node (lf 16175194287) (lf 140753998102608) (lf 16175194287) (lf 16175194287)) (lf 963859940119330832)) (node (node (lf 4362461201) (lf 12885524544) (lf 4362461201) (lf 4362461201)) (node (lf 9003002017000365523092) (lf 1062957274601717828) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 66528440393817) (lf 1032259))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 107213926793244) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 925741) (lf 12885884992) (lf 925741) (lf 925741)) (node (lf 48934106488855) (lf 140754334285892) (lf 48934106488855) (lf 48934106488855)) (lf 66528305946681)) (node (node (lf 42334217805837) (lf 100066497904694) (lf 42334217805837) (lf 42334217805837)) (node (lf 4362543159) (lf 1135012667535654940) (lf 4362543159) (lf 4362543159)) (node (lf 138553499295956) (lf 1153040260990173192) (lf 138553499295956) (lf 138553499295956)) (lf 3391773)) (node (node (lf 117110136283269) (lf 1080943082922541072) (lf 117110136283269) (lf 117110136283269)) (node (lf 12819226783) (lf 9297978763947629002798) (lf 12819226783) (lf 12819226783)) (node (lf 1892455) (lf 101160438923302) (lf 1892455) (lf 1892455)) (lf 3539291)) (node (node (lf 466983) (lf 94568603549726) (lf 466983) (lf 466983)) (node (lf 127557845983368) (lf 882790748511567884) (lf 127557845983368) (lf 127557845983368)) (node (lf 7584211053) (lf 9076870070726705397868) (lf 7584211053) (lf 7584211053)) (lf 89619862323216))) (node (node (node (lf 1089541) (lf 878301993499017246) (lf 1089541) (lf 1089541)) (node (lf 8929043885775664726162) (lf 16912449612) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 66526426882121) (lf 138005084799056) (lf 66526426882121) (lf 66526426882121)) (lf 141304224719069)) (node (node (lf 9961448981879765196810) (lf 123156241842252) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 417835) (lf 774706002426953758) (lf 417835) (lf 417835)) (node (lf 12986944728738600517712) (lf 738668406764765198) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3309875)) (node (node (lf 118209782210711) (lf 9297933711458680799248) (lf 118209782210711) (lf 118209782210711)) (node (lf 1728707) (lf 963870381587398710) (lf 1728707) (lf 1728707)) (node (lf 131957033582820) (lf 1107986671322398776) (lf 131957033582820) (lf 131957033582820)) (lf 3309933)) (node (node (lf 11611234443) (lf 100067101294636) (lf 11611234443) (lf 11611234443)) (node (lf 16040681615) (lf 1044920335634071572) (lf 16040681615) (lf 16040681615)) (lf 140753663541480) (lf 11543273516))) (node (node (node (lf 4764803079) (lf 819749701120606252) (lf 4764803079) (lf 4764803079)) (node (lf 101716973625493) (lf 15033417824) (lf 101716973625493) (lf 101716973625493)) (node (lf 761931) (lf 738665108229881864) (lf 761931) (lf 761931)) (lf 141304157438144)) (node (node (lf 1187857) (lf 117660831432790) (lf 1187857) (lf 1187857)) (node (lf 1548349) (lf 7379517371482252951582) (lf 1548349) (lf 1548349)) (node (lf 106994141370981130044981282) (lf 9003056024455457079316) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3227973)) (node (node (lf 10551960982613777399830) (lf 7822320286348798918672) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1026937276495052932) (lf 131949851967564) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 62129722466349) (lf 8707836088069808390212) (lf 62129722466349) (lf 62129722466349)) (lf 3473789)) (node (node (lf 1062944631225090188) (lf 116559910174766) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 62128917192721) (lf 140754334023716) (lf 62128917192721) (lf 62128917192721)) (lf 66528305913909) (lf 13423370312))) (node (node (node (lf 109960357789828) (lf 107214061273134) (lf 109960357789828) (lf 109960357789828)) (node (lf 93696104730989123407855654) (lf 819749693805658140) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1663131) (lf 7969822176946659196936) (lf 1663131) (lf 1663131)) (lf 3383707)) (node (node (lf 1543675923) (lf 98965710602256) (lf 1543675923) (lf 1543675923)) (node (lf 1564735) (lf 9297978762848117375020) (lf 1564735) (lf 1564735)) (node (lf 1876069) (lf 7969822192339821985828) (lf 1876069) (lf 1876069)) (lf 3211601)) (node (node (lf 352291) (lf 1134986279391297552) (lf 352291) (lf 352291)) (node (lf 48933703852101) (lf 137997836664840) (lf 48933703852101) (lf 48933703852101)) (node (lf 1135039063399366828) (lf 1062968266563715152) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 878288798419763216)) (node (node (lf 130853629149326) (lf 105565330604086) (lf 130853629149326) (lf 130853629149326)) (node (lf 64327135043605) (lf 1130531062167699512) (lf 64327135043605) (lf 64327135043605)) (lf 69827109511223) (lf 16107724912)))) (node (node (node (node (lf 1335429) (lf 13086851100) (lf 1335429) (lf 1335429)) (node (lf 532497) (lf 116561655005256) (lf 532497) (lf 532497)) (node (lf 103367511432038939215151126) (lf 118757658394694) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 1024123)) (node (node (lf 774698310208405636) (lf 109964249628744) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 66524816023605) (lf 116553870311452) (lf 66524816023605) (lf 66524816023605)) (node (lf 6510338079) (lf 6789140486433576091660) (lf 6510338079) (lf 6510338079)) (lf 3522845)) (node (node (lf 954862087049461892) (lf 6641539514444890226704) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12953575609) (lf 900815591442022446) (lf 12953575609) (lf 12953575609)) (node (lf 7986798663) (lf 140749836845094) (lf 7986798663) (lf 7986798663)) (lf 3440993)) (node (node (lf 7046897703) (lf 105563719991326) (lf 7046897703) (lf 7046897703)) (node (lf 1925323) (lf 1044920335097200652) (lf 1925323) (lf 1925323)) (lf 7584194665) (lf 1135014318145765392))) (node (node (node (lf 4630683653) (lf 954849988058832926) (lf 4630683653) (lf 4630683653)) (node (lf 31339638464533) (lf 131955623329876) (lf 31339638464533) (lf 31339638464533)) (node (lf 66526963769417) (lf 140754334449752) (lf 66526963769417) (lf 66526963769417)) (lf 9335178535360133824700)) (node (node (lf 87420906365063) (lf 138551552344140) (lf 87420906365063) (lf 87420906365063)) (node (lf 1548459) (lf 9297933719155262193694) (lf 1548459) (lf 1548459)) (node (lf 1585320401457315920) (lf 140747018125326) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3359035)) (node (node (lf 963870385950048390) (lf 783705505100316688) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 46734412128261) (lf 1008906380545622070) (lf 46734412128261) (lf 46734412128261)) (node (lf 7449976939) (lf 9076861034940148318264) (lf 7449976939) (lf 7449976939)) (lf 3457393)) (node (node (lf 8633859947400709554314) (lf 116559775957036) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 130856783528078) (lf 137999715450916) (lf 130856783528078) (lf 130856783528078)) (lf 111830139851395719213236274) (lf 13087653934))) (node (node (node (lf 4764917767) (lf 107213927055404) (lf 4764917767) (lf 4764917767)) (node (lf 134702322458773) (lf 16912449656) (lf 134702322458773) (lf 134702322458773)) (node (lf 1827037) (lf 8560027915313891016712) (lf 1827037) (lf 1827037)) (lf 3219847)) (node (node (lf 5435957263) (lf 131952335110256) (lf 5435957263) (lf 5435957263)) (node (lf 4094074925) (lf 1134993975838081054) (lf 4094074925) (lf 4094074925)) (node (lf 1876163) (lf 1153040261929697302) (lf 1876163) (lf 1876163)) (lf 3227975)) (node (node (lf 12819095695) (lf 954842291477512208) (lf 12819095695) (lf 12819095695)) (node (lf 12027736550504384708614) (lf 1080981566769725526) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 139104396091627) (lf 9076861041537218084932) (lf 139104396091627) (lf 139104396091627)) (lf 3383707)) (node (node (lf 1433647) (lf 11677925422) (lf 1433647) (lf 1433647)) (node (lf 102158438002440724053245970) (lf 10402529318) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 134706483601589) (lf 14228414548))) (node (node (node (lf 9597722763) (lf 1135014320159031342) (lf 9597722763) (lf 9597722763)) (node (lf 135802505339063) (lf 94566053412892) (lf 135802505339063) (lf 135802505339063)) (node (lf 6510321741) (lf 882780299124572168) (lf 6510321741) (lf 6510321741)) (lf 3162383)) (node (node (lf 10134659219) (lf 9664299024) (lf 10134659219) (lf 10134659219)) (node (lf 8523358271) (lf 963864884029259820) (lf 8523358271) (lf 8523358271)) (node (lf 7852564549) (lf 882795692287361060) (lf 7852564549) (lf 7852564549)) (lf 3391829)) (node (node (lf 1466531) (lf 12080021532) (lf 1466531) (lf 1466531)) (node (lf 57729259970569) (lf 1130531058946473992) (lf 57729259970569) (lf 57729259970569)) (node (lf 69826438324271) (lf 1062977062656868432) (lf 69826438324271) (lf 69826438324271)) (lf 878297594512916496)) (node (node (lf 385069) (lf 117659958689846) (lf 385069) (lf 385069)) (node (lf 119311307415701) (lf 138001863196740) (lf 119311307415701) (lf 119311307415701)) (lf 135805995245751) (lf 1597560)))) (node (node (node (node (lf 1335431) (lf 8053612572) (lf 1335431) (lf 1335431)) (node (lf 11216124835161132335120) (lf 13422755912) (lf 11216124835161132335120) (lf 11216124835161132335120)) (node (lf 1108004270019068054) (lf 138004547862598) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 2072827)) (node (node (lf 94567463469188) (lf 109964249989192) (lf 94567463469188) (lf 94567463469188)) (node (lf 105565532897460) (lf 8456339484) (lf 105565532897460) (lf 105565532897460)) (node (lf 15101321431) (lf 7969876222341210996748) (lf 15101321431) (lf 15101321431)) (lf 3490079)) (node (node (lf 47830836371475) (lf 711647914417700880) (lf 47830836371475) (lf 47830836371475)) (node (lf 17248559289) (lf 963865986225324078) (lf 17248559289) (lf 17248559289)) (node (lf 16577798375) (lf 140751984590886) (lf 16577798375) (lf 16577798375)) (lf 3539297)) (node (node (lf 860197) (lf 117658348077086) (lf 860197) (lf 860197)) (node (lf 44535388872717) (lf 140747891376140) (lf 44535388872717) (lf 44535388872717)) (lf 132507192107241) (lf 1335324))) (node (node (node (lf 13221568645) (lf 107212987891742) (lf 13221568645) (lf 13221568645)) (node (lf 93091568025198314593337364) (lf 123159664394326) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 123709622509769) (lf 140753864188020) (lf 123709622509769) (lf 123709622509769)) (lf 14093884496544365527102)) (node (node (lf 10671497359) (lf 116556286296131) (lf 10671497359) (lf 10671497359)) (node (lf 1564843) (lf 7084333437505344225310) (lf 1564843) (lf 1564843)) (node (lf 17248821471) (lf 140747018469390) (lf 17248821471) (lf 17248821471)) (lf 3350935)) (node (node (lf 1302683) (lf 783705508455759888) (lf 1302683) (lf 1302683)) (node (lf 97926681115943859833552900) (lf 1080973870188331080) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16040943819) (lf 1044942872669372484) (lf 16040943819) (lf 16040943819)) (lf 3424633)) (node (node (lf 7315234829) (lf 11543707692) (lf 7315234829) (lf 7315234829)) (node (lf 62127843418185) (lf 1044925283906158628) (lf 62127843418185) (lf 62127843418185)) (lf 16577880243) (lf 12214255651))) (node (node (node (lf 10134610055) (lf 94568939716652) (lf 10134610055) (lf 10134610055)) (node (lf 9002839869819446395028) (lf 810734797835190300) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1810587) (lf 882780298319020040) (lf 1810587) (lf 1810587)) (lf 3293443)) (node (node (lf 5435957257) (lf 10939777144) (lf 5435957257) (lf 5435957257)) (node (lf 8389107757) (lf 963857190132301854) (lf 8389107757) (lf 8389107757)) (node (lf 1892547) (lf 90165322498084) (lf 1892547) (lf 1892547)) (lf 3457353)) (node (node (lf 15101075615) (lf 1134986279256686608) (lf 15101075615) (lf 15101075615)) (node (lf 57729259987013) (lf 738675560167014408) (lf 57729259987013) (lf 57729259987013)) (node (lf 132507057823917) (lf 118753162035270) (lf 132507057823917) (lf 132507057823917)) (lf 3539327)) (node (node (lf 3154436111) (lf 105565196386356) (lf 3154436111) (lf 3154436111)) (node (lf 16309215443) (lf 129752774836262) (lf 16309215443) (lf 16309215443)) (lf 134705544077493) (lf 14362001475))) (node (node (node (lf 7453250302387237781643) (lf 1080962874132160564) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 9076653869361651925142) (lf 819750793317302300) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8389369941) (lf 972852292208869384) (lf 8389369941) (lf 8389369941)) (lf 3326223)) (node (node (lf 29139004465171) (lf 131951059927056) (lf 29139004465171) (lf 29139004465171)) (node (lf 4228243487) (lf 1135001672419475500) (lf 4228243487) (lf 4228243487)) (node (lf 15638241445) (lf 1062939679261327396) (lf 15638241445) (lf 15638241445)) (lf 3424599)) (node (node (lf 125906229436549) (lf 622620) (lf 125906229436549) (lf 125906229436549)) (node (lf 99135754527527676485877828) (lf 140747891343368) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 132507192090799) (lf 1108015258624950352) (lf 132507192090799) (lf 132507192090799)) (lf 900827137522073616)) (node (node (lf 532527) (lf 138550679928886) (lf 532527) (lf 532527)) (node (lf 8117540287063797563540) (lf 1130522266879852612) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 135805928128694) (lf 16913031292)))) (node (node (node (node (lf 1597579) (lf 10939777052) (lf 1597579) (lf 1597579)) (node (lf 12148170899) (lf 14362001484) (lf 12148170899) (lf 12148170899)) (node (lf 53332287348821) (lf 138003205521488) (lf 53332287348821) (lf 53332287348821)) (lf 14020088513050675216444)) (node (node (lf 25840603750411) (lf 109964250038344) (lf 25840603750411) (lf 25840603750411)) (node (lf 516157) (lf 6420241643651337650206) (lf 516157) (lf 516157)) (node (lf 14967038111) (lf 140746884251660) (lf 14967038111) (lf 14967038111)) (lf 3309863)) (node (node (lf 100615985488019) (lf 774698305845559312) (lf 100615985488019) (lf 100615985488019)) (node (lf 614467) (lf 1080962874132234292) (lf 614467) (lf 614467)) (node (lf 108807751488355205487820872) (lf 1153029269094957112) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3211625)) (node (node (lf 860169) (lf 138549069316126) (lf 860169) (lf 860169)) (node (lf 100344237589254090412032012) (lf 1062934733740933134) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 1153054011731837160) (lf 10603749406))) (node (node (node (lf 11074183301) (lf 89620801896478) (lf 11074183301) (lf 11074183301)) (node (lf 99517816152213) (lf 14362329174) (lf 99517816152213) (lf 99517816152213)) (node (lf 123159866687688) (lf 1152998479547695112) (lf 123159866687688) (lf 123159866687688)) (lf 141304224555201)) (node (node (lf 96217938911367) (lf 1080981571400237142) (lf 96217938911367) (lf 96217938911367)) (node (lf 2056371) (lf 783713204634501150) (lf 2056371) (lf 2056371)) (node (lf 17248821465) (lf 6789140490831622602772) (lf 17248821465) (lf 17248821465)) (lf 3522881)) (node (node (lf 10478164998020038606868) (lf 810727106220032016) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1026937276696404162) (lf 117655797940300) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 62129722712141) (lf 1062957271447371844) (lf 62129722712141) (lf 62129722712141)) (lf 3375485)) (node (node (lf 130304812884133) (lf 100067235512366) (lf 130304812884133) (lf 130304812884133)) (node (lf 62127843418129) (lf 1130534359360454692) (lf 62127843418129) (lf 62127843418129)) (lf 66528306159669) (lf 12886237248))) (node (node (node (lf 110510650499207) (lf 1135014320024813612) (lf 110510650499207) (lf 110510650499207)) (node (lf 65424767508531) (lf 86869471903772) (lf 65424767508531) (lf 65424767508531)) (node (lf 1826971) (lf 1098953083654029320) (lf 1826971) (lf 1826971)) (lf 3449251)) (node (node (lf 9731956873) (lf 9663905808) (lf 9731956873) (lf 9731956873)) (node (lf 16980123837) (lf 1134993975972691998) (lf 16980123837) (lf 16980123837)) (node (lf 1925283) (lf 1098968476816818212) (lf 1925283) (lf 1925283)) (lf 3457357)) (node (node (lf 15033958558) (lf 954842294296150032) (lf 15033958558) (lf 15033958558)) (node (lf 44535120453641) (lf 1130504670667014152) (lf 44535120453641) (lf 44535120453641)) (node (lf 9298240007368016167084) (lf 1044953867785797702) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 13087408144)) (node (node (lf 61026049777679) (lf 131953475846196) (lf 61026049777679) (lf 61026049777679)) (node (lf 64327135158293) (lf 138005219033126) (lf 64327135158293) (lf 64327135158293)) (lf 1103514964915290292) (lf 15033983072))) (node (node (node (lf 24740957921293) (lf 98966986276916) (lf 24740957921293) (lf 24740957921293)) (node (lf 1515577) (lf 1135002771930857500) (lf 1515577) (lf 1515577)) (node (lf 8389369885) (lf 140746615816200) (lf 8389369885) (lf 8389369885)) (lf 3293461)) (node (node (lf 46732801187861) (lf 774698303697944592) (lf 46732801187861) (lf 46732801187861)) (node (lf 12953575599) (lf 1135001672554086444) (lf 12953575599) (lf 12953575599)) (node (lf 16443547845) (lf 140748494864420) (lf 16443547845) (lf 16443547845)) (lf 3391835)) (node (node (lf 88859811120685952352403462) (lf 16107044892) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 128107668906121) (lf 738675560435449868) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040943791) (lf 9076861052532334362712) (lf 16040943791) (lf 16040943791)) (lf 963877532305375248)) (node (node (lf 7583834159) (lf 116561118134336) (lf 7583834159) (lf 7583834159)) (node (lf 9003002018649834291348) (lf 1130533261996294212) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 66528440393785) (lf 1597566))))))
set_option maxRecDepth 524288 in
private def p23052 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x312c67880630ce639146258cf50146031c034837d19de096c07246738ce6335a395c5b10be519ce289805102ca031c005800d006232440648cab029603140948df7039e097471586d287ff059407080df192232ac03681d7009605fc1fdc72b014909b6019806282030fec22883fe814733d47228c4b19ca33c4136837f06fa33cc67780a301ca018c00680330062330464883e311e204044798e1d07a213cc1fb844f082223bc28b839b1c7a149a080c401080a389409740e599e639146258cf1063a3334027840719ae0594289834d0d9a1cf4362864d0cf6018c01380330062330464880e707c6001c080807d0661028e67a8e45189633c4672826d06fa33bc1bf8cf301c2324401680a319ae144c0288165063a037c655806d03ae26ac14d8153025204b40728401000e0d34716865a814733d47228c4b19e23394136837d19de0384648802d06fe33cc18e8ccd009e101c66b8513069a1b4c36787090e6a1a7c339851302ca013c06f8cab1c6e01b40eb80a3022a05fa4d5c51302ca0974138817f19fa1a84716850e84db01a466b852b1cc6333403380311922037c65581d71386178413681e303d606942cb89ab036e33da2f0ce410bc1398e66b80e11922019c01380331982039c06f8cab1c6f144c0288165063a01b40eb8e190cb6195c32686b70e121cf436a869f0ce20d340bf811b01450d161918344887b144c028831d0d361a8439e86b70d8a1b541a68401087a38dc1f7802d19dd398605286830d9d38ae715817e9cbf118422d84109cbb037c6554ce599ae061c6724e5b8576078a721c6c50e7a01447214e59806203840314e339c6633e2723c37d1c8d395e23084109c970fbc1f88e4b19dd3956138829a9ca714bc2a64e51893a11a2727c3e719f53936286834a9c630c8c7184e3d9c7a33da725c4ef19f539262da82c48cd719ac02e4e4789ea14a2722c18919ad390e3668df69c83054c14d4e35864638d271fce230ab938f62ce8cfe9c771a1c3494e39835a0b12365c6cb0d8938d60208e349c6f0f741f7833519dd38d61bc83449c67166c67f4e31807a0d0a287c31d0a1e10141a64e2f897e10fa716c6b70da9043e004801507e2092c0874e2b8e121a7a714c5190e5e389e26d85829c4b09c467e4e2389b6176220cc31b09de0f8419a4417882e116420c4e218b6213fc2724e1f8072380213dc05500cd09e613c82b504f538761e883fa9c3713cc2944e19809201b40034e178bb208842b1472b8d3a1a0e39a86728bc300340048128855b1cac341425b86fe01aa12bc25b055a095a2eec1350c22123417d86351b22051a098c49d082104b609880150259159e07781088ac7178426685dc8997159c26585628d471cc43514e1587620ea403a80c484df09bc13582c49c270c0c1394e118992383e26585829c1b16c43974e0b80de0312704c06f012517e630b86468bef17dc26a85f89c0f0bfc6ed46b58eae0aa436086b48d5b1ce43564e058bd217944fc4e03838a07340d380909c0301bc0484dff827602426fec3d30b7137ee0b681a7004937e600b84e49bef144c1a5c31d069537d618e8051069924f610e82c4927337d449e85c1127137d62e185c712b91b2e39e866a8cd31b2c39d866897d306940f14bab97d208bc5d5474587d21d14378c7390de11d06191837b006e0d1239bc5150a4d19763a0865d0e1a12aa32fc65f0e6d0cce18d83329be71cec36545b38c3216ca6f8c31b09d20da419945b38b6611a26f7c1a500e603126f6c5d50c550266077810a812b025400580989bd717442e584e49ae318442f28630888f0b5c2a58620874b1c4c38a86bc87430e8422383a48c5b103c6e4869487cb04cc25583e5027d044630b862b0c5a16c427c84e4821b043400681109ad705ac01a8501049205f2035c06b001201a2327c0070c9e1932693c4ad0c6e19fe3a6870a8cb3196433f46fb844a0b1232ac21d04e9180632a8d211a46180469346558caa35943028d708cab18243018d6a8863195437d84309bd30c8c0b580430049379e2818043068537960a581290036031203bc13b00ed372e040808314d91a466e586909bbb37743484de38ad207a2333c6910cce1c2c25640f181e204a26f0c0ef0251377e06181e89bbb1d3c3854ddb834a07a26ecc15712d1375e6e684ac8cfb1cac33e47258e6a1c926eac5b10bb1374e30b862c9ba31cf43624dcf8d0e1c326e6cd950e19372e3a7873e8df31c5437c4dc98cbe1bda6e3c2dd1b65371635487390d111c7e362873d0e3d370e2e182d30c3d370635487390e8936fe0d281e48a5b145c292452b8a5613242964dbd8cc61d226ddc0790a7a36ca397c5190be91986330872e9b4b0b546d24db98e9a1cfa6d8c2d11b6136de1ea802483db09f415d81ec9b6b05b40b782c49b6706940e446bf8c1e1afa6d8c60f08fe170c30f4daf9b3a0c326d6c6bb0d0f1d0c3434dab864a0c9c23443eb88420f341f54da9847636826d3c0f50b760fe26d2c47f0a8a18826d1c21d1b43069417082c49b3f04cc23f813e9b3b365435d4d9b843209a235fc47f0c3d199633286be9b3303bc0124d9787a20fe26cac7430e81364e3a786909b231d5434bc7150d2d1d363a7874c9b1f01e40e44d8d85c20712346c74d0e9e1ae2331c6630d1912c60998473059604fa257c4b1088612ba6c5c38f0751) (q (ReplayFast.packedGroup 6 0x33446a7802d072e0ec43808cbb1ac634641a980888e03037c03543b1866a0d441bf8d631b0a013c2c980a284f7329419a83b11a9e09ec1a8837f1aee361406a870084f709ec01a87231a01336e0c38d18999314040be4459806a019a203c2e11b650cd66668d631afe0cd41ad8d76866b101c67287231a0213dc19a8d63080e031c0708ca500da11646c385150a5113be27b817a866b358c66d87231a0200d41c084f71a3205f419a81871a5d0cd666d8d4f06a21c8c6808d7f1ad6091c6c48cc909de00bc19a4ce581be32ea66dc37d1999335e1e88e50880f101c3918d01198300d4395472383023462203cd63080e35fc20b8d7719a232ec0678722880f101c652803100a6018a383c5150e0d101e203806a92a300d40e344079ac635fc6688cc1080e105c4a88ccd999a36124a8c37d1a9e35dc1cb8950999b062c68c4cc181aa35da655c50302f932460f888e28da3140c0bd443188621b4219ac3e31c860cd2625c03500c5284606d80628e030e5c38086fc839b01b41cb81cc8e9f0bf418c46a189561a9c38640a387921b9c3728dd11be6028a22cc04d0d42076c73040a98b320eb2053c45908c20eba002c0a9000a029a3a1c59b0a4d1cf622f846707551cee1f983468e0b12840a845398a7201c40d746719492109451c466d87921c1437e408983ae033c025806d005a0e5c052867107fe19b43728089040e0f2239cc1430e6b128c0af47338a2a13c42cb85268e631c141e4472d89460572395c05500c51ca637589aa8e4f13ec1a34723880e23ca390c42511e51c766f9867a839b02940e6817e8e37041407946fd805a1bf238cc4ef06691c56250830502a10fee28981d707f5194632880a48e2715f41d647098a2e14a2383c59b0a491bbe28b872a8d071bbc674818b19a9194634186508e0b1b24363470380da193a0f6c30303d9028e05183328e031b1c364859307911bfe2128a108dfb0e5c6f844c389f6130a37bc45908c20eaa377c19d030e336a375c44f0dd50fee1fd81648cfb19f400346eb88a60eaa1f2c47307c91ba602b8de48dc30c8c71044478c1e111a36fc6171bd91b6e2488d708c4737644b9413f826604fa0a4c13502910cc63078622828304cc0a0413d826604f20bfc31b0661051e09a8146828b04d40a2416582ca05fa319c6110c6518e630886388c6b184431a46318c2218c236bc60f1b491b063078dc28c3f183c30f46218c1e188231bc6110c6d1a6636086988d1f1b0434746af8e2a1aba36ac7150e251ade38a86e08cb71adc32d46578e12195a33ac7090ce91b4e39886de8d9f1cc436b46798e6219e2354c7390d5116be3a185ae8d4f1d0c35346538e86194a366c7430db514c63a785308d631d3c35846ab8e9e1aaa364c7350dd119b639e866c879f1cec1e745af8e6616ba298c7210a61131e38e84c68d8b1c6c26346bf8e32131a226c70708991ace381844c8d631bf422646af8e0a1132353c6ff08990f3e37583ce85531acc15446538d620aa210dc6a70435001e32980068ca3194400346578cae001a32dc65b000d1a860268e4c8d3b015472c469b8c3237f233dc0511bed03ce09c80f28b7318642dc41af82da06ba0bec16b02f905e60b5817882f705ac0bd434186460d021a3c323068d14ee30d853a8c57185c31546298c2e18a2113c16f044d054609b81508c5f185c317467785b21afa19fc323067d19ce1918de68cdf0aec15b8274839b0ffc36141c7838e0abc0e6464d806e0e022f0c4fb1c6114be1818da289cf037c1d6443d8a3217ca013c02719ad0ec601b837b04f5009e0c58026869f118420d43438e861bba19ac31b06690996206844d0dee1ce438041df891a349a034c4291461009e013804519e20c7467a8343189601540298ccd19ae32ac0b2851300d2145428b8cf919fa077c2058265076101a61a18c4b19ea01a46788e4719de0d54679825b018e0d4429484f119ee14ac01380531956335c02a8ccd008a38cc0eb851302ca0c7421e87290e5a1cd435b86cf0d3a19dc1a7817f023602a221ec52f0b0e15ca1a1c02700120064678806906a233d41ac8cef09ea0d0a20cc73d0e450ec621e817e875b0eb422d83b0804f33c4034835119ca009c679836306aa312c677803700cd0ffe39d866e866f1cd43944027863a01a41a88cf50ce6096c20c80671982009c01b803119de324419b85070a2a145c66b8cf919fa07642738ccd018e178412e83fe89cf059418e804f01ce09940bf869b0e7a193470c8e5c866f01a41a88cf50a56161429484e709e233dc0db839b066e1b2438487270a9a14bc71944c386460d0a21ec6a10d6e1b541a744198066019a125c4f504950cde27a8cef09ce130c0178336869b052c095424b87de38d2087c74f0d5e0aa2034c06919ea33c4672867319ae014c65581d7008a0154666851302ca0c740048013021e33cc203834d0d9a1b4c39e87090d8a19ec34f817f04ba099414c8cfd0452145c7238cef087a33041258cfb083200b464880e1012110f607383e3005e040a087ccd700a632ac0eb804500aa3334289816506fe096c06380e119223874660810f19f6389421e817f04ba0a6c18b8cfe9c4b139c2778e4b0e8233ba70ec0e7005638da4d5c499098119ce7228c4a898713d42798e4f19dd039627885330b2e1582051c4c3069501a605180c71c8a) (ReplayFast.packedGroup 6 0x26c1d5466b88ce117c1d5850f172600ec06e8dfe8a1f2f5c287818916e1143e3358b9f00f2143a38fc4950291143e029850e8a3f147c38f86fc951311fc16c8620911b06240cf8bd28e63146413e46cb8052002439882b1058222340e486ca911b011c398cb5903162db233ec67d02051b2e2778e7a8cd7026c39e464f826e05720bfc17f0c9e3a145aa464f82fe03540688b6882ff00a4029817f16f603545cd417f8192033c5c540e58b12225203dc13902760c8c01b8024805300a45bf8e790a1e0ac416080290386039202ec57d03c900a6233845f075600a406f8c4a80531cc4014850f008f119c22f8733075100a609c813b171e2db46108c1300523a141af831d008e2dd402e81b3176e05ac6f4838517f22a24446888f00f6009401f8ba70cd6374432780f902fd01765c78b6d1842304c7428b75008e0d7c0148139027606545db816b1bd20e145fc8a8915d6223c012803f02e62e9c58e80ff00ba1b2c0bf4b75827204ec1cb8bf91bd206545db4b65892a34625b0c19b17c91cc63988b6116d20d745b24b618e620dcc1b28c0896af021c48c4731833e2ddc5ba858916ae2d845aa873116d12dde2878b770b322d5c5b08b550a362da42c98397070a2cca398c6fd072e03543984b57827204ec6f48aed832e2d5a2b3c0410acd2a9e09c810a8dbf134c2b2450f954e1b7c5c18b71006a0ac416081c915da2ff45c9850f184a0e5c4d64b83954e2bce0c48bd695e30e0c2944aed808600dc5dd819516e12a9e36f82b1058207245538af105620b040e486df154e2bb40db82b1058207245e78b6895e32bb401b81b71d052bb65aa8037006a143c7414aa7954e06245c14aa7954e3a1c5538bc50dbe0ac416081c9181206dc02c8af115d62bb41c24af186e6304a576c043032a2ed2553cbc501a206dc02c86df05620b040e481371d1629a4553891f01c6026c744859106be2bcc57585a9070a0cec1c384bf15da10745788479091e393417d8af89d170e64744c19f18412f160ca8bc49d0f0e646044bc596fe06dc15882c1039204e409d8bc51bd23a0e73e89ac978b06dc15882c103923a0c013859115e6166c5e24e8581ae03445c54e838732009a73fc48f1c992f3e1cc89ac96ff119c22f83a88a1f2dfc2878b9296ff06cc0db8bba8dbf1b7c15882c103922f3c5c1818103162dfc2778b8e979f04e409d81b71cfe39f41cc8de9179e06040134e8185da0c3273fc1390276213442780249cfb39f41cc8395170d39f65c5839b17e139ee73d8181032a2d6273dcbad03122d5a73cce79032e062c5d64e79976e06045e946df827204ec5eb86df004a05ac0c08bba8dbf0ac416081c917260c8c5fe8e790dbe2eea73cc4cf02f51b7e0d9884f072e3092287c1b516fd10c624282e30dbd101620284310a1d39de0438140885310a4215894a9ceb0c9c2094e7381861c4a29bc61b0a6e11a2738c121024a0092737c48d0c2204cc23986a69cdb105c20d83d1088139ae1e8843507ed39a62aa854f09c9399e2e685d309c939962468cdb0cfe12aa731c4d50992177a730c4731c85336e17a8cda9cbb11cc7218e519b9e12aa727c4731c86373c256445b88c2116c20a4e4d8292392e6ee84aa87671d346c982fb1c6205242b4809b0765391e24e834f076539161e8849d086a177609884130bc6044c2ee4e4385aa01fc0a04c7d9a7a31f41ac8d589c83385c12841eb893a0eca0f3c1eb056e079a6a7c0b90afa07a2223c46f1a9e111a716c4831c5938f623886c09c6f0f640794e3585be374a719c56d1c630bec24a863684730b3c0b88291047135c607a8d709c5b18fc6e94e2789aa389a715c47b0c411ad630885e704321ad431a4e258136378a59cc6110c1e2ce266dc48d19b5388623d844699ff172467f44218afa02e41d7440f879a10842074e1d872202b403b45518aae15442724d898922362270cc2ef0c6937f63a58cf29be30b4c2e4861e9b330b946cc408d811a37c26fbc56d0c6d37c604580249bdb0e243584de7843a09526f2c5e3022609e26ecc49519c91ade35b839c99ff0b4c67f861e9b871ab434a4d99890636626e0c74d0c6d36961118da387aa03ca6ccc63b1ac536262f286349b0f070c6c2c4fd02f935fe16c847f0a7a18826bbc3d1082535c62dd82549ac715646e94d4f8e921b542534d2f8172381a55cc2f905f62ae2693c425095d346617d86351a0336440a44b4d8bce17b45a64cff9b8208da67ec7511b2a1b0267dc25919f30aec0e24cf788ee170430f4cf588920e8a679c5c10ced33c66dc861e87970f2c3534cef8bda18d2672c2f519b7179c31a43b187620e72668c39f0da61a2a37cc6f90ea91ade35b8748999b197c3064cbb8e8e1b4c1d14ca587ea130e02084c284ef044c2f1827682f313dc0bc471989e61c62644c0571b311c8e01c80968e3314543a143e787ce1c621a2c50306891c062818043068d19a635d830c8a1b06bc162434580860d121fdc3a307631b4c359433581ba382213dc24702f903c610e80f081a7087413b40898a1a011c01480d301120d2a022c0451912062468c40898cd20172022c335008a0dfc6664045808a038403540459aee329406a833519b634bc044803706f6019c02280531ac6346465d8181031601b46808d8507f613dc295825d0a520a6c28a83170b49022665280d504f6))) (q (ReplayFast.packedGroup 6 0x35c610e8d709e0b094c27e8e8e9e07179c04e8b649e030c64180815c9dff1d345f24ef1820a0a9a0eec2f10e9a1aac0ee810e9ddf367433b405b80b6272c0f989b29d7b016c4d94eb58cc61d5274fce9f18490cc6347833080eb119403a838f0a193a1e6d6830c8c5b0f34249862c9c0f014c0f1405b80b63a1a5aec4a11b55090615d824103890a9615281e280b72d7402d4c618c2e0b8470381c508ae09243174b5d818e057458cc2ff1de1016e02d8b1895b31cac75e80628b430b8411d8eee80b72b645ae82e1018e18f42ac8ef90c523ad42e6824902da06a40e38e030062004427285790c7a1684290805b18c13bae1a38701007a070a75ac2e11d6a18a25a9c26902262f1256ccb5d05c23bac17f83190c7a06940f180c315b23b041098b5282ff011c0bf866b8a7a19aa77ec0110046042a00ac01502153bae5ae82e11dd60c0418c863d16313be617085d30ab618a22d0c63d0ab2168209ec08102792c660fc821316313bde16c888c9de7066c0cf81891a15315e0c38c569dc715a47184e9185b2367a5aece9116ba0c047754ea98aa214ee29d84e496db0bec24a8ea91c612d767718e9096ab2d545b6819d16b92b661098ad89dc73bcc77c82951dee3b8a77dc35718e93be61708ee3063236fc2be86429def3bdc5234ec185f63b0277bc9f11dee266276fc0531dbd3bde1798ec09deb08741394ef39dc63bc60d28ed298c331840c08c5296ff0b6423f8b7e86631d2c1984eef83760b12776c03100c52d7e5af819d16dd3bae063815c9dd3166c1d64ee78d26051a772c5d904a537be6f78e0b03913b8e0fc89ca9dc312741d44edf85c209b472c806302e6094415d81c29d0b12747424edd80a63b740314dfd85b2367c3478dfc9dbb002c0624edb89260bec5e9811b1d513b1e17b8ec69db30be46c44ed787120e8a0cccd0f18c206646704ed580aa04ba748ce9114053b4e06181e29da3178c31c4ecf80ae37ba760c1a503c636fc04d85691d821c7a5c9c17517253b3602a805302a13b2e02a872b1d9300340974d919b221852763c56d1cf23b066c88e309d230c2c7608e909d8b0f8468f4ec389221852319c1a50c651bfe1838da08aaf155c37f4ec1818e3afc0d281610c670c1c3194ebf83fa272a75ec0530e093aee23d83990c413ae637b84129d0f031c0b14a1381ea3a1a02dc05b14253ade166861e8897112c31a4eb584920712319c57d1bbd07760ee863283970b840e58250835b06b429d4e859d0a104a313c6271b56399a759c62504ad3ac6165888c9d5f37dc3ab4ead81360eb21d0c3b906560e82755c2b51d2d3aa66c8814684ef2f9413b81469d4f05bc7464e9385de3a4a712ce311c4a1c7a68ec39b1a393a9630d81a9058939e624a8e789d4715a42d14e938e7e1d2c5e78df6854f0304749426788fe18820eec2a703ba099a750c2f7029104e609c821f1b4102fe23f82d91d3e04fa05dc0bf01753a7e6de86769d3b362c1d680bd035d3a6e2ec82549d33290c14489f09d2f0aec0f24e958a66071211fc2e1057608fc0e14e93817a0092748c215148102ee05d80248b7308842dc4e8f84a6095401f817a8a770e3c29d4e8d843e0092745c2e11b4236d4744c22109c92dee16b847f16f63092743c5bb04b13a1623083a89d0708841624e79813a0522282c3390bae141273bc22104b138fe0e582589c5b0b146da81a909c938ae19283a89c0f0b847034e1f803604ba6d4c1a505c2011c6d481c280e701cc0d74e07838a37fe11d82c487a70f4c1fa4df985d236ba6fbc665061937c633b80f50b7604026f4c4930291375e343888c9ae30c141624d198236124c0a34cef8a8638aa612c47f1c85072e15d81ca984315d42bc84e48dff0b840ba857b834a07122bbc5770af613920efc61103bd185617c8df681130d7c044434d80ae0d32309c42f0dfd14c630a8530879f0c841e7421b82d2086a2d7c6130b5d2ff616a8bfc97cb12545f24bd385ea2f4a5c1c2d917051b2e28c86ca87cf11dc6f8402f805e0f9a5e2c4a117891cee27f873a8da3010c3684c1385be38b2607c2fb1b261d3424a8be5028e178c0898414981311bc1dd84ac97fb11f473b4bf988fa0c346d68e768bc319cc2f081c297eb125439f8d930e9a05245f6c1db1c612f9617d863497af0b6423f86871b2a04fc6b8867697a712446774bcf892a364c3a6814704c218d2446c47d11192f1618380c302a12eee24684aa976f122c23984aa8e2b049c38a462d8c5a051a33ec06d005619f25dac48f0c2212b40ef870b0ad2364c703809b02912e9e2558b9f8cfe18d25cdc30303c52e4e1708cf904a52e3e1668cf6970711fc0a04b7f82822dee347874b0c412dde3338148911b02040a046b38a7a1692152c0dd1c3d0a8e15282a30d651cee020873a827704e409d888c96eb13e471f4b7196e2303c604836717d92dc65b88bf506b62fc25b8c35506a630725b4cdff00512d8600c8df896b3165c2ae4aed91ce03fc46f488d82d600ec01246cb8a6616642c1445f9bae1882023c50f008e2234023845f0d962db458e8aec96ab067c5b04b1d807613f40e0817a88bf117c00480310051117e22f806301c200a222fc46708be2bce02983aa880b1814202466b85820ac409d8091012a00ec0e2450f95e6143c5c9866b05820ac40e280e101292bce5798b7095d7) (q (ReplayFast.packedGroup 6 0x174e55382e11526113c25186470ab218bc2e98b5d068e0e125aec4a30c8e0b842ac844f0c5e17342e985f90a42090470082e10392101c15b82c1035234745ae8f7884830b841204aa79526128c62d83851a562a9a62dca930946148c553c16305b618f418b8c5b154e057408580c3043e3c22549ca9305c205cc70b8385007a01040e182bb04a2128c2d185591c81385e549817305c2128c227859d0a42071c0e28039057606a41288e171c830c5c3234a9389462a4c1c2833d0082010c0b182db0c7a3902549c4a30b3a14842918e8901860572540ca93152e39945404e89801e0044227800b026e12841d48d8b09ca088470b864705b60c0403a4e17801e004466cc2e31cce18ba634c00f0022002c2508f091b163a22227c44f1f3531762468ba698b705ec70b4c559de6316c0c5819d18a9316e7798c5d030e31a2626ccd918b606046264cd9832a062466c4e179e36385c12b4e41862e390412b4fbf9cfe3ef617d82f313f13eee17b8a309f7319cc12b4145891e199c0a24fb7876a255256ac42f11f12b3677f809695532aa456a854b15991c6e10f871a9f6b134426f85648dbf132436f4d09820a3422725c48f1c960512716c6731c592a56238847308de2a52716c3f7049e0fd2005c00b00120312390c72111f109362298461026e0fdc1fa8107020a09346da82a69a5713ec2d14d25820e3bc268ec2e11c5934262e783f898cf347469241919a56319c0c88d089f6702dc0af4e7d8d0e2ff2287ce7d0a1d3ec639d825299f70b8467d4e579cae0ea26ffc4fb067d184e73f86129bbb37740a34a31891e392c0a34a2b946210942158a2a848b09146ff4e3f85c200f40208e3e83970a6c0e54a319476107c5184faf832e009a7d6c4a302c53e7e2388eb69f2b3e7c7ca4b3188e211bc5984e8d9b6a3a341624fab8daa12b27cbc42912b610bc4a349219f2e10ac4a789211c422572788ceff1e22385c27c84f30b453b9626a84c90bb12a8e0b5816f15452ade4ce842b13292a8e27184d11dc9184e3098ab703de2a8a7d4cb8f059a36ba7d3c2f71cfd3e9641688231c4220f2585c3c3077a2c2a7d1c42912412cf6238846f08da2cf27d0c9ff0856281a787c9b7084a26c2309c6131c9b07dc1018a9e8c27123c1768e4c8847184c51d8423142d368e0a582a7043e368a74dcf0f1d353e761078f9c9f3f3e647cec1f711c93e6e22983a89f3307f410489a29f2f25944aa8e211249387e1e183bd1419004e0098e1e9f2b26a44e081f311d538963a68d93034a0c0c7124f9389c2133c2ef4f77890a37ac3154e0f8b02079a2e3c7370a2a383a133c2d90d0e36545c1826700f23dda11bc5c7046d36e630a8db919dd3e460a989989f0f3e1c47a4f8f8172078a7c6c5c313b93de67bc8f8d09c916d62da85de9f1b2d8400f80c49f1705bc0108017025609f22dbc5b7044d09a617982689f1312146e946b585a21ad27c3c21314813c6617a8f189cf30be473c4f4d86063d327c2c219046d3e0e24e8c0e8897049c5e241dd8e9a184422581dc9f030b343104f7f87ae1042597c2f305f62cba7bec2e505893dee27e855c846f0b4411b8f469ef3007400b80c49eef14f40e34f4385b23d0a7bac2811e8936ee17f82dd1b753dce2f38ec89ee30c0c7604f6f860636fa757c2ef1d5d3db63ab86369ed73d9c06a80d7187d3da665b80cd18fd3d9e64f80d118fd3d966c9874d1c493d8e0618b9a9ec30b247ac4f1989223c627afcf471b7a0f9a3abc2d90ea21d5c6fbcd9f1bed3d761808299063108de07f8236806300c40484f5b8992160a7acc2ef051e0c327abc6b90e9a362235ac5e705ea04d424a8b650d6a026c0d081e28b8b16c42fa45bf8b7e17142634f5581fe28b27a9c5b11cc617d26cfc2d91b3d196e07b80fb0cb53d462b485e30c613d3e0e2803b09ee05f27a6cd930e9a09dc15d8e249b7706946dd87510d2638927a5c4f7038d3d2634886c09e8f0b4423c80ff027d33fe23f80ff19fd3d16174830c9b770b6423f86871b2a36ea712c2fb1c493d0e77b8dbd19dd34661798d189d3f170c74f4f418e7e1b026ddcb831b76188267ec47f19fa376279fc1a51da70c1c7694f3d8d0e04fa655c0431955367e3438d951b3e370e119867684d3046c24982691b86051a6e2c2ff063108de6e28236866311fc16c8331170533260e481c50076332279dc01d001e024279ac197032a31a277fc03b00720942764ceff0d71024e79a8ec901253c161718f050c5d026604c8f1a9e730b8c0088e671e6f095401f82529e6b004c0048092979f0bd45e786849e67125417d81469e630b8c2ea84850c5d1c7e17d871e9e5f3c6c01a82509e5b3a0c2724de38342378a74cce9914053cae27b84f304ad3ae624e8eb89e5315a4793c09b03cd384e0918e129e4b13e42af4f2382ee095a757ceaf0c6d3c860b681e49e3f0e3c66b4d019c620bec24a8d009e3b08144d94f1b84a23c3c0bd4f198bda18e271cc61b1c713c5e2bf858109c93c4e07782549d7b048c08f802480b7016c7898ebc84c70bd424a8be504c6051a02dc05b0afa016c063815d1e2b030c0f34f13841a2902741c6191d053c4601c803b04ad22a637c840c914f229c454802484ef125417d8d930e9a09da787c2510a020952786c5e308353c2e18282749e1312841d683a9029e01d2783c38f075d) (ReplayFast.packedGroup 6 0xeb406e80a9075a02cc05c815305b60104014831101de127474283a901e201d2077c63d01520c441d680b902a6010407741299c5a0c9c6db40ef8846026c16d80ef02521b4462640ef869a03bc006821f1e3504a62118a951dea17dc38d8fbf153a2aa41b58c5682170b5c30f401b8036042a020c04101520eb405b8734808304a42ce80a9075a02b405984a305b618f40208aa105ce1c2421f4041888201041c242e7889e174c550843f093a0f446c58fb50aca00942eb8107174d04a605483ad017202dc04d841d0946168c094864705c63cc4227844108762e7c2908523093a3b842e68e2b1b16119c12684e500ea0b9c309846f08da2282094c0a9075a037416d80a90b460eb405980b9094600a41888129088210ec2908523093a3b847158d04825302a448d82db062236d431e8a95089e02cc05680b70136107425185d302521bbc27083251c56335c244834d0be612ac069870d1f7e36547d246ef8ba62a5420e8025020e3cac12685291d1e10d42dd86ef15ae19542558fbf0e161c344a1874d0d0e3654482867717fa2b3a094c5210a2e10fc32a849d025239b2692ce870281347677485590b453416126807498c7204c40e85c11031315e62b8d050312318a62bc19b18ad2b5e246848f09162b5a67cc45d075532967d88250815302a43964c8587da095204ec09d1f4d245e246848f122d320e6de8e2099031a1c5c1807905c2072415d8bd698d32f5c5c182bb1b1d30f60ed871e958f02747504a8195fe3bdc53946278e1a12b229dc49d082513ee6ee84ac808313ec38083471c120102126c16f0499114e528842f1435093615d82210a7502a6563859b18aa2b1c05482e10b322a0c2ba8579094204dc12684a3062e189a1a0c727068110a627281a91d510ce64ac8c7115023202054c24d094610a40548339158e166479885750afa128409b864705b60c0418b8705087e0eac1928465072236d473881af020e3a0c22985d71841114e2308453174f3ee41fe4339849a128421480a90672128c3238317129e2b1a19ccf310baa12142cc83af08c2329419c40a98852093425180a88673118422983f88153128409b80a905b60c041d6859b0afa15e42ba83ab070a0c942328391067236d40d78f2c8153191c0548f30973f0b8c3174b5d9f561d52583cb9f09592b566e0870a9597123470c4ac987220eaa553c4a1026e189e32385f90dd6189a546c48d14a5189e171862688532c1c2508137049a128c563859b0afa15d454682db0c7a0c0455187050852110421d83ab070a04940908325072206bc0128e83067a3082214c57d070e06445538428951b2a3456346278c4e18ba563c24d07592ab60c0819518b12a0e0b58a8295430e1c1c283ef07da0c8c19d8ea704a92a362be8f94849b0934583894f8b3631524a6c2ef03bd1c6e38d894f1f4e2b245638e651595246e22e846507511c6e238847315191c2624e8e2a849b128c126815c8ba7003410f81051e3509365838c550296128458385d3094616747158f310c8e0934550870905b61284715814b017a04dc48d83a9129a118423281c70e3605cc5ae47098e1238ba550c4d11a4a3caa384c7091cd9246e2508e2b018202f406181370a42148c7848c691d4d093625185d30b3a3cc432382db094238ac05e8b07049a25340e3816b02e6246a4a6c09102e633e477f491b9de2368a126c5d30b3a3cc4251864705b61284715814b029e030405e80c3026e2c1c48d8f0907523a1415f8ea7049a108c0218c4c92373bd42ce8f31152a128c32382db0a42320c48d894b8e420814787491b812a30f448d81ef11c9250e5588aa11cca2ab24a0cad511d90f561ea871a924b24945d38943124124964a5894d1cca250248dc9251252399448d4c83894204dc1e881311d3a3a0c2fa4c45826e35c25fcc2d517f12d7e2ac8f30961f1de41da8776961b2d7c0cd819f17cd251e19384e109ae17d420845d38e5a34747d6863d062e0c442e984a1017a052c1708b0d18aa16740e3817509463bd429489470a2e39b42114947894611044a38a9c961b3c440484b03891a12b254ecd11031231ea54cc2cb028125664ac8d4506b2357a541c16d03892a061ab8c7692b30d941b78d34929f2c345818e65161d24864ac83b5129924165408e2115062a7466d8a98885324847d184290e9224144a7866317f92aa620b8c83188a321463b840b155106460c8819b033a320268ecb070946058c16d863d02ba052c06183110ba6347261ecc3d18f6034464d4d1d9a5634745538f969a3b128c2208d1d0b3a3bd40c889471c2d347625184410b46347410e89471a42385e0cd8c7a928f2cf42518441187a2e9c4a388fd12870ed473289429c1313e471185649a573c447044d1d98b614a474784d50bb1316e27984f704a530f606b80d51879251e4a08947128a253423a8e64974f3edc4a54b07862e3eb2223c48d088d2a9e0fc82051345010602082569527373430f4a8f88e611bc2368a8e8e4f010c71f45d39526174c1c287270b45174e2e9863d154e2a4c2ce85210a46128c18b831102ba0b845518b3d0942030c05e80c1029638ac1d48d8b1d4e009423084e51dea03cc1a38e0301ea0e0c127841d0b7229de2f18c5b091a2e9c25582f905ea1c345838bd714ed316e4c28a53146a37f45284b5d85c203041808dfb1d19)))) (q (q (ReplayFast.packedGroup 6 0x2c32016c02d185a000e000804308ca1174001808906f60132052c2d91b5e2a22044c0a504f60222052c0db00060004281845508c635ac05240db8e020002044c0030002140c22a846301120dec06d8d6b007f00fc1fc870081b7000c000808906fa2f9c0c38bd481130004001804308ca1174026caf300cd000e001804d00062d9a026c189179900b625f85f880070004482804d01b6000c28a802c8007000c0c48bd917b62c740448b8481b729dc5b7404d833e05ea001c00301b601345b7817b83162d6a026c0010da214f416182b303920004021846508ba01341d540db800229dc48240a3877a2d0a001c0a300b200044828a77070e000a052c03f07f1028e0cf800100060de4016c18917a9000e3398001800600040b5802d09ee2fbc05180a5182e0e5448d861b0c32145427288ab0b36306a052c001153a167460d40a38002000c2c28591153a305a016c001005a3052026c053142100b60c58bcc80073034000c0010006308c0c58bd08007246c00084f70c3618640b5851509ca0044001859b1859000e30d86190a2a2d84232845d0b060eac05c8bd10312018c5b5400182f6116430d84650c3211740b5891b000613dc28a8b6109ca0044277802d0002160c1d580b9018601345ec818900c62dca026c2b9072a22c4760882c80030b0c15985850b360724026839500022e844a4802f16f101364a98bd903122dcc017c0db1dd900b630d861716b1000e0bd8003072a0e5c0168c31163a2e42016c17b00060e5c3364003923605ec22c8003153a00bc61889530b222ccc1c280531896036c5c8802d09d100be0018a9d02f611644a985130dfa1b0c3638df30d92035433d83c90b1a2f62001c02f00062c745c885090a262df2001c02f0b0a05ec22c8aa118622e440008b9d17aa062428f8b6e800313b402680cf0792028c37386e5000610646e88df307fe000405284c503de1532550c02f0cdb119422e83ab0a27144c0c5819f16b6147e0298aa08a27062c5c2450988ca1174575402f805e05ec2c2891b08b20354274866d005b01e416182b30392186461884ed005a06dc3618af917aa37cc28984010bca10f461a44e980f20b0c15981c909d230c40db8af4805f246c2cc802e89d31424274851e805f13f45f0818917c2062c5b784590316061c5f38d6b007e30cc0178ba8953b186c30b8f7a8e3b0be42388c5c82f7186c30b8a9d17f613dc38e891b12a614f454e8bfb09ee186c1618619056605ac28a84e5002205ec0e48a9d17f613dc30c861b0a2a2f2c5b0818916c62a8606d8c4a953b062c5e5471d97fe1c742ae4a778a2a246a38ecc070667166c48d402d805a0cca13dc18b033a2f22017cbfb005e1c74361403f807e09ea4b1c78f0a861de24a4c18917c111661a884590ce625244b1835f06b22fca4b1cb6b06a62d8a4a4c45906a219cc5b3894917dd116622c805312a511661a8845892af255c4b18c1106a6307a4b1c36706aa30324abcbef17e60d6c5fb45f9862e17e24a9c46519f1253e50b89e9051227ea4a4c36b18190fb628186190c2e0fb21a2cc8506890cce1cd833287db0fb42ec49458c2e12fc321471d8e3a2f52028cbd100a230324a1c0df0dd1241630d861902d60c8c28184e487b70b7c1ed40a98776150c054434b8696258c2a589528697151c2a2895680030d4c1ca84ed0696000419943b385de11c41d943e58ada077a0ccc3e50ced06361448f44830706640c6818318a5209e4138904914308bc1188cca904f209c1ad88a0920b34e46b083671141144e2898df49143350c1aa8d5c904f35241a98d6c8e3734b47628d308e1312345ae8e188ddf12041fa4613891e12b433f8be48b7316e44a483b512a516e61e183bd166514e62468b0689ab0f041e3894488bf0b7c31443db8c7e18aa1eac4810866365a1d9c2cd1776317438687171b2a199475b85ff061908861108f171d550b9e23988de85830bec6c442b189161094255427585a204fa127c2f918b904f623e813c835b15fc0d641cd8582011c29e82b1039103ce17d8bb48167032c0e640ad892a0eca051c353014502a6238845e808302a425180ad0166037402084a3015a057c07985990af215d41708a83154d03ce25180ad00823474323407186760f540124041815203cc05b84a1094602b405986470bf20b8c0208c4500e239cc0d785391e0d0106056829b008104a61658d2481e7128c0af80ad862e01064a780a9008202b4251863d1a3a037405940ad894602b432340b39f66038a056c0a9075a0374054804118aa167454a82e103920aec18881c7075a02cc056809b02a604a40798323064a008c71583831dc2122420e812b09563bd43858fbf0e9a20dc4138ce5108103ce62a85210152113c54a804102e60b842ce8a83049a0eb405680b30172026c0a9802508520f6c12780f3083a0e0c6848346849f195477a85b11e2503ce1ed82e101e609542dc80f5020a29da079c3db049e03cc0898e4b05cd04a62278a9502e60b84541824d0a52135428b82750c2610742118129082e378474d46139f7e0b9e4ce89a11cca2632126c4f31725087e1758bf481e3123456a84aa8083253c02040ef85de0bac1748b08808302a41d680b70e6a01042ce8c5480eb2674212899680d310bc03440418b460b6c02080750a42148c1c183230da2093465240758152) (q (ReplayFast.packedGroup 6 0x144666f818918a1059628881648a9b36b409f451f9a860e6c64f4513843a0a5412a4509843a0a54139c2fd04e5140e17c80f089df1e6c06d87f6898b0bbc62e4327864a0c9c61b8c3908d112f608985e3082d12e61de84ac88c719fc253445588aa118c0ac87c288c7118c25c445586160c8c27484cf09c213bc27d82ef098a115422b8483090212f42ec8efd0a06036c46a88b9115e0a4c38d8bf90536217c297829c8a07138426785d90646318c4098d551b020f8c66544fb9042036c46e8d990406218a277c4ef09061312277c4ef03ee2022277c0db03ee21ba25cc4b9098b13a4262849907de166c26044b9811212e2276c0db104113a626284d7099e149a1b0c4830c2e0c94193836089a700640088b6889930efc64e44c586460e0404487c68973120c44d80db10190d8609b836086eb0dd4455854b10a90dd62a18545109d0db63da87bb0fee1f4c3cd821919fd0dae17f8be886c7125c2604361893611a2044c08906a20d7e00c801100cd0d564ac836306ea0db469b435386aa0d84639408981120d4a1acc0db101d0d4e191835918e231dc1a98c7a86b30c8c1ac835f06d634d21acc3231a760d646ab44b7891e0bcc27d44199146170445643ef893238aa022c5e50089036e06d835d06e70dcc192832707de05ec25f84b509760d4c60c8c1b08d10fbe191841916e20fba20cc32312ad0fbe19183ef104d0dce1928323064e0dbc41384bd096e255c5b8846886df0c8c25f84b50976301c6028daa86b7135c267852481130224191835a86d30dbc77d435d81b60d4400c801100ce036c1b9835c86b70d9c636835b18dd0d9e1b3835518e90d761a884d7099e0c8c1ae8c6f18ea0d5c25c435d86a2135c267835d06a60da42948c7886bb0d4426b84cf064631b41ae852918e50dce06d835109ae133c19187df08321c3404484af06d60d7c1b985291a6d02261b6808888331f3406d835109ae133c1918371083234cc1b284b98a5231f2259cc8317f90f861ff8ef680cb006400880648497059c0b48652833311fc35b8a8881b70f843ef819901b605ee25f84b5097630ac6168daa81b7066425c84b30496036c0bd44b9849605ec0cc84b901b7036c3e944b9897a35b2259cc1f183a12646d5446380320044191843d80c60e0a125c7c7087a10e4125445981be0e0a21ec7df07c31f340bd83e10e1a10663438d9517060e6c54443e1833211fc25784ad083a0f821ffc08119a10f6e1ef86b082f706641ed847f0fbe05ec5c1868b0d0e1b4c38684ad08920e7c3e6417b82f622b40bd81990646350c1ed87df08fe187426780110102021c3c4885b07da20dc24784ad0e1a36541338a8902fa14f47208c8082f706641918d4307b61f7c3e3847f064a1f34040808707fe05ec33b87490daa12bc256841d09120e0c1c083ab0752037c2cd878482f706641ed87df0f9a0ffc1918bf117e6187426b84e10b8205ec2438dab093a17cc45d88b30bca35020bdc19907b61f7c23f84191c56113c244817b0c4d10660cc83231a861f1c26b84cf083210743a183808833170c0cc83231a860f6c3ef87c709c212bc69d870d086a106421e859b1a8217ec69e44199b2a2a2429e861d0c96215443c831719010ffe16c847f015233bc2a184490d6d0f6e1918d4317e62fc41f74345897e350a0ccc7c7068a1f341b883db03321f4a1fec4b9096636aa0ccc19907fa10e43ef43ed864a12841f643db83320ff41ff861d099e13841ee85d90fde1c340cc83230b82355425f83da87ff10dc3ef43fd8332107423f87cd06e21c34255848d0ffd0fb605b83aa87b7066420e847f0fbe0f6c255419983320d161a287cc83330664191838307fa0fb406f872887db0c8c1c083ed0332138430e84cf049617642ce86410fde0ffc3e9440585de0c321ffc47f064617046a687cd0ffe1f0c1cc82ef052604a21fec4e10c3a133c12585d906460ffc1fe87890ef217041a28d55180630041f743fd84960ffc008801f01220b641fe88ad19ee1d2433180d517050ff619183fc87ff004400f809106461dec45183fd81020d1464c8b87096e0ff20ccc1990fbd0fb60cc87df0c3a1374267855d0fce0b641f6868f0e9633bc3e643ed970601e43e6834509320c8c28783fd073235445ff83ec87fb0c8c64c8b8907d90fbe25b83ed897a36aa0ccc3e103321c341b887cc87c31224247848d07b639d44a3812710810f6e246848b118d06660cc847f09560f263f784250fb106660cc87fe86e30b643438d951d762e0a0ccc32303321f4c1b886871b2a37c4748419986e20b643438d9503310dc63a8837086f71d9c1de882c86e30c9419381311ea23b821a2c397072a2dfa125c323064e120412583f7057316ec07a80be84970c8c19386ee82f70c8c19386871b2a3a4433b80f50b760ff206dc3e107c602fa044c32306e20d8c69940518992134c2b0404d85ae15142388620807f064c691402d8a663d6c2ae400389060f6a000c00100060f743804003800600fc5f1802d183e00044828459009a308c28b8c0d00a21014614404d800600fc0ce8be2807f00b40008cab0a0611542318249007d010e30286091852145c611402d805a000c0218c22805b00b40008cab05660afc1bc824b0689010e001804d0086309a026c3ed0001010e28d802d000232ac28182b3057e16ec12a83ef0e82) (ReplayFast.packedGroup 6 0x46192832700ca1f7c1b78741095a1c2c3a6832302f6004400f837510821854697882486eb0c9419380650fbe0dbc3a084ad0e161d3419183750f5e18543ff4375864a0c9c03287df002203cc3ff432780ca1adc3ef432386461f9a192c36f064601943ef801f064a0ea41d6849d01360c9c41a88d3102a22fc38f84731b261c2c15888ca864f01943ef83bb02f6007c1d680b901360c941d4848906de0c8c19388b110ce364438f436f82a605ea069c2fd01a50db614a865486cb0f1c1afc2f907c90d7617f8dbe86470c8c277435b891a12e21abc46319b50c8e008801f0ab218f42d240d3852a034a085c49d083503962e0810a8113179430940458d06064c0cb81811a15006605c83ac802301943ef80110032149435b8325003e0eb404d83a9093a02e41f68045087e0222022c89f157220ac4488897084a39fa00cc01109ae133c29484dd099e011400c8560808b0114008801f0646356c6ba8d3f1ade0d5c00c80e4808b0d6c008801f0a7a01141ae836d06be0d921aec63d0b3d01161ad801900890d6e29e8065003e0d6c2d2863d06de217c1ae880686df01941ad853d003e169431e836f115e0d74407436f86b614f400f85a50c7a152c3fb435b80220d6a1b6c84b111e151c44a4359891a3972193c82d077620d2008c01f075a026c19283a909421224008841d00ca1f7c35b84ab0e161c346c986870ffe1c7c416880317fa208a0bdc01f064a0ea4250806502b9006600f84dd099e169c2d1863d0ac90046191838300320044031801f075a0c8c22c40db8cba1882048c2c306d9019600f83ee80472ab4013401f8046007c1ac88ae803f0c9c011817b00ca1f7c22a84dd099e0044191801f097612d40ac809106ea15942878dab01b6021c040876c81b70c8c06d8b95072a2e22193c02302f601943ef84550022007c25d84b502b202443b18375103a137426783230aca201c287854b01062e546d5417b82f60c9c407847f004622ba193c17b08f611f4011881c82f71f0c0bd836f064d0dd600c80291b560acc16180010385008e03287df08aa12d425d80230032004400f86171b3236ac1b9c09700510dbe03287df02aa008c22a856906e60dbc1ba843709f60bbc1bd87510d0e0f241cb87cc87932a643cd437b9c6218dc248883086eb227c447880d10560e5c1658e311d6a05021b0ccd503123122193c32709da01943ef836102b50c9e0bd875f00ca1f7c3cd82cb08aa15a43e683b9111a1f1c34284370e9a1f6436d87ee82f701943ef817b08a9036e22a8b8b171a12ec25a8daa80cb0f241ba806506f6036c3ff85690d6e1bbc0ef832705f21352032c37b01b61ffc24680230ad2166c2cc863d062e1b1c0ef84ad053e0be4385870d0e9a365431885e309aa1b1c2518011003e02443648dc70c021074032835d0c42203c2a58806864f0c0409b84a106f6036c01186171b56121421e8597064d10f616f861706f6128c011801108be10f47018f0104921b4221ec37b0946137400f81af058a3c0411e8f9287fb02d438a43c98f86036c3ff856907fa1f3206dc0db06f70fb43d087ff091a15a41928e3105f61d5434b814901360eac24e83c90d6e03c206dc5690ffe036c01187790afa1dbc17c846f01e2149400c80110646107421e40db80460ef42be886701b607f444440db8ad21ffc24683bd004615f443382f90c6e1d5434b87510d0e14940088323003e1adc048880f01b6398427480f11cf2213c16f863d083a0dec2ac81c70cf60e0c1808d6b0631149658783bd0786223a274c78f077a22ba270c2db0b21134e0da8c928833123431843fd88de25321e2c2f503bd0dd62be802280cb1b1c45788dd103a217c2468064864f0064008832300c60d941c287c683c3026c68040658dca129a022c375119a217c2a388ae8047135c26e85830e3613a4267832509c21bf42ae86c309320eac0f080b90046019421c84370be61f9c19387950f12258c022877e864f133c27085d90fee05ec1df84bf09761064193406589a6149403288ab0f0a0ee43a1894507f9019626e84cf0aba01943bc878912c60edc28e8d6e80cb01941e24525912a223c3bb83bf02f50f161b283b9078a22aa011c4bf099e135c2928439086e008c0ad436d80020712011c4d309ae13842f98023097636aa011cefd099e13842ec8023003204ac15f82b3000209f412c831904fe0db2361c6fd0fbe1b1c26b84dd0b061c6c274841d0ad21b0c27682fb01e11d0e1918d431aba0d5c6b946fd89ba135c3a184990fbe12242c184e9083a15a435b84ab0e161d3438d86fc8e87135c26e8583064a0eac05c861709a636ac241871b02b913b627688dc8e83123424788408e53000416182b303891c6e19284a101860eaa37ec7a11c621ffa377c6b7091a077c256829f05f61c343b388031bae20b22dcc0b502c5135640480db10dd0da62dc83bb09a90d96191836918fa0d5c1b28c6e86d30c8c69983691ab11b9e1d2830c8dcb39f438646d185ca19ec2ac8f891f251b2640c80db11a900fe0cb803e8d871b0c40146c788e211bc45746c381b620f235bc47308de203a33dc2e50ab218a2336c2e51ac5192e28d860c8c4f1214304c63d0ab238d22bdc5590af517ee31e84308bf33674740458d85de16322c8c2950e9d144e16d85128b1b0b247ab8f5884d3086414285e904d1))) (q (ReplayFast.packedGroup 6 0xb3414785f90d810ace6e682b0854b109451842919dde0c32141c71f1e5238c213dc68517f909ce215850e833b10cc0ce423f88e212aa11ace91044303d41ea419f82da0c1c0cf41b7891a18da0dac63b135506ce13987ce832f065c11f876904161e020cbc773111608344244181891e0b5c054402980520bfc3d581ef0f4904ee0b588690bce0a2c686818119d5025e3a6810f03aa18da047c1db03b232ba02ec439135500a6014805d011e04ec007816b003a2f1c0d98097173104ee010800f0212134427186170bb60c5c11a87b2811f05ac02e84d109c600a430b85db02762f040c08bdc80bb017401482b30c2e137c268816f02d60074047831904a6094455183ef07e61c8c21e83c9170221345de839b1765023e02e84d909a2149c0148295011e215c0b6820503de1e1c43481e303ca165c06e83c8811f00a43fd84e309b217d4268852702d60e5430b84df09a205b40b5859b07de07940478bbf175e2f0c0ec85e710c9023e0c08bdf17b2179c0da884680bb00a40b5819707c900a6007816d002e05bc00e802905be0dcc162402980ba08840b6801702de0c4c014405d8442023c02e82db10ba134427185db02760b6c422880502d60c5405f8d311a0603d4450405d84420174047c16d002e05bc014c2c5011e00a202ec31504420174047816b036e134a047c00f003a03840474221854a05b40b782c502d639ea059c27b10e6170443d405d808e36d402e80b2832b0654288419f816a078a059c2db001e005c0b58313062a01143d982a5033e037c070806706a20dfc1be82910042003c084822102d6009c6548cbf19aa323c6718ce703ae012c01583e30165067e007816b0ed21cac0b8819f0ee20a0c67642a585b61ecc18982a485230a443f542a582d608841b081870336311a13dc5c30b9222d20cac1950302317a139c7b301fe1e5a095c017004205bc0958f0b025d08fe104821510a508860b887a4833f05bc139419d89020d8a09dc857108a170c42e405d840a05b410781f904262124421885305fe0172082c2811f0902ee041808114e500ee1a5891f1246150c493401b8036073417f81a505b60af40f283190176095412887190276381c5aa401b820a02ec17f82db0632006c01d81c11d6500ee17f8105034a363401d819f01ba078a00dc2ff0036368416d8db5034a06746c681750441067e70081e2833b02ec08281c104ae13e40ce82ff003636842ae85331d2d067617f81a505b63a0c00d8db50aae12e40f2410585b606940e182ff0036101c27e8e831b6a135c1ae40bb834a006c16d82ff017608fc0e682c481770bfc0d282a481230d5419c836706a631b2021c043012206740cd8c4e8123010c674819f1891010e0c98f3480370b6c15f86170c320004129801b012213e42ec82db057e000412882ff0586006c129809109f203d42dd831904f6186c30c861707e20fcc0f286150c86055c02180bb017e20e476088d881772004760881e80870fb428a83808037108416d82bf0002094407a82530b76186c16186190c2e0bfc18c80bb02ae12fc3208f25003617641f9833507920414536880511fe29bc53483ed077e0dbc0218be2820b02fc57f8927155e2bdc7b286850279006e30d82bf05b60004129861705fe0c6405d86411e4a094407a85bb0bae006c1e4845c81770b6c30b82ff0632190c16d82bf0002094412986190c2e02ec01981070bb2316c58640bb85b60afc000825104a6186430b80bb020a176462d804481770bfc16d831908420b0c0ae863103d23c8405d46318002166c0224335866a078a30ac2c3012216640f2442185fe0b6c18c8159084111764b580bf13711086232845d0c2e1084321401b959a3bfc00d45e982360a142f482f31b35180623e80810251168e2b481de8b233d6460786b88aef3ae41d681130ad22db22b3c4f31ba91596245850e8abf3624346817a8aa3123c56343e7891a11b432e83e68a9b14f476b41bf859615340bd41bb87f2159c1fa406f8d0e36547488da70c3d00e60dd81bf0589004603780390021149628c8dd30a660442287c46d095513ee3a887550d0e1a5c0a484ef9d2219f45c144ed891e3774254401180223222110c011044101c600880708853004421444e980223362272c0111eed13760088ebc89af004478b44d580223082153c011054d02ee00880ba899f0044745413b802204ea25dc0110aa112e60088576896b00447384489802239a222cc0111ccd0236008808c88ab00446fd443f802237aa088c01102210fb600884e4804b0044012417d806a05f21d4c471091a3174255829f1525036e238848d01b50cd601c8334874b0574199c14b083509ee1d4827b07da0ccc1d24235800208d45d88bc104662e8a11acbab046208d45d2443d832606045e443ef8b3a157a1e4c00107de0f245de43ef836a06cc5ca43a98752065c1f6c00107cb2ee40c08bd4832f00040c58197175d0f260db8b8087530e9430b891b0b360ea2199c3330a550ea618b8644874b00041cacbc703022f821bdc3d108660fd21bac2bb055e09421b7c36f06ea326c1ca8c9686eb0e641cd8d3a86df359c65083971a8d0c9e165818c864b179470c40658de21b72008c01100ca1f7a00fc47317760e940bd40118946004400f8162864702d41838dda803f007c1f7801107da057a0bdc2cb0809) (q (ReplayFast.packedGroup 6 0x1f5a203c2ef105e0a4c7d443d98c3a144418584e90c8a0cf409387d10f720a247d4433d8a763a1475c83d707b2166c1c083e3067a0a9a119c2ef041204cc166860f06420c7c24886b10d4e1a1435c873f0ea23a445c1830d03fa187c7c08d8900f208cc435853d10b2101c43e447788fe11dc408455785de0b340df8221052114ce23f831b06420fa42e087ec8a231f040ab84930f3d13a624d84c108a21bac0a5841287ff0c6c18f8eb108fa0ffa249c7fd09261f2a13dc4950c2204d4190831f0f321f9423e8d990d6209ec3d34493892613a424a82fb0c2204d4190831f0f3211f435387510a21149618d831f0b0e162c1ce45118fda36243eb450f826a0c8418f844d0d32051a274c49509cb0bec2bb809b09c705245b286970bc61d5477184df9cbe3b8226ec2cd1d01136624a87fc89af19040ac87990fca1d747a187ca819704d4190831f089a1a6434781490196050226ac543151106662a1819889a70c6c19085c108ee1d145c744bb842a1f92221c4430df20b02249c41d086e10e43eb87ed0fa2124c09a8321063a134c20686f5097611e43cc44d38bca1ff2268c5c108ee0fa225dc4450c221ff225cc49f1aed12d616d893c8913173c1b642b99b261d3415c445d884211666e7819686b711ec1ad4445863e0c843534443888a110c2f2840c887f0a2414289d6850327841408a06887b0bbc16683b308e20c34302860719e22b2a214c4af095a12342478add08562b4a210c46f06b510562788528802f0f1c7274011802e00421f9c0170a4901c600b807082df005c0b743f1802e13a21f7c01709c90fb600b84dc87cb005c26b43e3802e1352153c017054d0f2600b84ba80f7005c03d4395802e12d21bec01709110dee00b8458811b005c0464373802e1b821b7c017087d044600b811086db005c1f64025802e00921b3ce490c550d8e4f389a703e226fa0d8c53d1d4500a605b8162802f005c0d88028802f1efc1018016836306c400b418383060d866878ced030a31aa1aac481087213021a9c5691b810ce63a68d93092a0ce40a3435199e20b021a5c1131e190d0666d868d064d0ce66f28be4864b0f442198414858f0c1c0f0406d809201b4328412f8c4a2dd2006c4511ce61bac374841280130034004812e8557039c130811c849b0bbc2468f6c807f00fc013403986062fa2010c28f004100060008038848b12341924231826e1bfa02ec48100b908be17e836c83ab12041bd417d89ee05f20e8c001178d024e0098092836737fc1a0416f89aa10a2007c00f1e7105b600085a082d713c4126413b80020912062c3d1086a14ea059cd270cfe0b02010c6e70955005e3d284df09b205b40b7816b0042005c16e8a83038614f402380b30ab207842c1830f05fa0c4409d81b301ba03120d9c08f197a075c68d413b89b2138c43888650bea04ea059c7f302da05ac16e81c300f22a0c29e8b7f0f2d005e01087a502da05ac0d98a83038e363416382e50f7e1ecc03c8797016607540fe82eb045e005c3f9813300f205ac3078b830d0a1a3c3a58677045a08c408781d103a60374653422f8f2e1e2c23f8129051e1e1a0eac79710da11fc5c1868f0e961b0443441b380421e943df81b303a9078630b8f7c83ab1eac0ff87e283671eac2ac87f305d61e5c16581330a7a05ac3078a89014a1cfc3a4827f0cc606cc74887b3045608bc08781d103aa33842cc8cdc825707640ed8cac804300843d2816d02d604ac3df82dd003a0daa095c0210f4a1efc007816d02d60b741b58e01038500863d2802102d60784172857b02550786010830b0166058a010c797059600820cfc3031f1d00860cf81e10f39007606e81c2802f003c00b8021003a04a41288473114d07860f0821102d60aac467881f1d02053c35d826711b10aae0b58287030e064c1468887175e2eb4297887e83c308440b581e106260aac181827f050e061c0c98a83008a22042ce8ce086270c4c74041e182da07940f1856903c10ae65f6871e83bb179c0ee425188fa04a20a7c2e50af5031600b801d029e031211ac04100b5065e168888c82573cec0b6816b0256065c17281c2825705b40b582df038600a2084c2cb08fa04fa059c2b90fe604ac3cb84d1001e008427182510fe602cc0d98796816704ac3cb84d1001e008427182350bb604241ea80b30fe508d63cb812b04fe0b2c19c87f30f3a1fac1768e811f520a4435d87cf0b7608d219cc79704fe1fcc0aa875b04121e9417083390ff508862dd822084a3176c08483d5016508d6343823483670b8412840b3816606cc05f42b984061e92128c16f02d6094c15c825086730bbc165816f02d611fc1488a13037d04ae3cb83390fd6138c26c85f3069609fc095827886971fec177834b0abe230a1a5c7fb05de138c26c85f3059605bc0b5847f06960a440df85bb0b8603d443a825905560b847c58851041205543be434b85de157a19cc797059605bc0b5833911b2231444388d706960ba419382910d721aec2dd85c31b261a1c43f8d191d2220fc07a825905c2218461281550f210ce6165816f02d60bbc1a8817b0d721aec3a686871b2a0ce46c488c305223a445c18db10b7603d443a825905c22294043885086a30a4c3f5434b910e0a2446b433991822f4c44143358bc604c2189c6b90507364c3a68282857f0b346fc861e857b) (ReplayFast.packedGroup 6 0x14cc59141ad835a0dba2abca2b146d15461f184d38a42169a22dca010332134c0b18d9908b511de24b84768a672c8466d8b1a88b7116c479452588da11bc59d42ad8842287a08ec11d000f0ab400344d391e6134c500451388e611bc54845118ab6154c1b6450f9d920c9a27dc213169e2d3459544ef859a367c740406d89d601b21adcef71b9e0d6a23cc2d102811116177844480db01b4729447588ea11e2274c471095a373471044df8d0e31a226cc2d707c101fe03f8083010229aa03fcaef00fe2a4226bc48f0cce15420ccc1991479124e2be835c833323cc0cc8493143d134e10a8a3889a326c41058a388927124c4cb8209136207f44e48a3f092a3dc44f783b914750cde2d58336892708244d881fd139225ec7a1863314710cde2b983370925131e30c86fa80db1c94249406580ca01b2261c06509f5130603284ee897701942df449780ca196a003c065000d124e03286be88f30194362447780ca131a23ac0650cad066623a8a010332287c4bd8a3f02ae265c6dd84b3136111d6500819911e627244bd8a1f08ea3bdc3428d931cf228fa221c443139111d60ab899681ab03546464199833205744798a01042a28e40fe89c90c66116e10489b0888b0bac58b4199833228da221c2011471066651f8a3d11e625ec2468a3b08e206641ad8a1e83331c2c386874d0d0e36546728e910d8219dc4f780f50332276a213cb3f1cca2c9a204c2d3015103660ed80d8880f08745eb43d5852a0f521ffc3c714710fee35d832687df0a7413c41b188e2036c0d880f087c333dc6e6827287b319ec2ac8ef90b9a0f8c0b785210b3d08fe35c870b0e7e0c3411f86071f3d098e17d8611026a364c3a68263021d0f5616d821d17ae0c7a1dcc2cd19ca1a340c643b78dca30221d8c47d05f609445e78a98864301942e180491b6202fc3a480e701f6198c08e8b830e061a0218fc6930ea22f9479985e30226034a014c0290e2908ce342870b0e7e2e0c75d84ac80cb01943fe40af883a08ca032c79900ca11cc190831f1cde1c343a887ed0562336c3eb87b907620bec17c879f015e2f143d643b18f3201942398321063e1844099848d0d421fb4737870d05621f5c20e839f8ea206d218ec2df07dd0c6e1e88f82846f08641428236856717f430f42a38e9a06d2132c49f072a0542119c45b03d506d631b86350ad2178c26f41998b76144a057c1270f3d019603287dc815702bc0558024819711c415986c080cb1ff43cc87ed033201941198157036a1e7c18e81330886032a032c0650fad06d621387c481971844190831d063e12442f2826480cb01943ae8159033101963e580cb08661f441d880cb083a019423a831b0de606d429982a2836b206c0da881686370ec418d831f0da60e7c040879880cb11d40cc80cb083a0c6c190831f1826000c29e85bb00c90ec611987c507721f2a151c4790332032c20e831b06420fa42dd80030fe906d618d832109a1032e0658199836a1f02065c7cb092e032c0cc879907aa056423e82a307b21d72151c47d026605640ab8321063e0a8c3c9878d0f061d943088c131b32125429e83fb0ed50a8e23e815706360c8418f8081073e1b8c369868f111a0a8c1f0883b092a236a0ccc15902ae032c3e58799026611f40cc83b706360c8418f878d0f261d946098611092a14f41d843b788fa0c6c190831f01020e7c37186d30d1e2234151815709b21e7a065c1590f96125c11983b707fe11f43ae83b911261904260815709060ee44148899113a2ce424a82fb05b2032a1ffc3ff10150f8624184c087b30c6c18f83e087ab18fc26b87f484f710245f241b5836a1f2a130c47f0aad06d6130849304f6120422283d5036a23421eac44504f60984249823305de0f6423b8893106612ec4648407117a0f441ea8f3110ee125c164859087ab18940ea84c307a912ee23b844504f6124c0ce8431117a21dc2c688c888ef111413d848104c206d21fdc08707f5101e2138406888b0f643fe87f5088a12543cf444588f61e7c3088321063e04d435786a70eaa1a4c718871f085b15a4756427b87b209ec3e882330f8a10b43f6427b8fa21fb426987fd09261e7c13d87f487ff0ee43b0426184c21ff21ecc15507fd098613083d907ff1d7422283ff0f31111611983b90f89098623b826108fa11d4408426188ee125409a82ef0c221074190831f0d62111428786850d721bb43a88be509760c6c1908817116e04245fe817b1e8e0fa407a885904fe098443e85bb05c2379c44244bb883a0c6c19087d10f320fa42ff817a88ef107423b4493892612ea23bc43308ee1fb2032c39d00ca0fa225dc4bb0f310ede1db83bf0ee912ee3cf84e90975066618d831f033112ee0aa875c89271f2c3cc823309b2124c308889d076e0c74605449388fa04d4190831f0d5e1ac43aa86d90a4a38c43fe43d982aa1e7a119c4930f3e055425d823309260f643b2883b090626ac28884930c76085441943d987b21d7224dc33b1cd50f6624d84bb0aba120c260863b07b1157611987f489d30efc1ff44bb8a22107421b87ed0ffa11de17787d7080f0c8418e84910bca22a46c44233846610e420e85110fa2134c3f643d989761442119c75d0ffa14441ec87990fae11fc11943d98a220f643cc87ed08fe0a4c2ab43d98f3211dc28882ef092608cc3f6840707b2))))) (q (q (q (ReplayFast.packedGroup 6 0xfc2c88188802317d42e28e76801705fc01883a7007e3eb416e84a3002201ac029802f00c6312c0058033006e15ec0e381c306021ccc15d86150702031420e802304fa17bc2f883c90b05008e16e8a8f0e6612742518f5d04b2008c2bc85590792121c2d940238d0234540c58d72802305fc018803f1f5a0b742518011004e008c7804027874e1274013857901ae16a42ac802c81af0bf439985230e520f8c25a85ef013b089413e402d870e10d4016402785fa0b742e38e1101ae0aec16181a9096a1cc42c14023807e004414c802307b2004401f8031074e05fc0118579093a128c37480c5005a1ccc2918729004e0f8a016c5a907921864013c3d7090e11a2011c03f0b8e02747088385083a10d41a3803d151e1a047b34011807e3eb416e84a31e0200c40bf849d007e3eb4251802d0af2004401383c90045009e17e86190bde12d473640238b5214a427b802303f22c2a011c02718fe061468a4011806205fc01684a3007e004470f82991f5a0c3c0b6802280230a642bc849d0b5214a470d84cd04ae13dc67d872f002239b2016c03102fe12747d684a31c4e17e41378617005a1ca2137c30f05ba12d473685f104de06a42c145f9893a1cbc3748e6c8af706a474a40318af600fc01880ce898f0bf426340d7870a0e1c21a8eea819f3da406b80cf188115ee01f80d58af6035432644199ba618a42428e62807f128c0ae8f3f007d0c4620c83108a6f185c29b426b84d617e229bc48519ad13d652889cf06be292220cc42b156e135c4e34311956e135c4e740778e0a0484132839100ed095e2788f4a832b09b46258256813b0e1c1c184f50e6d015628b8e5e80871cf429b403f8d423eb416e84a3008600fc0298eed1896195416181c2807f3eb401f863d00860c44350849d075a1bdc77485690b320654232841d086a1c1420d8b3d0bc601541de8419162a0274568441981e2093c17d8aba80ab12bc385874d0832181a01fc4a31f5a1a840218591062e0154321861700a60c5c625863106fe00fa32ac053062e312c318837f0089015639e838f06fe00fc62580550a6f14dc32a463180a60c4432784b5005e312c74284170d96071a232c69d12a21caa0cac6311d71010e7d68311062e1a8425181950d0618f411a8187077a010c2cd85230a4205bc770846708c2119424e8fad096a0314742841b167a28a4512841d0bc617bc32b44b5829612d2021c317070a32ac02146839f5a0c5c2c88186832b3eb418b82dd0dd60eb4341859b0e6e1ccc38c816b09ee18bc0c38195078e0ef40518b450b862c7a25ac00b05ba1ba47678057096a37bc7058d868d43387c7d6806b062e061a341c31718a91a061e383bd01462ca47328b468cff261452989e51b62294232dc65b14f90fde01b803307ed19f602a8d768ccf2b045598e3d157d19765628e3d15b9196e53f86c114e9195e732824f160914de24e86eb075a1bdc20d85f10a6d195624e83ad0dee38a420d465185f2077c28cc56907590e3e24e83ad0756397c1c78518806312741d583910061146628c85828b573d3c0e441878b56066c0c3464d8af632da31dc381070e00dc56c46318c9a1caa30ec71502b918560a5815c8c0f268426b89d281a30be404781de8193032462080d11919033664380cd1971032606680c9187d061e0c38c588a6f14dc2c1460593120d7c4cd41899a2a062463f45ff891a26822fec9a1091a266c4cf89930812262a232c4651dc117e6752836c8bbb0f1c1de8b128bb70b4c1688a86820b27e451a8105130917261dd835e8a0b0e0401b838682eb05d4291850489ff010432680bc867f145c1c341b3867e13fc0d945bf964a2d2c7a38a9a88870b9422883d70c56110c6e942c7834a0b1a19ec5bf12bd02f624e833d072a02f456445bf921624fc7af89668b6b2bb447845ab98ca062468341cb82e6072a2d0c3691ad9167e2478b768b230f1c1de8a2285030a042c840a3878e028a140c28113ea0a3c4ea44fb8392071c0d3817502e60db41ca84fa8b230a044f3443f8b2223c21f3c96512760f9c4ad4281887e0a022c8c42b11f111b6238846d12b915ee06780c9193d04961f183ac80ef04941ca845500ed15ce1e183bd1669157e10a8a4c89730f4424f84b9083610742f18c5c8a6707f410a89cc898b1bdc29d841b083a178c2624501883a3ae227dc3d70835029e053853a89530b247ba44438ab6177a213ca51085628d21ffc49d0bb90ab64aa83bb12c1092620e82a2829f1cb40cc845b055a1824242845706b219ec2ac82df0c2e0c0418c8249034a053c63082c50a0216d2124c8f306b2116c12483ff09c207e458b8b0108ba2c421ffc1f914f1092615684a30332116c304848506b2155c21d82df06020c6433d85590a2623cc4bd83ff084e318412481a7038e00c46264427877a14cc254848d16a22d24596823716450ffe2138b40855b1cb41ff81a51ec60d640cc84a311e617dc15684310876155c27d8d8287ff0ffc479435988b6066431f8a3711e6116c0cc863d088625ec4d8855f078e2d3c33883588abf393c2aec48d147d0ffe4bd83ff0ab9110e22d83170886006c0cc863f11e628dc4bd8a3f13b6117450f42ad92f628fc156870b0a661d3459f8cdb164d1576239855d147d110e479845b033218f4221455d93920d7c51c45338e161c343a68687032e) (q (ReplayFast.packedGroup 6 0x5240a3809b02260eb437b85691da2106a196c9c1131e282c17c8e451f420c3e73f82e7885a03c205ec0bd13f90b0e171837b0c5502f600882c3076a0ef405e402385f2008a05ec46f1382282c47589fb05f202dc38a86eb075a25cc4f38569004619b44d48bfd0d0a1d3466d8a068047008c05e42c3854e0042021ca31008639fa153c9fd0776281213ec98517fa26ea13cc49d075a1bdc1f9841a84df150c7c0426b865e0cb423a426585721c2a12bc47308de25da123c9b506be26ea0e2c1f1135906ee073806481df0b8414d80628087026c08980428023004439a409d923224bc0dd8936802300440e2809d01de091c4e880b70e2a274c4df848d0772273a123c0ef094602dc3238224848313a4710854b089232ea112ccb70253075c68a40ef8252004604e80ef00222392077c0b70e2a03bc4e981d992da273c4df84730bce14e2094c129038b002c04e8011192105ce0f889b4825302dc04e8129032a07142398224825302dc38a809d025226144c0897712e2179c237870882530bac23981730ab2089451489f914a20a240ec812916be01e414b81c7047732ac63342258a3225320b9c4730946192427a81730512076421882971a51076619386b90d7a1d3436a8cdb084e12ba0e2c1f112d502764e08fad016e1c544fe8a0b08de0be404e41bd83ea26a20ddc48d09d106a64b689d109aa27320cdc9a317fa25b20cac1f11375062e0ff8a4c830b07fc511417f83ae343a0b9c1ff13e505ae19380d183fe25fa05ec0b7017a3ba428240c1891a0d5a04ec539007f279c2f38a06802300fc0058010808b26dc66d89a6807f002c7cc4033851226fa018cbfd1231009e47d88fd11c6111c4774011935207cc4e0400b8016128c79f815c801b011c33581cc80173eb40608031001a004404e84e10c4e0f4400588e511f611c4013841d11fa0ffc470402791fa00cc022816a80230034018800b11fa00440ca89408023002c0608fad0062189c04e800d11fa0b9c48b84ab0e161c343a68d95030a05cc0bf82fb007e39fa006cfad01820274180800d09c2127c0188011086a031437483ad0c760eac2bc85970a460e442328af106760992008c00b1f5a030416e809d06020c6400680310c4e13841738941124a12bc38680110dd2009c0688033097103464b382671215004647e803301a214e449985e712590036060849f00620f440088435018a04c409386e9001a0eb40dd85790b8900467d680c1013a002c24f803105ce0b741808319026e189c251818b024e23f44a0848d09561c346ca817f05f203c42b480108317002c17388fd128204320bac1d91a29043647c8e6511d1027604e810d00620f447d680c105ba1274020806b086a0314098867d1c2a16642cd85790aea05d46f7838106da1bac1b985ef1bc20fe2031cd9500c50276086803101820104035843507a2010427f80bd0b360272086c0310016043447e82e70316065672288e08317002c0608fad128200c4313810d11fa245c255870b0e1a1d346ca81850ad205cc17d8a311cfe044c04d874d17ca178c723417f926624d471e892a82e7244c4878e3d12290436018810d024e03147d680c10062043418b81270016189c47e82e7128209e42f1824f02e624cc49a85c3125504367d680c100620c04086816d886a03143748ee90c75043614c800b05ce25040358925030d035e2f185388063128c018815c808b39fc078803f8136023a018c00b1f5a0114173803109c2127c21f88fd006603c462e85690bc60eb477086e9069d00ce17a803e8063128c0ae84a3008a3eb4060800b093e04342da843f0062156422180330882035c093841281af002c2518fad01820114086843f0b6a00c42ac867b00661104221849f1ea61042019c2dd06020c643278299024e187401980d70b5100c619e856300620f9a0b5c9131cca2442022c0451f5a002c060843f0c7a11b448b84ab0e161d340b58edd11fa14640c2416b82da010406040459f5a0c0424f813702da030431e82dd062e01142ce816b0e5205fc77285670482176475282c507ae069c20d84fb1dfe0e520bfcfad018205b418b8301093e05fc02040459f5a0c5c18080c100823b7c24f804502a105fe766819480af127470a8ee1075a015c1a7416d9f5a030431e800b11f224e42b184a3062e05b42da810d02fe1104661837f0336310a0c2c0f11c620be4486417f887e11b447e856311f216d408689391986331c3018173849e0ea449a416d887e158c47c85b5021a24e4662414b894611042d040c1801623940fd88f6813b113c1fb40639afe137a029c46f0b9101166608044807f0be449640378ada140a018c939199500be30d8f1e805b19cc2f081c48017002c01880c30e59008e20e80f08017128c005815c8023169c2d284f1005a39b2005c0310296008c01f8fad05ba127c0bf800b005e00cc270803700a63964625826d038e00442d3403780623eb401f800b02fe008c0a5802f00660c0416e817f0b4e169429083c91d0606f47b5403385ba0c0418c8f5d0b4e16942788521005a02741e4402f807e01ac70f8188802314841bf83c900223dfa016c5ef0be209aa011c49f0062052c0608023007e002c625806b1dc203147428461151e10741bf841b0bc600b41e383bd0bba093c5a3402d9f5e35ca013c1730476091c71b82a68047) (ReplayFast.packedGroup 6 0x1a41e88347014e052c0bcc2f9066a14e2053c0a7138500c60a980310297286c053c42f09e900c6034841d091a12b4385831b0c09001e018802f000e0da4257870d0d0e002c47e83a7033500c6017800706d200c41e880a7091a1274257870d0d0e002c23784a3012a0ea419d82f9049e372c07885e303b60e9464540a7805e001c1b484af0e1a1a1c005846f06be066a018c02f000e0da425787110cc21c3434384a300160044220814b062e348401880950676372c64d4007805e0d1c003407388de0e0a003c0070022054c039846f07062622039c0070022054c237835f091a12ac38582b91335001e4e98a4d005e029c039801102a60b7c2008006828b2a145fe8ae8800f029c257870f0cbe1c44330870d0d0e12142378a1b09ea26844c287f90a3a0bdc73f84ed0142027c06e853d0c5e3cc42dd89e50c16183423c8275010a0aac07b800681bb14740ed8594814f0ed41dd8b3680e72934257870d0d0e00bc25184410022054c24e846f143613d44d0898513a628d428e848f05ee39fc51883b71e8e091c195809b0226279405381b31cda38442968d44806335b424e80311ace01cc6b485891aca13c42968e5680e715a42ca818f1a2100c62c785871aca35a47088706805f004416f81450c7a00bc0188073083a129406e8111883a109c2728ab681bb12141e88dd30262153c1f984d3022101ce008846f028a00c406e8195091a12ac385870d015a1a1c03982f9069501ce24684ab0e161d3431e849d05be03c40da8569075a3b842278d8b0b4e169403984670a420dfc1be82c3098e05e414c8182832b274c237863d07cd037631e849d05be182433d855907b2114422786eb0b7610642d485690136146c2918cc902de0adc2d88319083609fc0898e4b1342123407884ab05f21c3c6668abe806300bc1de801102a6002c018841d035e10fa018c15300160ef424e846f01ba1234255870d0d0e00c417c824f01e2178c2b4824281bb0ef447e402f828a004431e846f1856065406e841d069e12141e880c5005e0cf418e434f8852109c55b8279815a1c2a06ec145032a0044200863d1ada0374257870d0d0e1c2c2378279015a0ccc1a5ca9f17fa2952199c2f90b460eaa13cc4af0e1a1a1c16f846f055a09e44e942ad95622ff453040dd8c7a02f430485590dd635e42d480dd06f2147a0cac0110c7a127423784a302a6002c04a8c9f01760f0417c853903be178c2b483ad1dc218541a74145828a0db40ca846f091a12b438580ad028a002c1f8814500160044199841d035e0ab2056c74d1b2612740568f3306962f921c1c48d095a1c2c6c9849d015a184c799834b88c20d2a199c46f032a1234256870d0d0e0514005819b08de065417c824f03be178c2b483328677241c5fe892286671274121c3ad1dc2118419941af87a204c4062848505be185c09b83010242049c29b802f072206bc1ca82c506760e0c2db824307e906560a2800b11fa0e9c4e941458022054c0a283f907760fdc20e8195071d0fe6246815308de12b4385832d0c09065604d819505f20bec55e4195883a06521fbc3bb091a054c23784ab0e160cb44cd43f188de1234256870d0d0e0fc41af8a9f076e29521f8caab17fa29721f3c2df134209e617b82791cfe026c3754145828a0f5e1dd8a4c828b00440a9846f07ae031421a8113071e026c0a289a087af274c008815308de109c4d0804385ee010a018c03112010f260f989ba87830f04040808314c50f065ab8900817702ec485808712510eae0ba8d7a875324c453d8e5d15c10e9e0f9820115f50e1617c89888707121424d43739a26075c65a406980d2285c2158a0e86db0eec1de88f6855b0ab44e3842b139d0ab6156842b149207d44db42ad945e07d44d74291877228920eec5731241028e05182ac829f107c2b241258592176a05ec00b029d00f617881dc80470b2c148401f8b96174409240118946057c01e8023017a00445068a2514520f0c21788ef016e1c544bb89eb0512007a0e2ca0d0782288a01ec4a3007a057a0c2c185138900f605e8023138a00f400581c4807b28a401e835788e625da1a3c3bb076a28520cac99b149a123c271417f85d227ca011c0230e6905ae51781130189008e2378011077a0ed405e802302d612340bf80b7007a1c5450b8a19077227a20bfc00b11c607c4472403d85de127405b83ad075613142b48391072a03c4030841d070600f4071416b94a6294447e80b70e2a26144fc837107f5008e00883bd076a02f401188ed142e286c05b871512ea0d044f441058d1a336a011c16b08de00441de80bd020a123401189cf11ca02dc38a83ad12da26fc2b482cb05123aba011c02300163242011c0b70e2a1bac1d685690aea15e401182c3052e0a040bf8cb2820b274c47e80b70e2a1bac1d681950aea15e4172855907e218bc4f285bb06de04120b5c01107760ef447b80b70e2a27cc4e68a49017a05ac35c874d19b62932197c27f1d5d02be24787510d261c345f28e311e661c7c25585e30ad2044c04d80ae817b27f400880bd076a27ea196c2fb065d02f605e8b31002227f45048973077a23ac50383710ea20cb405b8a0b0e2a336c4f340bd817a27f219fc2f9061d02f600883b513f611bc05e832c867b04c42bc85f1067e250c1d642799cfe28c404d811304f10cbe24e8d930e9a))) (q (ReplayFast.packedGroup 6 0x10425289a108a6109c4c282f7018a0dc40898ee680832684237848f09561c341b88984804f009c0a9841d05f21234054842b008202b44b44041876a01044ba8e4512f102a620e82f9091a02a452f80ad86e20e7a054c48d076a0104545808f9c8a0442020c46f06e202ba013c48d08de12ac386837102a611bc24684ab0e1a3654385874d004e336c71e833f14b2295c02084e0804f0cb452f401f800e009c047801f010602744e840a78ad20e8c1c481ea813b11bc120401f811e009c00f800700af015c49a408f804e007c00589a2804f001c00f8027011e07cc047800b137225ac7a189b4811f010c034c8fb00af12cc46f40438016238a018c6d319e9009e01389d3004e007c0058007091a00c402184e913a1010e531835b15c500c604e8934804f007c005800708de004401880430602009c02b806908a6109c0628127012a02ec0b68c9e80d311bc17c84210a721c2c38685e30e9a01a40f9804480af127421f88fd07a20be406b8410804f010c008801f000e009a021c031003e11bc02180570622135c1e881791341015e4a0843f11c2391447e4043803e002c237804309ae07cc4c340318022007c003841d0062009e257870d0d0e002c013805703e62a0202bc4af0e1a11bc12785e300d207cc02b4069824e034c0f9806914e2117457240699b2a1a1c77b8a6f1c7a299202bc46f00ae0d6c5738e6515f9015e53780c114cd009e005802680631074257870d1b2a007c005800708de01a426b803105f2077c2b4841d08de001c00f800b095e1c346ca806909ae00c412785e300ad01a620e8043803e002c003802680632b7c7108ab0805f17fc256401f808600c4017801f000e00440348153083a11bc55b83d1133625a44cf84d505b2150c3a38749015204c4369866308923a441ce80f5065239ac0808e0d089d01a6018802f000e00440a9812a808700c401780070022054c251864309c217f2018c03108de123c256870d1b2a00bc00381a8806300c4237848f095a1c2c6c982f70b3e026c0a381130a0100c6017846f008500be0038011006200bc03440318022001c017846f006204a420e848d05f212b4151870a806300440038031005e04a2018c01108de029c199402f805e274c018841d08de123c256870b0e9a364c79984bd17c900c601789d3005e052c237848f095a1c2c3a68be50bc6364c79981130e3e026c17d802f0e1a034c6ca868708de196c4e882d9170600c413381b100f205f4071402f88de123c256870b1b260bdc2cf81470136044c2808121005d01a60a98988803f004400f815d08de007c24784ad00d21c2a00fc011003e023c0a989890296274a047c08f002200bc056812982a62682075c99f1c42261a017c46f0251007e257870d1b2a1a1c0478011003e1614063800708de0c2c20084e1005e062432d8135091e2ff44e88a891d222e0c33b860f072603ac353402f82a61384257870d1b2a11bc0ba899f030600bc17c80f101b615a4359417589c212bc3868d950cfe0994257408f88de00440478453091a12b4385806902bb054c0ae406988a601a420e831a811f023c008800702ea061c0c781531585063e2378153156a030455f4189895e1c346ca81530ccd060e56e818315bd061e0088007011e029c0ba818702a60b6c257870d0d0e298456f82ad062e018a0c3c4af0e1a365433f41838d822b12053c46f05f203c42b48317014e037c0c341758242274c090814b85f60762090c4af0e1a36540908315062e19fc52989851b2a388403189ba824311bc17b82e70b3d023e008846f02a6048420e808f08a6123417c8539095a178c385814b02bb267421789908297364c7998113082d048609084af0e1a1a1c0088153003e001c0ae817505b60a540a5804188de0be4078856909ce01020bac4af0e1a36540a9846f133e38844c3865d02a600bc16e824f05f2178c18b81b10b3a19bc2d5402f85b200ba0aec121095e1c346ca8011000e11bc7dd81130a1219fc13c84ae82970ab4530806315bd0486008815300220c5c09040eb842e0f7c2d680eb079e1a92090c4af0e1a3654003801113a60484257870b05f60ce2090ca550cce2b0416d8406806312bc38686870335007e237801100620484003801f044a037c0c4412985ee04a42cf412b895e1c346ca846f0c0a298456f84d515b5048600384a30c85029e095837280ab175c0838f22805f0b4c52b401f895e1c346ca81a8800f0044003863d005e0b7c30b801f083a01a42428dd30c5614f42a785550b960c740238cd707c601542d3408f938610bc4e7401f8022001c017846f003e0ed41de89c3011e002c0ee891d091a12ac386868717fa240a047ca1b02a618f4237848d05f212ac078870d0ad21a1c2d28559011e026c73f8aa517fa296a00fc0a70022001c017801f001604841e488fc824300bc251814b08820044003863d05be121431585cb1ba6153c2fd80a7003e002c30b846f049e178c24e8e6d02ba04dc1808121024e335c11383910a19052e00880070c7a35b200fc4af0e1a1a1c31e82df08de128c0a98d6d08821214313862b015a0ab417b859f0136007a056c46f05f205d407840a7895e1c343668011000e18f401782df08de128c053800b078202545cb8ca30882121429b854d1ba5029e4e984af0e16054c0568988800f00bc2378007083a) (q (ReplayFast.packedGroup 6 0x9fc0b5815d12d204ac7b8896c82bb11ec5bf813f010a05720b5c16b02aa02d401c89b282d705544e5415d9b26031c0ae8f4d0176261a0aec9890f523ccc0dd871e827303ec5118a05149629044bf82ef096626d409c88f71d6207f43008685139a09fc7a680390186266a09cc13902aa266a09cca4b12fe12cc4da8a05059a0bbc24a8139147205744ef821d05c23dc44e68a490bca36245b2875103b60cbc5eb415d9ee227340ae82b90d71057617787571c6213bc3498c3c8273292c4bf84b3136a28147b889cd043e1914524819d171e28ba07dc0fb0272288451189fd02aa050610a88ee827303ec09c8a471416293410a815511f904e609c814102ba08440ba4141940a23dc4bf89f305de0a1c300413981f604e40aa8a44827304e407d814102aa25f20a0c14109aa1d2c332817b02aa3a620a0c155140504e607d8155148103ee0a0816b01f604e4505855f11f904e609c8a4b02bb282410a88fa827304e44f988e91e8625c209cc13902ba05d64758f4312e504e650288f712fe02041d840fb82d603ec0b58139147a05b60ba8a52827304e40b68a3f130a293468c869109a905d676d89f682db3b6c500815d147105ae4cd8211131d03ee07d813993e608444f340fb81f6292c1088a0881f704e4063849501f6150c0ae87bd12e6135416c8b7f0e7e36e40428d931e661c7c08a806481f7125423d860f026a2814520897f059a0ec4749861f01f60e4c143817b037e098435c83db145d057623d82cd1d2609ba0a0ca2713fa28a44f58993092a0a42088c4850baa3c12082c2df090a38d431585550a9e172c2a8836e81af1a5c3aa8f18813b10ec6514031853e2232017c38d04d5002e2f2824e800f00bc01889fd000e002a039c20b1359001e0178a29005e289401889fd12ee0b2c003809d13d5001e00383fd00e5002e00588ef041226b206ac2cd05de12341d9843d047e1aec3a68d9505662b2a04ec105031901ce39a8031805e28a401780731446123404e800b11de26b41e38030813b00bc4bb802f000e054c4c982fb018e123403987c9039e11cc04e80f3095a167c4d6870b0e1a0b546c98687027e0504799802b037502760178993013a0712039c02f000e01cc739899280e700bc514848d00e6044447783c3141a0cb43858a25091a00bc7228273143902a63e4825d014e0f544ec40a79b621cfc6c98f3306421c7a04ec2fb015101ce04e800b005e029c2468072814f00bc514409d800e00bc0a98a29132625dc17d84730b3e3ca40ef4073935a23bc018ce4f12ed00be017800700e600c4739836c80630354039809d01ae020c23780a7149a26142a38e4f00622ff2053c0d5000e00bc039844b013a035c04180c308de12342108e4f0e1a25fc4b886cd0a8e029c1e240d791ee23f424683b711bd03560178007089601cc005846f134e26ec17a85390bce26da04ec007005e01cc0ae816b01060274061800b094602540b180d50c7a2a3406b416b88de23f424684ad0e1a1a1c5fe88de82bb112c00588e313761084385874d008901ce0178007016a1c540a980730776052c08882a7025229340bf80190d0a12341a9414b816a04c61838be880e700bc0038307016a054c38a811117d211bc039814b026212b4246820b149904c63868687026204a20a5c96b134e26ec09982cb05d20f14308848d0e1215a425681e90e1a1c5c0d086650ca6097c0bd4073941625cc4d48a05091a0eda018c0310d1500be03989a1091a00bc00588e1130e0ef47278968805f01cc4d08007022200bc039898700e6266c24683b712d100be4d0899d005e1c2c3a68cdb01762632095c12b12d5049e5028a4913e60c9c4bf4121936e2ff44c04073894601cc0b080730242049c09cca0b04222932093c007024e1c2c3a68e310ad20062098cbfd0257082c4b94129936a2ff44bf40fb94963e045024073824203ec005836d00e6293447e820d137503ee24780fb149a3024386868704fa001c07d8a4d077611bc05d89f905e6167c04d836a81f7049c38580070e1a1a1c17f8f65034a1d346c9871f1e66031c23781cf01f62ff4103897e81f72f942f181130f4601144b580d3134a11e413a80fb01ee0192093c48f08de001c255841d017215da090c72d0223015c00340d788de12b4274870d1cfa260a062c303127903061368f2e805f11bc060802f091a0eec56d40c19812266a057c2df1b8a0bfc0d2867b0ab202bc66440b18272318429e8da9011a02c40f140bb817200e2057c55918c102b631e84e0811f0b64237823280af02e43894043852a006a020cf651e81009e17f81a51a9d007e1dd83bd1261004677c85cd07c61692003c007138a001c1ab80070022002c4778a2905f226b44bb848d1c86397412486848023001c4e2800714520044003835702a6264c0a98a25067e023c2178a0c800f009c020801f077a001c02b80270082007c1de80070086259c259890a8087009c020801f077a001c17c804311f502a6047830e8087123416b8e210a961cfc12480da8083007c1de8043004f009c4e98011000e007c01381531312274423780af06e225b2013c027003e0eec00380111496054c1dd899b0776123c17b8347149225fc1b882d90d260f840b58146804f007c0038011076a11bc0138a5302a601044cf8a19011f12340474041867e267a013c02702a6) (ReplayFast.packedGroup 6 0xdc41388d7c809f290c50189f11d32013c7c682be80e300bc4d9815f1406272c1758a4305ca15644be847d0596291c03889f11d32063412881bf0d7201e407a874d007a072476c8219056e28dc4ee80b7039601da038ca4302be00bc4d98a47139601c44ee8b5f145a0c1405b80290e0a28dc08985e509223b6437c840e80e3280c2c68029146d013e5218a03059a27c40c686bb01de25f2017ca0303e2272a00acd190ada035a006c00d002a3e1a00cc19712f9005600a8153001a03ec00a899912fa290c16f8a410c2e081c4d98a4700320bfc05c8ddb007215fc2c089f10d6a277400d837b062e18ac77c8457099d006652081fb139500560068a411406005410a88f4802b0034520801502be280c05b81ff0262272a00ac00d1406290410589b2801b03ec00a8019001a01c4511897f139a292452682f908fa04cc30887e11826154c00185bb0a7a18fc241815702b2266c47b84951cf2020434986950d2e1a6434386cd068637243aa8197027a22344ef82a108620b0c517850701f20e8450a89ab086e107451c85e5079a103431c862d07d216bc226804f0ade00ba038c019001a056410981fb11c900360018c1309f218fc16f84830c2e056417f81a5001a0d9c1f2835c803300644da8071139a07cc0ac88f680e300645268a231826000c27c85610a6a0bfc09486851b26055c4cd80710e3d00660ac801911de08344d640198c7e056404a8083040e006447140718136078a00ac01500e2281410189b480e301c403d81bd138102460aa896880f705fc038c211135204ac1088155131e27f44d4897317fa1a146c9874d0172282c17d84951e6618dc31a81130ad2178c0f6803e80330efc64f4015802a006450281f71399019e799871f17ca039c05085e7023900ce0aa899c803305f400ac01901f6003400a8a23140a23dc52482e5149a0bbc0d2861702720a3c14489df018a27ca00ac019002a05044fe401982aa00640aa81a5002a27f45148977132628940cf89eb0bce143a00cca4d133629247b889f31ee6049a00ac0fb0066005424184bf0032019c03881a502b60c1c39b8dde80cf056c183863a803300cc25f80fb002a120c0aa806700e21cdc00c407185ca156c279862e80cf03ec1c081a505ca185c282838701be038402f807b007236cc0e18d85035e078c3128701056a09546f08e1d00e100b650381fd11f100560be8189097e05540d680b90072005403c80e1036214ac17281a5005a024200ac0b905ca069430b8db303860734071812f006a078c15a81af1b0a019c00a8254835f0a74062829a835b0b940d2802d090602e470782e5035e06b431741b193f625d450d8991076227a20d7c62507a61442019c03301f506561498a50831f270414989ce806700cc0c781899e7e056a019c033031205f60fd817c83130b942418dd30a7a011c31584f90c2e0694181852f00720d9c0f085df044606741a681e507e60fba019c155036200cc0c4817c80670b942418dd30c5613e421880331dd61cec380829b06e900ce17284830c56374c2a9837b086205540d883090a7a011c019823d03c206840d7819503fe279c4c78a0713fe282c2f38edb06562d9450081b313f506564e0898912da273c4e989bf05960c9c13186b880670b94241862b1ba6154c1bd843102aa06c40d78195006607fc4f3898f140e27fc50585e71db60cac5b28a01129e06ce04d8437071d00ce4e08033139d06c617284831ba618ac27c81a5036206cc2f0805d1dd506ce14b828105ca120c6e98195832a03840e083608363069417284831ba618ac27c84311dd60a6c0d980e1038206c41b041b3832a06c610889e70516281a0d7cd430b16164c6a985151a95065668f8c95072e34a20c7c18f138214cc472418f83fe08044754189831207fc4f3898f12e6281c11b826913fe0674500418983fe275a0bec211138103ee0be8a21148a063c07d817d148a2884520897d1e8623d45238f911e8606220c7c9b3096625f20c4cdbb031d05f607d8189032a05f451189ad0a8a05644778b7b12ed05f607d8195031205f40c48195099605642a1809501062dfc26488de810706bc041808112d506be46f808711c506560c48159032a06bc0ab8992835f23bc5118977145236ec76389c4832b05640ca818911ee25fc77b86851b2606bc0ab899a835f23dc5268dbb1cf227320d4c15711c106560c48159035206540c48159035e06c44b68ec711bd06c67a1818e835f06bc4b6820111bd06be7a188fc832b06240ac819503530c2c0ab86231e8623820cac189032a36ec0ac821311bd06560ac818911fa3d0c4c2418f892a150c16c84d516fe36e439f8749010a1ea46c986631e661c7c0dd8e908313292c0ac821311f5061e07384c08307170c147802282ff082c0ff89a282fb26d4259897e82bb05544c441398c0225fa095c20d11d503ee07d812b141628a44c28a4d14a612cc7a189bb11fa07fc05d89d2825703ec09c812b1412291410a88fb041626e40ae817582aa267a0aec1ff1ee22742095c12b02ba05d44fe415d842a082c47181ff11ca3dc401c80c311c104ae0958a0313fa25cc26a84b30e7e26a40ae817982aa263a0aec74d1c4a38cc4e0412b8256288410589ad02ba05ae0aa899282bb07fc7b889c482570b34177854319de082c39f87490e9607fc3318665061a)))) (q (q (ReplayFast.packedGroup 6 0x125402d805d9dee38ec563405b8eb2016c478404f92da237c4c0896f1e9239e2020c8fb03f22742019c9d3004f07e447e4003804600440ac8003135a0814477400380460044006804102b202543208003136e25ac4dd88e308fa009c4dc8ef70d0a1a3c3a6874b02ae1b044c389a51bb213844d3402791c61904241805c8007008c008800d004e056402080950006081403440038c820b7c241800302ae37142dd827f006626744b48bfd0d12197c027403380c62ff43428d9300661c7a031c6410906237c02ec57d1356169c12d8f6a804f008c008800d00820564041864114a223f44c282d5111a1a2432f806314a6152c198857d0b8216942d38a3500ba009a031c64105be120c0018dc50b7609fc027c57d1356169c20e864a808301044d689c502b207cc477404182b20104027806302ae261a031c04f00c607cc0d4406382ae2622027c063009e268c4db89a71e06238a027c06305f6125402789cf033626fc34285e71b261d3438f842d0c71013e0f982fb092a23e446f88e917fa179c0274063892a190403189a312d6238c56386930d0e065c27089a480c707bc10288e4808305644dd89d303e623f201fc9b70bca26c201ec9cf0bca2722014ca4f0bca28f2013c6df0829008e008800d004e008c014803d0c66263a01eca0b1ee200fc5b2803381361c4a014c0291452366451380330c66264a019ca25092a0ee47b889ea8053015c2be8633005226744d080331ede2632019c2ef11c20a2430089688053015c2be8d99005200cc01e820f11f100f61668293062500ce10788fc8053294c52780291ee227da014c5e71e4e2d92011c011001a009c01189fd138a01044bb89fd1b32289c5128a2902d60bac0c1847f059a1f2410f802900b600f475b813f143a088450f402380220034013802300c600cc4c78137140e23ac6cc8a0908f6270450582f90c46020477b8b7f0d0a1a3c29e874d0e961ca46c486c119e619dc22d89d713fe16ec240843307a2335c0ea83910e4e0e5429d406382f200ce4e08d99141225cc5058a07092a0be4099847b0c1e1ef4019849900b627fc240806f0d0e019c5c1843907260f2c031406f8ea21a4c6c48be51e6628042f181130649019e16c847b0d0e36541b88267170604fc30f8673073603d42dd83450201018e16c806e80b70b646fe8cf701fa1cfc6c9874d0e3e027c02d403385b211ec3108b7f0e7e1d24042807d1b261d34331805b027d008e7ce8011001a009c6cc806700c605d4019809105260bbc0bd80a504a21aec29e80790732099c011829d0475018e03b807b08f60bbc15e807100c6063c4de825100f2008a031c29300522e0c03c847b057a0bbc03180230f6101de4e88a4f0fe2260c149806280cf019c0fb815c80470b840c18133059a183c7d480a500460944186853d0b7a021435d81c90d0e03bc0d0810904ba01da033c06700f707dc4e740679b32019c176807100f601e40ca825080f711ec15e81f7031e26f426e807b01de1aea03dc2e104ba065423d82bd059a183c17681351f520294011825109ba14f42de80850d76072434381a1021201de32980e904361964081407183ee25b2033c1f713a1018e23e82ef04a2021403e817b037e1ae46c9874d00b73b640334027801a009c02b8e7302b5009e0138f94808307f4477403d843e2e3c09a8495059a0bac30785e51b122d943a880a103b6074c32984c301da2db2013c01102aa009c4fe89ad03e22712013c027007a27044d189d3033625b41768685010e0ec45fc836304fe0ce201ec1f703de26a2017c1f1136d00a615c8684804f39344c74011801a00bc0088633001a00a4017801100322914510847b004e23d402d89dd034a0bfc4cc8a470082290a00cc63d015d00460148a210022291401e8a4302a623d402d801913b900f64e58a2100222914014802f007a290c4cc89dd00c627c43ed8a471bb2179c3a8875516ca1a1c6ca869701423ccc08a897d19e61302031c2dd052a25f45238063063d00f64e5899905a611ec521807113e208641428a47007a3d02038ca430b860b4c23d87db04ba291c1a880a712f900464e58029001a00bc008815303f223d2008c9990c7a19ec2ac807100222772038c63d0cf616ec3138a2d0c1211ac228897d0ab208a47a380ff0d0a1a246c986f1148e16a47998a431cc613cc08983eb02de28dc2d8810a805f0034017807113ba016c02b88f480e3288403889b3148a152c4be80870662170c5214071805201c40a98f1d11e901c64cc802f005200344d98a21148604d416782ff12fa021c5fe86850d161a243318d930e9a1a8c354807113e22cbc10c8a470c22125438f85e70552026c6f1863880e318f41678a470e3e05c404d8b9b034206e429e845f1c6a16ec2428f55047100be01789b2809f1a146c9874d0e3e076c31c402f83de272a00cc47b0d821d243318018805300bc5018a43001a288401488f500b62774147804f148e0bbc2c68f61146e1ae4355844b13e208642f38b52809f0034510802902c100be501800d144200a475f88f4805300a4017863302bd00be50189b30052057c05a8a4705de00bc74c8bf912f900be521871512fa28dc5fe8eb51b1100a65218a0313960bac0af802f136601c4522847b009e291c3238a0312fa060c4ee82e1060a02dc0148705146e36242f2875100c6) (q (ReplayFast.packedGroup 6 0x10c421d8a2b02c632e40638bc5000a19d434f800f1cb608c400f400f978a32e41718617060e04dc0e7825d043a048c062811f1c1e38e40d58025001e39546c18d170096059200fc29b003d00b611480010186009c114800102a6138400a805101461c3479f8401012a2f1476580c9005a23ba028c027045200040a984e1002a10042518431087628ac5e28f3f1d96024c0668037194500e61b6859111dd009e11480010186128c32483170946190c32482290002006c013811105763b4a013c2290002054c0134037810623ba013cbc5002a08a4000801b080228ac251843b05b60c1c00f821d00ce384c0608190803f002472d8098802b00540a984a3017a001c479819906b2025403f84310aae027200ac229000200540038a010c66080c4d84015845200047d680b5000e287c2898a0114720eec10589b100720c8c4f78569078a28fa000c01f0152122c018800b002a0bf410e82950002138431e8027152a0bdc01b83dd00a20ac45278a511302289413b808e80a31c2c3868d9304ee1a1c0a38de90ff226145298119022e130201bc0d50e161c3413b807c804f26744cf80871341000625180010c861382000c295043a0b6c20080270baa3cc412984fd045e00042b0805109b617ca000c295043a0bf40004027880200dc17b848b1456009c385814f176e25e2019c4ab056219c46048a24804f364c0a381130a11005600f80a90062002c00a809105ee05b4238802707ba00cc76d811b054a2942048c99d131a267c4d082f10121005600a84010bee04b425185fb0c7a10ec5158ccf1b06102c6b04015806e005423980d7084a27d476d8a5081af0bdc24584ab14621c2c08d874d13e63b0c4fc4037933626744d08969084a00da019c7b713ea27dc4b8842508e20122013c4011456035459e8a310e1a00cc08d8d95004e27da051ca9501ae0ac405140d78916349c2568471149d03560a7848b080228ac25584711465034e5038a0b13fa033e237804c802b26144bf801512e102ae4f58edb145102a6003800b0062007c0548ad70156265c17b8a1f147a25ec51d8a3f011e364c3a6814717ca376408985e301a627ba057ca1f015e26c205cc00712f502be2598a3c8157128c31e85fb0a4a28ec2ab84e113de399451f40a98062001c50f8a3900a628fa052c9b103ea28e201dce5117f900b601d86871b2a00b45fe8a89124d01f66ca8a53146a26146798a5080b3261c4cf899500b2268201bc473006d012616c848f1cfe28c42558dcf009101ee0f889b0809301240c3813e807b011c07140318016273c4b6847313a6013c02680071391007e39a800b80f6002c00f81531381007e01e800b000e27144e488e513a6273c237801f09161094253870b0e1a1d343438d89006225b201ec03d02a6029201ec00b014a26f400389c511ca274c1de896d06b6274431e89d3091a128c72789a316be01f421d803d09c217dc6c1405985ae0162052c00b00f62702005c00b13c227944b782f908e6001c02689da812311c40264087884a179438e407783ea2812036c1291445018650489ff13520394503404d884a0182005c07b001601340a9897280b312341f0404d8016261424688df000e25dc4bd846f077a260476c807708c500b64838909009a23fa013c9f519e627b2005c02700f600b4003847302a6281c0058a00805b054c505402780f6001c2398027012201b401688f311d617ec478841f049e179447c402d891a001c01680bd143e26c41de8e4e805b024417c800708e6128c0168425144a0ef4040842103be1c4433c80d900b208d42188a2a805b024417c848d08e6128c078824f095617b42f287110cf228941de808101b2016411a802d09c227d2036c091091a001c0cc806d11de23ec047874d1db223e2036c06d084a021c1ad8a2480db161417c800708e603c4127856f0ae217ac014848d08e612ac38686871cba3bdc036409185f2001c23980a5144623dc51c83bd012214e2052c36506be0db4477406d891a11cc255870d1b2a03c4308813305b2036c30f824b00d902462f28a48810f1094527400b884a002a042c3af080637b203dc1f700f625b4003808513922edc385874d048a274a042c425139101f64e3841f139101de212897a80e32ff44d8406f92fe082c4b5406b8156038c76a815080c3179462e405f952a260406a8982808f018402f802480030b942ea8f3104a614f4023800080d302e41f281e6806b0c1405b80690246047c04681c70392038c01a845480d302dc3824067852a087462d85270a2e08ba031c1a71c3901761c5856b0a7e068c298405b82ce05a4087404f85f60e12020c5c305a60d42019c969023625c2011c5ed13e9004616982d912dd00360068173140900360ff81bc8007003400880230006124c0198d99138a055c4c9815911de28a473c86970eaa28a417b8a27144a37646c489eb015225da019c1591b32190424c803300820c2c0ab89890c4623844cf899d05f23bdc342868f0e9a1d2c6c48cf3033206744ca40419b32190424a8041009e018c02e849500b63bdc3428d930e9a39e467289be80b72394474805b1db606740cc406392da237c4c08f0312e1013e23d84950c821384027806300bb273c02e88f880c70b6423d806306aa067403581990bca0d445b285c30136033c473406380c626f47af89c680c7) (ReplayFast.packedGroup 6 0x19ec51585a50b5216ec25585690a361c2c386870f0e9a1a1c32f8e310c1a16fa00fc0490075005639c8009804226840108993000e265c24580091336302438686870e161d340118bd3131a02ec0284009804200144c58007132e005401089690012008c003899700320144343870d003e2eda011c021132611bc00389971342013c026899c8043054c0044015933e032c4ce400d807a28fa004c4a302be001400a800d060e02d400489d713be082c5f489a4801302d4183800913fa01a45028973091610241db8a091352396c0324009800e052c268814b00de00840048a228043095c00380330e1a1a1c5fe8020801b00540388023001a26a403b89c0801b008c0038083006a008c245800d138a27341db89a2806b03444b64023806a00f401189fd1382014c502403d800e272451c805300cd008e01a8257004500d603e89d28047122c0118035030a018405b83bb076a27cc0458a14806b0b2425687170cca0a34202402f92ee25b44c2805312fd005602b8014804326c44dd858d136d0056038801504ae001c043802100d2282c17c804d140d008612b800700f60b24010802e804b27244e880cb139d005601a8125000e02dc2508025002a00f4500897b147a019c2228a3f06e21234035403d894202dc0928257091600f44fe8973141628241b8808f0266184417c87510e1a06dc31a84ab0ad2021201ec25705d6008403a8a510266122c25080b70c22008c01e875700da093456584ab0ad2100c1d783891cde1ac435d8073061900f603080b7144e27dc1da8305007a2862035c06b0cd101d603080b7130a01d4011897101170c1401ec7050246047c046803c802b095c0038015140225ec51e8445147e01b45814015816e12840128257002a1944505401584ae122c256812505d6008400a806d149d009612b8007138a27244e0896d13a62744012848b05de04cc12686110eae023c2558569010a2b2a01ac005000e0b942ac8035010e0a5c140808b140225ec51f8a3b068227ba045c00705ca156401a85f7016e004c65881d71a19009638b86650e1a04944e0896d13a600944e84087939227044e9858d139d020e05289c880ff10944c0407d8316282a03ac977076a25d2038c0010016262a035c2cb026601c403580738d0a1cfc6e184b080e308ac11680be80db0b443868df70e2d00fe2478473077630242cf870d01361a1c01f80e280430bac010406b85f2184404b4069800e280201cc0390005019e0038a1e80cb04dc1634063952a000a000c22900010186045806280bf0eec044405b99fa029a013c48f004e12aa01dc48f08de00ea010c48b084a0082014c3bd0051016606e851d07360ddc20583490976182a007cd93026a184417d805b001d012634280439b261d3413d8f32807f01e423c402988b212b2012cd9f0809008e5e9868d0951006e17d804c801f3ccc032871e800b003c1148001000a128c00d804302bd007608d8edb07ae12da00dc023001e08a4000804b05c2069400282ff0036009400380290bee004c18b8c3b027600740f14029800e265c51e897b1b7628fa012c01b05fe069430b80b0803f001c03a400f800e003c787801f004a10945128a4f09662602012c025003f007c01485fb0045003e003800515ae00a41ee822900be016454a84ab0e161c343a686871b2a01a401f800f004a0b04024405f800a017a014c007145608a400081cf000a007c2c2802900b3001c0028ad7003e095c02f84ab0e1a1a1c02a8051015a0184176800f009a09f45144049952a294c50587f9130a0bb4024403f952a0a5410e822900020b6c24784ab0e161c347a68a5317ae2612014cb3d00b22b5c09a84ab00ce1c3430882fb1b2a03c462e850b005200fc16b80db0c3e092c2a084eb066d019e5288a531376136451a405980b22672030c005131e280406982fb141500b600380ab143d008e0028734803f018454a800500ce00cc386802d09163654034870b0e9a1a1c036802302420b0400f406981d6264a033c007132e287c51c89b1030228f2019c48b000e00ca030c0050e6a08a40008007000a018410e829515ae095c03384ab022228aa033c00715ae1c2c386868700da01447a68a29130a0edc4dd405f84ae001c56b805f09550186003800515ae095c02f84ab0ce2302450f80ab1325017e385870d1b261d34343805100aa004c0558d1917ca051202ac007143e01c44bd4051932625a45fe898680970014396402d8d0e365403683bb0045009e79e870c803f007c4dd4025800e02bc4bd4023935a289c36b8976803f28a42748a52802b261402f8972802738140118a50801f04845124005800a08a47398000801301cc4fe4005805a08a400084a30b7208a40008bc5045200041838005055e078a002c02d000a009c007814d00120874009822900020c1c70780151caa079c0f181ab07da041c00f869b04b205dc034401f8bae173c1f24015826e0c1c10e8e39002a0b140d583ed1e6e0154244401583a2064c5f54013952a00b40138015080208a400084a3087628ac06a8c2f0e1a08c43438d9500da08440304009802a10041148001060e0a6c72d801f17d200542008013001208a40008307159a174c035401f860e396c09b84a3087628ac00f8c2f1b41003e0168fac800b00b40138015080208a400083070286073c251861705c6))) (q (ReplayFast.packedGroup 5 0x3a7c4dd401588e6294c24684ab0e1a1a1c23c88fb0102289a008c01108e2261424684ab0e1a365436089808023260c007c009091a003c008847309561c2c3a6810d1cba117402280bd17a627aa008c2570021003e004848d1f5a005423982d109561c34343847904ea00ac07b800f08ba123472e847309561c2c4d6800b060606947b28b190039003e24684ab0e16002c0e7800f11c200dc58c800a802b3eb400588df002a0064102896a802b237c004800b130225fc1e384af0e161d3400a897b08961cb200ac3c7001602cc36d89690ad23c52008c9711cca2602005c011003e002c00a401180022394005c01b003e0be4008800b000e008422e806708e60134512402192f6260412b804c8037007c17c8001000e006c479401f8022002c004c01f0002001c4c28a2911fa0024014401f88e611bc54b401d932611744c5401b91f2033c47740158062271422e896c80230004396400d8096239a004c48b0ab90006004800d0002001c51f8007000a276c51e87d512f6016c51d400d800a000403180090036005400882ff000200240028063091e007c0068013034a0bec0268f65149e023c4c04011800a000403180090022006e4f282fb009a2782008c00100120014031848f000e009400682f70026013452787e9130200440478d930e9a010c38f8e3117ca036c01380a1013e15c42b785eb0a9211da009ca5301962942006c06313b228a451380411449000600080130012123c003800d00ce28fc51c8c0905061c2a006c013001200347de802d08de007401a400d8012007c05d800180260004003800c800300040098009003611bc00e8021005e27e401189f48037002412b801a805f004c004848f08de008401982f70e161c34388870f1b261d3434386cf0cc2197c0a3814900762934528805d003e10940098a4d077600044f287f90012027c08c811305ee11bc030802f1e8e09d423c8497146a03d402c8a1b007e3694023403b9db2014c524402388de3b64044875307761ab44ef85e913e5008623789d3139e017c4e64013802a002400380130032007c51f805505061a1200fc257003600845288981136e007c090401b9452006c5124021884a0ac4385874d0582261401d89ba80270054003801300ce28fc237802113de18f42518a3b1cca155c08284228043004c003800900ce272423780150c7a0b7c17e831904fe00840f789b08027008c00a863d0012001c016846f028604b47de80130bee334c08d803593f201344fa4023802a18f416f8009000e0bf418c825704fe008401189cf03de26da011c25705621c2c3a682c113a607bc4dd4021800a18f424786270ab2) (q (ReplayFast.packedGroup 3 0x123400580070026269472783bd13b1002e003800f0012002c006835b13b1002e0038fad0022002c00c89e28027001c0064011801e11cc004848d000e002c4ef800d078e005c10a89a513ae03cc58c898a801f001c4b7400993ca001e0008011001e0054004800703321c84212801280230004008401580fe02e2008c011001e002c00a8019000e252a00ac009091a005405e801b000e00e44798e4f1361006e05c80158012003c20084250e422604009c45d144900460008fac801f00040078fad00220b44239800b002a004c24680db095614f438686871b2a11e4360807911f2371c72e89b68027004c05e88fd14a2) (ReplayFast.packedGroup 0 0x60014000800f0012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23052 : (runProg 6 (evenMask 217) (s23052,get4 s23052 0) p23052).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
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
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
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
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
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
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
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
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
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
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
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
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h20 h24 h64 h76 h78 h80 h83 h88 h99 h102 h103 h104 h124 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s23052 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4122 u78 78),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u24 Z1211 24),(R (R Z5006 u12 12) u76 76),(R u24 Z1211 24),(R u24 Z1211 24)⟩,⟨Z2189,Z6558,Z2189,Z2189⟩,Z3060⟩,⟨⟨Z262,Z4498,Z262,Z262⟩,⟨Z1414,(R (R Z5129 u78 78) u102 102),Z1414,Z1414⟩,⟨(R u109 Z2356 109),Z6863,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3424⟩,⟨⟨(R Z481 u12 12),(R Z4754 u78 78),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u93 Z1582 93),Z5515,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2557 113),Z7559,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3737⟩,⟨⟨(R u24 (R u20 Z990 20) 24),(R (R (R (R Z4918 u12 12) u76 76) u78 78) u124 124),(R u24 (R u20 Z990 20) 24),(R u24 (R u20 Z990 20) 24)⟩,⟨(R (R Z1865 u99 99) u104 104),Z6048,(R (R Z1865 u99 99) u104 104),(R (R Z1865 u99 99) u104 104)⟩,⟨(R u103 Z2832 103),(R Z7831 u64 64),(R u103 Z2832 103),(R u103 Z2832 103)⟩,Z4034⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4188 u78 78) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u93 Z1287 93),(R (R (R Z5024 u12 12) u76 76) u102 102),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2245,(R Z6606 u104 104),Z2245,Z2245⟩,(R Z3182 u64 64)⟩,⟨⟨Z317,(R Z4594 u102 102),Z317,Z317⟩,⟨(R u29 Z1469 29),Z5210,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z7017,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3506⟩,⟨⟨Z551,Z4806,Z551,Z551⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5640 u124 124),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2660,(R Z7705 u104 104),Z2660,Z2660⟩,Z3801⟩,⟨⟨Z1042,(R (R (R Z4936 u12 12) u76 76) u127 127),Z1042,Z1042⟩,⟨Z1947,(R Z6168 u64 64),Z1947,Z1947⟩,(R Z2888 u88 88),(R (R Z4056 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4252 u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1342,(R (R Z5047 u12 12) u76 76),Z1342,Z1342⟩,⟨(R (R Z2294 u76 76) u124 124),(R Z6747 u64 64),(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,Z3310⟩,⟨⟨(R u103 Z344 103),(R Z4682 u124 124),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u93 Z1496 93),Z5233,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R Z2482 u104 104),(R Z7207 u104 104),(R Z2482 u104 104),(R Z2482 u104 104)⟩,Z3620⟩,⟨⟨(R Z695 u16 16),Z4839,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R Z1760 u102 102),(R (R Z5806 u102 102) u127 127),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2743,(R Z7746 u104 104),Z2743,Z2743⟩,Z3874⟩,⟨⟨Z1140,(R (R Z4968 u12 12) u76 76),Z1140,Z1140⟩,⟨Z2047,Z6392,Z2047,Z2047⟩,Z2958,(R (R Z4079 u12 12) u76 76)⟩⟩,⟨⟨⟨Z180,(R Z4366 u127 127),Z180,Z180⟩,⟨Z1370,(R (R Z5072 u78 78) u127 127),Z1370,Z1370⟩,⟨(R u109 Z2322 109),(R (R Z6817 u64 64) u83 83),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3335⟩,⟨⟨(R u80 Z390 80),(R (R Z4734 u12 12) u76 76),(R u80 Z390 80),(R u80 Z390 80)⟩,⟨(R u93 Z1531 93),Z5427,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2518 113),(R (R Z7500 u64 64) u83 83),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3677⟩,⟨⟨(R u80 (R Z828 u76 76) 80),(R Z4898 u124 124),(R u80 (R Z828 u76 76) 80),(R u80 (R Z828 u76 76) 80)⟩,⟨Z1826,Z5990,Z1826,Z1826⟩,⟨(R Z2783 u102 102),(R (R Z7781 u64 64) u99 99),(R Z2783 u102 102),(R Z2783 u102 102)⟩,(R Z3979 u78 78)⟩,⟨⟨Z1194,(R (R (R Z4988 u12 12) u76 76) u124 124),Z1194,Z1194⟩,⟨Z2150,(R (R Z6448 u64 64) u83 83),Z2150,Z2150⟩,(R Z2998 u124 124),(R (R Z4105 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4136 u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u24 Z1215 24),(R (R Z5010 u12 12) u76 76),(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨Z2199,(R (R Z6570 u99 99) u104 104),Z2199,Z2199⟩,Z3072⟩,⟨⟨Z270,(R Z4520 u102 102),Z270,Z270⟩,⟨Z1420,(R (R Z5148 u78 78) u102 102),Z1420,Z1420⟩,⟨Z2382,Z6876,Z2382,Z2382⟩,Z3454⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R Z4766 u78 78),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R Z1604 u127 127),(R Z5531 u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u49 Z2578 49),(R Z7581 u83 83),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3756⟩,⟨⟨(R u24 (R u20 Z995 20) 24),(R (R Z4923 u12 12) u76 76),(R u24 (R u20 Z995 20) 24),(R u24 (R u20 Z995 20) 24)⟩,⟨Z1871,Z6064,Z1871,Z1871⟩,⟨(R u24 Z2847 24),Z7846,(R u24 Z2847 24),(R u24 Z2847 24)⟩,(R Z4040 u124 124)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4215,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1307,(R (R (R (R Z5028 u12 12) u76 76) u102 102) u127 127),Z1307,Z1307⟩,⟨Z2253,(R Z6624 u104 104),Z2253,Z2253⟩,Z3206⟩,⟨⟨(R Z325 u39 39),(R Z4604 u102 102),(R Z325 u39 39),(R Z325 u39 39)⟩,⟨(R u29 Z1483 29),Z5216,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R Z2457 u16 16),Z7084,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3566⟩,⟨⟨(R Z559 u76 76),(R Z4812 u127 127),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1712,(R Z5676 u102 102),Z1712,Z1712⟩,⟨(R (R Z2678 u84 84) u124 124),(R (R Z7711 u64 64) u104 104),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩,Z3821⟩,⟨⟨(R u93 Z1077 93),(R (R Z4955 u12 12) u76 76),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R (R u103 (R Z2024 u99 99) 103) u104 104),Z6212,(R (R u103 (R Z2024 u99 99) 103) u104 104),(R (R u103 (R Z2024 u99 99) 103) u104 104)⟩,(R (R Z2892 u88 88) u104 104),(R (R Z4065 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4326,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1348,(R (R (R Z5051 u12 12) u76 76) u124 124),Z1348,Z1348⟩,⟨(R u45 Z2303 45),Z6795,(R u45 Z2303 45),(R u45 Z2303 45)⟩,(R (R Z3315 u124 124) u127 127)⟩,⟨⟨(R u24 Z356 24),(R Z4711 u124 124),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u29 Z1501 29),(R Z5274 u124 124),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2506 113),Z7285,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3639⟩,⟨⟨(R Z748 u16 16),Z4864,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1773,(R Z5842 u127 127),Z1773,Z1773⟩,⟨Z2751,(R Z7753 u64 64),Z2751,Z2751⟩,Z3878⟩,⟨⟨(R Z1145 u88 88),(R (R Z4973 u12 12) u76 76),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z2053 u39 39),(R Z6408 u83 83),(R Z2053 u39 39),(R Z2053 u39 39)⟩,Z2965,(R (R (R Z4085 u12 12) u76 76) u102 102)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R Z4410 u124 124),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1383,(R (R Z5093 u78 78) u102 102),Z1383,Z1383⟩,⟨(R u109 Z2328 109),Z6833,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3351⟩,⟨⟨(R u1 Z414 1),(R (R Z4739 u12 12) u76 76),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u29 Z1554 29),(R Z5453 u127 127),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2525 49),Z7516,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3691⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z4904 u12 12) u76 76) u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1830,(R Z5998 u104 104),Z1830,Z1830⟩,⟨Z2787,(R Z7799 u104 104),Z2787,Z2787⟩,Z3990⟩,⟨⟨(R Z1198 u88 88),(R (R Z4992 u12 12) u76 76),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2157,Z6524,Z2157,Z2157⟩,Z3009,(R (R (R Z4109 u12 12) u76 76) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4163 u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u24 (R u20 Z1219 20) 24),(R (R Z5015 u12 12) u76 76),(R u24 (R u20 Z1219 20) 24),(R u24 (R u20 Z1219 20) 24)⟩,⟨(R Z2236 u99 99),(R Z6576 u99 99),(R Z2236 u99 99),(R Z2236 u99 99)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z4568,(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨(R u20 Z1428 20),(R (R Z5159 u78 78) u102 102),(R u20 Z1428 20),(R u20 Z1428 20)⟩,⟨(R u45 Z2394 45),(R Z6951 u104 104),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3460⟩,⟨⟨(R (R Z511 u76 76) u78 78),Z4772,(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨(R u80 Z1642 80),(R Z5553 u102 102),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u49 Z2590 49),(R (R Z7605 u83 83) u104 104),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3761⟩,⟨⟨(R u20 Z999 20),(R (R Z4927 u12 12) u76 76),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6080,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,(R u24 Z2856 24),(R Z4046 u127 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4232,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1322,(R (R (R Z5039 u12 12) u76 76) u124 124),Z1322,Z1322⟩,⟨(R Z2266 u12 12),Z6656,(R Z2266 u12 12),(R Z2266 u12 12)⟩,(R Z3232 u64 64)⟩,⟨⟨Z332,(R (R Z4620 u102 102) u127 127),Z332,Z332⟩,⟨(R u93 Z1487 93),(R Z5221 u127 127),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R Z2461 u16 16) u64 64),Z7126,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,Z3591⟩,⟨⟨(R Z563 u76 76),Z4822,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1734,(R Z5723 u102 102),Z1734,Z1734⟩,⟨Z2705,(R Z7731 u64 64),Z2705,Z2705⟩,Z3830⟩,⟨⟨Z1095,(R (R Z4960 u12 12) u76 76),Z1095,Z1095⟩,⟨(R (R u103 (R Z2028 u99 99) 103) u104 104),Z6360,(R (R u103 (R Z2028 u99 99) 103) u104 104),(R (R u103 (R Z2028 u99 99) 103) u104 104)⟩,(R u113 Z2921 113),(R (R Z4069 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4346,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1354,(R (R (R (R Z5055 u12 12) u76 76) u124 124) u127 127),Z1354,Z1354⟩,⟨(R u109 Z2314 109),Z6803,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3321⟩,⟨⟨(R u24 Z365 24),(R Z4719 u127 127),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u29 Z1506 29),(R (R Z5284 u102 102) u127 127),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2510 113),Z7390,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3647⟩,⟨⟨Z776,(R Z4870 u102 102),Z776,Z776⟩,⟨Z1818,(R (R Z5861 u124 124) u127 127),Z1818,Z1818⟩,⟨Z2764,(R Z7762 u64 64),Z2764,Z2764⟩,Z3882⟩,⟨⟨(R u24 Z1149 24),(R (R Z4977 u12 12) u76 76),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R u109 Z2110 109),(R (R Z6420 u83 83) u104 104),(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z2989,(R (R Z4095 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4418 u127 127),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1396,(R Z5100 u78 78),Z1396,Z1396⟩,⟨(R u45 Z2332 45),Z6841,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3384⟩,⟨⟨(R u65 Z446 65),(R (R Z4744 u12 12) u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1564 29),(R Z5476 u102 102),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2549 113),(R (R Z7531 u99 99) u104 104),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3710⟩,⟨⟨(R u20 Z894 20),(R (R (R Z4909 u12 12) u76 76) u78 78),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1836,Z6010,Z1836,Z1836⟩,⟨Z2805,(R Z7806 u104 104),Z2805,Z2805⟩,Z4002⟩,⟨⟨(R u24 Z1203 24),(R (R Z4997 u12 12) u76 76),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2178,(R Z6538 u104 104),Z2178,Z2178⟩,Z3045,(R (R Z4113 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4180 u78 78) u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u29 Z1255 29),(R (R Z5019 u12 12) u76 76),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2240 u99 99),(R (R Z6598 u64 64) u99 99),(R Z2240 u99 99),(R Z2240 u99 99)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R (R Z299 u78 78) u102 102),Z4583,(R (R Z299 u78 78) u102 102),(R (R Z299 u78 78) u102 102)⟩,⟨(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R Z5190 u78 78) u124 124),(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R (R Z1463 u76 76) u84 84) u124 124)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z7000 u64 64),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3467⟩,⟨⟨Z530,Z4799,Z530,Z530⟩,⟨(R Z1654 u88 88),Z5577,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2612 113),(R Z7625 u83 83),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3769⟩,⟨⟨(R u20 Z1003 20),(R (R Z4932 u12 12) u76 76),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1940,(R Z6100 u64 64),Z1940,Z1940⟩,Z2868,(R (R (R Z4051 u12 12) u76 76) u78 78)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4246,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1333,(R (R Z5043 u12 12) u76 76),Z1333,Z1333⟩,⟨Z2279,(R Z6708 u64 64),Z2279,Z2279⟩,Z3237⟩,⟨⟨(R u103 Z336 103),Z4668,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u93 Z1492 93),Z5225,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2473,(R Z7157 u64 64),Z2473,Z2473⟩,Z3614⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4831,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1752,(R Z5788 u127 127),Z1752,Z1752⟩,⟨(R u113 Z2720 113),(R (R Z7740 u64 64) u99 99),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3861⟩,⟨⟨Z1120,(R (R Z4964 u12 12) u76 76),Z1120,Z1120⟩,⟨Z2043,Z6380,Z2043,Z2043⟩,Z2942,(R (R Z4075 u12 12) u76 76)⟩⟩,⟨⟨⟨Z141,(R Z4359 u124 124),Z141,Z141⟩,⟨Z1358,(R Z5061 u78 78),Z1358,Z1358⟩,⟨(R u109 Z2318 109),(R (R Z6810 u83 83) u104 104),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3326⟩,⟨⟨(R Z375 u16 16),(R Z4730 u127 127),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u29 Z1510 29),Z5303,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2514 113),(R Z7494 u83 83),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3671⟩,⟨⟨(R u80 Z823 80),(R (R Z4875 u102 102) u127 127),(R u80 Z823 80),(R u80 Z823 80)⟩,⟨Z1822,(R Z5978 u83 83),Z1822,Z1822⟩,⟨Z2775,(R (R Z7770 u99 99) u104 104),Z2775,Z2775⟩,(R (R Z3973 u12 12) u76 76)⟩,⟨⟨(R u24 Z1155 24),(R (R (R Z4982 u12 12) u76 76) u102 102),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u109 Z2122 109),(R Z6432 u83 83),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R Z2993 u124 124),(R (R Z4100 u12 12) u76 76)⟩⟩,⟨⟨⟨Z247,Z4456,Z247,Z247⟩,⟨(R Z1410 u83 83),(R Z5109 u78 78),(R Z1410 u83 83),(R Z1410 u83 83)⟩,⟨(R u45 Z2336 45),(R Z6850 u99 99),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3395⟩,⟨⟨Z466,(R (R (R Z4748 u12 12) u76 76) u124 124),Z466,Z466⟩,⟨(R u29 Z1568 29),(R (R Z5480 u102 102) u127 127),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2553 113),(R Z7542 u104 104),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3722⟩,⟨⟨(R Z931 u84 84),(R (R (R Z4914 u12 12) u76 76) u78 78),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1858,(R Z6028 u64 64),Z1858,Z1858⟩,⟨(R u103 Z2819 103),(R (R Z7811 u64 64) u104 104),(R u103 Z2819 103),(R u103 Z2819 103)⟩,(R Z4016 u102 102)⟩,⟨⟨(R u24 (R u20 Z1207 20) 24),(R (R (R Z5001 u12 12) u76 76) u127 127),(R u24 (R u20 Z1207 20) 24),(R u24 (R u20 Z1207 20) 24)⟩,⟨Z2185,Z6546,Z2185,Z2185⟩,(R (R Z3050 u124 124) u127 127),(R (R (R Z4117 u12 12) u76 76) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4124 u78 78),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u24 (R u20 Z1212 20) 24),(R (R Z5007 u12 12) u76 76),(R u24 (R u20 Z1212 20) 24),(R u24 (R u20 Z1212 20) 24)⟩,⟨Z2192,Z6560,Z2192,Z2192⟩,Z3061⟩,⟨⟨Z263,(R Z4502 u124 124),Z263,Z263⟩,⟨(R u20 Z1415 20),(R Z5136 u78 78),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u109 Z2358 109),Z6864,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3427⟩,⟨⟨(R Z483 u12 12),(R Z4758 u78 78),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1590 93),Z5522,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2558 113),(R Z7565 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3738⟩,⟨⟨(R u20 Z991 20),(R (R (R Z4919 u12 12) u76 76) u78 78),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R (R Z1866 u99 99) u104 104),(R Z6050 u83 83),(R (R Z1866 u99 99) u104 104),(R (R Z1866 u99 99) u104 104)⟩,⟨(R Z2835 u127 127),(R Z7832 u64 64),(R Z2835 u127 127),(R Z2835 u127 127)⟩,Z4035⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4196,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u93 Z1292 93),(R (R (R Z5025 u12 12) u76 76) u102 102),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2247,(R Z6608 u104 104),Z2247,Z2247⟩,Z3183⟩,⟨⟨Z321,(R Z4596 u102 102),Z321,Z321⟩,⟨(R u29 Z1471 29),Z5211,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2435,(R Z7021 u64 64),Z2435,Z2435⟩,Z3531⟩,⟨⟨Z555,Z4809,Z555,Z555⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5642 u127 127),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2666,(R Z7706 u104 104),Z2666,Z2666⟩,Z3811⟩,⟨⟨(R u29 Z1057 29),(R (R Z4952 u12 12) u76 76),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1948,Z6180,Z1948,Z1948⟩,(R (R Z2889 u88 88) u104 104),(R (R Z4061 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4314,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1343,(R (R (R Z5048 u12 12) u76 76) u124 124),Z1343,Z1343⟩,⟨(R u45 Z2297 45),Z6761,(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R (R Z3311 u124 124) u127 127)⟩,⟨⟨(R u103 Z346 103),Z4686,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u93 Z1497 93),(R Z5234 u127 127),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2490 49),Z7245,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3632⟩,⟨⟨Z724,(R Z4840 u102 102),Z724,Z724⟩,⟨(R Z1761 u102 102),(R (R Z5811 u102 102) u124 124),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2748,(R (R Z7747 u64 64) u104 104),Z2748,Z2748⟩,Z3875⟩,⟨⟨(R Z1142 u88 88),(R (R Z4969 u12 12) u76 76),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2048,Z6396,Z2048,Z2048⟩,Z2959,(R (R Z4080 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4368 u127 127),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1376,(R Z5088 u78 78),Z1376,Z1376⟩,⟨(R u109 Z2323 109),Z6829,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3337⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R Z4736 u12 12) u76 76),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u93 Z1533 93),Z5429,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2519 113),Z7512,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3679⟩,⟨⟨(R u80 (R (R Z829 u76 76) u78 78) 80),Z4899,(R u80 (R (R Z829 u76 76) u78 78) 80),(R u80 (R (R Z829 u76 76) u78 78) 80)⟩,⟨Z1827,Z5992,Z1827,Z1827⟩,⟨(R Z2784 u102 102),(R Z7789 u99 99),(R Z2784 u102 102),(R Z2784 u102 102)⟩,(R Z3980 u78 78)⟩,⟨⟨(R (R Z1195 u83 83) u88 88),(R (R Z4989 u12 12) u76 76),(R (R Z1195 u83 83) u88 88),(R (R Z1195 u83 83) u88 88)⟩,⟨Z2151,(R Z6504 u104 104),Z2151,Z2151⟩,Z2999,(R (R Z4106 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4151 u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u24 Z1216 24),(R (R (R Z5011 u12 12) u76 76) u127 127),(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z2209,(R (R Z6571 u99 99) u104 104),Z2209,Z2209⟩,(R Z3073 u64 64)⟩,⟨⟨Z276,Z4538,Z276,Z276⟩,⟨(R u20 Z1422 20),(R (R Z5154 u78 78) u124 124),(R u20 Z1422 20),(R u20 Z1422 20)⟩,⟨(R u45 Z2383 45),(R Z6893 u104 104),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3455⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R (R Z4767 u78 78) u127 127),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨Z1606,(R Z5542 u102 102),Z1606,Z1606⟩,⟨(R u49 Z2586 49),(R Z7582 u83 83),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3758⟩,⟨⟨(R u24 (R u20 Z996 20) 24),(R (R Z4924 u12 12) u76 76),(R u24 (R u20 Z996 20) 24),(R u24 (R u20 Z996 20) 24)⟩,⟨(R u45 Z1879 45),(R Z6070 u104 104),(R u45 Z1879 45),(R u45 Z1879 45)⟩,(R u24 Z2850 24),Z4042⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4216,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1310,(R (R Z5036 u12 12) u76 76),Z1310,Z1310⟩,⟨Z2254,(R (R Z6626 u64 64) u104 104),Z2254,Z2254⟩,Z3207⟩,⟨⟨Z328,(R Z4608 u102 102),Z328,Z328⟩,⟨(R u93 Z1484 93),Z5218,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7087 u104 104),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3572⟩,⟨⟨(R Z560 u76 76),Z4813,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1723,Z5694,Z1723,Z1723⟩,⟨(R (R Z2679 u84 84) u124 124),Z7712,(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩,Z3823⟩,⟨⟨(R u93 Z1082 93),(R (R Z4956 u12 12) u76 76),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R (R u103 (R Z2025 u99 99) 103) u104 104),Z6224,(R (R u103 (R Z2025 u99 99) 103) u104 104),(R (R u103 (R Z2025 u99 99) 103) u104 104)⟩,(R u49 Z2895 49),(R (R Z4066 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4332,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1349,(R (R Z5052 u12 12) u76 76),Z1349,Z1349⟩,⟨(R u45 Z2305 45),(R Z6798 u104 104),(R u45 Z2305 45),(R u45 Z2305 45)⟩,(R Z3316 u124 124)⟩,⟨⟨Z357,(R Z4712 u124 124),Z357,Z357⟩,⟨(R u29 Z1503 29),(R Z5276 u127 127),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2507 113),(R Z7291 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3642⟩,⟨⟨(R u80 Z755 80),(R Z4865 u124 124),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R Z1788 u39 39),(R (R Z5851 u124 124) u127 127),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2754,(R Z7758 u64 64),Z2754,Z2754⟩,Z3879⟩,⟨⟨Z1146,(R (R Z4974 u12 12) u76 76),Z1146,Z1146⟩,⟨Z2083,(R Z6412 u83 83),Z2083,Z2083⟩,Z2978,(R (R (R Z4087 u12 12) u76 76) u102 102)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R Z4411 u124 124),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1390,(R Z5096 u78 78),Z1390,Z1390⟩,⟨Z2329,(R Z6838 u64 64),Z2329,Z2329⟩,Z3352⟩,⟨⟨(R u1 Z415 1),(R (R Z4740 u12 12) u76 76),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u29 Z1555 29),(R Z5464 u102 102),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2527 49),Z7520,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3697⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z4906 u12 12) u76 76) u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1831,(R Z6000 u104 104),Z1831,Z1831⟩,⟨Z2791,(R Z7801 u104 104),Z2791,Z2791⟩,Z3991⟩,⟨⟨(R (R Z1199 u83 83) u88 88),(R (R (R Z4993 u12 12) u76 76) u102 102),(R (R Z1199 u83 83) u88 88),(R (R Z1199 u83 83) u88 88)⟩,⟨Z2159,(R Z6532 u64 64),Z2159,Z2159⟩,Z3011,(R (R (R Z4110 u12 12) u76 76) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4164 u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u24 (R u20 Z1220 20) 24),(R (R Z5016 u12 12) u76 76),(R u24 (R u20 Z1220 20) 24),(R u24 (R u20 Z1220 20) 24)⟩,⟨(R Z2237 u99 99),(R Z6578 u99 99),(R Z2237 u99 99),(R Z2237 u99 99)⟩,(R u45 (R u29 Z3124 29) 45)⟩,⟨⟨(R Z296 u102 102),Z4575,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u20 Z1431 20),(R (R (R Z5162 u78 78) u102 102) u124 124),(R u20 Z1431 20),(R u20 Z1431 20)⟩,⟨(R u45 Z2395 45),(R Z6958 u64 64),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3462⟩,⟨⟨Z512,(R Z4781 u124 124),Z512,Z512⟩,⟨(R u80 Z1644 80),(R Z5555 u102 102),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u49 Z2591 49),(R (R Z7608 u83 83) u104 104),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3762⟩,⟨⟨(R u24 (R u20 Z1000 20) 24),(R (R (R Z4928 u12 12) u76 76) u102 102),(R u24 (R u20 Z1000 20) 24),(R u24 (R u20 Z1000 20) 24)⟩,⟨Z1934,Z6082,Z1934,Z1934⟩,(R u24 Z2859 24),(R Z4047 u127 127)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4239,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1323,(R (R Z5040 u12 12) u76 76),Z1323,Z1323⟩,⟨Z2269,Z6664,Z2269,Z2269⟩,(R Z3233 u64 64)⟩,⟨⟨(R u103 Z333 103),Z4652,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R u93 Z1488 93),Z5222,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2467,(R Z7127 u64 64),Z2467,Z2467⟩,Z3595⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4823 u124 124),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1735,(R Z5757 u102 102),Z1735,Z1735⟩,⟨(R u113 Z2708 113),(R (R Z7733 u99 99) u104 104),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3835⟩,⟨⟨(R u24 Z1107 24),(R (R Z4961 u12 12) u76 76),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u103 (R Z2029 u99 99) 103),Z6364,(R u103 (R Z2029 u99 99) 103),(R u103 (R Z2029 u99 99) 103)⟩,(R u113 Z2927 113),(R (R Z4070 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4354,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1355,(R (R (R Z5056 u12 12) u76 76) u127 127),Z1355,Z1355⟩,⟨(R u109 Z2315 109),(R Z6805 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3323⟩,⟨⟨Z366,(R Z4720 u127 127),Z366,Z366⟩,⟨(R u29 Z1507 29),(R Z5297 u127 127),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2511 113),(R Z7397 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3649⟩,⟨⟨(R u80 Z811 80),(R Z4872 u102 102),(R u80 Z811 80),(R u80 Z811 80)⟩,⟨Z1819,(R Z5865 u127 127),Z1819,Z1819⟩,⟨Z2769,(R Z7765 u64 64),Z2769,Z2769⟩,Z3883⟩,⟨⟨(R u24 Z1151 24),(R (R (R Z4978 u12 12) u76 76) u127 127),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R u109 Z2115 109),(R Z6426 u83 83),(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z2990,(R (R Z4096 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4442,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1407 u83 83),(R (R Z5101 u78 78) u127 127),(R Z1407 u83 83),(R Z1407 u83 83)⟩,⟨(R u45 Z2333 45),Z6842,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3385⟩,⟨⟨Z455,(R (R Z4745 u12 12) u76 76),Z455,Z455⟩,⟨(R u29 Z1565 29),(R Z5477 u102 102),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2550 113),(R Z7539 u104 104),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3712⟩,⟨⟨Z926,(R (R (R Z4910 u12 12) u76 76) u78 78),Z926,Z926⟩,⟨Z1837,Z6012,Z1837,Z1837⟩,⟨(R Z2810 u39 39),(R (R Z7807 u64 64) u104 104),(R Z2810 u39 39),(R Z2810 u39 39)⟩,Z4006⟩,⟨⟨(R u24 Z1204 24),(R (R Z4998 u12 12) u76 76),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z2182,(R Z6540 u104 104),Z2182,Z2182⟩,(R (R Z3046 u124 124) u127 127),(R (R Z4114 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4183 u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1278,(R (R (R Z5020 u12 12) u76 76) u127 127),Z1278,Z1278⟩,⟨(R Z2241 u99 99),(R (R Z6600 u64 64) u99 99),(R Z2241 u99 99),(R Z2241 u99 99)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z300,Z4584,Z300,Z300⟩,⟨(R (R (R Z1464 u76 76) u84 84) u124 124),(R (R (R Z5191 u78 78) u124 124) u127 127),(R (R (R Z1464 u76 76) u84 84) u124 124),(R (R (R Z1464 u76 76) u84 84) u124 124)⟩,⟨(R u109 Z2412 109),(R Z7009 u104 104),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3500⟩,⟨⟨Z531,Z4801,Z531,Z531⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5592,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2628,(R (R Z7629 u64 64) u83 83),Z2628,Z2628⟩,Z3773⟩,⟨⟨(R u24 (R u20 Z1006 20) 24),(R (R Z4933 u12 12) u76 76),(R u24 (R u20 Z1006 20) 24),(R u24 (R u20 Z1006 20) 24)⟩,⟨Z1943,(R Z6138 u104 104),Z1943,Z1943⟩,Z2871,(R (R (R Z4052 u12 12) u76 76) u78 78)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4247,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1335,(R (R (R Z5044 u12 12) u76 76) u124 124),Z1335,Z1335⟩,⟨(R (R Z2291 u76 76) u124 124),(R Z6710 u64 64),(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,Z3304⟩,⟨⟨Z340,(R Z4672 u127 127),Z340,Z340⟩,⟨(R u93 Z1493 93),(R Z5226 u102 102),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u80 Z2474 80),Z7165,(R u80 Z2474 80),(R u80 Z2474 80)⟩,Z3615⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4835 u124 124),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1753,(R Z5796 u102 102),Z1753,Z1753⟩,⟨Z2731,(R Z7741 u104 104),Z2731,Z2731⟩,Z3866⟩,⟨⟨Z1128,(R (R (R Z4965 u12 12) u76 76) u127 127),Z1128,Z1128⟩,⟨Z2044,Z6382,Z2044,Z2044⟩,Z2946,(R (R Z4076 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u20 Z160 20),(R Z4360 u124 124),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1359,(R Z5063 u78 78),Z1359,Z1359⟩,⟨(R u109 Z2319 109),(R Z6811 u83 83),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3327⟩,⟨⟨Z380,(R Z4731 u127 127),Z380,Z380⟩,⟨(R u93 Z1527 93),(R Z5309 u127 127),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2515 113),(R Z7495 u83 83),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3672⟩,⟨⟨(R u80 (R (R Z824 u76 76) u78 78) 80),(R Z4886 u124 124),(R u80 (R (R Z824 u76 76) u78 78) 80),(R u80 (R (R Z824 u76 76) u78 78) 80)⟩,⟨Z1823,(R Z5980 u83 83),Z1823,Z1823⟩,⟨Z2778,(R (R Z7771 u99 99) u104 104),Z2778,Z2778⟩,(R (R Z3974 u12 12) u76 76)⟩,⟨⟨(R u24 Z1158 24),(R (R Z4985 u12 12) u76 76),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u109 Z2128 109),(R Z6436 u83 83),(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R Z2994 u124 124),(R (R Z4101 u12 12) u76 76)⟩⟩,⟨⟨⟨Z255,(R Z4458 u124 124),Z255,Z255⟩,⟨(R Z1411 u83 83),(R Z5111 u78 78),(R Z1411 u83 83),(R Z1411 u83 83)⟩,⟨(R u45 Z2337 45),(R Z6856 u104 104),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3413⟩,⟨⟨Z476,(R (R Z4749 u12 12) u76 76),Z476,Z476⟩,⟨(R u29 Z1569 29),(R Z5505 u127 127),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2554 113),(R Z7543 u104 104),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3729⟩,⟨⟨(R Z932 u84 84),(R (R (R Z4915 u12 12) u76 76) u78 78),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1859,Z6030,Z1859,Z1859⟩,⟨Z2820,(R (R Z7814 u64 64) u104 104),Z2820,Z2820⟩,Z4024⟩,⟨⟨(R u24 (R u20 Z1208 20) 24),(R (R Z5002 u12 12) u76 76),(R u24 (R u20 Z1208 20) 24),(R u24 (R u20 Z1208 20) 24)⟩,⟨Z2186,Z6548,Z2186,Z2186⟩,Z3054,(R (R (R Z4118 u12 12) u76 76) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4130 u78 78),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u24 (R u20 Z1213 20) 24),(R (R Z5008 u12 12) u76 76),(R u24 (R u20 Z1213 20) 24),(R u24 (R u20 Z1213 20) 24)⟩,⟨Z2197,(R Z6566 u64 64),Z2197,Z2197⟩,Z3062⟩,⟨⟨Z265,(R Z4503 u124 124),Z265,Z265⟩,⟨Z1417,(R (R Z5137 u78 78) u127 127),Z1417,Z1417⟩,⟨(R u109 Z2361 109),Z6867,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3451⟩,⟨⟨Z495,(R Z4761 u78 78),Z495,Z495⟩,⟨(R u93 Z1591 93),(R Z5523 u102 102),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2574,(R Z7578 u83 83),Z2574,Z2574⟩,Z3739⟩,⟨⟨(R u20 Z992 20),(R (R (R (R Z4920 u12 12) u76 76) u78 78) u127 127),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R (R Z1867 u99 99) u104 104),(R Z6052 u83 83),(R (R Z1867 u99 99) u104 104),(R (R Z1867 u99 99) u104 104)⟩,⟨Z2840,Z7835,Z2840,Z2840⟩,Z4036⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4200,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u93 Z1293 93),(R (R (R (R Z5026 u12 12) u76 76) u102 102) u124 124),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2248,(R Z6610 u104 104),Z2248,Z2248⟩,Z3195⟩,⟨⟨(R Z323 u39 39),(R Z4598 u102 102),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u29 Z1472 29),Z5212,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2440,Z7029,Z2440,Z2440⟩,Z3545⟩,⟨⟨Z556,(R Z4810 u124 124),Z556,Z556⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5651 u124 124) u127 127),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2675 u124 124),(R Z7707 u104 104),(R Z2675 u124 124),(R Z2675 u124 124)⟩,Z3813⟩,⟨⟨(R u93 Z1070 93),(R (R Z4953 u12 12) u76 76),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1950,Z6192,Z1950,Z1950⟩,(R (R Z2890 u88 88) u104 104),(R (R Z4062 u12 12) u76 76)⟩⟩,⟨⟨⟨Z88,Z4318,Z88,Z88⟩,⟨Z1344,(R (R Z5049 u12 12) u76 76),Z1344,Z1344⟩,⟨(R u45 Z2298 45),Z6772,(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R (R Z3312 u124 124) u127 127)⟩,⟨⟨Z347,(R Z4690 u127 127),Z347,Z347⟩,⟨(R u93 Z1499 93),(R Z5246 u127 127),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2495 49),Z7275,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3633⟩,⟨⟨(R Z746 u16 16),(R Z4859 u102 102),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1762,(R Z5812 u102 102),Z1762,Z1762⟩,⟨Z2749,Z7748,Z2749,Z2749⟩,Z3876⟩,⟨⟨(R Z1143 u88 88),(R (R (R Z4970 u12 12) u76 76) u102 102),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2049,(R Z6398 u64 64),Z2049,Z2049⟩,Z2961,(R (R Z4083 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4374,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1380,(R Z5089 u78 78),Z1380,Z1380⟩,⟨(R u109 Z2325 109),(R Z6831 u104 104),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3339⟩,⟨⟨Z406,(R (R Z4737 u12 12) u76 76),Z406,Z406⟩,⟨(R u93 Z1535 93),Z5441,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2521 113),(R Z7514 u104 104),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3689⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4901 u124 124),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1828,(R Z5994 u99 99),Z1828,Z1828⟩,⟨(R Z2785 u102 102),(R Z7797 u104 104),(R Z2785 u102 102),(R Z2785 u102 102)⟩,Z3983⟩,⟨⟨(R (R Z1196 u83 83) u88 88),(R (R (R Z4990 u12 12) u76 76) u127 127),(R (R Z1196 u83 83) u88 88),(R (R Z1196 u83 83) u88 88)⟩,⟨Z2152,Z6510,Z2152,Z2152⟩,Z3005,(R (R Z4107 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4152 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u24 Z1217 24),(R (R (R Z5012 u12 12) u76 76) u102 102),(R u24 Z1217 24),(R u24 Z1217 24)⟩,⟨Z2210,(R (R Z6572 u99 99) u104 104),Z2210,Z2210⟩,(R Z3078 u64 64)⟩,⟨⟨Z285,(R Z4553 u102 102),Z285,Z285⟩,⟨(R u20 Z1424 20),(R Z5155 u78 78),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u45 Z2385 45),(R Z6900 u64 64),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3456⟩,⟨⟨(R (R Z508 u76 76) u78 78),Z4770,(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5548 u124 124),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2587 49),(R Z7586 u83 83),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3759⟩,⟨⟨(R u20 Z997 20),(R (R Z4925 u12 12) u76 76),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R u45 Z1880 45),(R Z6072 u104 104),(R u45 Z1880 45),(R u45 Z1880 45)⟩,Z2852,Z4043⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4220 u102 102),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1311,(R (R Z5037 u12 12) u76 76),Z1311,Z1311⟩,⟨Z2256,(R (R Z6628 u64 64) u104 104),Z2256,Z2256⟩,Z3208⟩,⟨⟨(R u103 Z330 103),(R (R Z4612 u102 102) u124 124),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R u93 Z1485 93),(R Z5219 u124 124),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7099 u83 83) u104 104),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3575⟩,⟨⟨(R Z561 u76 76),Z4814,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1729,(R Z5697 u127 127),Z1729,Z1729⟩,⟨(R (R Z2680 u84 84) u124 124),(R Z7717 u64 64),(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩,Z3825⟩,⟨⟨(R u93 Z1083 93),(R (R (R Z4957 u12 12) u76 76) u102 102),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R (R u103 (R Z2026 u99 99) 103) u104 104),(R Z6350 u83 83),(R (R u103 (R Z2026 u99 99) 103) u104 104),(R (R u103 (R Z2026 u99 99) 103) u104 104)⟩,(R u49 Z2901 49),(R (R Z4067 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4334 u102 102),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1352,(R (R (R Z5053 u12 12) u76 76) u127 127),Z1352,Z1352⟩,⟨(R u45 Z2312 45),Z6799,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3319⟩,⟨⟨(R u24 Z359 24),Z4716,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u29 Z1504 29),(R Z5279 u102 102),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2508 113),(R Z7312 u104 104),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3644⟩,⟨⟨(R u80 Z757 80),(R Z4867 u127 127),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨Z1789,(R Z5857 u124 124),Z1789,Z1789⟩,⟨Z2757,Z7760,Z2757,Z2757⟩,Z3880⟩,⟨⟨(R Z1147 u88 88),(R (R Z4975 u12 12) u76 76),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u45 Z2084 45),(R (R Z6416 u83 83) u99 99),(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z2979,(R (R (R Z4088 u12 12) u76 76) u102 102)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4414,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1392,(R Z5098 u78 78),Z1392,Z1392⟩,⟨(R u45 Z2330 45),(R Z6839 u99 99),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3373⟩,⟨⟨(R u1 Z420 1),(R (R Z4741 u12 12) u76 76),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u29 Z1556 29),(R Z5474 u102 102),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2528 49),(R Z7521 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3707⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z4907 u12 12) u76 76) u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1833,Z6006,Z1833,Z1833⟩,⟨Z2796,(R (R Z7802 u64 64) u104 104),Z2796,Z2796⟩,Z3992⟩,⟨⟨(R Z1200 u83 83),(R (R Z4995 u12 12) u76 76),(R Z1200 u83 83),(R Z1200 u83 83)⟩,⟨Z2176,(R Z6534 u99 99),Z2176,Z2176⟩,Z3018,(R (R (R Z4111 u12 12) u76 76) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4176 u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u24 Z1221 24),(R (R Z5017 u12 12) u76 76),(R u24 Z1221 24),(R u24 Z1221 24)⟩,⟨Z2238,(R Z6580 u99 99),Z2238,Z2238⟩,(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨(R (R Z297 u78 78) u102 102),Z4576,(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨Z1440,(R (R Z5163 u78 78) u102 102),Z1440,Z1440⟩,⟨(R u45 Z2398 45),(R Z6991 u64 64),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3463⟩,⟨⟨Z524,Z4782,Z524,Z524⟩,⟨(R u80 Z1648 80),(R (R Z5558 u102 102) u127 127),(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u113 Z2602 113),(R (R (R Z7611 u64 64) u83 83) u104 104),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3763⟩,⟨⟨(R u24 (R u20 Z1001 20) 24),(R (R Z4930 u12 12) u76 76),(R u24 (R u20 Z1001 20) 24),(R u24 (R u20 Z1001 20) 24)⟩,⟨Z1936,Z6084,Z1936,Z1936⟩,(R Z2861 u64 64),(R Z4048 u127 127)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4240,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1327,(R (R (R Z5041 u12 12) u76 76) u127 127),Z1327,Z1327⟩,⟨Z2270,Z6668,Z2270,Z2270⟩,(R Z3234 u64 64)⟩,⟨⟨Z334,(R Z4662 u124 124),Z334,Z334⟩,⟨(R u93 Z1489 93),Z5223,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u80 Z2468 80),(R Z7148 u104 104),(R u80 Z2468 80),(R u80 Z2468 80)⟩,Z3596⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4824,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1736,(R (R Z5760 u102 102) u127 127),Z1736,Z1736⟩,⟨(R u113 Z2714 113),(R Z7734 u99 99),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3854⟩,⟨⟨(R u24 Z1108 24),(R (R Z4962 u12 12) u76 76),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z2041,(R Z6366 u99 99),Z2041,Z2041⟩,(R u113 Z2928 113),(R (R Z4072 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4356,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1356,(R Z5059 u78 78),Z1356,Z1356⟩,⟨(R u109 Z2316 109),(R Z6807 u83 83),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3324⟩,⟨⟨(R u24 Z369 24),(R Z4724 u124 124),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R u29 Z1508 29),Z5301,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2512 113),(R Z7490 u83 83),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3651⟩,⟨⟨(R u80 Z812 80),(R (R Z4873 u102 102) u124 124),(R u80 Z812 80),(R u80 Z812 80)⟩,⟨Z1820,Z5954,Z1820,Z1820⟩,⟨Z2771,(R Z7767 u64 64),Z2771,Z2771⟩,Z3885⟩,⟨⟨(R u24 Z1152 24),(R (R Z4979 u12 12) u76 76),(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨(R u109 Z2116 109),(R Z6428 u83 83),(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z2991,(R (R Z4097 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4446,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1408 u83 83),(R Z5102 u78 78),(R Z1408 u83 83),(R Z1408 u83 83)⟩,⟨(R u45 Z2334 45),(R (R Z6848 u99 99) u104 104),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3388⟩,⟨⟨Z459,(R (R Z4746 u12 12) u76 76),Z459,Z459⟩,⟨(R u29 Z1566 29),(R (R Z5478 u102 102) u124 124),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2551 113),(R Z7540 u104 104),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3718⟩,⟨⟨Z927,(R (R (R Z4911 u12 12) u76 76) u78 78),Z927,Z927⟩,⟨Z1838,Z6014,Z1838,Z1838⟩,⟨(R u103 Z2816 103),(R Z7808 u104 104),(R u103 Z2816 103),(R u103 Z2816 103)⟩,Z4011⟩,⟨⟨(R u24 Z1205 24),(R (R (R Z4999 u12 12) u76 76) u124 124),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2183,Z6542,Z2183,Z2183⟩,(R (R Z3047 u124 124) u127 127),(R (R Z4115 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4184 u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u93 Z1281 93),(R (R (R Z5022 u12 12) u76 76) u102 102),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2242,(R Z6602 u104 104),Z2242,Z2242⟩,Z3158⟩,⟨⟨Z308,(R Z4587 u127 127),Z308,Z308⟩,⟨(R (R (R Z1465 u76 76) u84 84) u124 124),(R (R Z5192 u78 78) u127 127),(R (R (R Z1465 u76 76) u84 84) u124 124),(R (R (R Z1465 u76 76) u84 84) u124 124)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z7011 u104 104),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3501⟩,⟨⟨(R Z536 u12 12),Z4803,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5608 u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2645,(R Z7689 u104 104),Z2645,Z2645⟩,Z3774⟩,⟨⟨(R u24 (R u20 Z1007 20) 24),(R (R (R Z4934 u12 12) u76 76) u124 124),(R u24 (R u20 Z1007 20) 24),(R u24 (R u20 Z1007 20) 24)⟩,⟨Z1945,Z6148,Z1945,Z1945⟩,Z2877,(R (R Z4054 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4248,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1337,(R (R Z5045 u12 12) u76 76),Z1337,Z1337⟩,⟨(R (R Z2292 u76 76) u124 124),Z6724,(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,Z3305⟩,⟨⟨(R u103 Z341 103),Z4679,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u93 Z1494 93),Z5231,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u80 Z2477 80),(R Z7169 u64 64),(R u80 Z2477 80),(R u80 Z2477 80)⟩,Z3618⟩,⟨⟨(R Z693 u16 16),Z4836,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1754,(R Z5800 u102 102),Z1754,Z1754⟩,⟨Z2734,(R Z7742 u104 104),Z2734,Z2734⟩,Z3868⟩,⟨⟨Z1131,(R (R Z4966 u12 12) u76 76),Z1131,Z1131⟩,⟨Z2045,Z6384,Z2045,Z2045⟩,Z2947,(R (R Z4077 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4362,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1360,(R Z5069 u78 78),Z1360,Z1360⟩,⟨(R u109 Z2320 109),(R Z6812 u83 83),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3331⟩,⟨⟨(R u80 Z381 80),(R Z4732 u127 127),(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R u93 Z1528 93),(R (R Z5311 u124 124) u127 127),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2516 113),(R Z7497 u83 83),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3674⟩,⟨⟨(R u80 (R (R Z825 u76 76) u78 78) 80),Z4887,(R u80 (R (R Z825 u76 76) u78 78) 80),(R u80 (R (R Z825 u76 76) u78 78) 80)⟩,⟨Z1824,Z5986,Z1824,Z1824⟩,⟨(R Z2781 u102 102),(R (R (R Z7775 u64 64) u99 99) u104 104),(R Z2781 u102 102),(R Z2781 u102 102)⟩,(R (R Z3975 u12 12) u76 76)⟩,⟨⟨Z1161,(R (R Z4986 u12 12) u76 76),Z1161,Z1161⟩,⟨Z2136,(R Z6440 u83 83),Z2136,Z2136⟩,(R Z2995 u124 124),(R (R Z4103 u12 12) u76 76)⟩⟩,⟨⟨⟨Z256,(R Z4459 u124 124),Z256,Z256⟩,⟨(R Z1412 u83 83),(R (R Z5112 u78 78) u124 124),(R Z1412 u83 83),(R Z1412 u83 83)⟩,⟨(R u45 Z2338 45),(R Z6857 u104 104),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3417⟩,⟨⟨Z477,(R (R (R Z4750 u12 12) u76 76) u127 127),Z477,Z477⟩,⟨(R u93 Z1580 93),(R Z5506 u124 124),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2555 113),(R Z7544 u104 104),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3733⟩,⟨⟨(R Z933 u84 84),(R (R (R Z4916 u12 12) u76 76) u78 78),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1860,Z6032,Z1860,Z1860⟩,⟨(R u103 Z2823 103),(R (R Z7817 u64 64) u104 104),(R u103 Z2823 103),(R u103 Z2823 103)⟩,Z4026⟩,⟨⟨(R u24 Z1209 24),(R (R (R Z5003 u12 12) u76 76) u102 102),(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨Z2187,Z6550,Z2187,Z2187⟩,Z3055,(R (R (R Z4119 u12 12) u76 76) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4132 u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u24 (R u20 Z1214 20) 24),(R (R (R Z5009 u12 12) u76 76) u124 124),(R u24 (R u20 Z1214 20) 24),(R u24 (R u20 Z1214 20) 24)⟩,⟨Z2198,(R Z6568 u64 64),Z2198,Z2198⟩,Z3068⟩,⟨⟨Z267,(R Z4510 u127 127),Z267,Z267⟩,⟨(R u20 Z1418 20),(R Z5146 u78 78),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R (R Z2381 u78 78) u102 102),(R Z6868 u64 64),(R (R Z2381 u78 78) u102 102),(R (R Z2381 u78 78) u102 102)⟩,Z3452⟩,⟨⟨Z505,(R Z4764 u78 78),Z505,Z505⟩,⟨(R u93 Z1593 93),Z5530,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2575,(R (R Z7580 u83 83) u104 104),Z2575,Z2575⟩,Z3741⟩,⟨⟨(R u24 (R u20 Z994 20) 24),(R (R Z4922 u12 12) u76 76),(R u24 (R u20 Z994 20) 24),(R u24 (R u20 Z994 20) 24)⟩,⟨(R (R Z1869 u99 99) u104 104),Z6062,(R (R Z1869 u99 99) u104 104),(R (R Z1869 u99 99) u104 104)⟩,⟨(R u24 Z2844 24),Z7844,(R u24 Z2844 24),(R u24 Z2844 24)⟩,(R Z4038 u124 124)⟩⟩,⟨⟨⟨Z35,Z4208,Z35,Z35⟩,⟨Z1304,(R (R (R Z5027 u12 12) u76 76) u102 102),Z1304,Z1304⟩,⟨Z2250,(R Z6620 u104 104),Z2250,Z2250⟩,Z3196⟩,⟨⟨(R Z324 u39 39),(R Z4602 u102 102),(R Z324 u39 39),(R Z324 u39 39)⟩,⟨(R u29 Z1477 29),(R Z5213 u102 102),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R Z2456 u64 64),(R Z7082 u83 83),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3560⟩,⟨⟨Z557,Z4811,Z557,Z557⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5674 u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2676 u84 84) u124 124),(R Z7710 u104 104),(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩,Z3816⟩,⟨⟨(R u93 Z1076 93),(R (R Z4954 u12 12) u76 76),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u103 Z2019 103),Z6210,(R u103 Z2019 103),(R u103 Z2019 103)⟩,(R (R Z2891 u88 88) u104 104),(R (R Z4063 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4322,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1347,(R (R (R Z5050 u12 12) u76 76) u127 127),Z1347,Z1347⟩,⟨(R u45 Z2299 45),(R Z6793 u83 83),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R (R Z3313 u124 124) u127 127)⟩,⟨⟨Z353,(R Z4692 u127 127),Z353,Z353⟩,⟨Z1500,Z5248,Z1500,Z1500⟩,⟨(R u49 Z2505 49),Z7280,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3635⟩,⟨⟨(R Z747 u16 16),Z4861,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1763 u102 102),(R (R Z5813 u102 102) u127 127),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2750,Z7749,Z2750,Z2750⟩,Z3877⟩,⟨⟨(R Z1144 u88 88),(R (R Z4972 u12 12) u76 76),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2050,(R Z6400 u64 64),Z2050,Z2050⟩,Z2962,(R (R Z4084 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z4388 u102 102),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1382,(R Z5090 u78 78),Z1382,Z1382⟩,⟨(R u109 Z2326 109),Z6832,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3341⟩,⟨⟨(R u1 Z408 1),(R (R Z4738 u12 12) u76 76),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1553,Z5452,Z1553,Z1553⟩,⟨Z2522,Z7515,Z2522,Z2522⟩,Z3690⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4903 u127 127),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1829,(R Z5996 u99 99),Z1829,Z1829⟩,⟨(R Z2786 u102 102),(R Z7798 u104 104),(R Z2786 u102 102),(R Z2786 u102 102)⟩,Z3984⟩,⟨⟨(R (R Z1197 u83 83) u88 88),(R (R Z4991 u12 12) u76 76),(R (R Z1197 u83 83) u88 88),(R (R Z1197 u83 83) u88 88)⟩,⟨Z2156,Z6512,Z2156,Z2156⟩,Z3006,(R (R Z4108 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4156 u78 78) u102 102),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u24 (R u20 Z1218 20) 24),(R (R Z5014 u12 12) u76 76),(R u24 (R u20 Z1218 20) 24),(R u24 (R u20 Z1218 20) 24)⟩,⟨Z2212,(R Z6574 u99 99),Z2212,Z2212⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R Z294 u78 78),(R Z4556 u102 102),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1426,(R (R Z5158 u78 78) u102 102),Z1426,Z1426⟩,⟨(R u45 Z2386 45),Z6948,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3458⟩,⟨⟨(R Z509 u76 76),Z4771,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u80 Z1638 80),(R Z5550 u127 127),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u49 Z2589 49),(R (R Z7587 u64 64) u83 83),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3760⟩,⟨⟨(R u20 Z998 20),(R (R Z4926 u12 12) u76 76),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6078,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,(R u24 Z2853 24),Z4044⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4227,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1321,(R (R Z5038 u12 12) u76 76),Z1321,Z1321⟩,⟨Z2259,(R Z6652 u64 64),Z2259,Z2259⟩,Z3209⟩,⟨⟨Z331,(R Z4616 u102 102),Z331,Z331⟩,⟨(R u93 Z1486 93),Z5220,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z7106 u64 64) u83 83),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3589⟩,⟨⟨(R Z562 u76 76),(R Z4817 u102 102),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1730,(R Z5701 u127 127),Z1730,Z1730⟩,⟨(R u49 Z2682 49),Z7725,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3829⟩,⟨⟨Z1091,(R (R Z4959 u12 12) u76 76),Z1091,Z1091⟩,⟨(R (R u103 Z2027 103) u104 104),(R Z6352 u83 83),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,Z2916,(R (R Z4068 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4336 u102 102),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1353,(R (R (R Z5054 u12 12) u76 76) u124 124),Z1353,Z1353⟩,⟨(R u109 Z2313 109),Z6800,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3320⟩,⟨⟨(R u24 Z363 24),(R Z4718 u127 127),(R u24 Z363 24),(R u24 Z363 24)⟩,⟨(R u29 Z1505 29),(R Z5283 u102 102),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2509 113),(R Z7382 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3645⟩,⟨⟨(R u80 Z758 80),(R Z4869 u102 102),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R Z1791 u39 39),(R Z5859 u127 127),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2762,Z7761,Z2762,Z2762⟩,Z3881⟩,⟨⟨Z1148,(R (R (R Z4976 u12 12) u76 76) u124 124),Z1148,Z1148⟩,⟨Z2107,(R (R Z6418 u83 83) u104 104),Z2107,Z2107⟩,Z2982,(R (R Z4094 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4416,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1393,(R (R Z5099 u78 78) u124 124),Z1393,Z1393⟩,⟨(R u45 Z2331 45),(R Z6840 u104 104),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3382⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4742 u12 12) u76 76) u102 102),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1557 29),(R Z5475 u102 102),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2530 49),(R Z7523 u104 104),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3708⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z4908 u12 12) u76 76) u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1834,Z6008,Z1834,Z1834⟩,⟨Z2802,(R Z7803 u104 104),Z2802,Z2802⟩,Z3996⟩,⟨⟨(R u24 (R u20 Z1202 20) 24),(R (R Z4996 u12 12) u76 76),(R u24 (R u20 Z1202 20) 24),(R u24 (R u20 Z1202 20) 24)⟩,⟨Z2177,(R Z6536 u99 99),Z2177,Z2177⟩,Z3041,(R (R (R Z4112 u12 12) u76 76) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4179 u78 78) u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u24 Z1225 24),(R (R (R Z5018 u12 12) u76 76) u124 124),(R u24 Z1225 24),(R u24 Z1225 24)⟩,⟨(R Z2239 u99 99),(R Z6584 u99 99),(R Z2239 u99 99),(R Z2239 u99 99)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R (R Z298 u78 78) u102 102),(R Z4580 u124 124),(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨(R (R Z1462 u76 76) u124 124),(R (R (R Z5164 u78 78) u102 102) u127 127),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u109 Z2409 109),Z6994,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3465⟩,⟨⟨Z525,(R Z4783 u127 127),Z525,Z525⟩,⟨(R u80 Z1651 80),(R Z5576 u127 127),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u113 Z2603 113),(R (R Z7617 u64 64) u83 83),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3764⟩,⟨⟨(R u24 (R u20 Z1002 20) 24),(R (R Z4931 u12 12) u76 76),(R u24 (R u20 Z1002 20) 24),(R u24 (R u20 Z1002 20) 24)⟩,⟨Z1937,(R Z6098 u64 64),Z1937,Z1937⟩,Z2867,(R (R (R Z4050 u12 12) u76 76) u78 78)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4244 u124 124),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1330,(R (R Z5042 u12 12) u76 76),Z1330,Z1330⟩,⟨Z2273,(R Z6706 u64 64),Z2273,Z2273⟩,(R Z3235 u64 64)⟩,⟨⟨(R u103 Z335 103),(R Z4663 u124 124),(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R u93 Z1490 93),Z5224,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u80 Z2471 80),(R (R Z7151 u64 64) u104 104),(R u80 Z2471 80),(R u80 Z2471 80)⟩,Z3613⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4825 u127 127),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1737,(R Z5785 u127 127),Z1737,Z1737⟩,⟨(R u113 Z2719 113),(R Z7735 u99 99),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3860⟩,⟨⟨(R u24 Z1111 24),(R (R (R Z4963 u12 12) u76 76) u124 124),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z2042,Z6378,Z2042,Z2042⟩,(R u113 Z2934 113),(R (R Z4073 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4358 u124 124),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1357,(R Z5060 u78 78),Z1357,Z1357⟩,⟨(R u109 Z2317 109),(R Z6808 u83 83),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3325⟩,⟨⟨(R u24 Z372 24),(R (R Z4726 u124 124) u127 127),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R u29 Z1509 29),(R Z5302 u127 127),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2513 113),(R (R Z7493 u83 83) u104 104),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3656⟩,⟨⟨(R u80 Z813 80),(R Z4874 u102 102),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨Z1821,Z5974,Z1821,Z1821⟩,⟨Z2773,(R (R Z7769 u99 99) u104 104),Z2773,Z2773⟩,Z3886⟩,⟨⟨(R u24 Z1154 24),(R (R Z4980 u12 12) u76 76),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u109 Z2121 109),(R Z6430 u83 83),(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z2992,(R (R Z4099 u12 12) u76 76)⟩⟩,⟨⟨⟨Z244,Z4455,Z244,Z244⟩,⟨Z1409,(R Z5103 u78 78),Z1409,Z1409⟩,⟨(R u45 Z2335 45),(R Z6849 u99 99),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3390⟩,⟨⟨Z465,(R (R Z4747 u12 12) u76 76),Z465,Z465⟩,⟨(R u29 Z1567 29),(R Z5479 u102 102),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2552 113),(R Z7541 u104 104),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3719⟩,⟨⟨Z929,(R (R (R (R Z4912 u12 12) u76 76) u78 78) u102 102),Z929,Z929⟩,⟨Z1839,(R Z6026 u64 64),Z1839,Z1839⟩,⟨Z2817,(R Z7810 u104 104),Z2817,Z2817⟩,Z4012⟩,⟨⟨(R u24 (R u20 Z1206 20) 24),(R (R Z5000 u12 12) u76 76),(R u24 (R u20 Z1206 20) 24),(R u24 (R u20 Z1206 20) 24)⟩,⟨Z2184,Z6544,Z2184,Z2184⟩,(R (R Z3048 u124 124) u127 127),(R (R Z4116 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4186 u78 78) u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u93 Z1286 93),(R (R (R Z5023 u12 12) u76 76) u102 102),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2243,(R Z6604 u104 104),Z2243,Z2243⟩,(R Z3181 u64 64)⟩,⟨⟨Z314,(R Z4588 u127 127),Z314,Z314⟩,⟨(R u29 Z1468 29),Z5208,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2421 109),(R (R Z7015 u64 64) u104 104),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3505⟩,⟨⟨Z550,(R Z4804 u102 102),Z550,Z550⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5621 u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2649,(R Z7696 u64 64),Z2649,Z2649⟩,Z3794⟩,⟨⟨(R u24 (R u20 Z1008 20) 24),(R (R Z4935 u12 12) u76 76),(R u24 (R u20 Z1008 20) 24),(R u24 (R u20 Z1008 20) 24)⟩,⟨Z1946,Z6150,Z1946,Z1946⟩,(R Z2887 u104 104),(R (R Z4055 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4250 u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1341,(R (R (R Z5046 u12 12) u76 76) u127 127),Z1341,Z1341⟩,⟨(R (R Z2293 u76 76) u124 124),(R Z6730 u64 64),(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,Z3306⟩,⟨⟨Z343,Z4680,Z343,Z343⟩,⟨(R u93 Z1495 93),(R Z5232 u124 124),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u80 Z2480 80),Z7204,(R u80 Z2480 80),(R u80 Z2480 80)⟩,Z3619⟩,⟨⟨(R Z694 u16 16),(R Z4837 u127 127),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R Z1759 u102 102),(R (R Z5804 u102 102) u124 124),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2737,(R Z7743 u104 104),Z2737,Z2737⟩,Z3873⟩,⟨⟨Z1139,(R (R Z4967 u12 12) u76 76),Z1139,Z1139⟩,⟨Z2046,Z6388,Z2046,Z2046⟩,Z2950,(R (R Z4078 u12 12) u76 76)⟩⟩,⟨⟨⟨Z174,Z4364,Z174,Z174⟩,⟨Z1364,(R (R Z5070 u78 78) u124 124),Z1364,Z1364⟩,⟨(R u109 Z2321 109),(R Z6815 u83 83),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3333⟩,⟨⟨(R u80 Z384 80),(R (R (R Z4733 u12 12) u76 76) u78 78),(R u80 Z384 80),(R u80 Z384 80)⟩,⟨(R u93 Z1530 93),(R Z5312 u127 127),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2517 113),(R Z7498 u83 83),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3675⟩,⟨⟨(R u80 (R (R Z826 u76 76) u78 78) 80),(R Z4888 u127 127),(R u80 (R (R Z826 u76 76) u78 78) 80),(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,⟨Z1825,Z5988,Z1825,Z1825⟩,⟨Z2782,(R Z7776 u99 99),Z2782,Z2782⟩,(R (R Z3976 u12 12) u76 76)⟩,⟨⟨Z1167,(R (R Z4987 u12 12) u76 76),Z1167,Z1167⟩,⟨Z2146,(R Z6444 u83 83),Z2146,Z2146⟩,(R Z2996 u124 124),(R (R Z4104 u12 12) u76 76)⟩⟩,⟨⟨⟨Z261,(R Z4466 u127 127),Z261,Z261⟩,⟨Z1413,(R Z5113 u78 78),Z1413,Z1413⟩,⟨(R u45 Z2339 45),(R (R Z6862 u64 64) u104 104),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3418⟩,⟨⟨Z478,(R Z4753 u78 78),Z478,Z478⟩,⟨(R u93 Z1581 93),(R Z5508 u127 127),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2556 113),(R (R Z7545 u64 64) u104 104),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3735⟩,⟨⟨Z962,(R (R (R Z4917 u12 12) u76 76) u78 78),Z962,Z962⟩,⟨Z1864,Z6046,Z1864,Z1864⟩,⟨(R u103 Z2829 103),Z7825,(R u103 Z2829 103),(R u103 Z2829 103)⟩,Z4028⟩,⟨⟨(R u24 Z1210 24),(R (R Z5005 u12 12) u76 76),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨Z2188,Z6552,Z2188,Z2188⟩,Z3056,(R (R (R Z4120 u12 12) u76 76) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23052 ok23052)
