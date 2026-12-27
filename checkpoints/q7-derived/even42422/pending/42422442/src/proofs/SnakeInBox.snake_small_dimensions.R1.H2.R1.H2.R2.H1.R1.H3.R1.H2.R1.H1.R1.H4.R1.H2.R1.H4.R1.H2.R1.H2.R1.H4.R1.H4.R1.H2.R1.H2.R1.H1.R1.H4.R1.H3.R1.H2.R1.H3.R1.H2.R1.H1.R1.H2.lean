import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s35304 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3449251) (lf 57349) (lf 57349)) (node (lf 253979) (lf 6420169582758764707864) (lf 253979) (lf 253979)) (node (lf 99135164195684672269221896) (lf 1062934733606715404) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 197919140266084) (lf 134150351650836) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 1122313) (lf 954846689523949592) (lf 1122313) (lf 1122313)) (node (lf 11141415048) (lf 94568469561372) (lf 11141415048) (lf 11141415048)) (node (lf 7718232147) (lf 11141341222) (lf 7718232147) (lf 7718232147)) (node (lf 2023543) (lf 2097256) (lf 2023543) (lf 2023543))) (node (node (lf 87420906365063) (lf 123156845822019) (lf 87420906365063) (lf 87420906365063)) (node (lf 1098981675319574692) (lf 8265060166213724373022) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 9076798001593970114710) (lf 138001863180344) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3424537)) (node (node (lf 99516071190661) (lf 6641512492847125954576) (lf 99516071190661) (lf 99516071190661)) (node (lf 11806208975238779568176) (lf 8265060178308352278580) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 141302345474257) (lf 9127198728) (lf 141302345474257) (lf 141302345474257)) (lf 3440973))) (node (node (node (lf 1597575) (lf 3539327) (lf 1597575) (lf 1597575)) (node (lf 8117414155484147122316) (lf 8264852997332330070040) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 59928551661581) (lf 936833944174329870) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906726093) (lf 7969885235038023893014) (lf 15906726093) (lf 15906726093))) (node (node (lf 5033271307) (lf 85766739353628) (lf 5033271307) (lf 5033271307)) (node (lf 1062952877763674276) (lf 7896017197248293535772) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 64327135043605) (lf 2056296) (lf 64327135043605) (lf 64327135043605)) (node (lf 16510779608) (lf 7969930296323065118788) (lf 16510779608) (lf 16510779608))) (node (node (lf 44531361898505) (lf 864790088797028387) (lf 44531361898505) (lf 44531361898505)) (node (lf 516147) (lf 1008905284121002036) (lf 516147) (lf 516147)) (node (lf 119311441764505) (lf 1130534361507938372) (lf 119311441764505) (lf 119311441764505)) (lf 3260709)) (node (node (lf 47830836387863) (lf 8264843985735028801552) (lf 47830836387863) (lf 47830836387863)) (node (lf 1614019) (lf 963886874261880904) (lf 1614019) (lf 1614019)) (node (lf 106994141370981130044981282) (lf 1153029265873731592) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3424599))) (node (node (node (lf 9463472261) (lf 878300893047848976) (lf 9463472261) (lf 9463472261)) (node (lf 1351843) (lf 7084360455804573614104) (lf 1351843) (lf 1351843)) (node (lf 8707854109071898083468) (lf 882790749048438804) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 131407344877742) (lf 2097200) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 95117487743115) (lf 86866250981406) (lf 95117487743115) (lf 95117487743115)) (node (lf 131403384938639) (lf 783720903766032414) (lf 131403384938639) (lf 131403384938639)) (node (lf 134704470204565) (lf 1130522264732368932) (lf 134704470204565) (lf 134704470204565)) (node (lf 2105537) (lf 1153052360986968152) (lf 2105537) (lf 2105537))) (node (node (lf 936828446616682632) (lf 954868679756505152) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1400987) (lf 7084360467899201519662) (lf 1400987) (lf 1400987)) (node (lf 1827027) (lf 1130534361642156102) (lf 1827027) (lf 1827027)) (lf 3195187)) (node (node (lf 14429642899) (lf 963864887921655824) (lf 14429642899) (lf 14429642899)) (node (lf 1026937276495052932) (lf 16845438984) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7852597349) (lf 118756651761676) (lf 7852597349) (lf 7852597349)) (lf 3514795))) (node (node (node (lf 2617368583) (lf 878287699444989976) (lf 2617368583) (lf 2617368583)) (node (lf 1368103) (lf 8265060162915189489688) (lf 1368103) (lf 1368103)) (node (lf 6510223437) (lf 747682760361295894) (lf 6510223437) (lf 6510223437)) (node (lf 16577880275) (lf 130855172161606) (lf 16577880275) (lf 16577880275))) (node (node (lf 7526974222789667537028) (lf 107214464712756) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1990835) (lf 810734799177547806) (lf 1990835) (lf 1990835)) (node (lf 12618104419557713788998) (lf 91269867831334) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 3178761)) (node (node (lf 29139004497941) (lf 954875276826345539) (lf 29139004497941) (lf 29139004497941)) (node (lf 12684992669) (lf 7896125293534955274286) (lf 12684992669) (lf 12684992669)) (node (lf 1008927826794610844) (lf 138004682096744) (lf 1008927826794610844) (lf 1008927826794610844)) (lf 3547567)) (node (node (lf 48932092846089) (lf 7527136352371890192400) (lf 48932092846089) (lf 48932092846089)) (node (lf 48933703852103) (lf 698136016963354636) (lf 48933703852103) (lf 48933703852103)) (node (lf 1892455) (lf 17181032462) (lf 1892455) (lf 1892455)) (lf 3260781)))) (node (node (node (node (lf 548875) (lf 3391869) (lf 548875) (lf 548875)) (node (lf 1269899) (lf 7526974227183351070744) (lf 1269899) (lf 1269899)) (node (lf 614411) (lf 1107970729880502284) (lf 614411) (lf 614411)) (node (lf 197919140249672) (lf 891794094777892884) (lf 197919140249672) (lf 197919140249672))) (node (node (lf 9740205143286557491204) (lf 1008913529116033048) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 10994736874783047434250) (lf 1008900885000749084) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 16309199059) (lf 1269816) (lf 16309199059) (lf 16309199059)) (node (lf 16577880279) (lf 91266444820518) (lf 16577880279) (lf 16577880279))) (node (node (lf 96217938911367) (lf 864786790262095907) (lf 96217938911367) (lf 96217938911367)) (node (lf 1098981675319459988) (lf 810743601981456430) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 48934106603545) (lf 138005084799032) (lf 48934106603545) (lf 48934106603545)) (lf 3473693)) (node (node (lf 117108525670533) (lf 7822104113566684741648) (lf 117108525670533) (lf 117108525670533)) (node (lf 1441187618913452080) (lf 954868679756546112) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1153045214564942040) (lf 118756383326216) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3408207))) (node (node (node (lf 7158066364012550996100) (lf 684626312694005776) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1288063580369010702) (lf 94568201125912) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 114912724082885) (lf 1071941932995690510) (lf 114912724082885) (lf 114912724082885)) (node (lf 15906676909) (lf 11140464678) (lf 15906676909) (lf 15906676909))) (node (node (lf 13624254603) (lf 954848888547205148) (lf 13624254603) (lf 13624254603)) (node (lf 1062952877763625100) (lf 7822284264148849655836) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 12544308434414017740820) (lf 16846323828) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2056427) (lf 1153040265016705092) (lf 2056427) (lf 2056427))) (node (node (lf 44533509398537) (lf 107214463893556) (lf 44533509398537) (lf 44533509398537)) (node (lf 1564861) (lf 963875884916981824) (lf 1564861) (lf 1564861)) (node (lf 15101272277) (lf 1130538759554515012) (lf 15101272277) (lf 15101272277)) (lf 3211559)) (node (node (lf 10256777027746147745798) (lf 7084261372214724771856) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1613893) (lf 8265105227498765598796) (lf 1613893) (lf 1613893)) (node (lf 1876163) (lf 1153030365385375752) (lf 1876163) (lf 1876163)) (lf 3359067))) (node (node (node (lf 10000375941) (lf 79169669586960) (lf 10000375941) (lf 10000375941)) (node (lf 1315106070263537698) (lf 8264952076524132401176) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 5436399631) (lf 936833944576983060) (lf 5436399631) (lf 5436399631)) (node (lf 17248919761) (lf 14496235576) (lf 17248919761) (lf 17248919761))) (node (node (lf 112711552835723) (lf 954849988058832926) (lf 112711552835723) (lf 112711552835723)) (node (lf 1071961176664260750) (lf 918828892587393054) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 9002984002601856041108) (lf 1130534359360454692) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3187075)) (node (node (lf 114358941221000) (lf 963877535526600768) (lf 114358941221000) (lf 114358941221000)) (node (lf 1548349) (lf 7896017207143898185774) (lf 1548349) (lf 1548349)) (node (lf 1728715) (lf 140754334302278) (lf 1728715) (lf 1728715)) (lf 3326265)) (node (node (lf 14429642887) (lf 783705504831881232) (lf 14429642887) (lf 14429642887)) (node (lf 6912925767) (lf 882790748243132424) (lf 6912925767) (lf 6912925767)) (node (lf 7315693637) (lf 1153029266142167052) (lf 7315693637) (lf 7315693637)) (lf 3228003))) (node (node (node (lf 4765048839) (lf 107213927677976) (lf 4765048839) (lf 4765048839)) (node (lf 1324114368157466630) (lf 774706007795548188) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 6510223377) (lf 1130511268676403222) (lf 6510223377) (lf 6510223377)) (node (lf 7852679221) (lf 118761215164496) (lf 7852679221) (lf 7852679221))) (node (node (lf 7527046286980976582788) (lf 11544059976) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 64325255864371) (lf 8264952079822667284510) (lf 64325255864371) (lf 64325255864371)) (node (lf 122610110881943) (lf 1098969578946330662) (lf 122610110881943) (lf 122610110881943)) (lf 3178765)) (node (node (lf 46731190509573) (lf 1008918479804039244) (lf 46731190509573) (lf 46731190509573)) (node (lf 4362592287) (lf 8265105211006091182126) (lf 4362592287) (lf 4362592287)) (node (lf 123160269340830) (lf 1130537662727225452) (lf 123160269340830) (lf 123160269340830)) (lf 3260741)) (node (node (lf 84122774184073) (lf 918813493921644560) (lf 84122774184073) (lf 84122774184073)) (node (lf 48933166964745) (lf 16845471756) (lf 48933166964745) (lf 48933166964745)) (node (lf 7047274535) (lf 7969885230639977381902) (lf 7047274535) (lf 7047274535)) (lf 3482023)))) (node (node (node (node (lf 1106053) (lf 3506557) (lf 1106053) (lf 1106053)) (node (lf 1279055281468424212) (lf 774706007527112728) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 1053954476615417994) (lf 16845488142) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16040960235) (lf 108861718052886) (lf 16040960235) (lf 16040960235))) (node (node (lf 9731907719) (lf 107213927710748) (lf 9731907719) (lf 9731907719)) (node (lf 11745452171) (lf 7527055294175667142684) (lf 11745452171) (lf 11745452171)) (node (lf 8929188018558074372242) (lf 16845930564) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 2023639) (lf 972886377069330488) (lf 2023639) (lf 2023639))) (node (node (lf 783713206245908618) (lf 95662344003630) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 135252682358934) (lf 954858790057574446) (lf 135252682358934) (lf 135252682358934)) (node (lf 53332287332425) (lf 936856480001851419) (lf 53332287332425) (lf 53332287332425)) (lf 3408159)) (node (node (lf 7822122132367603810436) (lf 774704907478597648) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 140750441922748) (lf 7896125303430559924288) (lf 140750441922748) (lf 140750441922748)) (node (lf 843877) (lf 882780298319101960) (lf 843877) (lf 843877)) (lf 3277139))) (node (node (node (lf 2483101701) (lf 711647910458277904) (lf 2483101701) (lf 2483101701)) (node (lf 999886538786652302) (lf 1008900884732313624) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 114912724033677) (lf 9932333076) (lf 114912724033677) (lf 114912724033677)) (node (lf 1957999) (lf 130853024677926) (lf 1957999) (lf 1957999))) (node (node (lf 1155085) (lf 1008892084880957468) (lf 1155085) (lf 1155085)) (node (lf 26941189316623) (lf 954848888547246108) (lf 26941189316623) (lf 26941189316623)) (node (lf 134704470319301) (lf 747687708499165220) (lf 134704470319301) (lf 134704470319301)) (node (lf 25502253116) (lf 1153035867104346182) (lf 25502253116) (lf 25502253116))) (node (node (lf 10035389090457605750796) (lf 963869282075697204) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 2056381) (lf 117659287601224) (lf 2056381) (lf 2056381)) (node (lf 1008925627905638552) (lf 1130517868967493702) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3326251)) (node (node (lf 87421443301511) (lf 7895918111459421437968) (lf 87421443301511) (lf 87421443301511)) (node (lf 97926681079912863791333380) (lf 138001997414427) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892547) (lf 972852293282758664) (lf 1892547) (lf 1892547)) (lf 3490139))) (node (node (node (lf 13221666949) (lf 954870333050617872) (lf 13221666949) (lf 13221666949)) (node (lf 11611185285) (lf 7896071238244798824472) (lf 11611185285) (lf 11611185285)) (node (lf 7449665551) (lf 137998642249748) (lf 7449665551) (lf 7449665551)) (node (lf 140753462198480) (lf 118760409858116) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 95118293082253) (lf 1008893184392585246) (lf 95118293082253) (lf 95118293082253)) (node (lf 167130062790702) (lf 6641611579735509680158) (lf 167130062790702) (lf 167130062790702)) (node (lf 48934106587207) (lf 1130538757407031332) (lf 48934106587207) (lf 48934106587207)) (lf 3293443)) (node (node (lf 12013707411) (lf 112155286896707) (lf 12013707411) (lf 12013707411)) (node (lf 4094074909) (lf 7822284274044454305838) (lf 4094074909) (lf 4094074909)) (node (lf 1663131) (lf 1071971070926241872) (lf 1663131) (lf 1663131)) (lf 3522875)) (node (node (lf 31337759301653) (lf 8264925050528321617936) (lf 31337759301653) (lf 31337759301653)) (node (lf 117661100425350) (lf 936833943771676680) (lf 117661100425350) (lf 117661100425350)) (node (lf 6778560549) (lf 9529851918) (lf 6778560549) (lf 6778560549)) (lf 3178857))) (node (node (node (lf 13355786375) (lf 810731500307120152) (lf 13355786375) (lf 13355786375)) (node (lf 1368199) (lf 711654507863588892) (lf 1368199) (lf 1368199)) (node (lf 53331750363153) (lf 972862741730230294) (lf 53331750363153) (lf 53331750363153)) (node (lf 13724904574675183108148) (lf 17181573200) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 25840603766799) (lf 112161730093132) (lf 25840603766799) (lf 25840603766799)) (node (lf 64325255864341) (lf 7896071241543333707806) (lf 64325255864341) (lf 64325255864341)) (node (lf 135804116164759) (lf 108862053597232) (lf 135804116164759) (lf 135804116164759)) (lf 3457297)) (node (node (lf 99516071190675) (lf 1008922877850550356) (lf 99516071190675) (lf 99516071190675)) (node (lf 516127) (lf 7896071253637961613364) (lf 516127) (lf 516127)) (node (lf 23623114840) (lf 76974940848136) (lf 23623114840) (lf 23623114840)) (lf 3211591)) (node (node (lf 84122707067016) (lf 7822338300747308433424) (lf 84122707067016) (lf 84122707067016)) (node (lf 44535120437257) (lf 85221546852364) (lf 44535120437257) (lf 44535120437257)) (node (lf 6912794663) (lf 140747018665998) (lf 6912794663) (lf 6912794663)) (lf 3277173)))) (node (node (node (node (lf 1597573) (lf 3408255) (lf 1597573) (lf 1597573)) (node (lf 846763051944411276) (lf 711652308840333336) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 59928551710733) (lf 137998239203342) (lf 59928551710733) (lf 59928551710733)) (node (lf 1941613) (lf 891795194289520662) (lf 1941613) (lf 1941613))) (node (node (lf 10268778629) (lf 810733699330375708) (lf 10268778629) (lf 10268778629)) (node (lf 103915460010125) (lf 7084360458003596869660) (lf 103915460010125) (lf 103915460010125)) (node (lf 64327135158293) (lf 13959913552) (lf 64327135158293) (lf 64327135158293)) (node (lf 17248985305) (lf 7674737355146901635140) (lf 17248985305) (lf 17248985305))) (node (node (lf 9346855575561) (lf 963865983540813870) (lf 9346855575561) (lf 9346855575561)) (node (lf 35737953542169) (lf 98967589814324) (lf 35737953542169) (lf 35737953542169)) (node (lf 12691792317210438467608) (lf 107762542248004) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3522847)) (node (node (lf 7822230220957885309060) (lf 702640711539064848) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 565315) (lf 8265105220901695832128) (lf 565315) (lf 565315)) (node (lf 876611) (lf 7305793433487435923464) (lf 876611) (lf 876611)) (lf 3391829))) (node (node (node (lf 4630618117) (lf 783705503086960656) (lf 4630618117) (lf 4630618117)) (node (lf 303139) (lf 7527055291976643887128) (lf 303139) (lf 303139)) (node (lf 8117504253868195217548) (lf 1130493676355878932) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7449927727) (lf 13959299120) (lf 7449927727) (lf 7449927727))) (node (node (lf 42333143932933) (lf 107213927727134) (lf 42333143932933) (lf 42333143932933)) (node (lf 91277957943850287122137102) (lf 7896125283639350624284) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 119311307415701) (lf 882795697320525860) (lf 119311307415701) (lf 119311307415701)) (node (lf 25636552766) (lf 972891875701358672) (lf 25636552766) (lf 25636552766))) (node (node (lf 114908697059469) (lf 105557948653632) (lf 114908697059469) (lf 114908697059469)) (node (lf 2056383) (lf 1008918478260535372) (lf 2056383) (lf 2056383)) (node (lf 1810643) (lf 138001997692998) (lf 1810643) (lf 1810643)) (lf 3211569)) (node (node (lf 118207768879239) (lf 864785696119324688) (lf 118207768879239) (lf 118207768879239)) (node (lf 117111747289221) (lf 1130481580922486792) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990851) (lf 9395634188) (lf 1990851) (lf 1990851)) (lf 3408225))) (node (node (node (lf 1543577607) (lf 1008885487810928656) (lf 1543577607) (lf 1543577607)) (node (lf 99517413499013) (lf 963853888912949272) (lf 99517413499013) (lf 99517413499013)) (node (lf 1504262754050555918) (lf 10403102742) (lf 1504262754050555918) (lf 1504262754050555918)) (node (lf 7852679251) (lf 17181474884) (lf 7852679251) (lf 7852679251))) (node (node (lf 112710479093893) (lf 95669054890030) (lf 112710479093893) (lf 112710479093893)) (node (lf 1482931) (lf 7822203200455068467230) (lf 1482931) (lf 1482931)) (node (lf 65426781003847) (lf 891803996086911014) (lf 65426781003847) (lf 65426781003847)) (lf 3449251)) (node (node (lf 1220629) (lf 117653516124227) (lf 1220629) (lf 1220629)) (node (lf 12953559213) (lf 954858784151896110) (lf 12953559213) (lf 12953559213)) (node (lf 15101304989) (lf 1071975468972752984) (lf 15101304989) (lf 15101304989)) (lf 3440961)) (node (node (lf 48932092846103) (lf 7822230214356251344912) (lf 48932092846103) (lf 48932092846103)) (node (lf 44535120453701) (lf 1098963530357309448) (lf 44535120453701) (lf 44535120453701)) (node (lf 16443547845) (lf 114358739402766) (lf 16443547845) (lf 16443547845)) (lf 3342697))) (node (node (node (lf 11208417415) (lf 878307490654584856) (lf 11208417415) (lf 11208417415)) (node (lf 15503581351) (lf 8264852999531353325596) (lf 15503581351) (lf 15503581351)) (node (lf 15101206673) (lf 1130537656955863062) (lf 15101206673) (lf 15101206673)) (node (lf 16443547829) (lf 17181638744) (lf 16443547829) (lf 16443547829))) (node (node (lf 2080497671) (lf 117659287601187) (lf 2080497671) (lf 2080497671)) (node (lf 99517816152213) (lf 963857187447832606) (lf 99517816152213) (lf 99517816152213)) (node (lf 8191327264458147414166) (lf 16845176880) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3162391)) (node (node (lf 117110136283283) (lf 5756068777307456864272) (lf 117110136283283) (lf 117110136283283)) (node (lf 1564847) (lf 963869282075738164) (lf 1564847) (lf 1564847)) (node (lf 141302345490649) (lf 7969633025762309292040) (lf 141302345490649) (lf 141302345490649)) (lf 3408201)) (node (node (lf 118757524684936) (lf 8265096187314162008080) (lf 118757524684936) (lf 118757524684936)) (node (lf 57730333810761) (lf 891797947766325260) (lf 57730333810761) (lf 57730333810761)) (node (lf 16577781959) (lf 108861583835156) (lf 16577781959) (lf 16577781959)) (lf 3252619))))) (node (node (node (node (node (lf 155653) (lf 3187075) (lf 155653) (lf 155653)) (node (lf 1286299) (lf 6641530511643681980440) (lf 1286299) (lf 1286299)) (node (lf 1663051) (lf 1071941932861472780) (lf 1663051) (lf 1663051)) (node (lf 1621353597059760200) (lf 17181081620) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 40133852274697) (lf 963853888912908312) (lf 40133852274697) (lf 40133852274697)) (node (lf 11141415048) (lf 918828892453175324) (lf 11141415048) (lf 11141415048)) (node (lf 5839151123) (lf 16845684774) (lf 5839151123) (lf 5839151123)) (node (lf 7986896983) (lf 17181818990) (lf 7986896983) (lf 7986896983))) (node (node (lf 96216999387271) (lf 123158389948512) (lf 96216999387271) (lf 96216999387271)) (node (lf 1098981675319574676) (lf 7896161313535881281566) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1777753) (lf 108862053597240) (lf 1777753) (lf 1777753)) (lf 3375389)) (node (node (lf 117108257235077) (lf 7084234350616960499728) (lf 117108257235077) (lf 117108257235077)) (node (lf 1441187619047702584) (lf 8265096207105371308084) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 141302345441489) (lf 9127264264) (lf 141302345441489) (lf 141302345441489)) (lf 3457357))) (node (node (node (lf 1204363) (lf 107212047671312) (lf 1204363) (lf 1204363)) (node (lf 1302559) (lf 783720903363379224) (lf 1302559) (lf 1302559)) (node (lf 12249124497688531386436) (lf 972862741193359374) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 15906726061) (lf 107763145932836) (lf 15906726061) (lf 15906726061))) (node (node (lf 2885804043) (lf 107212853280796) (lf 2885804043) (lf 2885804043)) (node (lf 1062944631225090188) (lf 8264952078723155656732) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12544308436063486623812) (lf 15838961772) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 17181884632) (lf 936856481612562500) (lf 17181884632) (lf 17181884632))) (node (node (lf 44533509398543) (lf 864790088998453300) (lf 44533509398543) (lf 44533509398543)) (node (lf 516123) (lf 105564659580992) (lf 516123) (lf 516123)) (node (lf 15101272279) (lf 1098986071620747332) (lf 15101272279) (lf 15101272279)) (lf 3309861)) (node (node (lf 47830836371475) (lf 774706006990241808) (lf 47830836371475) (lf 47830836371475)) (node (lf 1630403) (lf 1008922871206674504) (lf 1630403) (lf 1630403)) (node (lf 1892581) (lf 7674737322161552801800) (lf 1892581) (lf 1892581)) (lf 3473751))) (node (node (node (lf 10000343173) (lf 864770297587589136) (lf 10000343173) (lf 10000343173)) (node (lf 1368227) (lf 810731500642664472) (lf 1368227) (lf 1368227)) (node (lf 5436432455) (lf 1130511268542185492) (lf 5436432455) (lf 5436432455)) (node (lf 17248936173) (lf 13153894456) (lf 17248936173) (lf 17248936173))) (node (node (lf 112709673787531) (lf 107212987498526) (lf 112709673787531) (lf 112709673787531)) (node (lf 855780147877691534) (lf 810742501530304542) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 9003002018649834406084) (lf 90170356203556) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 17248821441)) (node (node (lf 936828446616682632) (lf 954870336271843392) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 2056363) (lf 810743595270570030) (lf 2056363) (lf 2056363)) (node (lf 1827019) (lf 1130537660177088582) (lf 1827019) (lf 1827019)) (lf 3424565)) (node (node (lf 10671546503) (lf 1008900884195442704) (lf 10671546503) (lf 10671546503)) (node (lf 8412670172895966150788) (lf 738675560167014408) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047258181) (lf 9396092940) (lf 7047258181) (lf 7047258181)) (lf 3539297))) (node (node (node (lf 4764852231) (lf 711652306357305368) (lf 4764852231) (lf 4764852231)) (node (lf 1324083581831888902) (lf 7896161310237346398232) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 5436448785) (lf 85222217875478) (lf 5436448785) (lf 5436448785)) (node (lf 9224480056519836713138) (lf 134153707094086) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 7527046280383705464964) (lf 105564659515427) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16308920467) (lf 7527082316872943042590) (lf 16308920467) (lf 16308920467)) (node (lf 12617969311018801217558) (lf 137999850209318) (lf 12617969311018801217558) (lf 12617969311018801217558)) (lf 3211529)) (node (node (lf 46731190542357) (lf 963882476215304259) (lf 46731190542357) (lf 46731190542357)) (node (lf 864795044384964764) (lf 8265060175009817395246) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 15101321431) (lf 134150821412968) (lf 15101321431) (lf 15101321431)) (lf 3178821)) (node (node (lf 10330573011789929414664) (lf 7822284257551779889168) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 57729796874311) (lf 698139315498287116) (lf 57729796874311) (lf 57729796874311)) (node (lf 7449944167) (lf 7969876223440722624526) (lf 7449944167) (lf 7449944167)) (lf 3309933)))) (node (node (node (node (lf 286739) (lf 3416479) (lf 286739) (lf 286739)) (node (lf 1286173) (lf 7822122132363240767512) (lf 1286173) (lf 1286173)) (node (lf 15772262603) (lf 698139315632504846) (lf 15772262603) (lf 15772262603)) (node (lf 7449976939) (lf 1153035863748902932) (lf 7449976939) (lf 7449976939))) (node (node (lf 9740205143287027277830) (lf 711654507528044572) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 11745468587) (lf 6641611578635998052380) (lf 11745468587) (lf 11745468587)) (node (lf 14295916691) (lf 2056248) (lf 14295916691) (lf 14295916691)) (node (lf 2023667) (lf 1153035864956862502) (lf 2023667) (lf 2023667))) (node (node (lf 6420178585566483398790) (lf 864786790463569966) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 16577257623) (lf 864786797510000686) (lf 16577257623) (lf 16577257623)) (node (lf 53332287348809) (lf 891820483057057819) (lf 53332287348809) (lf 53332287348809)) (lf 3490077)) (node (node (lf 117110136348821) (lf 7895891089861657165840) (lf 117110136348821) (lf 117110136348821)) (node (lf 12953567420) (lf 963875879145504832) (lf 12953567420) (lf 12953567420)) (node (lf 1153045214564942032) (lf 9127657480) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3457359))) (node (node (node (lf 1089541) (lf 878285499884830736) (lf 1089541) (lf 1089541)) (node (lf 10551816850382935736334) (lf 918828892184739864) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 114912724082829) (lf 1130534357884059662) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906480301) (lf 107763280150566) (lf 15906480301) (lf 15906480301))) (node (node (lf 11476787339) (lf 954870333855924252) (lf 11476787339) (lf 11476787339)) (node (lf 1433647) (lf 7896071240443822080028) (lf 1433647) (lf 1433647)) (node (lf 12544308436063486509076) (lf 2097179) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 25502318700) (lf 140750642544708) (lf 25502318700) (lf 25502318700))) (node (node (lf 10035244958226898321416) (lf 918833285130780707) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 1548467) (lf 1008911881190768704) (lf 1548467) (lf 1548467)) (node (lf 123709622493337) (lf 140750642249755) (lf 123709622493337) (lf 123709622493337)) (lf 3309863)) (node (node (lf 87421443301523) (lf 711647910793822224) (lf 87421443301523) (lf 87421443301523)) (node (lf 46734412161093) (lf 8265105231896812109908) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876131) (lf 7969930263337716285448) (lf 1876131) (lf 1876131)) (lf 3391835))) (node (node (node (lf 11074117765) (lf 107212047974416) (lf 11074117765) (lf 11074117765)) (node (lf 1315106069256880132) (lf 864774696171208728) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 7449747471) (lf 972862741596012564) (lf 7449747471) (lf 7449747471)) (node (lf 140753462198480) (lf 852024) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 86321394720901) (lf 954870333990141982) (lf 86321394720901) (lf 86321394720901)) (node (lf 1071961176664227982) (lf 954857689606422558) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 9003002017000365523092) (lf 1098968479434702884) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3195139)) (node (node (lf 1543675923) (lf 1008911880586788928) (lf 1543675923) (lf 1543675923)) (node (lf 4362575925) (lf 8264952088618760306734) (lf 4362575925) (lf 4362575925)) (node (lf 2056403) (lf 972891879123910736) (lf 2056403) (lf 2056403)) (lf 3359035)) (node (node (lf 7895918115861830975622) (lf 7527055287578597376016) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 5839052807) (lf 1130511267736879112) (lf 5839052807) (lf 5839052807)) (node (lf 7315693605) (lf 1153040261258608652) (lf 7315693605) (lf 7315693605)) (lf 3260771))) (node (node (node (lf 9597689991) (lf 783709901133471768) (lf 9597689991) (lf 9597689991)) (node (lf 1433767) (lf 6420178592157042720796) (lf 1433767) (lf 1433767)) (node (lf 53331750395977) (lf 891795194289283094) (lf 53331750395977) (lf 53331750395977)) (node (lf 7852564565) (lf 13959495760) (lf 7852564565) (lf 7852564565))) (node (node (lf 1171471) (lf 11543314499) (lf 1171471) (lf 1171471)) (node (lf 64324987412501) (lf 864777994706092062) (lf 64324987412501) (lf 64324987412501)) (node (lf 135804250415303) (lf 1107976778201088038) (lf 135804250415303) (lf 135804250415303)) (lf 3195149)) (node (node (lf 46732801187861) (lf 963886874261880899) (lf 46732801187861) (lf 46732801187861)) (node (lf 532543) (lf 864790089333997620) (lf 532543) (lf 532543)) (node (lf 1843297) (lf 1130537662861443182) (lf 1843297) (lf 1843297)) (lf 3293509)) (node (node (lf 119307280507029) (lf 954842291477479440) (lf 119307280507029) (lf 119307280507029)) (node (lf 57729259986953) (lf 738675560435449868) (lf 57729259986953) (lf 57729259986953)) (node (lf 7986864231) (lf 891790798524825614) (lf 7986864231) (lf 7986864231)) (lf 3178869)))) (node (node (node (node (lf 1138821) (lf 3539325) (lf 1138821) (lf 1138821)) (node (lf 1279055281468424204) (lf 6420178589958019465240) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 1679437) (lf 738675560569667598) (lf 1679437) (lf 1679437)) (node (lf 16040943819) (lf 114359276273686) (lf 16040943819) (lf 16040943819))) (node (node (lf 10268778631) (lf 783712101566103580) (lf 10268778631) (lf 10268778631)) (node (lf 15772016811) (lf 7822203199355556839452) (lf 15772016811) (lf 15772016811)) (node (lf 1744981) (lf 13288128539) (lf 1744981) (lf 1744981)) (node (lf 17249001717) (lf 108858631045176) (lf 17249001717) (lf 17249001717))) (node (node (lf 783713206245908614) (lf 107214061240366) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 135251876954262) (lf 963865989312331822) (lf 135251876954262) (lf 135251876954262)) (node (lf 53332287332377) (lf 936856485035114564) (lf 53332287332377) (lf 53332287332377)) (lf 3440927)) (node (node (lf 7822230220957885309074) (lf 6420169578360718196752) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 17181450430) (lf 8265060184905422045248) (lf 17181450430) (lf 17181450430)) (node (lf 827459) (lf 891787497708060680) (lf 827459) (lf 827459)) (lf 3293523))) (node (node (node (lf 4630585349) (lf 878288798419763216) (lf 4630585349) (lf 4630585349)) (node (lf 999903581552459926) (lf 6641611576436974796824) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 130306155323533) (lf 10403086356) (lf 130306155323533) (lf 130306155323533)) (node (lf 909419) (lf 458800) (lf 909419) (lf 909419))) (node (node (lf 15944059559947) (lf 1008913529384468508) (lf 15944059559947) (lf 15944059559947)) (node (lf 61026184060967) (lf 963856087936204828) (lf 61026184060967) (lf 61026184060967)) (node (lf 117112149942421) (lf 90170355744804) (lf 117112149942421) (lf 117112149942421)) (node (lf 208914994790460) (lf 972886378143219782) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 10035389090457605750792) (lf 1008905279020367907) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 1564851) (lf 123156845822024) (lf 1564851) (lf 1564851)) (node (lf 680011) (lf 972886381565771846) (lf 680011) (lf 680011)) (lf 3457327)) (node (node (lf 10671562903) (lf 8264852992934283558928) (lf 10671562903) (lf 10671562903)) (node (lf 97926681115941660810297348) (lf 138005084799003) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892515) (lf 1153040260990173192) (lf 1892515) (lf 1892515)) (lf 3539291))) (node (node (node (lf 13221798021) (lf 963849490866135056) (lf 13221798021) (lf 13221798021)) (node (lf 15369347237) (lf 8265006119719660945432) (lf 15369347237) (lf 15369347237)) (node (lf 1504262754050588742) (lf 1130533258775068692) (lf 1504262754050588742) (lf 1504262754050588742)) (node (lf 17181819088) (lf 13154189380) (lf 17181819088) (lf 17181819088))) (node (node (lf 112710479126669) (lf 1008913529518686238) (lf 112710479126669) (lf 112710479126669)) (node (lf 167129056133136) (lf 7084333437505344225310) (lf 167129056133136) (lf 167129056133136)) (node (lf 65426915254343) (lf 91269867372582) (lf 65426915254343) (lf 65426915254343)) (lf 3326211)) (node (node (lf 14161191059) (lf 112163272884296) (lf 14161191059) (lf 14161191059)) (node (lf 499765) (lf 7896071250339426730030) (lf 499765) (lf 499765)) (node (lf 9224371956932425629850) (lf 1130537660848177232) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3350935)) (node (node (lf 48929945346069) (lf 7084360451406527102992) (lf 48929945346069) (lf 48929945346069)) (node (lf 126457193447558) (lf 972862740790706184) (lf 126457193447558) (lf 126457193447558)) (node (lf 16443613413) (lf 9529917454) (lf 16443613413) (lf 16443613413)) (lf 3211625))) (node (node (node (lf 10134610055) (lf 878300893584719896) (lf 10134610055) (lf 10134610055)) (node (lf 1892519) (lf 7526983236581629083676) (lf 1892519) (lf 1892519)) (node (lf 15101206733) (lf 85222218334230) (lf 15101206733) (lf 15101206733)) (node (lf 16443662549) (lf 14496366680) (lf 16443662549) (lf 16443662549))) (node (node (lf 2080514063) (lf 112161729380419) (lf 2080514063) (lf 2080514063)) (node (lf 64324987297813) (lf 8265006123018195828766) (lf 64324987297813) (lf 64324987297813)) (node (lf 135804653068487) (lf 114359611818032) (lf 135804653068487) (lf 135804653068487)) (lf 3490065)) (node (node (lf 117108257235091) (lf 1008923970718318627) (lf 117108257235091) (lf 117108257235091)) (node (lf 1581247) (lf 8265006135112823734324) (lf 1581247) (lf 1581247)) (node (lf 23623114832) (lf 78074452492296) (lf 23623114832) (lf 23623114832)) (lf 3293511)) (node (node (lf 972861642219094152) (lf 7896125277042280857616) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 57730333745221) (lf 137998104985612) (lf 57730333745221) (lf 57730333745221)) (node (lf 16577847527) (lf 82473304375316) (lf 16577847527) (lf 16577847527)) (lf 3162487)))) (node (node (node (node (lf 1138823) (lf 3441023) (lf 1138823) (lf 1138823)) (node (lf 990878240020267148) (lf 7526983234382605828120) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 59928820162629) (lf 882790748645785614) (lf 59928820162629) (lf 59928820162629)) (node (lf 7315742797) (lf 936831191234314262) (lf 7315742797) (lf 7315742797))) (node (node (lf 10268844169) (lf 878300893853155356) (lf 10268844169) (lf 10268844169)) (node (lf 130304812884133) (lf 810733699665920028) (lf 130304812884133) (lf 130304812884133)) (node (lf 64327403610181) (lf 16846028880) (lf 64327403610181) (lf 64327403610181)) (node (lf 140753999134936) (lf 7969885260326791331908) (lf 140753999134936) (lf 140753999134936))) (node (node (lf 26939175854093) (lf 1008901980485435427) (lf 26939175854093) (lf 26939175854093)) (node (lf 171527639564312) (lf 918833291573428276) (lf 171527639564312) (lf 171527639564312)) (node (lf 12691792317210304249880) (lf 1062957274601717828) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 3178789)) (node (node (lf 1237015) (lf 7526974222785304559632) (lf 1237015) (lf 1237015)) (node (lf 581699) (lf 954875276826345544) (lf 581699) (lf 581699)) (node (lf 942147) (lf 7674728314962298044424) (lf 942147) (lf 942147)) (lf 3424597))) (node (node (node (lf 2483200005) (lf 783705504496336912) (lf 2483200005) (lf 2483200005)) (node (lf 319523) (lf 7822203197156533583896) (lf 319523) (lf 319523)) (node (lf 8707800064226900869260) (lf 747682760227078164) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 909359) (lf 14496235568) (lf 909359) (lf 909359))) (node (node (lf 9887580933094851559428) (lf 810734798842003486) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 91277957943849737030778894) (lf 8265060165114212745244) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 134704738771093) (lf 891802896575283236) (lf 134704738771093) (lf 134704738771093)) (node (lf 25636487230) (lf 1153040265822011472) (lf 25636487230) (lf 25636487230))) (node (node (lf 114908697059465) (lf 107215269199936) (lf 114908697059465) (lf 114908697059465)) (node (lf 1466539) (lf 963886880033259604) (lf 1466539) (lf 1466539)) (node (lf 1810635) (lf 1062958374113345606) (lf 1810635) (lf 1810635)) (lf 3244337)) (node (node (lf 14429659287) (lf 94567664254992) (lf 14429659287) (lf 14429659287)) (node (lf 1026937276964839618) (lf 698139315229851656) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 8929278100447367282850) (lf 107761535320076) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3440993))) (node (node (node (lf 2617319431) (lf 1008885487811190800) (lf 2617319431) (lf 2617319431)) (node (lf 125906229502117) (lf 1008889885857742872) (lf 125906229502117) (lf 125906229502117)) (node (lf 1504262753647902734) (lf 16845553686) (lf 1504262753647902734) (lf 1504262753647902734)) (node (lf 7986896979) (lf 114362497499206) (lf 7986896979) (lf 7986896979))) (node (node (lf 112711552835717) (lf 107214062059566) (lf 112711552835717) (lf 112711552835717)) (node (lf 12148170899) (lf 7895990176750040891422) (lf 12148170899) (lf 12148170899)) (node (lf 47834326425623) (lf 1130512369261789222) (lf 47834326425623) (lf 47834326425623)) (lf 3482023)) (node (node (lf 15944596496403) (lf 117660831105096) (lf 15944596496403) (lf 15944596496403)) (node (lf 12953559197) (lf 963865983540854830) (lf 12953559197) (lf 12953559197)) (node (lf 14832804045) (lf 1130537661385048152) (lf 14832804045) (lf 14832804045)) (lf 3473729)) (node (node (lf 31337759285257) (lf 7896017190651223769104) (lf 31337759285257) (lf 31337759285257)) (node (lf 48933166964805) (lf 1130537656016338952) (lf 48933166964805) (lf 48933166964805)) (node (lf 16443547813) (lf 118756785979406) (lf 16443547813) (lf 16443547813)) (lf 3178861))) (node (node (node (lf 13355901063) (lf 83567716098072) (lf 13355901063) (lf 13355901063)) (node (lf 11208532105) (lf 783720903631814684) (lf 11208532105) (lf 11208532105)) (node (lf 123159329734800) (lf 11006148635) (lf 123159329734800) (lf 123159329734800)) (node (lf 16443416757) (lf 15838576744) (lf 16443416757) (lf 16443416757))) (node (node (lf 3154370575) (lf 117659287601219) (lf 3154370575) (lf 3154370575)) (node (lf 103915996881045) (lf 1008893184392626206) (lf 103915996881045) (lf 103915996881045)) (node (lf 9076798002144061571222) (lf 129752774836272) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3211543)) (node (node (lf 86321931657349) (lf 5829855753602429288464) (lf 86321931657349) (lf 86321931657349)) (node (lf 1564831) (lf 1008905279020531764) (lf 1564831) (lf 1564831)) (node (lf 141302345490641) (lf 639585920856735752) (lf 141302345490641) (lf 141302345490641)) (lf 3457353)) (node (node (lf 118757524668552) (lf 8265105194513416765456) (lf 118757524668552) (lf 118757524668552)) (node (lf 48933703852041) (lf 936833944040112140) (lf 48933703852041) (lf 48933703852041)) (node (lf 16577781927) (lf 114359142055956) (lf 16577781927) (lf 16577781927)) (lf 3277175))))) (node (node (node (node (node (lf 548869) (lf 3219847) (lf 548869) (lf 548869)) (node (lf 1302683) (lf 7084252369413516525592) (lf 1302683) (lf 1302683)) (node (lf 630859) (lf 1098963530625744908) (lf 630859) (lf 630859)) (node (lf 1621353597059760200) (lf 7969732111551181389844) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 9739988966106397196292) (lf 963877532842246168) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1360008) (lf 954857689472204828) (lf 1360008) (lf 1360008)) (node (lf 102158438002440724053245970) (lf 1269808) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7986798679) (lf 17181868148) (lf 7986798679) (lf 7986798679))) (node (node (lf 96217938927759) (lf 810743593928343587) (lf 96217938927759) (lf 96217938927759)) (node (lf 1098977826827436180) (lf 8265096195010743402526) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 53332287348821) (lf 138001997414456) (lf 53332287348821) (lf 53332287348821)) (lf 3391773)) (node (node (lf 117110136316053) (lf 684626313029550096) (lf 117110136316053) (lf 117110136316053)) (node (lf 1441187619047702576) (lf 8265105214304626065460) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 9445746397716005191888) (lf 107761266884616) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3490125))) (node (node (node (lf 1597579) (lf 107214061027363) (lf 1597579) (lf 1597579)) (node (lf 1288046537603203086) (lf 810742501127651352) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 12248998395249496195084) (lf 85221681463310) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 130307900154029) (lf 108862657576996) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 5033287691) (lf 918820090991370268) (lf 5033287691) (lf 5033287691)) (node (lf 1062952877763674252) (lf 864776895194464284) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 12544182333624451366932) (lf 15973179502) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 17181868248) (lf 1153035866970128452) (lf 17181868248) (lf 17181868248))) (node (node (lf 26939175837705) (lf 878307492533633076) (lf 26939175837705) (lf 26939175837705)) (node (lf 352283) (lf 918839888643194944) (lf 352283) (lf 352283)) (node (lf 123709622509721) (lf 1130537660042870852) (lf 123709622509721) (lf 123709622509721)) (lf 3326245)) (node (node (lf 47830836371463) (lf 6420178585559972954128) (lf 47830836371463) (lf 47830836371463)) (node (lf 1663171) (lf 1008923970718318664) (lf 1663171) (lf 1663171)) (node (lf 1925349) (lf 7969885227341442498568) (lf 1925349) (lf 1925349)) (lf 3211609))) (node (node (node (lf 11074084997) (lf 864770297789153296) (lf 11074084997) (lf 11074084997)) (node (lf 1400995) (lf 7527082313574408159256) (lf 1400995) (lf 1400995)) (node (lf 7449747531) (lf 891797948303196180) (lf 7449747531) (lf 7449747531)) (node (lf 16040960209) (lf 13288128568) (lf 16040960209) (lf 16040960209))) (node (node (lf 95118293049483) (lf 918821190502998046) (lf 95118293049483) (lf 95118293049483)) (node (lf 1071961176664260774) (lf 864785697058848798) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8117540287063797563540) (lf 1062939682415673380) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 17248821441)) (node (node (lf 114358941237388) (lf 963875879145439267) (lf 114358941237388) (lf 114358941237388)) (node (lf 2056347) (lf 7527082325669036064814) (lf 2056347) (lf 2056347)) (node (lf 2056415) (lf 1130538759688732742) (lf 2056415) (lf 2056415)) (lf 3178809)) (node (node (lf 118208171532423) (lf 6641611572038928285712) (lf 118208171532423) (lf 118208171532423)) (node (lf 1630279) (lf 747682759421771784) (lf 1630279) (lf 1630279)) (node (lf 7047258149) (lf 17181016076) (lf 7047258149) (lf 7047258149)) (lf 3162467))) (node (node (node (lf 2617434119) (lf 711652308504789016) (lf 2617434119) (lf 2617434119)) (node (lf 1324114368627269666) (lf 8265096191712208519192) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 6510223433) (lf 137998776074262) (lf 6510223433) (lf 6510223433)) (node (lf 2007157) (lf 135253218738246) (lf 2007157) (lf 2007157))) (node (node (lf 7527046286980976582794) (lf 105564659540032) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1482805) (lf 7822230222052832739358) (lf 1482805) (lf 1482805)) (node (lf 12618104419557713788950) (lf 1062940781927301158) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 3293449)) (node (node (lf 46732801155093) (lf 1008918477656555596) (lf 46732801155093) (lf 46732801155093)) (node (lf 1564735) (lf 7896161322331974303790) (lf 1564735) (lf 1564735)) (node (lf 15101321375) (lf 135250333057128) (lf 15101321375) (lf 15101321375)) (lf 3195205)) (node (node (lf 10330573028832560988168) (lf 7896071233846752313360) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 44535120453641) (lf 698140415009931276) (lf 44535120453641) (lf 44535120453641)) (node (lf 7986815079) (lf 882783599270068238) (lf 7986815079) (lf 7986815079)) (lf 3342701)))) (node (node (node (node (lf 548883) (lf 3441021) (lf 548883) (lf 548883)) (node (lf 10478020865789331144716) (lf 7895909108658213191704) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 13758980235) (lf 698140415144149006) (lf 13758980235) (lf 13758980235)) (node (lf 7315742795) (lf 10066788374) (lf 7315742795) (lf 7315742795))) (node (node (lf 9740205143287027277828) (lf 878288799225069596) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 11611234443) (lf 7084333436405832597532) (lf 11611234443) (lf 11611234443)) (node (lf 16309215443) (lf 13153894427) (lf 16309215443) (lf 16309215443)) (node (lf 16577781975) (lf 114356189265968) (lf 16577781975) (lf 16577781975))) (node (node (lf 711647915559436422) (lf 878307492130979886) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 104465551376534) (lf 95669054930990) (lf 104465551376534) (lf 104465551376534)) (node (lf 53332287348761) (lf 891820488761327684) (lf 53332287348761) (lf 53332287348761)) (lf 3522845)) (node (node (lf 117110136283269) (lf 8264825971336519286800) (lf 117110136283269) (lf 117110136283269)) (node (lf 140750441922748) (lf 1008911876090298432) (lf 140750441922748) (lf 140750441922748)) (node (lf 1153045214564909264) (lf 134149546344456) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3539279))) (node (node (node (lf 872488965) (lf 702640711203520528) (lf 872488965) (lf 872488965)) (node (lf 105014031999119) (lf 954857689203769368) (lf 105014031999119) (lf 105014031999119)) (node (lf 121510062301381) (lf 1107970730014720014) (lf 121510062301381) (lf 121510062301381)) (node (lf 130307497500845) (lf 108862791794726) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 13624270987) (lf 963856087936163868) (lf 13624270987) (lf 13624270987)) (node (lf 26941189349391) (lf 8265006121918684200988) (lf 26941189349391) (lf 26941189349391)) (node (lf 119311307530437) (lf 2097307) (lf 119311307530437) (lf 119311307530437)) (node (lf 208914994790460) (lf 7969930297422576746566) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 10035389073414974177288) (lf 954862082686615587) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 1548459) (lf 112161729380424) (lf 1548459) (lf 1548459)) (node (lf 14564368537) (lf 140750642962500) (lf 14564368537) (lf 14564368537)) (lf 3326247)) (node (node (lf 10268893331) (lf 7526983229984559317008) (lf 10268893331) (lf 10268893331)) (node (lf 55531042086981) (lf 137998641618964) (lf 55531042086981) (lf 55531042086981)) (node (lf 1925351) (lf 936823496263729160) (lf 1925351) (lf 1925351)) (lf 3440987))) (node (node (node (lf 13221601413) (lf 918813493921603600) (lf 13221601413) (lf 13221601413)) (node (lf 10773348927598900822020) (lf 7527136356769936703512) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 7449698375) (lf 1130522263658627092) (lf 7449698375) (lf 7449698375)) (node (lf 17181819116) (lf 108864805060676) (lf 17181819116) (lf 17181819116))) (node (node (lf 95117487743109) (lf 963857187447791646) (lf 95117487743109) (lf 95117487743109)) (node (lf 8781505959233624260750) (lf 963864888861179934) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 9003002018649834291348) (lf 1130537657895387172) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3219847)) (node (node (lf 5570224147) (lf 1008911876090257472) (lf 5570224147) (lf 5570224147)) (node (lf 4362575901) (lf 864786790799114286) (lf 4362575901) (lf 4362575901)) (node (lf 1728667) (lf 114359612014672) (lf 1728667) (lf 1728667)) (lf 3391803)) (node (node (lf 1253401) (lf 7822203192758487072784) (lf 1253401) (lf 1253401)) (node (lf 98531217821732469624815622) (lf 891797947497889800) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7852564549) (lf 81373390077966) (lf 7852564549) (lf 7852564549)) (lf 3309923))) (node (node (node (lf 10134560903) (lf 783709902542848024) (lf 10134560903) (lf 10134560903)) (node (lf 11745419399) (lf 6641539521041959993372) (lf 11745419399) (lf 11745419399)) (node (lf 44535388905489) (lf 891797948437413910) (lf 44535388905489) (lf 44535388905489)) (node (lf 7852564533) (lf 129756331606096) (lf 7852564533) (lf 7852564533))) (node (node (lf 17043571204107) (lf 13087637576) (lf 17043571204107) (lf 17043571204107)) (node (lf 31339638464533) (lf 7527136360068471586846) (lf 31339638464533) (lf 31339638464533)) (node (lf 119311441649815) (lf 16844783664) (lf 119311441649815) (lf 119311441649815)) (lf 3244301)) (node (node (lf 83418980840614172431630340) (lf 963886881576763476) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 4228243487) (lf 7527136372163099492404) (lf 4228243487) (lf 4228243487)) (node (lf 193520556769360) (lf 1108016360619688046) (lf 193520556769360) (lf 193520556769360)) (lf 3342661)) (node (node (lf 119307280507017) (lf 963849490866438160) (lf 119307280507017) (lf 119307280507017)) (node (lf 48933703852101) (lf 747682759690207244) (lf 48933703852101) (lf 48933703852101)) (node (lf 7449927719) (lf 972855591817641998) (lf 7449927719) (lf 7449927719)) (lf 3195253)))) (node (node (node (node (lf 1204357) (lf 3359103) (lf 1204357) (lf 1204357)) (node (lf 103914386137229) (lf 6641539518842936737816) (lf 103914386137229) (lf 103914386137229)) (node (lf 59928551710789) (lf 747682759824424974) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040943787) (lf 118757322850326) (lf 16040943787) (lf 16040943787))) (node (node (lf 84122371432581) (lf 878297595318222876) (lf 84122371432581) (lf 84122371432581)) (node (lf 8633859947400709554314) (lf 7895990175650529263644) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 64327403610195) (lf 13288824902) (lf 64327403610195) (lf 64327403610195)) (node (lf 16577896665) (lf 140750776483896) (lf 16577896665) (lf 16577896665))) (node (node (lf 783713206178758790) (lf 918829986595848227) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 135252682260630) (lf 1008901985586118702) (lf 135252682260630) (lf 135252682260630)) (node (lf 48933972287513) (lf 972885282054144068) (lf 48933972287513) (lf 48933972287513)) (lf 3473695)) (node (node (lf 7822230218758660702340) (lf 6641530507245635469328) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 17181450428) (lf 7896161332227578953792) (lf 17181450428) (lf 17181450428)) (node (lf 876647) (lf 74773770403848) (lf 876647) (lf 876647)) (lf 3342675))) (node (node (node (lf 1409392645) (lf 94567664214032) (lf 1409392645) (lf 1409392645)) (node (lf 999903581552459918) (lf 7084333434206809341976) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 130305886822541) (lf 16845537300) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449960495) (lf 13153894448) (lf 7449960495) (lf 7449960495))) (node (node (lf 42333143932939) (lf 94568940027934) (lf 42333143932939) (lf 42333143932939)) (node (lf 61026184060943) (lf 1008892084880998428) (lf 61026184060943) (lf 61026184060943)) (node (lf 121510599237781) (lf 90170355810340) (lf 121510599237781) (lf 121510599237781)) (node (lf 25636552814) (lf 1153040265150922822) (lf 25636552814) (lf 25636552814))) (node (node (lf 10035389090457605734408) (lf 1008905279020490804) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 1564843) (lf 954875282731991116) (lf 1564843) (lf 1564843)) (node (lf 190221015138330) (lf 1130522267014070342) (lf 190221015138330) (lf 190221015138330)) (lf 3506479)) (node (node (lf 118208171548823) (lf 783720902826508304) (lf 118208171548823) (lf 118208171548823)) (node (lf 97926681115943859833552900) (lf 698134917183275016) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990891) (lf 140746616012808) (lf 1990891) (lf 1990891)) (lf 3318163))) (node (node (node (lf 1105927) (lf 963849490866397200) (lf 1105927) (lf 1105927)) (node (lf 12148056197) (lf 918817891968155672) (lf 12148056197) (lf 12148056197)) (node (lf 1504246260973486094) (lf 1130537656821645332) (lf 1504246260973486094) (lf 1504246260973486094)) (node (lf 17181802704) (lf 130855037943876) (lf 17181802704) (lf 17181802704))) (node (node (lf 112711552868493) (lf 95669054717987) (lf 112711552868493) (lf 112711552868493)) (node (lf 1369129474381430800) (lf 783713201413275678) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 48934106488855) (lf 882796796832153638) (lf 48934106488855) (lf 48934106488855)) (lf 3350935)) (node (node (lf 14161207443) (lf 116553870278723) (lf 14161207443) (lf 14161207443)) (node (lf 499741) (lf 8265006131814288850990) (lf 499741) (lf 499741)) (node (lf 15101305045) (lf 140751448268880) (lf 15101305045) (lf 15101305045)) (lf 3375425)) (node (node (lf 31337759301641) (lf 810727102596153360) (lf 31337759301641) (lf 31337759301641)) (node (lf 1035945575395639430) (lf 1130522262853320712) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15906676933) (lf 107761669537806) (lf 15906676933) (lf 15906676933)) (lf 3228009))) (node (node (node (lf 11208351879) (lf 864774695634100248) (lf 11208351879) (lf 11208351879)) (node (lf 15503515783) (lf 7822131141761518780444) (lf 15503515783) (lf 15503515783)) (node (lf 123709085556881) (lf 137998776467478) (lf 123709085556881) (lf 123709085556881)) (node (lf 16443662517) (lf 129756868477016) (lf 16443662517) (lf 16443662517))) (node (node (lf 3154255887) (lf 112163273670732) (lf 3154255887) (lf 3154255887)) (node (lf 93091568025198314593337364) (lf 918821190503039006) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 135804116066455) (lf 118757658394672) (lf 135804116066455) (lf 135804116066455)) (lf 3522833)) (node (node (lf 99516339626131) (lf 1008923970718318659) (lf 99516339626131) (lf 99516339626131)) (node (lf 12953575599) (lf 918833285130944564) (lf 12953575599) (lf 12953575599)) (node (lf 193520556769360) (lf 7231763262812585050120) (lf 193520556769360) (lf 193520556769360)) (lf 3342663)) (node (node (lf 118757524684948) (lf 8265060158517142978576) (lf 118757524684948) (lf 118757524684948)) (node (lf 48933166948361) (lf 882790748511567884) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040911047) (lf 9932570644) (lf 16040911047) (lf 16040911047)) (lf 3211639)))) (node (node (node (node (lf 1204359) (lf 3473791) (lf 1204359) (lf 1204359)) (node (lf 990895282651873428) (lf 7822131139562495524888) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 44535388872717) (lf 891790796242771982) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315693645) (lf 972859988790149142) (lf 7315693645) (lf 7315693645))) (node (node (lf 684626317392527492) (lf 864776894858919964) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 130303739076749) (lf 7527082315773431414812) (lf 130303739076749) (lf 130303739076749)) (node (lf 48933972254741) (lf 14496235547) (lf 48933972254741) (lf 48933972254741)) (node (lf 17181884660) (lf 891820485338775620) (lf 17181884660) (lf 17181884660))) (node (node (lf 44531361898509) (lf 1008901980485607470) (lf 44531361898509) (lf 44531361898509)) (node (lf 516157) (lf 954862088592457780) (lf 516157) (lf 516157)) (node (lf 123709622509781) (lf 1130533261996294212) (lf 123709622509781) (lf 123709622509781)) (lf 3195173)) (node (node (lf 17044108140563) (lf 7822122127965194256400) (lf 17044108140563) (lf 17044108140563)) (node (lf 614467) (lf 963882476215304264) (lf 614467) (lf 614467)) (node (lf 942115) (lf 7969876220142187741192) (lf 942115) (lf 942115)) (lf 3359063))) (node (node (node (lf 4630683653) (lf 810727101253836816) (lf 4630683653) (lf 4630683653)) (node (lf 352291) (lf 7895990173451506008088) (lf 352291) (lf 352291)) (node (lf 8707854109071898132620) (lf 85222083723284) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040943791) (lf 852016) (lf 16040943791) (lf 16040943791))) (node (node (lf 9887797105876965343236) (lf 864777994370547742) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 96218744414351) (lf 8265096193911231774748) (lf 96218744414351) (lf 96218744414351)) (node (lf 134705007206597) (lf 1130512369127571492) (lf 134705007206597) (lf 134705007206597)) (node (lf 210014640652350) (lf 140751447851088) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 114908697043081) (lf 918839882200670272) (lf 114908697043081) (lf 114908697043081)) (node (lf 1466523) (lf 1008922876307046484) (lf 1466523) (lf 1466523)) (node (lf 2056413) (lf 1130533262130511942) (lf 2056413) (lf 2056413)) (lf 3309873)) (node (node (lf 10671546515) (lf 918828891647868944) (lf 10671546515) (lf 10671546515)) (node (lf 954875284410613892) (lf 698140414741495816) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1876069) (lf 108861046964236) (lf 1876069) (lf 1876069)) (lf 3473761))) (node (node (node (lf 4764803079) (lf 1008913528579162128) (lf 4764803079) (lf 4764803079)) (node (lf 125906229436549) (lf 7822338305145354944536) (lf 125906229436549) (lf 125906229436549)) (node (lf 1712209) (lf 738675561106538518) (lf 1712209) (lf 1712209)) (node (lf 16577896691) (lf 118760544075846) (lf 16577896691) (lf 16577896691))) (node (node (lf 112711552966797) (lf 98967590559796) (lf 112711552966797) (lf 112711552966797)) (node (lf 16308936883) (lf 8264925058224903012382) (lf 16308936883) (lf 16308936883)) (node (lf 65426781003799) (lf 936839992360697894) (lf 65426781003799) (lf 65426781003799)) (lf 3514795)) (node (node (lf 29139004465171) (lf 123151745351747) (lf 29139004465171) (lf 29139004465171)) (node (lf 12685058221) (lf 1008901980485648430) (lf 12685058221) (lf 12685058221)) (node (lf 14832803997) (lf 129752774836328) (lf 14832803997) (lf 14832803997)) (lf 3506497)) (node (node (lf 48929945329673) (lf 8264952072126085890064) (lf 48929945329673) (lf 48929945329673)) (node (lf 57729259987013) (lf 1107970729612066824) (lf 57729259987013) (lf 57729259987013)) (node (lf 15369543845) (lf 9530310670) (lf 15369543845) (lf 15369543845)) (lf 3195245))) (node (node (node (lf 13356032135) (lf 107212584845336) (lf 13356032135) (lf 13356032135)) (node (lf 11141415048) (lf 810742501396086812) (lf 11141415048) (lf 11141415048)) (node (lf 1728595) (lf 11007123492) (lf 1728595) (lf 1728595)) (node (lf 134705544077493) (lf 15972810856) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 87420906365067) (lf 123156845821987) (lf 87420906365067) (lf 87420906365067)) (node (lf 134702322458773) (lf 7822338308443889827870) (lf 134702322458773) (lf 134702322458773)) (node (lf 9076770979996205891734) (lf 130852286480432) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3277079)) (node (node (lf 99516339658901) (lf 774702708455309328) (lf 99516339658901) (lf 99516339658901)) (node (lf 12819226783) (lf 7822338320538517733428) (lf 12819226783) (lf 12819226783)) (node (lf 123709890961617) (lf 81372987424776) (lf 123709890961617) (lf 123709890961617)) (lf 3375437)) (node (node (lf 1269787) (lf 5829873772398985314328) (lf 1269787) (lf 1269787)) (node (lf 57729796874249) (lf 972862741059141644) (lf 57729796874249) (lf 57729796874249)) (node (lf 15503777959) (lf 118757188632596) (lf 15503777959) (lf 15503777959)) (lf 3309943))))) (node (node (node (node (node (lf 548871) (lf 3375485) (lf 548871) (lf 548871)) (node (lf 1269907) (lf 702645109585575960) (lf 1269907) (lf 1269907)) (node (lf 876619) (lf 1130537656284774412) (lf 876619) (lf 876619)) (node (lf 197919140266056) (lf 738671709728833556) (lf 197919140266056) (lf 197919140266056))) (node (node (lf 9740205138888510980100) (lf 1008889885857701912) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1343624) (lf 963864888726962204) (lf 1343624) (lf 1343624)) (node (lf 14430150867) (lf 2056240) (lf 14430150867) (lf 14430150867)) (node (lf 1684411689229664342) (lf 1153040262869221412) (lf 1684411689229664342) (lf 1684411689229664342))) (node (node (lf 96217938911371) (lf 878300895061114926) (lf 96217938911371) (lf 96217938911371)) (node (lf 9002857884217955877012) (lf 8265105202209998159902) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 48934106603593) (lf 138003205521464) (lf 48934106603593) (lf 48934106603593)) (lf 3440925)) (node (node (lf 99516339626117) (lf 7526956208386795044880) (lf 99516339626117) (lf 99516339626117)) (node (lf 1441187619047669808) (lf 918839882200711232) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1013431976714764496) (lf 108860778528776) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3359055))) (node (node (node (lf 1597587) (lf 123158389325859) (lf 1597587) (lf 1597587)) (node (lf 1288063580369010710) (lf 864785696656195608) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 12249124497688531386380) (lf 1062934733740933134) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 15906676941) (lf 114360215797796) (lf 15906676941) (lf 15906676941))) (node (node (lf 9597722763) (lf 918841536836894748) (lf 9597722763) (lf 9597722763)) (node (lf 8707709974640019669132) (lf 7527136358968959959068) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12544308436063486623764) (lf 16846274670) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2056435) (lf 972885278631592004) (lf 2056435) (lf 2056435))) (node (node (lf 44533509398541) (lf 98960878886964) (lf 44533509398541) (lf 44533509398541)) (node (lf 11584834534455200006170) (lf 954868685662224448) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 14564384921) (lf 1107993270875504708) (lf 14564384921) (lf 14564384921)) (lf 3162407)) (node (node (lf 10256524826167014998022) (lf 6641539514444890226704) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1728707) (lf 7896161338824648720460) (lf 1728707) (lf 1728707)) (node (lf 1990885) (lf 891787499989942280) (lf 1990885) (lf 1990885)) (lf 3293529))) (node (node (node (lf 13221568645) (lf 878307490117713936) (lf 13221568645) (lf 13221568645)) (node (lf 1466531) (lf 7896017195049270280216) (lf 1466531) (lf 1466531)) (node (lf 7449747527) (lf 1130512368053829652) (lf 7449747527) (lf 7449747527)) (node (lf 17248936145) (lf 13959299128) (lf 17248936145) (lf 17248936145))) (node (node (lf 112710479093899) (lf 918841536971112478) (lf 112710479093899) (lf 112710479093899)) (node (lf 1071952929991475342) (lf 94568603779102) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 9003002018649834406036) (lf 1071946881670430756) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3162371)) (node (node (lf 114358941237384) (lf 963875879145463872) (lf 114358941237384) (lf 114358941237384)) (node (lf 9224227824150015983770) (lf 7822230230848925761582) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1826971) (lf 140750776483867) (lf 1826971) (lf 1826971)) (lf 3211577)) (node (node (lf 14429708439) (lf 7084333429808762830864) (lf 14429708439) (lf 14429708439)) (node (lf 5839069255) (lf 137997836550152) (lf 5839069255) (lf 5839069255)) (node (lf 7852630117) (lf 7674584201973245181964) (lf 7852630117) (lf 7852630117)) (lf 3195235))) (node (node (node (lf 4764917767) (lf 94568201084952) (lf 4764917767) (lf 4764917767)) (node (lf 10847144907794593103878) (lf 8265105198911463276568) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 5436416017) (lf 882790749182656534) (lf 5436416017) (lf 5436416017)) (node (lf 7852679253) (lf 17181491270) (lf 7852679253) (lf 7852679253))) (node (node (lf 7527046286980775231620) (lf 107215270019136) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 31339638579221) (lf 7896017198347805163550) (lf 31339638579221) (lf 31339638579221)) (node (lf 119311441748119) (lf 1071947981182058534) (lf 119311441748119) (lf 119311441748119)) (lf 3326217)) (node (node (lf 29139004465157) (lf 1008918473160097859) (lf 29139004465157) (lf 29139004465157)) (node (lf 4362592303) (lf 8265096203806836424750) (lf 4362592303) (lf 4362592303)) (node (lf 14967038111) (lf 1071986464089030764) (lf 14967038111) (lf 14967038111)) (lf 3227973)) (node (node (lf 10330573028832560971784) (lf 8265006115321614434320) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 57730333745223) (lf 10403020812) (lf 57730333745223) (lf 57730333745223)) (node (lf 7047274567) (lf 1153029266276384782) (lf 7047274567) (lf 7047274567)) (lf 3285391)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473789) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1279038238836817932) (lf 8264843990133075312664) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 15772246155) (lf 10403037198) (lf 15772246155) (lf 15772246155)) (node (lf 7449960523) (lf 107762206408726) (lf 7449960523) (lf 7449960523))) (node (node (lf 84122371432583) (lf 94568469520412) (lf 84122371432583) (lf 84122371432583)) (node (lf 15772000427) (lf 783712101901647900) (lf 15772000427) (lf 15772000427)) (node (lf 14430134419) (lf 13154607172) (lf 14430134419) (lf 14430134419)) (node (lf 2023655) (lf 140750642249784) (lf 2023655) (lf 2023655))) (node (node (lf 783705509597364358) (lf 95668450951214) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 135252682358950) (lf 918829993038544942) (lf 135252682358950) (lf 135252682358950)) (node (lf 48934106505241) (lf 1130512371275055172) (lf 48934106505241) (lf 48934106505241)) (lf 3359007)) (node (node (lf 6641530511650192507012) (lf 5829873768000938803216) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 140750441922748) (lf 7822338327135587500096) (lf 140750441922748) (lf 140750441922748)) (node (lf 1153045214430691536) (lf 17180983304) (lf 1153045214430691536) (lf 1153045214430691536)) (lf 3195219))) (node (node (node (lf 1409359877) (lf 878287698908119056) (lf 1409359877) (lf 1409359877)) (node (lf 855771350710796430) (lf 963864888458526744) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 130306155323589) (lf 698140415546802196) (lf 130306155323589) (lf 130306155323589)) (node (lf 1067481769849749676) (lf 114360350015526) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 7453250302387237781643) (lf 963877533110681628) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 61026184060971) (lf 918820090991411228) (lf 61026184060971) (lf 61026184060971)) (node (lf 119311307530389) (lf 2097403) (lf 119311307530389) (lf 119311307530389)) (node (lf 25502318652) (lf 936857581124190278) (lf 25502318652) (lf 25502318652))) (node (node (lf 82209907429028706310520840) (lf 963869282075574307) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 1548443) (lf 116559775957064) (lf 1548443) (lf 1548443)) (node (lf 15101272217) (lf 936857584546742342) (lf 15101272217) (lf 15101272217)) (lf 3162411)) (node (node (lf 118207768879251) (lf 7822131135164449013776) (lf 118207768879251) (lf 118207768879251)) (node (lf 46734412128261) (lf 2056219) (lf 46734412128261) (lf 46734412128261)) (node (lf 1990887) (lf 1153035862943596552) (lf 1990887) (lf 1990887)) (lf 3473755))) (node (node (node (lf 11074183301) (lf 954842291477438480) (lf 11074183301) (lf 11074183301)) (node (lf 12148121765) (lf 7822284261949826400280) (lf 12148121765) (lf 12148121765)) (node (lf 7449698319) (lf 85222084116500) (lf 7449698319) (lf 7449698319)) (node (lf 15973843152) (lf 114362363281476) (lf 15973843152) (lf 15973843152))) (node (node (lf 112709673787525) (lf 963877533244899358) (lf 112709673787525) (lf 112709673787525)) (node (lf 35737416622097) (lf 1008900885134966814) (lf 35737416622097) (lf 35737416622097)) (node (lf 1761367) (lf 1107975678689460260) (lf 1761367) (lf 1761367)) (lf 3260675)) (node (node (lf 10134659219) (lf 1008913531800387648) (lf 10134659219) (lf 10134659219)) (node (lf 532541) (lf 7527136368864564609070) (lf 532541) (lf 532541)) (node (lf 2056395) (lf 1062963871671484496) (lf 2056395) (lf 2056395)) (lf 3506491)) (node (node (lf 13745439023113) (lf 7895990169053459496976) (lf 13745439023113) (lf 13745439023113)) (node (lf 126458200121538) (lf 1130512367248523272) (lf 126458200121538) (lf 126458200121538)) (node (lf 7852564517) (lf 91268994875406) (lf 7852564517) (lf 7852564517)) (lf 3342691))) (node (node (node (lf 11208302727) (lf 878297595049787416) (lf 11208302727) (lf 11208302727)) (node (lf 15503581351) (lf 7084261378811794538524) (lf 15503581351) (lf 15503581351)) (node (lf 53331750395921) (lf 936833944711200790) (lf 53331750395921) (lf 53331750395921)) (node (lf 7852433461) (lf 130855843250256) (lf 7852433461) (lf 7852433461))) (node (node (lf 17043571204103) (lf 112161729380387) (lf 17043571204103) (lf 17043571204103)) (node (lf 64325255864357) (lf 7822284265248361283614) (lf 64325255864357) (lf 64325255864357)) (node (lf 135804116164807) (lf 107762541953072) (lf 135804116164807) (lf 135804116164807)) (lf 3326221)) (node (node (lf 86321931657363) (lf 1008922871206674499) (lf 86321931657363) (lf 86321931657363)) (node (lf 516143) (lf 7822284277342989189172) (lf 516143) (lf 516143)) (node (lf 193520556769360) (lf 1130538762373087342) (lf 193520556769360) (lf 193520556769360)) (lf 3162439)) (node (node (lf 119307280490633) (lf 1008885487811231760) (lf 119307280490633) (lf 119307280490633)) (node (lf 57729796874309) (lf 85221546786828) (lf 57729796874309) (lf 57729796874309)) (node (lf 7986798663) (lf 1153040261392826382) (lf 7986798663) (lf 7986798663)) (lf 3228021)))) (node (node (node (node (lf 1335429) (lf 3383707) (lf 1335429) (lf 1335429)) (node (lf 121506572181645) (lf 7084261376612771282968) (lf 121506572181645) (lf 121506572181645)) (node (lf 42336231399437) (lf 85221681004558) (lf 42336231399437) (lf 42336231399437)) (node (lf 9224444023324234301610) (lf 10067181590) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9731907717) (lf 810733698323603484) (lf 9731907717) (lf 9731907717)) (node (lf 95119232770189) (lf 8264925057125391384604) (lf 95119232770189) (lf 95119232770189)) (node (lf 64327135158341) (lf 16845946950) (lf 64327135158341) (lf 64327135158341)) (node (lf 17249001689) (lf 17180721208) (lf 17249001689) (lf 17249001689))) (node (node (lf 1187857) (lf 918841538044854318) (lf 1187857) (lf 1187857)) (node (lf 1107989973884518550) (lf 864790096044884020) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 53332287234073) (lf 1130522266879852612) (lf 53332287234073) (lf 53332287234073)) (lf 3490079)) (node (node (lf 7822230220957683957892) (lf 7084252365015470014480) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1597507) (lf 8265096213702441074752) (lf 1597507) (lf 1597507)) (node (lf 843843) (lf 891787497708126216) (lf 843843) (lf 843843)) (lf 3375445))) (node (node (node (lf 2483134469) (lf 107213927612432) (lf 2483134469) (lf 2483134469)) (node (lf 8191210140077751713934) (lf 783709902878392344) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8707854109071898132676) (lf 738675560972320788) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 909415) (lf 13288128560) (lf 909415) (lf 909415))) (node (node (lf 42333143965709) (lf 94568603738142) (lf 42333143965709) (lf 42333143965709)) (node (lf 61026049777679) (lf 7822338307344378200092) (lf 61026049777679) (lf 61026049777679)) (node (lf 134704738771141) (lf 137999715598372) (lf 134704738771141) (lf 134704738771141)) (node (lf 210014640652350) (lf 140750776762438) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 79724190736521) (lf 1008913530995081268) (lf 79724190736521) (lf 79724190736521)) (node (lf 1564827) (lf 963882481986748492) (lf 1564827) (lf 1564827)) (node (lf 1827037) (lf 108862053875782) (lf 1827037) (lf 1827037)) (lf 3178801)) (node (node (lf 10268893319) (lf 810742500590780432) (lf 10268893319) (lf 10268893319)) (node (lf 125908377247941) (lf 698136016694919176) (lf 125908377247941) (lf 125908377247941)) (node (lf 1925315) (lf 78074720927756) (lf 1925315) (lf 1925315)) (lf 3375457))) (node (node (node (lf 1006706695) (lf 963877532305375248) (lf 1006706695) (lf 1006706695)) (node (lf 15369412773) (lf 954846689523990552) (lf 15369412773) (lf 15369412773)) (node (lf 1504262754050588686) (lf 1130538756333289492) (lf 1504262754050588686) (lf 1504262754050588686)) (node (lf 7986913395) (lf 134153572876356) (lf 7986913395) (lf 7986913395))) (node (node (lf 95118293049477) (lf 95669055676462) (lf 95118293049477) (lf 95118293049477)) (node (lf 11289920812058490978322) (lf 7527055295275178770462) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 65426915254295) (lf 1130511269750145062) (lf 65426915254295) (lf 65426915254295)) (lf 3416479)) (node (node (lf 7748434236364146507923) (lf 116561319460936) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953559221) (lf 918829986596061230) (lf 12953559221) (lf 12953559221)) (node (lf 15101305037) (lf 118757658525784) (lf 15101305037) (lf 15101305037)) (lf 3408193)) (node (node (lf 48929945346057) (lf 7527082309176361648144) (lf 48929945346057) (lf 48929945346057)) (node (lf 1035945575395639430) (lf 1071941932593037320) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15906676901) (lf 108861181181966) (lf 15906676901) (lf 15906676901)) (lf 3309929))) (node (node (node (lf 13355835527) (lf 864774695835664408) (lf 13355835527) (lf 13355835527)) (node (lf 11745419399) (lf 7895918118056491204636) (lf 11745419399) (lf 11745419399)) (node (lf 14027432081) (lf 1130533258909286422) (lf 14027432081) (lf 14027432081)) (node (lf 16443547861) (lf 130856380121176) (lf 16443547861) (lf 16443547861))) (node (node (lf 2080497675) (lf 116559775957059) (lf 2080497675) (lf 2080497675)) (node (lf 93091568025198314593222676) (lf 954849988058873886) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 9076798002144061571270) (lf 10402725936) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3277077)) (node (node (lf 117108525670547) (lf 1008923977362178134) (lf 117108525670547) (lf 117108525670547)) (node (lf 12953575583) (lf 954862082686779444) (lf 12953575583) (lf 12953575583)) (node (lf 123710025179345) (lf 7305550239107557474312) (lf 123710025179345) (lf 123710025179345)) (lf 3375433)) (node (node (lf 972861642219094152) (lf 7896161305839299887120) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 57729259970569) (lf 1130511268005314572) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911015) (lf 107762072190996) (lf 16040911015) (lf 16040911015)) (lf 3228023)))) (node (node (node (node (lf 1335431) (lf 3506559) (lf 1335431) (lf 1335431)) (node (lf 990895282651873420) (lf 7895918115857467949080) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 59928820162573) (lf 891797947900542990) (lf 59928820162573) (lf 59928820162573)) (node (lf 1639370194860933196) (lf 82470351863830) (lf 1639370194860933196) (lf 1639370194860933196))) (node (node (lf 1006739467) (lf 878307490923020316) (lf 1006739467) (lf 1006739467)) (node (lf 846771849111306380) (lf 7822230220953321111580) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 64327403610133) (lf 1269864) (lf 64327403610133) (lf 64327403610133)) (node (lf 140753999134936) (lf 1153030369411907652) (lf 140753999134936) (lf 140753999134936))) (node (node (lf 26939175854089) (lf 1008913530592428078) (lf 26939175854089) (lf 26939175854089)) (node (lf 499739) (lf 963869287847215156) (lf 499739) (lf 499739)) (node (lf 14564384981) (lf 1071964473856475204) (lf 14564384981) (lf 14564384981)) (lf 3227941)) (node (node (lf 17044108140551) (lf 7895909104260166680592) (lf 17044108140551) (lf 17044108140551)) (node (lf 680003) (lf 1008918473160097864) (lf 680003) (lf 680003)) (node (lf 548899) (lf 882780300735184904) (lf 548899) (lf 548899)) (lf 3408215))) (node (node (node (lf 4630814725) (lf 810727102260609040) (lf 4630814725) (lf 4630814725)) (node (lf 417827) (lf 8264925054926368129048) (lf 417827) (lf 417827)) (node (lf 8707854107422429315212) (lf 137998641856532) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040911023) (lf 15972810800) (lf 16040911023) (lf 16040911023))) (node (node (lf 86321394720907) (lf 878307491057238046) (lf 86321394720907) (lf 86321394720907)) (node (lf 131404458746023) (lf 8265105201110486532124) (lf 131404458746023) (lf 131404458746023)) (node (lf 121510330671253) (lf 972867689868099620) (lf 121510330671253) (lf 121510330671253)) (node (lf 2105569) (lf 140751984722008) (lf 2105569) (lf 2105569))) (node (node (lf 79724123619464) (lf 918841539252813888) (lf 79724123619464) (lf 79724123619464)) (node (lf 2056371) (lf 1008923975818674262) (lf 2056371) (lf 2056371)) (node (lf 1810587) (lf 1071965573368102982) (lf 1810587) (lf 1810587)) (lf 3326257)) (node (node (lf 118208171532435) (lf 954857688666898448) (lf 118208171532435) (lf 118208171532435)) (node (lf 1026932878448541828) (lf 10402988040) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7315726437) (lf 114358605185036) (lf 7315726437) (lf 7315726437)) (lf 3490145))) (node (node (node (lf 1543626759) (lf 702645109250031640) (lf 1543626759) (lf 1543626759)) (node (lf 8412526040113556504708) (lf 7896125281440327368728) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5436448841) (lf 1130493676490096662) (lf 5436448841) (lf 5436448841)) (node (lf 16443662547) (lf 13288407110) (lf 16443662547) (lf 16443662547))) (node (node (lf 6346382602072256233604) (lf 98967589773364) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1466515) (lf 7084360459103108497438) (lf 1466515) (lf 1466515)) (node (lf 65426780905495) (lf 972868789379727398) (lf 65426780905495) (lf 65426780905495)) (lf 3547567)) (node (node (lf 15944596496389) (lf 123158389325896) (lf 15944596496389) (lf 15944596496389)) (node (lf 12685058205) (lf 7822338317239982850094) (lf 12685058205) (lf 12685058205)) (node (lf 14832738461) (lf 130852286480488) (lf 14832738461) (lf 14832738461)) (lf 3522881)) (node (node (lf 48932092846101) (lf 864770298124697616) (lf 48932092846101) (lf 48932092846101)) (node (lf 40136939708425) (lf 140746615382024) (lf 40136939708425) (lf 40136939708425)) (node (lf 1099008066820014244) (lf 130851414065166) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3244397))) (node (node (node (lf 7305658333200028598407) (lf 918817891968114712) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1360036) (lf 864785696924631068) (lf 1360036) (lf 1360036)) (node (lf 5839167571) (lf 16845668388) (lf 5839167571) (lf 5839167571)) (node (lf 1103514964915290292) (lf 16375513192) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 96216999387275) (lf 123156846370912) (lf 96216999387275) (lf 96216999387275)) (node (lf 846776247694688404) (lf 7896125284738862252062) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 9076798002144061472918) (lf 107762541953080) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3326231)) (node (node (lf 117108525703317) (lf 6420151563962208682000) (lf 117108525703317) (lf 117108525703317)) (node (lf 1581121) (lf 7896125296833490157620) (lf 1581121) (lf 1581121)) (node (lf 141302345474265) (lf 82472499068936) (lf 141302345474265) (lf 141302345474265)) (lf 3391821)) (node (node (lf 237595) (lf 774704908015468568) (lf 237595) (lf 237595)) (node (lf 57730333745161) (lf 85221547245580) (lf 57730333745161) (lf 57730333745161)) (node (lf 1108016365720617126) (lf 9932963860) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3342711))))))
set_option maxRecDepth 524288 in
private def p35304 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x405a811c72705a50b5611d82d48e97205c3a58326a00708ec80150218ea61bfa80fc1ef203b010c04e44cd8d220c4a264c4c90a72133280dc69109f90f061d083c0a033157410d50118a92150c27b4f9b86760b0a16ac26705aa1c9e7cd87268f4b0cb416146f990061be23b2c3a12021146e3b2849d100a1e9428d50178c16187a80ac14b0351404e2d885b300513fee1cd8fed200a3fec3b95011809a10d41df44ef89de154a7ffc05d1ffd403e40287c70b414036343808d8fd6022e40187f28003022c000808ca0170e6401983b2a0131bcc388500785260d1a802c23b0be209a27d3c23b03aa3e9c04550038562099a800c2ab02293e160248f849fff0e6c2f784d307991f663ec872c8e8b0bc43a28fe69ffb12e40c84ffb8f6a1caa2dac5bf0c0913a62da864089cf13a427385529ff30acc13344ff8732173424d83b289fb13f42a084fe9fef01f479f4ff5890e13ea7f9c65d0bb216ea7f8c49d07653fbe2ec84b710113ba61d08ee88fb31d4c3ec86009b8f00c40168dc69fdb17bc26f83cc9fd73f5402e87d701120c563da86e486270c4c19983149f1308e47c44fe784763f9a7f4c01103953f9e2f4806504d10f3e1d183ce8dfb1f9c37e430980ee0f4a182c30906560c127f2c1b50ace13ea7f1c17f0aba131a7f0c4eb079d3f7e1a78b169fbb3f746fa81dd1c913f760ed81e11bf93f6e1b48f7a9fb3053c0c74fd78046031c7774fd58bce18127e9c5dd04bd12ce25985529fa3029c06f4fcf86f20c327e6c14f03953f2e35f858c9f931d4c3ec424b847200dc1254fc7829e0652392c605047200dc3924fc58d820e4a7e1c18b06053f06053810e9f7f029c0854fbd814e038a7dcc1771f71163e361858d8b1e14dc2c64751864e1d843a84fbb874217641e1855d09820e227dcc55d07113ede15082a9051a038210fc203043d3ed605380e09f67082410180e09f63122433147ed900a1fb27d7c0a702193eb6122828d00511fc63f387f09f570b641a34fa9848617dc2dd4fa784d23e9608986e09f47055427384909f43021c38ec71d100a1b8a3fcc7d50e771fe439d4f9f8c06099c7cec1130fa13e6e40187369f3334241768c549f2f128c7cac80d0f3720043cd48098742011c1e046d790121b5c7c9c7b90ae13e461a786ac87630e641d8476f90061dba7c7c23904953e36036809c8cbf1a9c32f4f8b8732170c1f783b08cbf197c2a94f8985da171401d824c9f0f170c1f986048e8b0c6c39388030e8902ae14580ab02153e160a781909f07101421240e9836a159c11b40e581ca004c0744eeb86f63baa7bdcf7b0ae13e06100836d01f608a27b1c3671ec53dfe1a78f7d8ae63dee1c28f798f7e1f043ae4233840a08ca1cac5110ad9084636c8712833307fc2b8849f0421064e0c9801503310e4e1ca832907253dde02883bc9eeb123c013801d09f613e42fc83d28d9b003c36686ca87af01ec1eb4f738ae63dc635d8701902a1eda27ac8010e010f5e1d184f50bf20f5a25ec05d024a12f471b4f6f8b8a092a1eac3a307a912f6092805b00aa3cfc71444b1896212f42a94f6d8bc6181a7b5c2e1068d3da62ad843c9ecf19ec3504f6585b20c3a7b1c34f07093d867aa87469ebf008c0e543d187460f427aec3a10482014c0144f5b890e154a615cf590c0930a66158c290aa53d667aa87d29eaf177402983be8ed71ed43b54f55900a1c721e8c4ed07a10f5627683d49ea7053c02782fd03291c963ec824b0dab1b5439240af841202ba7a8c3a307a13d3e1d183d29e9b17d47a5c5fd05893cfe1d18f3e9e933c5c60b4f4784a200a236fc7190ae61b7c3e14f39865a0b22387cf390e1d3d1631882c89e8711547a0c6db0e293b963db85728f173b943c54f3f8bfa0f4a764c5591d913cf61b0821c9e7711542b987878f0e3ce640b87b69e6f06240bb80289e6b05cc0c180289e670a2c164421d8aba0872798c3a307ad3cbe1d185fd07ad3c8e1018f229e5b1d9c376c7f90dd93c861018f209e57205c3c3476982da1da437bc7e70ded1f7e3fc87de9e5320143b24f278f6e1e7640b879c9e4b1bcc3dc46db8db61e2a3d0cedb0f711b6636c87a09e47157c790c35b043d3c7e3b587b50e453c761ac8f049d97157c7654f1b8c0a3c663b288050fa53c5e102820902193c563a1880110193c4e14582c49e231c2c4084f0f816218647824f0d831a0ee42664f0b902a201a784c35907150b3618b833b05993c1e1228247068d3c1614582a48e5f3bdc1c147058eae1bce40587048dbb1b7437946c98d921cbc1444f03849e0d7414f4235821208d2780c3a5074e154a272c47f09c93bfe0ac8665098d3bf616c8efb85160d741a34ef983fe084277bcedb0ead3bd61af8ef382fa0e22778c0fb13553bbe10f821b06be0652776c18503f53bae10281b304653ba62ec83c09dcf1c6c089c8030e4d0446088801b02251d7e36f875e8f8b1b243e285a09dcb1fa440e4ee3812606dc0fc4733903a1fa43994ee1829e00a276fc20504693b7624384c69db7202c4044ed98eaa3b5e40b870e9dab207c38bc7c10e2d205640b88149da702c41524ed186ae0e2a767c35d05413b3640a88170ea93b2e10180dd1d930d8410f470b8dba1c2a10ec20302fe08721c4c20304390e1e1c4831d070d3b1e0ff834d04213b161008369044d3b0e30b83410aa5) (ReplayFast.packedGroup 6 0x3ec4bd4f61a1620bbc7b0508180ae047c042403d83b600f438e800083d7053c0f58049210143ae01f90b11e3e13fa770c0731dc143a612581251f41439e01881251f424332872c567046512f604484bd000140f62f4903ca1c7021c18a87d71fa9438603b903ea0b7128482d50df8066200a86ec5e90c09436e1ad838aa1b317a402b90d78dc2044c13450bf8bba42fa86ac5cf05e6021438e824c8883174422050d38ace3b7a868c79f09c1433e02683bca19b171412550cb8bba014c1e150c9a0c2021a863c5e707d600c4862c5c521790a5614a8346a18700cc0445061862a4182392c5c50bc61c923e3c7c7206700b402b9032a18313b479750bf80a60f0285ec7c7010d42ee18a87d71ed942e62e190b4a16f12e47bb4ee980a23ba23e7c04d0f9d42d61d983b108fe109c3c187929ff317b47fc50b185de42c2859c5d1076142c62e7824c8c2f102c30b50af85b20c427b0cf61063542b60438fa504cd42ae1f186029e3707b47c642ed9e360ec201ec03d05da0932854c06504d1429e2769042a14b129c851c79b0f2942867ac8590a12b00fc1ee90950499427e16c837906211fe616987f90b2142762d18f4ea1370d74782509981aa10ea84bc1af02ad42567aa87d31fa9424e01f85d121260bb43b686d50499424e24e83b2a12319ec264508f8ba23e3c78f83b2985730ac3da508d833a1b1a845c9ed130a06844d55089866a0a92843c5c5185542167c490839eaa1f4c30050818976065283fc17d06be157c1c4503d8b8a1812220c03f07660934249903c887710ec29d8440a0fb18ac3274ffb9ff63e7a83dc37b062112d63e98f2908c63e2a257c4b5095d40c60339030a0f311fc83bc57120eb1d3c3dc507385b20bfa838c2930b7541b60f7906ca0df0ddc1c84f2d8b92027c01c80bd1e5a0ec2836c493032141ae3798ec6a0d30cb410f50678f221c0a832c375071d146e28d8760a0c71f4c2c847c98c221f22830c7d70b21417e0bc8156a0bb17043024f9f80723e7a82dc5cd076541661ad8388a0af0ddc117505585be055a829c55f043541462ad84c50a9210e2304c5430b0d181e38c85348b2318242c88606a09f1594118504d829600d404f86cc9dd31304774504380e23d4281bc40d015d40be65d8cbd0aa50b361bc82cc9ff73c647f64ff380c240ba7f8c5e904cd3fb62e186029fd717d47984f9f883a3e2a7c1c6a50cba1a8a7b7c5d5077d3c3605f80289ddf159476f4ec38d860e4a40bc5590435202e2e18fd4900b16fc30046f78dee003a32fcf010cbd200e1f58fea9003080c77747fb8bd23e7a3f4c205206d1f9e3548ec28f9f0e8482147cd80ae40ba3e5c05b20051f261d08ff28f8301a47fd47bf87363fb23dac2391edd1ece2308f828f63156c7864229840208a2124c2390491093611c824c842707fc109420d83fe0832107c1ff041d0ed61cc83b48457080411542278402089a112c2010449098e11d8262879b0e6c1e642678476099a132c23b04c908d61be82348ec30fcc7f847198ec21c62386c7610e191bd63b086f48f1f1f043c747858f821efa3a9c7c10f090a263a982888da71d4c36947498ea61d2239fc7530e7d1bbe3a986ee8dcf1d4c37347418f6a1d02368c7b50da11e9e3da87a68ee71ed43b947838fd21e0a3bdc7e90ef51bc63f486f08e8720043a1474f90161d3a367c80b0d9d1dfe405877e8f23205c3c847318fce1cc23d7c7e70ff51d36402874c85af201416b46eb900a1baa363c8030d8d16863e785a08f5b1f342d047ab8f9616823d4c7c90b4114d63d985348f2b1eb429a47938f5e14d23c8c7a90a691e3e3d885348e9f1eac29a44858f2a12123a6c78f09091d063c984848e631e4424243278e9e0c9a367c74d064d0b5e3a082d685131cc4144400f8d9e003a363c6c7001d1b46368800e8da71b4c007501984064062825c5f5079d401603490049fff0fa47ff430987460c227e9c2411fa53ec63538fb0a093172c1254fa3874e3e8a074c20501d13dde1d08f76a08f0dd478443d180f60f421eac07b07a93b261018ec882af081c0ab46638d4e198a14ac245052910461d284108433080c10c421b8406086a110c2030441097e120825e877b0e841de43c387420f0a30bc6a90c2d12461d38490846308141184237840a08da117c205045d41161aa86ae877f0e841df43bb87420eea7abc3a11ead410e21883be9f0f0cec19a830e8fe706ac01442a987e63e1a151c2a3065a0aa2365c15903e916763e987d1100a200c36587f3001e16743434ff1807a3fc2820c071207f17d47a747658baa1d9277ec3791df940f61728194a077103421e4f9f84760acc7cf4f87807a3e1c78c8ff09f3b3e7430250398026043a81bc37b045d3f5e2af8fd69fc317e47f050358f721e6640587989fe30e642e18ff087031c141c05031873640c232fc65f0aa6055424844bf80fa3cba259c4bf09650ece1cc83b284d308ec13450338232021a818c4d507993fe611d8ff8a05f17a4801502d8152154a815c5c30bc6180a814c5c11fa93f2678c8fd48f8f1b9c7e4860289e73f2437344ef89e613ba372c6e505a61ed439e472d8e5a16843a987ce895f12bc2a946ff8ab6131a1e9c3a300e20f4a005c5eb0c161a1c3fa87ff100a1d4c3e386ff0b42002c0d447dd900a1f72813c5cd094219c2812c5c90842)) (q (ReplayFast.packedGroup 6 0xa942a882070a7e0824102859519f62fbc6ae8cb30b5610fc1d08029048616cc45a8cd31e9e4124678871b0be201a408982670556045407d8c168b57081c10488f1084233bc1d080290b560efa6aecbef19f61544103853f041209047ae8029087e33bc1d1842119e2254c1ee8cf69a9f33541588c1a9a770f644a94cc58412081408a8f170556045c8564c019f4a021a2cac32f06820a949038c010b2a14fc2a8843f198a23c420d845d01d618c41038337041208146138281048200a42d488b904be1014768845711ce1e341b48719045123d61b4838291e3081c10488f111ea00a220dcd3b083e106c5fa4d3b97f610846894c27840e08246138d4f005223d469d88ec9a9f23c44748d3b88be3262662c341040e0cdc10482050586481468d8029116a33144784d1b840a23d445c8cc581f6306c2108be08b2b0cbc1a082a50412081c1d080290b563d7460092070aa20cdc29f83bf087a346c2ca8bed0502309c8f78cc517c1346e10482071eba31f2662c2b1240916561048207074200a42d583bf0826081445a8f5d066e172c824871f1eaa1f7c3e98281184e47bc90280fb0c3e30942ca8600984f04ec78b4c01865e0d041529207040e08246008ce51a3600a412085b3198a3d3c69d8c270e523d548668d5c984f082410285f100d2309a68dc32f06820a949038c010c62346c6ae4c27a006099c8008c269a3733941d18d3b00d217c41d08d1b00720d040fe833707ba170c1428d4f0ed61dcc1d983b11f3e0f3420b847f0e9e1e2422b80eb05620b0c46d4d4f80d217c410482050e561f5c7f982672156309c1558d4f241b04ec0855207840e08241218029240e47ea905c05d0bce48262e190bca3f735741d18d3b074247ec68d52078a7e15441d0843f0746481c2e588f524122fd45fc803f17fe179c1ee8c2aa4130e8401b84211a320e8c1d08d0d0b96179c84187b4a40f0e8c1d0920711ea108465c8d0d04f62f2468c83eb11d9481e103820317ea2fe45f585c904f62fc45da8bff00660fdc02e85e70c061f4c3eb8f29062a0ecc0448493039a076c0c88be2a3fb0cbc1a082a523fa300c1978341054a2fbc19b8bed058a0acc902c2070412236c46b8028a3fb081c104824300520e848fe8bf4a407045c78b52018412081c7ae8bf5005601140278bb517c60fdc30187d7062a47fc0ed8bf0a3ff082410280012102045c0868be0a3fb0e8c5fc91fb87ba23b28fcc271050947de0c281f6a3eb188431385ba8e5f1cbc35851f38ace1a440e384faa3e31aa43098552a3df091412182c2a123157405680a70aa60cc410f418d831a42428f6c1bf038a00a28f5c1ff0e9d47a614882c8a3cf0e841d28436a3cb0dec2b381c70465478e1bd81b3045d47862b381b50461477e22a86db0f4547762b381b50465476e1bd81c3045d47661358284a3af03cc234822923ab1c3c2ba51d38bb23ba41e091d181b208828e7c5490a8613ea8e6c22923971c3c2b851af8a4246ba751cea31b5a0f7c75751c98a06129a8e3c26b058d47161388312a38702c40758144a383150c21e843900a245728dfc52322a946f62b185230b0d46ee23f8509094d46e6294858ca36f026c0a442cb8bb6097a163c2cb066a0b1a8dac17f2031465e1af9196a36711fc3c851b184d60c4a8d7c17f098946b613591ab9f0e0b128d4c75f0a69469e2ac8ef49037206c35c4ecd9d9a1ae28d2c0d30435468e35f8588a34302c410c519f891e055a8cec53909f5466e1eb8f2f061d45fe8bf880ca3330dc435d519782fa086289fc159227d46561ba8ed09e8b03ac7a2519386ae0e3a884c5552211464613582c49e47034c791518f8c761af28c6c159094d462e12f91898bb61a828c3c09b050d46162028426a30714bc2c451818c621aea8bfc79b094d45f613b8fcea2f718a431185baa2f31994822517786d61ae28bac52922a945ce1a9866f0d5d45c62028790a2df066c3655167819a459a8b6c3a9098545ae2979154a2d3093c17f5167818200a28b2c2d90605458e2a1843ca2c33bdc357515f887245762ea83c0a2b71e3c408515984e20c328abcef70d61455635f913aa2a710142115151830a131a8a7c5591d920e2402480c502de00a217ac35305ea1aba8a6c5d9077d45261b09148a297122c0ab51498ab243fa8a3c3550c321ac28a2c17d0605450e1278300a283121c27c513f8cca0c0a89ec0d1043144ee23c858ca273158c29285888c13182421e5137830a0c0a89ac8110f0a15b2899c62b01aa0a92115c0fb04553d067a08456a2630dcc1c5512f8aca3baa886c37d221944b61b886b922573b5411451298bf20f3a893c0fb0c76115c3c4878d0db61d3c38c881d0456137435e51258f16114a891c4052239448631d86baa23f058477c4f15a0123be217acf1505e9447635d878b08ad446e19d82a0a233062c1c447538ea6207a88bc78f103d44563cd84a2a227158c2918588a223155488585290a82130a884c563221144168828424a21f05ac106510b8a52442a886c1051ddd442e2aa8588a21314742c45107820a0b22882c7830e11440e2fc83d2a2031a0435c50ff81a2087a7b7c0511edd43f61b98ed0a1f7066c3408310a1f309ac16150f78db6115287ac5591e4143ce2ac821ea1e301ec7a8438f86e60e3a877c6f10e29092e2e8824a9f9b07a47e650ed92fe) (ReplayFast.packedGroup 6 0x8241208f5d0052013c6248f9f18813176103820918ba31bc7ae8f9f18cd409601684bd2066021c0e6805b00b2400c63086f91819404e01690cd21ce1c7c391805700b21cec18a82d3097a0aac0e690030b6630327ecc76117fa3f648098beb006241848ff8087039a016480a50139fb20e8c10382090482175c7ae802917ea00ac0278be3202647fc04281cd202b400c5f250138dc60c5479487d720b640ac7f68c05180617942f4861118122fb432e8fa89fb3081c1048bf91fb2179c02e8f5d17ea00cc9044761825204945fd44f3977e32143b084f3024a2f9a279c3d50c8a15442a3853f0a9a13cc7ec9013205e1c9469f5013805a017465a80872176331a7eccbeb17f232d602e90c689e70f54322820704123d7465a8bf518062fe4019902b00ba13ca65ac209040e3d747ec8d1f1a7e179c65a4fd98412081c7ae85e3191e32d60168fed0fae0c54644c08700ba32523b0c3d50c8a1d846424bc5823e04945f04761840a0d0419b82091e9e33ec2fe82c5022a22d41408251161913ae2758f3089ff081c10484ff178a2ed45e48f5d0ec22f0a5e2cbc517ea164401687d7062a12f40f08cfe978b3214103820304123d745e28beb0b8a00c42c887d30fae3d5418a824d23fe0b940e681d703ba2f945f18bd980a23f625e2c7610412081c7ae9061005a12f40f08cb48ec3428486644ff89fe3212302c05d079913fe64485c3040e080c3b0860505521f4c3eb8f291eaa0c548098bb5177600e412583b309fe2f0c2498bd9009e0bf40cb4761a0c617a42f3820704123ca47aa87610b221f5c18a9013176a2f345e28bbb0496090c5e1804f074600a2809c03303c212f48ff5003840e081427681ca9e5f170c2e28cef00a632ca796c5e50c09359e2ea8d5d885e0efa68dc05d03c2022267dc2070412404a5f7cbef19e13396678844719e52fbe6798449182d0f561ea8c848f8f049c20e89bc8b9726ec54080b716590f561ea8ca2810b01640e780848b2b027c08d80bc87ab0cbc1a082a50b2a0f542e58bbf0f8e011c647853f0aa2011c21f8421207e2cb43fccc9507ba327a3e3c02b176a011c0228bf517d62ffc2e487b51eaa1f4c81f8bf907ba3f522e5cbe707aa1654015832f06820a9409287f900ba172c3e38c250b660aac1608ce10be2099c662872907be3d5468c904900a6330a3e3c05d0b7e0fac87145cb80ba0e6c092802b013e1f1c2e58d1900a601446618c4f0472412438d871f0e461b1c37683150176056c04245cb824a0f7c2e547c78b7e0fac2f387c68ff300ac81f81251a6e1fe4371873905a60aac5f78051188a16cc60f908103b6340a5f7c5510a7e10fc686842107ee2cb23fcc5bf0aa2081c2a3853f0a9a08247948f55209240bc7ae8d0d08420fdc1d8473d9a32335402d85e919891be610482050dcb0b0408a45cb88423cb21eac341066e0f5416482ab0b2a0cbc1528209040a172c39e802b0dca1be45da8047008a2fd45f585c905a63e3c3f1cf550e711be616987390fba3d5481290490df2014c0238bc28df32f240228cb88dcb154429f8c0317ae011c21f8d1f0842025c4de45cb86820cdc1ea82c505920aac2ca802b0dca1be42e58f8f0e3e1cec1698341066e480c16446e586820cdc1ea82c50592165410482050dca1cf608b810c8dcb013c10482071eba0aac01587e30ff21b945f782d30e721cf43ee8315204a021462081db19fd2fbe5fa83df19c91b9637280868ff30aac68f8d5f07ee1fe23f1c209040e3d7402e8ce517de1f8c69f4ce58fc62fe25f7c2d30e721f748128d0d0fc717f418446f9805615442a3853f0a9a2fac66381250df20b4c39c873d0fba0c548128cb900a230dc20d808500ba1f8a20dc1db19690f561ea841b18f91f8e184902e8df317842fe8cbb198601742df83eb217913ce27980868837106c65290490e3e1cec4788209040a0454607441b883616541ea8ca500562fac5da85cb1f1e1c6c08986f917da016c7fc46f997d6172c0158f8f1eaa1f4c38d86f917fe178c30183f707d60ffc5fa8bf917fa01448608f2f17c62f942678059039e405220dcbe70a7e15442ca8047087e0cbc1a082a507aa32943058209040a1f8c2e590490e3e1f7c39d90250c3e106c478920d183523c615a811b05a51f8e0238209040a32e42108b0f056a025c0858c128b57056c36843d5994a14fc2a88209040e3d7421f8595065e0d04152804f008a08241038f5d005609542d587e31792310409283d519aa1c9e15985ed00b60b4c393826687ab08241038f5d19fe34640ed85e307aa16d427984bc87ab0cdc19e83eb07fe343468a8f2f0bfa0f5427583108fc7080c21085c9204a2a0c58d87e30ed60ec41da816b17760fdc62745ab8412081c7ae8bf50b922ffc2f192008b2b16541978341054a081c19b82090b562fbc4788ce5058a090c01491fb19f647f45ff4cfb874210846474ce5840e08249028cfb1ace0acc672824323f600a267dd2050412081408a8207041222d412180290742346a5f7c5ab0b2a0cbc1a082a50aa2081c19b853f041210fc1d0802904860b142d99205116b22d415a82b119cd22d62a885470a7e153460a82b3185116ce1048205022916ae2ca832f06820a942a88207066e14fc104820519f62fbc67e85ab087e0e840148243058a334c90282b7022a305a2cac32f0682))) (q (q (ReplayFast.packedGroup 6 0x309e66e82b11841308e22884491abe19146a64bfd8c8a33ca5fac7f10ce11f8e02887e297d706ec0fa4be788663eca5f1cf1717bb04dc01b4bd78022010401b4bd3809a10c47d94bd186820cbc101820901c2039402582a0979b081c104824300fa00a25e4c5d1007e3e847c74bc587fa17a48624bbd889232522d9c0770b652ede03a8114973713fc9048d12965b0d5435848d79db20e0a405c14902211fe628781a118e11f8e10382031ff91f1e86687e305a51bde15990231ff105b637b816c896f00dc6428be702360494607806b177d0f5625b83d507ba0fcc69944b79a1a34641f38d1487ab12dc69b403787aa00dc3248cac8ec3331c2288c128e3f17540238d5c8dd71fe464744b787b6355a01bc037096e2e6c1ea408587ba202a01bc5510a7e021401b8243178610e46428341040e0cbc101833d04122f9c093827b053e1bac1d180290086025c04c82ff13761c7c1f78c41132225f40b089b68e3f1f1c68c46eb8dd634646618d37083a00e42e88f8f07b23c7c1d846eb8aa2151c29f854d0dd61c7c7cf8ffb0eda179c36a90cd205d1c7e6868cb90bce421c86646eb87c60fbc68644b79932021401b8243040e0824375804500520e8c25b46eb810a00dc1218bc306820cbc14f8f3f0aa214fc21c87610dd6107459683d907de34da375c6eb1a1913ae0dd8691062112de64c8c95088e329201bc03709d600dc25b90e1192900de25b8bb71932021464283d5177a235c4748037176a433438f87230dda1dac5e28f9f1a9d2f162ea8047077e104c2ca8c1f008e245a5dacc2505623382474ccb10562304a46bc33706820b0c1978bb7053e235c64c8c85177a049c19b8341058612dc042820704122ed447480289787081c10483a1008e00a25dec33706820b0c25b8c99010a32145fc8bed17c2048c15888e9122f33ec7a748e98aa214fc0238439012e272c22f89c8896f12dc64c8449181d23762248c12896f245c1978341176e0a7c64c8085190a0f545de84b711ba0f8c1ec8d1891bb049c46e809713752376103820911d200a225bc2070412011c01488e9065e0cf41f183e122ba330c6ab84b70972358c627830705e62372275c341066e13aa5decbed17d62ffc2f88069041208141f1903d0fa2044c800826697771f4c7aa87b4922f245c1978341176e0a7c2a8853f074210e400c8c270109245e1a085510a7e0e8421c8c99190a0cdc1618bbb122e2ef46708cd50bce0f8c7fd4bbd8be20ac460d83d91ff6309248bc917083a112460d4bbb88922f825dbcc990412081c7ae85510a7e10e41208085008a00a45da8be70412081c120804500523d74647841d1a752ed61d18c949737190c6aa476197f2111c60146eb888e347a366cc4b03c230f22cec0871f4a3fe2042c085193d13ae16285b2817700c40168bea810b0f54042864507aa021430884eb190a0d04103832f041213fc2ea8f5d053e02ec5da8bc317a200dc86683e30e3e2f3437690e1176e1654209862e81770cbc1a08209040e13ac27f8f5d053e0214642820507fe0ff41f587611a962fec6e38e271a5e08e486690e11fd61c6c3918143184213b418a88351346027c02b8c6f211a4202042c4eb040e082405d80851eba13fe27f83f707fa344a27fcbd107de2f22042c0bb09d632141048205010a2ed45eb8bc317a24334093871f0e7623c41698bb7055605240854085840e08241ff83f707fa0fac3b08d131a962fec6e38d511c4e34bc1d090cd0e3e1c8c39d831505a60acc66e8243218200a46378051010a312205dc4eb190a0f541a0832f0b3a0a7c5cd83ff07ee0fac05d8bfd17d62fd45fc80310baa10bc7b783bb09fe2f8c25b8bc517c2301402b90d5039a073c80a40bb8dca329427f86eb017632fc3668c228dd732e43668c1a817713fc197833d0baa359c2178051077612dc18380bb186e302c366d0cd0fc623c205dc341066e13fc1648125005a2eec3758f55219a304c04f8057056a02ec46a88d9161205743664bbb824a00b43718739010a23c41698c0d218222d2372c5510a8e14fc2a6902f0dca34fa5cdc59d176a2f5c5e186e58bc6171484190cc8b3b13ac10382091eba1b945da8bd71792178c1ee83f3179a2f4c27f8bb70412081c12083a30052013c5dd809f1eba2f2401c85c307323f841e88f5117ba2ef4267805f0296167430046e58412081c7ae83d507ee192469644ff86820cdc1048205022a3d2c18444f39e7e0a02275cc85177e13fc1ea84f31fb213ac37282868e7b343465a8cb88dcb00b43b08551040e14fc10482051eba10e45cd8d0d1a26111c2248d1f18361b9439e4b9b805a2e6c9058d2e973709040168207040608247cf841d1ff61db44a98aaf0bce1b9c0148255097a013c5ba8161188913ae5df83d5190a13fc2798fd9005a154410382030a7e153410483a309d6352c62e8cbf04823d740148d150872013c7cf841d098a312c3b68aaf1736058c37384bc98bb439c392805b00ae356466f86f9184513ae1ea8c8509fe2efc2798fd90ec2404c63e84f307aa32145df84ff1fb240943b090130746081c10482411eba00a402784eb1a3e31047b6802d0fa61f5c7948315097a02140e6900318b913ae1d1802d09d61f4c3eb8f29062a319c7cf84bd010a07348018c6e89d740ac7f685e10bca13ac6b650258ec241848124c67840e) (ReplayFast.packedGroup 6 0x16ea1e6ccb91962170c86e40bb83fa00f41d1801f1946081c1048bcd0176104c21a859d079a10bc04386e30dc23ca408987271f1632e466a82410f9a00a403b85ce885f081c104805500b600a41208cb0879b007c0fe80bb0b3a00f41d18bcd085e0f322cecca30406082408b812901be1b9478f8726885f328c21a84130dc60c5479487d71f1640f466a40bb807a0e8c5e681fd003e3ecc08b80bb0f6a1c8c18a83cd810e016c64040bb9f66045c65182090406039c14e83a3179a32cc658805b0bd2021c370831502261f5c3e68ff11fda02ea0fec03d07460204015c02b179a0a1205dc5cf055616ca01ec01f194602ec217803d005600cc01881fd086a323a0fec2030412039c14e8765197100f66518203041200f40fe83cd022e03845f380df0e3a0a743b686d51c4d0f360fe803d19460f3402e80870dc63ca42ce871d882609d43b0459d80ba021c3718f551946080c10480e7053a1ed43228e26879b328c10182091a5e10cc5f3813901ce307c14e80571976021c38e87b483fb00f409481fd0dc632220fec1290162328c2a882030a8e14fc2a682091e523d541e68c8f1f16104c073829d0f6a07f481743cd8eca328a01ecca300220134024804b0b3a00f420980cf079a3ca413a8d0d0ec232e40948cb48b3b012c0248011019a0f347aa87b518f90f362ce8207040a1b8c3b880870112047c0e68c950bce0f342678f170396302c0e78c0c8b3b0824102805d00b6015c66c8c1f0582042a01ec04b00920134058820301ca045c2ce86e3010e01746868c451976170c01e459d8e7a3ca42e181fd188a32ec01ec03d1a0507f60fe805d0bce021c37083150ede1f5c3e483cc885f328c101820919e20174217859d010e1b8c18a8f291eaa1f5c372872701ce3cbc7ea4727882610cc21a8cf31f1633ba372cca3053a1ed4659459d840608242ce442f80ba328c1018209022e10bc015803301c210d4677442f822e328c1018209085e03845f380df082610d4679829d19de3e2c659876d0dab1b543da442f8bce02c40fe804d00963cbc6778cb30f6a1c6c391876f0ed60f341d8840508c642e205dc01f194602ec08b842f19e233f402e872700561b92393ccfd17ce3392372c5e7016207f4026804b19de32cc22387b50e361c8c3b7876b0dc910be08b8ca30aa2151c29f854d023e04a42178727185235445f380111e2d1c9e2f38ca30e4e1d847d9802b009a012c65c85c518551c9e2f3805d016207f4019902b0fa61f44794876f0dcb0f3422690b8885f328c69f8d2f17ce2f4c015804b1a1a32ec5dd902a8177007c10180bb04861c9c3728d3f0bc610bc81585c30fa61f5c79483150766021c000849300b207346368d0303b63e14622442f9946081c1048d0d07420134014842f00aa4312372c0b1194607f402e85e7010e1b8c37083151e523d543b787d7079a1f0440587c90f6a1b923e4c5e70b8642ac3e483b09017179c05881fd009a012c68f8cc70b8642cc85587c9880a42d23e0cca308a2111c8158cb50f820134025873c8f831d8410182090b9e03840738139053a389a3b0c433086a344a393c2431946081c1018209005600cc01886e5085e11442e7807500520e8439e829d01ce10cc2238d12885f154410185470a7e1534104902f085e3432372c2030412347c2178cc68b9f080c1048c1b085e304a2cec02b0b39092e09c8f168177007c1a08337058a02ec6788cfd08a2092c60b459d806600c46778cb3085f10d414e80e6849708146728139022102ee05d8727194902ee00f8ca30406082466c8ce7196a32c414e804b01ce10cc2238cdc803f328c01b84b70022015462e80bb00ea007c125842f17da3364673802d088e021c66e83150fae359c627442f806e02ec03a801f19463174125842f00e6015425b85e90b3a00b45f28fa717e1167601b80550bd212dc86b8086885f00dc02a84b719ee2ffc6708d5f005a1672125c03700221b941258cbf1a6d092e1f5842e803f328c3088037017601cc03a8c5d00aa004425b86450f82007c12585cf055634b425b803700aa317405d807500e6092c3e48bff17da1d842f38ff10cba044c60287d120b91f2601b8055096e00b404386e1022600dc05d807500aa327c7f88c80803f00dc05d8075003e00840408ca30b76175c14047c1994619142f987c11a6e2fe466c8c6d1a5e00b41fe8c4a8f83328c3b0802d0f9232fc6708c730f8235923e4c3eb21911d865ff8be517da30241f587c08b9f02ec651864501020814405424b9a6e2fe4697802d07fa432205dcc5d0176092c69b8c1f17f2328c2179061206510be1fe8d2f07ee10bc686424b8496328c2e7802d17c211442248c030c8a2fea2e7c03707d6015425b90c884eb170c1d8424b984a308c65140bb98ba00dc02a84b7194602ec37280870dc63d541258d370f6a32ea125c4b7049609d465a876084eb328c3228cb511ba389a125c03701020a0413a8079096e015405d8ca318ba1b9404386e10ede1b8c7aa801f19ee330c5ff8c2518e6092c87484510f7e34642e78d5f1aca1f246b146e5806e00443728d2d87d632fe65f83e51a991b9669b8bf907fa34bc32286e4997f0fac1ef8d671a3131c63228ca298cf33dc1fb8cee98bb00dc03e80810509313e6708ce720563352625c0870dc2044c7f34c3d8f421ac2217c42f1ead)) (q (ReplayFast.packedGroup 6 0x3f5a37cc5d90df11b962ae86e4977b121c8d74bbb88c246125dac35f228912f61a8911e805b00b425e4b9b86ba450a48bc03f211d1d061cf87408e630e7c398474d873e1d32242c39f09090b5e11f82d6851308f414446c9847a1b223a2c1d10e89243e1aa821291d301b47e648dd86c243fa3dfc55d2231019e03387be916b0ddc7774235840a08d2405c35b043904562eb81149013014c7e947fb86e23b5c40a87cc8ff30ddc8ee47cd8ee2089c340819b09f514ae2b2852b0b111f2e7ab87658eca0a7a3e4c389043e029c79b47c1831208823dac80710263b5c40a875f0452466415a8f628ee30dc435c476d86aa1bcc76d8ef9227e41123b0c1630e7b0d5477c472984d63f3a393c68b0d1e47d238ec55708e6161237cc3bb0abe474a372c18b0dc719ec26346e186c2453a36ac65d0b761a9c16e8efa8d9b03448cb465d84de18fc78946038f6e15c22e7c0d3236916ce11490ef026505b604f803502d916760d082268aa315c42a6c7010d7113fe1bc90f889e7101429a44418cf6454221ac1b306f60c32219c33b0656093c150441b86ba106a217c35d049e106e88d914287db0cd4194862b05490f3655280b7170d0ec62af821e84cf02dc10941fd89b21d3a094c0d106c2093c78182870676024404b82ff02ea3eb2090c63b16b50456025829d04bd037e01985c31006179c2e18fd500661f4c3e88f290ede0ecc284860481770dec119405b88fe477c27140579e523d542204017840e082400b40559f3a099a015c073022900060008bbf00aa00ac0358bdc8057328c015805500ae02445eb803719f602ec3b28f4f00b634cc69783ed1a19016e02d8d1507c2344a02dc3db07b2352a02bc05517ae328c1038209012200dc05d8c0f1932015c01483a31779015e6428c0f066e090c8f7890f0562320202ac02b19460d042a383370a9a015401b84b700e201bc035806d058613e402b80df19ee33c46318cf500b613544f640df8056015401b84b7066e01bc1a0806b0586015c03885470a9a01b427c8ca3040a2ed402d80df0126422a06fcc610562303202dc3d50e3e04a41f183f91a65015e03885470a9a01b427c82051392273c4d280930ff225fa02acca317ae016a015c121005601c45eb8916805700045df80570056325464c844917c6303a015c057193e01bc03581fd005633646978c1f1fe60ac40919022805701ac6078c9f00ae07f419b806f068201ac161806d00aa2f5c6518203041208141e683b1012212dc091876501c2037c68984131c4e170c01543cd8736328c1ee83e31a26337463785d510121d9411d8ff309722fec394904d18910ec6048824d9de227220fec06b17dd015e5eb8ca306820cdc38f80bb00ae00dc037806b058609340fe8c84849b01ac60741fd80de1bac64082b10122272206fc20304120a7406f402b807e00aa094cc2719e504860008bbe817704f45f3407d807e17447c7405b8406082406f862b01c1015e08b8be7096d00f619e8337061900ae1d88f1f1f1d007e00f898102c6265200fc16b02ca25e2000c0811946007c000876518ce327c1f583fd07ee13fc3b08d0d0056004402584f280570e8c651820304122f345f380e719aa04e414e85e9183632e43e580311dce1ed200bc241009600a2000cc9f010200f41d1802b000200f400f8ca3002e01f402d805719460e8c5e6804d0c8a344a02dc01f007a005c1d1805b179a0134024804b0499016e00f803d0002005c03e8ca3040e082402d8f5d03fa389c6a88cf319ba1714094405b99aa048402d8cef1836047c05d808683fb17543e740bb99de22d40fe407d99461d84008805500fa01dc7d983cd022e359c0438cd521b2306a00bc001007a007c651820304120ea405d80170022015403b83cd086619145f380e7022e0a740438bc9196623a40fe43cd99e60f3466e401781760004651801700af191466e805b00ae17a46388cc5079b308408f8c010f99015e5fe8ca2802f02ec2e183a9000200f41d1801f0102005c6698cf300b6015c125c04b0501015e651820704122f9c014811704822f246594017824222d400b805703fa047c04341fd8dc20c5408987d71fe2313a00bcc15002e04a602d87fa824302040758f17002e045c09c85e319ba016c5cd40bb807a007c1d18bcd009601660408286802f15442a3853f0a9a30a41258d50800300f400f81fd0176004402680490096005c09081290df209342e1859100221f4c3eb8f291eaa0c541d98087000201640e683cd185e400c36643cd885e106a126ccb91882171468f85e30c061f4c7aa8f8919fd04a6008804d0242012c02483a319460f3465c8c411836171402b80870dc60c547aa87d7049a180c17985e50bc6348c69381291a3d0f360088121009601241d18ca3086a167437183151eaa1f5c3da902b1fda30dc2f2905b079916760438057181d10d63b68f290dce1f4c0438fed00ae01642f28c0d061630b2217c16504990f366638ccf199604a6308865d0ba63ea2090c205022e04a40908faf182d005e05d8011002e045c09481211e91005e00f80bb009200440fe803d002e021c000805b00b2073461d8c612006077466f4017803e02ec0258049009a005c0fe803d062a1f5c1e6842f00b62f12217c3150fae1b8c79483a3194633546278c3b0c2217d482d8fed19d217942e98ceb0cba) (q (ReplayFast.packedGroup 6 0x19d45fe4fd78d52401a7e9c45d0c9d3f360e181bd005130b63538c2c9eb7156c7ad4ee78022043a65fc55f06be32fa696c35f030e34b24b4c37b1dcd25964b289690051359e33d855d1fad02ae7e680ab06de3f4c3608c3b1ace2caa7f0c0ab165533fe1b88ed7102a33fa7ecc2ff0bb60c0a6b3cd671ec53bee1bd8efa980b0b646024fd381560e4c7208c3b98763f4c5aa4fd783163eda7e9c2cf16553f3e40a87709f9b02ac58a4fc386d60e127dbc51f1db93ed62b382369f673bdc8224fa78ab610da7d2c70b103d3b461bb8ed09e8b1c347a24cbb818a32ec014413188c604c27d0c70507053e7e0248fb6826303d40984f9d88c6448a3eac7df0fa93e3e1a68f8b82c63be27aec06b00de0b0a778c1b722f934361ae82591de132e600c8027032132c6340819b1a19312605b820e9297150c06280ae8e670d5413340ab86ba02ac199824f05fe0cd4781804905422e6c3328ccf196243f44a5894f0e662ab40ba80c5197200a225bc48d0d1219d462740ab989232c47ae894b129e02ac13b827917c612da624ccb11eba02ac6248f2f15e531266588f5d129e252c0558f13040a3122681c3711a06466225bc4b70d4e1aa42dd4f858a4e13f27b7c1f705fa1a827b6c3dd1b453cbe1b88f2e99df0d546774f5da08e02aa7a5c2d906193d261d58ea89e8b204c3594e3f846601cc76f4e2986ba061c06b8218856f38a46e882b71c7d3c7e7e0822e815732c41ae8ccf04e20e2c5aa894b129e045c7a28af3015603c46078f1e9e8b0d74658838b1296253c1028f1e9853010404e42f985f20d1a15cc36f05711cce1aa86190c561acc6148b92857318ec15c87330d793cfe1ae8259030e0bfa5e8c6810d7912de08b8efd198a082400084b70052186406d8bd09e5f0a2c1618f1301d618c4797822898932f8c31e863f17ba1a9c6244f1f85b22e6c1ae825b0cea3c7a797ced523313c7e66f85bb17ce3c5e139830e9df7070c8ac4ef3893e1aba5f1c62917c53bc606b829e89cb142427242b98c760ae2773c691038e0c42658c24f19620d743568117199e0a1c037809d01ae010c781833b05fd371e1a78dc6984715746114dc786ce35b61c28d678eaa20548904d63883e1ac215cc0f5057132c66b18d651961353e16c825b1dfa1a9c6a74d65849e09ac13f4cb185b20b3c1ae8a97049e0d3c1808cb105fd358e16c836b069e0e143ab8edb17f22e6a2d9c0f30b65357e16d814f05fd357619d83069ab30d746abc2d90ed935561a786ae9aa318c483e4d4f85b23bf41bc86a917f935360da81f49a9719ec0c283049a7f093c1514d3b8cf2095c1824d378c560a8a699cc8904cd34be80482669a5b095417f4d27869a099a691c06b00e607ca68fc26b061d346e60a88209a333fdc27e4d15870a1d54689ced7184933d61b48c248d5b33d4356836b05b20de41358729061e10d40cd8681159e34363b88d039daa089a67fc77121f6089a67ec5390a9210fa074c37d01d133ee3ab8384848f091c6254cf599ea1ab267bc35d06fa465c77980c501ae14dc29e8235198a00a267ac35d05b2093c135872905fe07a413e4cf3a3323d141144cf19e22243a677cedb0de6243c3588ceb8162186484d4ce98a6e458a614c8110e16099a356c6ad162a0dac61d834f070a1d5476b8c29159e30ec1a7836b070a1d5440a82d906f606cc88083108d5b0b641ae86ad19cf05f48b44ce5869e0dac652d16107091ab616c834f194a2a5c3568b9b196305643328cb099bf1aa4147834684b70d7412d8cdd8cf20c02652c367059e0d7416c834f070a1d543ab8ed7102a1db466f8cdd1949337e16c837b0366337c1884ce18c62193a36ec6dd026532961148a788fe706c43f946ad849e0d7435682ff102210cc385862b19491ab61ae824f0d59337e340918e988b03746224cdd94f203c454b4cd999123be266ac1ab2295334e23383c708a9106e12786190cca106a356c2ff060a10cc33286190d59333e127827e999714842438fe2998f3b6c3584cc5840e0b6c77d4cc386aa32c66588ef898c304246304cbf830e474265dc27f197301bc1434cb581e20db41144cb382223742658cf112089329654b826716c5328e12c8fb4993f05d40c3802899131c141c24c859db20e12640c35f1f8531f676c822898e711fc2794c7186ce0da456e4c6fa3da08ca636c6110541319e76b8f8098c702c44874c4186760cb41a08c4098c3041c0144c5d82e200a2627c2dd0cc523fe47f89030b75312e16d802898930d7477d8f0705ba16ea622c55f04411b7636e875c98833c1c838834698770b3c58a4c37843e0e240248fbc985f1c141c340ab81563efc7814c2d85ba0d1a614c0f104510a9e1538306984f0d1c783828f0b75309607982289847062c1104c21859e3d8a60fc0f508c604ca3e4c55d0f91306e2319184982f0a3c30b4c158ebe0e0a609c665099130361b4822898171bcc1334c0986c203741524c0586f60d1a601c24f08660bfa600c71909e51efe1af87be97ff06142644bfd8b762f9c13c830e854f0cec1534bfb8cce403a5fcc6650d5d2f9e3458be697e3095c13f4bef85b241ea5f6cbdd0c992f9e34785ba97cb0d7c1c44be386ba096c5f0c28b05412f7631e863f0b75037e1ee80de97af080c8484bcd869e1cba5e4c3e91a3517462e890948a370fcc28d4bc58026) (ReplayFast.packedGroup 6 0x48de91b91769e173c2c8bb529b8aaa130a94cc5490a76130a94bc5410b094a562ad84c2a04700748114f1586aa3c52637c37718dd4a4e2ac82209dbb155428e8edc854f0d7412782a6a52315b43d09044a51f14bc2c7507b8f721bcc76d890f165a02c483d50098e7a4024113528d897a40242ce528b869e15cc3db87b9102a3b6c8bb86af25131a04943c6650d414a1607d8f40a2ff45cc337917ea3370d4477c512186de15425e4c7f50d0d00c60188bc8978b080c5e24cd582e63352295c36f22410d062aa852a865f0d040008619065e0a92893c371224d01ee03d919aa5074a0c5c4851314954a0e28b8511149d3e861a68fa085c7081c17147b586ce1ed27b8cf710ae14a0628685170a262e8293fc1bb203549f67d28ec6a4f70ca4188496d92da256c2828956998f0d3c663527980360044073496d8a1614444b64fa19f42084a93bd0091d8d425e0b89096a4eb0da42ce527382b207c2769c76d121e0cec76952718f7215ca2fec5fd0b7549be38186f31dae1ee411481230ae535c667f8806823304646b88d73024a36da92bc04d077d494692889850a1a27b2914d2572451014e02983bca4bb496c6ce925d1b6148de91b881e8a9b15342b9526d86660ca41804dbf884236fa935c67b099549a60a9819099470d741508ca30549499e1b58f72a4a3145c9284c2386be308a932c42112a50b6e24582da980b08146025229a4522612931cc9f0711498636f8f8ca4bf0d34109525ba4b63a9c1ef8eb2a4bb0f746d2525b87d60fdc74d4fc3869e3f0a92cd0bf0875495e28b8511131149564c1851313c5494e0cd84fca4a3142c4c55097891e425a927c2cf161d493653f82cf14f5492e7ab83bb1eee17641825249a4860ef2923d247149e14345ca52478a26141452852398f421aba029c053247149164bd8513135d490e1af8187009a0862123c35f048e0c0c1808241193d49062af8436a47f0d3c47a48db859e236a91ec0b714d1417e36f8224819f033c01442db85b6417a84bc2db212d409681280e08cfb19f4180410b802600440854c2786ba309a62ec04918b93ae67568eb907d636aa91dc5d5077535c608f811b1ae1472e8e58226a4730d740268051054d3c1e91a8ac498970d7c1018f0718960d1a718c071028d0ac615a82b11c6148de3c28572994b0d3c65243b181a60ec291acac1059e268a919c369246315cc3878228a45f0db48e6522d8a72055a915c369239948a628989ea8dbb145c041847108010e1e36e8386a44f0b3c5114cf3902a3b5c145837919e548962ae88dca067026c90d46738ce640ca911c09b028d45661aa86f31db6243c35880b122b1488678586b0a43f06dc13b8312a43b05fc110521b84e60a1248bc3dd122d2ef62ae8bbca433157410f521784d63e1c27f52158bae097a6dcc55d0989360606b817b043104666dc8d8102323742773c0131dcd484e009801102194846011801d0215474607a91d0a21f0d44887520f83fe080453c52018abe05ec900520d835a42b2905d17308fe456a89bc67b226d065e0f881f90a5a065a637c56718dd482602081f0988b0d84622508b86b20dd484552079d962e023e0c55d06c2035c3e0520586b20e3a7fac5671fe942361bc908ca407135c113520181b2086a8f8c1b303e91cb611d872d04c91f9e8f887e6a3ff0d3c35851ef8d1247ba34dc6650d3547f6344868d22f547ee0718c28a3df1a348fa51df8a3e19fa5e8c81d17a1474e0b291baa0df0d6c8374c098c5630228e8c63b21cd46be1a986b289d316bc2744cb186f209ac1b8872919620c3a617c319185e12f2697cd2f1849463e3189142a30b41c4388505da0ba3be28bec2530545458e129827e8bbf19dc2ef51618046007408751598c320a8a8a8c703229f3b5c84a514585c20c3a797c26b06f23cba8a1c26b06f23c4a7fdc36b1ff544fe87c86ba85c71a9c1718346a2573b5c40a8cf285eb19bc0b282f4a23f18c435a511ba10244b2699c34d1a6542f677c904502b242f288cc1651c05440682d8f1122e543e61aa90f8a1ff0c647d084bca1f7094404c8286a1f320644108c15a0e23052874c241048609fa873c40508c6115a871c25101b60a8a86ec04101c1436616f8310a1af0ddc1c8c359072142ae13f90ab0509435631882c4a1930cac18850c781d643161bd90d2a18309ac16650b5a16a13fa85ec6651f6d42ee31890b98c32193285ac33b0e5142ce0d991b0a0e30d5483850ad85be1ca2855c0450595428604181e2a12b0dc4612509185c2423e3398fb0a11b3b5c40a8cff067633ca845c28b209a20643888cf2a10f186432a50818d021a8a83dc619087541c63798edb1df2418e17890448bbf0edc2ef505d85e6411282dc35102d63be2826c3550de63b6c8264cf386e233ca826c90f1e1e1ac281fc68122ed40f6035810ea06719dc2dd4f4586aa3d14487502b874e0e8426150258096012417f4fcf9f9e1d52811c01103214056181804f0601404e16482c500ea3eba071c01b0022038a7f0c371044d3e361b882288d5b156c21f8549099502ae35680ab04d60b64394811704fe0a1412a8f8c8d5b43f43568fe0a00f0a440639036a007143c5cc50018c6203ac1634ffd838645f212ec18704ba0c127fdcd1b0d750916122824305893fc613b917d00e60b1a7f6d19906e244aa7f3c2d90cf2))))) (q (q (q (ReplayFast.packedGroup 6 0x170c10583a30e42389413d8e371c5a33c41d180210032407c78d8df90e8a3842678c5c3074604ec95a8dd68e430e8c0138019007e0bbc85887210fe2409c338906d1bf133b63028ce387460e846718e4d07c6394a671c3d907de397a66dc3a3074239641ec8e6699af0fdc7b64c878ab616dc2d885a9074a16e41d0843f0c5623fa385c5b70b6216a42dc8c8710221c2c39e815911fe0d741278d5d1e05321e2db85b10b5216e459686191a7e23fa5fbcbf70e79320e16c835d22d131de74a8e8f07ba3a5a63acc190e651b3e11e823f0d9d2eb65d68c9919362fd47384c6986fa08ca632c3571aad306605b91048def306437b83a10af616046488c8f1e0130661d08e4e97eb15fc2bc8f0092671c1c3cd84a48fb30dac1c1477590ba02ac49b46e786aa1bcc76d8d63121d18163ba895f12661f644ab8bf50c0a1ee42b9845d0dce11844a94bf79e222cb25fac933074239445fb87b90de63b6c5fa890f165a156c9324bf78eea15c44af47d98eea257c49983a10fb239447c98baf8de63b6c39e84a120891f663ba895f12660e8c1d08605093a1f6440c8e591c9a1b0449d836b088e1aea3bac93322aa2ebc4a9855708e61dd25d9c66502b2330a5d7c84b12660d5410580190742009420980b704ce03843868813208a19945d789570d7e372424e8dca975f0e841d3929a92672ecc5fb895708fe2ebc281893312a614bc4ab81ff10fa1d8438684f297ef14a45d74bf587420e9c3798edb0e7a41140ac866509952ebe5d985031266254c0ff895f0ae21ee43798edb0e7a243c8228b2d02b202c420c88ed0c321d3c23f89570a5a19945d74bb38a0624cc4a981ff12b6148c4af85710f721bcc76d873d121e411459681590162106447686650c321d3c24c89570a422ebe43e84bd054e24a25d6c583195a2fca499cbad08ba24cc5d98bf312be15c49488baf0f72156c379895709421cf25f9c5830aee15f46578f009767117429f8baf12be160c6564baf87420e9c2b892910f721994379873d02b212842658956926724cc5d6c3a10eea155c4af907b0ae124ce499895f0b061bda499c45d074215d494887b90cca1bcc76d873d121e2cb40ac80b10c321ab44ab910112520b64181835d11d9200e29b8eea8fb318149384775874a0e848f384390c3202c43b9ccf11659127624d849d19851bde1d08e588dcf0e941d083a70ab6130c7d384390cca18640588f448c0b3b6c37983a1208a1cf43328159093e13244ab45fd86b641922f6c5591f5e17a62b2858889cb13947398e6907c639722dac52d099113962728e6b07ce396a272c3f907c2397a25ac5550b0d129e01f83b2884f17ec35042fda062319213acfa50a5509a63ea901684cb34840f5cff70fb104962fb8640823f3cac8e84089889a1e42043cca708a23042042cca104ca0e8464840098fd61fbc3e286ed001202f2033c7e10cae2fd2030c0610ded00b62f68ff7005a325a032c6a90d4e0e8c2fe405d861631da016c065005a2f02017c63b16a500b665085ed005a09cc95d402d87d60174213802d19da3404684802f04aa093c04280330fa61f5c794831504ea021c2098117024a047c5f98fbd183100b621383eb0bce00b401980df01122ecc13481db00cd02262e18033005e0bf440180df00660fac2f381db175a019e04287d30fa23ca43b78c7504ea181423f84a7080a428a017c5db0d4e19fc24980851e3231d2016c4271a4a00b40e681e103b6075468b8c4318d212ec7a9402d884e34941f585e700ba00b40338604805b1dd43b986e70fae022401685b5005e2fdc68e8c4305fa0452033c4271a4a17b41f5805d00ce31a41858d291ffe345c25a8bf70b221f5c18a8089005e310c17e81ea896b0fac830802c80cf13540338d170d2a34a2213cc9119060fac2f3805d073600cc06f8c7504ea125c81487d10fae1dbc18a86050bd2021c25a8c8b190e0754092811f175e10142e086650f2a1e443a786d90efa1edc3c484e5084e15bc87386810cae182c34e87c50d7e02ac3378932990717041f58fc898eb170c1fb900a8fb31aa41a183390bea438416186408bdb019414245e987ee430a134c5c321bd090668383e71a090196032827b067e0ce41864065a31209ec0328241194109961ee8c9684830ce419f830f0482098c34792ba84c7098c1ee83e71a2d098e69a83f31a1d090612086971a9109062f483dd07c61a3c95d8cd70d2a40143ec85bf0b824adc6a981138e3e35a2032c2690226019469c411384d24afc089827b200a338a032c27b04d233e495f811319c6019463a82411ac217b4159826484830f5c12040658d5201948548ff90bc2098c66d8d6084d309ec19c833f061a09ec13491890bd109a695f8113214e09a413d8c82a3130cfc19c827b07ae0c3a853d2c307ae09ec64b80691905090685383a30d521a9c12085f5231216ea961c33f067209ec18752c18bea190295fc7d10b22328295ec5f30c814aee35486a704820e842ee85ba99b70aac32045e98bce17a466d52b99a7a1c7c69852b78b861704692405580d2015295ac7d91fe54ace2ec8edca5630d6c10c40558bd20152957c3691ef94ab6079846924654aae3ab875d25531bcc76d8785254f066482252a582c61cf4792929ca54715941bb8232a543034c21d529f80d6027294ec5050ae13b361b58ecd1f85) (ReplayFast.packedGroup 6 0x3dea5fad2751db223d24bbc97710f924a6494917312ad2ebe67183a30742393c72d83dd1cd525de286895a92e30d34957496d87422ebc72c44bb86c212ea4afc0391129254e1f58d9a929f41d42b749378f061ef248fc50d23aa49d248bcf790705240e230857291ff062c69448d3872624ea459c949078e24ea444c2030abe3c02439c4691081217623488468eeb118423289528e871a04385c37b036642ba2dcc67b0a5a2ffa25dc0d11e0910860bf852d19e10ed61d183a70a4e159c3854027804e1dd449b83b5230e093c48143b5804e3f144a78873126e0d3c2db85b10b5216e41da891f11fe0b645cd86650cf614c44b488d30f6a1aba1dac027126e21cc01c88b30f7e09ac1bc85310d223d9217bc3a5074218ac4b6402792060b941da8027003231dc4b8849305ee1d0c0c79225097610823a1c3a3074237e46fb89171bfd12ee1b0855d071212ec43942f798ee3f144a7888906320b941a783b517ea108433282f70e8620346aa4421876a0e8c1d084211bf237dc4bb8dfe8843217444483a300420e84210901f12be020c6c38d8507ba362a4b8c2e5076a16a401380190b7225c433f81950cde38025fac2e51f8a253c2d485b91a42026c153895f12e219fc3378bf49a43240c1728fc5129e0ed4013801911120c64687818f1be9343e013801906c2343a21cc3a50742157c23b80d30871343e0689225032a0862153c52d054d32e61d58e4e876b0ed4690497787ba257a1dac3b50aba25c44bb888902ca24dc1af877502b2343a1dac9771112056465c815920b2253c4bb888907420e9c67884cb1a521a644af893706320ed269cc20108fe300493a4d2987420e9c2ae926a9a4300e44594d0f843203444814cb992e2059465c4cf98abe034c1104cf187420e9c6dc4cdb86be459265ccbe5126d32561ab9164990f157c8d24977990e026c37b895f0a4e25dc1d183a1192a0f1c7264c958dee257c296897109422fd434c8bae991f0f7c6c54bf587460e846c68bf51cc5321e3ba8c778dee14b44b8895f0b5216e4172867f0cde0e8c1d08e571cc60f7473f4bf587be395a382c7051df12fce1e38e66975f0e8c73383dd1d012eb61b78f708def15ec1538fc512750a9e15386f692db157c06e843e8def1bdc2bd89288def08e42bd83a1074e257c01c882711461bdc425895712cb1ee4442cedb22e521ce2bd895e909725b42b842a785b2209c01c82390af60e9c4af88a30dca2ed44b68665054d209e1d1927e8ed311bc2b947018e0215b23b3c40508c6449a302c60511451d1633f86a48e571cac444850f12ed1cae285851711091c8e1bb90d28e4300e444f470b836a13e237bc17f1b7115ee2bd870b07ce1bdc1d08e528e170e8437b83a31c991bde2bd83db07e60e8c72f46ed8aca17b62ac85888b9b0df48ee45ab927e0eac4a145958a6e0e222bfc41308f515ee1d08e510af60f74739457b87463972210c02700320e841d38421032915e681a84a489cb496c1f483ff07ea3a72224c3db07ce367a210c4c30aba063a1eac3f31b4d0e361b9838d06ae45cc44d43b587460e8463b42a78ae21e846aa423b86fa3b7a11cc1ed007208e42ac88a2847308ec35f8e710746399c153803903da08e41d283a70aa615944618449088e3fb2153c6bf195d08ee01c81ed0472228c47683611d9208ec1a1802d195e1924150423b83da11e4425855917e600841d283a70476154c2f685651bc203cc46142398406228a0f6c3a3074207b201cc3a30742181401c81ed83da0a9c11c83d5192a0f645d642a78746325c1ee8ca0847308e41d283a704760a9c2bc857f0aa50a9e1d184e484770e941d3857b0b02154a11cc1ed0746399c66d83db175a39e20f6c6f707460e846488e591c9a323c1f08bf51ca100e61d08039074639343028ced1ca60f9c21085750f721bcc39e83eb1b0a394472783b51db62cb482286650472390c0f68e0f0e8a38ac178815904f6456418288e08473186401a815901620e841d18e4d072e008400c809d027638d46ea8063013e173411c86d102ba056c43982a710d108e611d82390b2910861da803907420e8c726860519da394c1f58d851c9e0e5c41384210eea04ec71a8dd500c6027c04d88890b9a1bb46fb80350b551bb630283a100720e8c7268e5307d636141f38e5108421dd404d8937076a02c41058cb909761c2a2e6c72b0e463fcc86685959c5609ec711442180720e841d18e4d0c0a394c1f38e5107d6361410582e5220225c42ca84211bed1656013801903de063a210c1610a5a22221dac03907420e8c726860519da394c1f38e5107d636147278021121e36ec379870d027a1ee4409901f0aea41146fb877505e2390a01cc60519da008439083df07b60f747358e731b16392c01c80b1027a243c80f86f30e1a37fc3dc88130aea411417887748073181439083dd19da39ac1ed8e7307be362c7258e81004e008400c80251b8600e42108595203e3c6c04e8dff1c2e07340a583b50f7215d43ba89652202321c4b843b5975e41c43b483b48b2b181439083dd19da0f7c6c58e6b0276377471e8e811b86108401c83db004e008400c80250b2a1bb43b383b50f7215d423b8964876b3b6c5d790450b9a0ed2210c4210c9239ea390c605074633b472d8e5f1cce0fdc6c383f31cba0e8c34b86991cca391473186570bca)) (q (ReplayFast.packedGroup 6 0x453c3db405980b201a20fec8910e41016601c81fd0a0615ec45181fd0a06016463b82ed03f9016602c81fd0cf60bb202cc66503fa140c2bd887d05ee0d3c6aa881110261e143af82f700b215cc1b58383063221ca17bc1fd0a0600e44488879113e143428989491286359c63b89250cca0d4c35788110f0a0bdc2b941fd80722244411889f040615c43db87b9102a3b6c0fe853d0aba250c8b9892511ce224477e8dfe85ef0164448885c83fb22444118059108e21e41d18021003207f404e893b1166020c6c341fd912215c43dc877f0f6e3b5c01c889f00b2211c41588e704063c04448836105ee24fc0fe872b01622eea415c8910ace425445f4823807215ac02c839706d621a4411882b105e0d3c2b88f710aa21ee43e186810bd63b6c3af8d550d620e0c33286570c16171c18c900f10821fd447f86870d42133c298486990de21a444a88db06d60d3c2b885510f861a043af8383063209ac1bc8f6511c121be1b58895059e15c43dc87c31db61d7c44d886f069e355435883830cca186418c842f120d226e0199142912b0dac5ff48618f6e209640a852a8eeb15c47bc8df68dd741ac3dc4605820a0df479945ab86960c641c1453388963dc2280c63b1ee112ae1be9106874f1a448d843a5869e3f6a042d22b1fb60ad47b840598dd608e401380590c0a15ec281889108721dd40428943127e16ac2b688af0f720d840688d0f0efe1e6410c8159094a12ac29986650846186421740858472009c302857b0dd610e43ba85030ada1edc40a896d175e1924042886909763582042c6050472009c02c857b0a621bac21c87750a0615b43db881522ee0dac35d87b91db6133c1d280850bd60e5c1a786af0d62195c30585c70d0e14ac3fa8825201d0e9611c80270c0a15ec37584390eea140c2b687c30ebe0dac687834f112a0e0a042c6050472009c2bd80590a621bac21c8775010a140c2b687b7102a45dc3408ed704060e8c1d383a50a6e140411d819b1d8a3bf445c43a58c0a08e4013857b00b214c437584390eea0214281856d0f6e20548bb868104060e94273909e8dd708e4013803900b218142bd85310a060e8c1d283a1115625b42b886970f6e1ee43758baf010a205476d847712be15848b984e7213e226a02cc60512da18142bd851f10c248942ae87bf07420e9c34c84cb02b20164457c89111cd016611c80270c0a15ec2818ce30aea1eec27a80190b52097c434805903ce225618c88e090c300e411c80270c0a15ec28188910066227c457886119c615d43db8ed7102a49d44468e0f112918160348891127625dc461860508721dd42b992330f6e03ec4898cf311d925de700856712ee0dac0198f710c76244c707c105238d380610280330476244c1b586050c76329c7b88f010aba0bb26ffc52b121937de1a687d8856303ac158495f8a56257a6eccdd91cde114472d4bbb8c322eea6e4c373215d0ac615882b6912322446e1c3592261224601c88d311210bb6281857b05d936fe1b8859c9b7344ac77248958a5622526b0c52b10dd35768649130906700844194ced8dae1ac2631c78512af11a42b948d386b644c2043c087192d229e1b7863b01ea4472419d01f07111cae1a18d5c8c870f8c1fe8d988be31afc2c545c39f1a048c1c245b788fe05948bf438b98c605120fec021006e3c041988343005a0a7a019c03300d308e40134033806601a41c5863111a616dc93385731b7224fc3db81fd218a3cac07590e68b6f499c423438b87160ddc03488d30b8600cc2db85a90be21cac32183910c5d1cae012801901c20e846b08039114d17c61c585b186ee436a1c5c06911a600cc318883306b63dcc1b2838a864f07fc19342ed92ae144c43e406980d2234c2b586310b620bb46dc837d19da17c42b3872b12ed36e69338f7306e222fa2d8c5b70b6219046dc85fd8d8217f26dcc63111a600cc9338db90b8616dc2d88019004a3dcc1b88d290c8204140a2904701cd36e601988d30c623dcc2b9837106de07f445f890d1a43041486245f191a600cc318856d0f6e07f440a85671a410b5604d828480d3234c31892670b6216dc3208db905820aac08b88d30b860e8c72d8e391c5e01a42f882d49b73170c91145ab8b5624ea6a4c93b0a4e15ea469c0330ee920de0ca82208d370d6c1c741fd8c621edc3dc88151e561aec35a832306d624fc4a4840503fa114a2e1c6470b8625b446945c388ba18c4933438d8d021a6a176c5b70b62190202ac56b08f500ce41b84130b6e16c41d183a507420e346df92410c863a947588ebd1a92179c2e18db91c4e0bb40198daf04f6190474582ab00a936fe1c688370c8e16c42db86410bfa191c3188f7306d625b449d438d807236fc41b8631074a0e847b98573063a0dac3dc889f1db61ac430c8fa711561b041c64dbf8c8e00e44b688a29b1b36846c68da89b73170c01f82ec906f0e941d0845d106e490401c8db89b7703ac7f64db988ca228a11dc105047533b60828ede906f33b43158891087211a441b4d9ba44246626c6c3dd1b6935a61b383849ac3393c6df8e6c9abb00b41504d4987460e847528eb107ba3af2690cf7123323482042c3a3010934a601c888c9893058c6244d2186d622fa678c4970e9d302e016834306620a82419cf730ae60c741b887b91066223460588c698ef15748154bff869e) (q (ReplayFast.packedGroup 6 0x647d4407d803216ea014c0190051015e7a785ad0821002600486708063212c0168287006209ac7fb806f00fa026c02b88031f82021a03ec06f00623fdc02b88030af6325c65384471935015e13580de807f2c2407d8ac2806300b40188caf0d3200fc65080571fee01f206fc6a90249015e6578ca100621a6441186970c8e015c30087d31eaa00b41248c7e80fb325c1f18c9a80cb11fc8bf405d808e0ef202bc5e50bc635ba018c84b1fee00c201fc83318fd00c600c8057007e01944258243194200b4354854f0d4e151429e854b006240bc2f3807d0bf616ec2de8fd50fa21dbc818805c80fb00642a5854f005a151429e902f00fa090c35486a709ee1a842ec8fa90b763324137812080fb00b426984d519a201761858c5e80630064425803f04861aa435380310bb209cc2dd4059904a201a018c019109600fc12186a90d4e00c42ea84270b7500c665085c51096015c03280311a7a179c7ea87d10ede1a84818805c806300b419f8331060232842e2884b00ae00fc032807d105e20ac2f38fd500a21f4c3e887d71eaa1dbc18a90492062322c00c824305de00c46038c7917b601e40a781e90052016404e407d805a0cfc198830100ca1cac58c4057807e0194650802d1982341c2e281131a6a3f543e98f551f1231347748841049100fe032884b194200fc68b8ff7005a33042e282411a6900fe0328ca1195e044c3658c91007e34142f385c501be3f541548bc70fa61f4461f80570ede0bf201fc5c521d600fc13180df1a8601f40f542638b8a2f3c120c5c91fa900fe01f8c9683d71f4c79686931a8900fe84990eb0b8a1a9c2f385d11faa0b943e987d11e521dbc2539031092607ac62a86930cfe174c01f41eb98b6015e0a781e90086015a089cff7109500fe6298c570bca00fa032c84b1942215c6578ca110960194332802d0b82044c66088411fee34d42f39083005a0924660411380ca199401685c107fe0f9c1fc8ff7197a211c5e78d310e3e34f43238d410bc620143e98f550491019612181131a0e090468483f300ca176468041138b52214412185e107ce0fe41f981eb10ba044c13280652572098a132c5d90ba63472089cd53022634920f5c3f307ce090c434806504ca17640f58d6a90d3006435486a704c6350c6a085d91f5121762f083e7005a178c7fb82631a8632f47748c47100a3d647c445e19ab6178442bcff704c5178600c802d1982171412186a90d4e176477485bb189a178484245a984860ffc1f583f71ab634d42d48d1690a3090c5ea8bdb07ce0fcc5e785a91795212e016827e908f21041f3882e9083341c1778d5a9067322c1778ca8905f350c1778d04905700b44158cb7199a0bc461c482b9f320bbc1798c3e904f027402182208117022c3434823805a17142e08ccc90071b2c6538ca10e4a2fa2390c9b501e62b0237bc2c10c811b2e0168c7e8b931f4c03ecf5500f900fe2e4803f185516a62ec80648af704f46144439808601b40f4809c88430da41a682130de649bc67d43b586322fd21d1c4870a3a130a107c163041d0e5e6108ed919690a9e00c82a50542029c7a340cf8032030c06742398032032c78641fd9c1a360c0e78df480b302fc0c74027a48e009a00bc019002e00da01cc0151fd1009e5cb8b990a12294a010c52b1daa3e0200cc0190f6e008411c802700b200e445184210ae2212c281882680671b2c7634019874601640198239004e20548bb86811dae0064762819b1f0a0dac11482010d7600844ad84d7021b1374012c44f20ed006600c88c30043006402c857b0a4e14b401080250f6e04344678d290032232c21c81fd118d043602c8033004a1edc40a917706d61aec3dc8edb1dae07341cb820104523b1402f834f1aaa1ac432b85c7089e002c26e8790804b01642bd852d0a4e08e44258026804308e40138465054e0ed402c857b0a4e006446783a30042009408683c71bad0ed600c80590af614b44658527119e11fc11c802700660dac28185750f6e205435d87b9074615a4227845103fa1e448f588c71762222444642a78472009c2bd85030aea1edc02c852d0a4e00cc1b58ed70472009c1148201102a1aec8eb844f10a246cc42b4019803200cc1538058874311a47be401980b200641da8239004e06cc019884b0f6e20544af917705ef1a048d8401980b21bdc02c8eeb0472009c02c85030ae21ee476d82f712da1a645d783a10b52006429b872111ba097c8c347218a6e08e401385030ae21ee476d82f712da1a5c5d7869907421c842d4801908f63b2c12f82871e3649ec419472180b200841958eeb23c614dc10f8389027207bc8ec8fc0874308e402c907f1dea465c5da853706663b7c09c847a85ef016449488031de907f623f83a307420eac1e38d0b22e100ce4488059006622fc1b88201127615ec29780270a5a250c293894908fe140c83b91cd089e3dc2019c059112224ec2bd852f004e14b44a1803308ca0e543db881523c614ac082890c83db04148f14033912201640198d49129100ce448884703fa0bdc4a18721117e0dc40f68027006614148e691cb0aa203ac078819b0d0243044864721912201641da894903da009c0fe85050ae21ee476d8eeb0a6e3bd48b9892485ef108402c408988fe15b43db88150f3a1ae435a84e1064602220f6c89103da24ea176c57300d3) (ReplayFast.packedGroup 6 0x35162b391409a87094c1434d418b5208da69eccfb146934d608482369a630b646968efb005134a6145832b05be0a84782804b00510b161bc826b058a0cec6584d259a4a3aac1ef8eb69a4b0fdc1f58e9e8997157409084ca9923324453642b39dae20541594d1d8ed23c946034d17873a0e7c3a74d0f86f246b2685d17310221e144bb4d09880a08a438887150efe1bc436d8425025a0f7c22a4d07847241a40574d058aca34062e88232991332241094cfb86de11a44254cbb86ce0b3c7be48db91b62dea0c7c029031e065406292188ffb0d8410f47a78a5e17a228cc5190f4e1ff25bbcb771976281c0b58a56997705840b28ab096ef2a6c521816316ed198e3318fb10a72152421e90ca97ab43a465d47d3a1d21f4a448d0e9112120be874882e8e5743a4395487da1d221f2153d0e9054d08e68748238819f43a40674019a1d20062349d0e90d2519fe874867e8bcb43a42f245e1a1d217822e9d0e90ba5174687485d08b9343a42e445c5a1d217122e0d0e90b8116f687485bc8b7743a42dd45a9a1d216a226ad0e909a9129e87484a6884f43a42134315a1d20c5217ed0e905f90996874826484c743a41314249a1d20922121d0e9048509068748240978743a45e141eba1d207aa0f4d0e903d104968748124824343a40904113a1d2044a154d0e9055101f6874807c805343a401445878aae161c2a185cf01a6457c5ea4cf7880a334a670c61919c1338e10c821b06521f9629b82328ddf1bbc3f24cd786be0ec2668c5630a461c72494c8151dae24a2666d13522e533267d185528be3159423985f0924b3b5c40a89251fc13306243851d09f52f861298be08c23194c3088654997b1afc8894cbb8212041c01485d1215932de142804504fd1b1e0a5805f0d8d16562ca8232995f0b7c8cf47ef8fbe1fba654c68b05c20c42653c0111ea132862398fca993f121c8f9476f846208bc29b876e99370efc1e0842d085212b42a94c97829607440d44c91a2e629d25f3cbe70979322e1b5913e98ff05ac03247d78fae23b67fb88ec98fb0d3463e88f503b2077c93b8ec498fb0d343aa87571dae1bcc76281d31df131e61b485ab0eaa1d7476b88150f0a31de114857308964662637c47725411b2e28286ca876b0d2c1da444987d211222dfc5bf202d20161f78cd68bc7178c4024bb18aaa2ec243cc56710f121ce00a8872874715541d1457b866a15ea60bc625182d319e1aa90bc8b77035c2dd431597c60c52131c37904c5318e1a8905c8b7b0de42de4053a476014a33fc35f0cfd1106296844098c31efc924457b868615ea62fc17f188931761458c08922f245c2b84c5b8d8a41ba62bc6c521ad315606a8d3698a701648ff4c4d86a61ac2625c3a90f6531061b58fa0856f331c3ab42b39f1a0ad48cc42b185620adc6ef82b31b9d30fe3798c398f72255a4b8c34d06d225c41c2811d18f930ae1a68cd8984f0dac7be4c0786a2099a5ffc4ad1f452ff62928d4c97eb19141634bed8cda19a42d04be78de61ee44374bdd8ae22f6e26b8770975f142c2b846958cca2eba2c2d19d0b090c1634a830497b31a044734bd588ea18225e7c30117660bfa483c3c71d3d1c7635f871c864318648ff42f5920e0c8417a4bcb9f660e0a5e3cf8d200246625ddc19b09c52ec62b1851d0b092ebe0ac8edc92ef144c2b8496d98c61d724afc8150e960abc35d495b8c6219424a4c4770291250e35f86ec927f11446ea46098aae182249dc0f31bc124a6113892583360c4c489c6810ee124361b58907a2e63bdc2d548ff8aaa14a42c248ed8376133213ec09904a209f2473c26b1ec9238623089ac91b702ac4f748d788923662122c2c9048a16a2467c01b00220382465c8d7044d16e62dc8f571a95231e05b8fa09187159435448bf86d20b3c6428cb491730df477748b388ce0f1c22c48af98ce1c0a455c369069a206440f88210de61c5c3af82131f1a046c1c248a388e215d244fc1a10a1a472a44dc37d020a08ba448c37d105d22361d58e588e1f42543878956911301648b9476784021d9a43ecedf1c7e109a43cc48f037e13ea439c023003a091a437c50d0ae1111e1e384008887110c223874f10321ad2434c34f22ae0e1236bc6d722e51c6e8dd871b0b3921761e384e28e0b0d343828df690af1bcc76d90bc90a3131c5ec84c2846b159411a484b8c763dca423c2cf1b8d21061b58833869643fa417c5651dde0064119482b8ab2444a412c6f31db61cf477f86ae9047026c0fd4803a50a3e023f9c36b0aa11c6e3cd8712811742c432b808b0e351f5e34881bb1f091f4e053804900311f2676f876f8652087a395c5ad05b216bc2d182628e4f01dc7a846e19032207c3798717045205b639e816d121d1b5635f86528d9711fc27146a98aae11d42c5401980323b82349c01918dd19fe00c9262848f006412346738032309a2f3c0191895179600c8c5c8bc3006464f45d3803219ca2e8c0191f99172600c87f28b8b00648f745c1803247f22dec0191fcd16ee00c8cba8b530064630457b8032310226ac01919ed129e00c8d4e884f00643e4431580321b5217ec0190e4d04a600c8128855300643704265803245ea131c01917f9092600c8bdc848700645f6424180322f9a0f5c01923d907a600c8f34824b00648fa412180323cda089c01922cd037e00c8fac810f)))) (q (q (ReplayFast.packedGroup 6 0x1ccc4894911823a14a448888bd06e210b408e894703fe0e7c1ce83550e9e14d4388870d0b3a21dc7f0916f1df1244e8b58844922314a42b2871c914f0dc40ff839f073a1d3c29a8d6f10321c340cd84bd1262244c6e4442d8a4610b2354c39f07360e740798d4e8b1f4664236c44b1f1910b62168563023a163c21685632346047449c8559113a4554422846d1265163e38e893c885b0e6421684130b1e1b0c73c8e5922120ef4740804707fe363a2c7c58f073a23ac35483590d8a212483288a71221163e22e858e92a311e4416493387320e7463a45d9881601f2216c6c30ac60e6473c8e590b1244242c6842d07763ddc4b085d91c06127c742487f86e2377a41dc0b108491aa6361913a8d2b0e7c1cd8e108be303f40908c868bdb3b6c379873d0d2a41122c3c5631981146616c8cb0842307a401483b90989047608e916b042113e69008586842304742f68479042214642ab91bd0be213e4354883b092638d241dc5f108f214642ab91bd04221aa48ba88c88be337fc28cc479042214644a888a50be223142b284b51266258225ac529096917c610885190be22292354ce6d0be308041cf839d0f223a3c3818f8e8bdb047428c887f08ea155c108885f03fe0e7c1ce85f110ca1e443a787030e22497c8e18f8c842314641cf821110fe321c1d8815906be21c48aa85030a5245fc4404211842213e62819154842345d42ac8479237a146427c85ed12c6084446245ed8ab211e40698c870d7e470435444f988f2392a08ec11d09f21afc2918529194d13e62ab85f1023a148c08e85030a5e13e441488310422215227cc11d0a5e1afc23985ed09f238e44ac45ed8a060e7c1ce84f9040208443a787111a8d13e61cd88c110ca020c2338eb1208636ba08ec83b023a1afc27c85e988e6163227cc51912a2213443f896309f215544b085071cdd13e628c89510d7e1e9c71c88c4823b146408e85630d7e1c742f688a4823b146441d84f90ac61c741b5834f109a231408e8d2a89f3158c35f871d10fe17a40da853909f613e42fc904e907736ac2b285190d7e1c744a88e8b12c620ec28a8c9f12c120ee28c884d12a2020c0e6883a9d1714642b2871d109a254404186bf039a143c41d4dab8a3236ac424884d10621c742b18e8b10a936ae28c8dab194225426d5c1cd0a32020c2338d2b118a11cc38e8dab0ac6143c466483b87320e6c41d4dab87320e6c6d54e978062154a74acf2b08a538e61b484671bbd36ae6d58ead1c723a82737c399073639747288e57879e3d442d18011077d390e1df83a297bf3ddc8679292907736cc7548e391d69146628c84931cae20ec721845d08f23a544608e6f10622f7c4454e95873e0e6c1ce82010e9e1e24747882901e61152747c34f073a0e7c100878f10221abc1b5874f0e221d742cd85930b3a16ac6a9808d811a19c2721ce431f953a2e28782109077395c28c883b236a3cf405888b707320e7c1ce82010f261e0c212845f11d520ee7478e8b10753a3e721888b11424554100839d073e1e4c3c1874f0e221e3c3ae8399105a11b474a483b86d60e7c1ce81ff1cde38f46b7878f0e9e14d40cd881f10221d74388870d23321dc48228fc31f1a349c7638681056a0bc441d909f107d351e84a886497bf395c28c846d06d62f7c6ef886497bf020c35f8bde9a570da46ef4bdf822e2f7c3df836b073e13cc38c875f212a16ac45d4bdf87320e6c6a38d2b1c722f7a2fcc5f9061139ee3af8df69caf159428c85551c86468a70bc39f073a385a448c3611d9203141c480d71121146628c8e4308261afc1cc839b1d523ad41de83bb0022427260cc399073e45cc3378f968a33146473d8c190a0e145474585651c861afc37685890a723a5c72b88551d1e20a274bc85f115a3a3e8f081b51cff3f9427c868d0611306674588490d7e390c376858d1142117460c4e7b8a32390c73d9155109d39ee4aa8e431cae250c45445199cf61464464895506d6390c8aa8e7e8a3314647474e959f1a109408d8fc28a330e741cf8e9504021e443be85591c8615ac1cc86bf0b1a444c22e842501623b2447d85070a12146274ac5591182141c35f911311993a3e7218e8b1d1e3a54737ce6f11813a561a681ff06d60e7c1ce87911ade1c0c0cd8ec71f16349c0ac81f510513a3e1cf839d111620b4100874f0e224252745ce4322a939fe427846d1bbf03cc6ef4e7b8d7e390c73c4e6f9cae20c2736c8ad0422217a732cd1721a138d64458e3510c9395e2368c189c971afc6fa4e438a52148c20986bf194f0e641cd8e67194e396271ec201073e0e748d4923e9c73011c038809c842335241089274994f329c1de4381869a0c641c084bc926714544994e35919224ce1cc839f02c624cc7c74e2f816e421c3b94e2b8c32192a711c2d912d1385e88b852a9c23345c3cf84e29c1f1e642524e018d8a0e426ffc5570be137d62b285590b1530661cc839d1832349a6efc39b073a3d0c1144dcf87360e7423184549ac308041cf839d0a121d3c6b04d6f84020e7c1ce85350e32089a6b5c7130db235226b0c79f1a9114661b48201073e0e743a7851910321c4490191768a3308041cf839d0e9e14646a94d5b859e34ca6a9c59b0b2e20643438770823b08041cf839d0a6a1c643868229023a084a6a7d0f70f25353688a87949a930e7c1cd81a109c5) (ReplayFast.packedGroup 6 0x237a447cd130f6d21f605d887d11a20804447896f085a41fc49a488f8176317c480487d817641fc9008935183225bc0bf821d10e346d419580c719aa172401483290a5a348c11747bb86fa16a4117442d87320e7c1ce866f1a990c1e183885f073e0e6c216868109c21b643dd80bb0ae2221a436c0eb08b510b605d888707320e7c1cd842d11023064438835f10da066c365879f0f32129425181590cca4592436c2d90176221c188837b10cb179c432442d8176221c1cf839b0f7e21c41a988d310ee0dac2b88f7b19da3dc43db86190f3a138c0cd86310176221c2f3886506f60e6c21691ad10da0c4418982b51fee0cac19d82df04e2219c1538c1c90ab21241bd855d045e3b7c0de85430472341c34d48498202476a216c0bb085a221a2f3c39f073a10061009076860f179c0d08849060e206c340840090370e7c1cd84e111521b64191881a88032274445837b03363572183c5e7060e133c20047a3869e1e8a424c4cf060e179c0d088d3109210061cc839f073a0d3c83b87a30802323464e81d1097230c2424c19b117a0dec117839f07360e7483b8727192520ee1a583190f470e7c1ce8917064641da3cac31106260b7c13880288f0f0e44464477987320e7423787778ae224dc21245e7860e0e6c1cf84e30db21eec2b84307860e02ec45885e712dd1a6e09090188be3150c68345e9820217c22f3c0bb0bce3b2c48045e781761efc49a855d07320e744b3869b10b617a423185e7129a3c8405884250efa250c23d8d108d3702ec91289008bd302ec4b387bf126a15741cc839d08c6179c4a68f2120b202c425c84250efa32744a145e781760e641ce836b0b5624043ab87fd0efe20ea2abc35b06ee21f2183c0bb1ac2155c45888d10bd20c1c34d885a860f02ec3bb87790a6e14f41838423983224d2183c49321960e641cf835f24863eec2118797094a0564183821906660cec05f8e3f0bcd108e26784228ef302ec46e89008eef02ec34d885b07620d7c2db89348d37124c26780bb07320e7c20080ab128624d43cb8165094917a6267849301760e642988e508aaf10b424984cf080110b61cf839d20ed108e4a18401817614c464e439186ee1f9482c411d87360e7423480f50ade1e1c22a40bb817621241cc839f085a0e440ff89430f2e047420085070d2a1294251819b02b205ac33292a3192a22ea200c0bb10922304951819b0d2a1424897887a823b21241c881ff12861c0c3bc80bb023a416c8c98926823b0e441b8842d109207fc68b87110b3a250c3cb8777041604741cc839f0736141c200869511521294040819b0d0205640f88556872310b43bc80bb10920e4421188a10a0e17a411188a708e64a3a2f4c8a101760e7444585e9116a230c3d180eb105a1b6c66944238ef21a6a1c8c77907221a6c4524391885a02ec4248399073e0e4410084230efa1e043ce879b0bd2156462d90591182056428384a48bd302ec424839f07362284445850717764a8a211c779023a02ec1cc839d084a02c487a888f21ae222a1c8c779023a02ec1cc839d12861df421184250c3202c487a888f06b242241c8442d885a2154456842d0176316c46682010ab241640ac90f501621de408e884907320e7c1ce87950f261e6c3c184a5084a140c2f4896290ab1de408e80bb085a0e6c1ce81ff1a2e1e2422a845301d618c431d891906ea3ce483247798d8602ea08ec0bb0d861174216811d12b2244421689590b1a140c2ac88551141047622e811d0b16159448887788d371a6c05d49118b1615942c6850301764a3c42a869b114f222c499885e90ab02ec0ff88a90d2a0dcc1c78681033643223bcc45d017610b4466846708be21544b18f23115a229c488411d88ba1634281811c8aaf02ec424885f02d63724438411d8ab2155c08e845d017621242168399073e0e743ca879b094a1de40cd92a3122622b4445928f0342217a489c849073e0e641ce87950f36128c33284a502b202ec0b1816b251e32544384911a51e220a3bcc0bb109210b434a88ad251e058c441411d83fe117c45240bb823a02ec43b8779225e22f23bcc11d017621dc4898201085a251c42489390a0e0e641cf839b073a1d3c34a89430ef22442489c11d017621dc49c8467122524460cd879708021294040927280b7066c075805a817704742168947017622740ff884902c60e6449c8507073e1294488879692870e7c488c39d0f2102ee424842d023a251c49c850707320e7c48880bb1c1e1e7a05dc42d023a251c42489390a0e0e7c1cd8d4909c622f40cd8565017524462ac8849023a05640b28be5124522a61cf839b1cc92126488811d1092250444e811d085a251c2948939073a22a445e820122aa21140798cc119a522a629489429093244436188490aca316c88588a89093244436188490d36222a424c6c310924a3c34d845d12220e6c1ce8d2b08aa03cc4a84d2b8402330668b8788909324443618849194e46e44544ca78d861a6a424c45d06e2377c23c8201194e2124414850f03421a52653c6c3122210b4456896b18b614a4466858d06e211746ef913b10a92446761891092670dc46b5859c922307fc216811d127225044a38911117a159449988770a1e1a540cd80ba926715543d3c6bf0f4d24460ff842d023a251c1ce839f122224f429a870d0e9e1c441b8859d10ee)) (q (ReplayFast.packedGroup 6 0x16c2818007063e06d48ee91e1023a0ca41b2837d0722155c03b810f014e087c29c8fe50d021ae440c881f1db61e148b98957107d155e1cf839b073a13f434086b91032324c3a7446d814e07cc691804100510c7e2888503063e3bd429b853911820e7c1ce820106e21d3c40c87110f990c7e18f820111810c7e1cf839d0f22201c8b98926835305f484b9197047206e404781f2823b04748f0817b02de229a003c08b073e0e744aa800712821fe446482010f221edc006c4650ae5001e0e684cf001a001c1b591e5119235bc18f87ff204206a2192c63b1ff50c7e1cf839d04021d3c6a9408b80b6140c04585170a260c7c8f288c91d1e234c4a0431f873e0e7418f820106e21e443a787b710321c4463b431f863e0dac8f288d311790c7e18f832511810c7e243855d073e0e7423687550eae20543c88edb0d720c7c35786810cca131c0c488c1090e159c7fa833917ae07aa236c7bf124e16ac49c43398ace121c2ae820304623b7c3e481eb067240b2183c46d0d75022e433805b011620a491288810a2221ea045c503073e0e7423485730f6e1e4465586c1251621da02dc05b060e1bec3bb808b0aae47944324557873e0e7483b852719390bce1b0913c823b06d48ee91e119c60ccc1948101071248b411c408b8eee0e641cf839d0bce022c83b8571063e1ee476d86af023a3c8c6468c9d18c23d5c63d90b70aae30c417988ba823b15c43de877b07320e6c08e855710621b74460411d82b215e41cc839b191a327425c884f0dba2552045c11d1832124c1cc839f07360e7483b85710af21ef40ac877b0116248c1af8735108a1b7449c473587320ec464690cf0431022e1cf83990ae21ee43cc84a30cca1f0c3af839d20ee0c7c67683230aa23dc42bc8159092607342cd80050b2e1e8c44a808b0d0e1fd43fb87dd0e761e043bc87348f0315c43dc877f0f6e3cac1cc85930b32187c6e788f10f651cd666d87348ef3321c64690cb18f5047608e8781128104762ae85e70eee0e641cf839b073a41dc2b8831f0f7a33b43bd8781117a159c08e893d12721b7442280d30bd21f2208ec61911ca0d8408e9225108904763bc80b11e0a04744854781873e0e7483b831f0ae21ee476d86af064615442cd85970b2620ec80686708eef1ddc4988c1912d6179c46688fb06c208742d888831076251a3becf3d11f51dde1cf839d20ee15c418f87b91db61abc33287770f7e25aa3bbc35f0af205648b2473586d620fc2d588288af30e641cf85790ae11bee02d80bb12ea181c8f288d08d2b02ec18c8eeb110d181e1cf839d04021a5407586071f191a56100839f073a1a54318911723311a5605d8021238e24722abc56707320e6c39183772562029c1198693009a39442768e4c885b121c28f91f288471f4c119440187360e742294391836a149c0be81f4864b159c2ab4307817622c402d88ad073e0e741838325072210044454391905a22741cd839d0ace0ddc76f8d2101d60aec4494325817622c402d839f073a41dc2b887b71e5622b4100888b017622c423490c7034d0c1e05d88b10bce222c02d88ad060e217c41d8e2311310c1e2b38eea857718ec295878b08b5069e1cd839d08a9016e02d81a7113a0aec4458377060e206c34081b31ab90aee02d81a7113a080434a88a903361a041b98d5c834f02ec02d88b10bce02ec02d88b1064a069c15d875c864b016c05d88b10e6a0aee3c28570834f016c445830706d6206c34081b306f60c4c857826111320d2c0d3882d070a0b3c8d88892834f222c0d991e3113603ac449863b1c2e0c9415d405b860e21f4216842300b60e440d3884d08c20e641ce856d0f721bec41a41a7839a0e641ce81a7127a11bc2b687b911ca1bee3bf8361234210920d3c00d000e0e7c2c9859907360e741a785e70ae241dc3db87b906463cac3ce8edb1ef6138c35881a70df61f7430f846f0ef2046c22a43918176216c48080bb1e7a25bc05d8c19015624d202dc42301760e641ce92b10162016c42d896707221d4e2318424872302ec405896f07320e7c3c0879b094619943378c951269016e21192b10162202c1cc839d0efa016c42684610eed016e3c38469073e0e7402d87531189016e82c853707360e741c8837700b63b7a3c3d2b101621de23bec0b107320e7c1cd839d109e258423784250efa1e743c884e30402066c3c3442382fa05fc05d842302fe05ec1cc839f073a41dc1de8c8c8847108c4b747538402253a216c87d060e10b479e91b5017624042f387528d9706b40db8238885b0c1c43e842d0f3e05bc0bd815907320e7c47b84a50f2e1e74365875311bd1b2e0b7817b01761b2c45a88d08d9705f40b7817b02b20e6c365819b114a1dbe453876e91ef22d4464479f81761e7c4b7875304320d8447b479f8f3e237c05d8911843223ce1b0890091bf02ec46cc0d112011e7e1cf839b0ea6465c10c836111b21e7c271819b19c6306445d48d987320e7c3cc84a30cde237a3a9c0b1019602fc06888b70b92226c479839911b21ecc3a9852a918717241c8442d860e02ec21686cd0bce2402216c2010bce02ec4b7842d126917c610f8329114e08bc3e481b10be2172245ad1e3114f212407e8028914b0e7c464917f117521f6183887d0bce229462f88b710e305fc10e920110e122964528ecb11ed2296765907f1832) (q (ReplayFast.packedGroup 6 0x165e4e082bb1362081442089db0b2e129c4e74597938221044ed859386ba14ac6ab88188af314a438e439b97b245da1c6c2af13f6270415d8c5713610abe00282af10a627041c689e50736273c62e89f3120611843db87b924ce205476d86330c6e45dc6aa91ff0cae171c8078bc8873712341cd438d93820abc76589f312061edc40a852b071a273a2abc68108db18c4687439d99da33847b8438d8bfa0abe4e0899f055e0e7436089cf13ca11b41c6857288db1ee42ab87c28803092416442af933e270420089e508da15cc15787b90f86273c2abc6f31db61d7c826873d208a37dc1ae82f113b511b623689f308d627b2157c36b133e0d540ff8c2724ce15cc15787b70f721d2c3798edb22b2093c39e904505d6276a246c4610c76499a236c9c10c5610044f289ed08ca499c318864c8803270415d90d713610e7e9288570873b0dbc31d838d1ee50e6e76589f287331e84481438d88ca27b21b2d0b90d610c1e792890285770aec01089ce85773cbc4e0422d86f20b6467f4199902a0c1a0c5c33519fd043e38187b7100e243c6b185728177093c8c34033821e01f2003c09b02850016003839f073a07fc3c7881122f2001400380bb073e0e740ff90770a061b0435240098f72240a002c0bb000e0e7c1ce81ff20ee00cc1cc80bb000e0e7c1ce91eb0f7215cc0ff878f1022062c38687570b3e166c00285970b2616641a6836b07063b1c92f8385024e41146b1819905e20022019c033045a02ec003839f073a47ac3dc85730e2220642c788bc845b02ec003839f073a47ac0ff90770e2208b40cd81bb1d8a0d94466422d873e0e7405d800703161c34763815903fe41dc28181f48067001c05d839f073a07fc83b850303161c340d982bb113600cc00381ff04590aee1bd81b30176001c1cf839d23d61ee415d895710890aee05d8007073e0e748f587b90ae607fc3c7881103161c343ab8819069a0dac8bb83831d8e497c1c28681024e42bc41f82f11aa908b670b890a8317001c0ff839f073a14d20a7c68d0d1201f205dc0bb029e062c4b7414f8176053c4804215852217420a7c0bb029e221c0038fc5129a210449a82d90cf62e6a0c5c0bb1f8a2534003814f110e0d340ff839f073a419c7c5414f8176001c7e2894d06d607fc1cf839d0f1e207c35d814f0c7624720a7c0bb0c0e23447e2894d000e07fc1ce839f0f1e207c8bb86812165043e2468c4e80b70d9c6ad40078176001c02d818b12de043c4ba850712b9043e00380bb00b608b4443814f021e234410a86c1129908b605d8007031625bc08788d104020e7c1ce822d126a456c8b9422d8176001c458805b0a0606a4055885a829f02ec003810f11a2080402d8503073e0e740a7874f100e20641c9894d069e1abc1c68770842f1a0434f4215873a0e7c100874f0e223f840ec8e3c829f08044a1410f8176001c4588215122202ec00388b1042a062c4b7805b02b2053c1948335043e14dc29d810f126a05f40ba8187110e11b4284822d12ea02bc0f5414f82b202ec003814f129a062c4b788b1042a043c49a835f02fa05d40c3821f110e14dc76f8401114e216a0a7c007017622c410a818b12de0ddc9588f210a6e3b7c119814f02b202ec00388b1021e24d40c382ba842b02ec003818b12de22c402d821502b2085c1cd894d084625d428488871dea043c49a442386ee159c2118722873702ec003839b110e001c05d818b12de016c28489750ace22c420088df10b511b615d8230873702ec00388b1042a085c77a893502b2062c087896e842b001c05d88b1031625bc02d8503042a14e429b890101a2035c062885b0736253420088870b921f94118833302ae11b2200c0bb000e062c4b780ab126a1a5417a439b8176001c45880c501ae016c34988c312ea14244434215800e02ec45888f30711062e05d80071162062c44388f30439062e00380bb00b6062c2008974831702ec003818b11a2016c2818c9e834f026490680930051062e00380bb11620e6c0c58887042a46d40d3885a8317001c05d839f04020e6c4b384f30ebe062c458855d20b21efc4a6893506d216aa1cdc18b000e02ec458839b190e216a1cdc87f0176001c233895c842b080405d896708c61aa20d3c0bb000e2364458418b8176001c0c588d11162069c10a817f110e124c74791311299062e05d80071162069c10a818b02fe06240bb82bb23b6063c48042bb81760e6c1ce80eb0b520aec48e4339842a062419c87d3084e01dc6a244018a1e257215bc56703d608da0d3c0bb000e22c42ae87fd120103a615b85aa800f001c0748465114103a60038401115a15cc3db8f2b034e03ac40a8557000e0e7c1ce852b0f22224c10080e9111510062b987b71e56100431881a701d62054003855700b60e6c267857906460804445852b0d72224c34084d703660b3413c82771e6231aa2bccd170f71155e003885f00b6145c45040d9818e0364014439990ee145c49c4391869e0da42e18572821f0e641cf866f22e63e54254400780b6001c08783910a16155c79e88ea8aaf043c285850512a90e46286850b10f50d9628588c0863f321c069855f240205bc2f8410f821e0c7c4b5851112b10c7e3be8882821f145c4ac408b8f6e255a003c08b073e0e74003821d1e7a332c19483490cca477435788070f22080445b40078116) (ReplayFast.packedGroup 6 0xc1578067040a0df436386bf0e0e0dac18a4497996e2f5218ac28b106602345bf835d17c60c5461686230485023641981ff1a4e02dc20284630e061c243868773102a3cac3c88783102618742f791770cb610948228687092e0232383c36b0e0e1dde3aa8757102a3b6c35d90bb23fd1c1e2d584a715411b1e2ac88908263000c09886c7162504c60988003055e019c239862b0eee1c1c3638adb184a1afc38b881f12b646623bbc5651d961b1c54a88410eee2d223d5c61f0f3f1f7c3cf47778c5615e45b281630eee330a363c847055d04c603381310005001600286c68f5300145f646e1800a1b820b6c00502d91e8e0028bfa8e5b0014396400f800a003a369c0050da5002e002800a8f3f00143d4479d800a1eb23c7c005201d168600285a08e6300143d546d1800a1f121d9c0050da104c609882af166e2c4c167834f18421d5c3ad80f51db61bc43988083166104c61d982af0262211c5b041319a4e02dc384870d0de21e0c409813118361864420904516921dde332842e82630b3c0984763851a1742398c1331ac604aa1d9c2af07660e1c1d986bf055e04443c0893b15b50ece1d982f515710ece15783b3059e30843ad86f10e62307c0418ab28e633b2405881308e0f0da41b38ada87670bd454a438796c20e5c57f4003800629446e18a2e8007000c7618066848b19bc8d74003870e019c1578aab00062bc41228b9100422d4c594862b05161ddc38184bd121e2dc4058909a848b2bc4399870316523b5c1228cf316a509167c08af083c70df4102862b06ba0a2c5f1909b185a302c06d8249198a0912001c00308e62aac2b282af0d7e32842bc8503172a2e2c3b0816301061c0c383881509ea078c0cd852b08ce2d4c7058daf06fa34d480f400395560abc5c880050e661c3440990450cca02dc3b9861b0c3a1c1c27a87090f061c0c795881503fe2514231840509e617bc212847d0cb21eac3e283a9092e1d8c5ca87310aaa130c001815b029a140c85083b28ef3058c804438780ce329c1c3476b86e63802096cf8d21de04b21c3c38700ce2bc43b582af06e2309438b881f08e61e1c8cc476b870e019c3bc8af106e22e44157876b01e6118c202911d0f0f18c436a476b86e22e4422e8b8b01e630943b58d0916521c4405883611db63c146118619189a2dc23bccb91055e0e1c5788b5301e23e0438a86db005e439a3b5cb8b17222e5428a83ab0996181e8678f77102d132e72c85831ca10e1e0338c5b16520bd61b0804880cf0abc3038fc500ce299c5cc80ab170a0e1c17a8841157d0bd65cc8b3f01562e1418c82f517560df41a78361051631743e08ba908c610141b580e91ff616ac30c86310eae3c14122877f1db602c4062801d091610946aa83a90cca132a1c3c0671f8a2e645b482af14ce0e1c2338ba4870f02ac5c28319059e03d41c380831749019e7e28607055e019c5288cfb147a11a43b5413594b2144453140678c0e0abc0338469055e04d43b5c37d0ef11cee1a78c26826b0d3c1578135184e0b3c4ab836b0f721f0c76d875f1aaa1cec8ff413599762c4a033c0671f8a181c15787871652255c3de86f10f723b6c3bf87b71e5620541b082ab08d2251462e8b91080a0e6c5b8835322e61ac435786190c36187478280b10f6617bc002866917da1eb439f876b05a204d4041900a8bdf18dc35a85ef08a50e6e145836106fa08145f18c2d1a1a092416482450212041c1cd8cc48f0f1e2c15746a981ba34da1cdc53d0cfd019e7e282af00ce29445068a2f073628f44ab87b90f8641343af835d1bee41c4523439b869e0b3c613847114b1019e7e282af0c0e0e6c3c3806706fa1aa4234877992ae499c3db8631102a45dc34091ac8d531aa44ab84bd0ef21ee2033c78b0f1e30bc1aa836b19ca22547e18cd910d234cc289875503be171c40a8ffb202e019c8bb478f859e21045a4824f22b220643dc91770ae225dc34085031ece2d923c5ccfb16a51aa637987b90d5215c23c3caab0f0e2a5434ac4690d291e1e16788950a2e2aca1cdca870f0e0df4594884112ae2c7c3db881507351e1e67d8b128f0347443c5852a8efb09ac8554607855e3f143038a67160e2e640558b8506320d3c1b483971ff616ac5b486310eaa3b5c7c680eb238d1de66778b708d27405c3f786708c0f0abc7e286070e1e1a4a3bbc37922551a4e5788a1f159a0dac3498a771d962bfc2378695a31e499a349c8331aca2b9a344c0f1059e32ca303c2af0d121a5430386928d2b29441cb8a3c8c0f0dc434a8ecb0c0e2d4c5b0834f0ed21ee43e18edb0ebe3554358873b8b561cd63328619085e2d22303ccb5072e3b5c3038b908d2b1a545a98a950df710844b886dd8236049c919469586e203c41cb86a923991a4e15786950d251aa628b8b8a8d2b2c4c1cb8b288d270abc344ccfb15b5181e3db87688bcf0df445c8233035616a2024c55921e60e2402485e68be31afc885418786be43cc2ac8be5030e179e1bd8d05014e3bba2e1c37d036632a413c83110b3f0994694459b8c761184891459988c2165e202838d9f0203ec31d8f4085770d7412782d9179d0abe15d89b1055e27ec1c6899f0ab227041b08ec90712035c062837b105d12762ac87a6871b0e344f282bb13620abc4fd85650d7e165c4c5852f06821c7473c89f7093a440472c924b13b5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ee476d877f0fbe121c2ae87bf0a3e1ff456f80b106a61abc3328c4b09851f7e7658aed08de285c57786fd0a262b7c7658aed18c22bac1d58e591c9e394434c8649085d1f764b685aa8f9b159c1be8edf046606fc2d4478b8ed22bf236fd1e50dbe149c765878b15be2b8c3d0c46f25151e2e2938361043a3b2c37e877d88d24a2a3bbc9650ae51bf65778aed22e61e843b44441890e156c220439588d60e520d7c1af00511b7e71486de8cc3271c1b680fb0cc11b7e0be9097232e031401481b90a4e07d22cdc36f0b350ce61b0855d0a3e1ff419c83888cc3271c2cd89e08c5f01dc014460986c2339a2bfc6df196915be340911f058d0a561378280803b0074008819482a3008c0a882948a3709ac8a24421869a322208cc0d7005102ce16f8028801f1bf4007408d8cc205542484049816601241578119011a3b0c3ee852f0d7e0d047c186a50cf2090c124865308e618bc149838786f246421a0c77d0d49023608c8ec3070e046402482af068214bc35f842109aa146c35f852f0d461a042b78473011915be2b788ab0ee115be1b58aff1a4e3e9435c451b94ee03cc88d44d5855209b61368093050910862b2837d117208cc08390fb0b910d0608c838700920abc297834115e20dc484a84210e222aac37983551a5e243c5c880b108e618ac30444218d7e14bc7658ec90b1a2e44058845d171603cc68443418d7e14bc2b281ab0682163438e8aab172a11745c58b91080a0eac63a4387855e02cc0248119225e14bc35f86a50cca1a8c7c190fb0f1610842b581cd070e17cc132805b08e6044418a86410b4a0efc6618df11bde146c6f343878d7e1b5432684730c323d1405b83871721108655582cf1529049e1b8926f121e049c08d926082333f1405982af09aa15fc08c8b29150e2b342108b3e823313542bf80b300920abc08c856f0eee2afc58380ab06d22e1461287111dae1d543cfc34f20e223d23bbd2ad14ee11a44ab87b91db641346aa835d0fde1b76296928a8adf2e645558af101e611a44ab905f0f72066c826832b0e51046615786dd17322d4c5558af101e232d43888ed70f6e1bcc0888469121e15bc05881191716410c6ee83e71bad1b761678a9516d22b6c210c6dd08411cd609385728aff1354157857f0e6a1f7c5cc4735959a4ab459f457f8e6a13541578c5d0afe1ddc5838ba906d203cc61287150db6463c8734777855e15fc39a8c5d06d611a42b987b70f721ecc76d863123fe186423d864e8aff1cd462e87cc89ab02cc02482af09aa1ddc2bf8b29150e2cfc47c836b0b2a11a44ab8f730f6e1ee431b8633102a3b6c8bb8d5523fe195c34ac5c70f3d15fe2bf8695157e02ac1b58b8521f220d68c786ba9063255c40dc7b90f8641c473d48178c661e7a2bfcb991556255c3dc86f30e6615fa3bbc7770fbb2c4c1678b288eef1ddc1678a9516d2255c3dc87c322b21d7c1278df720e22d222cac7331e4a1da22bfc7dd17211356024873503560abc26a8b3f11f211a44ab87b70f72205476d8d5523fe171c30c926722ee18c431b86330cae1b443ed864f0afe405a0d5c37d05160d843ff81ab0f7616a42e4894b1dbd06ae0d5816f0b2913565cc8b2918ba13545c84735809202cc1578817059e2da45898ecb1e7a2d845b287690f723b6c6aa91ff22e61cd240bc2af16a62ca476587811721047e08f87028f8b0d4410946238c3233f2059c62301651e2e24e82af0d7e04443e2442587561092144c18303e902ce40b878b10360124157836b12e60d3c15580ab1f862e143aa8757102a1bcc76d86bb22e618dc3198bab10622afc0ff890f0e7a411405982eb0f520a243a548319e7a2cfa417c1b31dd64804416c7bb0a8205bc82a4829834e476240dc8170f16371c5b448178f160abc4b68fc28fff0d846c047f788ba10f23cfc79f202d1fbe573866f16051e2e7e2878a87670ecc3ce478b97321e2c02482af0f9a1f743efc70f15e11f764ab87b916523b6c379837d18ba18ac0f18aab22b241345b8873d208a0a64195910102b219945ca852d0d5a335437f83b7077216a424482491e651f363c5804917320abc5c884d515e211bc2b987b7229e0aba26ac7690f721bcc76d873315562ca41b084d5043a2dc48b98b948f173f143c547c5862a37823dec6f31da51e2e15787778f162e6218ac0f301ea2b6a046c62b00b71afc32a404980920abc0338003108e28f402d8a1f1e5e28ba02dca2f0aca016c52f8ecb141a078c52391010af2298a02dc05b143e28bc0468f2f147904c61b4834f1a29023602d8397143d016e517805b147a1b1c5068d270e061c3440a8813208a19948bb86810d7e1a7202dca2f00b60bd45064049862a04c400182af011a019c6ff83150262000c1578067009202363bb87551dae02323bbc36b0b562c7c28c8acc811b42545664049855e0dac0248a87011a2cda024c37d069e061c024832d163e0c6413590d51ff5188e35f8e40862b0abc033800302620c54765834f0eee0dac8a186310c461ecc381875524be0e1409384730d7e39c23d9c8150d75188e3118ed50d751dde145862b09fe438c5ea47318b8e1c1e33887f10e611a9e3538f6a8c47309453b43158006188c03381310eee0dac15786bf195a1c1c1bc83148eef1afc1018f2f06d61ddc2d584a715cd1ebe32b87ad8d0e1ebc39846238262) (ReplayFast.packedGroup 6 0x14c01b883b0aea1edc3dc8ed70de647943b282591f1920ee45285131a791d965778a6f142e3124576425981e603d4569420988ba48ca0c7c62b0c99015625b8be3049201543294037831e02845f1828b096e092401b862b03c620fc84d4037831e02845f184b704920d7402984a705b23fc41049025006d06361ae82590eca06320c7c18f0a06014c41d80a106ba47942b887b70f723b5c6ab89931f02263a449c0871f0d219634c842e90bf0d741278d3f1f3e217a0c7c7d7031e0284315886510f319ec2174865814220ec91482d91125063e3eb869101423d9c8f28053107615ac91485710f721bcc088847b1bb639a487686fd0fde1d840c7485f86ba300a429c62b252a426c218864e9077255c3dc8edb0142106e6aa841b23fd20de71180a08f3f0b3c6b4412786d621e2050c0530ad6049c05089df13a6265c23285730f721bcc82d84bd13c6260c29086f320b6278c8cd81591db60d4463186af10ae19942ad84c908f63d5c71340a180a6049c05086fd0df61e7c3f78369106611943eb89848fdf11944d5479f824e02840298465085a20da37ec46513311bee23289d48143014c09380a10ae61edc76b8ec50f861d7c3dc86f324661bec3cf80eb01f61a4490b89928df7066c4ca834d1d8e23d40ac87ef03a207d44c040a180a6049c37e80a10dfa15cc3dc86f31d8e12f40ac87ef0df62fac4bd47ef8a3e149c00f46fb993e007c0da88ed203502860ff85730f721bcc92f8ec702b202c42b987b91db635548ff86650b8e18643f780a1090e147c37f86e989923d5c15140a1806a20f44ea89d90932199c83b8405080e028405e86fb0dd218dc36847ef8a064a2a37ed1e5131d049e234812700a6479437e87d58ae61ee43878edb0de629bc2ca8c670ab62bb237ec51f2515049e234805323ca1f5428185270dfa22642ba87b91db61bcc9338127112a18c495682cf0ad611ec3158c9124be3b1c05882a3217e1fbc1458f0506520b24789885304f61f023f7cad102c2284a37ec52711321bf46a892668dfb391c29381931bf6140c2ba87b91db61bcc3db8ed70dfa384c0e892ad0fdd1f56029856b23ca133c42f81cd10ca11ec209862b1076228445b85110fa922de3878aee90771f541b585730f721f0c3af81270a2220ec1a78ae514ea21e6838838290cb39a4432907d0c62499c45085111ee60dc457748659cd24a2c45085111149217e02991e5099e2194209862b10be21e444cc70f0f1521e63ea8899255a222a3eace790b7f39d43238e771ce616fc3ea85e290bf064c734885f1bf622645bb486580a6064c2b591e508f639a442f8dfb10f22dda346c51f1fea147c346886481b70ee406d843a90bf4a0c42f48b1a0e21ee2456cb89154a416c5b548ab836a159c73f48a999f62d3237dc36b0d763dc4288899d21f227622bfc46f0afd06e63dc87c30ebe1e7a093c34f06d61bec0dc910125562b84093838483732a6c0dc8a708df72ac437d8af6914b2e3c2ca8aa891432e24552889da2022daa3c5cadf15de342c50b46fd83363f84648878b0dfa2b7a3c5c7ef1a4e1e2c571489988e2144428b883b1439222e57b8513143121e62888517255a287242fc1931bfa39a42388b76906f26644f5910113a91f063e0883707ba323a41bce5f07ee361a3e0ce4d1ca60fac6c240c990be0324014401f803e26744c4816113b11b7e15282a3009e037a27ec1c9038200a219cc24f1d9d063e01089cc80a7014c36f8ecb06c2226419c88370aba1f043168fb90712063c28f8691039213f47fb84cc90733b6c9438d54906f133c3eb836b245215c43f98f710f6e1ee43e185eb1db61d7c7e1834f19da355444582b30c16171c32b8687211a1fd441c878e86730ce42b3889900a61b7c1b0834f113a1a448628eeb23e6071c80d8879245214e403b8ced0232186441b82a3009e088244ec34f06c2140c3f98ced0d02186486281c712d20c4c03a833b05be0464152489980a61b7c765856b13be274c4f0835308d615cc3dc8edb11021abc28f86651996260c28b847b1cd1014e36f8d6700a60b6444986092451224e2b887b91db622466aa888f8cca2e6a029cecb1ace014c36f89e313be27841d5846b0ad611ec727488b935e45cc4d3488788c227c2441c44b0ae522064f1917313a518b65de914d19951896316862500f9217e42f802890ff1904326487d86d616aa37cc40b087d014e1b086f900a50be601682f890f73a8c40289531d3120de29c848f106d21de1be8d4090cf34946c64865890e174c0a783b72529217e06f903690b714ec05748539fee4384789484f803a40e40ca430d85be0c32426c0d7108b094415143918376427a0dcd173100e20444098ed70f0a1d7c1c841af837206ba08cc0c502311b7e38786de9077499c2b992330f6e1ee40778edb0fbf20543b88ed71d8a35548ff86570b8e002a3eec88f0ae51b7e3ef86df23ca3b2c41d87bf0a3e0dac42287a10fba2b8a422c7a1143520ee76587ef0f16080c4228afd15c625dc253883a908b3b2c3f7878b0ed220ec23792670ed21ee476d863106c20a2c8ff86191e0a20fe1bc901290771f0c3af87b91db647fc6aa8c210c3219942178ad08f170dac1a585ab06321d7448b87850a261e2a3f7ca1d14361da43dc8edb23fe35548b986190cca10bc50a47df8dbe47947658aed0ed2)) (q (ReplayFast.packedGroup 6 0x1d7c5628691126524de23788e0926b0de47d5437592060e3c007422d92060dd43e1875f045a1f540078691097624ce43e884b158512ee1bc820309750dd611687d506ea003c498c37904062b1425dc361051612ec472c6a70cba09923fac18902ee1a1e07f8103005102ce07f8103016508b61ba800f045a1a4434389028e9b00b400b46878f6e3b5c762819b236108b648187b7045a1edc2678cf3162e1edc40a91990ee217ac76b8fe1033a080420287910cb61a1c3fa8d0b0e9922861bc855d1dae20548958bc7065a0a4413b8121114208823eac00f06ea23944988ac512061edc3dc88150de645dc3408a691f1e1f544798aca92630e3c48148e5801e0dd449889030f721f0c3af893311ca21f46b28a6c91cb3b6c3798f8f097a497c76380b102b20cbc25388e515ca4564332851f1eae1322499c6f314de33bc47c4931920633cc3db438fa11a1eda1bac00f06ea436c1c747d5897a2b0a087c355021d0e3e00787d5208e0e3c53447d5a32a1f541c78ac3060e12f21c7c6c112060e3c3db47d586b21f52493c0eb0b35248e2888ccc923b145c4cc44ed9fee13b4266491988d611bc4dd491599f626b2007cfc5001d244e31d84651ee524467e38218822b0454327490b9426145c56a438f86e60e3c1958cfe92031a0468c48ed9fee494a473c31106260cec16f82e104e609c413288ec91cb4114357835314d9063e0c785170a262d62465c9b5016e29ea461c3191f1e3be40e891cb15fa23cc57146eb83a21baa42dc46910b5015606f805485f70d8446142f985f60be2447c5592305146e1bc851a8b6f14242db486b906e012242bc28b09fd212e1bc88e68e570de439547df86aa215a355c34d179516ee1b488ca811314140444037853a16ea007c037001e1aac2328a5516ae1f7c0108af48fbf2d5c1b3852b10421d7c2d58e2316e91ebe18c88e501d10e761a7839c8f5b0c641a589168d57003c1d7c46108ca2e1a16bc161201100de230800fa3ca133c42583af001e1aac01b83690ae61ee43e18edb0ebe16ac93392370bd60b5c4828b450f4747fc6aa866b8c3618743d742d7a46e499c2f585730f723b6c2678d6705ae24545af91ff1aaa182c33586570f462f2216bd23724ce17ac1b485730f6e3b5c113819d0f861d7c2d587b91db60804267834f23fe355430d861d0cae1a1c3fa82d70f1e08f43a5403786d615cc3dc87c315823b6c3af803701a247fc2d586191a7e2b42355ca1306d6499c91985730f6e1ee476b8edb044e017c3ef400f801e1aac1b485730f6e1ee43e18ed70de63b6c3af82270b561eb45458d5505b2223c53d46ab94d60dac419857315822b446ac87b8801f003c50940b586320d2c7fd400f86d228e44358a010ae648cc3db87b90f863b5c379875f044e3b1c92f8df70296017c64b8035016a003a1d7c84b23ca133c5a78909146a2b4c1b88f730a9a15cc2f587b70f723b5c3798edb044e067c0ce83b3151a1aac5a083530d621abc30d83ae8d572d3c5858361006e03441b885730f6e3b5c113819b0f723b6c3bf854d0d0208046b38b51215e0cd41528619080a454c67886aa8767411432b80b9921e2cb405c80b50c3618741d948fb84f60a8a3d6c34d1d8e074447a43af8c3a19a43d643ad875e0eb41d948a1914208e247cca6f097a2b7a47bc4bd162d23ce28f8f6691d723ac4dc484b86de212a478c861120523b608982a48e031c0429548eb99f62c2a42dc46113c11f2676f833510b61f22472cce11ff5237e25b867900f923661a98fde91a30d3c48b40178516005a466c021132523263dc87bd9db61ef241bc037106e48123ded1470f791f2e7ab87cb0541167e1478c6c802f09dc2cf8017068d167e17082790b3d2316152864f051e4af2461cfb90231230624388bb116e027245ec28d015d22ee0238043098922de0368071228122a63b88a12914b3fdc88183129143070465742a781be0a9a44cc023002a458415b418d8d460634352487f83aa35f243cc07500d60a1241bc6c1006d1f367ee8d7d1b06077c6c447458e223b5c3798edb0f6e4a9a308c8cf1851176e32986110c8115d67c18744831f28ec2888a36831b176c0a7410ba422042c0ca40a184ee072426640558052046405740538c5216942d18be110fd00de029803700aa06344cb83550142156c4ef84650ae6215c3dc40a1831a00dc4f080a100a6265c1aa835d12061edc3dc88150de63b6c295890f0d623c3c4e3418d80aa00dc02988370f9901560c680a1096e15d45f18249031e01522bac03700a615d44cb89c713c6214e295866186aa19822bac18d006e20dc08882591bc106362ba80a117c621e424384b70cf6147c1248853014221e42ba803706ba014c0c687cd132e27843ead04d00111f3623487d4831b147c145856706fa3b7c3e6818d194521e62ba80a1006e21e44f18053132e0d7482687b90ae214444ef487990f215d4050862b05160ce243cc469014215d42b5803108f6326477e483f830a20fa432c18506ba20fe33d916490770444064466190324aa440f45758fae20ec0508575006e20fc3308e23135120ee0508575107620fe3158878907700dc2ba84690ad6147c69e847b1152145c7344575806e15d44e392550ecb21842b845bf92ee3c943b045758aea18ac20980a1006e4a0c454847110ca16fc734457588d2) (q (ReplayFast.packedGroup 6 0x1da43e1875f10fa1ee43798d2708de499c318800f022e012491b86810a1a247c3cf819506c2450c5688ced06f61864128884d018a17443ca4195a2862a2a00cc017001e006428685710f861d7c43e87f30d0a1a0c0ca883d069e2254676861b0c3a0b420cac017001e006428685710f861d7c43e844b032a2b0c10a848d1611065600b800f003214342b887c30ebe21f41b58f710c621fcc3428683032a0d3c67683030c323f4a181c5710f723b6c007834f19da1abc30d861d0606124c18ec56b0a624a2a181c6710fd61b44912892c832b14342b887c30ebe21f41b587850fe61a14341834f112a33b430d861d032a0b463688737091a0b4a0cac23d047e0c9c44b401988c248dc2b992670bd61ee43e18edb0ebe21f449787a2802f0654168835f001e00647e280490406005c2258ac506f60b644758fd71ffa16f480a8303060224f412342d1801e00647e28049063a005c58b88eb08de1da43db88151e5610142f782d0842b09ac65b8bd509fe085485a42d185561da43dc8edb0a1a238c1a98ced0d5e186c30e86690f521b4439f87d10e5a0b44300826b1d110c7600c8fc5002e26e20cac01700323f144dc859514fd005e00c8fc5002e0c8a084cfc721b2065200bc017001e01241b082030896143416c8f3f04b604241bd8cdf04822fbc0e181bd01be0464602853d0ff9042610184a70639005e007839b06c2080c1bd81090516239400b4109801e012408487690f6e20543dc8edb1e5611bc286856b07662d04484835319da1abc20285ef0c36187433487a90da21cfc3e882d10c0211ec74643b3801e23c4024439b86c20124225850d0f1615743fe838905f609c4142887911d2215c1898ad30d024482084c44b0a1a26a408489d307361d944e34109889626a4286835310b61d944e380170ada186461e401785160dec1b082031e0a0a8460580c5002e0d1c16181091a510c8e00780191f8a0124191850d0ae21ee41d9841706ba08141bd82d904b6337c1208f6510be2e6c139867504c9105e20b8d1d11e22a34145826b092e13fa20bc59515310ece3798997097a35644e943238092112c46185951351083e3cc86f30a1a11fc0b1820f23d6105c2524251854a0a8c19d828d04a21744188425d84d615bc90b406386f63b7c191822e805f11843804019801e018c00c802f04ba08ee082823b11360c8e29b884910aa06f411c8801027e010c10d425d8bfa112c498402f8bfa12ec594401980c6003c469825d005e14342b887b7102a00642958b0a803314342b5836101a2489446e82190a6e0dec4248edf046603f400c81bd00861b7c0a486490a6239e2017cb2916a60dbc9129247005e3dc212ec25d0a1a112c18ec57110c22b4a12ecaf10b322d4a031c00f04ba018c7e28aab118614342b887b714fe3cac40a810506fa3ccc318840508c21aec35a8453064608b626c879080c73f141168063165221bc28687b70f721bcc47b82d90de63cac40a81ff06aa084c67686e70eda10641968791095618c435a84d908a5018e116810506fa08141458f330c62018c437850d0f6e1ee47b888151e561bcc18e86b5097a3be4342815b11f23b6c379892107661b9c20283cb08a5018e4a2810f080a118448188151e5617bc22984570f721ad403186f31db60ecc0ad873c845b08b4594893990de1edc76b8dbf158908b649c886f0f6e1ee4679822c92732bc4499ccf3021d23e65f1835d185a092212ec00f04ba3f145558a8d11e314343b248c3955629bc225c371113d09760078fc504ba21bc28687b70f7220543798edb097a112c1aa88e316164a9467686af2242186c30e88a18d061a14383444b9f8a14ac6ac8b4084bb3f144788b52845b1bcc7e28ac51ab223e2007c25d045a1a44007844b14ba228450481c1148a1b5c2888a54914308b412e800f2202212c522444b845a097400784870a3e47cc50d838f0ae6119452a43758cca355212ec00f06ea2284116800f118607041b5825d106e24cc225831913ae4ab4571444b87063fec3aa875d1dae1e142b9846908963e344d6425d801e230c49c81c18d220de4101835f0e560b6425b909f01423f5c03e81c10b7a3f6412e8029060224f614882f8927308b4450834f001e348449c831910fa3fec3aa875d1dae1e1449e888391063e3249ec5710a2e2bd249ccd2115c60e3c2b8851716e924ce1a58b1a9143003c1ba822d1f8a2bb445089e110b60bb2450cfc5045a003c49e800f045a3f14461869106e224cc4508b8e9267144c68591cb12662db2450c8a10f6e24e249ecd2115d9230e461822d127a20dc541493d918608b449e86eb23ca20dc564493d9f8a230c41b822d16491bae1a6836918fa15c448b86eb239524de25e8b6c9187003c6908fc5001e08b446149338336427a461c937069e230c539838f0ae2145c55748c38d22230c499857091870dac3dc87c30de61d7c7638df703be230a49bcaa715da16fc5c7893712730ebc2b949378a3e121c3db87b90ff614dc3ef49338a2e31f457a453386e214cc8e6486394e612f4571466b88f60e721d3c34b136d0dd60e383a684ab0954143422da3ca08b41ba8933142e133c230834f10c648dc93385730bd61ee476d86af0cd61ac2499c00f045a0dd48238a108fab0e3c2b9422d845a0dd43ea89370ae51f561ba87d5045a20dc00788d30f86) (ReplayFast.packedGroup 6 0x512362c09b03f1194e0de80ce8b83170403e443d887610f41dc840d00510c5e7cd83168b4322ac8f044d38136476222dc0fd013605c40f841b1880a07fc0b5847f23661d3c381879710321e2488786bd08ae116c20e84d30949015606888a70ede06c402a423f86c21ffc0688219047e05bc34344f78e92168224bc1bb092d136e0da84978a4e07e20c5c33b0315115629691b502fe1b2c0fa427d84d6483413e8856811f023c014427d820603fc13e8028847f026c09f417182e20604014423d847a08fc3a544258d8a20aa1c6c4db08b50d962ac8cbc82db1d1c18d405380a63b0c24b4053892e0d94029842502da0b8610a8a1682db1094526816d13060dc41c6834906c20b821c6c42506e20804526816d1306101423180f3184a1c4438a874f0db611f422a83c51496342467b84f685c334bc502416da21a285c8a48a0508f21afc0b6837106f2359452086530c7a092412082e1211e293c0b5838d201117061bc826b04824512212c4251e5e085450d4425884a3cbc1b5828b042a450c27f897b0c6203ac7ce44f78162012478285630a46170427b442588f244348a4842513fa1c9c6b28a148e4f0dac87c85f58f0e1aea212c4790d7e05b41bc8cf3100e47fc30c86510c620924681838d833632a2184c0f30c624472029c49700a6293451c8309108e261a184ca3908f21afc8aa852314aa18ec52f83c71d06399c2fa830882db18a432a4053892e0d940298a3502da260c35f838d142e1594202846323a21e24379877f0e6628142ac87fd221602c45258425149d0e364c1840508c60e320b6c4790e4e285c2b2816c8e4f28d4202863b1006117c525469b86aa20920b6c6bf2216292c34d8a4f08be32e2029c49706ca1c9c35f836b0e6e05b4509897f0e72014c50080b71a4e1dcc3818619102a46043264053946e159435f855906c2014c3fe910b0f9e223451d47399bea38bc500416d8e6e1e041b5897b0e7211744c284050c7614ac88e881d01d61b6c22983c702d91ce61a786bf0caa186402c86b08e6f1afc111802112fe1cb6088893a8e4f125c300c47900b61b5430c863106d612ae8ff87b3100d0d9624b84ab1456289c30086bf12fa0dac1a7840508c60d9410a8a1086cb30940798711223a3b6c31883648d6b484c94f46018c0246fc52f86bf14aa2fcc20bc417079d1a6e91d86548c0311e435f8e7108be28a22f7c35f17ca05d425ac239043d12ae2558a2b14461e044be44ab9456125c25584790d7e37d42b284b5145a28a44ff9101075628949258e588957288c0108a10892f3f1424b8215092e28847978a30892f298451f8497040a0dec51884ab14920d7416c856f8606337c12d867504823c5c03e44ab946212ac3c0898c8957294c1b384ab141e136687c852a895748944448a64892f28840108a3e8903346c8bb44278f7a206215fc2bf05c6044a184cf4f061238c220bc727058d0f2e92e84e511ad0f262838f4887672814527816b14810b1e2fa8ff7058d05b686280488297052c0b6439b8336161a18ec31d153a059455b431d82c2058c5be42f987960ecc004800f07920c7420b850d10de1ee43e18edb0ebe1fcc34080091aaa19941af820306f60b645f7830322ca405418081c30ba20be41cd8291137a308458744178092006459b431d87920dac004800f082e14343df839d08ba0c7220bc36b15fe0d3c3df8ba70a2615c404287b7211a2d821e4c36b00120f24286886f0fe63dc43dc87c30d061a1476d875f10fa24ac6aa91ff0b8e205a1e4c00f00120dac5bf834f06320f2448b43cb8766002400783cb0896109c10a886f11a61edc40a8416884f234c57644178a562d3a1e5c8d317210ece1d98009001e0d3c1e58ab90a1a21bc1b58ced0f72245c30c8edb06321abc54e8665085e2a0a1e5c3cb069e21bc3dc86f3097a3e3c28687f30d061a1476d836b1ee2105c6ac836b1ee233b4357860b11de1cc220bc92b19da1abc3058730879721045bf85bf174e19ec3758aff06062cda1d9c3cb10de1ee476d83b30012105c7688aa7208a19941818b24882f0f2c43787b90de600247e28937154d0f2e1d98009001e2e44007800915720f2c25e8ed116fd0f2e37987b90ae20f2628b8b9c87670ecc004886f07921edc3dc8ed70de60f2c2258c6515d90f2e6df88628793112c53943b3801e00247e28b9087370d7c80a8873048e08e4453821f0a6e1f22193c84910aa03f4213869b02420cac06582390ba2452a191c66f23a50c0e1ae820506f60b648b290150602337c12d82f904820c0a00bc01708a50b4e2029078841f10143a740b981f648ba00cc0d106c238a43fe8219109214f40ba80df1809005e1e583c9090202e2004c00f002e0064004820f08de1efc18e420f802e00243b487b90de6349c23792370d020064107884b091a29ea107c01700121da43dc8edb0032045c1a786b10c32217a004c019001e005c0048323041e1efc230831c841f123428685710f861d7c1b587f30d020b941a7838505a61ce43f6884b069e14342b887b91db61fcc3418a7b1aaa1ac4107861d0ce10c8e0048019002e003c2468b1310961a04230923686071d8c5f740098032002400b42d185a21ee2004c00905a33b6c20d4019802e00643b487c30ebe21f423792670c6248dc34082d1069e1e7c6878b0885a3005c1a780170032)))) (q (q (ReplayFast.packedGroup 6 0x14ee76880671c46012467d852b103e1e145d789de863f1414116c50b17110066033831f045a3b4429d8a050032289a29dc2f919ae388c555850d0a56207c3c2856d0847119455243c58abe4164211821e863f019c18f8ed10c7614ac40c881d103e1b6c3c283c5001e29345288461080a15b48f584d189a2114a1e2c067045a0c7c76883550a56206476d86b1103e1e141e2846514950f1630c856b0ada0f1423b855b06662124365431f8ad60be4768836f0c7614ac7b888190a1a145c18f83c59c46009a18fc55b0fbe2e2a116c06719f618ec1168ed1130508b61b78f710a2e3b444ef41818ae21ee476d8f7103fe0d5467686af0d9e1a520bcc67b060505462e387aa80cf0604335817900ce05445458055161105460c0866b063e2d240ff81810cd605445a28179021e20548bb91e308c21014075822d1e750c7e0c0866b02a22d140bc81b523c203ac2308405246e3cec34083c51f0905460c0806702f20c7c349837f02a105e6335818114660be40bc8a8b1d962c220bcc0670cd6060451982f908ee0dac16d817907390b6e2df8b470ab61f7c3dc82db168505be067894880ab0bcc46e87ff02de14ec02a466b830219ac8f28367091a18ec5bf8f710a162dd2335c37f0302019c335831f06c71a4c0a8c36302a11a4e23b80d5236d19ae0c086930cd6060403391e50a56207c3c2876512ee1aa4193886f15411d965018ecb14491aa654f8ecb16391a4e17c848d148919ae0c0834d06ce18ec93380c50c73119452143218f720b6e28b857083bf0354315925918a906060ef80670642116c0c082f914020064511418183020be431c82db0ae21ee46ac8a228c7319ec1818a2283030604007432180ce116c0338cd703be0c845008cd71c462a54286863586d610f623b839c8643077c0338e2308ee0c8416d85710f721bcc763843d02c60dac213c427144510f61b5842716210c861a681790ae21ee43798edb042602c419983210666156c1bd91ff0c3233a436581c3046d0c861a685710f721bcc10980b11db6156c080832108790b6e31a850d0a262d920bcc179102e28f20bcc50d0a2e2d6a0aac2db02f2055437f46359476141451e45e588ca49c22c9c24f18a9116e8f181b31092116a199c1bd05b5077e0ef84f70665107e1a6842110d2107c7be433383be019c19980190b260be42468a088b270d9c1ae9133051e164c31886410d763dc42f988190a0620e2213c35d0b2618c421386ba8b2711dc83e43338b26077a18dc50b140d0876296809b1dd90606293818083bf019c0ef821d1dea465c06580bf066508760ef821d06361234541431b8a56123433085b91669087603381df06ce087431d8f7308ca2a0210ec52b10321bcc92f80b1063506062f2818104390c6e23b91b6843b17940da809503e5077e03381df06be0ec410e41df86ce077c4ff863b1ee2145c54041df869e077a10ec2f9091a28aa0efc36703be18ec7b984651451077e1b3863b018b3dc47fd86bb03be49f2020c0411fa1019e03380c506362c2443580670ad60dac31a8a8b1d960d8410e8b470a0a19aa31ac9c500ce0dac2ca8b4506f606cc65486350ae615347b987b90d0218c48ac8313182e094c13d87648c6b11c45a140d786d6035a18dc31b09ef0d74102837b05b21c2c12d8cdf04810c6e4da870b0d0248dc2388b0c8463149c3be40c580ce1aa443580c504620d3c41e886b06ce073434989d9253a14143dc8f71224233b448b8edb0c7218d43418d550636171c27b469390d614b4945845d0d260e723a1c68b21211a4e28589d484630b3c1b380d7869e3dfc7bd846f0a0a035a062ccfb0d52019c43580c50a0a1d0c89040c580ce03141ae886b10ca26743de87b9175e27aa06bc34f070a32944348755102a1a4a062c17d232e2f9406b80c50a6e1724118903d03e11a4e2e38ecd0d761a0c34946a999f60d9c31d8f730a0311944dd439f849e1aa2033c5010ad60e7c519897f1c46019c41587b90f863b6c3af8d551f8619941819226905715c440bc50b146d0e7e67d8981073e1ee43e18edb0ebe35547b18665060620aa1cfce23073d140628082f908260d3c40b890506d62134437850d0f7233b42a88f711db61a14341860b0d2a3552426c86b1611205e17c84130ad6388c033886f0a1a1ee476d91ff1aaa19942e3830306d615447b888d50d0a1a0c40b450186ce213442a89b710d6143428048558ad6388c4788066909b15ac610875d0f0a21bc8f2806690570b3c4be48258ab61f7a3f6c5171145039e0a3813f08ee039a3e4c47701a605123d9c09b0366097e0f8816f02f622d20a8c21506f6081404d8eeb0366461c2a281f1009e22d412f85a502a108ae1b6822a8f5311dc06991b68423156c10847a38a422faa3cac1ad21b11e2e30c8ce88f0f14b40fb45d986f6340221dc43b1ed20edc2ec407380e63d7c015477f9bfa37cc0eb8d7c8ee736b475c83e71b451dbe02883be8ed3400c5c64765a43601f23b1c2731f0d17968f09097114d0cce2e485390a6e08cc11883330202229c2f281568e973b5c0c589291f1a09c407580cf206e00a23a4c2c71e9d1d1e07f91e88e7f0b7c0b9914a8e733f3c6fb473788ee1b2a22fcabb08be2ad2393c4770ca5092e13581051092226c27f81bd052200a404b824b027d1b2e067843c8ca70dec424822f0ca6) (ReplayFast.packedGroup 6 0x1b82272c4490c6a0b9405c8ac50fe61a0442540c3852203fc20680c3015d11261729195017110de39586790cea16f42bd81250492185a1eac55b252a4a641ea8436818b0dac06243d5891204921e5d25d0796139422483d48dc31a0484f4095801e025231ac2e5042a02e2311c1050e4d18261f28eb28bc3143427544419fae16f215bc10506fa3ed40e281bf056e033c2204255812e09522c9c1d110fd15be5038775149513ae282850b14ad125623489de88830a4481b44338bc20862217cc01045502e687e8123004202e2213c50b145102e605c8427035200642198a1d0cf610bc21ec50b143110be1a78ced0c3210bc5084433a53a1ee476d841b142102e609184270032285c0d480b90a16292a213c1a911e2048a1cfc5310d3d025617c8a2e811f025404741a9a1fa06a21b6c4650e0106be67d89a28353048c00c81af035201241b68599073e02ec566439f8012287a1b6c1af0352012418580bb166d0c2e17c8a5e835306bc0918019035212341b641a986da1664007830b035216e45378aef03fe1184202852b0e02206476d874f092a41121b6c02106da29cc2958ac9072b356440c436d801e06a448a408586da0212185c83715890c1e1aa8744835f048c01081ae85b700840914209814e00a20d7c019035e082402441af8032048c0d7867b0a3e1ec40aa83070ab6359c16d430786ba21ac315913301aa037c23b8ce9116e052216dc52b14d21f7c40c420f9116144428b8a1c83bf2b2c2888ac6835f0064091820f035e0b6c23b81df0a5629a43308aca85b720dc91a8dc6835f335c0d742d188ee077a0d7ccbf0abe0d7c1078837246a3d8c3aa875d102a1e1416890970a4e05f411080c701b206bc0fb8071207e3e12168c57112ae4912107caef041e0b444298a6e85a306a450b886112ed083e67d89a88413164c56641a585f22942091c0250ade00640128ad1120a0b6c0e6836905a20c1c1048a8b069a048c5a2810f1dae20547628229034a052c37987b917b90696100929d08fe083c3dc4123804a0c1c091820915160b4400c8ad106d2241416d81cd08ee41f43188d03233206940d186610dc10c1e00c802515a24ab44e242d18032009456883690246241416d81cd169221ac1048a8b069a0b445a2810f1dae3b14114830b060e052a185c019004a2b44091886b04122a2c16d8b4905a22d141008b430a220e5423587b925221bcc202873d09321d3a168c0d507da1a440dd84eb0656239a104c1230032009456882db01a2026c09f814901d60822091cb09004b3f1416d801902460d74185836b0866009416886cd087a0b6489b8a9316ca109c3de88190e221dc426b8ec485a300941ae82d9226e0e7a012c2d10d9a009421385050a2210f45ad4025840210f40128a9485a321ac168929c8867006416d812306160d74219883f15b110ce21986cd14d6109c2888ad488670d3c4358505084e33b4535861908661822185c35d15a60c2c41f8b5086170c2c3668a8d0cc246641ae87bd0e221ee4441430b86e20804484835d138e21ac282929d08fe15447b891cb239a1ee483b82d90d061a1430781a5034603b43cc8d57151a05f46228bb5169e08c633283ad0945048e16d8623046214b47b3830b0a5a2c2c7b3868108820124945912d0fe63b3428581231391110622085b88463188c16d8b0b046210f4588836904020094589423185b6188c585836904022c441188049004b14140124231961608c44da462380322b02185c2d501360c2c8fb416d8f1e05b2012c47f245600947b8443d8a4e1a440dd809b1ede461a0d4c5270351109e1ae88c90ae1052e02f814b1df10e7e95689cc85b70e7c519801915a20b6c2258b4885b70e7c2138a3305f210f479182db151510f61cf801915a21c3c4e24427873e2d0451984270a2e2d0a213c39f14660be400c8ad106d2227c21e884d073f43f400c839f146a284c31a8a010c46109c0078a39147a043c76b88151d8a135c454442794264ab44bf8369084d18d600c839f0c691d2e3a588068c6b28d431187bf031d188e509820106d215c491591cb0f6e1ee402f88151db647fc6aa85c711523dc432b810d00150e7e00c82f9073e188c3b286eb0c6a1bee28b8a8e8c6b0da444f8a95069e3f6c31a88370df51d9617c8a8d0b7e2d442ad844b16a62d343ef83208c470e7c535890b0ae21ee46ac8ac0873f1efc0c7839f05f21efc2b887b91db60d7c31183692396066c44f8cbf05b247fc6aa86190cca0c043b28c6f0bba0f023b2c7bf0abe01245e284cd04e219fa311cb5106e2144c4bb91cd0f6e062c311913316150e7e17c8ad306d6242c5698895073e10f4783474b86e21d2a37dd24d13251aa623489c68c4709644e3456f9f8a2d02033c7df0f7100667e2801900ce2d04102837b05b22c2c1ae856e89a309cc7b240198c461bec00c80670d521a4c02a8fc516da134454c46a99f8a1aa2268c76516e214ac31d840508c2206440e91eb0e021b6c2684765924e478237dcfc50032019c52082f90d520dbc31d8f710a1a2dc47658a990a5616fc40c882516dd1aa600c8067162d1a56773929e8cfb09fc65b92148c4700640338fc50c4501d603a91da8cd711a437d462399f6274a29dc0b108ba10ea270c2570cf9110e4878b2d0162188a00cc01908b614ea044c1ff08fe1414044844309c1)) (q (ReplayFast.packedGroup 6 0x29ea2e6c02116ad16f60108a908b732dd428587d716fd163e40d8902807f009401f922a8423134c108858f004216d62da85b90fae2d6a2dcc00d024516d6586812303722eba2c7c47715020dac2c7850b07390846044839104221f5c56641158c620452108c21106d62b1c1a6850b175e22c448b45a18de61ee42b985210e051656232928a8b1f1f5c54344d7836e07da224c34d089100360dc800c889316ec26b8738845b2b842858ae6800b0014224858f045a1f5c5ca4115822a001a2c7c449000a14442c780251139163e2248511000a2a92224c005164e00142b887b90de600942c785710f723b6c0129173153110f676b881503332f6c7f04005887a1124002819909a60084588419986d2066482d4005804a2c740e68025000a144458c41998e061bcc76b87b9033215ca224ca850892009453e834b06d2472c7ed857103361edc85a82b314f51316658833b09fd10f62628595011210f48808aca887b022421e459581120094572851115c1131626280890421163e82d8b168adb3e0409145219dae20542c74115822a461a262c3910ae222c43ba4391811229a2108c025158505562ad8553081a0842044c08902aa0e4410e8048836b06d4102855b090e159c346862108161f9a222c52d02fe15747f184c50cee495a0aac08902aa05fc29691f082ab05542228469072211844de44459f8a11140aa8391004a15b41a885510a42347461382cf042a2c3a2a8c3510aa226e22b6cb1b0b2a26da222c39113223f140128a7d14fe0d2c6138215249905562d084691f8a05542d085730f861d7c3dc8edb0f6e07fc044855b0826124c012852d11b22cb4357869b0b8e199423e8541091611143c8860d0c3e1f843f8856d20e233ec6fb8b0b036621da2b6cb170ce2195c91b41558b4211a40128a7d01121b7453f83530a5a1b04540850b0d4a05542b645a1872226442d083910a0116861c885a11f8a26e22d0c025136e15fe1a885518ae61ee43e1875f024d14860128b251a3a2c5a26dc7bb02e607d2222c183077216d21c8c0890a5a06a210ec52104390bde2e986a4843b121c2d040c78a160db2044c21d0112031c17b421d818e08744df408982f60222063c21d018e11141c884db08d214146668018888b031c10e85cd0092141426d84410aa105ee77581b3088a14dc0bd920904351546044837d08d215b43db881521b6009458b846da2ee1a041b5846d0d75136e26d846108ca27a226dc505199a00944db40c7843a02242af882f018e47848ee91610652087c06c806b09b5031e044821d009211fc282882f0032031c0ac917e818f20bc900855f20a60e2406383290b9208bc78f806b03e1111677581b3105908763d980898112085410e82f799f62c4210ec0890aa226fa044c551043a0bdc880801906fa11141d081b31aba1a04024929d1e4e0222222c0250ff22c5a1d0c025162d0bde10e81ff0aa20bdc00c905b0e061bcc40a87b9253a01241b591770ae215cc35d86810a063f9423e84450f210bde10e8551036644041d0846905ee48da1d0c025074214444ea43a185ee1fca10ec3a1042a00642a88a7f0ff2087436b43a1842a0dac00c834b06fe15444c8924d074115460f68551162206cc31d8bad0a061b122a8c1ed0aa2440400c45518aa24794543455183da13ae00c844192ca4a721eac1ed00310e468f28048860f11a44ca421d8a0a01220e0c52b151906a60d986c480cb141403241858a0a33320c0c5170a162942050c6470e8d00960c2818105ca02840d48019004a02540e0821d15950706430929c830b0b94050818100323f145628f071346035c0d4418185ca0284010802482d32cd42bf89be814302540508d4b04ae14b433d81850b721bfc24481c08143028404a814b82fa0d7c10182d906f211048b240a18142052c5658a69232a2b141b586610d7645dc2f581df14d2198435d83550ae233b43dc860b0de63b6c77c821307aa126433391eb083206020a5c14b150a0e3c224857082970b9404a81cd029600140b48b2f0a160e4459d4169829619841838ec503361b843b8414ba32a2c9c33083070b7a1dc204fc3550de63b6c7798ef8800b0da41aa82010ae248ac8e587b90de63b6c3678ef90426052c35786b102d2027c2e38499000a1d3c3ed8407080a187a272c7711fc22f1c34088ec8893144454043918d220e4221eca750a2229c21ead04514d10c1691e8ac882e311a43ee41558cca48e2050c09505b206cc3858ef11dd6478c2a0810702e207d40f881570f7601141824095812a0b946b280b8812b028404a84e50a160be45144135801e28ba050c0a109ca04d433d863505ca02e40aa8503086e0de416c872b19fe1edc2b9845d07aa0edc0e0868b211d10de21e8a1e8383092416c872b04c604942bd8616826b1394050815509d604d20aac4e50a060b9405c84370d221a82086c2010ae21edc76b83711ee215447c6810d1fc1028617280b909ca1434289851701421efc0e08ba08143112427285170a26143428182e501721d143758ab10cf60554559855b096e1c3c39589990142049439b47458c6a143428b82e501722be4348884a8893139422487450f7e4a0a3a2c44909ca143428b863515d60b9405c92830ab60de416c8cff0e06201c5528c671715139627285710f6e3b5c17280b906e215442decfe10336) (q (ReplayFast.packedGroup 6 0x31c1118023000f035431584771ed20b54003840d176d008e01180c7005e0ebc2b987b70f723b5c379802b1f02108a015c02f00460ebc2b987b91db61bcc002852d06aa4114358873d121e199430c815901621ba2011c00504fa031c011802b02870b44002402b85d200bc2b987b71dae06e42b640238fae001413e80c70ad6088c2b4822d000a035419783c508ba14b41b4802f0062026c0a180eb04521c443798ec702b207dc691802b004640cc0aa83a709121892116c22d04fa00121e2c52d005e15cc3db87b91dae1bcc762916f1d8d08b6063822d05d3119423085cc845b00bc116857285cf0d340ff82e708da1c0c40390631d8d0b9e17382e9198508b611687b8818f001413e80c6845b1bcc76381591db600142969159208a3d5c60940c7818e02ec00240c7800a1a4c0634219822a2b82063c22d0fae0ebc06381a923c6140c29680eb043233341ea40c795d62b4c0638af0845b00bc3eb846f0b7a0f14116446f805e06a40d985030ae21ee43798ec702b2026c0f843c58b7a15fa116c123045a1c0211fc3510f7230543e14067889e03e407b87910da6137432d8484805f0014017809b01a2052409f845d01d64984033421996a2166c5c74067800a00bc04d80d10292117479e86cd00aa019c57b877715c1019e10c8005005e3cf436680551f8a2b7c0338aee8433001401780550d9a03441b082191e7a0ec404d814908ba04fc0759233047e05641e28ad5091a2bd21e2c3c515c6166c09143c5878a248c2cd8afc88db0dbc4af402f89a6001404d82d521f6350c3498ff7077e1f045478aaf005e1664538402f800a1a4c87d84d3151e2abc04d80050b3600bc0758503027e1b1406085c8878b2b64032849715b5069600781a4874f156c365439d86f246aa1ccc469110d0c2e007830a847707b411d435b86b60f121c8c12316950be60e6809481730b9405c42ef839a0be2004c41300110b4e78288c4855b0dac1ce421188ea13e20efc4650aa106ee8db87d32445028e2d0905a800b3f14002400d8d8a208c0cd815920110016051800d000a02240128b25158a2c5c10081bb137211bc2b987b70f723b6c1a991730d5e2c9c332852d1fc611f48b841bb814600345928025162e00140dd8211164e0e648b941bb8146009458b80051652110422a8b2682d3149c0dd86c481470b4c0ef800d074e240c0ef82d3001a11b4051804906d200143db87b91dae3b6c7628229033603ac0b483751995028e0ef82d3001a0e9c05189190ae5028e012834f03be0b4c00683a708da0da410080050f6e1ee43e18ed71db61d7c762822911ea0e140cd80eb02d205fc2968d5523fe199417482f105de186c26487511012028c15686c91c0a381c3e8850b0b2105a68b98169072111b601292ad136d0e9e95689bc872342d458842d38fae00140ef839105a60e9c598846b1246115459d43a7800a077c1c882d308aa0e9c235834f0ae61edc220803f211a2c421d3c441165d0b4e0128b1f16320094100850b08aa0b4c58e4391804a00340028b1b166e110422a8b3483bf00340448ac903be268c237802515860d2c2b987c30ebe1e7c560836b0a9a155c93341df800a02241c88acd01120094561800d15920014563821103be11ac6668aca872302240128ac308821154565421182fe2ef480c804d0c5907a622089ae811702043c3400d83d200344dc808b03d202245628371001a344c4dc41e98422255c0f442118f861d7c3db8ed703d202241a7879f19ea1edc40a846d158107a60068089134607a4280857283d30da401283a70f6e1f0c3af8385056642344da40ff86d6245a04fc7d70091019e2328922801b1ea4002c089001a019c562800501d60dc41d7923080cf019c0068391092a0842033c00d0722084404f8067000a0e44108809f0ab611dc07580ff020607a41b88f8d239a1c4428186f3121e02c482883b90052122c34d409f842200341c8800501d600941b88f8d239a1c44379809f20b62c9a04fc09f16dd084600682108847048c82d8b50872302240068a6f000a03ac1b88423246100361c88667000a03ac1b482291dae1c443798ec702b21edc956800d004a26dc82d89bf0f4618d44dd4667801a02244d1896d011200344d1866708e22b1a333c08907220094561834d0ae6049c3dc46618fde15ca31acbaf009116f6232846115e906b60d6873e8723001407580250b7a0e441b482291dae1c5c3aa881f132229f41a583850b6a49322dec39109a6008453d45b5a33218c416241af90321c443dc81990ae100160448005035e2b1438789b8892b1c3c0448ac5004a274c2d0905b13c6156c296855108ca12522a8c3710b7906be04480050b6a06bc9568025136e14042a841af835e268c1b58ac108d23dcc30bc631238d16d6044800513221c3c5344005801a02240028617158900162da800d000a0ebc3ea461780422c2a033c55b00422d3423285b90ae6019c5a9460d95d604561b78912800b003400285b5022a0dc42ad852d164611942dec57324623dcc3dc844f0d3611f48f545b98a16043208ac5b506e200940068477084604547b945b5801a08460448ac4807f48cc95782b524cd003626982110112009446c85bd0112183400685990b6900362e6800d011200942dc803e8c1b2b242468ac08b7b29a42de8a8108d648cc9579267056a) (ReplayFast.packedGroup 6 0x841b88087113e048c1a98b53063210da051c371010e227c0918d0b018e2d942d084bd15260ddc069855f00be2d42043c0c70046021c50080a30ab600bc51e8a370a3e077a043c023018e11240438a228893048c51d818f0dad10de5ad851701fd028e0918023014628ea206cce90ff5017e348840c807f00fc02f8123086e284c2248a6b17ce21ac560444980be00fc09184371426269456a87ed0f861d7c43e88d315a510de02f803f0246001421b8a6b0892206c6e18ad2889300fc02f8957134910de01f805f02460014435844115b214b44d2880b086e2b4c3d08ad6874b25ec4d384bd0de61ee42b8851713550ace50b8be715bd08c60d78d5914dd017e67d805e835f2b7c2208aee80bf00fc08a89aa807f1c3c01f805f0042048c4c9897f02e3168425e403f8e1e0014435805f007e00840918993035e41c42968dc3138e1124724405f8042017c38789b480bf00fc010805f10d61c3c225897e814b3b2c177405f86e205c400283610a5a15740bf822110d606b408c84d700de2724492850b0c0500fe387803f0042048c4e69101132500fe387803f078a008409189cd1a1625fa01fc00f0092017c0528fc5007d0296007804905de02e44c484411301017e0918441139900fe02f89f113c60d3c01f846b13d5017e0028361001e01241b88201253a11fc28287b70f7241dc8e691cb22423dc415987991db60294307805f03461a14341848302fa0e944f0884304624592241c3a5110111be1a5879e88c3048c51a8d0b16a111160918441152510de62f8004885f227c4c0419f833e03e411244279eb6147c20592c1202109f613e89ae884711a4470440d86320d2c1b488f50b7603a4468875d033618642818785239e1fdc2b943ed9e7a00121eac9831a16278a1e2cecb00090ec622089e2836f1e5408c81b72389003e007883700090ebe0028a2686ef3c8c0634373840210ba1b6c09513010c2e139868f06250ba628f86a50d463e0c33b85c504850b6e17e86a2855b157490e427d81ea2b62036c06d039508ee1bb90e4845b3d5c1e541f7865649ea03bcf5121e201dc11741c18a0a31fa0a1d0431ea201dc09f41058cde4292032c445236900be01780c708ee050c0178065020a0be42258adf1b862b0a0a1c50d05590416017850d00ca00642b887b7102a041412e4065805e14342db85710f861d7c0a18065018e3c8c225887d15de021c562406590fa01920a1c353005e14342b887b91db61ac430c80c708ee050c0cc81a58d8219520ccc50d0ae21f0c3af8be7089621f453741439f8a00bc28685710f861d7c3db881517ce050c082802f0a1a15c43db881504b9050e43e81c0810b0c6407f4065818e3c8c0a0832716a20db45c4402f9f8a008c04a8065005e021450a8f2f144902160118065012a00bc09a8a24805f008c03282db005d01960328023010a285c2dc8a4a810b01940a18085018e008c04a815598ba09ac13f867d101231ba042c441099e008c0aa8085004228ea042c34b004606640d284270109069601185b9146d0666063808781a611dc3158c55213231141b08c0904a60fb4260833b051e41f41698663010e0c3a0aac023018e11dc21b82ac828701941b5814302aa08fc87c8571033246142244155804616e45034143899e008c4fe823f086e15c209ac10510ad0196063847700ca04d20a0c1050f9104d60638623026a008c51389ff0372288a09ac0c708ee035431590e3028a33a41f688a7037a08ca032c0c707620cb41948c8702b23b2c069802300ca04d481b822f0282010c2e841358bd228b2063c135018e008c00782ef02aa050c51e85fd145e422c50641438046031c0a18155826a234c01182ef018e05542dc8a5482ab04d406382ef00460dcc6e19131065633fc08789fe82871664185413580460bbc09a8a2700460bbc09a80c7149a050c67984bb021e281209ac1430046031c00782ef026a297c84687b70ae2142c52a413580460bbc0a18155026a008c00782ef034a12ec50641a59266031a0aac0c708c20dc410081f68287008c17780c7034a008c17780c702aa031c1b880210046031c177800f147a08040a181f78ae6153420287b70f223b5c26e8ec4834b008451a4155804228e2063cfc50046055417781a51426031c25d8a10834b008c17781551436123450b4155818e08ec063832702a9031e01182ef018e285c01182ef13fa286c01180950b1e2852063c023012a0bbc0fb80c71482291451286050c62118493340c7834a041401182ef144e0bbc063857f08c228aa063c2ef0c2e031a0d2c02305de1814318822d149a21d40d28a0508c2240c202810f0f7247ac79586f31db6005e2418016845b0bbc64580c7818e499a0fbc02305de00bc01182ef024e15cc0638143120629340dcc36b09b1049e3db88150a561f0c3af87b906a628d40938a0082ab008c177802f001e055451e888914c5055601182ef005e055401182ef1456008c17781f708c206e20fbc0230bc106e66668a2c82ab008c05c800f05e6034446e83610a6e008c00e856b06f608cc7e381bd009e010c02886df0292191432485e10a6243c476088671d7e372c3928e868203040482b806d028d050e2308a38818f1184504402f8172006450a40239f8a001413e802280570a2c2b987b9209a0ca46dc40238056050c011402b800a))))) (q (q (q (ReplayFast.packedGroup 6 0x29bc0d9828909b502562b887b90a5a41c472440898012028c5024069801200642b887b90f861bcc3af809506a212f43e2919b20b602c40348ced20e218646fb8a2d1e3a0eca034c571012a01a440d8005001215c43dc80950112006408682150461025600480870dae3f14554408990d602e42b887b90de612f482d8a2c810f0dac00c80858fe6155c7b84069812a0062004c019010a0bbc17c81550012085400c40098012021417c82ef00323174561870f010a002417c81cd134e0dc446989d300d2276421780490a3e19ac945406980320e3c4bb4009810a0bbc00c8009063202240348141010e0dac43e87550eae1d7440a8edb0f0a45dc34088d11aaa21bc281866500923fd424381c502421bfa034c0090696021418c82ef00d211dc1b58ffb0c622f3430c864e80d30024042887d0eba1e144ab8009010a21f43ae878500d21982044c019010a0bbc00480b5028221f43ae878512ae0dac1bf81cd2452022205ac06900120d2c0428319039a083c07f4087820e401a034c00918f20212004c8d3010a0bbc2af801906a6021c08b80090a06143428b8049016a121c4ab870f0f723b6c3578665252a131c57583b902ee159c06e88768013006410a8085010e01a41a98ced0ae21ee476d86af0cda045c0e680090202012428f84691cf239a43238e771ce609a42f14101810a00641778c5d127101a6685801900d20854577406980d215c205ac1cd2505021e0438019010a0bbc62e89b8810b021405a846906d600642a685571ee502d6042810108e2234c05a8a4a8203234c05a808500320bb417040dd8b52401c0f540b5810a02d41e280dd003200140d5836b0032045c211918f1ee5037600c800501ba06ac14583610406234c56f817d20e600b449a40dd85ca001400c81ab05160d8405c837911a606bc01fc17f055a06b4296803f023102d63878084814b0a2c1bc86a704920a2c1bc86a71e2609e43a68265054102568238004810b0214043c023012a00640aa80c6810b234c0428983010e0abc052851f0b2a2612052c36d131248a436b4087810a0064043821512f5021e04284cf24a20432042c203003200140d58085010e129c4d3408787da02e400c8203000a021425389d90a0a0432042c019000a06ac1f680b903d200147978018807f3d7426b40199f8a02d4043803f00320214052831906d621f43ab86f3097a1bec46840a5810a02d4043803f00322a3425e86f30f7215cc2328b4c810b00fc052810101ba0c9c05a81cd010e063c0424101816a00fc00c896d10f903761b5803f003202d418c808711a2145c4e440a5814a021c5854085816a0734043803f003211841a58084814b029405ac087016a02e451e91e5007d02e6002802310d502d67e2803f005e021c00c80b9016a25fc0938956816b02d405c802f01ba0dac080852d0ef90406043803f0032264c11f8baf1391037605a80b9007e00bc0438019151a271c4ab87b90de6466c5a681590a160f1c0d990710a5a1e1c4528e90816b02e401f802f010e006405a84451062040205cc03f005e021c00c856b01720fb44bf8a3508d20d2c1bd89570e7648dc93387b9244e1a043188edb06c21ac430c82510c9e037423d40b9805e021c08780b91475043e043803f003200147658361020202e41cc837b1dd648dc29b8681036e087a080c6a9030a2d4205cc4eb007d02d6043803f003200bc4c981c11399021e67d808681471ee43e186f30ebe12f443e8d0b1551021e04382ef007e006405180b5017200bc23b8101021e156c430852b10321bcc25e8571022a140c559823b090e1c8c0df88a7019e22ec0a4410f90c225dc2b885170a56206437984bd156102e643085730a56206437984bd0df902d604380a3007e0bbc1ad8f2311e20aba051c087007e006405a80a310c215c428b852b10321bcc25e8aa4816b00fc05a8327010e00fc00c88610ae2145c29588210ebe21f44ef40b5810e073401f801910c215c429588210ebe21f49414089839a1eb41ea40879f8a33ec044803f0032043c09180b9010e02d40b881b913fd05c601f8019005e049c2b9845d040a03543158ce91ed2302c205864f0c62190464585f3084e283205ac1b912f1021e044803f0032043c09180b9010e0b4405a4087811200fc00c810f0246021c4bc81c11311048e01f8019004606e408a8998821f043c08a8a4a821f008c08a89de81a706cc18940b986a60dbc063898712f2260c087841f03fe0b9c236870505d61aaa044ccfb011216c401f4089807e00640448023018e3b2c19380b58a5620644428a2c811302241e281151309022601f8019010e110404483ed130612344c34089876212344f8408790d602244be405f987e12f201fc03f0046017c0438123142602d453584bd0de61ee44858570816b017c043803f0046284c091837715a60dac18c890b11a1021e02f803f004602e410c8087016a034c02f811514e1034e02f803f004602e410c803f06ee021c02f83530c1a0c6419240b584ea12f2051c63b0169021e01f802300be045450c405f807e0084091808702e200fc01080a306e2021c44f812300be2a540698c791519034e06384770a3e1b04547851708ca3aea02fc03f018e0084051855b010e048c1bb80d303be11dc02f848702460d4c5a6851f0a2e33b42b88619081a1eda0efc03f06ee) (ReplayFast.packedGroup 6 0x6479e8ace804b00640028b0511122b7200cc0190a5a00ac002802500323cf458a4025803214b4007802500571afc447858d0a8211cc0324025872e001479e89c28033006401286bf0e590096002800f00320da4100802512362d9c23f866f22e6201c4068b151dae20543c8843d0f36062c114822723321dc42518c0901de03b40d1860f0d0a1a0c1d68b62804b003c3448019840200642978021139a11fc8b988070f221afc202858d08e6272a00cc00513f222244e8400f804a3b0c01286bf0a5e223c2c681110a8211cc0328607001e00ac00c8b0b0ece2c9200cc4730c0e003c2ac83610712056400c402b938e277c4f089e30a0e0eac07d8de2801f04444d48aeb15da2bbc12c800e80330444100802f04b200645a88b4d00562d3a00cc05f00322e1c2838dda803311fc10080190e2232d202fc767171d00be4ef89e113c600ae283840508fe0412012cfc5000a2bcc4f38b2b000a2d5476587671725008e04991f8803319bc3cc8edb0e9e12a420a8244801f0eac2838de280131a4468f4005800a00646b28024800b3f140028019001234840028019001204d4017800f163d0026002802f0012031c011800f0056017c2df80670dd62b942ad87df06422b82033c009001e017c2df835503fe2b7c2d08ef916d6057c0ad851700ce180a02fc009000a031c007802308ee285452085a1121e02c40a280eb0c7248ca015cae7148e1bac5b84009801e002400c8005018e00bc55080c30d2246c41358cb709f900167e2800f00320014015805f255a0854561402b800a003c4db400580560d540ff800f10d601a4002836b010a4a94286886f018a1fcc67687b70f72182c3428683047a3b6c3989044810b003c043400590d600ac00c8005001e29042258215056501a60158355000a003c00c836d13a6463c062405f801e0e82015c00f00122a6453e8009001e0dac0028a0300320aac435850d00be3dc2002c019000a411c034802b0109021e234836b06aa07fc93392370ae617ac34187b70f721f0c11e8edb0ebe41145968df70b8e182c0b6402b803208541aa80b9000a003c00c802b06d6035c41a8819103e1bcc3c28735042500ae002800f00322b7c015847116d5021605c800f010a1edc5d789d4810b003c4e9836b00320014145881522ee1aec340863106f242341ce82c9243e02d44d3406980320014823800f00122a641838009001e001400c82ab24ce017e3188194801f00640348503001e031c02f8477010a156c0438517097a058442087030e1a330c76b88151026199459686190112121c27284c70986014415b81a515d502260178fc51715021e06385030ab600640118087090e1a6c40c87110f7215cc27284651a422862043c02f06a2008c52c84650ae61ee43e190710ebe3f143ec8180810b003c00c805f2202008c0348087011212f42d080848113003c063805f2202008c1688a2c810f00bc011928114c50216690820e80bf003c06380690012006402f850d0a2e021c5598085154a1b04174408588ee0212043c5170a260252042c35306d61eba02fc069001e0d4c06380230a06002400c802f141a017c35791730cca282c2ad8487140e3edc94a885108ca01442b982b70f6e27f476b8815178e24043b8405f900e20443c285730a420222007c069010a003c04380a301ba012402f855b0fbe30e202fc0dd10d6440402f8a2c81bb14342858a290a1614344ab835100321ee43e19071209a1d7c3ec83591495028e0438069010a003c880850300120064051804901ba145c25e816110821bcc3868cc30f72204c3328573165a117430c922913be156c24386c110a219442d0863d0d1a0e9206ec9890ab61f7c2f289848147133c9284087801e0214034850300120d4c04380a3009200c407f85130a2e2ac42ad848712ae1c3c3dc80dd14e103fe01885030012281c2888471141615cc387855b090e1ee44fe80dd9db608142b386af1eb6199420588510d19028e004850d0635021e0348085001224744bc400f810a01a4177800f0092142c04380a31a3a2952051c08500d2003c928408785de00245034085800a0214034808701ba040400280ff000a006403480b90a160a2c281810d0ab61c3c0518aea821b0c7c05c41018172142c0028019208e00144ef80ff86d6322c11f86310ae6117483e40dd800a0064823808701ba20c4034808701ba347405c850b170d03760028019208e01a404380b90a1627a42c789de81470df44ab87b90de63b6c34d8443091612241dc83b70b521002043c0690172142c00285030032411c00480870efa2a9204ac0091561021e004899880d301a404385711f8a00640ff83510f6e1ee4379905b2336059c0ae8067097a008c04a802f1a42206c52840959036285a033c8151dae0dc47c68fe123321dc411e8066810f3f1404340898046002400c89fd005e3484506408780d2002400c80870112348405140898112021c28f8069018e11dc2998e68810f02540048087155502260348023010e02242b840a3810e29ba04ac02f00d33f140344085a08e0062034c01906f201a40428571103615c43dc86f3097a00241d7907110d620dc08682b30ade01dc1e38e44810b021c034800914fe0024502801910d608540cc406980d2025400c80a306d6021205ac1070b85028e034852d003200242b887b7211a)) (q (ReplayFast.packedGroup 6 0x1dc20edc1fd1afe076c6f942b788e61952159cc33177e073c62c42ad9b8647940c0800302f6425438a86db23a20aa602580ec85430dec8628899109d000e6e182a102ee000c7658122800700940ad80ed01ea05f408b84bd0e063b5c795823b03024794001863b11650a866e1817d1aca31740ad8123097a1c0c76b9095042a060200cc01905131a2c28d426982fe0094880818284c3070407d820e84a306cc85a8107105109161af8cf88067095c019423f8baa1952055c0ab01b908ee7c080ec846303b4457873c845b06843bc4005800a31c2115c00508bd0896002876880a700140294219800a236a109c005241d083e0028a2083f3001447e41ed800a28c20f5c00510b107a600289d083bf001458a41c5800a2b720e0c005147d06fe002891a837700144f341b9800a27d20dbc005175506c60028ba2835f00144fc41ab800a2c120d3c00514c906960028b96834700145b34199800a2cfa0cbc005174906560028abe831f00145cc418b800a2bea0c2c00514f1060e0028ae883030014579417f800a26ca0bec00514a505ee0028b9282ef00145c64173800a2c820b8c005170105b600289dc82cf0014524415f800a2e0a0aec0051709056e0028b7282ab0014507414b800a296a0a0c005167104d60028b3c824f00145444123800a2ab2090c005156904660028aba822b0014551410f800a2af2086c00513410416002898c820300145b140ff800a2a5a077c00516d103b60028b5481c300144f740dd800a2dea06bc00516b9031e0028b32814f0dc42f688190e221dc411386810735012e025914306f2197431e85c1014b18a48be404b90ae029c025820306c2031c5f080a48097215c135804b05320a04053813721b9012e42b80a722860a2c1bc80c705422f84025824901c20b8c34340c78c3218a400080a4818b09242bd82c8818706cc21a827b032d02e61949088814711fc283885c812b045c02f4007800a00345cc809f014600145aa8af3012a2e4c00382d081470034042409f800a00345cc800516e62ab48f181ed01d62d5431d836f035214b45cb81b106c62e4a006c0b9001a027c061916b018a001404d918705aa12fc05190bf0a061f045d28c7f17450316002916b06c62aea061c00522d62e043498b20813f45ac006809f0136461c16a84bf217e030a04fc00515d2008404f40c38f8202aa05cd16b001a0014209809b230e0b5486584bf0f822e945bd8ab5174607fc202920a8157001455a91011745027e2698390801b45ac006852d10461b140ac819b018602e41b59009000a027c58040a3800a028c23b80ab173d030e0028abb013f11dc051400da2d614b404f81a9001902e61a6852d1046026c0ac81730306229c09f80b1041a1c0c3868815102645dc05ad289208900361b5800d000a104c2968afb0157026c362918721e208b2006c52d0019027e29681a9000a45ac04f8a788147208c0dd86c4813f00148b58abf012a134c54b4095840210142958819103a207c3a786db0e2e08ac31d80fb071902266798754810f00145909173167902160028b2a80eb10c4867406b80d2001461d4069800a270a033c005171a27bc1678b5c80cb0d8406f8119053d017e007809e805700145aa802115e5003e015814b001d00ae02f802b0d7e14bc1a0800e80bf00ac26a800e807f15942f3402b801e00ac002817b15d23cbc590402b801e17f4007802b18ba00fa015c00f02f600ac1b5805f00ca01640028b39058a1014231830880cb0de4101836105161a9c00c405f800a27d44e18005001e05ec4d98201080a3cf490589f880b30014567402b800a00ac595403f8abe09b4906826b23b2036413f867d034e202480380ad087d00ae002800f05160d841bc802b0cde00fc5cb402b800a003c62e8b93080a279c0d58af301e60d4c015402f8e221c5476d86db235e42ec873402b86e2080435788071dae20543c8822509ba1ae200cd14304d6458c124400f8032003c01591a70a5e00bc584402b9f8a00642ac87a700b200ac00c91a7001e017c1cb8ac280bf469c58b4059803214bc017cee3055100ae00c91a7001e26dc00c852f234e003c1b08ecb1e7a275c4ec8bdf13aa0eac28386bf1d510066002800f00320e444e88025800a02aa00cc8d3000a003c0128eeb005614dc3408ef516e60d9c00c4025800a003c012835f02fa459433280ab000a279c1a780590d5d009600289dd15d20e5c5b94019800a277431d86bd103a1b6c8e892071641003e007849d000a006458a802f001d0066012800f005e0064438802b0d02001402f8b3c80573bac29b91e303660dec0154019801e00940178eeb0a6e478c0d9837b00320b3c61b832b086a0c4413086810571017e7859172805f3bac29b91e322c206cc76587fd023201d403580d303f21a3c34b847b0bb50066002852b1032270c76d8f3d00310096002800f0b62279c0d991e31dd614dc8b08025165500ae069831100ea0cac7e0821e804b00141b08ecb1e7a1ff41c48b93172e04640ac91d108fe19bc035878903f21e648e44019a2e627e2007c019004a14bc35f888f0b1a150423980650c0e003c56c8ad507922b5a007c00f0032009435f888f0a8214bc2c6847300ca00ac30382cf06d604446f08e791cb2329424d827c8057223c2a080650c0e14bc4d789ab079226b2012c005004a) (q (ReplayFast.packedGroup 6 0x17c01f910113d615543d389ab004200644e440dd8a562722055c055018e275405591a7074902ae06389d5130a02ac71189ab074200844e440ab818e27541ae80ab135600c416440ab818e01241b580550b3a0db405540d780aa1afc1b5855511fe14a42a0869b10321c443ab91990ee2089c91f86310d021a7c328866505b6330c0e88052818f180402a40ab841600fa033c2751f15015602a821900ce017c0a5836b0b561d5440a80ab0a56035a055c21500aa0864070806700be052c1b585ab0eaa3b5c84a818a80cf0dac01f80550432019c419814a80cf015410c803f01c200941bf80ab21f21ae435d86810c62031c3328ca51a1e019a063c055043243e435c86810a5a1a8202ac0dd00aa02ec063405581ba065c1bf811d001a0154063411d823a087405541978316037426983a281bb03741b5834f032e0e0c3aa88150a56085406b419781ba0dfc018835b0592031a06ec14b031606c40cb83b501ba031c09483a5857600fa0d8c14b03160dfc01080d7036214641ad41b18316008406b834f0d220dac1bf83830b761d540cd8ed7102a427c0d8851f09c90e8e01080d687433cbc4dd439b83361a042c3804884cf34bc4ef404b869a099c379875706d60e143cf8703022e0dfc1b4883300a60e6c033804b018d0e6e40a912f07362b5435f852f05710e6e8468019158d0da65a1804b163109365c38c731715082e105811706d20122105c24d0736082c5bc439b8342340c318839a849b088c4ea86bf0a3204441268de086d308041b8859d0e220d3c3678717103e3b6c1cb836907422c6428c8b0c87430e341cec04b16ad0e36239862b07190db66ab8710858b1554294836d0dc5082e10580210a320b121cdc4790da90da61b4834f0d761dc48ff86af0bd6182c341861d0da21fac69c8670871b1afc8c0865086db14e494b43058ac616120fec3051345074e0e9805283b707f42c981da84f3185444941e38d1e18fc13c85fe824333d438b881f0b6a088c1bf8117004a0444079812106b23742090c0f30446045c08883191ba500fe01f8aa502421b0c01f8393154900fe1c68999069e01ec01f8a71117e3cbc547403f807e2abc1c689990f022a3c025807a807f04842b2807b071a26641bf862b108e2a3c0f18a9b21c600fc503857906d90e361b5812108f21afc36a86550c62186425542a3880a200a0f8c3bf25660ef205ac2a3038200140e282e5071a04040f881a30a5a0e6c0f4805f01fe349c87c870d102602d43b8439b86fe11541ce41f18546070400281c5220245cc33780ff100e203402f8ed70f36026c24b80ef08fe089c0cd86c503e2140c8c6438d854607041c681a3220203fc3d4805e871b0b9415181c1073603fc00281c506fe0d4c1c6838320e21c4467a81e9073b1f5c006439b8b9e017a1c6c55b06fe1d543ab8ed70de63b6c67a81e90b9e03fc633800c85470714002835306320ed4077890d11ea068c3aa851f1dae089c0cd82a3203504362798d550cb20432151cff71249052629581c4828f05240a380c1176d04363a0866d0f39030e1c68215071a0434034839923c606ec27b81b306f607a48b08ee70a56206476d802323fe3c7c06f861905460a9419580c2821b0e640dd8069071a0434082884102da0c0c332867b1986058c0d743999b8601a21c7c24f05b90e360bf838d03d23cbc034438d804205fa1a8c34f01090c7e18f815b069a045218fc34b06a2048a161c0b905850c6e07a80ec8067237c0198300861b1744186802886130094603815a855b10143a942a9855a06ec183855b02f602143c082a8860f009418f42ad80be06ec18382ad01090c1e0be855d034a063c2db802502b50b1e16383d285f30be41848307063636921bbcf4d1e9d0c5e1bc831686df390c1d180511db90db6552890d15610d8e1b5836f01d90d6e0a580dd063205da0d8c0dd02ee24340d8435987220b3c0ad434182f60b3c0804325816e01ea190cc4101fd0c7e0ad812322020692093cb8b024e2a9216ec35d05ba19d4180431b86120f8c6d8430985f20c1c1fc83e11b4d0c1e1fe83fb0c110be63b98eb907fe0fa475742ed85da21ec402864285df0da461541dd83c238520e9c77f03a6073c0ee8e1483a736240e98d7e85db21ec17683f107b2369a176cd9f07ca3a72175d1dd17fa2ecc93642e986d61aac33286a485cf0dac24042e3a1f21ae42f5835503fe33941c288690cda1d5c30586d10de61a6c3ed890f08fa187c20c874e85c3174486c802885a305cc042884103d90b2616c837b040a0d741818cdf04b619d412084d10ce50b165479149161908a61b48c850451049e0d09008814711e44dc407b858a27fc09380a314d2159435f807a858b028c534912f024d01ee88581cd00f60b941648a8480f7049c35f8127014629a42b2910b14fa44bc711807a8147028c35f81268147049c05189ff0a5e0b1453f836922d626446128717103e0ae2164c1932231028e0e681270d7e049c4ff80a3150e442454282c91322088c0798523132227fc54080830a2a362435a8dda81472a0428780a31cf10b2609384790b1a0b240518a86859346fc09340a3858a29fc09381a124ea1c4c36c8529150a028c540407b824e15945438a8513fe1afc6ff8a8115060eac164837b05b2492c119807b120d0b262db8a7c858b3b0c09342b9a102) (ReplayFast.packedGroup 6 0xbe1fa802e84cf0fdc017425b87e600ba126c3ef005d090e287802e8483141c017423f87d600ba11ac3e9005d08761f3802e84330f94017421187c600ba106c3df005d082e1ee802e83e70f6c01741eb87b200ba0f4c3ff005d074e1fe802e839f0fe401741c986f60c320ddcd27061106e61bd82e08147028c042400986f20022006c37f0019018e8f18062808304dc020408d89e202320d8c18504d206aa0d7c183041e20cc0c2419da3160a1a0cbc1c9020609dc18b418b816a0e42033d0bf00cd05fe28a802e8107020c017417788ce00ba0b6c8b3005d052e1b082a4824f025c0488028821b07ec3e68052820f07cc0e941058a92123c45e802881d70f1c01740e581d60e4c07240eb8d820396012815b01ca04840c140e5804a039410a835881cb00940ad836b022e3f0c67288691a661d5c3ad86650c3205c43798edb0ef61d84487873d02be02c40ac855b18ce1ab401780490752020c233850f088d03867f580ac81bb365c70c81cf1c11035e33c86750189030e0c98156815b0be401740ab847e0f02034c7c1005d019e176802e80cb0f2c0174055804a012e034804b0186080c25381e9073206ec16c805506f605fc3da889080ab012c16c825b018638a4101835f19be09047b290af00f201540168347051a0a5c219405586be357c032404b873206ec02581af02da030c02f890d0209012e0348399037605b4061805f020a0c641a581eb0926012c0bf8ecb04020ed447a81b90eaa1d5c3af8ed7102a3b6c3b88fe11ff606742f586330219012e06180690aba1ff417d887923b500fe056862e805f012c7e2817700aa14a4033866500aa3f1402580d713be05dc017803f01ba15e42a085650dfe02ac0ac8f1481bb00bc01f80670cca012c7e2817700aa155406b89df03fe2e1c1e68733080a1c2438685350f0611f48b682ac80cf019c017803f06aa01547e2804b01ae277c0bb857908e6159405587110de63b6c48786b301621e2a033cfc5009600bc5c3803f06aa3f14025817700aa035c017803f0d7e442c2b28aeb06e2099a02acfc5009605dc06e8aeb225e00bc01f8fc500960d54033805502ee03745758565171207fc5258f8b0e1a1c7412640679f8a012c02a80dd15d600bc01f8b8902ee07fc0338a4b1bfe1d84386824c80cf3f14025852f02ed01567e2804b164600bc01f8fc5009603745758b8900ce0df48ee8a4b02c644045fb8b6b0c32012c7e281770d7e0152033cfc500962d34017803f06aa03745758b8922022dac0708067149503860258fc502ee00bc01f824f05d503767e2804b01ae277c11180dd0e2202aa06ecfc500962c8c017804b1f8a1bcc456835d05b21db401f40d79f8a012c06b8aeb06e205dc017803f08f245ac35f80dd14962e2c3488523060a2ec40cd877917110376267802f007e012c7e2817708f245ac35f8a4b024e4a34116815916d60b145c440d780963f140bb802f007e07fc8978565221a0dec8f28a4b1dbe2d3423c8b8b01d618ec1aa91550d7e37fc47f8503170e2e242028163049a11fc8d987930e1a1e5c36d820d094a107422b402f91a6012c01780e5171100be02580dd15d605dc01780d708ea157c8de83711716321c0ac8cd716d619bc38d80e10422292a072c04b02ee45d406b40e1809605dc294852f17121c6c52540dd809600bc6ff817681af012c0bb802f1bfe012c4ef80ab0e261b643888aeb02ee017c52580d7009206840798201005e3fb406e8b890a1211fc3a7844d09c5037635f84732371035e025817719a200ba055c04b212a2baa017c0ab0096035c5c3802f01ba101402589df08c62d3431d880316460bd457540dd8096035c0558479005e2d345c391bf0d7e45548b58529171637d40298b8908fe2bac0d08372805f012c06b80ab005e44345758201237e45548b585291716014c5c48dbf0e320932017c0d70156012c4ef8b870ab2101459183610d8e0a2c57587cb0402425407987110e321d3c23e86bf01ba158c1268b890a521b942618b6b0cca00ba06ec0ab00961afc3638aeb0402156465e824d22162e2206bcca70157012c469817680ab2f8c25b824280970154055804b158d02ae055839700962c34063d0950e2e207c2da40ab8096031c4dd40558096031c4dd804b108e2c34055804b018e015435f8dff01ca172c6e240ab809601542b280c70ab2017c51482351172041c33f8b19121a17c4597404b809600fc765804b007e080c01880ab06d6015406b824f030e3bf416c8c831e7e2e6c0ba86651aaa329440382cf00ca2b54138892481af012c01f80d70156015417a8369072e2b82025c0d70156015415d86bf01ba012c5ba40dd8c560ada06bc0d701560154063805f007e0dac29790f905ca1afc17490710eae11bc06e804b073903761c6805481af0d2c06e80d7007e0384055814b0316211c56a418b8696037406b803f01c224340a58af706d616ac3ab8edb06c2015462e828b0f96355433286bf2221052e1b585ab0eaa3b5c84a80aa81c302ac0298a1918ba22fc51b40d781ba0dac02a884101c2014c50c847301ad037602a856506d60bd401f883301ba0386419910114ad03762bc80528157031c1b58055069e02ac0708985108224342d5803f13d61d5440a811d13561b1c06e411d86d616ac3aa881506320ed43b8839b0b75038605580c700aa)))) (q (q (ReplayFast.packedGroup 6 0x9e29588191db635548ff85c70de607fc39e890f006a12643a784070812101430f86ef0179003e02a802702b6003c025821504d1009e04a8055001e0dec07282a9004e08540788049038e431434884cd11320a8477381f704e2082411040f181ca069404a817d02ca19bc8dd87971e56003c10a80ed009647440bd80030109009e0d2800d23ca01240138c7e81cb003c02580e5108e08540d140e5812a003c486910100a600340da81ec812b039402a804b012a0c7c1b5800d03fe00646728fc31a661d543ab8815047a3b6c8bb86bb0cae0542072c05500960254006815b034a1f5c0f78048801f0154025800f009203c40d8800d01ca06940af8841034e006409840e5801a04240ad80e502ce00642938ce505de127c71d4109823e0032078c1ab034a056c025809502fa05940c0800f00920aa4084838904360cac1948691061e002413880ed1f7e03c46e641098356042c076804b012a003c024869106f209ac65b81088217012c04a801d035605f40c082ab01e2042c041901d1ae506ae02580950355003e106800f0452012c0d5c1ab030604840b341ab845606ac486820e8457012c09080531d960a2a114c15b034a06040be8dbf0e221e64191420d80960034106815b034a047c0c0420d863e003402582290306057c072820d048108a618f800d009621040d89101034e083600c80f3045106de0bf8243036d07ae761804a836b012c2d8817d18ba211c0e041959b22364c1058d94830b15747dc84b480870dec8f285d900860144298807700c905ae9278b248247160474b401b8ede12cc2d1812300363d3a0b4d129209643c4166415582aa3a9c0b48e9a82ab05540b4826702d505560aa81f3041a36c20b5c1b51b4905a610e823f041636720aace9d1d6600bc6d341238b4a0edc20841199b1208746c341159b1605ac6c4410f8d2223ca07fc25101fe394c0f58e5e81ff09341088e4c8113331c388407b869a07fc1c28ca50eaa1d5c2e3823d0de63e2c0a081990c362284766400d801a0b640878185004232c407f400d822a3f14091800d02aa0c64087818500f63f140918021247e022407f400d9f8a048c15b800d02d20ada087c2b7049603fc03d8fc5024614ac40c8edb021e04541ba8302821f0adc12580ff0a56207436d88191db618ec03d9173021e10b40ca811901aa18ac23b8f690ca603ac201886c8233065408c840501d608ac22942b79f8a048c025884701fe01ec15b8f2f03090ade7e281230096211c10a80fe83cb090c04181e4854f0b54146cff701590a2e0258059024207b2072c0e50229094672d8e4f041639aa120c0552202059a0a8c5eb0c6641140a88b2c81873c0c061812684630ca43d241f58f0205ea0f7c24118fd06ee6da825b1b4106d66cc825b1b4d05ae12d8d8481332fd414582c2807736cc6da821d1b51008e011803b005e07a46f2403b9bc6099c6f640238f9e168c7a780231bda08fc6f44023846a07a46f540199f8a001608b805500320d640028023007601ac0da8159012a048c0b581a501da045c04a812303023b8c0d681fb013232d438886f3037620ec0bd4005836a0564011811700aa025400c835900d600ec167800501fe07140b581a31dc606b40fa81fb0336026411387110de6349c41d8340836b008c00c811700aa06d4167818a836b02540c08231024500660da802306d6045c02a8095003205cc03d805921f216d20dac0190109047e8a8905a819309241c3403b9f8a00ea054c00f009100ee297803a812702a41464067897e019a01dc09300760322069cdd7047e3772064c2850a4e14b46a190fb097e0f0415b8d851b16082c6c34093822e00ec8ec806a8077045c293804901263d44075852f022e07bc0e68df91c8a14b401d8e4d0192399a01dcfef217e398c712803b1ec1032602a81ef0a5a1a646fc8e451cc60bc4250815e804744bc011403f8aaa121c8a0803f0aa5008e7e2825106c6045c035809521f6034c167811f0c560c6c31d81b306f6008c18381b5035a01240bb80c901d60a9c22c832b0db62f44188411f84a2025416781230682047c0dd40d384a20d8c08b806b004a0d6404a831f01da03fc87c9101034614b406983410376231c3868813208a0bc416240d38a5a03b48bb86bb0d0218c406986a1182e09cc2e942c59df2330c3818665102a40fc35042b781020a1c85f82b71ca6083472f42b7847e099c72642ad81d63692146c42b082109be00883c083af360c72481d71c19093e2ac800f227201220d5c05b056e2bba02dc1ab0d7e016c57e8473051a0dac7e18ecd0eaa1d5c34088151db61a7435d86650c6238ac7c8405b9596016c30c82db143a0b144d7836b01d221a457282cf199e093c56c826f0559016e1a781ab0d7e0b6c50e82c500b6193422e8631080a0dac7fd911d063209f46b28ae4851b0b144d782cf051a2b2c56c8c5d14e90b6e16289af012a29d4146c28d15950b1656581ab229229d4146876b15dd0ade76181aa855b0b74132428d851a0dac0d582bb15ca20cc50e916b135e0b3c00c8ad8851b0d3c1b581ab051a26bc699838515fa1d5423988150be90a36565834f06d60a346b68ad8851b06ac146836b108210844348ceb15c90a368b58a1c847708ec0c0427584ea397c73981f31ca509d613a821d04b6393213ace5d04163942134c8470721) (ReplayFast.packedGroup 6 0x5e15d89bc801f03ec4e54007801e11e423b8007000611740a080590b2e077a007c4d308ee014c0078fc508f2092c0038117014604d402c890d0a3205ca007c01700320b1c1bc874303c603142d2800f035a009c050808e801f005c00c82c703c60de43a180c508f2003c0038fc5001a09ac27f82310676138416840278a5a0bda00cc017001e001c23b813f24f21d2400c80e7009a01a200cc017052213fa00bc37900320cec15e80170bf20c3a00cc10306f20ddc00bc13b08ee09ac013400f8aba003c09c87f50435003e27f855d0406092c23b8479065a0d0c14882930822005c09e813901960e240c28277001e05a42b484af0966019200bc32d2431003e0cb84fd09de01fa003c00f0c8e0e4c007864508ee11e400b809b230e0b5405d8f571fee17dc0328527003204fc16086f7000e0a3c0a54019a30e094c05d82d501a20a6414b8007049209b415f4017801e191400b80191fee010200cc13d11f5005e00786451816191c23c8477199e0064142813b027a024404b90410132041419780a5077e13a400b828f0c260a9445e832b06c209d428f856109ce030a00bc14f002d00666678477001e191c23c904b00860064013c0270501006623c800d001e11dc029863108ba04ec09e809900aa0064420817103060a8c1c8405588f2000a021c0d1244a02942988574801f003c021813d014a11dc04b83bf0276045c02a8e371cbe36f47308dd7056a01843e38e2d04f6389202ac055041624fc72a40559cfa11446ee4043801e01060348477006b3d5c14340298c7603b2013cf5700d1003e7fb800f05090066076817b0b2e0602007c00f027a02941e985ad0b5e410c8818ff7199e005e13f818d23be1a72007cff708f21924007813b027a410c1638d3f0172434c05c8f090562062c015400f9fee0a12001cfc5001e10b40018027042a00640358327001a07fc0cc81f903be0504202863b0a56206440e86f31db61b9c3a786db002d006610a83630032009c02980350006003c216802900960c9c006838100f621a2014c035042a000c0204027842a006400180290096009c04181ec804f00640018029001e015403582d1001a10b41bd8043004e018c878828710120652031c55b06260c440fb8ff704e20b7c06c82210312067425c81948087010c0078003006a00a4025806b069e0d8c1c2875b0de21d0c34782fd01ea04cc29d812a804f156c013831303ee09c4022cc29104d009e2ad8743038610e4614809d04420ee4022832b004e189c2ef40438032000c014800f006a012c02a806b069e0d8c1c282d1001a1d6427a842d0092156c1c881c10632079412180831d9a066c0f3868109be0c4c0fb81591fee09c41108c2901b900a600784770e86010c16c833304aa3bec45380cf074e00a481b82fd0ec60492021c00f064e0034001801905a100d60018084804f0dec77d830f062209cc0de807d024a036437c40038032003c0bc80030096092c193800d004e014c01a86190086013e0ad816117ed010e00683631066314c1c840358032003c001804b004e014c193800d04960d8c0bc842d006a11740218841072205740b8863b01d6101489286ba8087063c0ad80ed02f603ac25e863b080a3a5438140358006012c01a80cd108900d6001804b04960dec01a81c3037a174406f8113114e02bc152840f0656193c320868f0bee0c3a01ac00300960dec01a80fd018208dc2a188bc806b000c025800f004e092c21686550c9e00d434786970c821694021828501220722021c4bf077e09d201ad1c50371009e3a184770ab618ac06a80db207610ec2e8830a8007006408b8003001e10b4024817906f600d410a807701d638dc167802706b100d608b800f085a01241bd807701d63912001c019042a03b400181f480330854007852d035210b4054800d009606cc02180b70152003402a8049009600d400c8847020100660068363003214b42ad8847072206fc67290f90d7619a4171403580960064076831b0c7605dc0b687890f1a1bcc37a873d006a04ca021c00f0a5a06a421680a9001a012c024890f0e063cac02180ed063618ec0b64043801e10b429681a90152003448786f30eae012c00c8fc28083211c0ef403582b2022a013c319038100560d285b702b5003e7e280350086003c0d2815b02fa16dc8f2818e801f003c1258363022e005401a800d008220cc0af802707210106007824b006a010c0d381c11112059a01ad0fd23ca0dec0278f4b001e0b6400a8043097e0954298822f0466229c2a0854502ae0b2403180ad008200d413a406388ee04ec9258064809f06f4021800f038e0954453804f028614c4393924b04e9013e0078043038e06f416c8efb002a0dec067804f0026064469d83c30a6201dc13a404f84aa174200ac37b0b62003c031884901fa00542f78d31037a1f9200ac5b1001e018c07e884923ca010c00a81bd0ba2049c143816f0a62013c08640158b62003c424837b0466150429b80150436415411c40158b62003c1bd823300c6479400a8097026e04ec0a180ff006b45746748f76802b010c2d8800f006a479404a8285002a12fc1438809242a31bc0298531036e055204ac5b1001e018c453804f050d010e1bd81b323ba025402180a90136097a04ac45b1da2003a021cfc5013e003a01ac06301fa237417985370085)) (q (ReplayFast.packedGroup 6 0x1afc000c0050096002c000828904d6002420b827f03c6175c02640018002001402580550016186400a868f04e60c4c0cd80030cfa0b640338d03124a18c440385ff1f222cb4332800d0d4232042768530800700543478273062600140258cb704fe000402a836b001618640018ccf053a0a6c0c5802500be06ba00ac001000a012c02a800b0c32000c00a862b04ca014c3a1838f03160084012c7b523fd0086001805a802b0014025805503da0054000834f06d6002c30c872e802b0054000800b0c3207445fb800d063205cc03381a1004a0004002804b00aa001c0318020804b0d7c16c8001000a012c02a800b000e0bf43108033004218ec07740158002002c30c806701123f82000c00b0c3200140258055002a00340008fc5009e05f2000c015001a00140258055000600041448743008612dc360818f030205f41b1822d0349000616c8025004e337400040278016009413f827304ca0d5c042402585b2002c30c800304ae0004194834906ae06046b886b080030b6400a800d000a012c005861900020154001913102fa009c012873d0e063b5c11d402582b2058c0129164804f0de47eb8262802b002c30c8001002a0b641af802706f20a241358fd717e2098a013c0050096234c00a812906a2000c0c0800b0c32366c4698028802b0014025805511a6002c0138015005209ac25d867c804f001402588d302b6002c30c800906a6000c0c080291b35002e002804b00aa001c00186550c9e1b04318800b005606048cc88190de63b6c020805902b645cc0d28743004e021202cc0050096015400386550d82002c015864f0c62000c0c0919910321bcc0208129010901060be800d06aa12f47c5815b021e0692015c0050096002c004805500060dac0158059008206ba004c691001209ac90b82df196e1a1a02cc0050096001c327802b000613a4013805880570014025800700aa193c31880208017001402580070caa0154360864f0c620054005802b004336ec010402b800a012c001802b0083000c00682bb00b100ae0948058802b000c0c0817d031e0684681400b800a012c00386550d820154001800b033600540c0817d0342063a00ac0050096001c327863106d60d3c35d88191db62fe41b580050096001c32a80550c9e18c435d881f0e2e000c00a8697236213a4015401586d60014025800700aa193c31886bb103e1c5c00180610d42025c34580150057062c01580271f0206ba015cf8100cd005639480b32169002e002804b000e1954360864f0c62015400180410072002c1bc863d0c7e09ac2e0827f050a17748b182cb00da23a416f830f0d021a5c264801506d61adc40c8edb010d00560be8015031d002e02080050096001c32a86c10c9e18c402a800309d201cc005806b004f001c0688361014a0b4c013400b8006002c0154041800a012c00386550c9e18c400180410d2e46c40fb83130bee1904035859f04f6051a035cd0300cf000c02c4041800a012c00386550d82193c318805500060184821806b0082340c107404180ce340c020406b9c36387c0e78e1c80cf063c11280eb1c4101868fc80e080b7060c486805a8043002c1a78003000a012c0308021041e071431d8ffb00b204a4020402180c2002c001806700d60dac35d88191db60b641af8d0303363fb41a78003000a012c0108261034203bc6cd8d550d221334696827304e2186433290af0066193c12383350c2602fc057406780c2002c1a78005009618c4033864f0c3201dc1228cbf02ea1d2c3584077800601ae010818a80cf014c031c0630c6208041a7836b000618dc3198405004206fc0c587bf0346193c30c86b1100e203c76b88150a421e443c18c0d044e067c3b891530cb6053407b83ac80c700840804061898a002c1bc834f0006083c8e386310c7e18f47fd804101ae0d7c16c830104ae1702005c003000a012c006800b028a02c44878703102a09740a4400b801a0014025838b0e064234002804b0006002c0a280b106d61c0c76b8227181a3e0440a82611b7e0c840ec8521233203bc734863109da3762005c7031dae303407c836b044e3e043868813069e000c109823d102a0734030877123321abc8ff80b50cae18dc319844f0b8e002c8d9870680c34234381405581360154293806080ab001c04d82d500aa461a030c007054d017e912891080ab0a34296806680871a2c33a84b70e860e7a012c67b034900167e2800300aa009402f831f001a0dac0218005070a1d543ab8ed719ea38cc83881828087010c09081ae80bf0154012811700be010c09080410006060c1a988471ff60b9c2ab81c480ab000c0c080c7005501362bd80c88087010c001820e80873f140be83970382045c1118f2f0515010618c80030305009e13c82a4803302040eb81d503b9005e00b80190996099c75f401983d200bc7554017837636ca007c00f03d62782007c01913ae005c4d682d9004e3b5c67f8f8d06f2003a013c01913ae0d3c16c88070d5e19945cd89bc8033005c4d6804b0032014c297837103d6278435f824f133643e415c401986a6005c4d6804b00322784486811d13e1006600b89ad0096006415784251336029c88089f08033005c4d683710096068416b8ca71335005e8f28049002e275c02585650032014c2db85f113e10066897804a802f012c00b81871335) (q (ReplayFast.packedGroup 6 0x24000800300bd0016004802d000a001c8218e57005d001e005802d000e00140248009000200cc00680370006009a006c0530486003c156400580120004019802d00060154002800d001f017413a400d8012019c002c003000a0f5c3514005800a00040198205005a002c00387e918d23dd42fc86951dce00fc27d9269020d0016198800c800300040028009005d00060008005001600b47ab8053052a023c004807f1ce602246c540058016001c001800900021ad4163802d1cce03ac00b802100910006005802d000e044400e801f000a008c0008fc51e0e0d840078045002201c400180250e3e1f2c1df864d0c2a168c320400f800e0004005802d00a6003c041801d040604445dc80091af235ec10e825b1aee006c6ba4001800e002c0168053003a003c00280230052000c0048083040600c4000801b007500a6001801f00163f14783825906c20b3c1a7836b008a01bc6678ad1063203a485d8ffa80473f14002800b005a014c0078083003a1174014825915da2b4c56291d106c21e3437a8023025d00a6004800306d63f0c67287550cca205410b86b8800b003c002801c804702c402d400586e2002c01680530106007c22e80f3184a16cc0968ed701621d5400282cf0ffa016c1af85ab161100167e28371001600b4029808308ba03cc09680b10b660014585859702d5003e003801d001e008c46989a88047001c00789a5005a002c02983670a56206441089a31db61d7c2d5841b134d003e003802d003a002c0298023000e00b40078fc500723e343888edb225a1a046aa86650012000c34f40238012000c0308e790486015a00ec02d000e0074011800f00523f140158039006a233201cc00708ba165c4e34035800e002c0168053108203ec15d89c4805700740148007005a008c007845d0b2e1c82014c023000e263c7e289a9001600b44d28053134621042958395134d008e003800b005a014c00e8023010600246c486111b82046c71d4023848605fc02b80630006016200ec01d000e0444607802d1822006c0048076803b007401480070222002c016805300460abc12180091bb5008e01080d31ae5008602e804b00f9007601180b10052002c0168053000e1174041801d008e0efc05281fd00420dc42d940238052001c088802b001600b40298007006a36dc467807517a6495c2d280930122021c01182af048635e201ac02d0016001c3088db68057001c088800b005a014c0418db70c2235ca014c007022200960458dd4804300b4003845d004207f400785971195008601683251f8a05aa00ec00b005a014c0418007022235ca005c0090fae000c00586a30d4a44a403d80648017000c005802d0d4a0074023914c803b1f5c8218274802f01cc0358ea8802b000c35183d7006a0192009c0090055002e00b8009801601040049129097e0c4a005c3d1001301040048007004a0214024400981fe0024020801d002a00a40218013001600b4029805d03b5002e0058021009a00e41e083bd0b4e10a466440138052002c010804d004a0024020801506f608cc009842900a100a600180970052011c0274029800600540554009840e081400a90bf00820074004806d039601e41414009803a1f8c2a383370a7e0cf400a803d06221a5c2fd8069178600a4159800880d3004413b83c122ba0ef42d28641005a192a033c07f1b15018e079827c80af0c5415740518aa6197c046869c809f014404a804f043236d2028cebd1d6208fc6d7404f84220252021c00b0042013485b8051097210c42148c9b00d2169c027815300861242009c021009a0ef41dd80130b4e16945ff841100d1013e0288153100249a200dce57009e006c033801300223d3c02b85a3077612c403140978082025a00dc01b1eed025e00a8f51079e168c13740959d6e074c6d44091806e01342568068811f3fdc1e982808117375c1058ddc8113078411a81e91d25021e0278037090e01a2017c115005e099c0f48e50810b03ac733406980d2154c013800b8662002a017c1151ce600bc729407f823207a411f8e5c80fb013c01b88c080f73ba40fd40779baa376c12d8ddc80e7082c0f98ebe80d708747554017800600aa000c017000101a60918000807f00fc000406783e20002031c36f000101861b2800080bf1bb4000405ba1e6000202cd109000101568858000809f158c000404d8aee0002025c51d0001010e29280008083148c00040378aaa0002019c565000100b623980008057163400040298b160002013c589000100962c18000804315f4000401f8ab2000200ec52f000100562948000801b00042a2853d001616242a783450a96048a005c00b001a007400a80010a5e14a40c9852308e611e402e9043003e3144621820b188d0056000801d001a002c2978529032600b41a1811708e6014c308829f186a005418e401d80020074297847300a6020c5e0401d80020034005852f0a52064c23c801f186900561928be8801b0004005802d067e0bfc23c80010a5e14a48118001203e148c23990b70029002e00083430a7a087c1c4800b234e1efc0ba852300ea11cc23c800d01c647ec00acf5100d1003601b833880130024000400b800214a4000853d0712160c003824f003a148c7a880010a7a087c03a83890b06001c127801d203e01a2004c47300a5001676480008007) (ReplayFast.packedGroup 0 0xc0098009005a000400580530102005400c4001800a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35304 : (runProg 6 (evenMask 217) (s35304,get4 s35304 0) p35304).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2504 := (m.upC 48 0 [32, 16] (by decide))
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
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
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
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3894 := (m.poolC true [7] [16, 32] 0 1 (by decide))
  have Z3918 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4441 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [42, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [12, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6025 := (m.poolC false [3, 63] [12] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [12] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6257 := (m.poolC false [10, 34] [12] 0 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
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
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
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
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 63] [12] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  intro h16 h20 h22 h39 h46 h62 h63 h64 h80 h84 h88 h91 h100 h103 h120 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u27 := (R u91 Z1360 91)
  have u92 := (R u124 (R u91 (R u84 Z1448 84) 91) 124)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u39 Z2396 39) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u116 := (R u124 (R u120 (R u84 Z2672 84) 120) 124)
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u126 := (R u62 Z3158 62)
  have u127 := (R u63 Z3211 63)
  have good : Claims4 f s35304 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3861,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u45 (R u29 Z634 29) 45),Z4907,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1840,Z6082,Z1840,Z1840⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R Z7199 u16 16) u80 80),(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z141,Z4095,Z141,Z141⟩,⟨(R (R (R u84 Z1038 84) u88 88) u116 116),(R (R Z5092 u22 22) u100 100),(R (R (R u84 Z1038 84) u88 88) u116 116),(R (R (R u84 Z1038 84) u88 88) u116 116)⟩,⟨(R u45 Z2095 45),(R (R Z6298 u16 16) u80 80),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2999,(R (R (R (R Z7478 u16 16) u64 64) u80 80) u116 116),Z2999,Z2999⟩⟩,⟨⟨Z331,(R Z4351 u22 22),Z331,Z331⟩,⟨(R Z1355 u92 92),Z5280,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2241,(R Z6496 u92 92),Z2241,Z2241⟩,Z3434⟩,⟨⟨Z499,Z4738,Z499,Z499⟩,⟨(R Z1627 u16 16),Z5620,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨Z2475,(R (R (R Z6781 u16 16) u80 80) u88 88),Z2475,Z2475⟩,Z3674⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3886,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z722,Z4932,Z722,Z722⟩,⟨Z1943,Z6138,Z1943,Z1943⟩,⟨(R u120 Z2763 120),Z7363,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4151 u100 100),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1143 u88 88),Z5121,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2156,(R (R (R Z6328 u16 16) u80 80) u116 116),Z2156,Z2156⟩,⟨(R u124 (R (R Z3102 u92 92) u116 116) 124),Z7741,(R u124 (R (R Z3102 u92 92) u116 116) 124),(R u124 (R (R Z3102 u92 92) u116 116) 124)⟩⟩,⟨⟨Z360,Z4425,Z360,Z360⟩,⟨(R u29 Z1473 29),(R Z5438 u22 22),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2272,Z6556,Z2272,Z2272⟩,Z3493⟩,⟨⟨Z519,Z4763,Z519,Z519⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5768 u100 100),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2505 49),(R Z6847 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4000,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4980,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1976,Z6194,Z1976,Z1976⟩,⟨(R (R Z2839 u103 103) u127 127),(R (R (R (R Z7433 u16 16) u64 64) u80 80) u88 88),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z276,(R Z4215 u100 100),Z276,Z276⟩,⟨Z1193,(R Z5208 u22 22),Z1193,Z1193⟩,⟨Z2182,Z6376,Z2182,Z2182⟩,⟨(R u124 (R u120 Z3308 120) 124),(R Z7829 u64 64),(R u124 (R u120 Z3308 120) 124),(R u124 (R u120 Z3308 120) 124)⟩⟩,⟨⟨(R Z401 u80 80),Z4527,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u93 Z1496 93),Z5510,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2318 109),Z6588,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3555⟩,⟨⟨(R u91 Z554 91),(R Z4807 u22 22),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R Z1762 u100 100),(R (R Z5972 u16 16) u80 80),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 Z2524 49),(R (R Z6939 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4052,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z936,Z5024,Z936,Z936⟩,⟨(R u39 Z2032 39),Z6242,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u113 Z2933 113),(R (R Z7457 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z295,(R Z4320 u22 22),Z295,Z295⟩,⟨(R u93 (R u91 Z1293 91) 93),(R Z5237 u100 100),(R u93 (R u91 Z1293 91) 93),(R u93 (R u91 Z1293 91) 93)⟩,⟨(R Z2210 u47 47),(R Z6426 u116 116),(R Z2210 u47 47),(R Z2210 u47 47)⟩,Z3351⟩,⟨⟨Z471,Z4595,Z471,Z471⟩,⟨(R u93 Z1534 93),Z5553,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R Z2381 u126 126),(R Z6660 u116 116),(R Z2381 u126 126),(R Z2381 u126 126)⟩,Z3620⟩,⟨⟨Z585,Z4850,Z585,Z585⟩,⟨Z1823,Z6030,Z1823,Z1823⟩,⟨Z2575,(R (R (R Z7081 u16 16) u64 64) u80 80),Z2575,Z2575⟩,Z3814⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3874,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4912,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u45 (R u39 Z1886 39) 45),Z6094,(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨(R (R (R Z2654 u20 20) u56 56) u60 60),(R Z7239 u92 92),(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z2654 u20 20) u56 56) u60 60)⟩⟩,⟨⟨(R Z165 u20 20),Z4104,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R Z1065 u22 22),(R Z5097 u22 22),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨(R u109 Z2115 109),(R (R (R Z6306 u16 16) u80 80) u92 92),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 Z3028 124),(R (R Z7572 u88 88) u116 116),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z343,Z4377,Z343,Z343⟩,⟨(R Z1359 u92 92),(R Z5418 u22 22),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨Z2246,(R Z6524 u92 92),Z2246,Z2246⟩,Z3455⟩,⟨⟨Z503,Z4744,Z503,Z503⟩,⟨(R (R Z1632 u16 16) u64 64),(R Z5710 u100 100),(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R Z2484 u80 80),(R (R Z6786 u16 16) u80 80),(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3682⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3975,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z748 u16 16) u47 47),(R (R Z4956 u22 22) u100 100),(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨Z1951,Z6154,Z1951,Z1951⟩,⟨(R u120 Z2773 120),(R (R (R Z7411 u16 16) u80 80) u88 88),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R u65 Z227 65),Z4163,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1147 u88 88),Z5141,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z2161 u46 46),(R (R Z6340 u16 16) u80 80),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7753 u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z372,(R Z4432 u100 100),Z372,Z372⟩,⟨(R u93 Z1484 93),(R Z5458 u22 22),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u124 Z2280 124),Z6564,(R u124 Z2280 124),(R u124 Z2280 124)⟩,Z3500⟩,⟨⟨(R Z536 u27 27),Z4773,(R Z536 u27 27),(R Z536 u27 27)⟩,⟨Z1712,Z5802,Z1712,Z1712⟩,⟨(R u113 Z2509 113),(R Z6855 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4011 u100 100),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z905 u20 20) u22 22),Z4986,(R (R Z905 u20 20) u22 22),(R (R Z905 u20 20) u22 22)⟩,⟨(R u39 Z1984 39),Z6202,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u120 Z2880 120),(R (R (R Z7437 u16 16) u80 80) u92 92),(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨Z283,Z4227,Z283,Z283⟩,⟨(R Z1198 u88 88),(R Z5213 u22 22),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2186,Z6388,Z2186,Z2186⟩,Z3318⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z4532,(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1500,Z5515,Z1500,Z1500⟩,⟨(R u109 Z2322 109),(R Z6600 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3587⟩,⟨⟨(R u91 Z558 91),(R Z4816 u100 100),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u39 Z1782 39),Z5990,(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R u49 Z2528 49),(R Z7000 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3769⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4064 u22 22),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z960 u20 20) u27 27),(R Z5058 u22 22),(R (R Z960 u20 20) u27 27),(R (R Z960 u20 20) u27 27)⟩,⟨(R u39 Z2039 39),Z6256,(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨(R u62 Z2953 62),(R (R Z7461 u16 16) u80 80),(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨Z299,(R (R Z4330 u22 22) u100 100),Z299,Z299⟩,⟨Z1311,Z5242,Z1311,Z1311⟩,⟨Z2222,Z6438,Z2222,Z2222⟩,Z3372⟩,⟨⟨Z477,Z4604,Z477,Z477⟩,⟨(R u29 Z1556 29),Z5572,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R (R Z2433 u103 103) u127 127),Z6680,(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩,Z3637⟩,⟨⟨Z593,(R Z4859 u100 100),Z593,Z593⟩,⟨Z1827,(R (R Z6044 u16 16) u80 80),Z1827,Z1827⟩,⟨(R u49 Z2579 49),Z7138,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3878,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z694 u16 16) u46 46),(R Z4922 u22 22),(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨(R Z1920 u103 103),(R (R Z6112 u16 16) u80 80),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2708 113),(R (R Z7298 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u84 Z173 84),(R Z4132 u22 22),(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R u93 Z1082 93),Z5106,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2133,(R (R Z6312 u16 16) u80 80),Z2133,Z2133⟩,⟨(R u124 (R u91 Z3035 91) 124),(R Z7698 u92 92),(R u124 (R u91 Z3035 91) 124),(R u124 (R u91 Z3035 91) 124)⟩⟩,⟨⟨(R Z350 u103 103),(R Z4383 u100 100),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R (R u91 Z1409 91) u92 92),(R Z5424 u22 22),(R (R u91 Z1409 91) u92 92),(R (R u91 Z1409 91) u92 92)⟩,⟨Z2253,Z6537,Z2253,Z2253⟩,Z3462⟩,⟨⟨Z507,(R Z4753 u22 22),Z507,Z507⟩,⟨(R (R Z1656 u80 80) u88 88),Z5719,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2490 49),(R Z6819 u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3703⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3983,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z772 u80 80),(R Z4961 u22 22),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1963,(R (R Z6173 u16 16) u80 80),Z1963,Z1963⟩,⟨Z2787,(R (R Z7419 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z247,Z4171,Z247,Z247⟩,⟨Z1154,(R Z5150 u100 100),Z1154,Z1154⟩,⟨Z2170,Z6350,Z2170,Z2170⟩,⟨(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R Z7775 u64 64),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z377 u16 16),Z4447,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u93 Z1488 93),(R (R Z5467 u22 22) u100 100),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R Z2290 u100 100),Z6572,(R Z2290 u100 100),(R Z2290 u100 100)⟩,Z3525⟩,⟨⟨Z543,Z4778,Z543,Z543⟩,⟨Z1735,Z5918,Z1735,Z1735⟩,⟨(R u113 Z2513 113),(R Z6863 u116 116),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4024,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z921 84),Z5006,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u39 Z1996 39),(R Z6212 u116 116),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u120 (R Z2890 u88 88) 120),(R (R Z7446 u16 16) u80 80),(R u120 (R Z2890 u88 88) 120),(R u120 (R Z2890 u88 88) 120)⟩⟩,⟨⟨Z287,Z4235,Z287,Z287⟩,⟨(R (R (R Z1223 u20 20) u22 22) u56 56),Z5222,(R (R (R Z1223 u20 20) u22 22) u56 56),(R (R (R Z1223 u20 20) u22 22) u56 56)⟩,⟨Z2191,Z6396,Z2191,Z2191⟩,Z3325⟩,⟨⟨(R u65 Z440 65),(R Z4555 u100 100),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1506 29),Z5535,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2326 109),Z6614,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3596⟩,⟨⟨Z568,Z4821,Z568,Z568⟩,⟨(R (R Z1813 u100 100) u103 103),Z5998,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u49 Z2532 49),(R (R (R Z7070 u16 16) u80 80) u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4071,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u91 (R u84 Z970 84) 91),(R Z5063 u100 100),(R u91 (R u84 Z970 84) 91),(R u91 (R u84 Z970 84) 91)⟩,⟨Z2048,Z6266,Z2048,Z2048⟩,⟨(R Z2970 u60 60),(R (R (R Z7467 u16 16) u64 64) u80 80),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z308,(R Z4334 u22 22),Z308,Z308⟩,⟨Z1323,Z5262,Z1323,Z1323⟩,⟨Z2231,(R Z6458 u88 88),Z2231,Z2231⟩,Z3395⟩,⟨⟨Z488,Z4656,Z488,Z488⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5602,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R (R (R (R Z2458 u16 16) u46 46) u47 47) u64 64),(R (R Z6716 u16 16) u80 80),(R (R (R (R Z2458 u16 16) u46 46) u47 47) u64 64),(R (R (R (R Z2458 u16 16) u46 46) u47 47) u64 64)⟩,Z3644⟩,⟨⟨(R (R Z612 u80 80) u92 92),Z4869,(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨Z1831,(R Z6058 u92 92),Z1831,Z1831⟩,⟨(R u49 Z2591 49),(R (R Z7162 u64 64) u116 116),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3882,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z718 u80 80),(R Z4927 u100 100),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1934,(R Z6128 u92 92),Z1934,Z1934⟩,⟨Z2734,(R Z7344 u92 92),Z2734,Z2734⟩⟩,⟨⟨(R u84 Z181 84),Z4139,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1138,Z5116,Z1138,Z1138⟩,⟨Z2146,(R (R Z6318 u16 16) u80 80),Z2146,Z2146⟩,⟨(R u124 Z3090 124),Z7733,(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨Z354,Z4399,Z354,Z354⟩,⟨Z1425,(R (R Z5433 u22 22) u100 100),Z1425,Z1425⟩,⟨(R Z2267 u60 60),(R Z6546 u116 116),(R Z2267 u60 60),(R Z2267 u60 60)⟩,Z3467⟩,⟨⟨Z511,(R Z4758 u100 100),Z511,Z511⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5738,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2500 49),Z6839,(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3993,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4970,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1972,Z6180,Z1972,Z1972⟩,⟨(R u63 Z2805 63),(R (R (R Z7426 u16 16) u80 80) u88 88),(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨Z265,(R Z4196 u22 22),Z265,Z265⟩,⟨Z1173,Z5159,Z1173,Z1173⟩,⟨Z2177,Z6362,Z2177,Z2177⟩,⟨(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R Z7797 u116 116),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨Z383,(R Z4515 u100 100),Z383,Z383⟩,⟨(R u93 Z1492 93),(R Z5476 u22 22),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2314 109),(R Z6580 u116 116),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3546⟩,⟨⟨Z547,(R Z4802 u22 22),Z547,Z547⟩,⟨Z1756,Z5960,Z1756,Z1756⟩,⟨(R u113 Z2518 113),(R (R (R Z6934 u16 16) u80 80) u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4029,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z926,(R Z5015 u100 100),Z926,Z926⟩,⟨(R (R u39 Z2002 39) u47 47),(R (R Z6234 u16 16) u80 80),(R (R u39 Z2002 39) u47 47),(R (R u39 Z2002 39) u47 47)⟩,⟨(R u49 Z2901 49),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z291,(R Z4315 u22 22),Z291,Z291⟩,⟨(R u93 (R u91 Z1281 91) 93),Z5228,(R u93 (R u91 Z1281 91) 93),(R u93 (R u91 Z1281 91) 93)⟩,⟨Z2203,Z6414,Z2203,Z2203⟩,Z3333⟩,⟨⟨Z459,(R Z4567 u100 100),Z459,Z459⟩,⟨(R u93 Z1528 93),(R Z5544 u100 100),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2359 109),Z6638,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3616⟩,⟨⟨Z575,Z4831,Z575,Z575⟩,⟨Z1819,Z6018,Z1819,Z1819⟩,⟨(R u113 Z2556 113),(R (R Z7074 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4080,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u91 Z980 91),Z5068,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u120 Z2076 120),Z6284,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u124 Z2987 124),(R (R (R Z7473 u16 16) u64 64) u80 80),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u39 Z318 39),(R Z4345 u22 22),(R u39 Z318 39),(R u39 Z318 39)⟩,⟨Z1341,(R Z5271 u100 100),Z1341,Z1341⟩,⟨Z2237,(R (R Z6472 u88 88) u116 116),Z2237,Z2237⟩,Z3422⟩,⟨⟨Z495,Z4733,Z495,Z495⟩,⟨(R u93 (R u91 Z1590 91) 93),(R Z5611 u100 100),(R u93 (R u91 Z1590 91) 93),(R u93 (R u91 Z1590 91) 93)⟩,⟨Z2467,Z6741,Z2467,Z2467⟩,Z3653⟩,⟨⟨(R (R Z616 u80 80) u92 92),Z4884,(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨Z1835,Z6066,Z1835,Z1835⟩,⟨(R u113 Z2615 113),(R (R Z7193 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3866,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u109 (R u93 Z654 93) 109),Z4908,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1871,Z6086,Z1871,Z1871⟩,⟨(R (R Z2651 u20 20) u56 56),(R (R (R Z7201 u16 16) u64 64) u80 80),(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨Z159,Z4099,Z159,Z159⟩,⟨(R (R (R u84 Z1039 84) u92 92) u116 116),(R Z5093 u22 22),(R (R (R u84 Z1039 84) u92 92) u116 116),(R (R (R u84 Z1039 84) u92 92) u116 116)⟩,⟨(R u45 Z2096 45),(R (R Z6300 u16 16) u80 80),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R u63 Z3011 63),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨Z332,(R Z4352 u22 22),Z332,Z332⟩,⟨(R Z1356 u92 92),Z5292,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2242,(R Z6498 u92 92),Z2242,Z2242⟩,Z3451⟩,⟨⟨Z500,Z4740,Z500,Z500⟩,⟨(R (R Z1629 u16 16) u64 64),Z5633,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨Z2478,(R (R (R Z6782 u16 16) u80 80) u92 92),Z2478,Z2478⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3894,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z724,(R Z4952 u22 22),Z724,Z724⟩,⟨(R Z1945 u46 46),Z6142,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u120 Z2764 120),(R (R Z7401 u16 16) u80 80),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4152 u100 100),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1144 u88 88),Z5122,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R Z2157 u46 46),(R (R Z6330 u16 16) u80 80),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u124 (R (R Z3103 u92 92) u116 116) 124),(R Z7742 u116 116),(R u124 (R (R Z3103 u92 92) u116 116) 124),(R u124 (R (R Z3103 u92 92) u116 116) 124)⟩⟩,⟨⟨Z363,Z4427,Z363,Z363⟩,⟨(R u29 Z1475 29),(R (R Z5454 u22 22) u100 100),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u124 Z2274 124),Z6558,(R u124 Z2274 124),(R u124 Z2274 124)⟩,Z3495⟩,⟨⟨Z525,(R Z4769 u22 22),Z525,Z525⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5769 u100 100),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2506 113),Z6848,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3721⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4005,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4981 u100 100),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u39 Z1978 39),Z6196,(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨(R u120 Z2868 120),(R (R (R Z7434 u16 16) u80 80) u92 92),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨Z277,(R Z4216 u100 100),Z277,Z277⟩,⟨(R Z1195 u88 88),(R Z5209 u22 22),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2183,(R Z6378 u116 116),Z2183,Z2183⟩,(R u124 Z3309 124)⟩,⟨⟨(R Z402 u88 88),Z4528,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u93 Z1497 93),(R Z5511 u100 100),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2319 109),Z6592,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3566⟩,⟨⟨(R u91 Z555 91),(R Z4808 u22 22),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1763,Z5974,Z1763,Z1763⟩,⟨(R u49 Z2525 49),(R (R (R Z6940 u16 16) u80 80) u116 116),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3764⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4053,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R Z957 u20 20) u27 27),Z5036,(R (R Z957 u20 20) u27 27),(R (R Z957 u20 20) u27 27)⟩,⟨(R u39 Z2034 39),(R Z6246 u88 88),(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨Z2942,(R (R Z7458 u16 16) u80 80),Z2942,Z2942⟩⟩,⟨⟨Z296,(R Z4325 u22 22),Z296,Z296⟩,⟨(R u93 Z1299 93),Z5238,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z2211 u47 47),(R Z6428 u116 116),(R Z2211 u47 47),(R Z2211 u47 47)⟩,Z3352⟩,⟨⟨Z472,Z4599,Z472,Z472⟩,⟨(R Z1552 u126 126),Z5554,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u109 Z2409 109),(R Z6662 u116 116),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3632⟩,⟨⟨(R Z587 u16 16),Z4852,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1824,Z6034,Z1824,Z1824⟩,⟨(R u49 Z2576 49),Z7130,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3875,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z671,Z4914,Z671,Z671⟩,⟨(R u109 Z1905 109),Z6102,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2682 49),(R Z7271 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z166 u20 20),Z4123,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u93 Z1070 93),Z5102,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u109 Z2116 109),(R (R (R Z6308 u16 16) u80 80) u92 92),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 (R u91 Z3029 91) 124),(R Z7611 u64 64),(R u124 (R u91 Z3029 91) 124),(R u124 (R u91 Z3029 91) 124)⟩⟩,⟨⟨Z347,Z4379,Z347,Z347⟩,⟨(R u91 Z1406 91),(R Z5420 u22 22),(R u91 Z1406 91),(R u91 Z1406 91)⟩,⟨Z2247,Z6533,Z2247,Z2247⟩,Z3456⟩,⟨⟨Z504,Z4745,Z504,Z504⟩,⟨(R (R (R Z1653 u80 80) u88 88) u92 92),(R Z5711 u100 100),(R (R (R Z1653 u80 80) u88 88) u92 92),(R (R (R Z1653 u80 80) u88 88) u92 92)⟩,⟨(R Z2485 u80 80),(R (R (R Z6787 u16 16) u80 80) u116 116),(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3684⟩⟩,⟨⟨⟨Z35,Z3976,Z35,Z35⟩,⟨(R Z750 u47 47),(R Z4957 u22 22),(R Z750 u47 47),(R Z750 u47 47)⟩,⟨Z1954,Z6156,Z1954,Z1954⟩,⟨(R u120 Z2776 120),(R (R Z7413 u16 16) u80 80),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R u65 Z232 65),Z4164,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1148,Z5142,Z1148,Z1148⟩,⟨(R Z2162 u46 46),(R (R (R Z6345 u16 16) u64 64) u80 80),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64),(R (R Z7758 u64 64) u116 116),(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z374 u16 16),Z4433,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R u93 Z1485 93),(R Z5459 u22 22),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2281,(R Z6565 u64 64),Z2281,Z2281⟩,Z3505⟩,⟨⟨Z539,(R Z4774 u100 100),Z539,Z539⟩,⟨Z1723,Z5838,Z1723,Z1723⟩,⟨(R u113 Z2510 113),Z6856,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4012 u100 100),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z906 u20 20) u22 22),(R Z5002 u100 100),(R (R Z906 u20 20) u22 22),(R (R Z906 u20 20) u22 22)⟩,⟨(R u39 Z1987 39),Z6206,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u120 (R Z2887 u116 116) 120),(R (R (R (R Z7438 u16 16) u80 80) u92 92) u116 116),(R u120 (R Z2887 u116 116) 120),(R u120 (R Z2887 u116 116) 120)⟩⟩,⟨⟨Z284,Z4228,Z284,Z284⟩,⟨(R Z1199 u88 88),(R Z5215 u22 22),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2187,Z6390,Z2187,Z2187⟩,Z3319⟩,⟨⟨(R u1 Z408 1),Z4534,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1501 29),Z5516,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2323 109),Z6602,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3589⟩,⟨⟨Z560,Z4817,Z560,Z560⟩,⟨(R u39 Z1783 39),Z5992,(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u49 Z2529 49),(R Z7021 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3771⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4065,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u91 (R u84 Z967 84) 91),Z5059,(R u91 (R u84 Z967 84) 91),(R u91 (R u84 Z967 84) 91)⟩,⟨Z2041,Z6257,Z2041,Z2041⟩,⟨(R u62 Z2963 62),(R (R (R Z7462 u16 16) u80 80) u116 116),(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨Z300,(R (R Z4331 u22 22) u100 100),Z300,Z300⟩,⟨Z1317,(R Z5258 u100 100),Z1317,Z1317⟩,⟨Z2223,Z6442,Z2223,Z2223⟩,Z3373⟩,⟨⟨Z478,Z4651,Z478,Z478⟩,⟨(R u63 (R u29 Z1557 29) 63),(R Z5598 u100 100),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨Z2435,Z6692,Z2435,Z2435⟩,Z3639⟩,⟨⟨Z595,(R Z4861 u100 100),Z595,Z595⟩,⟨Z1828,Z6046,Z1828,Z1828⟩,⟨(R u49 Z2586 49),(R Z7139 u116 116),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3842⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3879,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z695 u16 16) u46 46),Z4923,(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨Z1924,Z6114,Z1924,Z1924⟩,⟨(R u113 Z2719 113),(R (R Z7299 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u84 Z175 84),Z4135,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u93 Z1083 93),Z5108,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2136,(R (R Z6313 u16 16) u80 80),Z2136,Z2136⟩,⟨(R u124 Z3079 124),(R (R Z7699 u92 92) u116 116),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R Z351 u103 103),(R Z4384 u100 100),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R (R u91 Z1410 91) u92 92),(R Z5425 u22 22),(R (R u91 Z1410 91) u92 92),(R (R u91 Z1410 91) u92 92)⟩,⟨Z2255,Z6538,Z2255,Z2255⟩,Z3463⟩,⟨⟨Z508,Z4754,Z508,Z508⟩,⟨(R (R (R Z1657 u80 80) u88 88) u92 92),Z5720,(R (R (R Z1657 u80 80) u88 88) u92 92),(R (R (R Z1657 u80 80) u88 88) u92 92)⟩,⟨(R u49 Z2493 49),(R Z6820 u88 88),(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3704⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3984,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z773 u80 80),Z4966,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1966,(R (R Z6174 u16 16) u80 80),Z1966,Z1966⟩,⟨(R u63 (R u39 Z2801 39) 63),(R (R (R (R Z7423 u16 16) u80 80) u88 88) u92 92),(R u63 (R u39 Z2801 39) 63),(R u63 (R u39 Z2801 39) 63)⟩⟩,⟨⟨Z249,Z4172,Z249,Z249⟩,⟨Z1155,(R Z5151 u100 100),Z1155,Z1155⟩,⟨Z2171,(R Z6354 u88 88),Z2171,Z2171⟩,⟨(R u62 (R (R Z3183 u46 46) u61 61) 62),(R Z7776 u116 116),(R u62 (R (R Z3183 u46 46) u61 61) 62),(R u62 (R (R Z3183 u46 46) u61 61) 62)⟩⟩,⟨⟨(R Z378 u16 16),Z4449,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u93 Z1489 93),(R (R Z5468 u22 22) u100 100),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2306 45),Z6574,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3540⟩,⟨⟨(R u91 Z544 91),Z4779,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1736,Z5942,Z1736,Z1736⟩,⟨(R u113 Z2514 113),(R Z6868 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4025,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z922 84),Z5007,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R (R u39 Z1998 39) u47 47),Z6216,(R (R u39 Z1998 39) u47 47),(R (R u39 Z1998 39) u47 47)⟩,⟨(R u120 (R (R Z2891 u88 88) u116 116) 120),(R (R (R Z7447 u16 16) u80 80) u116 116),(R u120 (R (R Z2891 u88 88) u116 116) 120),(R u120 (R (R Z2891 u88 88) u116 116) 120)⟩⟩,⟨⟨Z288,Z4236,Z288,Z288⟩,⟨(R (R (R Z1224 u20 20) u22 22) u56 56),Z5224,(R (R (R Z1224 u20 20) u22 22) u56 56),(R (R (R Z1224 u20 20) u22 22) u56 56)⟩,⟨Z2197,(R Z6402 u88 88),Z2197,Z2197⟩,Z3327⟩,⟨⟨(R u65 Z441 65),(R Z4556 u100 100),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5536,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u109 Z2328 109),Z6620,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3613⟩,⟨⟨Z569,Z4827,Z569,Z569⟩,⟨(R (R Z1814 u100 100) u103 103),Z6002,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u113 Z2553 113),(R (R (R Z7071 u16 16) u80 80) u92 92),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4072,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u91 (R u84 Z971 84) 91),Z5064,(R u91 (R u84 Z971 84) 91),(R u91 (R u84 Z971 84) 91)⟩,⟨(R u120 Z2070 120),(R Z6270 u116 116),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u124 Z2975 124),(R (R (R Z7468 u16 16) u80 80) u116 116),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u39 Z309 39),(R Z4335 u22 22),(R u39 Z309 39),(R u39 Z309 39)⟩,⟨Z1327,Z5263,Z1327,Z1327⟩,⟨Z2232,(R Z6462 u88 88),Z2232,Z2232⟩,Z3397⟩,⟨⟨Z489,Z4673,Z489,Z489⟩,⟨(R u93 (R u91 Z1580 91) 93),Z5603,(R u93 (R u91 Z1580 91) 93),(R u93 (R u91 Z1580 91) 93)⟩,⟨(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64),(R (R Z6733 u16 16) u80 80),(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64),(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64)⟩,Z3649⟩,⟨⟨(R Z613 u80 80),Z4870,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1832,(R Z6060 u92 92),Z1832,Z1832⟩,⟨(R u113 Z2612 113),(R (R Z7173 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3850⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3883,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z719 u80 80),Z4928,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1936,Z6130,Z1936,Z1936⟩,⟨(R u62 Z2742 62),(R Z7345 u92 92),(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨(R u84 Z184 84),Z4140,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1139,(R Z5117 u100 100),Z1139,Z1139⟩,⟨Z2150,(R (R Z6320 u16 16) u80 80),Z2150,Z2150⟩,⟨(R u124 (R Z3099 u116 116) 124),Z7734,(R u124 (R Z3099 u116 116) 124),(R u124 (R Z3099 u116 116) 124)⟩⟩,⟨⟨Z356,Z4401,Z356,Z356⟩,⟨(R (R (R Z1437 u20 20) u27 27) u60 60),(R Z5434 u22 22),(R (R (R Z1437 u20 20) u27 27) u60 60),(R (R (R Z1437 u20 20) u27 27) u60 60)⟩,⟨(R Z2268 u60 60),Z6550,(R Z2268 u60 60),(R Z2268 u60 60)⟩,Z3488⟩,⟨⟨Z512,Z4759,Z512,Z512⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5754 u100 100),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2502 49),Z6840,(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3995,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4972,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1973,Z6182,Z1973,Z1973⟩,⟨(R u63 (R u39 Z2807 39) 63),(R (R (R Z7427 u16 16) u80 80) u88 88),(R u63 (R u39 Z2807 39) 63),(R u63 (R u39 Z2807 39) 63)⟩⟩,⟨⟨(R Z268 u22 22),Z4203,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1174,Z5160,Z1174,Z1174⟩,⟨Z2178,Z6366,Z2178,Z2178⟩,⟨(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R Z7802 u64 64),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨Z386,(R Z4516 u100 100),Z386,Z386⟩,⟨(R u93 Z1493 93),(R Z5488 u22 22),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2315 109),Z6582,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3547⟩,⟨⟨(R u91 Z548 91),(R (R Z4803 u22 22) u100 100),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R Z1759 u100 100),Z5962,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u113 Z2521 113),(R (R Z6936 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4031,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z927,(R Z5016 u100 100),Z927,Z927⟩,⟨(R (R u39 Z2003 39) u47 47),(R (R Z6236 u16 16) u80 80),(R (R u39 Z2003 39) u47 47),(R (R u39 Z2003 39) u47 47)⟩,⟨(R u49 Z2907 49),(R (R Z7453 u16 16) u80 80),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z292,(R Z4316 u22 22),Z292,Z292⟩,⟨(R u93 Z1286 93),Z5229,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2204,Z6416,Z2204,Z2204⟩,Z3335⟩,⟨⟨Z460,(R Z4568 u100 100),Z460,Z460⟩,⟨(R u93 Z1529 93),(R Z5545 u100 100),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2360 109),Z6644,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3617⟩,⟨⟨Z579,Z4832,Z579,Z579⟩,⟨Z1820,Z6020,Z1820,Z1820⟩,⟨(R u113 Z2557 113),(R (R Z7075 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3810⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4083 u100 100),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u84 Z1018 84),(R Z5088 u22 22),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R (R Z2078 u100 100) u103 103),(R (R Z6293 u16 16) u80 80),(R (R Z2078 u100 100) u103 103),(R (R Z2078 u100 100) u103 103)⟩,⟨(R u124 Z2988 124),(R (R (R Z7474 u16 16) u80 80) u116 116),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u39 Z320 39),(R Z4347 u22 22),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1350,(R Z5272 u100 100),Z1350,Z1350⟩,⟨Z2238,(R Z6474 u88 88),Z2238,Z2238⟩,Z3424⟩,⟨⟨Z496,Z4734,Z496,Z496⟩,⟨(R u93 (R u91 Z1591 91) 93),(R Z5612 u100 100),(R u93 (R u91 Z1591 91) 93),(R u93 (R u91 Z1591 91) 93)⟩,⟨Z2469,(R Z6742 u116 116),Z2469,Z2469⟩,Z3656⟩,⟨⟨(R (R Z617 u80 80) u92 92),Z4889,(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨Z1836,Z6070,Z1836,Z1836⟩,⟨(R u113 Z2616 113),(R (R Z7194 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3855⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3868,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u109 (R u93 Z660 93) 109),Z4910,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6090,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R (R Z2652 u20 20) u60 60),Z7208,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨(R Z162 u20 20),Z4100,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R (R (R (R u84 Z1040 84) u88 88) u92 92) u116 116),(R Z5095 u22 22),(R (R (R (R u84 Z1040 84) u88 88) u92 92) u116 116),(R (R (R (R u84 Z1040 84) u88 88) u92 92) u116 116)⟩,⟨Z2107,(R (R (R Z6302 u16 16) u80 80) u88 88),Z2107,Z2107⟩,⟨(R u63 Z3016 63),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u63 Z3016 63),(R u63 Z3016 63)⟩⟩,⟨⟨Z334,Z4369,Z334,Z334⟩,⟨(R Z1357 u92 92),Z5293,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2243,(R Z6500 u92 92),Z2243,Z2243⟩,Z3452⟩,⟨⟨Z501,(R Z4741 u100 100),Z501,Z501⟩,⟨(R (R Z1630 u16 16) u64 64),Z5638,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨Z2482,(R (R Z6783 u16 16) u80 80),Z2482,Z2482⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3918,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z746 u16 16) u47 47),(R Z4953 u22 22),(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨(R Z1946 u46 46),(R Z6146 u116 116),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2770,(R (R Z7402 u16 16) u80 80),Z2770,Z2770⟩⟩,⟨⟨(R u1 Z207 1),Z4155,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R Z1145 u88 88),(R Z5138 u100 100),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z2158 u46 46),(R (R Z6334 u16 16) u80 80),(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u124 (R (R Z3104 u92 92) u116 116) 124),(R Z7747 u64 64),(R u124 (R (R Z3104 u92 92) u116 116) 124),(R u124 (R (R Z3104 u92 92) u116 116) 124)⟩⟩,⟨⟨Z365,Z4428,Z365,Z365⟩,⟨(R u29 Z1480 29),(R Z5455 u22 22),(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨Z2275,Z6560,Z2275,Z2275⟩,Z3496⟩,⟨⟨Z530,Z4770,Z530,Z530⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5774 u100 100),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2507 113),Z6849,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3726⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4007,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4982,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u39 Z1980 39),Z6198,(R u39 Z1980 39),(R u39 Z1980 39)⟩,⟨(R u120 Z2869 120),(R (R (R Z7435 u16 16) u80 80) u92 92),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z281,Z4219,Z281,Z281⟩,⟨(R Z1196 u88 88),(R Z5211 u22 22),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2184,Z6382,Z2184,Z2184⟩,(R u120 Z3310 120)⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z4529,(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨(R u93 Z1498 93),Z5512,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2320 109),Z6596,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3581⟩,⟨⟨Z556,Z4813,Z556,Z556⟩,⟨Z1765,Z5978,Z1765,Z1765⟩,⟨(R u49 Z2526 49),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3765⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4055,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R (R Z958 u20 20) u27 27),Z5037,(R (R Z958 u20 20) u27 27),(R (R Z958 u20 20) u27 27)⟩,⟨(R u39 Z2035 39),(R Z6252 u92 92),(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨Z2946,(R (R Z7459 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨Z297,(R Z4327 u22 22),Z297,Z297⟩,⟨Z1307,Z5240,Z1307,Z1307⟩,⟨(R Z2212 u47 47),Z6430,(R Z2212 u47 47),(R Z2212 u47 47)⟩,Z3357⟩,⟨⟨Z475,Z4602,Z475,Z475⟩,⟨Z1553,Z5566,Z1553,Z1553⟩,⟨(R u109 Z2412 109),(R Z6666 u116 116),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3633⟩,⟨⟨(R Z590 u16 16),Z4853,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1825,Z6038,Z1825,Z1825⟩,⟨(R u49 Z2577 49),(R Z7131 u116 116),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3876,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z692 u16 16),Z4915,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u109 Z1906 109),Z6106,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2687 49),(R (R (R Z7296 u16 16) u80 80) u92 92),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R Z167 u20 20),Z4124,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R u93 Z1076 93),Z5104,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 Z2121 109),(R (R Z6309 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z3033 124),(R (R Z7661 u88 88) u116 116),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R Z348 u103 103),Z4380,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R (R u91 Z1407 91) u92 92),(R (R Z5421 u22 22) u100 100),(R (R u91 Z1407 91) u92 92),(R (R u91 Z1407 91) u92 92)⟩,⟨Z2249,Z6534,Z2249,Z2249⟩,Z3458⟩,⟨⟨Z505,Z4746,Z505,Z505⟩,⟨(R (R Z1654 u88 88) u92 92),(R Z5712 u100 100),(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R Z2486 u80 80),(R (R Z6790 u16 16) u80 80),(R Z2486 u80 80),(R Z2486 u80 80)⟩,Z3688⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3979,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z767,(R Z4959 u22 22),Z767,Z767⟩,⟨Z1961,Z6162,Z1961,Z1961⟩,⟨Z2779,(R (R Z7414 u16 16) u80 80),Z2779,Z2779⟩⟩,⟨⟨(R u65 Z233 65),Z4167,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1151,Z5143,Z1151,Z1151⟩,⟨Z2164,(R (R (R Z6346 u16 16) u64 64) u80 80),Z2164,Z2164⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),Z7769,(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z375 u16 16),Z4441,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u93 Z1486 93),(R (R Z5464 u22 22) u100 100),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u124 Z2284 124),(R Z6566 u64 64),(R u124 Z2284 124),(R u124 Z2284 124)⟩,Z3506⟩,⟨⟨(R u91 Z541 91),Z4775,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1729,Z5886,Z1729,Z1729⟩,⟨(R u113 Z2511 113),(R Z6857 u116 116),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4015,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z907 u20 20),Z5003,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u39 Z1989 39),Z6208,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u120 (R (R Z2888 u88 88) u116 116) 120),(R (R Z7444 u16 16) u80 80),(R u120 (R (R Z2888 u88 88) u116 116) 120),(R u120 (R (R Z2888 u88 88) u116 116) 120)⟩⟩,⟨⟨Z285,Z4231,Z285,Z285⟩,⟨Z1200,(R Z5216 u22 22),Z1200,Z1200⟩,⟨Z2188,Z6392,Z2188,Z2188⟩,Z3320⟩,⟨⟨(R u1 Z421 1),Z4535,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u29 Z1503 29),(R Z5532 u100 100),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2324 109),(R Z6606 u116 116),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3591⟩,⟨⟨Z565,Z4819,Z565,Z565⟩,⟨Z1789,Z5994,Z1789,Z1789⟩,⟨(R u49 Z2530 49),(R (R Z7038 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4067,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u84 Z968 84),Z5060,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z2043,Z6258,Z2043,Z2043⟩,⟨(R u62 Z2964 62),(R (R Z7463 u16 16) u80 80),(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨Z302,(R (R Z4332 u22 22) u100 100),Z302,Z302⟩,⟨Z1321,Z5259,Z1321,Z1321⟩,⟨Z2224,(R (R Z6452 u88 88) u92 92),Z2224,Z2224⟩,Z3375⟩,⟨⟨Z483,Z4652,Z483,Z483⟩,⟨(R u29 Z1567 29),Z5599,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R (R Z2456 u46 46) u47 47) u64 64),Z6694,(R (R (R Z2456 u46 46) u47 47) u64 64),(R (R (R Z2456 u46 46) u47 47) u64 64)⟩,Z3641⟩,⟨⟨Z600,(R Z4862 u100 100),Z600,Z600⟩,⟨Z1829,Z6050,Z1829,Z1829⟩,⟨(R u49 Z2588 49),(R Z7152 u116 116),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3843⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3880,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z714,Z4924,Z714,Z714⟩,⟨Z1930,Z6118,Z1930,Z1930⟩,⟨(R u113 Z2720 113),(R (R Z7300 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z178,Z4136,Z178,Z178⟩,⟨Z1091,Z5109,Z1091,Z1091⟩,⟨Z2139,(R (R Z6314 u16 16) u80 80),Z2139,Z2139⟩,⟨(R u124 Z3081 124),(R (R Z7704 u64 64) u92 92),(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨(R Z352 u103 103),Z4385,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R (R u91 Z1411 91) u92 92),(R Z5426 u22 22),(R (R u91 Z1411 91) u92 92),(R (R u91 Z1411 91) u92 92)⟩,⟨Z2257,Z6542,Z2257,Z2257⟩,Z3464⟩,⟨⟨Z509,Z4755,Z509,Z509⟩,⟨(R (R (R Z1658 u80 80) u88 88) u92 92),Z5732,(R (R (R Z1658 u80 80) u88 88) u92 92),(R (R (R Z1658 u80 80) u88 88) u92 92)⟩,⟨(R u49 Z2495 49),(R (R Z6823 u88 88) u116 116),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3706⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3991 u22 22),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z774 u80 80),Z4968,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1969,(R (R Z6176 u16 16) u80 80),Z1969,Z1969⟩,⟨(R u63 Z2802 63),(R (R (R Z7424 u16 16) u80 80) u88 88),(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨Z256,(R Z4194 u22 22),Z256,Z256⟩,⟨Z1158,(R Z5152 u100 100),Z1158,Z1158⟩,⟨Z2175,(R Z6358 u92 92),Z2175,Z2175⟩,⟨(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R Z7781 u64 64),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z379 u16 16),Z4451,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u93 Z1490 93),(R Z5474 u22 22),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R (R (R u45 Z2312 45) u46 46) u47 47) u61 61),Z6576,(R (R (R (R u45 Z2312 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2312 45) u46 46) u47 47) u61 61)⟩,Z3542⟩,⟨⟨Z545,(R Z4799 u22 22),Z545,Z545⟩,⟨Z1737,Z5954,Z1737,Z1737⟩,⟨(R u113 Z2515 113),(R (R Z6873 u64 64) u116 116),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3756⟩⟩,⟨⟨⟨Z88,Z4027,Z88,Z88⟩,⟨(R u84 Z923 84),(R Z5012 u100 100),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R (R u39 Z1999 39) u47 47),Z6224,(R (R u39 Z1999 39) u47 47),(R (R u39 Z1999 39) u47 47)⟩,⟨(R u120 (R (R Z2892 u88 88) u116 116) 120),(R (R Z7449 u16 16) u80 80),(R u120 (R (R Z2892 u88 88) u116 116) 120),(R u120 (R (R Z2892 u88 88) u116 116) 120)⟩⟩,⟨⟨Z289,(R Z4313 u22 22),Z289,Z289⟩,⟨(R (R Z1226 u20 20) u56 56),(R Z5225 u100 100),(R (R Z1226 u20 20) u56 56),(R (R Z1226 u20 20) u56 56)⟩,⟨Z2198,Z6410,Z2198,Z2198⟩,Z3328⟩,⟨⟨(R u65 Z447 65),(R Z4563 u100 100),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5537,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u109 Z2356 109),(R Z6626 u64 64),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3614⟩,⟨⟨Z573,(R Z4828 u100 100),Z573,Z573⟩,⟨(R Z1815 u100 100),Z6004,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2554 113),(R (R Z7072 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3795⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4077,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u84 Z972 84),Z5066,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z2071,(R Z6272 u116 116),Z2071,Z2071⟩,⟨(R u124 Z2976 124),(R (R Z7469 u16 16) u80 80),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u39 Z310 39),(R Z4336 u22 22),(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1330,(R Z5268 u100 100),Z1330,Z1330⟩,⟨Z2235,(R Z6466 u88 88),Z2235,Z2235⟩,Z3399⟩,⟨⟨Z491,Z4675,Z491,Z491⟩,⟨(R u93 Z1581 93),(R Z5608 u100 100),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R (R Z2461 u16 16) u46 46) u64 64),Z6738,(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R (R Z2461 u16 16) u46 46) u64 64)⟩,Z3651⟩,⟨⟨(R (R Z614 u80 80) u92 92),Z4871,(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨Z1833,Z6062,Z1833,Z1833⟩,⟨(R u113 Z2613 113),(R (R (R Z7191 u16 16) u80 80) u92 92),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3852⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3884,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z720 u80 80),Z4930,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1937,Z6133,Z1937,Z1937⟩,⟨(R u62 Z2751 62),(R Z7346 u92 92),(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨(R Z189 u100 100),Z4147,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1140,Z5118,Z1140,Z1140⟩,⟨Z2151,(R (R Z6321 u16 16) u80 80),Z2151,Z2151⟩,⟨(R u124 (R (R Z3100 u92 92) u116 116) 124),(R Z7735 u116 116),(R u124 (R (R Z3100 u92 92) u116 116) 124),(R u124 (R (R Z3100 u92 92) u116 116) 124)⟩⟩,⟨⟨Z357,Z4403,Z357,Z357⟩,⟨(R u29 Z1468 29),(R Z5436 u22 22),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2269,Z6552,Z2269,Z2269⟩,Z3489⟩,⟨⟨Z513,Z4761,Z513,Z513⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5755 u100 100),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2503 49),Z6841,(R u49 Z2503 49),(R u49 Z2503 49)⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3997,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4973,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1974,(R Z6190 u92 92),Z1974,Z1974⟩,⟨(R u120 Z2817 120),(R (R (R (R Z7428 u16 16) u80 80) u88 88) u116 116),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R Z270 u22 22),Z4211,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1186,Z5173,Z1186,Z1186⟩,⟨Z2179,Z6368,Z2179,Z2179⟩,⟨(R u63 (R (R Z3237 u47 47) u61 61) 63),(R (R Z7807 u64 64) u116 116),(R u63 (R (R Z3237 u47 47) u61 61) 63),(R u63 (R (R Z3237 u47 47) u61 61) 63)⟩⟩,⟨⟨Z392,Z4519,Z392,Z392⟩,⟨(R u93 Z1494 93),(R Z5489 u22 22),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2316 109),Z6584,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3550⟩,⟨⟨(R u91 Z550 91),(R Z4804 u22 22),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R Z1760 u100 100),Z5966,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2522,(R (R Z6937 u16 16) u80 80),Z2522,Z2522⟩,Z3761⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4032,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z929,Z5022,Z929,Z929⟩,⟨Z2030,Z6238,Z2030,Z2030⟩,⟨(R u113 Z2921 113),(R (R Z7454 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z293,(R Z4318 u22 22),Z293,Z293⟩,⟨(R u93 Z1287 93),Z5230,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2205,Z6418,Z2205,Z2205⟩,Z3337⟩,⟨⟨Z465,(R Z4571 u100 100),Z465,Z465⟩,⟨(R u93 Z1531 93),(R Z5546 u100 100),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2362 109),(R Z6654 u116 116),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3618⟩,⟨⟨Z580,Z4833,Z580,Z580⟩,⟨Z1821,Z6022,Z1821,Z1821⟩,⟨(R u113 Z2558 113),(R (R (R Z7076 u16 16) u80 80) u116 116),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3811⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4084 u100 100),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R (R u84 Z1036 84) u88 88) u92 92),(R Z5089 u22 22),(R (R (R u84 Z1036 84) u88 88) u92 92),(R (R (R u84 Z1036 84) u88 88) u92 92)⟩,⟨Z2083,(R (R Z6294 u16 16) u80 80),Z2083,Z2083⟩,⟨Z2992,(R (R (R Z7475 u16 16) u80 80) u116 116),Z2992,Z2992⟩⟩,⟨⟨Z328,(R Z4349 u22 22),Z328,Z328⟩,⟨Z1353,Z5278,Z1353,Z1353⟩,⟨Z2239,(R Z6478 u88 88),Z2239,Z2239⟩,Z3427⟩,⟨⟨Z497,(R Z4736 u22 22),Z497,Z497⟩,⟨(R u93 Z1593 93),Z5618,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2472,(R (R Z6749 u16 16) u80 80),Z2472,Z2472⟩,Z3671⟩,⟨⟨Z618,Z4904,Z618,Z618⟩,⟨Z1837,Z6074,Z1837,Z1837⟩,⟨(R u113 Z2617 113),(R (R Z7195 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3856⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3873,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u109 (R u93 Z663 93) 109),(R Z4911 u100 100),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u45 (R u39 Z1885 39) 45),Z6092,(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨(R (R (R Z2653 u20 20) u56 56) u60 60),(R Z7209 u116 116),(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z2653 u20 20) u56 56) u60 60)⟩⟩,⟨⟨(R Z164 u20 20),Z4103,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R (R (R u84 Z1041 84) u88 88) u92 92) u116 116),(R Z5096 u22 22),(R (R (R (R u84 Z1041 84) u88 88) u92 92) u116 116),(R (R (R (R u84 Z1041 84) u88 88) u92 92) u116 116)⟩,⟨(R u109 Z2110 109),(R (R (R Z6304 u16 16) u80 80) u88 88),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R (R Z3023 u27 27) u60 60),(R Z7551 u64 64),(R (R Z3023 u27 27) u60 60),(R (R Z3023 u27 27) u60 60)⟩⟩,⟨⟨Z340,Z4372,Z340,Z340⟩,⟨Z1358,Z5298,Z1358,Z1358⟩,⟨Z2244,(R Z6508 u92 92),Z2244,Z2244⟩,Z3454⟩,⟨⟨Z502,Z4742,Z502,Z502⟩,⟨(R (R Z1631 u16 16) u64 64),(R Z5708 u100 100),(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R Z2483 u80 80),(R (R Z6784 u16 16) u80 80),(R Z2483 u80 80),(R Z2483 u80 80)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3954,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z747 u16 16) u47 47),(R Z4955 u22 22),(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨(R Z1948 u46 46),Z6150,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u120 Z2772 120),(R (R Z7403 u16 16) u80 80),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R u65 Z221 65),Z4156,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1146,Z5139,Z1146,Z1146⟩,⟨(R Z2159 u46 46),(R (R Z6336 u16 16) u80 80),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7748 u116 116),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z369,(R Z4431 u100 100),Z369,Z369⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z5457 u22 22),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u124 Z2278 124),Z6562,(R u124 Z2278 124),(R u124 Z2278 124)⟩,Z3498⟩,⟨⟨(R Z533 u27 27),Z4771,(R Z533 u27 27),(R Z533 u27 27)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5796,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2508 113),(R Z6850 u116 116),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3730⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4008,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4985,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u39 Z1983 39),Z6200,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u120 Z2874 120),(R (R (R Z7436 u16 16) u80 80) u92 92),(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨Z282,Z4220,Z282,Z282⟩,⟨(R Z1197 u88 88),(R (R Z5212 u22 22) u100 100),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2185,Z6386,Z2185,Z2185⟩,Z3317⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z4531,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨(R u93 Z1499 93),Z5514,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2321 109),(R Z6597 u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3582⟩,⟨⟨(R u91 Z557 91),Z4815,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u39 Z1770 39),(R Z5988 u92 92),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u49 Z2527 49),Z6951,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3767⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4063 u22 22),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z959 u20 20),Z5042,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u39 Z2037 39),Z6254,(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨(R u62 Z2952 62),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨Z298,(R Z4328 u22 22),Z298,Z298⟩,⟨Z1310,Z5241,Z1310,Z1310⟩,⟨Z2219,Z6434,Z2219,Z2219⟩,Z3359⟩,⟨⟨Z476,Z4603,Z476,Z476⟩,⟨(R u29 Z1555 29),Z5567,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2421 109),Z6674,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3635⟩,⟨⟨(R Z591 u16 16),Z4854,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1826,(R (R Z6042 u16 16) u80 80),Z1826,Z1826⟩,⟨(R u49 Z2578 49),(R Z7136 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3877,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z693 u16 16) u46 46),Z4916,(R (R Z693 u16 16) u46 46),(R (R Z693 u16 16) u46 46)⟩,⟨(R u109 Z1917 109),(R (R Z6110 u16 16) u80 80),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u49 Z2693 49),(R (R Z7297 u16 16) u80 80),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z172,(R Z4131 u22 22),Z172,Z172⟩,⟨(R u93 Z1077 93),(R Z5105 u100 100),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 Z2122 109),(R (R Z6310 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 (R u91 Z3034 91) 124),(R (R Z7696 u64 64) u92 92),(R u124 (R u91 Z3034 91) 124),(R u124 (R u91 Z3034 91) 124)⟩⟩,⟨⟨(R Z349 u103 103),(R Z4382 u100 100),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R (R u91 Z1408 91) u92 92),(R Z5422 u22 22),(R (R u91 Z1408 91) u92 92),(R (R u91 Z1408 91) u92 92)⟩,⟨Z2251,Z6536,Z2251,Z2251⟩,Z3460⟩,⟨⟨Z506,Z4751,Z506,Z506⟩,⟨(R (R Z1655 u80 80) u92 92),Z5718,(R (R Z1655 u80 80) u92 92),(R (R Z1655 u80 80) u92 92)⟩,⟨(R Z2487 u80 80),(R (R (R Z6792 u16 16) u64 64) u80 80),(R Z2487 u80 80),(R Z2487 u80 80)⟩,Z3699⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3980,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z771 u80 80),(R Z4960 u22 22),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1962,Z6170,Z1962,Z1962⟩,⟨(R Z2785 u126 126),(R (R Z7415 u16 16) u80 80),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z244,Z4168,Z244,Z244⟩,⟨Z1152,(R Z5148 u100 100),Z1152,Z1152⟩,⟨Z2166,(R (R (R Z6348 u16 16) u64 64) u80 80),Z2166,Z2166⟩,⟨(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),(R Z7770 u116 116),(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z376,Z4445,Z376,Z376⟩,⟨(R u93 Z1487 93),(R (R Z5466 u22 22) u100 100),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u124 Z2287 124),Z6570,(R u124 Z2287 124),(R u124 Z2287 124)⟩,Z3517⟩,⟨⟨Z542,Z4777,Z542,Z542⟩,⟨Z1730,(R (R Z5894 u16 16) u80 80),Z1730,Z1730⟩,⟨(R u113 Z2512 113),(R Z6862 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4023,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z920 84),Z5005,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u39 Z1993 39),(R Z6210 u116 116),(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨(R u120 (R (R Z2889 u88 88) u116 116) 120),(R (R Z7445 u16 16) u80 80),(R u120 (R (R Z2889 u88 88) u116 116) 120),(R u120 (R (R Z2889 u88 88) u116 116) 120)⟩⟩,⟨⟨Z286,Z4232,Z286,Z286⟩,⟨Z1209,(R Z5217 u22 22),Z1209,Z1209⟩,⟨Z2189,Z6394,Z2189,Z2189⟩,Z3323⟩,⟨⟨(R u65 Z434 65),Z4536,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5533,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u109 Z2325 109),Z6610,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3595⟩,⟨⟨Z567,Z4820,Z567,Z567⟩,⟨(R (R Z1812 u100 100) u103 103),Z5996,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u49 Z2531 49),(R (R Z7069 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3774⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4068,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u84 Z969 84),Z5062,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z2045,Z6262,Z2045,Z2045⟩,⟨(R u62 Z2965 62),(R (R Z7464 u16 16) u80 80),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z305,(R Z4333 u22 22),Z305,Z305⟩,⟨Z1322,Z5261,Z1322,Z1322⟩,⟨Z2229,(R Z6454 u88 88),Z2229,Z2229⟩,Z3380⟩,⟨⟨Z486,Z4655,Z486,Z486⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5601,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R (R (R Z2457 u16 16) u46 46) u47 47),Z6696,(R (R (R Z2457 u16 16) u46 46) u47 47),(R (R (R Z2457 u16 16) u46 46) u47 47)⟩,Z3642⟩,⟨⟨Z606,(R Z4863 u100 100),Z606,Z606⟩,⟨Z1830,(R Z6054 u88 88),Z1830,Z1830⟩,⟨(R u49 Z2589 49),(R Z7157 u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3845⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3881,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z715,Z4926,Z715,Z715⟩,⟨Z1931,(R Z6122 u88 88),Z1931,Z1931⟩,⟨Z2731,(R (R (R Z7301 u16 16) u80 80) u116 116),Z2731,Z2731⟩⟩,⟨⟨(R u84 Z179 84),Z4137,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1127,Z5110,Z1127,Z1127⟩,⟨Z2144,(R (R Z6316 u16 16) u80 80),Z2144,Z2144⟩,⟨(R u124 Z3084 124),(R (R (R Z7722 u64 64) u92 92) u116 116),(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨Z353,Z4388,Z353,Z353⟩,⟨(R u91 Z1412 91),(R Z5432 u22 22),(R u91 Z1412 91),(R u91 Z1412 91)⟩,⟨Z2260,Z6544,Z2260,Z2260⟩,Z3465⟩,⟨⟨Z510,Z4757,Z510,Z510⟩,⟨Z1659,Z5733,Z1659,Z1659⟩,⟨(R u49 Z2497 49),(R Z6830 u92 92),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3707⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3992 u22 22),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z776,(R Z4969 u100 100),Z776,Z776⟩,⟨Z1971,Z6178,Z1971,Z1971⟩,⟨(R u63 (R u39 Z2804 39) 63),(R (R (R Z7425 u16 16) u80 80) u88 88),(R u63 (R u39 Z2804 39) 63),(R u63 (R u39 Z2804 39) 63)⟩⟩,⟨⟨Z262,(R Z4195 u22 22),Z262,Z262⟩,⟨Z1167,Z5158,Z1167,Z1167⟩,⟨Z2176,(R Z6360 u92 92),Z2176,Z2176⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z7786 u64 64) u116 116),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z380,Z4452,Z380,Z380⟩,⟨(R u93 Z1491 93),(R Z5475 u22 22),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2313 109),(R Z6578 u116 116),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3545⟩,⟨⟨(R u91 Z546 91),(R Z4800 u22 22),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1755,Z5958,Z1755,Z1755⟩,⟨(R u113 Z2516 113),(R (R Z6886 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4028,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u84 Z924 84),(R Z5014 u100 100),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R (R u39 Z2001 39) u47 47),Z6228,(R (R u39 Z2001 39) u47 47),(R (R u39 Z2001 39) u47 47)⟩,⟨(R u49 Z2895 49),(R (R Z7450 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z290,(R Z4314 u22 22),Z290,Z290⟩,⟨(R Z1278 u27 27),Z5226,(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨Z2199,Z6412,Z2199,Z2199⟩,Z3331⟩,⟨⟨Z455,(R Z4564 u100 100),Z455,Z455⟩,⟨(R u93 Z1527 93),(R Z5542 u100 100),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2357 109),(R Z6630 u116 116),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3615⟩,⟨⟨Z574,Z4829,Z574,Z574⟩,⟨(R Z1817 u103 103),Z6014,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2555 113),(R (R Z7073 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4079,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u91 Z979 91),Z5067,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u120 Z2072 120),Z6276,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u124 Z2986 124),(R (R Z7470 u16 16) u80 80),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u39 Z315 39),(R Z4343 u22 22),(R u39 Z315 39),(R u39 Z315 39)⟩,⟨Z1333,(R Z5270 u100 100),Z1333,Z1333⟩,⟨Z2236,(R (R Z6470 u88 88) u116 116),Z2236,Z2236⟩,Z3417⟩,⟨⟨Z492,Z4676,Z492,Z492⟩,⟨(R u93 Z1582 93),(R Z5610 u100 100),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2466,Z6739,Z2466,Z2466⟩,Z3652⟩,⟨⟨(R Z615 u92 92),Z4883,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1834,Z6064,Z1834,Z1834⟩,⟨(R u113 Z2614 113),(R (R Z7192 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3853⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3885,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z721 u80 80),Z4931,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1940,Z6134,Z1940,Z1940⟩,⟨(R (R Z2757 u22 22) u56 56),(R (R Z7347 u92 92) u116 116),(R (R Z2757 u22 22) u56 56),(R (R Z2757 u22 22) u56 56)⟩⟩,⟨⟨(R u1 Z195 1),Z4148,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1142 u88 88),Z5120,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2152,(R (R (R Z6326 u16 16) u80 80) u116 116),Z2152,Z2152⟩,⟨(R u124 (R Z3101 u92 92) 124),(R Z7740 u64 64),(R u124 (R Z3101 u92 92) 124),(R u124 (R Z3101 u92 92) 124)⟩⟩,⟨⟨Z359,Z4404,Z359,Z359⟩,⟨(R u29 Z1471 29),(R Z5437 u22 22),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u124 Z2271 124),Z6554,(R u124 Z2271 124),(R u124 Z2271 124)⟩,Z3491⟩,⟨⟨Z517,Z4762,Z517,Z517⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5756 u100 100),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2504 49),(R Z6842 u116 116),(R u49 Z2504 49),(R u49 Z2504 49)⟩,Z3718⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3999,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4974,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1975,(R Z6192 u92 92),Z1975,Z1975⟩,⟨(R u120 Z2820 120),(R (R (R Z7430 u16 16) u80 80) u88 88),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z275,Z4212,Z275,Z275⟩,⟨Z1192,Z5178,Z1192,Z1192⟩,⟨Z2180,Z6374,Z2180,Z2180⟩,⟨(R u124 (R u120 Z3307 120) 124),(R (R Z7822 u64 64) u116 116),(R u124 (R u120 Z3307 120) 124),(R u124 (R u120 Z3307 120) 124)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4520,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u93 Z1495 93),(R Z5494 u22 22),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2317 109),Z6586,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3551⟩,⟨⟨Z551,(R Z4806 u22 22),Z551,Z551⟩,⟨(R Z1761 u100 100),(R (R Z5970 u16 16) u80 80),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u49 Z2523 49),(R (R Z6938 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4051,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z934,Z5023,Z934,Z934⟩,⟨(R u39 Z2031 39),Z6240,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u113 Z2927 113),(R (R (R Z7455 u16 16) u80 80) u116 116),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z294,(R Z4319 u22 22),Z294,Z294⟩,⟨(R u93 (R u91 Z1292 91) 93),Z5236,(R u93 (R u91 Z1292 91) 93),(R u93 (R u91 Z1292 91) 93)⟩,⟨Z2209,Z6422,Z2209,Z2209⟩,Z3339⟩,⟨⟨Z470,(R Z4572 u100 100),Z470,Z470⟩,⟨(R u93 Z1532 93),Z5552,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2364 109),(R Z6658 u116 116),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3619⟩,⟨⟨Z581,(R Z4849 u100 100),Z581,Z581⟩,⟨Z1822,(R Z6025 u64 64),Z1822,Z1822⟩,⟨(R Z2574 u116 116),(R (R Z7078 u16 16) u80 80),(R Z2574 u116 116),(R Z2574 u116 116)⟩,Z3813⟩⟩,⟨⟨⟨Z139,Z4087,Z139,Z139⟩,⟨(R (R (R (R u84 Z1037 84) u88 88) u92 92) u116 116),(R Z5091 u22 22),(R (R (R (R u84 Z1037 84) u88 88) u92 92) u116 116),(R (R (R (R u84 Z1037 84) u88 88) u92 92) u116 116)⟩,⟨(R u45 Z2084 45),(R (R Z6296 u16 16) u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2997 u126 126),(R (R (R Z7476 u16 16) u80 80) u116 116),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z329,(R Z4350 u22 22),Z329,Z329⟩,⟨(R Z1354 u92 92),Z5279,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z2240,(R Z6494 u92 92),Z2240,Z2240⟩,Z3430⟩,⟨⟨Z498,Z4737,Z498,Z498⟩,⟨Z1606,Z5619,Z1606,Z1606⟩,⟨Z2473,(R (R Z6764 u16 16) u80 80),Z2473,Z2473⟩,Z3672⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4906 u22 22),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1838,(R Z6078 u116 116),Z1838,Z1838⟩,⟨(R Z2626 u116 116),(R (R (R Z7196 u16 16) u80 80) u116 116),(R Z2626 u116 116),(R Z2626 u116 116)⟩,Z3857⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35304 ok35304)
