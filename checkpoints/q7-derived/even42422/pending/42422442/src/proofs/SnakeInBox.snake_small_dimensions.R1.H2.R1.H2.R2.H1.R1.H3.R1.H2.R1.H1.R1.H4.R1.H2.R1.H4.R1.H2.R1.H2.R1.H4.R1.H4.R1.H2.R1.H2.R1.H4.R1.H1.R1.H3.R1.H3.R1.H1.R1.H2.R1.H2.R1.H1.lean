import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s37031 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178833) (lf 1098997069488488516) (lf 57349)) (node (lf 8707655931444491223180) (lf 8322023464) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130306960629957) (lf 9372026963314640552008) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040911023) (lf 828752500785184780) (lf 16040911023) (lf 16040911023))) (node (node (lf 13355901063) (lf 3219847) (lf 13355901063) (lf 13355901063)) (node (lf 11363716799950764785700) (lf 9371846803936382615596) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 778333) (lf 1130481581190922252) (lf 778333) (lf 778333)) (node (lf 2023543) (lf 828752501456273430) (lf 2023543) (lf 2023543))) (node (node (lf 12013723795) (lf 918829986595848227) (lf 12013723795) (lf 12013723795)) (node (lf 1548459) (lf 1144009971320225838) (lf 1548459) (lf 1548459)) (node (lf 1990851) (lf 1130531060959739942) (lf 1990851) (lf 1990851)) (node (lf 9187586568371679461560) (lf 882795692287361060) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 88859811120685952419553314) (lf 13087014996) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 12027736550504451858498) (lf 100062001266742) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 136905372803301) (lf 1130538762238869612) (lf 136905372803301) (lf 136905372803301)) (node (lf 3375385) (lf 1062950678941237296) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1597575) (lf 3490139) (lf 1071984262045827152) (lf 1597575)) (node (lf 97318524477583) (lf 1144026463994478632) (lf 97318524477583) (lf 97318524477583)) (node (lf 53331750395977) (lf 1144026463994642508) (lf 53331750395977) (lf 53331750395977)) (node (lf 13577312605488510795824) (lf 118756651696140) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1155085) (lf 94568939094056) (lf 1155085) (lf 1155085)) (node (lf 9002857885867424759972) (lf 94566322274348) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 2056395) (lf 1130493675953225742) (lf 2056395) (lf 2056395)) (node (lf 136905775538391) (lf 101165136740374) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 118209782145159) (lf 900827140072210486) (lf 118209782145159) (lf 118209782145159)) (node (lf 12685058221) (lf 900818887963639860) (lf 12685058221) (lf 12685058221)) (node (lf 16443580645) (lf 1130538758212337712) (lf 16443580645) (lf 16443580645)) (node (lf 69826975227999) (lf 1071946878650286116) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 26940786663433) (lf 8322285603) (lf 26940786663433) (lf 26940786663433)) (node (lf 40136939708425) (lf 109957605818432) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040943787) (lf 1153011673687425032) (lf 16040943787) (lf 16040943787)) (node (lf 3227943) (lf 1153049059767681072) (lf 3227943) (lf 3227943)))) (node (node (node (lf 4630683653) (lf 3211625) (lf 9076897092324469669996) (lf 4630683653)) (node (lf 35737416622125) (lf 1144050653250650152) (lf 35737416622125) (lf 35737416622125)) (node (lf 1089988771729391762) (lf 139646433460308) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 1153054011731837104) (lf 8707601871202370748430) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 13758734477) (lf 131952334995496) (lf 13758734477) (lf 13758734477)) (node (lf 105015777091735) (lf 9371765740242601426990) (lf 105015777091735) (lf 105015777091735)) (node (lf 1040479) (lf 137998642053140) (lf 1040479) (lf 1040479)) (node (lf 9372063017957968363702) (lf 9076861016248450646038) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 120958896734348) (lf 6442999872) (lf 120958896734348) (lf 120958896734348)) (node (lf 17114325167) (lf 963869282746941492) (lf 17114325167) (lf 17114325167)) (node (lf 7449927751) (lf 1130534361507938372) (lf 7449927751) (lf 7449927751)) (node (lf 141304358969585) (lf 1153052357497307172) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 11611234443) (lf 918828887084204072) (lf 11611234443) (lf 11611234443)) (node (lf 128107668906181) (lf 117654187327552) (lf 128107668906181) (lf 128107668906181)) (node (lf 132507057873101) (lf 101164197216264) (lf 132507057873101) (lf 132507057873101)) (node (lf 3522869) (lf 140750777417798) (lf 3522869) (lf 3522869)))) (node (node (node (lf 2617319431) (lf 3408241) (lf 2617319431) (lf 2617319431)) (node (lf 1466419) (lf 7896026213243641315372) (lf 1466419) (lf 1466419)) (node (lf 135804250415303) (lf 1130480481410842632) (lf 135804250415303) (lf 135804250415303)) (node (lf 66528305913909) (lf 6493992585651732906004) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1171597) (lf 94564442988588) (lf 1171597) (lf 1171597)) (node (lf 12416630964) (lf 918829987132964910) (lf 12416630964) (lf 12416630964)) (node (lf 942183) (lf 1130511269615927332) (lf 942183) (lf 942183)) (node (lf 141303956299961) (lf 972874287541518372) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 88255274378863047984037892) (lf 963880284506996808) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1613893) (lf 1116992771199598646) (lf 1613893) (lf 1613893)) (node (lf 1908841) (lf 138005219033168) (lf 1908841) (lf 1908841)) (node (lf 3449251) (lf 882796791798988838) (lf 3449251) (lf 3449251))) (node (node (lf 97318390292645) (lf 98961684070440) (lf 97318390292645) (lf 97318390292645)) (node (lf 1679437) (lf 918844281589432392) (lf 1679437) (lf 1679437)) (node (lf 69826438291503) (lf 140746615816200) (lf 69826438291503) (lf 69826438291503)) (node (lf 3547567) (lf 1108015263054217324) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 286727) (lf 3195219) (lf 1153051260133146692) (lf 286727)) (node (lf 1433647) (lf 963880277192015912) (lf 1433647) (lf 1433647)) (node (lf 1062962225558880396) (lf 963882476215369804) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 62129856946281) (lf 972867688861040652) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 2751537159) (lf 3441021) (lf 2751537159) (lf 2751537159)) (node (lf 101716973740181) (lf 9150503889449974857772) (lf 101716973740181) (lf 101716973740181)) (node (lf 1007711) (lf 1130500272888872972) (lf 1007711) (lf 1007711)) (node (lf 69827109511271) (lf 972867689532129302) (lf 69827109511271) (lf 69827109511271))) (node (node (lf 5704687637) (lf 107214061436974) (lf 5704687637) (lf 5704687637)) (node (lf 2056383) (lf 819754093865517108) (lf 2056383) (lf 2056383)) (node (lf 1876069) (lf 1130538757541249062) (lf 1876069) (lf 1876069)) (node (lf 1024123) (lf 9002893903664964468772) (lf 1024123) (lf 1024123))) (node (node (lf 100617059360903) (lf 117658683703382) (lf 100617059360903) (lf 100617059360903)) (node (lf 12027736550504384708614) (lf 8855401025763917086774) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 9150666052579048063176) (lf 140754334629998) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3359007) (lf 1153029268558086192) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1335443) (lf 3440993) (lf 140753326932048) (lf 1335443)) (node (lf 131403384971431) (lf 8322187304) (lf 131403384971431) (lf 131403384971431)) (node (lf 12396716473473078755400) (lf 1117004866096398412) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 141303419363565) (lf 9076861010750892507148) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 9887797121270128132100) (lf 109955994943523) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 9002857885867424645268) (lf 1144008871808827436) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 6510321741) (lf 1130511268139532302) (lf 6510321741) (lf 6510321741)) (node (lf 140204444672183) (lf 1071957876451164182) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 963870385950048390) (lf 107214598307894) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4362592311) (lf 7896125296833490157620) (lf 4362592311) (lf 4362592311)) (node (lf 15906676933) (lf 16845832272) (lf 15906676933) (lf 15906676933)) (node (lf 14093884496544902398014) (lf 1044953871812460580) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 57727649128485) (lf 139651063988320) (lf 57727649128485) (lf 57727649128485)) (node (lf 57729796874309) (lf 112155823800384) (lf 57729796874309) (lf 57729796874309)) (node (lf 62129722712141) (lf 972868788104249352) (lf 62129722712141) (lf 62129722712141)) (node (lf 3457321) (lf 1153052358302613552) (lf 3457321) (lf 3457321)))) (node (node (node (lf 11074084997) (lf 3342697) (lf 11074084997) (lf 11074084997)) (node (lf 62126769446959) (lf 7895990184446622285868) (lf 62126769446959) (lf 62126769446959)) (node (lf 12544200348022960848916) (lf 1144031961552781398) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 7986896979) (lf 1153011674090078222) (lf 7986896979) (lf 7986896979))) (node (node (lf 1171471) (lf 13087244328) (lf 1171471) (lf 1171471)) (node (lf 135802102669463) (lf 963865983540789294) (lf 135802102669463) (lf 135802102669463)) (node (lf 1585320401457348688) (lf 1130537656821645332) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 9372058511608756486326) (lf 7231871364596804927524) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 157236471513102) (lf 136350381572160) (lf 157236471513102) (lf 157236471513102)) (node (lf 175926223028284) (lf 1116991671688233012) (lf 175926223028284) (lf 175926223028284)) (node (lf 6912794663) (lf 138001997496390) (lf 6912794663) (lf 6912794663)) (node (lf 17249059056) (lf 7231916401692590342182) (lf 17249059056) (lf 17249059056))) (node (node (lf 8633859947400709554314) (lf 810743593928343592) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1044953874296258756) (lf 1144031961552699456) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 132507057823917) (lf 1098979473275912200) (lf 132507057823917) (lf 132507057823917)) (node (lf 3506487) (lf 130854232637520) (lf 3506487) (lf 3506487)))) (node (node (node (lf 4764852231) (lf 3277173) (lf 4764852231) (lf 4764852231)) (node (lf 12282405043) (lf 9371765739143089799212) (lf 12282405043) (lf 12282405043)) (node (lf 9076798002144061571270) (lf 1130500272620437512) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 112434676557187077582389332) (lf 738671708118220820) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1450127) (lf 1116987276527599660) (lf 1450127) (lf 1450127)) (node (lf 16644513974) (lf 9371864819434403758126) (lf 16644513974) (lf 16644513974)) (node (lf 1892581) (lf 1130531060825522212) (lf 1892581) (lf 1892581)) (node (lf 141303956283625) (lf 9002803831672416895012) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 125906229502117) (lf 112155823800355) (lf 125906229502117) (lf 125906229502117)) (node (lf 97926681079912863791333380) (lf 900819987475267638) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 66528037642281) (lf 138004682965102) (lf 66528037642281) (lf 66528037642281)) (node (lf 3178761) (lf 1044953871946678310) (lf 3178761) (lf 3178761))) (node (node (lf 130303739125925) (lf 100059853537320) (lf 130303739125925) (lf 130303739125925)) (node (lf 51132727140421) (lf 963880277192114248) (lf 51132727140421) (lf 51132727140421)) (node (lf 132507192090799) (lf 9003056017858387312648) (lf 132507192090799) (lf 132507192090799)) (node (lf 3260741) (lf 140753864425588) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1106053) (lf 3490133) (lf 140750776565830) (lf 1106053)) (node (lf 25841409253391) (lf 109959484866600) (lf 25841409253391) (lf 25841409253391)) (node (lf 16040681671) (lf 112158508220492) (lf 16040681671) (lf 16040681671)) (node (lf 62129856913457) (lf 1153012773467504652) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 13490004103) (lf 3359103) (lf 13490004103) (lf 13490004103)) (node (lf 103916265447573) (lf 94564443127852) (lf 103916265447573) (lf 103916265447573)) (node (lf 1810643) (lf 137998105182220) (lf 1810643) (lf 1810643)) (node (lf 69826975260727) (lf 6494001593950499291158) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 1237015) (lf 98966985769012) (lf 1237015) (lf 1237015)) (node (lf 1126004373065187498) (lf 918833285130879028) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 7047258149) (lf 1130512369932877872) (lf 7047258149) (lf 7047258149)) (node (lf 2056427) (lf 8560181053094384680996) (lf 2056427) (lf 2056427))) (node (node (lf 819750800901554310) (lf 117660831416406) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 127008023060679) (lf 100063880413238) (lf 127008023060679) (lf 127008023060679)) (node (lf 1117024664621465800) (lf 828740405888663560) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3490079) (lf 1062946276331094064) (lf 3490079) (lf 3490079)))) (node (node (node (lf 872488965) (lf 3539297) (lf 1062977069904658536) (lf 872488965)) (node (lf 7010555477762724118670) (lf 1144031961552699432) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1513271053890756680) (lf 117656066375764) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 141303419363505) (lf 6125057700878335901710) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 11610988683) (lf 112155286634531) (lf 11610988683) (lf 11610988683)) (node (lf 11437260579116744491030) (lf 810743598760230958) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 8389369933) (lf 1130531059349127182) (lf 8389369933) (lf 8389369933)) (node (lf 140204310421719) (lf 1153029266813255702) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 18790662164) (lf 112163272884288) (lf 18790662164) (lf 18790662164)) (node (lf 4228309039) (lf 918833288352202804) (lf 4228309039) (lf 4228309039)) (node (lf 15369543845) (lf 138004682702958) (lf 15369543845) (lf 15369543845)) (node (lf 141304358953151) (lf 140751985213476) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 10920940892388331929636) (lf 1144046259834699888) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 12101532530700077023300) (lf 112158508154944) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 68727060930605) (lf 7231916385199915925512) (lf 68727060930605) (lf 68727060930605)) (node (lf 3359023) (lf 107764488208452) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13221601413) (lf 3162479) (lf 13221601413) (lf 13221601413)) (node (lf 62126769446953) (lf 810742495222071340) (lf 62126769446953) (lf 62126769446953)) (node (lf 1761367) (lf 1144031961553010774) (lf 1761367) (lf 1761367)) (node (lf 16577880275) (lf 1044936278150021134) (lf 16577880275) (lf 16577880275))) (node (node (lf 11745222795) (lf 810742501865848876) (lf 11745222795) (lf 11745222795)) (node (lf 135801968320663) (lf 95665833639982) (lf 135801968320663) (lf 135801968320663)) (node (lf 193520556818512) (lf 1130511268676403222) (lf 193520556818512) (lf 193520556818512)) (node (lf 206716307161204) (lf 8560036937906308562980) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 417827) (lf 8322048064) (lf 417827) (lf 417827)) (node (lf 565315) (lf 9372026952319524274228) (lf 565315) (lf 565315)) (node (lf 15638257831) (lf 1130537660177088582) (lf 15638257831) (lf 15638257831)) (node (lf 3187075) (lf 8707655927592038826022) (lf 3187075) (lf 3187075))) (node (node (lf 59926672416805) (lf 918829986595848232) (lf 59926672416805) (lf 59926672416805)) (node (lf 1044953874296242312) (lf 139646433230912) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 1080994218402152620) (lf 972885280778911752) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 3506491) (lf 130856380727406) (lf 3506491) (lf 3506491)))) (node (node (node (lf 9597689991) (lf 3252619) (lf 9597689991) (lf 9597689991)) (node (lf 16308953267) (lf 94564442964012) (lf 16308953267) (lf 16308953267)) (node (lf 9076798002144061472918) (lf 137997836746760) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 136905641320629) (lf 101165002522644) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1450121) (lf 810743593928343587) (lf 1450121) (lf 1450121)) (node (lf 499755) (lf 1144009971320127534) (lf 499755) (lf 499755)) (node (lf 1876131) (lf 1130538757407031332) (lf 1876131) (lf 1876131)) (node (lf 136905641238713) (lf 891813892295540772) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1026919682631049378) (lf 112156629106755) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 112713432342661) (lf 918834385179476022) (lf 112713432342661) (lf 112713432342661)) (node (lf 108807751488355205487820840) (lf 1130533264412213352) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3326217) (lf 9076861025044543668262) (lf 3326217) (lf 3326217))) (node (node (lf 103915728511117) (lf 100062001020968) (lf 103915728511117) (lf 103915728511117)) (node (lf 51132727140365) (lf 963880277863219272) (lf 51132727140365) (lf 51132727140365)) (node (lf 17114734831) (lf 1153052355618258952) (lf 17114734831) (lf 17114734831)) (node (lf 3227975) (lf 8560181070686570725444) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1597573) (lf 3539287) (lf 127557845188688) (lf 1597573)) (node (lf 91277957943850287122169870) (lf 112156629106728) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 130855441318030) (lf 9371909871923351961676) (lf 130855441318030) (lf 130855441318030)) (node (lf 62129722499121) (lf 118759604977676) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 9597722763) (lf 3473791) (lf 9597722763) (lf 9597722763)) (node (lf 134702591025301) (lf 963864886579478572) (lf 134702591025301) (lf 134702591025301)) (node (lf 1827019) (lf 1130534357749841932) (lf 1827019) (lf 1827019)) (node (lf 113039213253971786519593014) (lf 8560081966206000955414) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 712727) (lf 1080971125033140276) (lf 712727) (lf 712727)) (node (lf 8389140541) (lf 1080962874132135988) (lf 8389140541) (lf 8389140541)) (node (lf 7852564549) (lf 1062946277337956400) (lf 7852564549) (lf 7852564549)) (node (lf 14020088513050675216444) (lf 1153030367264423972) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 8486322024707295297670) (lf 131948912312387) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8486466154191170060422) (lf 1116992771468492854) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040960235) (lf 828752500516749320) (lf 16040960235) (lf 16040960235)) (node (lf 3227941) (lf 1098997068146311216) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1409392645) (lf 3260771) (lf 8781713156148537688168) (lf 1409392645)) (node (lf 8781505959783715618958) (lf 139646433230888) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 102158438002440724053245970) (lf 8322285652) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 141303419314353) (lf 7305649321597894688782) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 11610988677) (lf 117658683621416) (lf 11610988677) (lf 11610988677)) (node (lf 101717107957927) (lf 7896026214343152943150) (lf 101717107957927) (lf 101717107957927)) (node (lf 8523620447) (lf 1130494775867523092) (lf 8523620447) (lf 8523620447)) (node (lf 140204310323383) (lf 1071975468637208598) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1548437) (lf 117658683621440) (lf 1548437) (lf 1548437)) (node (lf 8523341871) (lf 1080962874132299828) (lf 8523341871) (lf 8523341871)) (node (lf 7986815079) (lf 138001863278660) (lf 7986815079) (lf 7986815079)) (node (lf 9445881521099734106302) (lf 9076843009546522525732) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 3154485291) (lf 139651063988348) (lf 3154485291) (lf 3154485291)) (node (lf 110514274869385) (lf 131948912214080) (lf 110514274869385) (lf 110514274869385)) (node (lf 68726792233005) (lf 8707655911099364409352) (lf 68726792233005) (lf 68726792233005)) (node (lf 3195187) (lf 1098986073566904388) (lf 3195187) (lf 3195187)))) (node (node (node (lf 7231862348606289805445) (lf 3285391) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 132503030849709) (lf 810742499248603180) (lf 132503030849709) (lf 132503030849709)) (node (lf 12618104422856248672278) (lf 136347764326496) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 68727329415253) (lf 140747018469390) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1433743) (lf 918841537910636588) (lf 1433743) (lf 1433743)) (node (lf 9076626847213796245654) (lf 900815589428756526) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 942181) (lf 140754333909014) (lf 942181) (lf 942181)) (node (lf 136905775554793) (lf 828759099465662500) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1466531) (lf 918844280247222307) (lf 1466531) (lf 1466531)) (node (lf 1614019) (lf 100061195796534) (lf 1614019) (lf 1614019)) (node (lf 16577781959) (lf 138004279394384) (lf 16577781959) (lf 16577781959)) (node (lf 3293443) (lf 118759605190694) (lf 3293443) (lf 3293443))) (node (node (lf 90673421238059478307651620) (lf 95665833492520) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 15772262603) (lf 1144050653250650176) (lf 15772262603) (lf 15772262603)) (node (lf 1080994217999302828) (lf 972886380290555912) (lf 1080994217999302828) (lf 1080994217999302828)) (node (lf 3440961) (lf 1071984267011932264) (lf 3440961) (lf 3440961)))) (node (node (node (lf 10134610055) (lf 3424633) (lf 10134610055) (lf 10134610055)) (node (lf 29140480991253) (lf 7527172396562072010796) (lf 29140480991253) (lf 29140480991253)) (node (lf 16644776150) (lf 1130534357481406472) (lf 16644776150) (lf 16644776150)) (node (lf 136355885498548) (lf 9076861015148939018260) (lf 136355885498548) (lf 136355885498548))) (node (node (lf 5570224147) (lf 878301994572759086) (lf 5570224147) (lf 5570224147)) (node (lf 417835) (lf 9371909855430677545006) (lf 417835) (lf 417835)) (node (lf 1892515) (lf 1130511269750145062) (lf 1892515) (lf 1892515)) (node (lf 141303956054201) (lf 1062950678135930916) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1368103) (lf 112163273277516) (lf 1368103) (lf 1368103)) (node (lf 8412634141899923931268) (lf 9150503894947532996662) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 108807751488355205353373736) (lf 140754334580840) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3162383) (lf 891813893100847152) (lf 3162383) (lf 3162383))) (node (node (lf 130304812884133) (lf 5637668904) (lf 130304812884133) (lf 130304812884133)) (node (lf 100344827939109294114947140) (lf 1117002666804510792) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 140203773485231) (lf 972859992279531532) (lf 140203773485231) (lf 140203773485231)) (node (lf 3457353) (lf 140750642348100) (lf 3457353) (lf 3457353)))))) (node (node (node (node (node (lf 90117) (lf 3211601) (lf 140751985475652) (lf 90117)) (node (lf 8707709976289488486540) (lf 139646432968744) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130305886822541) (lf 1117002667073142856) (lf 130305886822541) (lf 130305886822541)) (node (lf 17114718383) (lf 7231862344203410636812) (lf 17114718383) (lf 17114718383))) (node (node (lf 13356032135) (lf 3375485) (lf 13356032135) (lf 13356032135)) (node (lf 11363716799950764785684) (lf 918828887621337132) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 761939) (lf 1130484879725854732) (lf 761939) (lf 761939)) (node (lf 69827109511283) (lf 7231862349700968775702) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 14161207443) (lf 918829992434565166) (lf 14161207443) (lf 14161207443)) (node (lf 2056381) (lf 1080959576402952238) (lf 2056381) (lf 2056381)) (node (lf 1990819) (lf 1130533259983028262) (lf 1990819) (lf 1990819)) (node (lf 9445854497302006923448) (lf 972885282657959972) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 88859811084653856798556166) (lf 131954482479188) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12027664485213765386246) (lf 1080963973643927606) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 132506789388489) (lf 140754334613612) (lf 132506789388489) (lf 132506789388489)) (node (lf 3408153) (lf 1071957878195994672) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1204363) (lf 3318163) (lf 140753058463824) (lf 1204363)) (node (lf 131403519221927) (lf 117653516222504) (lf 131403519221927) (lf 131403519221927)) (node (lf 62127843418185) (lf 9150666036628746534988) (lf 62127843418185) (lf 62127843418185)) (node (lf 13577312605488242360368) (lf 140746884251660) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 42334217674757) (lf 95668450738216) (lf 42334217674757) (lf 42334217674757)) (node (lf 9002857885867424759956) (lf 1144008871808598060) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1126021967398977738) (lf 1130494775464869902) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 136905775538359) (lf 118759605059606) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 100065692762246) (lf 963877534855512118) (lf 100065692762246) (lf 100065692762246)) (node (lf 1548469) (lf 8855337974269622157364) (lf 1548469) (lf 1548469)) (node (lf 15638241477) (lf 140754334122032) (lf 15638241477) (lf 15638241477)) (node (lf 69826975227967) (lf 1098968476817162276) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 57727649128487) (lf 8322285635) (lf 57727649128487) (lf 57727649128487)) (node (lf 57729796874311) (lf 1080973869248479296) (lf 57729796874311) (lf 57729796874311)) (node (lf 9224444023324234301610) (lf 6494001586253917896712) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3260711) (lf 8781713125362212110384) (lf 3260711) (lf 3260711)))) (node (node (node (lf 4630814725) (lf 3228009) (lf 1153055660864077932) (lf 4630814725)) (node (lf 62125695688749) (lf 139646433460264) (lf 62125695688749) (lf 62125695688749)) (node (lf 64327135158341) (lf 1080981565830070358) (lf 64327135158341) (lf 64327135158341)) (node (lf 1153054011731804336) (lf 8781388847497343172622) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 11610988677) (lf 131954482479144) (lf 11610988677) (lf 11610988677)) (node (lf 135802505339063) (lf 900815587818078254) (lf 135802505339063) (lf 135802505339063)) (node (lf 1827031) (lf 138003206012948) (lf 1827031) (lf 1827031)) (node (lf 9372063017957968232630) (lf 1153051257046138902) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 157234323701774) (lf 13087014976) (lf 157234323701774) (lf 157234323701774)) (node (lf 139650796011694) (lf 8855401024664405458996) (lf 139650796011694) (lf 139650796011694)) (node (lf 7449927719) (lf 1130537660042870852) (lf 7449927719) (lf 7449927719)) (node (lf 141304291852528) (lf 1153055656032239652) (lf 141304291852528) (lf 141304291852528))) (node (node (lf 15772000427) (lf 94564442800168) (lf 15772000427) (lf 15772000427)) (node (lf 119310502109321) (lf 1080981565829988416) (lf 119310502109321) (lf 119310502109321)) (node (lf 132507057873069) (lf 118759604944904) (lf 132507057873069) (lf 132507057873069)) (node (lf 3359031) (lf 14497022032) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4764803079) (lf 3457393) (lf 4764803079) (lf 4764803079)) (node (lf 3691421747) (lf 819749696624312364) (lf 3691421747) (lf 3691421747)) (node (lf 119311441649815) (lf 1130481580922486792) (lf 119311441649815) (lf 119311441649815)) (node (lf 68727329300565) (lf 828752501322055700) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 11879440525) (lf 107213927219244) (lf 11879440525) (lf 11879440525)) (node (lf 136351858475188) (lf 918829987938271278) (lf 136351858475188) (lf 136351858475188)) (node (lf 876579) (lf 1130512369127571492) (lf 876579) (lf 876579)) (node (lf 136905775456473) (lf 8560081973902582349860) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 88255274414891845003001860) (lf 109957605818435) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 46734412161093) (lf 100063880151094) (lf 46734412161093) (lf 46734412161093)) (node (lf 62129454243913) (lf 17181925456) (lf 62129454243913) (lf 62129454243913)) (node (lf 3482023) (lf 972885282792177702) (lf 3482023) (lf 3482023))) (node (node (lf 97318390292621) (lf 98962489376808) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535388921925) (lf 8855355999663247949896) (lf 44535388921925) (lf 44535388921925)) (node (lf 13503521126143666995246) (lf 1044953869933412360) (lf 13503521126143666995246) (lf 13503521126143666995246)) (node (lf 3178821) (lf 140753327554668) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 548871) (lf 3375445) (lf 1153052359644790852) (lf 548871)) (node (lf 26941189316623) (lf 109957605818408) (lf 26941189316623) (lf 26941189316623)) (node (lf 1062970472097464460) (lf 112156629172300) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 62129856946257) (lf 8560027917512914272268) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 2751537157) (lf 3473789) (lf 2751537157) (lf 2751537157)) (node (lf 99517816152213) (lf 918828890305691692) (lf 99517816152213) (lf 99517816152213)) (node (lf 680011) (lf 138001058463756) (lf 680011) (lf 680011)) (node (lf 69827109511255) (lf 8560027923010472411158) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 12147925139) (lf 95665833664558) (lf 12147925139) (lf 12147925139)) (node (lf 1466539) (lf 819754094670823476) (lf 1466539) (lf 1466539)) (node (lf 7315726437) (lf 140754334040102) (lf 7315726437) (lf 7315726437)) (node (lf 1040507) (lf 1153029267752779812) (lf 1040507) (lf 1040507))) (node (node (lf 127005875364007) (lf 117654187327555) (lf 127005875364007) (lf 127005875364007)) (node (lf 14430052551) (lf 963870384137617462) (lf 14430052551) (lf 14430052551)) (node (lf 1117024664621465828) (lf 140754334679156) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3408159) (lf 1153030368069730352) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1597587) (lf 3473761) (lf 140753461166160) (lf 1597587)) (node (lf 131403384971407) (lf 117654187327528) (lf 131403384971407) (lf 131403384971407)) (node (lf 1513262256791060552) (lf 1144026463994871884) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 132507192107185) (lf 1153052355886694412) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1207006484530044938) (lf 109962102112296) (lf 1207006484530044938) (lf 1207006484530044938)) (node (lf 1499191) (lf 810743594733699118) (lf 1499191) (lf 1499191)) (node (lf 8389402717) (lf 1130512367651176462) (lf 8389402717) (lf 8389402717)) (node (lf 136905775440087) (lf 1098979474215436310) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 117659959222406) (lf 1080971125167358006) (lf 117659959222406) (lf 117659959222406)) (node (lf 4362592303) (lf 918833286473154612) (lf 4362592303) (lf 4362592303)) (node (lf 15906676901) (lf 16846094520) (lf 15906676901) (lf 15906676901)) (node (lf 14093884496544365527102) (lf 1071975469576732708) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 57727112224777) (lf 1117024662070427760) (lf 57727112224777) (lf 57727112224777)) (node (lf 44535120437257) (lf 963882476215304256) (lf 44535120437257) (lf 44535120437257)) (node (lf 68726792478797) (lf 8560036922513145774088) (lf 68726792478797) (lf 68726792478797)) (node (lf 3375405) (lf 1153055656837546032) (lf 3375405) (lf 3375405)))) (node (node (node (lf 13221568645) (lf 3195245) (lf 13221568645) (lf 13221568645)) (node (lf 35737416605737) (lf 783720899605282860) (lf 35737416605737) (lf 35737416605737)) (node (lf 12544308438262509879316) (lf 1080981566635507798) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 7986896947) (lf 747675608838094862) (lf 7986896947) (lf 7986896947))) (node (node (lf 3154239499) (lf 139648916504616) (lf 3154239499) (lf 3154239499)) (node (lf 100617327796375) (lf 95663954591790) (lf 100617327796375) (lf 100617327796375)) (node (lf 1585320401457348688) (lf 140754333892628) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 2039929) (lf 7305658340891777351716) (lf 2039929) (lf 2039929))) (node (node (lf 303139) (lf 136347495456832) (lf 303139) (lf 303139)) (node (lf 1441187619047702576) (lf 98964368785460) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 16040927463) (lf 1130531063107223622) (lf 16040927463) (lf 16040927463)) (node (lf 141304291852528) (lf 792724799251415078) (lf 141304291852528) (lf 141304291852528))) (node (node (lf 1417261) (lf 819750793317302312) (lf 1417261) (lf 1417261)) (node (lf 972888033719779464) (lf 131948912312384) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 132507057627309) (lf 140749837500424) (lf 132507057627309) (lf 132507057627309)) (node (lf 3359035) (lf 134152767570000) (lf 3359035) (lf 3359035)))) (node (node (node (lf 2617434119) (lf 3309941) (lf 2617434119) (lf 2617434119)) (node (lf 12148170899) (lf 900814488306450476) (lf 12148170899) (lf 12148170899)) (node (lf 8191327264458147414166) (lf 138001058430984) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 112434676557187077582258228) (lf 972867689397911572) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 1155209) (lf 94568939749420) (lf 1155209) (lf 1155209)) (node (lf 16644513972) (lf 963865983540953134) (lf 16644513972) (lf 16644513972)) (node (lf 1925349) (lf 1130533259848810532) (lf 1925349) (lf 1925349)) (node (lf 141303956283609) (lf 9076590807967389319204) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 125905692565637) (lf 112163272949836) (lf 125905692565637) (lf 125905692565637)) (node (lf 97926681115941660810297348) (lf 8855337975369133785142) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 62129453998121) (lf 138005085618292) (lf 62129453998121) (lf 62129453998121)) (node (lf 3211529) (lf 1062968270456193062) (lf 3211529) (lf 3211529))) (node (node (lf 103915728511141) (lf 900819985864507432) (lf 103915728511141) (lf 103915728511141)) (node (lf 59928820162629) (lf 109957605916744) (lf 59928820162629) (lf 59928820162629)) (node (lf 140203907735783) (lf 1153049057083326472) (lf 140203907735783) (lf 140203907735783)) (node (lf 3293509) (lf 140753998643318) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1138821) (lf 3539285) (lf 1044953874094161990) (lf 1138821)) (node (lf 61026049777679) (lf 1144024264971190312) (lf 61026049777679) (lf 61026049777679)) (node (lf 16040648847) (lf 1144026463994544204) (lf 16040648847) (lf 16040648847)) (node (lf 62129856716849) (lf 1153018271025725452) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 13490004101) (lf 3383707) (lf 13490004101) (lf 13490004101)) (node (lf 134702859493557) (lf 94566322176044) (lf 134702859493557) (lf 134702859493557)) (node (lf 1810635) (lf 138003205947404) (lf 1810635) (lf 1810635)) (node (lf 65428660084791) (lf 828753600967917590) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 188435) (lf 107214463828020) (lf 188435) (lf 188435)) (node (lf 1548349) (lf 98961684168756) (lf 1548349) (lf 1548349)) (node (lf 7852630117) (lf 138000521101360) (lf 7852630117) (lf 7852630117)) (node (lf 68727329366077) (lf 8781541981979301953572) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1035927981531652258) (lf 1144031964036055126) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 118210990497927) (lf 1144014369366736950) (lf 118210990497927) (lf 118210990497927)) (node (lf 1117024664621449416) (lf 1152999579059339272) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3522847) (lf 1071953475720052784) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1409359877) (lf 3162467) (lf 140753059381352) (lf 1409359877)) (node (lf 8781505959783715651750) (lf 131948912312360) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12396716473473078755400) (lf 1144031961552699476) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 141303419347177) (lf 6493992582353198022670) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 13758472331) (lf 112161125400616) (lf 13758472331) (lf 13758472331)) (node (lf 11437512784544503578646) (lf 819750793988456494) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1810637) (lf 1130533258372415502) (lf 1810637) (lf 1810637)) (node (lf 140204310421687) (lf 118757322784790) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 18790662152) (lf 5637693504) (lf 18790662152) (lf 18790662152)) (node (lf 516151) (lf 9371864822732938641460) (lf 516151) (lf 516151)) (node (lf 9003074085041038983332) (lf 138005085356148) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 141304358887615) (lf 8707908128071660404772) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 10920940892388331929608) (lf 136347764326467) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 12101424440460528091144) (lf 1144026463994478656) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 62129722466349) (lf 792708306576998408) (lf 62129722466349) (lf 62129722466349)) (node (lf 3457327) (lf 118760410644548) (lf 3457327) (lf 3457327)))) (node (node (node (lf 11074183301) (lf 3211631) (lf 11074183301) (lf 11074183301)) (node (lf 11216124826914795126824) (lf 7527082324569524437036) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 65426781003799) (lf 1117024657037197408) (lf 65426781003799) (lf 65426781003799)) (node (lf 9224480056519836713138) (lf 140749837549582) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1171595) (lf 819749701120606252) (lf 1171595) (lf 1171595)) (node (lf 7010591510958326464662) (lf 1144009971319963694) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 193520556802128) (lf 1130512368188047382) (lf 193520556802128) (lf 193520556802128)) (node (lf 206716307161192) (lf 8707610890496253411364) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1351843) (lf 13087244352) (lf 1351843) (lf 1351843)) (node (lf 581699) (lf 1144013269855338548) (lf 581699) (lf 581699)) (node (lf 16577847527) (lf 1130538759688732742) (lf 16577847527) (lf 16577847527)) (node (lf 3195139) (lf 8781442903887011250214) (lf 3195139) (lf 3195139))) (node (node (lf 59926672416781) (lf 963865983540641832) (lf 59926672416781) (lf 59926672416781)) (node (lf 1663051) (lf 131949717749824) (lf 1663051) (lf 1663051)) (node (lf 8855504637150434525356) (lf 8560172030501967134728) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3350935) (lf 134154915610740) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10134560903) (lf 3277175) (lf 10134560903) (lf 10134560903)) (node (lf 16308920467) (lf 1080958476085624876) (lf 16308920467) (lf 16308920467)) (node (lf 9076798001593970114710) (lf 138003205914632) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905641205941) (lf 118759605043220) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 96766553849992) (lf 878300895061114926) (lf 96766553849992) (lf 96766553849992)) (node (lf 1007677) (lf 963865984212058158) (lf 1007677) (lf 1007677)) (node (lf 1925351) (lf 140754334023716) (lf 1925351) (lf 1925351)) (node (lf 136905641107641) (lf 101166076264484) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1026915284114751620) (lf 112163273048140) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 125907571875973) (lf 7896125297933001785398) (lf 125907571875973) (lf 125907571875973)) (node (lf 108807456308923179341512744) (lf 1130534363923857512) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3178765) (lf 1153051258119880742) (lf 3178765) (lf 3178765))) (node (node (lf 130304812916909) (lf 1080963973643681832) (lf 130304812916909) (lf 130304812916909)) (node (lf 59928820162573) (lf 8855401035659521736776) (lf 59928820162573) (lf 59928820162573)) (node (lf 140203907735727) (lf 6051171644292049518604) (lf 140203907735727) (lf 140203907735727)) (node (lf 3260743) (lf 118760409792580) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1138823) (lf 3359067) (lf 129756868477008) (lf 1138823)) (node (lf 97318524510375) (lf 1080976068271767592) (lf 97318524510375) (lf 97318524510375)) (node (lf 130856783528078) (lf 1080976068271931468) (lf 130856783528078) (lf 130856783528078)) (node (lf 62129454063665) (lf 1062950676525318156) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 11476787339) (lf 3506559) (lf 11476787339) (lf 11476787339)) (node (lf 103915996881045) (lf 9371909854331165917228) (lf 103915996881045) (lf 103915996881045)) (node (lf 2056415) (lf 1130537656284774412) (lf 2056415) (lf 2056415)) (node (lf 113038991888536552793096246) (lf 8707655918795945803798) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 5838921751) (lf 100059853537315) (lf 5838921751) (lf 5838921751)) (node (lf 4094074925) (lf 1116991671687970868) (lf 4094074925) (lf 4094074925)) (node (lf 7852564517) (lf 1130533260654116912) (lf 7852564517) (lf 7852564517)) (node (lf 14020088513050138345532) (lf 118758262308900) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 26940786663461) (lf 131954482479200) (lf 26940786663461) (lf 26940786663461)) (node (lf 1646665) (lf 1144014369366966326) (lf 1646665) (lf 1646665)) (node (lf 15906726091) (lf 738665111048454152) (lf 15906726091) (lf 15906726091)) (node (lf 3309861) (lf 140751985311792) (lf 3309861) (lf 3309861)))) (node (node (node (lf 2483134469) (lf 3309923) (lf 9076861061328427384936) (lf 2483134469)) (node (lf 8781505959233624260750) (lf 1117024657037197352) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16309215443) (lf 139646433230932) (lf 16309215443) (lf 16309215443)) (node (lf 1153054011731837160) (lf 738668409583337486) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 13758472325) (lf 10939531304) (lf 13758472325) (lf 13758472325)) (node (lf 101717107957911) (lf 819750796135940142) (lf 101717107957911) (lf 101717107957911)) (node (lf 794719) (lf 138001058529300) (lf 794719) (lf 794719)) (node (lf 140204310192311) (lf 1098997066401480726) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1810581) (lf 117660831105088) (lf 1810581) (lf 1810581)) (node (lf 1040447) (lf 1116991671688134708) (lf 1040447) (lf 1040447)) (node (lf 7047274567) (lf 138003206406212) (lf 7047274567) (lf 7047274567)) (node (lf 9445881521099733975230) (lf 1153049058962374692) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 3020251147) (lf 783720896249823272) (lf 3020251147) (lf 3020251147)) (node (lf 128107668906183) (lf 136347495596096) (lf 128107668906183) (lf 128107668906183)) (node (lf 110016824881924623630630988) (lf 1153018270757289992) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3326259) (lf 140750643200068) (lf 3326259) (lf 3326259)))) (node (node (node (lf 1105927) (lf 3309935) (lf 1105927) (lf 1105927)) (node (lf 16174686383) (lf 9371756731943835041836) (lf 16174686383) (lf 16174686383)) (node (lf 12618104422856248573974) (lf 1144050653250650208) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 68727329415221) (lf 140751985033230) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 11745222795) (lf 107213927120940) (lf 11745222795) (lf 11745222795)) (node (lf 9076653869361651826838) (lf 8855337970971087274030) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 827459) (lf 1130494776941264932) (lf 827459) (lf 827459)) (node (lf 136905775554745) (lf 7231916400593078714404) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1351717) (lf 918844286085726280) (lf 1351717) (lf 1351717)) (node (lf 1630403) (lf 963870381587300406) (lf 1630403) (lf 1630403)) (node (lf 16577781927) (lf 138004547862608) (lf 16577781927) (lf 16577781927)) (node (lf 3318163) (lf 1044936279760633894) (lf 3318163) (lf 3318163))) (node (node (lf 90673421184014633310388236) (lf 1144009971319816232) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 13758980235) (lf 139646433460288) (lf 13758980235) (lf 13758980235)) (node (lf 1957999) (lf 8560181037701221892104) (lf 1957999) (lf 1957999)) (node (lf 3473729) (lf 1099005864776204392) (lf 3473729) (lf 3473729)))) (node (node (node (lf 11208351879) (lf 3449251) (lf 11208351879) (lf 11208351879)) (node (lf 64324987412517) (lf 7896107278036934131756) (lf 64324987412517) (lf 64324987412517)) (node (lf 136354006221000) (lf 1130537656016338952) (lf 136354006221000) (lf 136354006221000)) (node (lf 1117027414004498612) (lf 1153051256911921172) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 10134659219) (lf 95661806960675) (lf 10134659219) (lf 10134659219)) (node (lf 11585104751533025017898) (lf 1080959575597514798) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 1990891) (lf 1130512369261789222) (lf 1990891) (lf 1990891)) (node (lf 136904835801273) (lf 1098979475154960420) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 30239724216359) (lf 1144026466477916236) (lf 30239724216359) (lf 30239724216359)) (node (lf 1026930679425286276) (lf 918834387863830582) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 136905372803303) (lf 1130534364192292972) (lf 136905372803303) (lf 136905372803303)) (node (lf 3211535) (lf 101166881570864) (lf 3211535) (lf 3211535))) (node (node (lf 130303739076749) (lf 117653516058664) (lf 130303739076749) (lf 130303739076749)) (node (lf 100344827885064449117683724) (lf 109959485063240) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16040943791) (lf 1153003977374351372) (lf 16040943791) (lf 16040943791)) (node (lf 3391821) (lf 1044953873959944260) (lf 3391821) (lf 3391821)))))) (node (node (node (node (node (lf 286725) (lf 3244369) (lf 1153049061109858372) (lf 286725)) (node (lf 8707709974640019669132) (lf 918844280247222312) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1062970472097464516) (lf 9372062992111659581512) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 9372026984762366017710) (lf 7305649320498383061004) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 7305658333200028598407) (lf 3391869) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11363716799950764670996) (lf 918828888426643500) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 761931) (lf 1130493675819008012) (lf 761931) (lf 761931)) (node (lf 66528440377431) (lf 7305649325995941199894) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 945853788350218387) (lf 918841538044854318) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 1564851) (lf 1144009971320455214) (lf 1564851) (lf 1564851)) (node (lf 1597603) (lf 1130534359494672422) (lf 1597603) (lf 1597603)) (node (lf 9445854496202495295672) (lf 8560172045895129923620) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 88859811120682653817520134) (lf 8322187331) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12027736542807803314182) (lf 100063880314934) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 136904835899593) (lf 1130537662861443182) (lf 136904835899593) (lf 136904835899593)) (node (lf 3424537) (lf 140749837828144) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1335435) (lf 3375457) (lf 1071986461069115472) (lf 1335435)) (node (lf 131404458762415) (lf 6443139112) (lf 131404458762415) (lf 131404458762415)) (node (lf 62128917192781) (lf 1080976069077368908) (lf 62128917192781) (lf 62128917192781)) (node (lf 13577312604388730732592) (lf 1062968268711362572) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1206988890263601156) (lf 100066497314856) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 9002839869819446395028) (lf 9150666019036560490540) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1810525) (lf 1130500273023090702) (lf 1810525) (lf 1810525)) (node (lf 140204444672231) (lf 1044936278686892054) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 117657878806662) (lf 100066497658934) (lf 117657878806662) (lf 117657878806662)) (node (lf 1548461) (lf 9371846808334429126708) (lf 1548461) (lf 1548461)) (node (lf 15638241445) (lf 138001864130628) (lf 15638241445) (lf 15638241445)) (node (lf 14093884496544902529118) (lf 1107975676206120996) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 57727112241161) (lf 13087244384) (lf 57727112241161) (lf 57727112241161)) (node (lf 44535120453641) (lf 109959484866624) (lf 44535120453641) (lf 44535120453641)) (node (lf 1941613) (lf 828753600028393480) (lf 1941613) (lf 1941613)) (node (lf 3309863) (lf 9076861030542101807152) (lf 3309863) (lf 3309863)))) (node (node (node (lf 9463472261) (lf 3260777) (lf 1153056760375722092) (lf 9463472261)) (node (lf 35737416622121) (lf 6715398563727063498796) (lf 35737416622121) (lf 35737416622121)) (node (lf 64327135043605) (lf 1117010363385905238) (lf 64327135043605) (lf 64327135043605)) (node (lf 1153054011597586608) (lf 9002749776382260445198) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 13758472325) (lf 136352529055784) (lf 13758472325) (lf 13758472325)) (node (lf 101717107859607) (lf 918829986595995694) (lf 101717107859607) (lf 101717107859607)) (node (lf 17114587351) (lf 1130531059751780372) (lf 17114587351) (lf 17114587351)) (node (lf 9150697582724241866934) (lf 6494001601647080685604) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 157236471185422) (lf 131952334995520) (lf 157236471185422) (lf 157236471185422)) (node (lf 1441187619047702576) (lf 963869284625989684) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7986798663) (lf 1130538759554515012) (lf 7986798663) (lf 7986798663)) (node (lf 141304291852528) (lf 1153056755543883812) (lf 141304291852528) (lf 141304291852528))) (node (node (lf 11745452171) (lf 1080958476085461032) (lf 11745452171) (lf 11745452171)) (node (lf 128106595131529) (lf 1117010363385823296) (lf 128106595131529) (lf 128106595131529)) (node (lf 130307900154029) (lf 1044936277747367944) (lf 130307900154029) (lf 130307900154029)) (node (lf 3408183) (lf 127555697705040) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1543626759) (lf 3482023) (lf 1543626759) (lf 1543626759)) (node (lf 7717953587) (lf 8855256905078282829868) (lf 7717953587) (lf 7717953587)) (node (lf 135804250415255) (lf 1130493675550572552) (lf 135804250415255) (lf 135804250415255)) (node (lf 68727329300533) (lf 7231862348601457147924) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 1171593) (lf 1080958479508570156) (lf 1171593) (lf 1171593)) (node (lf 136351858475188) (lf 8855355985369596788782) (lf 136351858475188) (lf 136351858475188)) (node (lf 942115) (lf 137999715794980) (lf 942115) (lf 942115)) (node (lf 136905775456441) (lf 8707655926492527198244) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 88255274414894044026257412) (lf 109964249792584) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 97926681115943860034904130) (lf 1144014369366474806) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 57731139051561) (lf 138004280311912) (lf 57731139051561) (lf 57731139051561)) (node (lf 3547567) (lf 1071947978161913894) (lf 3547567) (lf 3547567))) (node (node (lf 130304007577771) (lf 1080962874132037672) (lf 130304007577771) (lf 130304007577771)) (node (lf 44535388921869) (lf 9150503904843137646664) (lf 44535388921869) (lf 44535388921869)) (node (lf 140203907735787) (lf 1062968268442927112) (lf 140203907735787) (lf 140203907735787)) (node (lf 3195205) (lf 1099009163311087726) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 286731) (lf 3391829) (lf 118760544010310) (lf 286731)) (node (lf 61026184060967) (lf 1080973869248479272) (lf 61026184060967) (lf 61026184060967)) (node (lf 8707854107422429315212) (lf 1080976068271833164) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129856946225) (lf 1153011673955860492) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 4899282953) (lf 3506557) (lf 4899282953) (lf 4899282953)) (node (lf 134702322573477) (lf 9371864818334892130348) (lf 134702322573477) (lf 134702322573477)) (node (lf 12765696389844770111562) (lf 1130511268005314572) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 69827109511223) (lf 8781388851895389683734) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 12147925125) (lf 1144021519413788718) (lf 12147925125) (lf 12147925125)) (node (lf 2056371) (lf 819754096549871668) (lf 2056371) (lf 2056371)) (node (lf 7852597349) (lf 138001058758704) (lf 7852597349) (lf 7852597349)) (node (lf 2089211) (lf 891802891542118436) (lf 2089211) (lf 2089211))) (node (node (lf 127005338427527) (lf 117660831187030) (lf 127005338427527) (lf 127005338427527)) (node (lf 15503794375) (lf 9371909859828724056118) (lf 15503794375) (lf 15503794375)) (node (lf 1080992019110461640) (lf 140754334695542) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3440927) (lf 118759067615280) (lf 3440927) (lf 3440927)))) (node (node (node (lf 7158066364012550996100) (lf 3490145) (lf 140753863868496) (lf 7158066364012550996100)) (node (lf 131404458746023) (lf 1080981565829988392) (lf 131404458746023) (lf 131404458746023)) (node (lf 1513271052884082760) (lf 117654187327572) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 141303419363561) (lf 6051198666989325418510) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1207006484530044932) (lf 109955995164712) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 30239992635415) (lf 7527082325669036064814) (lf 30239992635415) (lf 30239992635415)) (node (lf 6241820749) (lf 137998239399950) (lf 6241820749) (lf 6241820749)) (node (lf 136905775440055) (lf 140749837615126) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 1543675913) (lf 107214598537270) (lf 1543675913) (lf 1543675913)) (node (lf 532543) (lf 8855355988668131672116) (lf 532543) (lf 532543)) (node (lf 16443547845) (lf 138004280049768) (lf 16443547845) (lf 16443547845)) (node (lf 115457101795695841518534718) (lf 1098997067341004836) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 57727649128457) (lf 131949717749827) (lf 57727649128457) (lf 57727649128457)) (node (lf 57729259970569) (lf 112156629106752) (lf 57729259970569) (lf 57729259970569)) (node (lf 68726792478765) (lf 1153012773199069192) (lf 68726792478765) (lf 68726792478765)) (node (lf 3391789) (lf 1153056756349190192) (lf 3391789) (lf 3391789)))) (node (node (node (lf 10000375941) (lf 3244397) (lf 10000375941) (lf 10000375941)) (node (lf 62125695672361) (lf 783720901484331052) (lf 62125695672361) (lf 62125695672361)) (node (lf 12544308434414017740820) (lf 9372026971011221946454) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16577896691) (lf 828759097989267470) (lf 16577896691) (lf 16577896691))) (node (node (lf 3154239495) (lf 139651063988264) (lf 3154239495) (lf 3154239495)) (node (lf 135801968418983) (lf 1080959575597252654) (lf 135801968418983) (lf 135801968418983)) (node (lf 193520556818524) (lf 1130494776001740822) (lf 193520556818524) (lf 193520556818524)) (node (lf 66528440393833) (lf 747687703466000420) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 319523) (lf 136352529055808) (lf 319523) (lf 319523)) (node (lf 175926223028272) (lf 1144013269855109172) (lf 175926223028272) (lf 175926223028272)) (node (lf 16577798375) (lf 1130533262130511942) (lf 16577798375) (lf 16577798375)) (node (lf 17249009904) (lf 972874287675736102) (lf 17249009904) (lf 17249009904))) (node (node (lf 24741897609229) (lf 95661806960680) (lf 24741897609229) (lf 24741897609229)) (node (lf 1044945627757707400) (lf 136347495694400) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 130307497500845) (lf 7305793433487435923464) (lf 130307497500845) (lf 130307497500845)) (node (lf 3391803) (lf 17181376592) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4764917767) (lf 3162487) (lf 4764917767) (lf 4764917767)) (node (lf 16308936883) (lf 918828887084367916) (lf 16308936883) (lf 16308936883)) (node (lf 9076798002144061571222) (lf 1130511267736879112) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 112434528969722038816768052) (lf 972874286467776532) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 11879424137) (lf 107213927448620) (lf 11879424137) (lf 11879424137)) (node (lf 516157) (lf 95663954755630) (lf 516157) (lf 516157)) (node (lf 1990885) (lf 1130534359360454692) (lf 1990885) (lf 1990885)) (node (lf 141303956283577) (lf 1153018272636338212) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 125906229436549) (lf 963882483530252364) (lf 125906229436549) (lf 125906229436549)) (node (lf 97926681115943859833552900) (lf 900819989354315830) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 66527500509225) (lf 138005219836022) (lf 66527500509225) (lf 66527500509225)) (node (lf 3227913) (lf 140751985229862) (lf 3227913) (lf 3227913))) (node (node (lf 97318390243469) (lf 918834384642424872) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535388872717) (lf 1080973869248577608) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175194343) (lf 9076861008551869251592) (lf 16175194343) (lf 16175194343)) (node (lf 3162439) (lf 891820483728162884) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1204357) (lf 3359063) (lf 1062968272603676742) (lf 1204357)) (node (lf 91276186993368266130636814) (lf 112155823800360) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 130856783528134) (lf 963882476886474828) (lf 130856783528134) (lf 130856783528134)) (node (lf 62129722695761) (lf 882806691430170636) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 109960357789828) (lf 3408255) (lf 109960357789828) (lf 109960357789828)) (node (lf 101716973625493) (lf 963864884700430380) (lf 101716973625493) (lf 101716973625493)) (node (lf 2056413) (lf 1130531059214909452) (lf 2056413) (lf 2056413)) (node (lf 69826975031351) (lf 828759098526138390) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 188423) (lf 98962489499700) (lf 188423) (lf 188423)) (node (lf 4362575925) (lf 963869282075672628) (lf 4362575925) (lf 4362575925)) (node (lf 7315693637) (lf 138003206242352) (lf 7315693637) (lf 7315693637)) (node (lf 14020088513050675347548) (lf 9002902910864219226148) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1035923583015338118) (lf 1144031966183538774) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 15503909063) (lf 1080963974449463350) (lf 15503909063) (lf 15503909063)) (node (lf 1925227) (lf 972859992011096072) (lf 1925227) (lf 1925227)) (node (lf 3178789) (lf 140749300170800) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2483101701) (lf 3195235) (lf 1099008065946943596) (lf 2483101701)) (node (lf 8781442908838841073806) (lf 136347495694376) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1728595) (lf 131948912312404) (lf 1728595) (lf 1728595)) (node (lf 132507057856689) (lf 828752500919402510) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 13758472331) (lf 112163272884264) (lf 13758472331) (lf 13758472331)) (node (lf 11437512780695877238806) (lf 7379517380278345973806) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1826911) (lf 140754333843470) (lf 1826911) (lf 1826911)) (node (lf 135805995245751) (lf 1044953870872936470) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 18790645768) (lf 13086916672) (lf 18790645768) (lf 18790645768)) (node (lf 8523341879) (lf 963869282075836468) (lf 8523341879) (lf 8523341879)) (node (lf 1892455) (lf 17181925560) (lf 1892455) (lf 1892455)) (node (lf 141304358756543) (lf 8781695104366632828964) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 10920940892388331913224) (lf 1144050653250650179) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 119310502125765) (lf 117653516222528) (lf 119310502125765) (lf 119310502125765)) (node (lf 68726792429645) (lf 972874285662470152) (lf 68726792429645) (lf 68726792429645)) (node (lf 3178801) (lf 1044942878038360132) (lf 3178801) (lf 3178801)))) (node (node (node (lf 13221666949) (lf 3244399) (lf 13221666949) (lf 13221666949)) (node (lf 11216124835161333678120) (lf 810742497369554988) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 65426780905495) (lf 131949717749856) (lf 65426780905495) (lf 65426780905495)) (node (lf 2007157) (lf 972885281181564942) (lf 2007157) (lf 2007157))) (node (node (lf 11745222791) (lf 94568939257900) (lf 11745222791) (lf 11745222791)) (node (lf 9076653869361651925158) (lf 7527172397661583638574) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 843877) (lf 137998776270870) (lf 843877) (lf 843877)) (node (lf 206716307144808) (lf 9002758795676143108132) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 1368227) (lf 139648916504640) (lf 1368227) (lf 1368227)) (node (lf 614467) (lf 900819985864589366) (lf 614467) (lf 614467)) (node (lf 16040911047) (lf 140754334302278) (lf 16040911047) (lf 16040911047)) (node (lf 3219847) (lf 1153018272770555942) (lf 3219847) (lf 3219847))) (node (node (lf 59926403915789) (lf 95663954444328) (lf 59926403915789) (lf 59926403915789)) (node (lf 7181279307) (lf 1144046255204073536) (lf 7181279307) (lf 7181279307)) (node (lf 1080994218401956012) (lf 1153029265873731592) (lf 1080994218401956012) (lf 1080994218401956012)) (node (lf 3375425) (lf 17181638840) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11208302727) (lf 3309943) (lf 11208302727) (lf 11208302727)) (node (lf 8929043885775664726162) (lf 94566322012204) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 136903762043081) (lf 1130531058946473992) (lf 136903762043081) (lf 136903762043081)) (node (lf 136355885498596) (lf 1098997066267262996) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 1204243) (lf 819750793317302307) (lf 1204243) (lf 1204243)) (node (lf 516147) (lf 8855401021365870575662) (lf 516147) (lf 516147)) (node (lf 1990887) (lf 1130500274633703462) (lf 1990887) (lf 1990887)) (node (lf 141303956185305) (lf 118759605174308) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1026919682161262724) (lf 1080976073842098252) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1026932878649893058) (lf 918834385984782390) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 108807751456828358694338600) (lf 1130537662458789992) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3195149) (lf 1153052357631524902) (lf 3195149) (lf 3195149))) (node (node (lf 130304007577741) (lf 100063880069160) (lf 130304007577741) (lf 130304007577741)) (node (lf 59929625468997) (lf 9150548940839411433544) (lf 59929625468997) (lf 59929625468997)) (node (lf 16175194287) (lf 6051207673089068548108) (lf 16175194287) (lf 16175194287)) (node (lf 3293511) (lf 1044942872669454404) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1204359) (lf 3391835) (lf 17181638736) (lf 1204359)) (node (lf 97318524510351) (lf 1117004865827602472) (lf 97318524510351) (lf 97318524510351)) (node (lf 130856783495310) (lf 1117004865827766348) (lf 130856783495310) (lf 130856783495310)) (node (lf 13577312605488510992464) (lf 140749837533196) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 13624270987) (lf 3539327) (lf 13624270987) (lf 13624270987)) (node (lf 134702322458773) (lf 1080958476085887020) (lf 134702322458773) (lf 134702322458773)) (node (lf 1728715) (lf 1130538755796418572) (lf 1728715) (lf 1728715)) (node (lf 113039213249465437307715638) (lf 1153018271696814102) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 5838921751) (lf 100066497396790) (lf 5838921751) (lf 5838921751)) (node (lf 8389107765) (lf 98964368523316) (lf 8389107765) (lf 8389107765)) (node (lf 6778560549) (lf 1130534360165761072) (lf 6778560549) (lf 6778560549)) (node (lf 114852565098911132447113276) (lf 1044925280483409956) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 22542605918217) (lf 136347495694403) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535120453701) (lf 918844280247222336) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906726059) (lf 972867688592605192) (lf 15906726059) (lf 15906726059)) (node (lf 3162407) (lf 8707908134668730171440) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4630618117) (lf 3342691) (lf 1153051262549065832) (lf 4630618117)) (node (lf 1450033) (lf 1144046255204073512) (lf 1450033) (lf 1450033)) (node (lf 14430134419) (lf 1117024657037197396) (lf 14430134419) (lf 14430134419)) (node (lf 9445818464107210014896) (lf 972867688995258382) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1417357) (lf 13087014952) (lf 1417357) (lf 1417357)) (node (lf 135802102669491) (lf 8855256906177794457646) (lf 135802102669491) (lf 135802102669491)) (node (lf 8523604055) (lf 1130511268542185492) (lf 8523604055) (lf 8523604055)) (node (lf 135805189939383) (lf 140751985098774) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1548429) (lf 6442975267) (lf 1548429) (lf 1548429)) (node (lf 12819292335) (lf 98964368687156) (lf 12819292335) (lf 12819292335)) (node (lf 7047274535) (lf 1130531062973005892) (lf 7047274535) (lf 7047274535)) (node (lf 9445881521099197104318) (lf 9076861023945032040484) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 7181033515) (lf 810742494416699432) (lf 7181033515) (lf 7181033515)) (node (lf 119310502125705) (lf 8322187328) (lf 119310502125705) (lf 119310502125705)) (node (lf 110016824881924623630630956) (lf 882806691161735176) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3391797) (lf 1044943977549987910) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1006706695) (lf 3342703) (lf 1006706695) (lf 1006706695)) (node (lf 16174686381) (lf 819749694476828716) (lf 16174686381) (lf 16174686381)) (node (lf 119311441748167) (lf 139646433460320) (lf 119311441748167) (lf 119311441748167)) (node (lf 68727597867093) (lf 9076861011850404134926) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 11745222791) (lf 963864889196724268) (lf 11745222791) (lf 11745222791)) (node (lf 9076653868811560468630) (lf 900815591307804718) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 827427) (lf 1130500274499485732) (lf 827427) (lf 827427)) (node (lf 141303956300009) (lf 7305703376888051138596) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 29140078370853) (lf 918844288233209928) (lf 29140078370853) (lf 29140078370853)) (node (lf 1663171) (lf 100062001102902) (lf 1663171) (lf 1663171)) (node (lf 15503777959) (lf 138004682096720) (lf 15503777959) (lf 15503777959)) (node (lf 3326211) (lf 1062950678270148646) (lf 3326211) (lf 3326211))) (node (node (lf 90673421238059478307651596) (lf 900818886352863272) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1925323) (lf 918844280784126024) (lf 1925323) (lf 1925323)) (node (lf 69826572574767) (lf 118756383260680) (lf 69826572574767) (lf 69826572574767)) (node (lf 3506497) (lf 140753059119208) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13355835527) (lf 3539321) (lf 13355835527) (lf 13355835527)) (node (lf 64324987297813) (lf 900814489917128748) (lf 64324987297813) (lf 64324987297813)) (node (lf 136354006221000) (lf 1130538755527983112) (lf 136354006221000) (lf 136354006221000)) (node (lf 134706416615604) (lf 6125057705276382412822) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 12013707411) (lf 95668450885678) (lf 12013707411) (lf 12013707411)) (node (lf 1564861) (lf 1116988373153349678) (lf 1564861) (lf 1564861)) (node (lf 1925315) (lf 137999850012710) (lf 1925315) (lf 1925315)) (node (lf 9445854497302812360888) (lf 140749837729828) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 56628003282983) (lf 1144026468625399884) (lf 56628003282983) (lf 56628003282983)) (node (lf 1026932878448541828) (lf 9371864823832450269238) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 132506789404873) (lf 1130537662727225452) (lf 132506789404873) (lf 132506789404873)) (node (lf 3244303) (lf 118759605272624) (lf 3244303) (lf 3244303))) (node (node (lf 6936768500368374268044) (lf 6442975272) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 100344827939109294114897932) (lf 1144024264971386952) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 17114718439) (lf 6125057699778824273932) (lf 17114718439) (lf 17114718439)) (node (lf 3457357) (lf 1062968272469459012) (lf 3457357) (lf 3457357)))))) (node (node (node (node (node (lf 548869) (lf 3162451) (lf 9076861041537218084932) (lf 548869)) (node (lf 8707709976289488437388) (lf 109956800512040) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 990904631520952460) (lf 1144024264971616328) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1974385) (lf 738667310071709708) (lf 1974385) (lf 1974385))) (node (node (lf 1122313) (lf 3416479) (lf 1122313) (lf 1122313)) (node (lf 101716973740197) (lf 8855355984270085161004) (lf 101716973740197) (lf 101716973740197)) (node (lf 778323) (lf 1130494775330652172) (lf 778323) (lf 778323)) (node (lf 66528440377399) (lf 738672807629848598) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 1220629) (lf 95663954616366) (lf 1220629) (lf 1220629)) (node (lf 1564843) (lf 819754092523339828) (lf 1564843) (lf 1564843)) (node (lf 8929278100447367282850) (lf 1130537658029604902) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2056315) (lf 8781532974780047196196) (lf 2056315) (lf 2056315))) (node (node (lf 88859811120685952352403462) (lf 13087244372) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 98531217821732469624815622) (lf 963870382258569270) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 136905372803273) (lf 1130538762373087342) (lf 136905372803273) (lf 136905372803273)) (node (lf 3490073) (lf 972885283463266352) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1597579) (lf 3408225) (lf 1108015258624950352) (lf 1597579)) (node (lf 131403519221903) (lf 131948912214056) (lf 131403519221903) (lf 131403519221903)) (node (lf 62128917192777) (lf 9372026965513663807564) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507192107241) (lf 140751985016844) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1207006482449645572) (lf 10939269160) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 9002857884217955877012) (lf 1116987273910353964) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6510321749) (lf 138001058480142) (lf 6510321749) (lf 6510321749)) (node (lf 140204444672215) (lf 1062950677196406806) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 117659959222418) (lf 100062001127478) (lf 117659959222418) (lf 117659959222418)) (node (lf 1564735) (lf 918833285667848244) (lf 1564735) (lf 1564735)) (node (lf 16443613413) (lf 138001998348358) (lf 16443613413) (lf 16443613413)) (node (lf 14093884496544902529086) (lf 140748494864420) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 26940786647049) (lf 139646433230915) (lf 26940786647049) (lf 26940786647049)) (node (lf 57729259986953) (lf 1144024264971190336) (lf 57729259986953) (lf 57729259986953)) (node (lf 68727060930667) (lf 7231871349203642138632) (lf 68727060930667) (lf 68727060930667)) (node (lf 3326247) (lf 1153051258790969392) (lf 3326247) (lf 3326247)))) (node (node (node (lf 10000343173) (lf 3309929) (lf 10000343173) (lf 10000343173)) (node (lf 62125695688745) (lf 783720897457799212) (lf 62125695688745) (lf 62125695688745)) (node (lf 12544308438262509879364) (lf 117656066457686) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 7986913395) (lf 9076536752677232869390) (lf 7986913395) (lf 7986913395))) (node (node (lf 13758734477) (lf 10939760680) (lf 13758734477) (lf 13758734477)) (node (lf 135802102669479) (lf 95663149285422) (lf 135802102669479) (lf 135802102669479)) (node (lf 2089183) (lf 1130533258775068692) (lf 2089183) (lf 2089183)) (node (lf 9372063017957162926262) (lf 828753601907441700) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 157236471513110) (lf 131954482479168) (lf 157236471513110) (lf 157236471513110)) (node (lf 1441187619047702576) (lf 1080962874132398132) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7986798631) (lf 140754334285892) (lf 7986798631) (lf 7986798631)) (node (lf 17249059064) (lf 828759099599880230) (lf 17249059064) (lf 17249059064))) (node (node (lf 15772016811) (lf 1144008871808172072) (lf 15772016811) (lf 15772016811)) (node (lf 128107668906121) (lf 117656066375744) (lf 128107668906121) (lf 128107668906121)) (node (lf 132507057823949) (lf 1062950676256882696) (lf 132507057823949) (lf 132507057823949)) (node (lf 3424567) (lf 129754720993360) (lf 3424567) (lf 3424567)))) (node (node (node (lf 2617368583) (lf 3195253) (lf 2617368583) (lf 2617368583)) (node (lf 92487031301390908245950482) (lf 819749698503360556) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 135804116066455) (lf 1130494775062216712) (lf 135804116066455) (lf 135804116066455)) (node (lf 68727329169461) (lf 7305649324896429572116) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 11879440521) (lf 1080971124496269356) (lf 11879440521) (lf 11879440521)) (node (lf 136351858475188) (lf 918829989817319470) (lf 136351858475188) (lf 136351858475188)) (node (lf 106994141370981130044981282) (lf 138003206144036) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 136905775325369) (lf 8781442902787499622436) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 99517413499013) (lf 109964250021960) (lf 99517413499013) (lf 99517413499013)) (node (lf 97926090784102505085681668) (lf 7896107283534492270646) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 66528037642313) (lf 138004548747372) (lf 66528037642313) (lf 66528037642313)) (node (lf 3383707) (lf 140748629082150) (lf 3383707) (lf 3383707))) (node (node (lf 95119232770189) (lf 98964368425000) (lf 95119232770189) (lf 95119232770189)) (node (lf 59928551710789) (lf 918844283468480584) (lf 59928551710789) (lf 59928551710789)) (node (lf 16175194347) (lf 140751984984072) (lf 16175194347) (lf 16175194347)) (node (lf 3227973) (lf 140753461772398) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424597) (lf 1044943972181082182) (lf 77978150488493595035746308)) (node (lf 61026184060943) (lf 1117002666804314152) (lf 61026184060943) (lf 61026184060943)) (node (lf 1062970472097415308) (lf 1117004865827668044) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 62129856913489) (lf 6494001588452941152268) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 9740205152082650513412) (lf 3539325) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 103916265447589) (lf 963864884029325356) (lf 103916265447589) (lf 103916265447589)) (node (lf 1827037) (lf 1130512367516958732) (lf 1827037) (lf 1827037)) (node (lf 66528440148023) (lf 1153011674626949142) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 98966046916740) (lf 98960341893155) (lf 98966046916740) (lf 98966046916740)) (node (lf 2056363) (lf 900818886352961588) (lf 2056363) (lf 2056363)) (node (lf 7047258181) (lf 1130511270421233712) (lf 7047258181) (lf 7047258181)) (node (lf 2056435) (lf 972886382169604132) (lf 2056435) (lf 2056435))) (node (node (lf 127005875298439) (lf 117656066375747) (lf 127005875298439) (lf 127005875298439)) (node (lf 13490512007) (lf 1080963973644025910) (lf 13490512007) (lf 13490512007)) (node (lf 1117020816129425608) (lf 1152998479547695112) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3473695) (lf 1044931877553176624) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1089541) (lf 3514795) (lf 140753998102608) (lf 1089541)) (node (lf 131403384938639) (lf 117656066375720) (lf 131403384938639) (lf 131403384938639)) (node (lf 1513271053890756684) (lf 1080981565829988436) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 132507192074417) (lf 6051207674188580175886) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1155211) (lf 109964249595944) (lf 1155211) (lf 1155211)) (node (lf 65424633159703) (lf 810743596881182766) (lf 65424633159703) (lf 65424633159703)) (node (lf 8389369941) (lf 138003205963790) (lf 8389369941) (lf 8389369941)) (node (lf 136905775308983) (lf 972885281718435862) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 153933104447496) (lf 109962102112320) (lf 153933104447496) (lf 153933104447496)) (node (lf 8523358271) (lf 9150503893848021368884) (lf 8523358271) (lf 8523358271)) (node (lf 16443547813) (lf 138004548485228) (lf 16443547813) (lf 16443547813)) (node (lf 141304358953199) (lf 1108004266595762212) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 10920688686960707141640) (lf 131954482577520) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 57729796874249) (lf 1080976068271767616) (lf 57729796874249) (lf 57729796874249)) (node (lf 68727060930637) (lf 828759097586614280) (lf 68727060930637) (lf 68727060930637)) (node (lf 3457325) (lf 891820490707484740) (lf 3457325) (lf 3457325)))) (node (node (node (lf 11074117765) (lf 3309933) (lf 11074117765) (lf 11074117765)) (node (lf 62126769446957) (lf 9371729710346070769708) (lf 62126769446957) (lf 62126769446957)) (node (lf 12544308438262509764628) (lf 1117010363654537302) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 16443662515) (lf 792711605111881742) (lf 16443662515) (lf 16443662515))) (node (node (lf 1215997189164187654) (lf 783720904101576748) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 135802505322663) (lf 1116988373153087534) (lf 135802505322663) (lf 135802505322663)) (node (lf 1585320401457348688) (lf 1130500273559961622) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 1693419988264583272) (lf 972868789983297572) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 352291) (lf 10939760704) (lf 352291) (lf 352291)) (node (lf 175926223011888) (lf 1080962874937835572) (lf 175926223011888) (lf 175926223011888)) (node (lf 15638257863) (lf 1130534361642156102) (lf 15638257863) (lf 15638257863)) (node (lf 3162371) (lf 8560081975002093977638) (lf 3162371) (lf 3162371))) (node (node (lf 26941055082509) (lf 900815587817930792) (lf 26941055082509) (lf 26941055082509)) (node (lf 1044953874296258696) (lf 8322285632) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 1080994218402152652) (lf 882780299124572168) (lf 1080994218402152652) (lf 1080994218402152652)) (node (lf 3473723) (lf 127557845844072) (lf 3473723) (lf 3473723)))) (node (node (node (lf 4765048839) (lf 3211639) (lf 4765048839) (lf 4765048839)) (node (lf 12282388627) (lf 963864884029161516) (lf 12282388627) (lf 12282388627)) (node (lf 9076770979996205891734) (lf 1130512367248523272) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 112434676557187076642734132) (lf 1153018271562596372) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 1450125) (lf 1144008874291871788) (lf 1450125) (lf 1450125)) (node (lf 499763) (lf 95665833803822) (lf 499763) (lf 499763)) (node (lf 1876163) (lf 1130537657895387172) (lf 1876163) (lf 1876163)) (node (lf 136905641238745) (lf 882806693040783396) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 810742502000967812) (lf 112156629106723) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 125907840344261) (lf 9371846809433940754486) (lf 125907840344261) (lf 125907840344261)) (node (lf 108807751488355205487820872) (lf 17181925592) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3293449) (lf 1153049059096592422) (lf 3293449) (lf 3293449))) (node (node (lf 130304007577765) (lf 963870381587218472) (lf 130304007577765) (lf 130304007577765)) (node (lf 59929625501773) (lf 109959484964936) (lf 59929625501773) (lf 59929625501773)) (node (lf 132507192058031) (lf 1153051256106614792) (lf 132507192058031) (lf 132507192058031)) (node (lf 3211591) (lf 972886384317087812) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1335429) (lf 3424599) (lf 9076861042636729712710) (lf 1335429)) (node (lf 91277957943850287122169894) (lf 963882476215304232) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 122059348295822) (lf 963882478765523020) (lf 122059348295822) (lf 122059348295822)) (node (lf 62129722695729) (lf 101164465651724) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1006739467) (lf 3441023) (lf 1006739467) (lf 1006739467)) (node (lf 134702591025317) (lf 8855401020266358947884) (lf 134702591025317) (lf 134702591025317)) (node (lf 1827027) (lf 1130533258238197772) (lf 1827027) (lf 1827027)) (node (lf 113039213253971786519593046) (lf 972874286601994262) (lf 113039213253971786519593046) (lf 113039213253971786519593046))) (node (node (lf 450583) (lf 107214464090164) (lf 450583) (lf 450583)) (node (lf 4362575917) (lf 98962489475124) (lf 4362575917) (lf 4362575917)) (node (lf 7315693605) (lf 1130531061630828592) (lf 7315693605) (lf 7315693605)) (node (lf 14020088513050675347516) (lf 9076689887159191650340) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1035927981061849222) (lf 131952334995552) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14430036103) (lf 9372026953419035902006) (lf 14430036103) (lf 14430036103)) (node (lf 7449976939) (lf 6493992579054663139336) (lf 7449976939) (lf 7449976939)) (node (lf 3195173) (lf 1044953872617766960) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4630585349) (lf 3228003) (lf 1108015265201700972) (lf 4630585349)) (node (lf 8781505959783715651726) (lf 8322285608) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 5839167571) (lf 136347495694420) (lf 5839167571) (lf 5839167571)) (node (lf 141303419347121) (lf 7231862345302922264590) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 1155205) (lf 13086916648) (lf 1155205) (lf 1155205)) (node (lf 11437512784544503480342) (lf 819750795330633774) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 6510338135) (lf 1130493676355878932) (lf 6510338135) (lf 6510338135)) (node (lf 140204310323415) (lf 1062968269382451222) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1220749) (lf 117653516058659) (lf 1220749) (lf 1220749)) (node (lf 516143) (lf 98962489638964) (lf 516143) (lf 516143)) (node (lf 7449944167) (lf 1130512371275055172) (lf 7449944167) (lf 7449944167)) (node (lf 9445881521099734106334) (lf 9003056033251550101540) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1400875) (lf 139646433460291) (lf 1400875) (lf 1400875)) (node (lf 128106595147973) (lf 6443139136) (lf 128106595147973) (lf 128106595147973)) (node (lf 68726792429613) (lf 8560081958509419560968) (lf 68726792429613) (lf 68726792429613)) (node (lf 3244337) (lf 1062957276547874884) (lf 3244337) (lf 3244337)))) (node (node (node (lf 13221798021) (lf 3260783) (lf 13221798021) (lf 13221798021)) (node (lf 11879702701) (lf 8855247897879028072492) (lf 11879702701) (lf 11879702701)) (node (lf 12617996332616565440534) (lf 1144046255204073568) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 68727597867123) (lf 1071934784022380558) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1171591) (lf 918828892922937388) (lf 1171591) (lf 1171591)) (node (lf 9076653869361651925142) (lf 900815588623450158) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 876645) (lf 1130537656955863062) (lf 876645) (lf 876645)) (node (lf 141303956300021) (lf 1153012775078117412) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 1400995) (lf 139651063988288) (lf 1400995) (lf 1400995)) (node (lf 680003) (lf 918834384642506806) (lf 680003) (lf 680003)) (node (lf 16040911015) (lf 16846094416) (lf 16040911015) (lf 16040911015)) (node (lf 3227907) (lf 882806693175001126) (lf 3227907) (lf 3227907))) (node (node (lf 90671650296583557193433100) (lf 1116988373152940072) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1679563) (lf 136347764326464) (lf 1679563) (lf 1679563)) (node (lf 1067481769849749676) (lf 891787498379329544) (lf 1067481769849749676) (lf 1067481769849749676)) (node (lf 3408193) (lf 1062977067757174888) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13355786375) (lf 3342711) (lf 13355786375) (lf 13355786375)) (node (lf 1482805) (lf 1144008871808335916) (lf 1482805) (lf 1482805)) (node (lf 14564376776) (lf 1130533257969762312) (lf 14564376776) (lf 14564376776)) (node (lf 1117027414004498612) (lf 9003074038853966594068) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 1543675923) (lf 819750800632234030) (lf 1543675923) (lf 1543675923)) (node (lf 1007679) (lf 963865986091106350) (lf 1007679) (lf 1007679)) (node (lf 1892547) (lf 138001058676774) (lf 1892547) (lf 1892547)) (node (lf 141303956185273) (lf 1044936279626416164) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 8412526040113556504708) (lf 1117004870861127756) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 918844288368394372) (lf 8855355989767643299894) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 108807751488355205487591464) (lf 1130538761970434152) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3244301) (lf 882806693846089776) (lf 3244301) (lf 3244301))) (node (node (lf 103915460010125) (lf 109955995140136) (lf 103915460010125) (lf 103915460010125)) (node (lf 59928551661581) (lf 1080973869248675912) (lf 59928551661581) (lf 59928551661581)) (node (lf 17114718443) (lf 828744804203675660) (lf 17114718443) (lf 17114718443)) (node (lf 3342663) (lf 1062957271447371844) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1335431) (lf 3440987) (lf 1062977062656868432) (lf 1335431)) (node (lf 105015240155303) (lf 112158508154920) (lf 105015240155303) (lf 105015240155303)) (node (lf 1071978770662473870) (lf 112158508318796) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 13577312605488510992432) (lf 972885281047347212) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 909820592747806859) (lf 13086556195) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 6936804533563976614036) (lf 1116987273641721900) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 2056403) (lf 140754333827084) (lf 2056403) (lf 2056403)) (node (lf 140204444672243) (lf 882806692101259286) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 118209782145171) (lf 107214598045750) (lf 118209782145171) (lf 118209782145171)) (node (lf 8389107757) (lf 1144013269854847028) (lf 8389107757) (lf 8389107757)) (node (lf 15906709733) (lf 1130537658700693552) (lf 15906709733) (lf 15906709733)) (node (lf 2089087) (lf 1062939679261327396) (lf 2089087) (lf 2089087))) (node (node (lf 57727112241189) (lf 136352529055840) (lf 57727112241189) (lf 57727112241189)) (node (lf 57729259987013) (lf 109956800512064) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040943819) (lf 9002749773083725561864) (lf 16040943819) (lf 16040943819)) (node (lf 3211559) (lf 8781695110963702595632) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2483200005) (lf 3178857) (lf 9076870070726705397868) (lf 2483200005)) (node (lf 26941189365801) (lf 136347764326440) (lf 26941189365801) (lf 26941189365801)) (node (lf 16309182611) (lf 136347764326484) (lf 16309182611) (lf 16309182611)) (node (lf 1085498367919587504) (lf 8560027918612425900046) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1679501) (lf 131948911853603) (lf 1679501) (lf 1679501)) (node (lf 105015777091751) (lf 819750798014988334) (lf 105015777091751) (lf 105015777091751)) (node (lf 778327) (lf 1130512368053829652) (lf 778327) (lf 778327)) (node (lf 9372063017957968363734) (lf 1153049058022850582) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 1810573) (lf 10939531328) (lf 1810573) (lf 1810573)) (node (lf 17114325175) (lf 1144013269855010868) (lf 17114325175) (lf 17114325175)) (node (lf 7986864231) (lf 1130533261996294212) (lf 7986864231) (lf 7986864231)) (node (lf 9408965512754617893054) (lf 1153051257985663012) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 11745468587) (lf 900814488306286632) (lf 11745468587) (lf 11745468587)) (node (lf 128106595147913) (lf 139646433132608) (lf 128106595147913) (lf 128106595147913)) (node (lf 110016382146554406048989228) (lf 891813890416492552) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3424565) (lf 1098987173078532166) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1543577607) (lf 3375473) (lf 1543577607) (lf 1543577607)) (node (lf 131953275027628) (lf 7527091331768779194412) (lf 131953275027628) (lf 131953275027628)) (node (lf 122610110881991) (lf 1144046255204171888) (lf 122610110881991) (lf 122610110881991)) (node (lf 68727597867061) (lf 1153052356020912142) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 9597722761) (lf 94568939520044) (lf 9597722761) (lf 9597722761)) (node (lf 136901614297269) (lf 9371846805035894243374) (lf 136901614297269) (lf 136901614297269)) (node (lf 876647) (lf 138001058660388) (lf 876647) (lf 876647)) (node (lf 141303956299993) (lf 792723699739787300) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 55528357437477) (lf 963880277192015907) (lf 55528357437477) (lf 55528357437477)) (node (lf 1728707) (lf 1080963973643763766) (lf 1728707) (lf 1728707)) (node (lf 9076870068535266164902) (lf 138005084799056) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3416479) (lf 140749837746214) (lf 3416479) (lf 3416479))) (node (node (lf 90673421238059478307602444) (lf 918833285130780712) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1663115) (lf 7896125307828606435400) (lf 1663115) (lf 1663115)) (node (lf 69826438324271) (lf 1044909887320621064) (lf 69826438324271) (lf 69826438324271)) (node (lf 3522881) (lf 1099008063799459948) (lf 3522881) (lf 3522881)))) (node (node (node (lf 11208417415) (lf 3187075) (lf 11208417415) (lf 11208417415)) (node (lf 11363464594523139899412) (lf 8855337969871575646252) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 16644776136) (lf 140754333794312) (lf 16644776136) (lf 16644776136)) (node (lf 136355885383860) (lf 6493992586751244533782) (lf 136355885383860) (lf 136355885383860))) (node (node (lf 14161191059) (lf 107214061174830) (lf 14161191059) (lf 14161191059)) (node (lf 1548467) (lf 95665833902126) (lf 1548467) (lf 1548467)) (node (lf 1925283) (lf 138003206160422) (lf 1925283) (lf 1925283)) (node (lf 9445854497302812229816) (lf 7305793448880598712356) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 88858040197222780681601030) (lf 6443139139) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1630279) (lf 963870381587464246) (lf 1630279) (lf 1630279)) (node (lf 136904835915977) (lf 1108015258960576620) (lf 136904835915977) (lf 136904835915977)) (node (lf 3326223) (lf 1044936280431722544) (lf 3326223) (lf 3326223))) (node (node (lf 8707709976289488486564) (lf 136347495432232) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130305886871749) (lf 1080973870054113352) (lf 130305886871749) (lf 130305886871749)) (node (lf 140203773452463) (lf 6493992581253686394892) (lf 140203773452463) (lf 140203773452463)) (node (lf 3490125) (lf 1071975471724216388) (lf 3490125) (lf 3490125)))))))
set_option maxRecDepth 524288 in
private def p37031 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18c8e491bf011d472e04791c9805e00dc78083590a46471e1e0837aa38b00cc88751c38416060a8e0c7f52356060a8dfc7710fa61fdc89551bd844642fa8ddc223032946e6323869aa30b46143d341f1825a39a20f1c1f103c60c428dbc6cb08ca11f28dac11b070d46ce1b591b1a1161fba8d7c011003a46b614c810ea357208c3d251a98df23c9a89cd1390fc5469e0a68185230e060c1558f250412154c3979135234b13ec302519ba336023a8d1c50b0ae946868ce8574a33f44a48ced0ef107d466e0198e69026e46028ccc20d0305465e2e8919589f619d28c9c77123231f4c3fb9128a2031cbc793438386a60e0a238c35b07724402237c46f092e11c28c7c0d91c75463623f838b08f1462e2969102a3130d6482e5187855e45928c2c7d3109215c28c1c39b076a15d42878f00a30300d40188e06a2ff151422a8386a2fb208c3b7517b80e6025216dc55900ee0e6216cc2d9060a0b6a8bcc5210dde163a8bbc5210de2163a8bac065012e003a8b2c14d22c945ce024917180ee02528b7c7a122db21c43be516b88c60e628b4c0150022048a8b3c0110249459629e806b03091b6e32686db0d890aa635386a9024d0a9615482ff0549458e38584b906761ca48b0d053028d457e261838b08d1422604190888d2f139c34b8835110221ba8aec4c70be21cda849c3412125456e8ac8b1d063e29428acc319062a0c5c52c412b892a123c19f873a824f04ac00e8126a2af1aa486046998a721434323856f107e21fc4368698a2ab054c027816e8cff0cb425d84848cf30f5c20b45d98cfe13b433c45d58bb213ac2ea515391161ebe43287aea2a3197c3308bbca29f14ec2ba514d90fe1fb4895514b837208620bbc53102ed452632691478a5a19da15ec2c3057a0c428a2c33d05a5450e07d8124a28313a489fc4eb0c093f267e28fc90c123f1a89ec7d3109144ee294907aa27321fc3f6912882c3052c01d81d502c13e4607d810e8d8f1c343a346c38d8613d43634f8f9f223e4c3048f8ea26f05540ccc55b03311f1e43d87c6a26b154c39786c0a2670d64298837ca2630b2423548679102219a897c157038200b2887c063221d44b600f8506a2571524894c3530709089611287330c09449e1a9806f070d21a642c8868a24b09a41885123854e0baa890c1550aae141a88fd05b0ed122461d28890a23b155c03a81948f2f023c3cb911b91021daa88cc8430f6f21c43db51178ae644560c19113a0b620fa3dac87f0f69224687e8891011d44468778800a21f0d4c1c2910d811e1fb4448c87f0ed1202e44888931015442e68f86cd1a4144263668d60a20f0ebc1d18c6ea20b111c444880f90f6203a881c35907864406025837aa1ff141c3878651094543f61a9814d0f3a1fb40c2868f070d43ee2a5858a82cb052c8408164910b0cac1a3475f910a1d7c43cc82709991d863b08878a1f30c6438b50f7848e05ec7a750f589561c52879c35106d10e061a98380a1e31e54877c87f0fd943b60a581608e2f1c2438b47158e121c52875c709063a1c5a874c3510a1e0ea41b450e783ca0c42242c4850999439638684c50d761cea871c333022e051a870c5870c8942d619590b4a1bf0c7c2dc871aa1bb133c242c34b07fb20b441787dc87f70fec24283fc90c312c42d7886088b3116486dc8170f1943661ee8711098e17dc39e83070b45435e0a980490a5e0a5c0ba50d580aa0dda3aac00f0eaa1d4a869c70d0d3e1cec24b8652a1a3133c39590cfa0a220923c2c87b0f0943361a0873ea197148c1ba50c98a4a1632863c6110a6e15da862c51102c1430e0aa82c5032d430619f8738a17f05542a88194a17b1a6c26c8574a17714842c550b984e20c4285bc26905a942d618c834aa167015408750b190fe20fa857c0fb02511cfe386873e90d70d640a980570059214643f88508eb71d6c43550ada14e2102855c53100ae0de2854c8230fd5429e4408796a14b09dc172421f81fa0c4210dc21f04360c42841c4a3060605023c4d0830f11428e1eb8406851b0a34297864f0cf9426e84d8788a143176c11b47678f121d9c41284cea13f05540cc41018202048a84ec0fb0245426e4498824a13313ec33b5097837e08da84ad085099d424e38684c70c061cf2848c1550aba0662847c7e7211b21c43bb484d90e221323e0c64d0ce91d963b287c0a11722043f250898aba065a843c84d10e21f9a40ac89310291eb644387aca10b416441350839126220a40bc761102d42063f588230f35412e273904b0fc51ce63868738a0ff1f944408840a0fb197c18e8718a0f716642e848638f7e21ec4444593837e08ca2c8c59109d2164a3b1c76310c541e68288882a0ef055c0ac8310a0eb06fc10146238ad2188a839d061069141c68308346a0df0c840fe47bd910e1ef2836c35d06be128a835c43708b141a61349067837e0c841885065820e04c2831c7090cbe0d1c38b9061a0b21f5a55ac32b06522ad282fc26305654176296837aa0b721fc3ce4833869e0d323efc7650fbd1d463a8883309cd1ece43287b28f63224c3d848618c421c6c4309059910e221282bc7d520ab224c3c4505391361e464178790a0a3224c448504f864207fa826c4e7107e412e43f8832a0930d2c1a7c89111261f521a6c34f05da0d32269c4bb065a051a268c4d309021342823c3290699) (ReplayFast.packedGroup 6 0x39a28f7c55b23dd48ae09b9181a302023a914c033011d46de8db8f24a44f41fc8a752258a4e488e2cc85cea27b1dc489e8572a44344f43b851d98c06433278ec6170ae5003678e8ef323b200328b5c08122d5487e90f8f1a801b3c6c006921f873611fa90ec35b0102119c1cc485790e6216442b50d18972434290dc62f0b19212e440884a883b0f5c25144198832126420e466d8a32111433652199e02012c04a5217819e1de643f877890ab21c442a521583a614541fb91f8a4271ed412952119cd204b474351f7808e02528e5c20b03061e84438877d019e025c90850e7898e41b23e5c0d903291a7644987cb05f516261cd8094801b3c74006869d1de6476403e8e3b00ee366c0418ecd00b63c6c1dd858923ee3b7a2c4c3bb029a153c0d0820b23961dbc41187a5238605fc2a3854305563c9479084610d861b142f884ed0b111a760068f1d1e1a3bcc34e91d901e2439c78d521181d6381a873c0751d9a01c471d8edf0416016c2a4814d078e439c8cd8186a3d3440c780469d9e3a3bcc8ec869ca39303bc102469d9e363c740068ef30d3a0ba40908478a38705340d091c28d3b366c7438f1b23921a740428f0d1d9a016c8f481a101d23b7a8f4c08f0a920d4c3b8876f0fa6208c3fb87a5070e046c8e8469d9b361a7478d51b3a416136a34ec07f1d0e3bcc786805b0df604b473491af05d23c8c37d82ab058e3c94323869d0e3e1d1c793477789aa44a2006c00d1b363c748d991e90eed483e0aa9088a3e345bc06747eb8d5e0b623bbc54f077e3bcc8bb88530b22163c7918f010c0e142428f83511e3e02540178047008a39a4703844507ee0dac3f587e7104621c4427877723e2074c8ee51f18b7e02a42cb809723e146ce78e91e9236547760788edea3673c340068d9b1e3a3bcc90791b31d0e473c76680950a9201bc0a6916901e203941558edf1c76082c8ee51b3a366483e1e38f1aa36701b41a98095002e00bc0258047008a3c047348e0701ee03c40728edf1c76483c7668551032e163c8bb82c70a123c8c7928445236645fa907c54900de05341a9820b22ea1d743ac87d310461fdc3d28387023a061a906c35906f5439e2a4806f06a6439c3d3520b819e48268b687f0a40f127424c8468a40b039471d51fb8fca220403791fa8f6b1ed43ce5203893a11a2900c40306f946fe1ac8051237d476e3fa91db0d3547fe14882eaa3fb0f5c20d51f98b2e16fa825c597209547de8fb8590a2d7153c1ad83bb22d547d611090bea3cf018c89551e186a60abc8bf91d1235746ac3fa51bf88060de28c7c4c30945136e2a09128801b3c7400691e909b6463c76681a11dbe46fc8f384f51e36068476f91bf0c6a164428483c11e0214648fe51dd830e46468c887a6843b08740f2809b039146fe2848f1f0a263c8c8fc84f50ce9466e15582e8a31f14242a8858b0b1e463c780851523ba3c7a8c7c3c11e35136e8f484daa29b1a7c28344db89b647d48a642cf8c6a162a166c2cd059e0c428a6cf0d00c6466c26a919289b73c7c28a8f0110a63c3478f85151e02136c26a8f1b00c647241e0808f0ee2439e3e987f7070e114423d400d9e3a00348df45d3876e1632006d1e9001a147c2e9854f23c1174e006914d1e1a479c27985511d9a3c6c0d08edf1de60ba431a859107823c048e4814d1e4a151403183530a3e3394155918f04120cf40c3879f0f4e22043e987e50fee0da48bf83e11d0e174c15d81f321cd463e8c78f26a3cb220441a84e68d3b15141a9917f08aa1fd434e91db904621d28c7cce504be0bac0f981e504d20c4419f874aa29b147c2a6858b0c6a3b7c0d08ef31d9a0b1c8e6400da3d200323adc75b0fd521b643f886c801b003478d48538a9e0edc8ed400da29a153c1ad8f1f07760e642c7859122f2118c23084f10a463c8c7438f251e02191c02f8351001a065476681a123ee3b7a006c607041217d479085970a7e178c429885d11021f4c41a877f09ce0034067918ea29b47a478680631e3e3bcc8f28ecd229a3c7c2a58f210b2e153479284e909ea15240a6835322561fbc440883509ce191c8fec6751e4519ee14c867aa29b3c7c8f28ecd03423b7c78d8f1f23ca453476651fb8fde44aa8a6d1c900c60d4c0778e0723f2148c78083f706d245343f151f98b1647de31c8f26a3cb018c1a981550aa2430c0cb8e87058e3c948bf87ef11021f9478d8353239204b473491e51e02471e29191c6a3cb0da41fb81371c0d474e067809701de381a8dfcf1d23a646fc8f28f1aa3eb153c8f351f38a3e162a8f8cf21082638ea8f7c2c7032d47b61a8803706d547962a783bb23ca1bec77951e58a3e47928f5c451055604a28f4d1d91de5479e28f91e0a3cb47742c451c786b2471a8f1c549221d47868ee858aa3bf119485751dd8c663c9a8e9cf1d1e3e46fc8e98f1aa3b7148c2c751d98dee3c9a8ebc1c70621446e88d87e4a3a7153c1ad83bb0732118c2308e871e4a017c8e587710ede1f4c411885d0f4a474c766814d0a8e0abc0c251d38a9e0d6c1dd839908c23c948e98ef30df6283a8eac5210cf5474e0aa86cb032a164410486070bea3c842cb853f0bc546fe7868f1b237e3c728e3c055238d47460a685490309473e2a890c2a203440479051bfa39246fc7928545221d46fe8df8ecd239e0b1c77951cf8aa247360aa8196a37f)) (q (ReplayFast.packedGroup 6 0x43348d351df8fa61e9a78ec1a31e3946b60458047001a01cc07d91ad1e461b3479282c923bd474e0a683530f3a1fb40c291eb070d46ee0d191af9dbe03c40454197832e44d615c8310a22b022c00685090a1e47a2863c1a3029a431c1069114a207022c0a68183041a3c8489a84ed2205465e1eb840aa323039404543858aa60e1288bc14d041a184488b5183a22615ca8c0c04b078645ea866c00d0a76464282ec4c52199366e889857490eb1bac23c47a3a33a15ca0f8c49d08e5022e6cd8ef30116018c91b8f0c8117366c00681f11de648ac76f8ce5034a3b3404580830aba1f9491a8e87025a479a045c08b1e3519ee10480ce8117366c00681f11de61e8c7348f0d0a760d4c1d3808b08a20e1c3fa882310ea069476690bd1e4a417433d91af1e46191c34d82ab1e4e1df637c82e88cf71e8c7348d9b001a48ac76f8f0d0a760d4c1d3808b08a20e1c3f888710efa1fd4411887501d238ec33d820923a519ee6cd800d03e23bcc0d28ecd217a3c9482e8155032a064427a84e905561a6c3238f271e461be433d505d9de61b2c91d47a39b3600340f881a51d9a0554779922b1dbe1e8c9258e868117022c0068d9b03e206947668ef305130b14093408b9e3600346cd81f1034a3b3482e807b1c76004400e8e870f4639a478683a70a760d4c779922b1dbe33948d78f230a1a022c85e8f2522fe1b343f787f51102208c3ba88470ade043c09c8607051204dc10d825f1c0e072c04b80a4a17b0b1c37382e8a15f0554163855b03254176743800d1b3607c40d28ecd19ca48ac76f8ef30f4639a409c87e50aae03a420c483587ae10523f2c155032e065415c821a8f4704b46cd46db82aa47ba0f8cd9b001a07c41d68f0106b23c6c1d38f0d073648ac76f87e500aa0dec28484f109d214a42968f1f1e4611dc228846108c63c9474385390db61b34323869b10e621643d1884522ca15c47668609010646ec79047e59de6366c00681f11e360e9c786839b0fca118c793880d8df211f23f2d2111b351dbe41385a9910e20320f8c1f11e3516561ee85ce843b03fc25141f1a4563b7c6cd800d043a1654228846108c63c94743805f03e21b6c2d487d30ee203bc8c046db85560abc9078ecc83e300346cd8595043a118479284631d0e3bcc36586cd03e116a629c90bc8b2b08746cd8ef3246e3bcc10e8d9b001a48cc74385952402491c79285392452020400690af05560b14766814d030a1e9c3e988492491165610e92331d0e0204779835b1b3600343b587710ede465c44087d310463b3441a87e510921e940a6853d030a0aac85781291cd2005401986db1e4a16542ba91830a12143c1bd8f008b2b0d6c00686870d9a3c8c2ca8f01076a41722cac00d06a2143c1b484e70ae60f842ca86070b523c7c29385ce8db702048578e69001a156490e86db076a3c8c780850d249b11141b5c35106d548ce779821d001a48cc766853d248e3c948c387a70fa6212490092498aea460c2868f23248b1bcc23d52339b363bcc10e922b1dbe33940aa80830aba42240ca812d0572086c8f3c1391cd1465e3b887d310923bcc10e835b24563b7c0068ce502aa020c2ae8399211206541da82c70572088c10d8f011e4a3c8428785390ae6460c30386090d961b3478f8f230a4e07cc8cb51a3829a061210ecd9b001a3c341a9853b00c6479c22883870fea1fb4411887f108e1da410e914f0a1e3c048d19180843b366c78680631de6003429d835323ce11441c387ed10fe1da43fa8823108e1e94365821d08ca3c949198f23245a3b340a6818505560b9414c9229a45239a210ec6cb1b363c340318ef3001a14ec1a991e708a20e1c3fa8823108e3a1c10e8f25246607c679182eb053207c210ece870d96366c78680631de6003429d835323ce11441c387f51046211c3d2922b1dbe33949228ecd029a0614155812d1cd20b9414c828905223c8c28685731e4e181c8d3874b1e421cc48e0860920ee0c4471d8f1f0b3a0872922d22b1dbe0554163855b032e064c03d82230831479e786920124923b349228d9b00c6479c3fa8823108e49348c051e7a3ce366a926c00d229e143c78091a380a2468a168c35305560b448e85245a48a3c32924cef324923a1c9158edf02aa492e162807f218606442ab8221083149269238f251e1a3bcc6cd806306a600348bf87f51046211c9198f230de611e2917d22f229d47060a684db04264702923cef30dce11e2900c6cb08f1464e29d919285a31e9c3e982d0870b1cbc35f42d18fee0e120ccc07f02aa0b440cc51a386b2003429d914f234614249008f1ea48b366c03187710fa6490e3fb800d248314ec89450bd909221dc85e523f89ae15ca91ac1552469036e06d802ca4573c6c91591a91de548f62ae85551d9a3c848ccc14d233148de030923702aa3b3291dc00d0d9a3c8c91cc29905d548ae78d918d245548de030805f1d9a3a1c91ac2c5211148c628785370c2215ca915cf1b1b3600340d68f0d074e48ac77986e70de63c947919231246548ae6cd8f0d00c600341d3853b06a606b49158ecd1de611e422883870fea208c3d2919b23a148ce28686cd229d48c6031800d074e467e29d919ea45f20fc43f87ed070948ae779922b1d0e48b616282e8a4570034786853b06a6366c1d3806308f211441c387ed10fe1da40d6812d2456) (q (ReplayFast.packedGroup 6 0x3cce01c87549e4f186c30c8f329e4b125c24e84169e470cf416a4f218a46483278fc0af00593c76672854904163bca78dc2ab0d913c36067916f03053c0678783a31e513bce3fb91df03053b7e1118ecd8aae0652449cf0f073a3c0a439c48f10e522468f88186910f3b7430d8f1091030aac093487f8aba0e6243dc54f073121ce249841690e3151c44848618e1221821bdc53d06f5219629e90c690b315048e0483d80ae44ca34cc6cd0d3120ee38884a29073183490a483780c2470a167c51f059d20be03791e0905b0d4c8bf42258c620892411c14b2189208638490de8e3b1c2438e41638296058a1b2c35106c90d9e1a8836686db0d441b64187829a061a0bfc14d02fd0e1e1a98386830705340c14181829a0602393c70b0e4d1cb6385872c8e531c2c39447258e161c923f0c70920f91c66384871887130d4c1c4471b8e121c6a395c70b0e551e4e3f087928f9f20bc3e74811905e20b23ffc82f10211f4e41787fe8f0f20bc3c347578fa61d5a3aec7d30eb91dc63e987708feb208c3fa47fd90ca1ff23fcc8650ff11ea643287a88f7f21ec3df47cd910e1f323dcc8870f711fee44387fa900f224c40347c391261f0a40fc85910e5201643888048873220421c42679102099a3bac8810ee91eee43f87ba8e9f21fc3a744e7907a139a40ec83b09cd206e41c84e6901320dc273448d903e1232403c81b09191f3e410848c8f9b20742464439901210e23ddc80708710bee3e782fa8f731f3417d42678f72099a3abc7bb04cd003e3ab800e8e9f1d3c007475d8eba003a743c4fb0ba1136e03484da9cd301bc8e8417782a605da71dc1552239058628b81609c0f1c348ae4ce580de44aa45fc35921a921de1ac90ca90bb01fc861485b8aa24322329c70f0ca507260ab81c88e6f1c3439b473b8e1a1cea39ec70d0e7906560aa8194832705540c9417582a605d20b8c15302e105ce0a98172832305540c8437786b20dda1bec35906f9168e38885a287330d6c1cc427582b209d2220c35f088105be0a9816e86f30d641bc437586b20dd2424c4c723b11f4603f91ce8f9701ec8fa47a7867e43923bfc08321211d4e1ac90aa852701a40378e3081170c2c18382d4801b022c0068f0d052601a4902406b805a13dc0ca400d811601ac00686cb1e360ef43ac400d80d6003491a8ef289cb1de43f1400d811600341de8f1a801b3b3400691bb001a14f40a6835b011601ac0398f1b222a118c1cc84e5024e155407382ab1e421d4c76f475988c611f23a9c20d0c2246140c044e5811601ac039835b07321554790800d0a7a38ec07880671dbe068c30891852479061629e814d1b360612035c06b1de5081e03a815504420652100c2010602081a271c49308350b6e2fa863e80d7022c035807502aa3a1c00691a71e4a14e478d875905260b6c1ad855d21120ef40ca82ab23ee02541cc820901b239a4017804b008a114471d91e701ee3c04703809706a2033c3bd877f11021f4c3a9885d10ee45d427184e50bc61a6c790856d0bea22fa3acc08b00d601d40aa8e8700da01947868e3b0aba1f2a035ce8701163b340788edf232201ac71d44658c1215ba0cbc48d05f61f44410406b801a068c045806b0a7a05348e541398272065a1b4c5f50c850b6e743808b05263bcc16d86cb06d10dee0d1911686d30ef423f42db81160a4c16d8f25222a00341b491bb0a72366c8c343698116003414982db1e4a14e41de80771d9a05542ae8195012a082402280d91c0e38ec04b80cf0efe1f4c42491e885b70ef41ad846105b50a4e045800d1e1a0dec149836907360e7c78d8f0123163c8c36691b686d33c6c04591dd05260dec77991ad1cd244540068f0d0a760d4c04584651e4a1b34791918b1e0201043ac8ecd0346445c87e8f2110fe1f8c41f83691e3a15cc1f08f1f0c0e48923acc29306f63bcc365922c88cb4454779829306f61b2c0068f0d0a76022c8d3846505923b3436181a3222e4402149c37b0d960034786853b06a6022c74390cd1cd203dc7798f1b05260e7c2b68f0123163c8c3668f251e4e469c766814d01ca03ac71d8e07007245d407887591dbe208c3d291028527022c8ee8e87219a39a478d91151de603dc1bd86cb001a3c3429d8353011633943d38ecd22ca469c8f387ef0fea3c9444088230d9a1d4c42d8f2323160bac78082930082065c79080e501d638ec7039175041e138c2f150cda35e0dec365921f1d0e46a476687a7222a3c6a3d3cf0d001a068c1bd86cb0a760d4c92187d30f4e474408d83870fea208c42390cd1e4d46a61bd8ef30d96022c8d3923b1e4942c629d91d32162453a1bdcf1b1de646a404580f106f51fb629491be86f747ac0068edf0346022c78691b5073e3c0402583590736445429d835308f611441bd85291e3e185c2b8883f10fe1fb41c451b58116477488a91eb001a3c3429d8353034648ba3cec14d0a760d4c8a7883f10fe1e743f691b5030941a619e9068a3d70034786808b1d9a01d48f5839b073e48623e8c82f0fa1065e03a8155223a155c114822d032d47be13b810ea3d73b340068f0d0a763bcc8b287f51046211c78d91e9801a44542b791e79e4e1be4303874ca2cb022c8d38f25001a3c3429d8353070e45fc22882891d0d440e00691650556440a8d3c0750db54336006853b0346445c2b98f210c0e) (ReplayFast.packedGroup 6 0x1fc48b680cf012e22045f94df581d637fa07ac88701e20a4c1cd80f51cfe37d41e28edb01d633943f7814d00d20d4c6ff8097007a1d5608987549beb0a4c1cd888719ca1fdc8ef854900d20dfc0788df50416061c44081171e3937d60788ed91dc237d477640f599ca1fbc0a6806906a601cc0758dff012e450c0928e6101ea3cca443c0f105260e6c00688871d8a3b2c1df83b91da203ac764861b223a37f4701c42d11261e8253dc515012e00f40e980a9211e43ca443c00d052603c47018887078a3bfc76e839b14f61dee10580670ef5221e76e839b1e2245744438f0d21aa416c41f90cd0fe5380e1cd83bf077203ac0338e651cce14f40d1861b21aa15e482d8097107e43347014e678416019c7828e0b0ef7025c01e83ed019e1dec3bc908b0eea200487980a9085a135412685789ccb3b6c6ff83ed012e00f477187a11cc71f9c84680a6910322040c34e478a96147c313858a97eb422c03483531cca380c07b809717ea1d52722c3eb21d138be449842c8fe738bc1de87f29c5f3c3c1dc8f029c5b0cfc1884df58df211e25fac7a1007239925f4c5290b9d2d9e28586150add20361a880970f4200f43f1874f01ea04923f9c3c31dfd1e8e86a861b22290e0e894860f0f450abe41f90ef19c90a4e0069133055e0a4c03a887f070638bc71c806d012a00bc0258045008e38dc6f98e2d07da1fcc71f855116ce45e471a8e45234e14642228e4706da46c441647f380da44e21c1c00d22660abc149807510fe0e0c04a802f009601142a8819504121fcc02380f1101a2d9c8bc90ab17d21bec2c8858f0a3e17d43204be980ca08240068eef1c02440c7318efb012e111406784e506cd2d9e2a88f031dea469c8bb8e6b1e5e3cb422a844517d120360328eff1c0a399c7788097239e45dc0678f150ef6111428c908b06d91fce7428e831bea01a404b83ed08fb45d40674383852601d443f82af226600341c18065012a00bc0258045008e1fcc078895f16ce2fd44068f3b0a76186c89490ef107e11f436586f30ade14342878f0897eb3c0c794853b22521fbc84587a11c112d9e77b8e0122723bba4afcee31db644e46ff47f380ca3c4477f8e051cce0d443d0809701ee1f8c3a7811912bd1e8601e9088870701d443f8095009601148db4293870603c471987a1235638e48998e2f055e00340758df316ce0a4c15587f296cf0f841f691ad1c6d0e0e3d082af226600340788b6717ea39f476291d901d637f404b806906a6044c08c895f07061fbc3f8875522da201401e80cf1d92091c87291ac97eb2d9c034800d06a644cc15787a101e246ac0a6854919ca1fbc3f887f7100a477c5fa80eb022e044c20c81870a96082c0658dff0eaa00f476d8523235a16341f0860708593b4e28c836a97eb33943f8916d00d239fc10580cf012e2fce0758df496cf1e848d58ecb01e23b7410591331d0a019400682af1de203ac7028097239e033c3bc8801085a181c78c86f70b2129ee0758e048fe7046408b8b668f430abc89987a11c5e38c471f80f11c66068c8ec47a1855e44cc00687a101e203ac78e806523b245748e187f31da237f4762853b012e186c89487f122da2014067842d023208fc1f0911d07e62fcc53d804b1da617241bc47f386a601940a68f0d19ca1fbc3f987f7022e044c08c881f23be061c10580cb1dc637fc3aa91bf005e3b6c8c48ee917ea1b2c23d8ee097eb2fd477686e123723baa8b2c42d0ae60f848e547a1855e44cc006807721960e6429a8095005e012c022804701e21e848ec91c323ba20343219165218e474a8b2c0651dc63b1476d8dff1cc205341a88097211203dc8b251dd9dc23a2e79481a31d9d1e867458e7d0f42068c73f51d9823228228e9c11917e53a3610581828f433a2c73e8e8d00ce084c30781830f42416c42a883f247e178a157c477055d22462a4820b1121474617e82dc801f003c06751cf87c20fb477f91ad8096148c1bc4f178dea46b2786c53d0a923c422bcc20b1e190abe0068579055e38f22bcc57900963c0603a8094855f00342bc91331dea473c7808e890a46019407880eb1dc2382404b91d3055e3b3c797854904161154067920907110abe29191d300ca3b2c10591d11e2e0abc44851d38a9a1b942c751d18a6a151c2c786e51e2d473e2bc9171809645c28e5c50906f13c7673e80671d0a3a2c73f81a31e39470e77b8ec703463b628e0c44517b9003e8b6800ea37f00f429d908923620e1a89cc03d211214ec89c51bb80ea3b7a8dbcdf51d163a14741853b00d200f489c9088912720143f34579912601dc43d8f0307523ca22bbc57909aa15da8dac887085946be2949196a35b18e42c851ab80ee21ea8d4c3db013d464667184a2a30b0c2c16e4293852638c48628ce50a921fc43fb880523be10b41238186a2ff0fb487951758ef645b484587f10eef1ddc879516f8c36183c7198edf1c8545963a787e2a2bb3c4476581a31db944ce8bd8015225701cc092511d9bfa0fb47645117a0fe433288ad1132199440e77783ed1c014406866850f00822104845836aa1fb41540a350e587c210b286fc3df08354356033820b0a7a060a866c50f0ae5432e2aa8398a193444421850c78c36184c79a50c599ca430e8d58e68a1571bd423e50918416025c2a48f0ca1130fb48744ef39de6339283ec52906f1)))) (q (q (ReplayFast.packedGroup 6 0x1dec6f68853200e086e1d5902681131dec6f680311b02022410d903b1e5e3cf40a5819d034e3dc47d28fe10aa21f2c3e88e5d1d82025c0968e79206e471c37d900705d60d4414887e50106405c26d87550fdd3cbe3bd8ded1b0214940ba817306423cb47608f331ee206847f08fa503c23cba799c07f1c113cbe7968ec11b020a1c18882c1206e1bec1744f2d8ef637b40968fe1052a39e210dc77b1bda00c46c081a5035a06ac7b88fe11f4a3cf410d808300fe01ec80b8ec11cba04b404b84db1cf21fbc14a877502de072c052421b83d61f94274817502e60a1c0f0821b06220afc0c841eb83d60a3c0b74f2b876e0de278ec6f720893c562ae81949e2705d40b9828f1e2307841884f038ef637b47818f0f9e7a069c0778fa49e1b1dec6f68f09874a409a781c77b1bda3f847818f71034a06847d2903b03da398a781c77b1bda36047838f031f493c1e0fb81ed02e6455427484eb050e1f9410d801b0326072415f83109e0706b481d85250fa205d476082951c7f04b473c41f7851e07da3bdc0eb0ef5224630d83a30ae51dee8138e29206e03c47d2877b112238fc04a839b077a0f0c1e39017200e40ec30d853b027138fe3bd8e2901e23e940258049200e3cf410081cf1e0522460788fa500b601dc03a8071202e3dc48488e5c8ef703c47d28e29206e3f843bd804b0786025402d807700ea01c480b8f711cba068c04b903b11221bec8cd477b81e23e947148e3f1d82401c1a8803d07da3c1c0728e5d012e0194784807700ea405c7b8839d0ef53c2671f8ec11c5203c47d291f7012a39e402480f71e7a052c0e7874f0ee602a2783d03701e23e941cd83bd078e405c81d806d0c361dda71fce29206e03c47d29181200e38fc1cd83c7204e40ec1f687a10c3638ba782c805085938fe71490372302401c0788fa522f6012479e82011c7e073c8138f0387da10244e04eff87da281277dd0f320fe15ca77ac03b039e43b2777c1371c513b4629781749d9709a419e82d69d93094c88c85769d13123c2364e8580920252735c0c10811162602485889cc714940b94e43a14e21042b94e3f8352066c81d8e3d9ee238de3e88fe083ef07dc0b74e0b80920802704c5510a4a37f68e6819502ea41a40b94df38a6205d25fac3070405257e2988172910f07b40b9485582c63cf23f9c1cb03da3cf40cf88228f8b01240b747a3898647f233dd1c7200d13968fd836a89bb010c8f7816289af14f43d1440fa11e02a2159c53d034a060a13cc76b0ed2429c82d816321da060c8d1831b04f206e419887b90f8a0aca204c4090926103a23ec54900de083477942938a1e489c3d0422f8a760e8c89487f121de201441f9164830f08bc7664139a22e1e8207ac1391c7a04e414983c31c6e0f1c71f800d01ea0e6c03a80eb1be60fb43d087e7100a45bc216413981ea04e403a80eb0aa206541048293078a0f1c1cd800d030e01a47818e09012e0fb401e847c830f04e41498561110d04e607a829307361fcc1bf806909ca469c07581391e72382c2a2809722521fc48b680cf041238ec20c4139801a1fcc0348293073614ec89490ef107e1fc442a916d0fde139407a80eb06fe0a2473183c3236e19ec721895f030e14ec07584d709ba143c6fe8ce117ea04e4783467b81d603c433d4e6380d20e6c29d91290fe245b407580f11dc2382404b8e67019e3cac1048e3a8cf7186c7238dff1c76025c33d44e5801a390c149839b0fe6398c1e18e6b1e0a01a42728e7d01d6382a73ec03d07da1dda43ac4cd0f9a209a3bbc42d1006200484590ef0eed13960068e4305260e6c07a80750fe6398c1e18e6b1dc63c1403490c70aae3cec07581951c16082404b803d07da033c27290f30a3221d479b4e6b80d214ec89487f1100a39ac73e842c9d07135c6fe4e7d81d6440a735c61b1db1100e201837c9cc7398c7944e6780d2136c107920a9ccb03ec8594e638fe60a4c03480f500ea0e6c29d91290fe245b4731855701d6065410480cf012e3802731c37f0831391e30d860f1dcd390e3f9837f01ea01d476f84189c0b09a414f48818ab606523f9c0f505260e6c0068e43077a1fcc44380eb1c0a1e841f687e7100a46d403a8edf01da3c4c702860f1101390e7878293001a03d4721807501d6157491a819504121fcc4438e091d12025c3d08065242e1f8a721cef101ea01d42ae819504120a4c1dc80f1073600340758e431e0a3b8c705803d07da391c30185f50e923cea723cf35218e10b440188012116214487984d709aa178a721c29307360034721861b1dde440c7018e009c873b6c6ff80970f4200f41f68e629c83071c2834e39892e127420d4e31908215ba6fec20f0bc52fce27985ce910f221c78883c71e1d221e1de83bf1e5122063d083ed1c5d03d607a8e31001a0a4c07888871c7238cc1cd8bf31bfa38fc1e28e3719ca1fc4402842d07da22026fec39b17e6068c67290c521de0aac41f85771c6a1b2c1744bf38c3618643098e3f1c8239247218e470dee38d2443ce3307360efc1dc8e3f1c6e14f40d1861b219a210484587a1110303ac6f940f581e20a4c1cd800d110e01a407a8ec51d9e0f1c1e18ed11d9214ec30d850f225243bc41f8187a40215ba07ac88700d20a4c1cd8ce50fee477c2a480f50416061c08b888700d20a4c1cd8ce50fee477c2a480f50416) (ReplayFast.packedGroup 6 0x13b40ba41e79fc21dec6f681ad0c0e02242fa81e6881f1edc12941f78ef637b402e85a11e7a07dc2078e288b4314ec1d385a083cf0ae415f80890aae1dec6f6805d032a006c0088083202e0e9c29d81e71e7a168601a83678a2242220f3cd8106ce103c71481f703cd103e29d877b1bda0e9c881436782de05cc14784eb03d7072418841e38112155c72e877b1bda36041118367032a064c00d801103c618bc81d81ab1fc23cf415f82b903d60c440f083b78b4207220f1c0890446155c0ca8083202e064c3bd8ded1b020edc2758605067e382481d867b0a4a148c79e9007006a3f8415c825f0396078c8138e2907da025c20791149c1302241118557032a00440c9877b1bda36040d58fe11e7a0ae40f58f1104bd0ede04482230aae065400881930ef637b46c083b7207606ac7f08f3d057e0ae478943b79d0602221b3c0890446155c72e8367207646f43178083202e19ec1db876b214e3824741cf3921f53826044862f0ef637b428485251e7a00d487681cb04bd19ee3bd8ded07360e84862858c86cf39743bd8ded06ce21441dbc77b1bda01748cc8e29076e3cf401a808e876f360402783b686cf1dec6f68e5d00ba1dec6f6876921de02241118557032a020c80b83a72481022681f808906ce40ec7048e831e7a19ec28885371e5519ee8b68ec11c1219ec714903f06ce40ec29b80890ef637b4423917d22e9466e28885370c22390c77a519980620174047517f81f60a540874e8386ce40ec81f8e83233245f44238e09207e0d9c81d8537011243342b990070a12143402b917ea33345b47608e090cf638a481f8367207614dc044877b1bda45d68ba805b00c2018c7b89017204e183c09c9007206e118c1da887ea2eb38243bd8ded0cf638a40188089011d45b6704877b1bda19ec71480310112017c0478fe122da3cf41b3903b0ed6422c33d8e29204e1e8480380570ef637b481f80891c12017c847850d208214248ba518980a60a74768516f8a6245ba8bfcfe1208245d614b8174a2df015c906516d8ef637b402f8e090cf638a481f836720760224288908f204d4596018808ea27b211c855d17d011d423e01885370c1e422689e808e9c130d9c81d845f8ef621446f6445d88be1174251467b86ce40ec3bd8ded0cf621461d790268cf70d9c81d867b1e7a144481f853701123824428917d108e3cae2b98e838c1e409a704c77b1bda01740708e5c90a33824044877b011e37b233dce0901121dec6f680e11cba017404780e11cba40fc1b3903b0a6e02243b4917d0cf621444238fa50c223a0c2b9467b8ef637b402e804f06ce40ec81f876920b619ec7b88f0784260aca0f3c1e7062138263bd8ded006604dc73c467b9b020ede7838fe0870714dc1c143678ef637b41db90171e1240fc1db901706ce3e94044867b08fa3dc233dc67b200e40fc1db90170a821dec6f690890112360403d8e091e7a00d48874e0980ae382271ec055231119ee81f83b7202e15043bd8ded011200dc88743b78ef637b41db805f00c238f476043b7a156409c3bd8ded0cf63cac0178035006e3cf48038525076e483233dc77b1bda0eac33d90369e570d9c7d2903f204e184c044877b1bda023c3b5876d21162014795908f1c513cae795805300aa3cf488a90069e5710b41f083ed200e148c795515d8a864662847c0e121130d9c7d2903f0ef637b472e805d041e42243bc80cf012e38a409b8e5d1fc21dec6f6903f06ce3e94844905b211e3dc43e88f36a1133f8489c877b1bda017404487692112023a10dc77b043637b289cc77b1bda00bc01a80331e7a39e488cc525222f0a540ba508f8a8620da3e5c51d21e513962a18031211d0d9e81b836709ca3cf4813839b0ef637b40778e2900621f2c044903f011e1dac84591152272401a88ac51d22fd13963bd8ded01de38a40449089222a409c88b900721121394292877b1bda03bc71480310f9602241f6808f0ed60974845858b21e6146482286e92081445e84484e50a4a03bc7148089207e1dec6f69117223244e61db9017223b1504881511984ba163288bd08901de38a4044877b1bda445629a854f202e440e018910ea1cb0f642d147e58a9e1632272c52502e6004427287e51ee1431e13482d689cb14940b980531cf2015c80381710ef637b40778e2900623f8414882971c6e410480b8519088a13923e5c77b1bda018402e8f710f963972862c523200d42ae71b8e78a123150c030908f8426023c787d11f03053c0e2a0910e86cf3c5c8224089a07e1dec6f680891e0640ec84483671c52013c787508985223f8279cd0370df63f821b3cf0320761dec6f683671f4a06840d38f711fc23cf43e880531e6f38fc76043679e0640ec01780110ef637b43f28f71033a3cf47f0805700a6401c73c8e37202e409c1f68ce50fde40dc84586fb06ce0bac222829720813cd62a786fb0776163a71bc77b1bda04b4760916b206d1f962a8877b1bda360471b8ec1025a3f8473c90370fca1bec8ff4f0380221dec6f681a5035a06ac7b88fe11f4a3cf402b8053009e401c73c8e29075a3c0c80b80631e6a3b0416281910412088472e809723653cd63bd812d1bd93c0e3bd8ded1fc206947b89235025a3b023aad24d2081022681f8f031c521d5404442918ef637b481b86fb05223cbe78490168eab1dec0468dec8523)) (q (ReplayFast.packedGroup 6 0x1e7438c4f39868e3cde830871a8ef71dec1fc4283863a0a0c38c4f2f8f8e1e32796c1930efe17f420c4f2b8aae064a78ec5f3068208cc03d82369e2741443954813833a3d3a3b2c8130eca0a1243ec7df10f93c4682c87189e1b1a2c3944f098a5605d2777c6610da13b4e1ca85069d8301ec01644c99022132273cc5cb1cbb03041014e3f8102427271bd15303b138a619d872910c7414c0a4428390c60a0a6f6d0590fc1360618581fe9aff0c1c0ff4897895e197438c48558ec2225a428c6950e5120de19a880d8d1a1ca23f9c27b0d391f4e2a881928f3b1d84444477b8fa622323bac52f02e11d5644487610da9174e0fe81c30b9d1356029816e85f7044434082d685a314940b842cb82e205bc274801103290a4628e8ef484eb1494116c04902e5079e1df91aa83c7148c2e94197886e065a07ec0fd04e905fe29e80610566079c8d1408982fe022420981e283cf098c19882190f660bea0f1d017011205fc0c38f710a9208b43bd8ded03ce3cf401a81e2845b05fc04484131e1a405a0f3c17f01121dec6f681e708263cba0f3c08902fe079c209901683cf1dec6f681e71cf200cc044817f030e3dc42a481e383c6443a10dc4451da5079e0f3903b00a644647f041e79fc202240bf81871ee215243bd8ded03c6079c14a91c51cf1079e1168ec103ce39e4760808902fe061c7b885490ef637b403081e3043605d4168916884371dec6f6803323f60b2a0f3c1e70ef637b4044817f030e3dc403081e300a603ec0ba8509043642c2116c77b1bda02240bf81871ee201840f1812d1cf2014c11641e78ef637b4044817f030e3dc403081e3002201f403c90171d82079c81d83a71fc23cb4116c1750a121e7410dc6cb05d5079e0bf80791d8200442928f2d02e9078e0bf80890ef637b40c38f71033a078c79e418780f6061a0f1c0890ef637b40d281a11fc240ec7d28525045905fe3bd8ded03c63dc40f3817f033a1d540298f3c82ff3f8410d877b1bda397402e8291200e00dc047917d108e1da482d81e31ee205fc8d182ab09aa40ec28785750d960b947f0821b0ef637b472e805d0522401c01b808f0ed6429c0f38277052a215226ac1e31ee21dec6f68e5d00ba086c1489007006e023c3b4905b02fe468c1558fe10ed6429c0f3879b1e3a3cf4173851d04ee058a0bfcfe104361dec6f68e5d00ba0a448038037011e1dac85381e703c63dc426a853d20761e6c79e816304ee05fc78e82e682ff13543bd8ded0522401c01b821b1cba0174047876b214e3f840f381e31ee214f481d879b1e7a43b40e5876920b60224155817f0412082c7d2862f04bd086e148821b200d1d560f381e31ee21dec6f6819d034a3cf47f0911920750a461488e29026e079a148c7552076079c02a87f303c63dc43bd8ded034a397404b803100ba0ddc1f087750ed60a423bac77b1bda00c43ba80a68fe7078c7b8877b1bda1d5481d81a51cba0e6c8cc876921de40dc1da8d808eab1d540f3c1e71fc11e96027817288bf1f541a541e79cf2079c81b4279a14a058a0f3c77b1bda04b472e81e720761e947d2877b1bda00cc02e81e31ee2069422f808f0ed2416c0a6853d2346471480b902701120aac3b590a7211635fc760808108c604a48658015076a401c406850f06d638a413c84450fe63cf4820852f02e51e960f18f710ef637b40d280331cba017486a87a522fa0a46428808e83cf1dec6f6803303c63dc472e805d03ce3cf40ce8e37202e15241488fa51d1a1e948be8f09011d0a463bd8ded1c6e405c0f18f7103ce3cf40ce80331cba0174786808f05220224317876921de078c7b888371b03339480b4837a06e1bec1dd859083cf022429281e71f4a08b63178d8083cf1494044854b0ef637b401981e31ee2397402e81a11c6e405c81b85490df620dc2c787a5073642aa0f1c77b1bda08b481d8fe10fa23b0471f822d20763f840f18fa50ef637b43cd8f3d034e079a3cdc05322311d568e3903683cf08b481d8fe12272079c3bd8ded1cba01743aa879b22fa023c1cd8f1d0b211d5604481e7045a40ec7f087552082146c0f18fa51dea3bba741c04f01e5360678e90fa8eab148437890fa89bb065483491cc85971424298852f0eaa401a116c0890aae08b442e8fe0845b1dec6f68f3708be1dec6f681e31f4a06b472e80890aae01746c08e8300fe03ec0ca91cd045a08a416583111e263cf401a85111e22023c3b590a709ba058c803827721653c4e029829b064a05ba741c45f0ef637b472e81e31f4a01747608e831e263cac0178035006e3cf46f990069e571dec6f68e5d00ba078c7d2845f035a023c3b590a71e563cf40fb8eee9e57117c3bd8ded1cba01740f18fa51d823a0c78980890aae014c0b7810f064a00740ca813720e93c4e820850d0ef637b40d682771e721dac8538f2b02c63c4a795c77b1e5637b279cc77b1bda023c795c0351e273cb479e4e839d060a647f04e839cba078c7d291891e7a3c44741810e9e231dec6f681ad009a0154714900703ee0eb43cd917d23313a0e0448557003a03f40ca91cd045a0b5c14c82eb0dda4112704c05106ed19ee1da920c83ef144477a41e79cba078c7d2808903ce40ec316904483cf1dec6f681ad0c0e02242ab805d1b023f840f38193241e47341168229202e007400885a11e7a07dc188828704ea) (q (ReplayFast.packedGroup 6 0x5a410052f3a4f2438a978d06d225d4bbe82b83448ca3194428352ed9b723d44975c07503214ba617c8216a5cf026c0e44287850e0c42972c4af0b621c6a971c3210966031c0a0829504014b862ff8506a5bf1acc28352dd842606ca96dc74121254b663548848a5af1f7c1a452d5897e0522969c32d029139761928e5c910f013c44352d1823a12fc0a351b38b5e46ca967c1bf209d4b361c78418a597141c962818b05a94b261858204a58f19648f252c58d461ab428345e78bce17b428352c38986106a2f7c38b08dd17a62f485ef0a0d39f61ce8e7ca1a31c2c868529987464a62960c6370e8949f629e927ca44b0c64912438387460e0a149c3a30525224629d889082730ea409c44d78752135a272c06709c946fe1d191bea42b14b490a50278672409a8d7c3d7235d41ae25b906a88cb14dc232529d8a1a4a7294dc51b253549662a89258828b12fc0a24e7984ba39e28cdc1a9233516860d585a09e0f0184783511580764452746c0671d191eee1ab87ba88730d5c21c475782a21d5a133c15104cd1ca6260872890a30cd442846a5898e1a923e5c0430f9505c62978170a07f12bc81f41e38a9e078a10dc04104354afe03991428cf7015433d50d58a4a05d2416c1a321a90b3e2a882ce80db01b441650638632418a95ed07121d5257e02b895e90ff020c43f417780ae05da95dc33b20aa41442608729028e1a04088846ca57312a421284cea56f1304441888f20aa41443ef81492372083c85a472986761ca2428c4bd10a14ad635186ad244d48561ba84b324294ace25c84cca35f46bc20352b1a3e24abe3a69092a55b0c8405e9069092a0502955c11709a54aa664984a288b311640a352a7897e04640a352a5899a3b068678728813308cc11b80991d8136061908d8105414a8e18c88968d4b17f43528736a26f01ec89b52a180aa3dc23b3c767029145361a085f30e711006352914c87ff01248da42b787fe100425142b5856e0bd415a42b380c20aca94fc05506f911962858464a53b14e43668574a53709f40b1529980de0e0a948d08b2521460e8c181829b37366c0c150818a3a4202779c06f1de54206021908090b301bc42c529780861474876512d804244b2840d0f3210243b2779c5491de54a56070841a880714a40288402a52701841bd51e38062478a948c50f21e5425684a871aa51b013c94652698a3e1bdc934475b80ae46d2336c75b0cd94a3e31a855124b54a3629581fb02e51f9631a851f0fc946d60f791b48edb029c846876ca517153c923c523248d4a2628e80430f2f1e5c87652878192105a942c19d011d4a0e03f82c503214a062608148a4ff224c879527d8a1606942b9527b8ade41fc3d05279a0ae0d2278ac0831e2949de3eb8344a11f0ebc28881ab211d49d63d787daa4e713043ce905321c549c606b80f2a23b0e9488e5213841a484c8ae526f8d4e11a21c4c54907110a46021851d24de0a422bcc0670af149be84090f2a4db07dc207c40f0f3149ae1ad8414a4d318cc2c552678bea08ca932c20b1375498e0728416a3c706848f1526181b203ca92fc613085949760fe85d49c531304714525b8a3e163284cd0990ba14966378858a8b43018c2d0525780de0dea733c0971ccd07de0d481f6a4ab018c1c352538b324482928c16703f9493e222827d13c149363d087e7100a0fb41d4842ca49713cc2eb524980be023a923c3c10df6163a054c0970151490e03186170a1606b41d3853b211148fe20980f2a47b446c0474a7b87ee29ea91dc08701e5213e42790a921e548de06c8236a46712ec807522f841e094a3dac20d0a86018412987b5030548b623082d680d70554035522b86b6107a88fd11f011d48a619683489c8706a47218822828b04640a24171852e05c2913c5c10b8e141a912c4ab243f41cc38d521d86520ac41a487c70fb1167e388859f094548660e28236901b12e440690cf0999485e25b84b91791203619a880ca42b14b471e920d242303140a0520b893a1264236500f8292077e84d84cc83b7077c17881da9feb414482a833b237205242ed80c9083d07c626181f1083d377e7fa8ddf0742403a904c3ab075237aa802cff91baa0ebc802520581ae0e5c20c5201886e112a8f5c317048247aa8ffc34104731a9c262873a846b08e41838234a3eb1d043538e06a3e31a9c42448218952425441051ef847e47ae0dc81dca3cf17cc8f351e98e52215477751e786821cf25f7c65f0cc22fba8f0c7b1042947762ad8192a3b312ac3f051d3887a04128e7c3970cf1472e03d8190a38b483c20c5119a23222228dec5dd23730cec260872aa36f0c6c0ae8284a36b14ac0b951a589ea46928d9c4b10e35428606490a08f571a743d581d8a36314ac0b851ad8d521cea8d5c17b04290a06126815d03b20be414051758372220c44587b10f5e1d8c10b81d9033e187a406c4b9101945b62588820a28b1d042f99156a27317d406c841aa233203c225510387be034c04f50c583124512855c6b30d7241162e485c30a0d3c3625e8f0ca0830cbc394503f863a199c38c480b886e1a2c225880b0e51405e05c9016a07706fc12b80d90c060d0411b503784a20d1a813c5dd0e55405e058802ca00f09a41514fe18932102a7d2c4071ee314a49064f4fa0e21c6279ec681106f044416c479d898220da368c4af0da2) (ReplayFast.packedGroup 6 0x513aa2ac38b079d514e18e91b2a8a313a43025435a86a1f52a27c32f069151363ea90511e19512e3c3889aa89304640985447897e3122a22c5db04754dee19f937aa887153c283460186161802990c33f2641510681f8c3a876f098c5ae422b84560edaa1fc087026942662939098a87b0cb41a2543b83fa50e62959432a86f07fc02790d4a86b41549405433809205d2a18d05520a20bec18590a0a85f149410050a186764282a16d03f15214b4619992d09da306ac7ee4df380ae37ca337c20303fe013c768404d809e013414f466b872a157a26cc66f09b219aaa15c31703b14b862fc92e0883f166c20f54298546014c1505427826e4fcaa12c4c10676051a940c33b2501508e290867509ea162aa10c34920ae4e32a0fc5f523f950762dc8c1aa8370f5c301841aa833071405ac0b52351505e292852105494e162619384a82b041c0a054138bb6032411a54118bea08d28e2d1c50469503e27d84f30d89503629385d082db04340b682a4a6bb4d7439546018e5e18029ffc15702aa08ca06dc0db27fd502e3b1861e9e5f3cbc1584863a3720cec2608862a8130a7c9f78172a80f14ac2e8540584d219cc33892caa3af1c448eb460184520b522fdc5fb0c02141aa01c51f0b16500627985d0a7ff08d490c818900594bfe38792fe876f026c1db4893912644529fec6570ea14846259832324214fee21e84a2a7f30c5c1a553f78f1a1e140984ed3883610641ee8ed2a7eb41b42598972a7e74fbc3d2829ea7e3416444b42fb89820cec82a905105f546b619f91aca7df0a7c29782a2a7db1a0423953eba542428a9f4c47f1fa9454e8a9871ca7cf0a84188815b036e07629f2c8410ae14f8e150852b262d111e1b1844709160fe29f0cf7b1f06183c7bf53df9e1a226c3c892a6a7bb0cbc1a553db80f2048a9ecc1b903ad4f5e35482d6a7ab0fac3e541eb8ab21b0204ec4a1013a0f740f553b78a964eda6d1c68f08b310dc25f84589027368c77188131b6d368e6d181a503563b129e9cdbb1eaa06747764da39b2e067c6d153d186fa20f402881fca72b0c840b39394a73b0c840b3939ca79f155c302473d898e1cf439d85f725bd4f362a8858aa79706b40d08f5aa793176c8dc53c7871a10629e2c5a50e294c6621d86a10ce24c629e1d0452626141a9e0c6030475458619d84c122c246e26ebc39f1bad414e19d90529bd736b46dd81a31bd54efe23f836320054ef623f8f9a9cdf36ec737812d1d391e263c487148b2b131c2ca53bb8c5a10629d5c32127554ee603981228b2b105c33c8594a76f153439f53b587164ece2618414a7630c2c0fe53af8cea0a9a9c0d3811b594eb628f852125f14eae0b4852105414ea62ed8418a74f153436053718bb64dc2428c4bf0676214408e916085170a2c18853a58642059c086829ea74705ec6d253a184d21aa416a539f8b5e2eb29cec04503f91cb6340872ca73746e444d87912719414e0df82310b2603242ed905325014e661cd8574a0a7414c8dc45ff868217fa9cbc4bd204d4e5606181fca72717c499e539189860cfc35d9378a71f0cfc99f53839e564e0a9c6c4c121c54e2e03f81f0a713031c9c3c4b3232d4e16792846aa7071dfc8e58418a70336840cf8deaa6ef09a49a890690e1e4dda9bfc32906914d869b08b90a6fb0c6438c537b8d761cfa9bcc5f10e7d4d7e2ed935ea6ef09a4834833d0e224b2a9bac0c902854c362c383ce8bff17fc2fc930ca6e7172c10051eba3d60c5c3d69276a6e31a0439f536f87ba17dc2d1536d87160f2a9b5c2ad091205229b4cf470fa63dfa9b3c30704094d963868c5ca67f17c499f5363898e47f29b0ca3702f62bfa9afc0c923f94d7696b889ca6b70e2c20c42fb8e520bec0a3535982b24c429abc259037e0d042f9914d260e156c2c953558316164a850d1b921424a027d8c3f71f613f862478fe0a6a71c440e18310a6a30c840b4867305410ab682a87b1055a1a729a7c5db269b03243d1534b8bb618fa9a4c30505fa0a8a990c6a926414d1e2d8934583720762985c0c7261504ae0958140a68719c4151534182d219cc152533f898e1cf299ec74122ad4b6682b8146a55f4b6495740dda0b21c6a06dc0dd01b5419e1359066a677161433987008da319743685211821a4842796d1cb1e594ce632a8718a66f191c366866ca66b19d4150533380fe06528f0d1e10fa94cc633a82a2a10f421c2df512d8216043401650d3867e09a42c3874121a6455c354930f0f4e17942f582d505ae44b4890802b02494cbe2478140a65b415c0a1532b865a4ca697792a6a64f0cb493c92a6a64b111488045ef88ea17ba991c17b1e8d4c86263873aa63f12948364e4186160c04720531d86160c04150522b86ba48aa5c3c119170d4c6e257871aa63309b4329466d8cda086a98bc2a10546014c0b948df91be238c2834997932e266c28353158b622a12869c26d0ce2434a82ec6a720b94c4e1ee85a2a62309ac016530f8ce61bf2986c32120ce41dc1368506855b08541568142a61712cc0a052df8d724b7a983c233260e08da720d0771c820c42981c32b26054c260bc82b4a60f01ec8e650ab8be2131c19f90ab0e7d4c1609b8200a6070ca455d53018682425a97fc26d06214bf61ac835b07914bee27684e90d894be696482a6a5ef0c4483b81c30a0d49ae1ae926aa5eb))))) (q (q (q (ReplayFast.packedGroup 6 0x4342a69d4d31a19536624d84a10829466e1d7919aa9af0234099438d871a157aa6ac3ad1fe5534e63581ad1a593d6637582a29d9f3b3c7ac54d18956129c4c353dd86324f72a67c52b0bad53368b78408a93f0c8c8969359293d532e2ae9226a9930cec91954c7827641b489654c586ea18fa8cac527232a175aa61c5210a4a0a82a60c4ab094e2ef23ffc7ff0fb948ae02b922aa97f12a4253896a9f9f123c7e752a589724a929e5cee11e9a06746da4ecfa7963b3c0d18da49d9f4f2c6e24da986464d6415182a102a644b26cececf1b52066c6ce4ecf834e06847674199833211a2a5ec337051d52ee05d802ca9730cdc4e654b78a5608b2925c4e9249552d602583789e5b01ec79652f786424bdaa59c2fd0e7d3ec67d88fc6a9632d8c9688bc6a95f0cdc56254ada01a40641d38ddc9e5b131c7968881067e1cfa901d20308290dd62948374a957011c15354a9867e1acca2d54a787ee29e284dd09b028d0a3e25d81df028d0a1e14782869c5b1c341348e2ca75f4ebca53819f03563692a53cd99034a3b1a9d7cef71eb606746e24f299e524ebc0cf81ab1b514ebe6ce81a51d9d3ca67948de3033a3da297cc52d0ce948ae190805100aa4be289bc5370ae53d667a38daf034a3dfa41dc83d054d150e18b831911d5124e255937c84d712ac2548bb08137026c19187410be2131c303883b23fa48ac9d786390836106424983df04b609743bf918d05d244dc135912d071e01dc45f82e901de3d642a153af907617c43a0809b275d528e82a90e2a7e70c8c988d07726220c429d7c2e9098e106c1ef8493083248ac1919137275e050405e826aa75f44b403b813701e509ae19184c702824fcc05b830504d609b439f802d0ab24814362533589ea13a433a513782a6056489b483b90764cd499cc5cb27113f3e24984149e9f0c647a74f599eb2370c0d28fcea66b20ec81d809b09d603249199331260b0cdc1998ab2a26f140c2789334907720ec19380c9064617c4263870d01c2035c069926b226e48441eb84b30816101c25181411ee2042c89693b50a061102978d339054544de2759232a01f4a8c7e8c31920e53f0e82c916c9c3312ec1968766907703a441d45439eb23f4470c8fc31f9e3ecc2a18138907717c426383230e1a41dc06c80e101ae034c935912d0282129441d4e6da4f2052241dc5f1098e1cfc04d91370d020c8c06487410282124c20a918d10764cc432694a293f30cdc919483b8e820ba2326cf7d1eb208347e844eb895612a404ec4a71821026e2f884c7067e0c8c38682690622026c275809d08360f7412e825b0391027604d84eb098e17c49158741067e1cfc4fc86b90d660c8c386907704d20c4404e810b01b619340e492df208a05a4982464d813627e419f84c70be21d0404e810b0e7e1acc9c8844107ba20ea04ec4eb098e17c4915833f0e7e1ae435983230e1a41dc13483110c9a0b1c11a809d26a6411496f8169017a0802275c3df1cd902760e484eb201d026e191870d067e09a41888741098e27e404d809d01ae4bc204dc3230e1a0cfc1348311013617c4263873f0d6641dc32693af059217c426380bd01ae49aca4fc141005a1244082409d81b217c4263833f0e7e1acc9c8874106461c34134831113f24ebc08584410136072404e883b827620ea9d7c2690646403c27580d925cd403e0b993ae93f30c8c08689f91cda124c05b81409cdb17c4263841a93f300642f884c7067e1cfc35c86b306461c3483b80e913f24114061c167018608024fcc0e901ca1d049c883230be2131c19f873f04d20434326847905921acc00a84410d021c341888e6d01b2032400981c9013a20ec25293312946403c11f89ff1402527c4fc500f94de12fc19b900ea9472b3ca518ad0a66312ec196900e8c9b0a8c32693309cdb3a5c6da812d1cd94bc6085813b25e1529640884d0a6634fbc99854a3958e1b44a50ca47063e2b42a4fc31f0da142868289055037e095c19e90a084230cdc1085049a092409aa4ec337254d526e11f949aa817502c44c549b8372085aa4cc95f236251868aa8408a27f43ec2a5913e842341543e1869d028608441585079a0f21c6a5c3c117170d41ee28f907a8cef14bc33b545fa8c2517c5a554618cbe51829cfc52f0cf939465e5939f179d38d623c8f9a8ca341b432884a29b2338d472881ab1b21525e0ac8029003e049416e549582ba3682a49d0611109215642a86d2a6170c949855491834a3d52a47c2eb1f0952360a0918903f950c619e9430a85b50b4550548ba35e1742a44c0ff2165521e02981fca90b0c541a5548386321c6aa40c43b094551fe350843b08d150765ae941d162d43fe2ac90fea8fb0424900547b86660cec5c9547983720c6c3dc547789621f8272ec5cb1cb91c7618e871ca7bf0cec9ef547581860502a39d059236551c63d687b904f60762a37d07b0b325142a0ec26305062eda98ad315183e2a842d98c54a62b50742d79314a83b507454e546da0ae4dfaa35c1fd0b3251a629585cea8cf0cfc263945d0bee1cfaa32c6a90e7d518e0ad85a50401518632e8b368c9f193c33b545f8cc230e2a2ec4c70a0e4b7c2fe873ea8430ceca10521d862a045c90e545b84e20b52271c48f09c54d76197935c887f10fc329521d84c64872a2cd05520a24282141c667095e04241415457862a) (ReplayFast.packedGroup 6 0x1c342ad82c70d8155ce3f7908b2b1955b610d87e321de55b42ad8ce51a0155b6387870d0d7e1b0422882c70a923402433d58f0ae519a65088a070cce27721b2c50f0c8e1b342b788412116219cab6836b06ca19a4ab98c76ab231c443868223279d563e63f81a51a1556366c58d472ae2332a88bc053222d562e6bc86cd1b15562637c8d2cab0f1c3c33a55859a1606846915583841a273aaa2c57f0a0d16261cd85892b061d4caa29585074a0e8469c558598e20e7463655458b120e6cac187532a8a31bc69b83ab1a91560e1cd916f2b03128424a8407251a1012883d10718e20e9c6a445898b1201c424d95450942105aaaecd4b1a7a0e746ac5545873655748b99544aaff0c3c181816f02ea14ac1015579a2f647dc082555daaba551c1cd957922de34f2aacd54702a614c49638d0112be345c0d09558a083128424a875b2082102aabcd55d07360ebcabc4c9d8d961c3c3868d3b2ac232746a255618d961b3469295611a8555f68b78d40aaf7165c30485beaaf345bc69c5545aaba0e6caa2555daaba0ea41d6839b22e631c2aaed5472aba31d41cd9172aa8f054c29294428ab31c3c38685592a8d48b6907922d10fd55de83f821aaaeb18542b988412116539c65e812d19a14c966968d251a6632ec30a9324a9cf00dc72252c78e221c3c1ad94e68b77212c96385baaae716ac00291e4a493186c3078d1ca2ff1c3c386855b0d7d33361d68cff0cee341c7828d09253a2104423908b22fa3332782c70f0e1a1b9c64e4ccd806e086c65c8053052a043c07d924919992246a9c85551a0a184424d835902a614c424a8711094243fc68483af19fe19dc1da8d070ea64a741f083839e0a210a02bccfd0cee341c28683a700c654e402b83831122341441f88470aa643bc8be8d0900da023c666803322fe32e20f5c70f0e1a07aaab8c39f043555863879560a80f186c6384c9d8ab2118435f41fb8e22022464e81fb280d55bea9c853106b2054ca9d850d1ad555b628783ad23d955ae6a886cd1aa554eeab583af0ae6186ca9d556b8e22128424d84951a2635246af90ff0aaa35846ae86cd0c2215c28aec3ad1a7120b6689882d22ba35746a48413195919de38782970de619da9cfc70f052e4e7aab3d5672a720184688956d2ad6347aab6c50d253a34842a98d1d0706344aab5c5310e1e55a614b867caacf54e4030883f21de559c68e855524823442ab3cf07194a211c8be8061011e00c40708c88a44315cc910884eaacb1da48be90ef108e15242bb84510d961b0aab1c6f90c89558614b8676aabf15546a5555d87563562aadc60d24255566a9c85551ae6072c0308d172426184c6ac55498c565522aabc70f0e1a1afc36084510556430aaaac68b1b19430e8618548a8871c44387835b2885467e1d38063233d554e38884a1093612546a28d372aa30d6c87f554f806200cc641554d9a5e552431b8d349de71c44386860504123bcaaa5c3f721e5552638881ef280d551e23086c8aa8b45bc63655438a1618242b855418e1a1d0aa9fcd3b0752355aa9ed53d07460ea469b553d9a920e7c69c553b8c1e34442aa8d1caa731c44387815306b214c4283553599ee349429e9535219954de29d853d19f554d630d8d28a4ff143c2868d4288670fac28a927f086554ce03381a30416460aa98c4250b5e4252a97c50f073e453aa96c53d0ae954ae1ce83eb0a2a44a400090f2aa53152c316858ca30714f48c15527865a0c54131834504221f52a85d2b307fa4dfa178c32f0956542a10cc32b04920d2c1788218aa4b177486850dd865a12ec86e5523863e16c484a45ff8e1a17faa90c4bb2129547e08b93f721c5059628e8164aa3b01cc8fb551b817e1022942c2ab20b639a2893c035250941060f6895e909f01840d0808e8a931524893483987ee00f44278838899312e42649040aa331b7437186e51fa9433e25d84cf219e1ca2a8bcdc71df206747ae4ec19b8e3e040d38ef886db12e4760416582ca0db2a8ac0750329544e0778408aa2316bc82152bd862a093c2d892bcaa1f045c199828ea86b50d41a6550d849e4fe2a85c3192a134acc96bd2d710613cde18c824f0b623cdc9fc55078c4254163b1882aa94b0d24a5287dcaa070c541a45501896e133288cd03f0cce4462a7fc07b217d3ef67de8418a9fb0ce495254fb90de1a6a9d0c4a7095628a2960c2df2741434e16f90d2a5371bb496044d78346135a92cc03f253545d62909258887f09cc21f417f834a05fa858c06f21613fd6123917481334ffc04c480b89823fd225ec4bd10150a0618d82808eef0e743bb53cb80f2450a438c06f10e142562559094a3d30cbc8f44d9d9b3a4f2aa7cc33b1e254ade19592b69e2712e478984cc8733118c1cc52038986480aa6ed4dd0999532e1ad8155299553de6e883a91bc538f61508e3d053d53d618f8718a9e70bf416b40dd863203727abcf57034236f2a78c49b082d53be19692a6a9db21fc20c54eb8936128420d54e9898611aa1ccc0810731426e84d84cea9cf157428342fb85f6220aa72c05106f13ef696183989b7f36f41cf8dbe9f6b3ed41d08fbca9c319cca7054e3a4560ddaa70c1690a654f0e28381c3278549de38d9059065e49da264c4c911353b0676084ce9e273c4c41254df89a253761fe834c850f204c1438d1718d2069467a54db865e)) (q (ReplayFast.packedGroup 6 0x27c0fd8d3d0a1614ec2c48d390c2a15cc41f958106fe128424d870d0d0612f467c8693830e105a2adc1fb06fe0f3402483c9013e34f4285853b0b1234e430a8573107e43bc2d295810e221c3c181870d061a05d42ad8d452ac201b466884bd0d0633e48dd91210aae230c462885d1eb21912341d0ef20b60d4c0a68e690a921a4c34a8751148616ac510455b813e07ec69e850b1a721c4438781530d06141c2ad855319f24a646a0468386fe07ec1e4809f1a7a142c29d85891a7218542b9883f0b4a56041a9870f1192227c45a88c30b561d441f98c8d110e191436f88c50cae19d46a141fb813e56042c487110e1e054c29286830a3207ec6a2854d0a0e232445a85af11851a0e1bf87110e1e22bc283857d8a9653620fdc525013e34e42c487110e1e054c28c81fb0526182c30c8d411a1e152cac88ef319f107ee0a98589013e149428c8d392b021c3436581fb07e632344438d0f0c3228f49e6868d0d16430c67c451986fe351c19ac62d29b10a4e14988c32a8a28ea149c5870afa231428341fb8d961c44387870d116a141c19a8d46813f56041a985890e221c3c3868153013e01040fd85150526149428c83eb140a287c45a88b1144243cc28387e30a6a15fc2a5854d0afa287450d860b0b4e361c34187508a330a4c29281fb013e56042c481530a321c3c33a86f11a511466388870f1abe41342228e67145222dc2d785070afa289a149c1fb013e0104ac08589052614bc28c853b1152357c2228a29142a16bc88048a99c8a41fc4f645199ab235d41f5844514290a4e0fd8515013e0104ac083530b121c44387870d02a622a41498d5907d6287c45a88b1144243cc50d85a70a0e1f8c305853520b635cc3a891210aa634046bb86911cd10a4e45481fb2b020a4c1f5861514350a4e29d81fb0a2a027c020958106a61624388870f0e1a054c14988870a32324430483f71e06357450f88b5116228843f1908b0b4e141c42087510aa654bc3418d60852714ec45481fb013e0dfc2c4870f1a26185c50691010792111414948a983f614542d2809f008216243878607115214ec2b98519220221044438445211619147228d571abe1bac33a48a98c0e07ec28a809f008256041bf85890e1e054c6ac83eb140a22d487983cd0fce01244268173039647e42f38d728a33145429d85731082422c7228f03192107ee04f95810b121c4438781fb1ab614ac2e7860713be356429d9101088a355c149cd5f0cea1bac6b141fbab0216240a981fb0a3214bcac386cb05261c443878d671aca173c2bd8587115e141a149c4a10936125424f82930cef359c94692a88a33027c0fd837f0b1214642b083c9140e11146b54519813e07ecac0837f0b1227844548445140e22dc1e583c91b0a320a0fdc09f2b0216248f681fb13c222a428c8445140e22dc6c28d71190619da6c2c7110e1e054c946852b192a141c2be85ce93c3041c1818495014205020fdd58123da027c29d81fb07da04e450a861b0c1e111468f8d852a9235f20fdc09f23da48f4365853b0ac2041c1bf858906060c34454821b088a1b343f18a071452440487783cd0cbe181c30d89e103f63394151958d190e03b467a523d8b120a4ca979577115147b6387852f0cea1b2c37586ef1af20a4c6c1928d193d44f689094d893db14ec30a90cc915335f49468c9a8cef16244f6928d18ee018c01b923d23d90cd62be8742813f19dc8c4958106fe162404f8d5f066a31c4031803711523244aa58d59079a281c508865d227a54baaa5d1891abe1624388870f02a61494aa58d5b07ee399c826554b8a4a1c444ef85ce9ccf287c45a8a150a0e19742bf8a1c915346246af85192b020dfc2c48711061e1c3c1848153251a356c7338d131152149482683cb2a96232428385510a9633f41198d5d041a2762aa5c7110e1e358c37a95410afa141c45b865d118941365038a110cba355c50786f51ac522a61bf83531ab20f3429d8617140e22a45088a050ae619642d5904c9ccf56041bf8589110e07b429283cd142228142dc89be866b027c33b954b1a260cd40768c90866b027cac086771cce356c8c48d5f0a3216241fb8f03140a287c50a908b0cba0cd442083c72a5e3562aa5c053047a34a414a84d5017a55fa781c03d2a95399e0298711251a14ac8da85cf1922344c7338d5d0c52358a733c5891cce039465649df8c66358a04fc67713be027a664c5cf0c4e5362641c5250b121c443878153192e221c68d8c830a0e15442a58d03198711f46bd4c83915e0f1c6b349ed8a4a16243888c61192e00dc2e786271e0632624efc3ed07d6277c645928d1a5d277e88b82950a56135405e8c96813f19dc029958106fe16245028a15013e1e6c14a83cd09aa02f4078957e813f19dcac088b5143e1624502918900a60dfc388870f02a627b432e8667143a277c04f83cd0a4a551204fc8b5061e12840488da9015e039404f49ed8cee462469944bd86fe536219ad581143e12bc3868a21116a1624502837f0e221c3c24d8309061a127c0a983c90a4a1e6c28385510afe153416a8a1d08d227b432e8a17066a12f233bd5811982320c65d8a151986287c33b8cc90cba287437c8cca99070fac1f68cc7251a320aac3c52f2b0d565687787110e1e22bc283855b19ca33e2ac9c6f90d8d563e0d08d16aadb55b469e558d8e1e) (q (ReplayFast.packedGroup 6 0x469c884465786fe128424d886689b7560404f81fb019e0e146ac837f07fe357c25e80091ab614ec1a9858909b6135414a8d2889b7143c781908b108242a41fb8d5f198211145418969182216b440e85b10cae15ba25ec589251a14ac28c8d13035a068c6388d2919fa01248d391172afe35843418cc08013072c0fd80cf070a356428785891ab612f46ae85970c12002464883f7210e3c0a004c0cf1ab60e146ac84bd1aba165c1bf9581013e07ec1ff8d5f0a1e14ec1a9858903da344c0d681a318e234a467e91a71ac2191c3668465108220fc84591e521de086c004838700da136c660845119aa4f2c65644bd819e356c1bf9581013e07ec1c28d5907fe357c287853b0b1212f464881ed1a2606b40d1861718e234a467e91a70aae358442e86cd19aa15bc8ce806c897b033c6ad81cb03f60e146ac850f013e0dfc2c4830f09420c0c24d80a1007a0fdc78182030fce1a4c8468cfd034a31c407380a919590ffe28785890942126c29784bd1a2614644438d5b19220fdc78187e7109a05c40e5957b1aba1a4c67e81a507fd05c60b88d28897b06b41ffcc7121ae34a21c2c37f29b2033c1bf83850c5a358a1c2c7110a96128424d870d07fd033e0fd809f2b020dfc2c4871109421c3c24d870d02a612f41c285250a96141c00c8e630eee033c1ffc60501b2105a067c30f0606181c317862d04060ffc1f58d23019e32d40c3958501be31fa1ffc62f1a360ffc0c38d030342037c63b47778e22189c2e7438583f60e141f583ed0eee35c49468c948eef1ddc25e81fb070a0fb44ef4777897a07ec1c283eb07da1ddcac085890a3218c46b88c9703da221c07191550a5e32cc69782952ae619a23bbd58106fe128424d889f1ae2325c43389de870b12f40fd958106fe16241c2889f0eee35c445782891a2e032430c8be3079a037c6bc8c95118a230a457c89f1ae214542c495911a020ffc07188b519291dde1c2958106fe16243bb88af17c60f3407383fe916f1be43a248af897a0e143bb95912b02227c04f837f0942126c30a8d03034a31dc3bcc0e7082d1ddeac08385113e12f40fd837f0b120a240c388c90f421f8c3f390ef100a339421686151a050e1625e9581070a1ddc9468519192a22dc4648c808eef0e1430384bd03f6027c2c488af0c6227846b88d17192a033c65881871a02068406f8c74819f1454034842d0eee200c40080031096422c87787792a56033c26f823f0b7d278625e88af0c620e144efc37f0942126c20b88c9813e061c46489df19ea06b406f8c6693bf027c0d281a301be31a2464cc890346321a457c385097a027c1bf84a10936191434988af116e23240718c87034a039c63048c9994632040d280ed18c522de1bf84a109364a1a457c37f0942126c64a886781c6105a1c2c607097a07ec04f837f0b12128424d88af11920e14322869310ce35c46808515116b47ec7814867893612841bf84bd0d2607ec45a87a1211621040fd850f0a76162465a80e710cd0e1630388b50b121c3c3188d1b1a2e329428a8f03116e061c3f186cb19ea43bc0d2854918d2343422890d7070a442a464c8af03f6181c45a84bd2b02162411e86451186380c462c6cb01420c3c181823d04061c3c3868d711962145478181d3030e1f8c5468d0121de1524228868b070a35da461c0a1061e0c0c11e820306fe22dc6b881d3151229e4ac483c8915f07ec30384bd0b1218a44578d79116f14ec287927a915f560428c852b097a027c4578d0b116e0694ac748b79a16027c69181a318ea1b2c04f8589034634b486b91171aea562c662956d1aed22d60348e7c916332c465281a3194522be1bf88a98942126c349489f8e2251a2341c277266d07eeac0837f0e2207ec69e85250d06332469f468383f634f469c837f0e22128424d870d0d06181c30586191a82343c113c54b0c0a089c20b4683897a0ffc2d281fb1a7a149469c95810e220c3c387830302a6152c283801902e61a0c646820307e618bc4ba468383f634f4292818719f2027c4438d0f0342037c63643ff86fe0a2625094f083f734e404f95810b1214ec0fd8ca90cd21fd442382891a1e146469f8b670d9655846a28d2507fe563463681a519f1156e1f9842c8a331c4429581ef0bad0ffe2c483ff1a7e2d9c36586c71a8d0a262c481ad0346186c6928c6d19f2435c03a86db24fe3514ab0856e83f714ec69c809f0b1207ec68781ad0346186c6928c6d19f201c486b86db24fe3514ab0856f107e43bc1c0806d08a20a2466841fb813e0dfc0738c6d034a33e40c394d8813f162404f8d390ab632f48c481fb1a7a14ec93f8519191a4a3469f86150ae620fc877866901c232a2334c0692481146604f81fb1a7a156c65e80531a7256041bf85191a1e46d469f83f30c2a286c6a3863129b11466050809f0ab632f4029823d2afe0a5469241fb813e5604388852503f634fc28c85ce8ab7027cac087110ab634fc29585cf097a18a46a3455b813e34e4ac085890e221c3c38681530b4a07ec69e853b0a1618542b9883f0ab622bc5088a05141a16e41f989bf191a07b431f86692b2a44846a2868319f119a62c4852f02d219a46a1455b813e07ec69e850b0a76162469c86150ae620fc82d810706fe1c3c38683c9079a156c274852f113e35144548cf92aae39a423a8f1a9153041c8d39324913f) (ReplayFast.packedGroup 6 0x14541f590f30fce213403e81cb06ca353c2a582270a0e181c4ae90fb1aaa1bd41e543658c1647e203ec0091a6e00140548d4d07d600f401b85890a2a43cc3f1852506a21c44387815305a2398c00c85070722354414b8d26807b0014ac0800902a600f429295471a6e01f40548d4d07d65364113c7110e1e152c28389750c5a3552054c0092a8e560444f86331aa901f6004803d2a8e01f468880052b02181c30c889f1a9901f601e80092a8e31bc13a81cb1a6e149400295810b121c44250849b0e1a054c28c88871a9a323c28a83eb1e061f9c426807d0c0e182c1138d4e80fb1c4438791f91a9e152c31789750a0d00f6004807d18de03c400280091a6e352c01e8d4d0b1234440548c8f06ca33ec26b80df19550d9645494d881531854287883914f60d946a78187195500f60048d370a1e0014ac08589251a146444f8385191e344430381cb007a0fb43d087e72116423442080a919560d940c38d4f0a6e15bc693939f234e55aa1b2ccfb2a6e12f203ec0052b02054c03e8365070631dc636928d0a56146444f84e118c24b1c63486070a6e12f4633438387ce0fd41c18d6709c30d6c00295810e221c3c0a9928d0a56146444f92c70a0e181c29a85551932347468284bd834604e21fac35b0e221c3c0a98d3f1a8214ac2aa850687cf0014ac080090b12054c30783e71a7e14ac28c8385258e554c68781cb19f255840d1820d1d910f9e29b80050c1e1624287838307ce15bc420908b0f42128424d8495093e19da1f3c6cb2b0e0d6c38884a1093612540a98d671ad614ac36690ff1ad90e0e03b804907e90d9603e835b000a56042c48711061e1c3c18481531ae234f463a928d0a56146464a92c70a0e345c1f68d010aaa35cc119820d07ce2b5203ec58900fa0d941c18d3d01ca32c407880eb1a2e29ec64a438380ee01241c183f51a750e0e03b804907063c541ff84bd09b73b7c26cc22129d512f61c18d690b12128424d8495093e061c68a8caf14f603ac9544383800a0fac30a80490b4a0d6cac085890e221c3c0a980f1097a1554283852f070633fc6838077077a47dc8e08cb8870701dc1c181a307ea34521c1c53d07d6185428583830ae512f66828d1d0c7e068c50d43ff80ee0fd61de809486cb01f42d2835b000a56042c487110e1e054c63a8c7918da18542aa83eb0a0e14bc63d809906ca0e0c5b3436598ea14f429c8c6718fa020c76f86db29a6281450d8a1d07a21b7c32240998d9a31f46398f0518d501f6002858907ea31d4636807d18d2026463087a10fce2014305855a8133176c07194ea80fb00141fa8c6d07d60d4463a85370a16182c2ed85a506b656042c4830f06120c3424f823d032e20e431f8ae518c2286c61284d90466013ca69807d246a1b6c04c939f020a31f463d829506ca199c59643f5800a182c2ed85a52b0216241fa850b07fe08f431f84bd07d620e45f183bd09b2037c64944d9943608f42ed830f061208dc78a8ae5041e22c225ec23d0a16182c2ed830f061212f406f823719523c54a998cf8897b08f42d2830f0606080c64683f303a62a1a1ffc589000a5604078860b0bb61694687863f07d62f8c1de8d1487eb1694002860b1a7a0fac1fa8d1700ee01241ad830f061a127c0a98d65077a55e401680ed22050fd62ed95810b1208f431f8be307cf0ef46b243918a6a152c2a685511a9e354c67d85970c8e05343a8421b834a01848c141fb852a13520cbc209041a3c546334181a236213a0b8c1a100c23c3c42740cf8436331c14a8d2e800b00242c48711061e1284387849b0612125438681532b02352469c835b2a8e356406780051ab614ac2e78519208a4b1c87f8d130a6a155467e82331ac235740d1820d2462276c4e7883f0722416c4e986950301001669480091a92551c6ac81711abe027c06781cb1a72143c2c4870703f633f49078083246a0aac1638cd51ac2191c29c80051aba3b7c0c38d13195a185c032856f107e211c436917d0d3611448658d57077a31c401b81ad011d001629c86470a1e0d442cb860908ca1a64420883f0e461c84425908b23ca21b4abd85bd029e00140a8869b07ce0fd4389819706d507ee0048d492a8e35640b88d5f013e169406781cb1a72143c1a88589029a14f40fd84e907fe35742cb860908ca2104425908b23ca16f478186470cb232446b08d6303da1b8431f8c3c87ff551c6ac850f0b120ffc420908b1e0632440f68d130c2e54cc0708cac87ff14f4388870d0ade181c30b860504ae344a0fdd5471ab214f40a6850f06a20d6c2c4871109421c3c24d849502a643fc88b85071ac233042aa86470436412c6ae41718e1e14bcab48d28819f00246a495471ab256042c480cf19220e146ad81fb02e2357a0fdc1fb1a510e1638894ce83f7027c69c83f703f630a46ab86f91ac507ee69c850f1e06422c42084651aba0fdc6b181fb0df2355a0fdca8903a616c468986311845033e0048d492a8e356469c95810b124a3402791551ab605cc13b852f1abe027c69482951982111410d866d019e1fa432388691ac2358c26c86e10b5e16c454440cf8a1e086c336908b09c238c204fc6cd1ac234a47828d56801316241bf9581013e07ec06783851ab214ec28783ff1abe12f46ad800909b632448aa8d29052a3304ab8908b1082195c68981ad0346185c6388cfd0ade)))) (q (q (ReplayFast.packedGroup 6 0xf6002804f02a6001429892c70ac2033c0548df3007a06044488cf483030014a9c8555249237cc06781530a624b1c2b0803d01520a5c02b80090a6a257c0e583610b1201840fd808f22fa211cab78573076a1434abe92131a3d033e0028df301520a5c02b800912be072ca9c85310b12054c63b8c6f18f61d6caa392c70aaa31a463a8c67249231e404c81a3032e3b22054cc6b00ae0014a9c80a90aba349a054c0a900ae0024697928d1a4e0014a9c85350b1215540c08d0d1a62089c67b40a98012553202bc005009e0dfc388800506b21c3c298913d000a54e402b80a918d2501c3098c750a9631e2054c05700121624067861b0c26086c6bd8d0501524a348f181ec84370014a9c85890a9635c4680928d23c63252067c05700120014a9c85351be6162468d928d191200c40678d17007a443a067c6070e1a343469186f70e85015e002858900ae033c68b8cf519ca1fc4402842d1a2a0f8411040cf8b120014a9c8057019e002429a821b0a9635c4680928d03420604887421b80c60014a9c85350b12086c6808d0522521fc4402925f07c233fc110c3c10ea5086e00480052a7214c44af85890e221c3c0a981a108fa35ec6b9928d0a9a07b46c3803110e20a4c3a985cb1419033e1bf857d18e9015e2c48057019e31a46338c79034611f2067c56106fe0014a9c855f001237cc2c4870d00c600f4067821b011e00c40f6928d1986346a10dc769250a55920f6cc8908fa3262067c0091a063414946911d190d015e2b080051be6033c01e81ed19ea33fc02b8cf683db00146f98561007a018c1bf80090b1207ec0f68d0d223e559a0f6c0630b1207b442741fb800a14c40198181251a331c88b8d2e83db16248c94181800a14c4018954f222e322a067c0052a72154c6f9858918d2319c63e81a318d60a5c63d82af253902a668e81a11a0901f603081a12ab5013e820883c807b021c187830929a606b41434009800a257c41e84a1092a1694060840a800b01f40278f150106136c0a9807d009e4b1c28480092a8e00f40028589015234f468b803707d643cc30c8e2e8153054c03e804f258e14bc2848f150412483c0049547007a021c00295810b121c3430a80a907d6539c8458841019e347c0c094d3058e348429c86cd0add0606502929d07a234847828d0c819f539c3f387b707d600dc30a81ad04aa288450f82f1086502a66928005007a343c0d680090c2a054c03e804f258e142478a8209241e162491a82c71a8a558429c8ec92aea072c0fd404f801201f4aa3803d000a162402780a90c2a142c0678d0f19f254cc0308ca906f6104c6a040cf800a00242c4803d00fa551c02780a90c2a539c845884124fa33d40d68ccd2a6902a669e8d171a0200dc28a83eb030243ca027c00900fa551c01e80050b12013c69e80370a2a0fac87987e7100a1c3421686070e9235e2027c009007a00142c487110e1a1854285804f19f214f40d2806124fa086c41f820920b6468c05483f3191a221c07184e919523c1c6a086050c62351a054c2ab00fa551c01e80872b0216243868a0514420f442ac8c9d1a8a287434a8475142d013e00280090c2a01f401e858929ce422c420927d19ee4e7c68380a916ce1b3402740a98a72013e6848f0519fd002603e954706b600f400285890e221c3c0a98221001234fc6b8803707da143c64b804f06ca35ec2aa85070a5e35f40548d03034a01841c18d1b03da05bc047876b2116033a1c1c1a50a7a186c91040a98012054c387871100fa0d6c1b28d7b0aaa141c2978d7d007a34fc01b95471ae216240418edf030e02a4659805d011e45f4423929d1ace022485e8d2e86cb002403e830f0612176c1b28d031e2a48dc004807d06ca340c78a85db09b10d960048005044234fc1f68c9700fa551c6b8850f007a00dc2c481a500c242441bd8cb301c6346a004c22100fa551c1ad803d000a56042c4870f02a64a342958519113e0e1482292c70aaa00241f68c9519323224643850f252500260a9807d0a564b1cac085192a8e00f400485891a7a0fd4aa98d0f19f255840308864844301f4ac0830f0612054c1108d3f07ea14ac28c85db258e343c054823319f208344e8422180fa551c1ad803d2b0216243878153006e08846b8852b0a32227c1c29045258e345c29a85551a0235cc113c20d02e1088601e8037010e01f4aa3800504420f44ac085890e1a143c87487e32116416c420822714420d9444f84e10c0e44da1b2c50f044e01f401e858906ca340c29e80612a5a468c155868d0ab202221b2c50f044e01f42c48153258e14bc6be929d01123c14697422780fa00f400295810b1202a40d285191a5e340c9cf8f0501063b7c6be80891af614e4366860f0add088603e9547007a56042c484a1140a02a428c8d71034a340c78a855d01063b7c1108fbc815302a403e9547007a054c68b8d1b034a14ac9638cf4815301f4aa3835b007a56043878153035a06846b88d01113e0e142ae904480fb00f404380052b0200242c48d3700fa352c1e680a91a9a4a3428c8c8f1a220fb40d68a048153002469b807d1a96143c002803d010e0f341a895810b12128424d83eb29ce2f9c4ac8a050fc6422c0d288411a4e33ec9cf86931aa2353c2cb853727fa119203ec03d001234dc01b8087000a56042c487110e1e054c29280a91a9a) (q (ReplayFast.packedGroup 6 0x1bdc03582d8855f12ec14892af098e1c341579055104a4c7c26641df8d520a44386835b06be131423981110cfa52fc95784bb03be0abe25d84d3028e0cdc47f413f864604fc157870d09ee13bc015802100320cfc35482df0ace42dc1348125057e1bac6fe82a0855f00ac010812310da131c15786f508ee0d6c1ae835924c60f32157c4c706b60d741ac83f5055e259c4338920827f218c16f8869004200ac091886d109e0084015812310da0a4438684fd09de0d6475884c720da19f409f85cf1bf63b0c1fb876890c700ac0108865067e048c431886d86b60d7c26286a708e521a648f895310cf12aca8748658472008401581250ace218e427802b00420494756484f822e0464491484ba1c6212c196891e9097438c9538922907312ac18c90dc8fd351cc3eb4589895612ec3af84fd09de173c25583190cfe1c6c8d9823d0492119448283250b111f9e1d38dce8f2f1ff4415477782ba03d23b4c32d297e25b43adc119051d1d46263867c8afb0d042be471384964fe234cc32d25ad026e04d933e80af015c7e246939bda209a341c1092a3d19f6259906c85230d6c1ae84c7052119de41284d08cdb049416c4589817a41d22b7c31724510dee2b086d4820322f44d28943063215bc4cf832d0b120dec080835b06b2195c4b28587287e0f3232bc08d026915be4c0856f134916fe09a85898f0a1f641a445598ab23ed46e24505a9de04649fb43e786ba0d642df437b86f6269418c894286f70dec13b89a5020213f4277802b003214044c0867d0cce14142e783e7021e39da282c4fd09de00ac00c835d06b212cc05f840d0ba2043c985437b934a0dec4cd835d06b214148d98973096602fc20685a526362602282c981122e223c3ef8943134a137c494826905be2224407835d06b2162428285bf896616f605f84068a0b245c4a189a509be24a416f84fd09de173c1f385050e923f8a282c2df0042159c8a1870d0a0a008401384c5298d16264d284af0646040427e84ef054a0a8c2e783e70caa39ec90087490dd60afc4c6437b9286266c4cf89a506f6223c3ef834d04a222f22bec5f3046d04064d289810202267c2b7c94306324a8c1dcd061245104062b783b9020215841ad835910e603941e6456f8772260424a848f27ea12cc27e84f709de14041ac896506c615bc4cb85cf07ce108c7fb456f877225941fa8477091e0d6c8fa926b10e626a428cc5db0192218a1dcc1010ac2041c1ad835d06b20d7c4c08109122e0c8c0a080eb079a25941dc9107231e11da0b9c873028104060b98101020e0d6c1ae832301d605042479262854b12cc05f81408203040445e4129865e1462080c35b06b204041fa83cb12c90406080812908fe0d6c1ac83cc820305cc094810109de13dc2c589430ade0a9438684f700420d6431986390c5a546c4b9857d04960914471890909ba0d042c9457d9b6636c41f58db88adf04a40808747054b250c27b84ef0b16181c2c7839b020e0d646e58dd51bc20ba402084331bde18d46dd824b048a238c95689088203040427785010ce90a1e18c9326820304040b9c91702122602080c99f020e13bc00c810104d20c8c153894302e64ab405e890902820cac1228981094a146c4d24101820e13bc00c810106420ba40b982a482030ba427b8021239a13bc2c5810700320d6415282a302e60974143812d0042260422281011d5504a608384ef0056008400c83590afa1bbc37d856f025a02344b284751302042448b8323054a0a8c0b98269261602f409489731bee3a7c1f68ea08adf1bec37783591b9215bc6de457d86b215f46e98dc50de615bc6f4457d80560084096808d12ca11d44c08109122e15f40928ea48afb00ac01086f905be04a475f456f888a26022b3c269067e4f5a2adc68103e115666df83a7075a3eba297c5f10c81146e32e8f4e8a330c54a26944e89c30c74838903e82774024222813b1cf5137e18c937e89b74acc19792d689b30cbc95244d79a8e0e746b144bd867e4b0223ec11109a5119623289750b72239a232c5af0b622362207c1a903363da21fac3b90736008400c809482cb010c0b243e789fa13dc2778501132e25cc2d789a4857f131c15f43b986b60d641dc8dd11bb20e746ee43b986b60d641dc83a507563fba1dcc35b06b23fcc1d0900c872312ec199909a870b25ac32e897686f7225c4c0436b875a375a0a8c14f02a21ee21b2c24921690afe1ad835f24dd0abe93183ca852712ec26642918be21052143cf571eed095615f9134844f16642ce82368443186474684df0b7d086e03a91f680bb01741d7808e83f7018c01a879683db14442b94197863e16c4255871a83030fb414840cf8c7e080453f40a98a36073c2078ef480af06a47bd404f8b3251442e7403d807a28d4629856b17f100f601e8a330ace282a01ec5690ada2fda004c04306d500160048d29000a14c44af9117261620f2004c009007a0394144403d800a0ee48b940098012001429880570152445c067803d009e551caac875b1ae1013e00295390a6a16246a68d4b197e1d6c2a58551006634446a7822719f500f606780050a6202a488b8df3052e015c00495390a6a257c0e583590b121c443878153007a35346a88cbf0eb614340198d11035a186c1c1953b19f6210c89087b71a9e094c917812d041232ac66982c52395) (ReplayFast.packedGroup 6 0x462c6c5958b253a42c442080fb214e00fc665444381f20fa46aa43e39b1a03e46aa849b093e3364239845507c6342c41783e98746358a1f1c0f91aaa01d45048095073e012c6a34207800a33cc0d481ab03eb348c0788c7e81f3001467984a101f207d46bc81a9033e06ac6918d0b18fe46ec43f855d040e4b0a0fac0f9110e332c45e8d8d1a6a001467984a10606126c184870d061a153c8bb8d8b054e09f40fa8d47088a2cfc6b7916b0df6164459d868d16120b740419139217d07d69238d6e81f334d46b780f903ea4a2c6bc41f581f207d46b183af22e231fa0fac00519e6144407c8d6f117a363469a84a1092a07d466c83e3007e332c33d8529117e04dc20543e38f2a429c82d8841230e4a746858d8b02aa14b4963403f800a33cc01f870f02c6496413b8d8b0de6451a0facd6f01f222f46c68d35000a33cc1cc846309d2491433d8d8b19964a74856925881f3236463f88c3000a33cc6a38d6f01f2348c0fa8d7922d6336402f928903a2360c6b78d350a3e3cd20fac8d918fe358c07c8d23118600146798d470a3a010c6b788bd1b1a14e41c1861b219a342c423887f22fa118c047805f19b103e66b188c31a8e35bc45e8d8d0e221c1c38688cd193e284450988db140a0fa41f583e31b0607d492585d70baa1f944df83990a4e18ac6bc916d19b2362c6c4888d0c8e4a7439087cf107e03e422184530f75236e46188cd193e00146798d470a3a010c45e8d8d0e22128424a83e1080a1f2c0fa87e5211635e442085391df64a74303940d1b1523366b18d470942125405088cc91b3230c6a384a1092a358c4578d2301da327c466c4071dfd22be0028cf3030222ba461cd47118635e41d48d62919308342c448c39a8e230c63f83ab1ac5230e2a78d471ade00146798303061a01dc8fb917919960a9c9278d8a917b34d47828d6e916f1c3c38693a6915f03ac64f48878032001467987110e1e221c69180f118fe06ac0ce8d791a1605542a8928f0a0e148c3b4cd471ac60eac0778768910f001467981a7033631fc10d8d0a8ed3351c6c1800519e60c3c2508303092a327c102840d03aa529a3afc39503e11a661858301053d16260d481cf24d91406a8c859089fb1754294840689df1c3445b41db82ba076a059c019016652ea05bc019016e3c7a1f3c0190a56494a1aec01522cd04a65d68c21165630540948c1c85270a4c1ae8e2107d6387a1aec3f307ee3fca149d01b1c4a0fb47fe4291862a40da010c32f097212ac0104101837e095c11b40198032040414894d1115e032406c84bb0526209482a88bc86b70cbc18c834880d71bd43a3401986b601ac27e84ef0a02040400c874d0cea0d744a3894d12a60f9c32e85cf2a2224c21aec0190b120f9c1ae4589894e26bc4d592a30ab712ec3af435d894e0cb4a878589051e24b408c87a713210d6e49a898302020f9c2c4898680d7040403594d106b60d744ab84b9099a209482a833b254e230c49d406b8202534425d806b135e0c6434c84cc80d712eca68876900d60cb418c84850ab60944466455b865a0c6478984850c261834a90406ba9a201ac1ad89b9065e4cc414792a5019204442ad476989765344266882520aa221c18c953107ce1da2462d3310cfe083c78948c38986202a45ed28102920cdc48648b58972409a458c3392a4922be035835b0831227e05e81fc8723045c1c848918cba53d2443c9b9132221c619d92a690db12aca7a4869a70206740d58f6e88cb470c23281a903363d6a432c0d90469218e2c38642909f0324a64484b800a339a3d9c4b909560c7c3c7c75f0e351d46002800d03a2344a15fc30f057d19f61d183af1b99188e257843702124462035c06b020116f60d3819b035236aa27bcec71db206846cc44659e8e067c7bf413b81ce03d2035c13b09720f9c2ed835b06ba46e419d889b0f220524064841709863c4c254806a827704ec148895702760a441f3897d095212ec2fa890d119a0914a6e4385847a0d321afceed1e76068c76b42198a1e010c0d48efa83bf41e48dc413b87ce0864080813b06b60d742638417297e03240ef84252662251a0efd331126104fe196950c827708640ef8465027e1c342ed875102750d667f48fdd0d9a3faa09dc1010e1a0e14873801909de14041ac8675208604ec4c1893506be236a0efc1df04310d7e127835e88cb04fc27e84ef0ba10e1623289af11da16cc4bc413f8432077c1ac8ff9027e040400c84fd09de140405e86750b9e388c816902907ee0e144bc43f5848e188a1afd50709a1086610c84f709fa18141ad835d06b2036443985bc857f00140ff421989ee13f430285db06b60d7406c8417096a130c3a48101297e133410c88250d02414439289b112ae16244dc42afa412401210cc35b099a209482a9051237226c44be8219084a404210cc9b112ae25f44ca84d3084a115481741df820200643a6413f86ba0d6425980c7080d01ae953896c80570c648d940218632121200cc2910056008409f8019024621b425d806b128e24ac48c884b062a51b2035c4c709760d6c1ae884b0f1e41543d987d5082e105406480d90bb6077c035891f043223e20efc913043223ca035c869004f0c549bf4019a6420a44957802b0042077c09286a909ee0abc00c86f9032a0b6200cc3f5003204644b040198056008400c802725fa))) (q (ReplayFast.packedGroup 6 0x422c82d8841056602a20c0c3ad0c52001400680430e221c34840882307c21e54853804f0b9e416c42082090a4e0acc6af80a9a53a017e6ab86f908a501160228005061e1284181849501510026020823d007e001418784a1060612541fb805f001218a402280a9880e4972022c30f09360c2424f80450152037c144823110fe469c91a83ff08d902a638680a928dd00261d48005001233b40d480eb0a65002600495931095002629b83a90c361c440d48181043207b41f08841214e4a5c0e585d70a4e002409cc0df29d500262878043214e058c84580090942126c24a849f1936081c33084d72551017e01f804107ee0ea4287861b047a001418784a10606125423d840703fa17543148515006e06b41c185330a6e04e4642805f190d14ce0028ced0302326228acc79000a31940d480430a1e1c4429b9231043221041f0908b214e002494b81630396175c2938c7b040e198463984d78df2300a23dc041007e1c343a486290942126c94a405f8b4206b4250849b1422017c6a791391e29017e0d680370a1e1c4429b92310432210442383e1214e081c8be9297011e072c02f924b0bae21742938cd688870ebc01a838287ef564c69d421b80320114186849f02aa086c03a917b020a405a054c70d0182013a020c07d007e010469e80a92b2654fa054cd3d000a33840d48d3f03a20c3c11e830303fe26fa020c4950942101411e807d007e00140548515008214cc1fb847b0c2e135c0068d5f0ea2010c0d48443104654f4853809f27c9135e00c847b0c2e08f400287110e1e0fac1d48be30886256c31f8cef0a0e154c6738cf10df21b345f2447b80320014187823d060607fc388870f19d235640e883eb0c3229e454388d7073a18fcaaf850687ef006424a84a1080a0014187823d060607fc388870f0a6a141c1fb8ce91ab207441f588d687ef055429c853d07ee33f41f5895a808300fc03e80a9092a12842028005061e08f418181ff0dda074c02085390a7a0fdc22983eb14f20744678958d19b5114e6b0958d19f90fde1d4953d2a7e3c146b041d3807e01f4ac98d64808312542508405000a0c3c11e830303fe01041d4953d075a003463881a900ee074c1fb8c91008a02520e9c23d0ea22702020c6170a2a0014221800d07d629e40e98c85008206b40758c648083001477d8041247232da221c6170a2a010c0e88e42815300146ad8ceb1ae2186c021851d03520ea405486ed0886433442090a702c609dc2ec44438a7214f4044958d1a0502a600c8d71000a1c4438785331afa02a429a853d0a0e055468140a9800a33ac28e8043219a21046b3908b214e081c37c800902c61984601407d807e1bdc03e8591015253fc250849b227107d60e98c84815300fc37b85910c5a53aa03ec03f0dee07d403e862d0b2101f62a786f72b26164493491770c7234542a785910c0e1284429807d00ee3ef406f80051ad2339c67f8d6b1926066c10680a880fb0c3c1848233000a0c0c0ff807d1ad2110c6ab83ab18e5110e221884b03a20cd4ac18d02888726fc19a884a87c73c3c893407d800a33e469f8c6d19c235040e8807c874f460416e43358336069c63342cf800a33d466e819d18d107d601f86f70e1a5364316874481f30cd42c8403f9ade07d41f1803f1af234d40028cf30df603e463f819d034e342c69182cf0ed103e601f8d791a6a1bec1f180f9000a33cc2218d230336342c1d3847a83eb0f8c01f8d791a6a00146798d6f248e1544685819d033607d21f1c03f1af234d422983e3007e35e407c8d551a6a126c24f86750a9a22dc1f482c908d6491c26b467587c603e46aa849b093e19d4234847309ae460463f83a51ac519d623d8d6e87d31c3c386854d0d7d0f8e01f8d791a6a1c341f1845108a60fa4685917f1426555450744538df635ba1f4c019007e35e41f48d890a960f8c22880f91aaa34d40028cf30e221c3c38688ab1422284c8bb85071b1614242918d47040e1e7c73482ab0d2a1b246c643e981f2176ca6c43e381f20f8ca6c43a78936127c1d343e38032282401f8d7901f2355469a800519e61c44387849b093e152c4558a1122ee141c6c585090a46351c10387ef0a92342c1d3c7d108e65464ac642078086422c85380090cce058a01fcd6f01f235541f483a718fe34d401f86e72b1a342c103800519e6144407c8d552aae154c6c4925710b2348c0738cb4874f34d401f86e72b1a342c10380f91aaa00146798511074e555c2a98d892532358a01fc20701f235540028cf31b1a00fc63f803500c60e9c1f18cd9221a01b21f1c0f91aaa00fc63f83a7000a33cc01a8d8d040e14ec288856106a6052c38683e31a16467c8a786cb2b1619d415584531cd2430c6c1879f23be1a2c34290a709ce301c2d688228ceb03e46aa83a7000a33cc01a853b0a221c3433a87210d1e19ec92a90f121d91c86861868b16dd19ee0e585612b161b2c1d3800519e600d429d851106a6052c347868724aa1fbc3fa90a723ca211c0b185ad03da09dc6c18607213119d63868c070d1a2db2229c70f088b149c33a43e3800a33cc28880f91aaa34d438682c5074e14ec50989eb0d2a1a348d09254807f36341038d3507c6110c01f82c522d245ea221c0f90942126c3bc403f81f235546858d35040e348c221803f1a8e22bc6b1403f80e6001467985110ac2) (q (ReplayFast.packedGroup 6 0x1254630803b02c2208c63b81cb00a318dc27e85d0808b074c003803f00fa002404181f701ca03c40028cf51a26337468e8ca5249214440cf80438426019c8c14007807e01f400480071a2e564c0fa40078106002403e803f000e010c0c08d1480871b2c0fb804300a201140c18099075e0ea46364099a2ba31c2022d10701320ebc0224099813231ea021c6cb1a26010c1d48f051a1e34840c186cd1a3d0146250849b01ce106a003c08300fa00fc0038cfd00a233fc1d783a91e0a1be46338cf9030604e2003c03f00fa00240418207000a1c3429e8007001a14440cf80cf0e8a181c31b85711ab6210441f90a720b6058464880ed18e2018401a91a302c60aac8524007807e01f40048083040e001c067c6f90301001e1d1803f00fa0024041820703ee001418784a109360c2424a849f0302001c78280cf1a9e4644073819f047632ac10989d6800f00fc03e80090106081c0c083a9075e0e8c0038d4518fa354c0c18218800f00fc03e80090106081c38687450c6e0ea41d780050942125400386550306101469f8ce1033e27fc5208a3f143a0cbc1f78f4e83071c3c97c4007807e01f40048083040e1c343a2863703ee07ec09c800718f504e6184830d04320ba41d38138800f191c29e814d000a1c1c3868c7918ca31dc0cf85972a86210441f90a723ca416c003800b136a252c4d9882302c6060c3918319068e09ec10dd4790fad08660028303061a01dc8fb9122840f07dc0028cf51a263374021853d033e492428885711a2a20fc37c8f0520b634848c38759199d07de0fb95931a2907de38686310e8a13bc36586ed0dc203c407481f683f70014288850d19dd07de250849b082e0014388870d0aaa181410481f503ee07ec63e8c6518c6319c29c851100ce067c6cd41fb83f6144401a81ab043220fc103905b056633f210cd52d0aea14e46844207907e211c82d917d0566017465141fb800a336c6778cf1034a0acc889929c83ef00146748d011aee32c42a3806718ea06741f141f59aca06060788c73075e355a041c03f0302061c250849b0106105a0c0c181007d073e7e187d683035364041c08310fe126c24f92350db6060209cd53d2ab9033e8838d5918ea0e946a5409f80ea13a40ca40439a2e344c1d18d1080130024021804b1ee20024021804b09421254075840b06ed017e0d4819b1a0101466808cfb074633f2022c09f1abd010e11e8009008601f401f8005008a014402f80cf001a3c9c6748ceb18ca338c0d68063248600bc11740cf819e441c0d489be819f35646b88c751a96145c0d383a503f5017e11e80430e2214a42e8862929b1014611e8043000a1c4402885290fda1744303862900be00346748c6519c6321467681ad2239017e0e78c9518c216846474051847a0014054813900a233ac6b88d4d0c361682028c13902e2014400281d10c3233a467181ad00c608ba022c00900fa00fc002804500be04e40678ce903a235c209cc00518ca074463b40cf847a00fc03e8009008a017c054861b000a06b41d780cf19d6144401a83831a0604e41d78a0c8273157443f80830936127c09c863e8303564c23640cf847a02a41d781ad0c36001428581d1019e336c50695330c7e104c65040cf815200140aa92c70a5a33bc06786cb0d9a563467840cf8aee210c402842d0b722842054c7511ab5017e022837f047a00140678181001a356c63881a90a2200d430b88230f2a429c82d8841015233f40aa92c70a5a357c04f85710a72017a0c0c0cf000a08f40218045030231940d4861b03ea104c31f89c483eb033c002823d008601140c08c65035207d4631823d061e0c24118926518cd07d600c94eb0e221c3c890852d18f6026478a861b047a0b6c55286f918e506061d781ad137d04e62fa909f2b260b1c162846c819f033c022800519d235646b88c750c32145c0d3803521da1e543cc905b109a1edc12982091c120f848fc8d73082632c41108f151a01033e022823d0086128424a840b02e2033c6ac8d71192a18641f98a87247e18fa067c04502e21254250840b047a010c0028139030206a40678c7718c20fcc4e040cf8c3608f41d780ce830300146758c65190a0fcc1d78a7882e300140b881f519d505c60e881cf192d033e91f80ce82730dfc11e8005001a356c6388c910352185c0fb85890f2a082482d80a91e2a33f2054c0611059011611e8043000a1c4438785290fda17442eb86070c52532c02280a9001a32446ae88c919f902a611e830f061208cc09c81a3015104e60028c6719b634148cd8c868153001429e80a9027231946768c85075e08340188170827314440e7844318c102a64df89bb075e083463c4045800a33a463a8c951ae634042de81cf0f69010e002830f060607f43f682be808303ac0fe400983a6010411e803f000a1c44004800d1a72010c28e81a9008a357429b8611015204e4918821910820f8485385d702c6149c6af8bef040e135c6ab4139847a001400681a9008a357430885371a7254f4a9f83ad0df231c40c081f7027232420c0c005001a147438790a7108215c404f84451abd02a63088005001a06a469c8043047a0c3c18181cb03fa208c3cc90a70f6e210491883ad18e2086c67e820d04a5011669c8005001a1c443868629008a31c41d6818103961754a37940d07c208246af87cb0fc6) (ReplayFast.packedGroup 6 0x5540a9800900be33a22a9c72b0c16133a1afc15502a60d7a2a4c4f70a8f36bc0ce8f468a6b05540ac8f228a670ca419588f68237046c82f452d84c60a0a290c32f0a2f40fc28ac88f0fbe540a288c7d5090243f2286c637267d142e0c090c08a0f1adc1f444fd8be61cfa277cea11ce204b46e0414d846e053411844d7a616173a256c4c3071619e224dd279028d11ee38484af0f9911ae245844887df0fbc55e8b5f13e609145c78b8308b312ec1fec34d07fa0afa1f7c9f3171e12ec5af832d01b22e0c25382bf10621f7c1a6824b14ca40ec5cb8f130bb60fba229c5b907ed111e2568446888b090444244438a421f02216c47522bd100625b82be8047008c00e801887ff1adc358804287ef0c6479c43e7837e08c483a83e703f90fbe11e91c487d3131439b43e3865a0e9e9fb81468733046422c41f98bfa17dc0214035875600d20f4c1e903f20c421c1cf2522bd0dde1d18429222249021b8c0970eda466207cc4f305be09a427a84e901f10d9e0df859305fa07fa186c5990aaa010a184c40902ee0032181c31904a250f215fc4a7099903161b880c5080d0ace26383dd0bee106a036c06d08aa476a144c6c51c5a1afa00cc0191b5109f600c92f684f300649e1425380324d6211dc019293d08be00c9310844300649f94219803244b2103c01928b907ee00c946681b7006406d41f7803250120fac0190bf507b600c92e083d7006476941d38032179a0e8c0190e7906f600c85fe830b0064720418380324dda0c0c01925bd05fe00c90aa82e30064200416380324ad20a6c01924a504e600c904481f3006496540ed803217a204cc0192589020e00c922680a3006480b4045803244ba021c0190a0d00b600c802c807f1314353873680770e8c864866880430b7c85b4007807e0084003803b01ca31ac1d78d28807f00fc36380070076020c0218099007e0014187830306121c3418686df0dd60b541508045046233dc6538d0d0416276c4ec89d51392272c4e684ab063a542a022c4a109361c343a4863108350086003803b0106010c505870d000e00ec04180431426284404c803f000a0c0c184830d095612e4266882720b2008434082d513d6203450786eb05420142010c70d000e00ec0418043142612e450884ab099a20948288021061e0c24a7e8725288a273a010c0070076020c021870d1422284c022823d141600844fb40458e1a001c01d8083008600145098a11061e0c0c07081fd137e011418f85a51416033e25584b90f1d02a625791188107026400380831152001c04c94d901070c24186855d073248b203ec04b06ed018644082d7032101464ee903f140d010e0028cdf033e33da01dc03b008600fc0038f171a55010e01d8007007e001418784a10e1e0c0c24a804300fa018404c86f52a8218cc0ff8d0d010631ac0548051238e101469480cf01da0eac69240ed941e28444df865f03a235f2067c00519c233ac1d583eb140902a6002830f060607fc4ee89bd01520eac1d280cf03a233844298ce2819f34fc4298d4c8133001c695408398d600140d38cde80fb0014181830d0542530c374807d288603e203ec4f90b1d018637491d480a3001466f8d3304fa32ea022c00502e2337464481d51a35010e01d84a10936125424f80eb008654748414043807e010c37a847e8087001c01f84a109360c24186849f008a1b7402183e905a611ac78a91390b210116072849b093e11b40f3828880871b7445b403b800e34b201ad11522364592005c061224d002600281a90346336a003c03f000a1c3400481d3000e144428581fb19ba4a6c6754007807600fc004808300fa07dc00381d300a2011400582ab000a033c0218841107e429c877809919e200d40b1827705ca1be46b64099800a1c3437080990d8611442a48ce3006a09e2021c53d0e1a15cc021952c819f074c01f8009010601f40fb800700760144022800b0e1a033c420952d0d1a284a067c13901da074c01f8009010601f40fb800700760144022800b0a7a053485380cf23c904e6041800703a600ec02888ac81db020c00381d300760144022870d0d22284a067c03f0012020c03e81f7000e074c01d8051008a002c3868a130a7a0014383868d0aea20fc423905b22fa0acc2ef81bd1aba33b401a81631046017418d817e80170aac02880050e1a336c67e8d0519ea052c288860f01da14dc0f6800b00c6210467d80991a12033c8f285971a0618dc3a440cf8e1a191c34386911a0e1bb46024051800a06940d58cda808b00ec0e98007007e01f4004808303ee0014386804519da3414288853d00c206148d186cb20b61d1441f860703d9011601d81d3000e002401f80050e1a14dc0288061019e468c022905b19ba0034678883f0c1e1b8493e87450c6e33aa028c1d30a6e00ec0038083001200fc00287110942125466d8cfd19ea00d430781ed1082211c853917d104601740e58139190e05840288d028273020c651800901c633d2076c00519b600d429b860f06cd033e29b80050e1a01848d1905b107e4a740228cdd001a33bc307929b24fa33aa022c5372346416c41f870d0a2207b40c280438c0e1b2c3a2403b808a074c003803f00fa002404181f7000a31a46388c6718f2319429e860f0a22067c0f68841214e010c63180e30075026637081ea8077001463287110942)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6a61bc800b03523e1431086fb1f3518861bc81550016054c9e981a909f213c42c783c71f3514ce4aa89490d1624e2272c825057d135e29984d688e30cb419d895486f3229c005815508e20de446584e50b1209042a188a286f31394005858904820de445185551181139645d93a1097611c4196848488e3002c0ab8153062e16f44504379849e1622157d0e320ae411a112c3150ce900d670e8fcd07e63f8a005c0f1044a11c401a84f909e2005c346800b06f216344558161a00a0abc81183ad1bc1002e238822501de00d4460868d10b222cc07480f1047a05541cd88bb084a3d9c7118e591bc2002c272876b214e058431084bb0d85216645984f1002e054c0068e0d07da0df4785468d88e222ec238823d0c5e229c2d2832d0d7e231a317c0bf270d089601a822488e300d4238822581d21d243868881044a21f412f4225844a097a0cecf5f1dfa06746e5447181e200d427c84f102aa054c434858b0c5e11c477e462f8c5e13e401a84f102a60554434858b033a11c47af462f89f200d4278815302aa21a42c58dcb08e31bec346403581de11c4452803504ba096c42c80f10c5e233c44f890290b303c44434471806a03a427883d7017e12cc8cb84070c56221c23884188c5f229401a80e904b613c40aa815301e2221c43488590c5e10644568899033a1a3479a8f5e914b03c407486310c72054c01a8155275e53ac12d801702ae007c01288a505d20b843a08343044122960a98155275e005c0ab801f004a22943a382eb067e0882452c15302aa4ebc37c8f28913305540a98e491dae226410989028d1b05540a981d59eda3cc40ce8de680cf12c41fb403584b6228c12e88a1114e0cac07480350c62138c31b823d01de4fe48cb87d7116641648b688c6806b229c12d88a30656097445080e9047a05540a980f101de4fe43ea905520a222bc01a806711964a0406682131b5a3b5c7b38e1103aa423c7b986351edd019e20c933f1c0e0cfc45292d1117247d423382e90d1900d645784f102aa005c0a98f751e8240ac7158e5f1be246e403380351196402c42a837c915f176c2f891b9119522b60aa81531eea3d040ce8df091530c7c8b685b91c6d227e0aa81531132227c0ce8f7303aa384244fcd8f03aa37ba44cc00d1c1a0fcc79f488782aa054c31b863510d321a49c08ed7034a3cea440c15502ae0d049e0487fa08e045c996487d864a41da42cc15502a64e046d68d930c5e084c6f848558be24d8a429c1170a2121361908e2c90973ee47ed83a91f95210e08893ec8d7f12ac1fb4547a0aa4144a128f3d0e5113de0aa815309ee1afc2a3483f863250823a7cf2b23ba1cda345c68b10aa3c3207bc16704a5019607b80650e9d003e0328097001d20ce13791d2905f1e6413a852502a6079c2a783bf0b1a163c98c8278905b0fac9ea860b1c5d208e351827105ad1c1637f95190e09203612c9074857301247804105858a0ae408247ef8a96149490d4511865a54342888f368fdb12e49ae47e59be6102202bc05700191f46064811127091f3e739812d1b851f2e2ed87a28c030cfc30040db867a036a0fbc2df03ed1d4612087508d7f08f435f468f89321a3a0f4c00503d1031625980c48bd30ccc2f447bb862a4c9a1b5c3a906d51ede29b95428e7b090c39e47b5800a3cca363c25d0d8d1e7e313907a89fb0d0427e4023802a008a2b3c2df0acd061618381848f331494a194795800a336a3c7c00518c91de60028cdc8edb0c6ca3842ad86620ab23b4c32529191d66191942681b74ffc06d41f7867a07da0f5c4c303d51d4619591ea8e8b0dd4a71427983a609e2103c33f040d1cf618f934683070b7c0c141d1867e07420c2c30f03091cd626283ff0e751c9613886528e47130ca0f4721a8621f52383c1bf1cb91b6e96b84cc8d9b0cb4a5c46c982aa525a363c0c126e51b1632284650dc2457a361d505257116262c4815702a608f42de466986820c422dec325113d162611e88d51142094412288e50a32233a2a1c669245108c60aa81570461146646a8555065a23bc0aa81570a8623a42de833d046308cc28c82308a871b0c46e84c102aa05642a194210936234c08886af0b111b0e2a1932686bf4a0410791b8835305541af81a91eaa067c7d041a9833606a47b746bf82aa054c34ac4f70336069c6d24675865a19d2336c2490cd91a4649292d113111a3e24e841108d10e0e1c583828d1b05547af8fe71ca63ab4109811711ed162619e82dc89af247419888fc844b0bf40ab8153239213fc27c822501d210642d28257064e08f4346833f0b121a3c26b874a8d1f230445188cb0cdb1304419902689af095c27f84f9044a03a420c80f10d1a13c40aa801f0052135c934858d0dba0e2c33644d789fe13c40aa80170052054c9d782df021e135a2c4c8fd114e25144aa84c10bba409c44c889b0ec61e4430f856b125e0e2c2c4468d89fe13c41a1873508360f5c2e74687a81646e2342c4ab0eb519ee11e81fc8ceb4bbc96846698faa415482885e68bff0c6491443b986320ee43f042f5a10a5402141c51705ea0a0a2fdc57711d517a608b8da28bcf4a04a0991b88b7b234c93988ee8b4346e44bd4589a54e24e22bbc4bb0aeb12ac26645718426083c7a54555868205540ab926680bf0d2443e86d2801305540a980091a2e33740cf8cf48013) (ReplayFast.packedGroup 6 0xbde179835105ee129c4c242f785e60d4417b8950891b104423942f789760bda1a8c54f06a10d4e39d873f0be21d321a8c4f112fd0bce24685fb05e625442a7894085e70d444c791f5135a1a9c4d184bb1092261448584a704921624179867e86a30d441a9854f131614cc4b891f51332142c2d7842312c611d427c838b093a10ec9d98fef202a14a40fa45338d161a340888117124e25fc2b385328d1b1444470868d2076241a346c51111c20cb41b287d520aa08ec0a180c909591a2e8fa89988ceb45b412094928bf717ec4db465186ae0d5425d88748bf7153c4d345a1820e0a922bac5eb007d153e25d854e8a6714cc48a454f86aa0d5c38484ab0f9a209c2ba4533895e153a17bc35706aa133417b882505e6201a17ac4ab05ea1f8217bc35706aa1b6c17b8874891b123429989328b130d5c1aa887489e32504278899c89af05ec15a448d86ae0d5429984bf0232135c40c88170f26051c17b848d094e25022aac7ff0899154e25783f68a9f0d441ab903f0cce441229ac65f09623d3a285c35106aa142a299c4bf09ae436ca774519821216fa285c319096216bc3bd91b28a071f7c09f449b865a126a27fc5af07ed13e6353915e89e30d441ab865d095e441495144d786ae0d4c08c8456889b1134241844e88e304dca43810e88bf131c9bc440f881e3a2a20fc54f08310ffe13487a5054d0efe128834c86f34154828835e843b087485940a9a07e02a4446848710220afa1b3c325017a2032186d45f169230dc3338c58855b012c1e28f2084f30c64384832d055a117a11dc0c10c5e4c2c25993ea840f430410342318fba20443ea9051065e12e425585530d7d08861a082570b2508662d78066840f0fa409341fb8b32107a004c0090e6907e6004850a83ef002418641f5801207e20f6c00907fd03e600480f8816f002405b40b3801202ca0f5c00904f1074e004823a83a3002432841a9801208620c1c0092aa10606004820682ff00240fd4171801207da0b1c00903e9056600481ec82af00240f541558012074a0a9c00903a104e6004818281db00240c04099801205fa041c00902e1014600481628087002409c4041801203b2016c009013100a60048082804b0024028401f8012010a00bc0090059002e1a0833f032500261b381a900161bdc1758323001606a41b386f702ae0bac0ac80088017002c1bc8153004a055440980e5005206a43a681a90e9206a41b386e10df2007c1bc801702a600940aa800b10260254004833f008100a61b381a9005208843a0847100120b7c0a9800b02ae16f4012800b09fe13e4278850311a2237c46a88eb11de0c5435f87ed0b4a4d2a110c37902a600940aa800b10260d9c17580eb044208c41a688d484630d9c1bc82eb02a600940aa800b102603ac11084ff09e2140c27c88df0fba20442fd42218016055c0a9906e805300241b381a902ae00a4175832302b338b43a3402986f2054c01281550016204c07281a900120d9c16f86e10df2007c00b8095005224440ae838301e900a601281cb069a1f54828836703521d041bc8153004a0554005881301ca056417e80eb00120b7c37c84ff09e2005c014810f054a175c1be863f0bb60a4c2d0415986ce054c1bc800b02aa007c01288130352002437086f9002e0254020c3830d910096004800b0d1a19d41df833d0aaa08c44aa400980121a3448e894f10ce24fa004c36705c20c8c005837902a606a41b382e90dee0554409800920ee0394012874128220d0a012c00b06f206a41b382e90dee0b840aa815702a60efc409802506420102012c02503520d9c1bc82e90dee14cc29a815500160efc46788e511a61dac0bd8f530c1e3d2a012c15903520d9c1bc82e90dda054c170802505fa0a9c08386f70a6614d426b815500160efc40980870a320c5c1a387d90f0a04d2012c00b06f206a41b382e90dee0024170801702ae007c01282208a6b05540058864877f0efc2c445338016055c0a985db0a6614d436085bd11de4e6c46945338bb606a41b3837905d21b8437b86f90016055400b801f02a60efc40980950a660c5c19683470faa415482885350d8203641c1869109761cac34546c186ce1b0c1704535803e0de400b800b03520d9c17486f700120b8427f84f902ae00943028733044114ce1df851986ce24740d4837905d21bdc0058155003e00a40a98123022e39fc748819f1d310efe28c837886cf06a41bc800b02aa054c23283bf0c5a0d9c2c485198d1a09344a243bf877e19d41b3c00b02aa0de40a9846503520d9c27bc6f51ef90efe005815506f208d407284f686cf1b04005815506f2054c2328561035213e4278801f0052162c2c788590c6618b42aa853527fe0d9c19381230a3213dc416824b077e0f1c23785328d83002c0aa837902a611940d484f909e2140c36e858b0c5a21642aa93ff067a1b0242cc675105b0de400584f702aa054c23284f909e2163c1e2839b0352162c31686331db23e047bd8f83105a3dda33ac68d0ce91dae1bc800b02aa43da345c31706f2092c9948992834f069c6d64621834236820d4c1a906f2002c345876b129e24fc2558589049a25142aa89552a1e188448e476b83521a3634683788d87005c0ab801f004a1c341a082208d1706a41bc868b0d1b092c2c4468b835219d61bc88fd047e1622310c33d0461)) (q (ReplayFast.packedGroup 6 0xfee25484cf10621f7c1fd836507dd0fee25484cf10621f7c49d89f48417029425d84cf104a415495583fb272212ec267882520aa4aac41887df07f6111470c85f1041617fc53343fb8e9a1e9c1fd420b84ba032420c877f0ae2082a1fdc94307dd0f568328140819b0cac4a040a5898a09ac0528ac50976133c412905521c62acc3d3937b0be212ec5688acd0e9a54c43f682ed1556051c065c1110acd029613580a50d1a0cdc25d8767099e03340658825104e415482c81470222159c451868d02221aec2f785670976133c41390590b5213149bd85db2722044c495872f07aa22dc58c43d5899e20ac3b1882720b216a43fd85af0fda43d430e890f16261964331856306c60fec1fc848b07aa112427380390eb91cbe34685670f4e131458e8bbd02120d8c2248435124a1cbc3f540a584d60cdc25d8933099e0324065882520aa051c470894b014a17c412e9205041624b42b8494b897609ac267882520aa2384413905921c625265b1916d14b923868718b56814b072c088826b0976133c41390590b521fec412905521c62d8c48d8b5f0b5e43d45ac865d16c21a9c2f78b5511c20fec1fc848b089200e403287730149251e05e80f28417395c7c9841904161dfc7b249459cb23d9c1058f94914b4c643a288a492870924a6f493992722c7a4a0c2410b721afa49fc4df07dd24ee122834c927322c458c4445862e111233ac3190ce924d698c8673003d24ce3b38e19260924c619b8ab2925f11fc1aa492d8efe427c2f6841883ef45040fb492b973e2e940548b0e92531b8437c846e924f456436d49258dc21be423641998efe0664a7449238bb64d6a34cc049008e1a649ce49219f0a3d7c0d08dca8e9f13143d3874e923f23dc2618f15215e0b14239491d80960df2397c8f709863c549bd855726661cba475c5dd29f106663bf81988abf1aac2af41ad835a06847b740c7a616031c47549198c86190420c851f07160e542c746058b32152c3138604922f149c153472f898a1cbc23949158a3e50ba489c4c526f524461e783cb0a4643ea485c1871e59242621d890a8b3f2424609439387260212246c4c3121a106420b8f2508e6123435e859e921b0e2c4394833823e20ca485c6b50e49242659980a91855103e2078ee11e9a067c7cb4907a86e080a482cfdd1b9606947af490389d22fca47fd1412a5123f67c78617203e184481246178c1a185c81045d38ba6080247cc4c308ea161c1c586430c8a51fc2f6804291ef1dfc8e58f2b032247749c548f38966031c9c488ef9ee2428a0fdc8e9040607ec2e7459f8b3e1812476c491119238fc23448eb83fa445c474c2030a5607f2473c18902421faa250c4a1276a001a472c4ab09522b9a471c745114d141e2fe850691c32d645ab836316a9237e1e4804b079d237626291e691b7190c320857b008523660aa83951069235e2e692f480db1514036454f898a153a28ad16f04010bde23a84c30716161c17b851491ab4154828845da5024d7c8dc441188221172334c70d037e19a2345c38b276a4db434583ce8f9f1f3c75148d380f242723b3c4bb0ecd23467928472891b131424648cf8242047c00b48cd98522cbc0548c0e9197232c58d8bd70cce2eea465d151163a197458948c989223a222d1c5a3003d231e13482dc8b9b17342e2801e9187101c950840a8e8b0c9490a874491831bac37c82a2917b0e5c0e946d78dae1b84151428b800a0a2a3f3cddf06d61f9c7f648bb963e2f648ec8bda8aff15fc2c2801e91730e54355846e8153042405448b7a07e2ee2459c2bf182122be21d8652915b1064455d18d06a9228625388a0914f4c6445286ab0bda1d7a452c04303d61604a7048a397622ea481f8b1086a314fca41849309be16ac32c8350914312a4609489f82f60ac244cc07708dd221e2f9905c834f069c76b4797803a004408746d58a9608d2278c6610da9132e08484f087f712a41b184cb0f2e0fea440c2bf181121fe2768e868bc712bc2588c0886a30d442f1487d8682026a43dc32d10fd21d6257948290b31c3c85c481b8c8e0bce34d881f103501961798064801f0bcc00745bb85e616ea3aec2f30eb920261798808903b0bcc40e485785e64792273c2f309cd206e179881a8d2f0bcc34b471d895e199c38e482d8ce219cc0aa444d863e4b921b0c3610899206682c87090eda43e2406c31906560d143eb87090b6206e43b692bc8e0f096438347ff894e30c2144d2ff05111fb618e95308fc3032442a47a5a5562e2a350c7410d411dee3d481b287cf41d40fe83e704e207a23b5c2bf185d1a4e25586930aed1cee2b486248e6b1a0436846c9865e092482446c3912e421415f46c18c1a536a359c58710f51a8670385f10d3e1a9402181eb0b0218ea348c7d5069108c611893dc8d1b0cfc35d83528d17148c0fa46518d561a8400f45fb814216262d291968aab0cfc359873e8a9f1aec27e453384920fda28ac38b07ae4eca1a9c4c706a5031625983d7098612b406284a301a6035c21e80168a170c941b7c0bd02810d5e28a948286ab482c96142f7a8fe0f241b7815485e70bcc17b83550e1612ac328435585e60bdc25c870b130a129c2c442f785ee0bca1a8c8570d350bde4a0897f134613041ab83550bfe11ec3eb42f385e60d4417b89a289e30c5433085550691123635d848d26f5) (q (ReplayFast.packedGroup 6 0x109422885ed15ba2b5c1fd82bf20b23c4c26c88310fbe0d422f6c42109524acc41887df1276231418c8a10891b47d419684a90842301c56f80cd150247d42f69331051e1d1424645ed964a12ec1b645b58bda1aac1ca9202819712a42128421065a2b6c5ff83190196231460040cb884210942548bed09760c649798b6b0a2e0a3c0658b22889f099c254820f071611d419693310fa20a3a133c0190842083c133844f095216d419684bb0ac6133456e84dd180d16d62549391156a12eca87856316d9113e133820f0952113c19684bb0b6a158c2668b0510621f7c49d8a42889f12a42f8935b01924cc2133c019084a1084107832d04ce12ec2b18bfe84cf083c00c8425065a12a4227868d0976099c2b18c5e889f12a422745b5865e099a2d5c32d0b2f12ec36d457f865a158e25584cf86321b6a1eec32b065e2ba21b6c3150db5083e00c826b041e130c1b68ac5173a0cdc2138baf099e47d45d994fd1e260fec919828f2a1e1a042ed9059019204445ab920508361d7c1ee83df11460c8c0d482df126a401a267c33704d648cc147950f019204445ab868d17663c4ca7e85db0d0224ba1b6c019041e09ac2108425174a2e8c561833706da0fec82c916d14d624ac3a29233051e12360648111114d0fee25d887886db10842128ba3174a15dca878825104e2d5482c868d22da2e9c3a38a6b06f209749de420f841e0fec03c826b08ea0e2c98684bb08ea1334a87882501ca0db41c186af16c90fee00c820f00f209ac2468425158a0fec5d9448d959a2f541fdc33704cd083e135801907f612ec10784cd17660db4412420f8976133441288270b5241641b68ad317b22f6c5df88bb066e45b432e8323246629dc87a80c9017a0fac486820f02810fee00c868d091a17c49ad80c904d60fea264c323035203840a0448d84d6113c212950f16ad113ea8783ee80f3130c1c5847528fe1a9c27c85ef240e0e0c21e93b500f217dc2bf88df01a6005a21cc5290c890db619d836c87f7543c498923287f3543c5b143b3962202a45d443b1898623421b6c38b098641548288149028e0324088935b1e4a176c396847284cf48cc78980c91245082e15f8ba8829f2d5c135950e814b12a42538c0c80331144052820b0032239425d832d099e2094413883120aa41643ef90e32a060db4a6d84c90a7e0ec4365814f156223c4556948326fa16ac2da881a829f1b2c47284c929b614fc25d84cf104a4154871882720b211440a78ae712022b8441c948326fa18342cb86630c8e16eca7d414f8d96239426494db0a7e1c2c19684bb099e209482a8147022620c43ef950321c6209c82c845107660c64a41937d0b5616d4323869b10de099c42b814f0d390ece47284c90d02536c19684bb099e209482a81471c32044487188310fbe2afc13482df218e0c1c1d983d38ade29321d9c6810bb6032405e93a503e307c488188bc87630294105801911ca0ec41b6435b86b62b9a1d8c32d1c32032425d84cf104a41540a3811109921a04a6d85db11590dee2d7948286db239425d84cf10621f7c2ff8b04867348ec09a4019841602942288ad309762b1447d833b095243441b684cf0bb614fc41288271052415482c876121c62acc5688821148e0ce4365801915560c7438d87190b56187200ccac51042291c05e833b0952133c4129055028e0444413905906da1a0486885db0ece032416f8269218e4d449d2830706fa00644538acc803316bc87a81f1220619541cb801886732b445678747158e197487a85a50b5e2b3412e837b0c79083e083844e841713ac105856307f6082e13584bb04161b2c22884cf104a209c41590550ff641643fc848d0e160ce4868836d0bb617843408767284a438c06481110226083c2f781f106fe4b0c1e987cd114624ac324869b10de207c21c884506c60ecc1d883f9011a1eda30ec5b50cb60bca107c4bb091a133c4129055284a044419c90d10ece084c064836d0d02176c1059319098607c41cb820f1c724b0c1aa81570dd624941ef816d0031123605284bb099e209c82c882520aa082c5d983370ece438c0a380c916ca044435785ef17b6208453b848d0c3a2c7c81f8bbe8c3b1abc2f788e2891b2f6c35784cf104e41645ea87490b5e54c43f690f5062624e432a82df04d21bf43f5885b054111ae1b183b307f204b4235420b814a082c24688a129be0de433b448d841612342b1c4b9099e137641887df104a0de41a6448d84160fee05284bb099e20c43ef893b0bfe290a105c26b014a12ec267882520aa0cdc3b38147019204443a3820b21a20db42ed82130d0207c4107cf151ecd082e0528747066e1d9c06484bb099e209c82c8bb311762f6c4108a77041609746b189451f2a083c05e902b01e617b403a84dc8417029425d8bb317b6208453b84cf104a41548718b65104e416445d8747066e051c088876701920fec105448b820e50fa1fdc38b0919082e5df8ba70e8a4efa052c0a509760cb410588e5099e209441890550fbe051c08892ab2a060fec2ff8449957e159c55843fb8bfe1a3455f420b814a0fec10584eb065a12ec2678825106241543ef81472556540c49d811108920d948fa8a1a88932dec2b38b30841713ac10543fb814a12a410591f5097612a426788310fbe24ec1969503104a4154955814702220fec2b385ff13cd) (ReplayFast.packedGroup 6 0x1419e86af0622164c14682550dfa1bfc23a925a841706fc05e832504ae080c2d281f1065a48945bd84bb21c6415441288b2813b0c5c18a8a5280bf028c09c809d0032082c27c92b1098a0cb412d84fd0be61a0435886b70e76099c166834900be1f542b090550c7e169491292ab16f50b365bc84bb04d70cb4979420b89720cbc2b18c2924e62dea04ec1390146082c3a687a709f212e4197826b04ce158c04e84da84d71d3400c833d014606fc12b8325017a1b64375872f040600149a9859920d2193c2c982cd04aa4f341ac88cc841704e4051801904b607c42a7826709f2513c2f387d4827300640518333097604e44709055041504e63fd8baf176209ac09c8a6d0ab6065a09ccbb102720eca3fdc6af110e2ecc5d8826b06762ea4054828f0ff62c42199c0a3066629b44038baf0f9a2ec2403c0a3029e006412d84bb0146153c5d985e7041720941054333817a0c9405180190976201c4058b57022e0ccca8784a5282a0e9a405c0a3003219dc080826b109e2eca403c1f1029d1fee088869a8ff30cb43fac31725e51dfe412883120aa1f7c47090e30efe04fc5bb44f997660cb427c47cd8aee42140cb477fa1c6297a21ac435100d1db619e91248ebb4634065472f864a02f412b90750b9e1bae19281bf017a23a236cc1bf0b79180600c846b8bea0f9e12d80d9238907ee21284d083e3096c19e8325037e02f483a88e910b2010c0209354814712a425d84cd07ce07c425d84a900322094413883120aa41643ef90e307de1094051837b027e38645338325017a095c83a81bf11d203242e78599046a130c90781fa814707c41f384bb104a415487183ef084a252c23581f107ce006419281bf017a095c83a88e90b4a12ec412905521c60fbc21284a90b9e166482e8b6501462d62235c1f107ce11ac41390590976209482a90e307de12a41bd88310fbe0efc4fa446b83e20f9c25d882520aa438c1f7842510561d8c5b0846b14ba16cc30b89e88147209482a80cb284a0dfc1c580a316a911ae1f38019064a02f412b90750b4a12ec412905521c62d84413905916c643d432e8b5887cf12ec25483e70999108606c810087cf108419681f109760064412883120aa1f7c26981492a060444064810107ce1abc34d846b14ae0efc4de446ba7f2543412589e487cf00640f8842109760cb441290550292032408088310fbe12a43a687a70eda0e142f34101867a0c940df80bd04ae0f9c08040a390561fe441385a90ff611aa007c1db0146003a210c1f1097612a400c86d908421334413905923e22f545ed8425097612a4410872f0dd629dc19182df1c5a47fc300905c8e5f0cf419281bf017a095c42c907511d216940a6871b01920bb43b344218db207c425d84a90032133435784bb104a20a482a90a10f0a509408885ef0d3624ac21086eb163a2ef450081090cad1bae4108a730fda294236cc1f1097600643a687a70c1a209441390590db22f545ed872f084a548c12b8a7683e3006437581f10eba12a425d84cd110e12ec2548825104e415482c90e30efe2e6c8b694830f9a29a23bfc82520a246e42ed84bb065a41540a480c904b647123aec4bb09521abc266832d0976209441890550fbe134c0a495030222032434d875d22b648a20f8c4bb09521334443825b097612a4412882720aa414482c90e30efe2d944a48b63284a4a048dc8729037e02f41b381110192176c34085a50e360c74583939503e11dfe4139059104a221c12d877f02720b7ca1887d197b645b453b477f904e416444384a90efe2f6c58f916d063a29dc38d87cd8b4a0d9a3bfc6af104a414482a825b2862509494091b9022203242ed84c31c720d5449286fb0c851bae37584bb095200643bf84cd0be60d04196825b097612a4412905502920324980809b0f6d1dfe3bf80188f6f0cb425d89268eff1d1c2dd476d8db6158c3afc31715511d7619e825b064a06fc05e836710b223a40a645bb84b616ea375c4bb00321bac26284fd0a9e1ac435b860d104a209c82a905921c6252439dc04306cd1bae00c825b097612a437585ed104e543c82c8b650e5f0cf45ed88bb22da29dc396c1bf255a0a2c2de46eb8c1a209436cd0510e521a048dc85db20aa50940889281019222ac06545e7a0a21ca434091b90bb64154a128111250203242f3833d28620624a2c921905d60c040d48833016e0504248848f119211cc23f83bd01e51a6e16f8eca8d070c6497946778e9a1e9a324c0d926b518f625d86828c3b176c4324617849a1cea140c7bd0f5a09343b682808c1b12ec2f6c4a9099916ee06c85f51231165e198817b2935165623a83828aeb055432045718fea2072289c38b019512762e492f487bb3c54065435b8ae2393c1068e4a841f155c99940cba0a24154261880b284a1ca424e88428033083c065801907ba13e427592b310621f7c26e835a89f330ac246c4bb0ac5099e18b83191515006600c820f019612348fa807909d612ec1968267099e3092246c20f01960cb434684eb0b2e0c64a878b7a818f0c9406343718c5a23fa018c03106e1032e1f080ca83ef46940fb429b8c32185a145c29b0515116623a84f8889f1d042ba44438db2110a07cc33d01f10fee28985ba86a321542ca4267884e2b545ee824908b1032e00c820f04ce113c065848d0972108419686cb0952)))) (q (q (ReplayFast.packedGroup 6 0x12a499f92db26420c9c14687d50fae1f7482a90591022540410582f5019a13e217ad2ab14c10a36254875b05160c6426f834b14c2090455c428b9532111457b418f813602740078019031e12a42f3418f8d4240ec0c781fb8fba2044306418f89a20cb4a81818f03f628b20c7c82720b2209482a84a92556134c516811106f62d142b38b8a8137027425485e7013a003c00c818f01361d34849832d051a109454b8c4b019a2bd204dc019001e02740c784a901360cb4145409b867e026c25487b6831f40ec196818f051a10942468c4a851b537ca52831915ee0924625418f817a0cb4254825d031e0a2e24684f8837b41543d2418f8be2131c19f80990aaa0d4c31f86b9122a07aa08dc5eb003d03b63a085f3267a4d5a04ec11b013a003c2548019064603b425b84cd104e41640c78269037a0b7c2b3828b097906f600c800f01da12a425b84cd104e41640c783f505ea0a340de42f58e9a12a48b690930b3106f653a953114e5063e25482f48257046425b88490c06063a08dc11b095204ac25b84cd104e416404e800f037a4abc17ad50f129106f6254848b0add046e254812b096e13344139059104a1f0c04e800f0be206f43a092db267a4cfc703856f12920c9c340811a837b12dc2668825102a0bd406c88490232063e20c868106fe116a095c09d003203b65378bc7097645b444688110bd9027604e812b0032003c0768391031e06fc1a082570dd61cbc0de84f3260d063e254818e8bf30cc444f40ed895203b41f3818faa1e063a2bec6f90dee3ca223dc37d05250f9e12b870d0682419c0df83210afa3c74068802524a208ba1c8c4a9072210945e1412b813a003c00c80ed207612a42b7812b0915063e02f8ab2825715bc05e84b7099a209c82c832504ba166417a831d0e361d042d28203060e4cfa076cb5b0952543a04ec00f0e1a0f9c83483e7001e12a400c809d096e133441384a9017a17e4007833f0e1a0c8413483110382166430080ed02560b7c2b384bd053e4ccc0c781a8825710dc25b801908f21d34713847b07ca4072076c0bd067e1c341908269062207049a9816901da04ac86390b72666063c2ab81a9265e1cfa095c2df052a1d34095460187ea003a04ec33f09522b244fd8bb5097652f415f81110ace2f14263809b1786109404e45f980be2b1a2ccc05f15a10fd619f809a87cf0f9c81d800e87cf003c00c83e707ea12a42b79393091515be02f8aaa891712a425b805f15a21fb456643f589520bd602f8aab05ea2b3a1f3cb1507ce1aa419f84bb08be2f1c3f68bc287cf2f1425484bb099a209c82c91d9178d0276414876110561d8c2b483f526e21b4a007c3e7001e006424584a9065a1d6c04e448b87ce003c25480190b32179c54d84bb091615ba2ccc4a90b32179e25b85b3899a209482a94ee8b3f0cb4a814599897630cc15f88310fbe28c449d83bf15f207c4626448b8fba204415f8c3287cf12a409c83e70916003c00c84a92566209c82c832f0b324fe48b6824b145d166619784b9099e2a62105c20b1491136e524950d15e9134649d83bf15e9109e18c9531127d0f9e00783e70952006409c84a90916109c62583bf145d122e25484d087cf003c00c84a902720cbc25c84a90916136c2cc87d50fba4144408872b057e176c1f38aea8b330cbc1a4831909f3543c5c544db8952134449d8a2f09be27ba245c4b90916136c3ee8811057e07c457544db865e0d2418c81f115ed122e254848b127613463ee88112565122e1978a2f06322312242c5631895109e18c84da87f30c54125815d28560be413f42f585ea2b42145c35d00fe450ca0440a5842606ba007c019014a003c90b8bc909522f543ad82ed2a622f6a007c0a50032003c254828b084a04e41c8c39116b5003e052801909520a2c09c800e86cf09340ed400f884a12e425489370676433c95c88b10ece1a04412882710562b2482a87ad0ec64284a128a6f0222044c2d989fb049a185c5e2869b001e2c52145c1391785082e8b68af6814b12a400c80a5242e082c266882720b212a414581f106ce0fe42d2871b051b0bb43ad420b9792082c5378bc70b721eca105c4a903e2543c5ad40a58032485c25480a5027212a41468a6f09521334413905904150fee06b8359812203ca146c0bd064a097419d8ac9099a3c4c4fc88290bb603243c284e301e6122c0a0428b8fa212a409c420ba2da2f1a09cc33b0eb50296569805f1791028e38182d705aa15ec999409daa1e2e3202fc3370eb5006602f801923e2082c00c805f0272028c145809d014a2a3418b8358814b0064051813900be082c145809d0972029418b877f057e2a0a052c4b9014604e400c820b0516017c04e832d07660a3204ec32d02da02740528a8d184e228425d824f0909029604e84b906924d74a8487dd0bb6129c05288110c922f7421384d08767129c36d428b851618021acc32d16fa0cce25d92f2859b191c1fd94fa851700640518139065a082c02f816d04ce13aca84859e82db1abc19e832305be03e413493190d36239c8eb801f023e05c49f7816d002e0a840e2828a8417006402f820b110e41742fc872e8417006402f81390146082a146d42116e1082e10581bf017a0c9412b82030b4a1d24146832d244a2dec61284bb055e094450f428d837e02f4192825704061cbc2cc84f30db2) (q (ReplayFast.packedGroup 6 0x16bc5e78b9126c248720bacbcb15f62d1c62a8b8f02d7045c422407980ce386c6e395170b463f1c0468df300f23edc1f68be081fb020c17080898dee4c82041c02f02e6020c3a682eb1c3a3f747f18fcd0c2a0fcc60d40838112020c12b817301e203a419280fd02d63c5442788731dbe1e5c285416b8d520cfca54808b05aa0b64102826f1be6183427c816b002e04840408559079a219207ec08304ae4e0c01780e901e20224041825702e608f415d885b275e078448280fd03e62caa07ec15b064a1c34286827f0a16014c0ba84ed01fa0c443998fc90c2a182c7ec427f8e1a138c40f8733069a0c5418887d704c21ef413f810910ae302a286c5cf17950aee03382799fae371c0d28f5c83e72d2c2d78b46811303c4017808305c2095c11e80891e2a0b1499086f912520f3c43294ad03e60d3428682790faa108c82a8144811300bc041808910b60b8419f870d01d2212c19286f90afa07846f9831110b20f4413782bb0c1a13e40b58017010a0e5c4328879811a21bea7b8ddc90cb2fc45d087bb1641216e51b8a190b5e28ca42bc5af1871212e99082e0811303c40b9808305c21aa4044823d04ae019c15586cb10963c5416293210dda1be46f28eb7202a40d4046806d8c8e01b2425c23d0106095c033817305c24c8437c8de5206206947b54083805e05cc98a80830e9a0bac7f14083805e020c154d3150551207ea0e8bce8eeb2fec53e8ad917c219d45d045a3970e049c753449986ba0b62041c25f005f05cc11e825d04b61264017863905a2020c2d185fb1dfa00d40ae8a84810700bc31c81730b02020c703402f8932096c12e860702e608f42f8863b0e82168c427881f02ee1dd40b7802f061a3f7c7e5884b08663ee2427cf1512161062421c84f00191cde5658bcf037222a22d1c9c30b4628622fdcb4b14aa2cac5578675162d12662f88499267a0baa2d1ca370b72210a24cc173092f0b8c2f887410c761bc4372857b0b021ce439b8305060e125c24c86530b4507ce5d68bcb08462e820e6c0930122005a0b9c173039a0bac12b82e126421c340f981e50b4a08f4033825503de03c42be45cf986a0a0c62a450d96960c642fd42798f76310a0e6c1730baa18ac175933d05c105ce0e6825d02e6147c2e780e9056505ce11e81cd04ae097448185a500ce095c0f98279032a3c543cb807b02e509e60f7881e80cf28dc4fe8a1913aa0cac03341cd847a1754925862b04b618d431b91b10a1a4cf401f8193024e2e1c7498ea91bee3a047529361033e270c4fe89d513e2073410982788a1b08f42d2825b0c6a46c4421881f00161432427cef700763bc2422c7092a4d210e51b89fd13c6275451a832b20c50b4e1868fe880c30184169461798ae094451c4009860e070c0044247848e185c57d82451465091e5658bcb048e27f211ac0d902c608d2267c32d099e540a41cc249042d0d7e44a878b06bd20ae12d85f510c920860bb946082771f1409d481f81e24eba40ec24b04822752268d28109a246e240dc9e304c627c2405cb01172605ec51c480782ee46c4a8947fb9efe0b4476c47ed823245823e8c77f0549087626383d7043a101a3dbcc21084e2b8a0a2c145182917ee9938b40881b05dc8d8840c83af50ac2fd81d68cf30d1c442832f160102ce06480b283ef1304a2340b389861e8c33c81f7072e02ca3d2c4c701b2506a059c0b3232d029e3b980a68eff02fc1eb80c511851d9e3ea84892945111e21184468e7730ec3368aec8e5f0ba47ea46019496298c87181170c011cae185826d02991c8639083488e0705744f846d3801a0fcc77c434f865e2bfc51b8b4b237a0d3c14846b98bb6192235bc1c326dd1a6e19f94648bdb17b44f1468583ea1cfa334c33f216e431c107873e8c9f41549b5461784a209244ea460d8382440a300c4892a4d17b612583468bcf03248a545c9a4ea11122ccc741235915be0938e9c8553424c8f888490dc20aa435485d5170e3a9a041d0d9010513e6354817e886b13043858435257513ce2c085c90c8913ae1958245068d136e0aa88da8437086c22244d19e2a03249d444cf86f21f5225cc25720e912a61c781a8891709a4153445b871e0212213c4c10d910e46175876d05d10dbe7dd8e1d07da3f32199c5d30616245a133c3250cd1053e44787df0bfd04ae0958391001e00641918333096e053c19684272a1e4bcc28284a504ce041c1b744278d0a2dea199cc1716e62eac196831906650fd62559482872312ec1c882f5001e00641fa92af028a415441284eb2a010fd660b857f17550e4609583f505e904ae09584a70032003c1c88ba90f762c9a0a2d4ef295e4a9a095c019001e0e44a80882520aa109c00c800f05ea0e444129055028a032440a812a87232eac594832d09760e44a8140a38e82028a213d4ef00be2b12212c1070a090e463ee881111010dee3cc820085eb13ac007801905ea0dec2f38c1886f70bd400c800f02720cbc25c84cf182d0bd60078bb3001e006409c8baa851b415c222420b86ba3e420fdd157097a083c2b3418f83520502051c269067e1aa486982df229a11dc05140db847e4f62066c25b0bea036a04ec15d2689026e333947c801f07ec00c800f013a026c0c780cd0952179c105828d05ea4abc25d842685eb0cb426d428d888a0d9454b420b989604fc54c40cd8e82) (ReplayFast.packedGroup 6 0x36e01c802f006a0cb411e8315068e1f5482880db01c712cc05f8c55237a317431784c7214644ec07491fc81b71e9457f4039814e08f4196803904ae138401a873b186900e61968315047a0d2c3eb9059207e00d461a802f006a029c12f84b3017e0cb418a823d06961f5c82c903f0faa415438483e102a2036431790a3235e21fc89d815703ee051c0a48a2515221ef43d685b100722062053c083005e0196060870d013900e60dd83f906ce00e403280a6813b4c2c259821c810700d401787a504bd01ee25987d080f34c2c033c4b30efd00d60338b17006a2d34197806d969600bc11e862f0b4a154c59b4067806a096c017825d07c2019c538893d15962f445e789fd02ba18bc0dc831b0c0e08f42d2862b0c6e46c40ec8f410f5e177c2f0888b00d9019e11e832d00ce28dc2708a2480cf09748ac803504b600bc11e86790faa1f5c82a90510f5a019c62e8aa115fe05740dc81d7091e1172033c23d04ba0cb42708067152101b62d291b10e2e003432d866500f1019e01a832d047a1c2412d825d22b219e43ed87a90fae1eb43ea87b1005e181c1f0815d00ce06e406d8819014216942d685b7061201b40a8947904ca01e62178805101101b60be82170a6e06c2033c32d047a138412d8aec806b00d458b825b155e0cac12e915b14aa00bc11e87e100da18c403385ed12261f545a0905525a901b6017803504b62abc3f0825d14aa08f49c7806783722c5c19589e3161611140bd91e0806b00d44fe825b13aa28dc384825d1386019c03c8631122601b203cc9fd0f4e01b63dd8a2a80cf27f4195881b043500d612d802f04ba00d45388acb179e05740dc8709066e01b441080670e8218e43188083122604ec175807a80cf4e3c033406d863608f42d2862b0c6e171c2e087ab03f20eda01ac25d22b2096c0178035104201e45508aff02ba11143eb87d90f5a1d8406d80a11fc201b43a086310106316419f873f0d023bbc61c4079805e097401a882100da1d0431c86310106244c03c87bb152901e6489833f005e09744109159047a057409d807b00f20cac22284e10fae1f643d6876101b602847f084090e7e452434082c7186e517c3678ed5034a367a041c6390e82096c01782e30106039c42a406da71e01b203cc25b0f762bca036c03504ba456412d823d26060d1c3ea905500ce05743004067805e097441084971df900d612e915904b600bc11e85a50c5618dc2e385c103f24c0c1a387d70f5a00d4550809d15fd00d611e825d22b2096c01785c70c6e18ac2e081f926060d1c3ea90550b4a418c01a80670c0100d631b825b006a2bf2033c31d047a05740dc85c903b100d612d862b267a2aec12d823d0c5600fc1128af2805f00d4017823d01c600bc01a806d047a019c12b9315138628dc4fe8a1914720c6c03c4067806a01b411e806680db00d4017823d00da038e5a58b2b162e2d3418c84b103e649da036c03500da00bc11e80e304ae4c545508a85154629c418e807881c700d4017823d01fa394418a86790fae41640a2832d0a2e038c8d98c3481fb051407e8bad15c6306c3368c20828b317462a8bcf0cda2bfa07ec31d09621c6c441888f20a21f7c33c8acb179646f45e840e38f6e306a036c035005e08f40e593150baa1d247f182e100da3cfc0ae8b4b16562c5c5a6915b00f312c493b406d89aa0b443e28e7b207a37bc09681a51d860b147b9403584b6097407e825d00f20b4431a863900da096c11e85fb1fc63bf47e6814502ba0cb45428173006a0fac2c3858129ca3eea03cc0f100da08f4017825d04b617ec07e8145065a45641a387d501c6415403d8177236205bc26a82cb04f224143a3816b00f218020b5c0fd120a05ac3ba808d1b8237141d48dbc82d70f4436f8475093101e62fd8145065a45641a387d70f5a45a4277816b07e601e2071c15d03c101ee12d93af1e2a181c77e8ef71b3200344218ef10c6e364403180e31c021b4c1bb406d81e2096c12e823d00da18e416885fb01fa01ec175417395422a1429a8a9e80f7161c0b9877480db096c12e823d00f601b41704173828a0234a4a81e080db03f416282cb215e3c540bc806d05d501e603c817480db17ec0a282ab00d90516538815d040901b636585fb065a45641a387db0f5207840ae81af011a1dd41e786f90de63c647a28e8f00da3d0a03dc07b04b60974017823d02e6056c0bb820501fa0514175420594e21cdc5d641458bf60cb48ac83470faa1f5c82a905120b2051437c83d110f21dd20a2c1610c761dd42ed83cd071607840a2916d237231720b9c25d04b603f401781730afa1d1a0f0c32d03b72a842708a9080f7096c12e862b2496076c78a819500f610620edc25d236218dc12d817282ff0bfc8e84175a3de076c557417390d203f651b89c313fa286433a89d4805f03bc017406790b6019a041d3af0be2213a03cc31b02ba16e45e78aff088a49d406d402f82e600bc03c874d05d63f8c98a8257005e01e40b9874d05d608f401a8c1f16562eb40b5831d264e1a3460a4079805e01e412b82a880f303f4041802f02e6097c03c90bf0aa24ccc00881930016435435482d705fe4b2203cc02f04be03f4041817300f20cfc35494a901160b5417f82050a4a05fa03cc23d005e05ac0ba80fd02e603c40f0807882d7307c5958bad15c605ac5ba41e183e6))) (q (ReplayFast.packedGroup 6 0x1fe45c241d5a59a088a0d1c32d0976129c15f875b1062140c530419d894e04e204bd057027d00c609583b304ee006405a83e107f20c8c90880bf054a06a406a8189012e03c40ce847f0b2240746f38031075e40ca0cec39b034611e4018ce271cb6379c018819d052a07520d1c8cf0725025e0c480d506b211fc9de8e271cb63db404b8591206614f40d1857887f30ecc06883db88f21cba068c277003202d419182a5035203540fb40b5838a034405a43d381aa1caa1dbd50f14cd0ece13b80190f4a1d2a1b3c0d909590d86134876d01f30014150404181f219cc3388171030a00a402090e480ab20f402a4351874a404a1a7c1bf018d0ce602494aa835b37ac0d694911f410c26a61931680ab015415340bb81d63e9405d830886370124741419d920a398c0ce430f84ae06fc19092508613012c20342e38e1a131c20e42cd86460a9215bc6fd0dfe161c23b40198032003c15b82cb0256109498542cba982017a15dc7d5077d0ade00c800f066e4a9c82a88250faa017c20084ab2982111454942a997724e5c5df428b9172163213fc6410c8615ec01442658be2190a00cc01902550896358804284371d041eb88550be2131c70386a501ae105434f86b30449006610d8019001e099419b84bb04f248cc26680c910621f7c222933910aa0a2c1788a9a84f312ac3ff4265843600640078337176a129c91980c9267221543178a6f179216943d98bc6846706e411f91aa844b00a431d4223896618bc05f88ee8437076400c41e1834a0fda0ecc07b0c5e1c3c25085c702a900660f0800f003207645e18c4b063212ac195950f051e23145c481110ace31320ecc12b0032078400781d904920cdc19184b324220a9405f810b043618bc479860d235e16940d486bf01ae0e3c618835118a2087625388ea843702fc2598249066e0f5c3178407235e169443f85d10d7e11043888c31056e129c263824911d619fc18b8a9a83b32f1c255833711d60a3ca878bc90222159c5ad4019803207640f04205a9861c020ecd31906460a94317807b03b2173424f80070d5610b203dc32300f507e62ee868683e7030410041e1801e0c8c25d833703c202f40f9847902564844152874d03f212141248e350c1a03c407481a911e60e3c488841883f32f145e394c1176a15dc32e88270c5e41649e241f3817a0c8c00c84b324220a943a6877f03e60c3c002867a83ef130c8e741e183c207dc19b84bb090a12ec12483fd151e1f3461841f794de2f0c3e68bc683e712cc3bf88f31a4603a425641e18646006415281d989661dfc317870d28de12820ebc6130c32077a0ddc1110bdd05f62f2893482770cb424640e7898a1662071c77f2615003e0078aab09760cb42b18ab0801f003c073812b02fa038c0599331019206ec05e930b027609740858151039a03ca0ddc4bb025602cc266882720b20c8c0be80e32662032425992110c0e0f8436581bb04d20b7c0eb831907ea124c33f85a50caa08f401182a1017e546c20580f30a6248341ed81cc83af20c43ef83d2837712ec05984cd104e4164a87832d0eb62b040eb8abf11ea291426c8f1307ea124c29f81b18b5a0b32071c0b301c505f60958741014606ec0d8817c83af0cb455b868315dd06ee2e5825d21c205420d8c32d097606c42558a4d0fea2afa0d8c32d0976543c2b18abe82fb2b444338ab281471d043d380a281cf04ac07384bb01661334413883120b21f7c0be80e307ea06962d2862e81c72b4c19d813901c62b220becad116060efc4ec40e782564844191800f054a042c05984bb2a1e1334412882720aa4164073817d0ace38b425e811100fe134c0228acd032e291a0bec4bb099a20c43ef950f15662af41df89ca81cf2b4423e844881c753e49a79232816712ac073400f8256003c19180bf054a041c19684bb0ac62bbc25382bf2662537441480c9047a1e1419c400f8166003c5688577104e16a45688acf06460a940838ac702fa19742e583611cd502ce095874d01c6069419082a50216041c25984bb065a14142b181b115de2bdc25380b3266106c619684bb0a0a158c1f18af7022e1e9c55f41a5959e2b442bb882720b2038c0608ac70cba43d4259858881c71d340be84bb065a06940718563062e0ecc57741a5865a12ec0d2856315dd069619684bb094e0afca87875b10621f7c0d287a705162bd43e68a4882fb12ec0be41a5957a04fc522417d959e2b1c56894a10d85003e0078ac482eb129c589417385f217e20b5c2df0d5219a20a8c0c10b9653343634145a5d217e209dc1c1235103f646b801e81cf129c57740e3949a0bc452740db8956129c59e40a786321d7a04ec0c10b961f9436340838e120c6c0dc83370fe61cf2036c185046500e63fd8ed90ac21f141658ece806b454c0ec402f807201b412b8acb162e2f3c18e8035179600bc2d280a717a217740ef84af176d00be317802e80db03a401a80830e9200e458b8a7100da27f40ae8bcb179e16c401780ef01e2201c006809d0bb6183c1eb841909c63cec0f18406813b3d0479f82230f3e21a2036c03504bd00e601c832d00d900e601a803918aa00bc06d825701820d3c62e93650139036e11e831500720cb41a387d520a200d462a802f154202fc25980e315fe28dc0ae80db0e9231748dc85db07ae03648518419081a078c006860f1e75) (q (ReplayFast.packedGroup 6 0x87a02fc019004e003c02f832b0976019c2b18b4e80cf017c013800f003212ec095832b0492019c8ad834b0faa41540a480c9096602fc159948b0c5d019e032812a80bf009c007870d01c604ac00c8b1d0956017c58a84c70d4e019c985830e81c7009c007801901c6017ca878b150d1a2c1a071c175004f04ac0fb818501c61eec0de812b096602fc07181f704ee1e94263862f052a428c2d2930b22760fd4187869b111e1a9c3ef8026843f0c942858257037e087c23841bd85c604ac25980bf01c607dc13b84c70c5e0a54851832d261644eca81830f0d361f5435381bc85c71eec071c12b03ee06140fb82e30d4e1314095827701c60c3e25980bf0c5e0a5485182a5227652ca071c2e3025612cc38680e285c707dca6084bb025609dc2668825104e415482c84b3017e131c0c2862f052a428c2d2930b054a44ec189869b0e3652c214ad0a329120b8a0fbc29503ee02a409d8bba852b1a4c0fbc1f717ae0c5425d87bb04d6313c3468b9883ef0a5413b80bb898a04ac259870d07ae1a3431780c503ee019c9fd82e5017611fc09187ce852b0a5425d83150f760cb413cc2790db50a5614a868d061d0a565e3829517790d863d2812a86b3161c1b4433181b21c8a187cb630c7a2ef2176c2ff29e50a3e2fa882b01b253b20a6c4b702560a3c018830f06b212ac266882720b20cc43ad805f05da003c38c814d11950cc625b833106b30a3c018812b163a4c9c28283130b410c3e1478031096e0c3c25584cd104a41541ac8871163d0d6625b8331895616ca187c28f00622c741478031025612dc5a9811929de04e48b0878d20aa120c2ed88170faa115c99c837f14b2111420c80d9001d0a3e147831d095604ac25b84cd104e4164165c1a50e350a3e147812b0f4a1eec1658ad085e318a439f428f851e1eec19d94c10eb50a5625b82bf094e19843b7947c851f1eec5ed427f8df23bb2118d05520a213442a341818be2131c04c85550d6e18fc2c1818081ab0c6425584bb04620354360909484cf0cac41c4233866208ca10dc09d2931026e257809a831b0cb40c641f781ae07da0ebc2570dd5071612b86d88363003c557401984ee0062058c0b10c1902b624788ec815712bc28d4003815a000c05541a3875a06ac84440d5895603520cbc58705b5063619d833715a506168fa821a829b1d0412d85f3229a1a7c13f4027804e2ae42228a6081f303e49f340fd830a053206ac1d7046103462f987410c8103363a38fd4818f372c7688efc814f0cf412b872c80831c341a09067014d00c601880410e1a09dc00c834120ce04ac053c267064206fc12b80c1016a0c3c10188e907a6005a020c12b00620c8413b8019037e39e4018812b04ee006412b8321037e030410185c511d202d4053874909664c2c0638769008206a4382847701aa4c6432880fd0dfa063436a40a7825600c41908277003206fc73c8277003200c4095874304ae0c840df80c103fa00141c8804127d100c6018812a808302d416680bf035203541ac40318976010419685630082029c01882770032033416680d1094e30fc62080a305290346196950f26621d6c14780c9022250640d480d1032e09a416f90c4832f2e6c4438b8a81a312ec19686db062e2a9a066c041014e09dc00c80cd094e034414a8a9302da0c5c9938c3081a3129c61f40cd84ee006402082cd065a12eca8784cd09b24cc414788310d02032408887df283206a406883b727f2092c4fa4041814e12ec018827700320334255950f099a209440a8197059a21f41918bd916ca2efc16f816d00820cf41b08bc9038a04640d4906b03121a0401041978976033425584cd104e416441290552a1e029c1f080310c0e09dc00c833b02723c4c952942525021a0429f811101920b34a0c81a901a2297448d8b59063e21b40d880ce819b029c01880cd17b62f5c0518b632982543a066d4c12a1e065a053c4bb014e15fc0538577104e416425580cd006209dc00c887d14ee22445df40a7819a00c413b801903460b340838505014e129c14a82790a9e3102053c4bb07c6045c282832d0db60c5c0538a670a9e2a620d1c0cd006209dc00c82cd2982041c25d950f099a20a43c28b6317b6153ca248bc6819b09dc00c833b24e60334255857705e20a3c91992a5104e0444064868120b2484416694190216005c0688a5d16b2197443640cda4e600c413b801903464844166810702160e4c25380cd24e62e121c9c4bb07c604449089273067648cc95286db01921a0418b9419002e034453341a3a982065e166810b24220cec13b8019051e48cc952811101921a04a0c801716c6034619e8189118d00c609582cd02164844191803104ee006406881a30956543c0cb83ef067a09a416f91d702e20d840e280170312431425e802102224afc3a486812a3224148b18a3c832f0b3406881a30956543c0859211064600c413b8019032e0cf413482df23ae05c41b081c5002e062486284bd0042044495f87490d0254644829163138e14445014197895612ec0cb9501057e2dfa0cbc825104e415482c819714c253bc52e41a381a20b340859211064600c41c982950346543c5ca439384ee006419e826905be475c0b88361038a005c0c490c5097a008408892bf0e921a04a8c890522c6290a0d1c2952a1e2d8c0d18b84852b12ec25394c11526) (ReplayFast.packedGroup 6 0x172421785d5047e3d4208ac1090cc20cb418a84c128ae47a41d387d70fb2132c2df8689022a1ef43b08037050a13c428e81a28bff0c642ff849b0cf21f5a126c65104a2093422442438486112412485a28d0706f412485a08487090c12783908cff1d240028fa88a2b3d8c7ff82131ca90dd61ba85148933045c1a687672a4d11360fd848d089a1262293c527054113a627494008cf738a41fe467989023c42334c7550e2919962d085770a5a06c232dc47d0cba10a2085c10b0599051629883f90a1a05ec0a246518812103412783e28c7b00147c2463b8b06156c26f84b88873148c21c463988fa112426f8482845f0c84188822f01ee02e430b45078722155425c8517096e05ec21183631ec10896283852f044a381a067c74d019d186e481925a8c270e440bd855485370a6c47e86130c3640e231bc3930b5e0eca31ac58b21f64f1a318c3212759186631f86450be21d1a145c28b0b21185e17f93b08c1b0cb41fb443389ca0d8c2bc4067a01e1352020c04100cd091e1d58432800b00141234601800a185a2fdc005103917ce002880a805f0014017430d800a0c321bbc00506ed04a600281288077001401d403d800a00f2219c005086517b60028b868b9f0014a3d45c9800a4c522e0c00526c116ce00293648b5700144d045a3800a292a2d0c00515fd10ae002842a8b3f001462a4589800a31622c1c005183d15fe0028c1c8afb00144b74431800a10c22bcc005185915de0028aba8ac70014585455b800a2dd22acc00516d115560028b5c8a9f00145c8453d800a2e4a29ac00517d514ce0028c0a8a6300145c04517800a2eda286c00515d914160028c368a07001461c44f9800a30ea277c005152913960028bf089bb001460a44d9800a2f0226ac0051889134e0028c4289a3001462344cd800a312225dc005127912e60028bac896f00145d044ab800a2f2a253c005179912860028a54893f00145954499800a2cda24bc0051681124e0028b16891b00145a54485800a2d32241c00514c511f60028aa088e300145424449800a29c2217c005153910b60028a908853001454f4425800a28aa20ec00513c5105600289d4881b00144e1440b800a27c2204c00513f910060028a3687fb001451c43f9800a28921fac00514310f8e0028a3287c3001450543d3800a28d21dbc00508510ece0028ae2875b00145794393800a2bea1c8c00515950db60028c1a86c3001461a4357800a314a1a5c00517f50c9e0028bd08627001462b430f800a308217ac00518b90b8e0028c5a85a7001458042bf800a2a8a159c00517ed0aa60028bfc852b00145f04279800a2fe210fc005164108760028a7c83f700145a341f789820cb408b942121c60bbc79741db837e51ac83a41bd800a2f3a0cec70f0e22007a0c2c31909d505d6292858a829b0bf45fa41498846218209dc2310fa904ae002812a827300145a6944118b904aea168a5481b700140ed8a5481ab21bc06a901907563fea06ac3af29a9033e00285d905a501161928045004a07f2054c00502c221a4505405f914640fca298bb880631a8c3924027867e0d4a00cc0050e06298a007c029003e160431f4005815200c406d8005006202a48ad85ab0031001601880a901b6009c17a80bf0966003c00280e3064e0cf42d2805f003202a401892b3104e41641fa950f1619017e00c80a90062009c2468b52803302a40188b1d0956009c58f82f5001e017c8ad801880bf009c17a84b3000a0cf402f40a9801e009c17a80d50e0e12ec054831524521f7440882bf065a39b406487bb006202fc12d80f3019e04ac547821b0eee288a06ac02705ea02a418a92290976033c9ae85db0fba204415f832d1cda03243dd87a301a904ae05484bb062a4d742ed802705ea0cb49a68e6c81ab30bc06a8c30819f12ec054831524521f7440882bf004e04ec62040b388f20bac7ea40a981660c7405480cf0b4a009c31782f481c70c9425c40b38166061405440b3977a0674054c1490152009c5df4005838a001410f4019834a033a007c019016604ac255800f063a06f2059c01901c602cc19d84bb001e0db456840e38032003c01380e28033053409c801903ee04ac31793390b4a05d48ad80ce82eb12ac18e817483ef04e40a6801903f612ac0fb831911d62c620fdc31d03ef04ac25581bd8c5e16940bac55b0e3505360ba8139066e0064255812b004e4ce431785a5029a2c7c52d824107ed05d609c8337003204ac31785a5029a12ac0138b1f0a662d420a6c4ab004e02a41ab8bbe827312ec19b8175027200640de814d02564ce426188d50faa11142cf8a58829b053409580192672456413c41bd829a06165e384bb0256130c5de88d509c904e625d8019027206140de81f7169e006445a889b10220afc59e41f7866e12ec095831526ba4d3c73641bd837a2cd410e8b42837b12ec18a86c909ba1daa0c2cbd3298223aa09cc18502721eec08c84a722c2177459c4185804e04e4a4e84a70f22226c15441758032009c0a48b530976009c2cf87dd10220afc6204149804e2f6a071cb0501522bc2013c031004d02ee3a081fa804f04ac3d2802680bf543c5834027804e003c02f812b030a12ec071832b0ac6017c0a6802701762d12071c05f029a009c58e8b150956017c013950f27222c1a02fc36100bd019e1a0870d0966))))) (q (q (q (ReplayFast.packedGroup 6 0x9c1f784ab0652167c80783570d4e016408b84c506321c2482a87b1028603248f888f7072600140bd82111d220be48b482170bb61cfc9ad8207029a0acc83e86f906c614520d1c42f0b3e12ac18c802707de0ca41f182e904960d143ea91f111ee0e4c0bd81b904be068a148c4ab02b30a1c2cf406d868205640364281a63207d212fc393004e0fbc82a87b10c9e4b4410b80c90f96134a013c2810956097c1ab859f0632009c99384d2804f167c1b084af09560c64013810d06261abc0b68393256e0a4438d842f0b4a02f402c80c30162053446790c6852305b41c984ab051a009c0868313284a0444255859f0d5e05b41c986750bde08ec1b6410d864609a419f8e2d0d76244c04582d70aae043499942818b3e07ec12cc2910955009e2cf802704b20d5a013c4ab004e167c18982df03f614841b040278956167c14082c9004e0b7c14881fa85030a040fd859f05230a0c1b042818b3e0c642b3874d264e1e9c269425f8b3e0966255832d201e0d82054c259212d0206a56808101523762114c4a122da127a0ddc31d21d61c6c32f84b10afd06863ca877903421e3a0d3cf9d0c163e7a0cdc1a727a6066c310412f9efe3de401d8e4c824b22bc21f8124821b08a404540f1865a23748a684d10d020e6428140c7837a031c268859f065a4a9c82a82ba818f03c406380ef80b2097a063c0c7011a0d2c04381bd0b3e03c42d0866d0b66031407780f3014202f423e85c90ea103be0de859f01e2168433685b3018e02341a580c50b060e2c17a82510192035c48580d301c203bc2468323066606a47078f4b02820fb41f98fcf1e923d442fb8be881df06f433682f5065a094414884990faa153c82a868d0d7606ec0a140c7818e01640de859f01e2168433682f504a20d343ec878501de1e9c34686bb010a12342818109025e195c08885ef069503be128834d0fb61ea43ea87c30f6216842a785c111ee21ec08b81b3019203bc307835a818f03c42d081bd065a167c128847d018e097c0dc84450b92175468c87d7050212347d38333010a4bb2078c1bd0b3e094495882f50e9213041a682af0faa153c8508513018e04342e485d5011a3e9c0788dee818f06f423e83170b3e0944a1e87db0f521f543d8905126561344261832d07ae031c2468303069602342b581b306660364958841b27920bd2199c59f037a16842e0866d010a1e9c17a430387ae4ed41b384ad0bb6179c2d040c7837a11f418b8251287a1f6c3d4932b09a209dc0ae802f018e1de4062834a84cf21dca62425d892606f428b852d0aa9095e192947483fb13841b094530a6507be23f8fd283cb199428641e38b8e236401441cf888a18e20dac70b0e120bd20d1c20904be068a0d3c1a71ea905ce18b81cf0691058617e866e82a713cc26d4149895e12c42994145864201640618167066607f2077c54f0b4210042e0817304cd031e046856b036902a61d18de281030ebc1a84059805e02c419080f101d203bc12e825700b20214040938924220a9425991af03de17140d4815303aa079430293cf10d102163a68749098e05aa040c0850152020441e805904ba095c11e80c7081210041fc86cd03ca02ac99083d2810309740f183c10101031e01780f101d2095c063886905be4a0c8578f15076211e404040a9810a016401780f104ba095c0a283d1079a3c548c680a905be12f448281e4828b02141cd8059005e02c407480ef04ba095c11e8561028a02a40a4816105be0c0c25581bd07220c9c25c82310bba16bc42f861e86070d343ea836f04620c3a0f2c409082a10041f183fd0632109a0b0c635227e149431884a9083105260a993210f4e149428f84791e620a4c80e90030856389a0a2c561010a016401780e904ba095c11e8f15217e1064040807f0bb605143a684790e9e44fa0a2c2df08ea159c0c681450faa217c1a684ab037a12e42d7861e828b415411892a709990216017805904d203c407480ef04ba095c11d8745021a021478a841906d6152c2c8858d05be4eaa042c269010a02a40b085010b220b7c010935109e216343f7841e821b0f8425b82b306960a5418c830281531d3425e8748810b07940f7861b109a1d24054408181e203a443983cf0796142c291929e80b302042ed825709964e0c01780b1064203c407480ef04ba08f4086814900b221cc792850b020e06a40428111024e458409883a70f021e0c3c28481090e1ec43e185a90fb205141a6844b037a0c9c32e8459094d01661c5838f024e17b40d481d302ce01641da83731d7a3a8c911874d0dda48aa0a4c4ad054a049c22d81a8821b02042ed825709964e0c01780f104ba08f408681490477484411141498e8a08ec0a4839307c60fbc1b0808d02f60d8c6d34149884610cc046840902921002219cdc11bba1df46f0423b87ea0ecc1b6855b0c7602342b5817b0ef61f6a086c4b70a6a0acc1a584af07ee16bc11d82948103095c265802f016203c4074841909c6142c083810d035207541cb838f01021d142f684771b2a3acc1d38eaf097e10cc1d58bde89170c8424544f185fa4d9a1b5c4f10fce0dac33e442b912610aa153c83d054e14a494f451d9f6e3f1c1f68e1a807b00f4819443d824e4f6c21e845882930c640a443038fd20c0a278c7e709e20eac1ce8dda89e3374c1d28ff089970cb419b83908347) (ReplayFast.packedGroup 6 0x7f62b2814283eb15b40a1400187460002091c0d7024507ce00c868c83c7130c0f141d59c120dd20e8c037048d05d62a88174832701640f940e3817a038a0bec0590b7905a619d8720824700440ea410d833a09f2073c19d03a100fe0988027065a00ac44787df007e0d1a032c3f90506107201fc2510ca100668f88019098a031c303859901d90066073803f010a47d4073832d003200fc032802704920d9410c87d7093e41640fe40e7803200fc353849323ea009c07389130a2e199c81f88891116203c3fe8065097216bc223814308ea457c1c1868f0876039434540e7807e097200cc03f0032244c07385db004e031c0028131024604341c8844909260cdc2d88ff502bf40fc28b410d81ce00fc042832d02620d1c3eb9059004e00fc086844d0941043601f810c824710742048415101a1032086c80d01b502160af81b0803300fc170802f010a47d401380050072056c00c81e5264605ec795819325d64da47c184e90c123b02042c41d0812102c20a807b093100fe8fa803e80f717ec2d18245081900fe01f82df26321a9c042832d018e0c641a487d720b21314386810d2906169403d8059017a08040a681690d0901ee3eb905900f600aa086c319090212bc24d81170a6100ae013802b0b9221d429940858e1a01ec013803f010a08e437c825f007e102416f91f111ee03bc3098f4c810b06f401384b90b5e0c8c01f840905be0c141a080ef000a184c47b8f551ea21bb439982a70536141a01fc03f05160014353810d07d2131439f82fd010a0c1415186e927de2304183828b007e4c641668123003e4c4c2ea80591ef9048e48983951172048c2af410d851600fc154803f004e0a2c0429319098a1a9c0b580ef03ea19cca0b93410e02081412c40c7818e100201fc0850e8200fc11c817d26910216042810d05020a6e353935b087a17ba140c08508ea1a9c99d8280810b0214145c29b0e824ac2102c25f1efe15ac20484010816214c20640ad8ce60812042c29b0e8203bc056828b0bfa17dc49a931903ea0a6c3a0802705664c74042904f04860ac2042c5a5010a3cac232800508020fe420484cb0aa50ace013852b000a0ac67bd8f810c2a3dfa145c0ad05361d0401380ef000a4f82056c29b0e824c6426286a70dea02b439f8913060a0bf4a61815711a60a2a056c6f50dd21d0498c86a70d1e07d4291851f0a4a021407780051b0202b420285c91f010a6e98c86a7007e08e418282fd053607d2154c0ef0c790a6ea61930e82fb113c0be42958116008416a82ff120d069e14d88fd034e23f430786151f45007610884130c85005600a801d01290a462ae85510421035606a83d1028509e6211814284c70fcc7d8425f8c0e1d24002903b0499096623a8142844b049c2f68e9a80030edc1bb880300024a4210fc5c700520674a40421d92be38f2046c08d028502061e780810285085e28e8e1507d6385a108c3cd06d6050a106c3630285081e44481090f7e46da0c7c323031d030e02c80c28287050c25b41fb8b86179432041cf822e4dd20b9c32f21421a420a1c34b063207ec29a814302e60aa41a58283043e073c16f810c839f0cb4807827882871564194817305520d2c18c937f022e09ac99387d50fae1204272905520b2050ca4180c90b4a18bc14a802b22da009c10e85f123ea016405e82010c32073c20c417386960c640b981fba64e13920b9c4c106960cbc18c834926ba1f543eb85db20aa032c82c928101921e8c14a84b102e600aca41821d004e169402c80bd040218fc0e7c82f01e5068e8b78e3c83330cbc0b94123898a01fc0cc8103024506461c8815f850614320acc6370b4100d60af86630b6e00d2099c4c1055d04c618c831f0891006600c856281e308241228191264503b60998027037a153c098815903460ca420091f509a24a9c3c690550f8e1f54078824504961684076847c81e3045c19480f1068a168417785f8834705642a781bd05ea4e3482a87d50982045c1948349055e21448b08317047a13442ed847d2632236a0acc54f0b12056493982f482b3424c2c481bd0a9e16840ac87d5088a11f402c85030bd208942684159822e0ca482a87c329de050c26880c91c0e17c43408419056a119c23082131d7104c60de848d062a153c13181170652009c0ac9503093604c43ea8489042216820acc1bd091a0c542a7942105e904ce01381bd0a9e045c09985890e820bd426081f722c20abc106846b0b4104ce2a78117037a009c365874702621684099847d039e0c5c12087d9264e21ec3c284d1019217c49ad834b29ae1002099c1bd0a9e1b2c3a381310b42045c1948133264e09ac1a484d109121f5482a82110be202c40a18263240a032424684e30352142a099c0590a9e04c408b832905de02f40ac87c90f221e1c0a18133019248ea0acc54f0b820ac2098c131062a0c5c24683e708f904c608b832904d60d2425a87d509fa1f0c34093091055009e2cf825903f612ac0d1802702b2134a013c59f0956009c1f784df040e167c2558319004e0fbc38487d50fae1f6482a90590f0a045c871848125620e4c1088261064604c408392f0840f167c2558319004e081c1f741a383f6167c2558319004e0fbc14884d30346081ea10831283471c3425581a3017a0d8410b87d500f6081a10bc59f004e24fa103c36d07c6)) (q (ReplayFast.packedGroup 6 0x34000884121161e840708dfe800300dc03180011dba02ec77180331db6143c00680e90826391c7738537056100de03180331db603a40008edd077a365c01b80bb1dc6143c0068e3300ba45f44238ed9231a03a405d8ee30d961b9c9cc85391dd5018e07480011dba0ef46cb803301763b8c40982911db2217473f806301e604dc0654063a41e0b1c78a833d001a061c72380270c861be41a98746800300cc76d800d01760dfc108806301ea01a405d8ee307da023c0c38e470001023e05d8ee30f421f8c877853b01d23b14037829a80d3037c6ff4063806602ec1bf821108a23b6c0068ee300c638cc03491bf1be9018e074845101763b8c29d80df1bfe1e843f1803ba1de0a2a019ced904fe03a41e18d97076a3b7403180bb1dc614ec23c845105461fdc8ef877101de00ec6cb806301d202ec0c38ec510260fe41e98e6905560b9c200865d1dd20a647308033011d00ee0068e33007603cc30a84031dc903be07483c31b2e0ed476e806301763b8c29d845105461fc4402800d1c8e0aa2074c0bb1dc603a46cb8205001903a605d8ee3001a09f412c8edb22e23b7205dc0bb1dba03a46cb83c7001a08641568eda81d300340748eed0dea1d3477640e981763b7412f83c11db6181c12f806303a20aa477288010c4e43bc77385410535032e0968e6081770eec23f86f51dd901662c180590ab60ca4807853280b3160c238832d0196016405383b3048a0fd202cc32d093e197c05e805906321b2ca8183b90fae12943de90590a1606ec08380ba819702ac29940bba8c60a12050c3150a3101ce18c83f72656178a022c6ef061100fe18f815d0212199c3b2809a806b011c07d8073008900be1e983fd24e6102a015c02b034a00d401585a1065602840dc85ab062e00fc155802f04ee11143ea905520a253bc26881f3098606d417a869d2502509439491b90a26032c06482130222044c340864b0a7e176c2ef8395072e38e4236875709ce065420080b5231a1be437d81fd1edd02d609d84448147168419583170b121c4c3ea87db20aa41443d4932b09a24e4417a8513250246e404681f525b900ae01a80e900b2028c015888f0fbe0e12051c0e9016a12bc0508035047a028c196860d0a3616e42bf40a384b603a405a84af014200d401f802f047a0b7c051818d062e18341a385b90faa4cac18784dd07ba151a050c035007e03a405a802f00b208f423e8471095e0284013825b0b460cac055842905be02ec15f840d0b460c640c2932b0faa151c1ee84ee814311f42d7860c806b016422481bd00b203a401a85c9016a12bc18f871b11161ebc2ea802f007e09a411e80a107220cf4191812323ae0b7c0b880f8814300d410480ee806b00bc01f80e9016a016411e825b037a12e4224840907221c2425781310b7245b40dc8883111222a401a90510f622054407815b06460cdc34e80a1094e197433481f5033e526c10a85db01924d6c20c84d906fe10dc08c8132814312ec13482ab0d960b7c05182a1053e0c9c32a810723721ca42ef85e12402192c179403f807e04740f081b901d202d4017823d0c0e03b418f817b0972155420485b922da220c444888b0f621e143d782330b2e077406485db06460284271811707a905ee30380ed063e12bc19b8675110a18347a7851b07ea15f42ad87d50b6e16b432c817b20aa1ec43e1949b022e07dca7784d70a7e1a5a0f0c11d01d202d411e803f0c0e096c0768391065a0ecc2578452807f02d402c80e90b92175401f81bd024612bc08e831f0e36222c3b18883102a41442048555097203bc013823d022e07840a1827900320c9c35c91b884f3049c7538ec30df23ada0f0c6250c3e09e42ed80d90c92106426c837f086e04ce25f84568247102401384a70e9a19742b49043284640f201fc05901d200fc063411d81d20164224847d023a168c12d803e823b0164224832d08fa120c05a823d041202ac214811d003204cc15f411d88fa112418c811c81d30164091847d005e08f40de831701d20cb4a1e87d520aa4a9c26884ad0475069612d80c682470ad43c98123004e078411e80b504b60694074949d07ae18bc26c862b25850ad602c8131016a12bc44782ca83c308f405a8123004e096c0d2832b095e07820d2c4af0722069430641238c0e00bc07484b3017e016431790a3235e0ad42e881230b3a46a40c740b580b210b4281834b004e16c41fc83030a0a15a4017823d01de145c196950d07ee1f6c25284b10ec614cc30f80b5017e176c091818e869701642168503063e0fe41818505047a096c28b850d088a19d43ea853320aa41443d8834b0a621e7411987e109f10d2e17c93910986117427c4341894e13647868326866713bc143847c862704c401385b108924c9c27743038606016411e80190a06145c21684f902620cbc1a387d50fae4154828905922da14cc26092d3269e46e2177c2ef08110c0e02c823d0a0604c417c411d8996103422485a3090613bc25f811c85f3145c995857885df4cac21242c9a6560eb208ec11d25b213aa15dc31726550ad6315913a85670c1ca1d814c811f0e6c04742b1873615ca154c39b08610a8e1cd838685370e6c894428b87360e020a1c56b02850a061d5814284fb0ea40a1425f874a050a12cc3a30285091e1d0814284730e7c0a14219873a050a102c3af0285) (q (ReplayFast.packedGroup 6 0x1ee28b84930c4606f2033c03b0c0e03b418c84852842158a01fc03b0926145c19388710f1616a404d81bc807700ec0158099007e05440618353067e019c26384fd00f611e41748f7c818700ac2f8811b0c7e110c07384c7276e026401f815100760c8c144830b06120ba40618099007e05440338131005600ec082847900f63e6499382f90cba135208dc099007e05442f884c7005600ec191811b1c5a04142ce81c925ce437a08dd40f25f6175c1eb88350966060a073c099007e0544263802b00760cfc398940f25f6046c29785d70a9a0f5c25980e682a300ac3a08e07267e046c297830505fa1b9422193e280cf145c04c80c30262129c0338555067e1cd422f4067807613642f48516807f030c01d803f27260c342ec847900ce145c26c84930232042475d820b1ce9019e03382870af1019e196828700cd00fe01d81270bda026401580c305c23a5401f846b00f500fe28b84d90926112401f8408823700ac13240998d4200ec04c85ed08f2049c1748ea2819b07ec08d88da81330cfc99f80bd039600ac01d874108f2060499c809903aa0a4c02c40c38076181c07680c3037a13440f894ef20aa1f54089834c818706f401d84d108fa030c125840081870aec23e403b8c0e00ec9c880ec807700ec0ee80c3019a00640e8842d0a1a19d40ec8532819b0cb400c81cb019a16942e580590962053ca4140cd805602f424e8319064613141008203029a0c2c0e181ed0e7e0d242f587d7003e4164457865523124df4252850a8187077400c803b00560c8c28b84a7095e197406680bd093a030c23f81cf0f121694101814d038607b422f40c3807600ac06680bd093a145c00c84a703ba19742578151039e1e242d280c3040206e416692e3053a3f4a0dcc47b09710546015803b017a127428b8019094e1974262815103aa01348008fb3052e1f04100817d060e0bc400440cd8a2e0064253803b03ba0e4419b865d0e1204c422481b903de07840f988830d3a09840ec80cd097201342dc9001232a3ff20f9c8970a2d0786098801903c2129a0f7c13103ba145c00c84a708fe07860e793f10f15073e1c883370be207cc9ad81cf0aa9077600c84c5207613f4098868103ba145c36884a683bb00ec81d813100320cb41a487d720b20744216916d0f4a14ca0e8c32d0262403c1a484290fae41648b681d90afd00ee00c830d0bb24e4417281ef1f96114430385f107160aa47f28fbf1002150401d405580aa0df20ddc02d05b906d620e83f90a4210020d3c315063a06f20d0c065081100e603d802b000200e410d81a082bb057406d41a58e8e523a0d1c15d093e06c433a848c83430fd420684010cea10520cfc2bf07fa0574242418785c209740f2824501e23d3c2b186670a6105c631f81a7004d0526126802682670bf46bf406f80de0e22096c51d04c6085a086d003203a0a046f340b781aa3a1420740af9f0e3e341408db4807b1abc010401b815e0b7c23f81f30e8e006c2c8803c803712cc01580af05be11fc13480cd03e604b402687471f36006c16186bd0d6a0b1c05b882b00f502de05e849d0219006e05782df096611fc191848f092211b4090811f016e004c00d88ce825b1d1c80140cd8646485445f883a815f07cc011847f0199013628b820d0971012e0d48833002e484413483230716012c80393ef1c0a4e94026822d10d6063c1089335232a3f3c85d862d0c0e3f8c6e58fbb03a23f32025c38b035220cc00b84c3064607cc3a3802b016e07340c7926101e6124424a8fcf123e012c2398e6f0d6a0af40028155093a08aa025c02b04d20c8c08882c1062208ac0b3848b0336195420485ff0801006e0f9874704d2130c23f8fd5003644c4234401ba03a00ac7cd8395003649840798de7000a104c14082672005006e0258339200645dc13e9032802700ac2618013003602bc1ef80d301e6105c1c58094804707cc191826905be05b40a4823b034605ec0b882a12852008c09682b90522229478a813282e307cc16f816d02f64c64339882d240a055c0698171035220ca0b8d31903e60b7c0b6817b0ce620b40ab80d3240a02dc0b8417b80561d2431e417182da0b7c015832304d205c41cb81a9002e38149d2831b1e2a104c3f584631efa01ec326839082e30c8c13482df0292068c35784c302e2048406b83b082e31abc16f832304d206a400b818f1c0a4e9402484910422011423441498d5e130c1c585ef08ea048408f838308d202dc0698491031d040e0818026827701ec1c88449047e1022099c32304d2068c1509429004604b415c8e63042104b635787eb0116048446780b72205048e01580bd267212740a4831900564df438d86550b4a24240aa857503d618fc2bd8746823b0cbc08e84ef03e20eb42128579030a091405587d509aa0b7c118411d863200ac0e58105075a4adc33a84dd0c5e169498d8578820b09a419e80d9105617d490c818909c638e40d4818f016e04143ac4085810a1682089c5a1048a1002081c5c90baa090c7d340fba64e134207cc28709dd03d62d0949d09a103be00c867681d317542e48fa681971c243dc40bb82ba08fc01c408f822e153a034cf891f16091c6dd406383420cd41674037847e00da02ec5291239016625c80590afd00de0ae80008067040c9dc400d88260202000cee1006e00cc76d80bb1dc6) (ReplayFast.packedGroup 6 0x6c0338f8b072a163c28f8f9b08221902033c21904be3e241568dba80cb1144015838b05523e2c40090ef051615042a2872680c7018c38f80030e8e16ec011832f02763f4409140638e3e1d1c2dd808500bb0914267841c80ab0154032802280ab008c023832d000600ac0d2805d0c5e12cc02a81e280bb0174042802b00ce034c037808d00c607540728dbb1b5e1be4057406f8d5e0e2c2f784750b0e237c46740678d5e16540428319068e1f5c82c802b011a018c05880bd064a019c000817d040206dc2d280cb290643e4258827b093d019e01580f3056650e418d82b90406233c8c2406386320d1c3ed87a90faa414406d94352372068c052405d86320d1c3ed87a90fae416406c882b0bea0cc40f8817926b608a4046815d035d011e0118319065a000c01583fd00ba036419e8047105617d40bc80a9057e092c1a2932b0fb613343d4935b011a04140cf81ae808f01741fe80230632000c0138601077e4c9c3eb84cd008e06c202ec3fd00460c64196802b05a609140c2932b0fae133482c805d0e9203ec691830f018a08ec09c405d80460ff416981850fae416418c82452656133409c80030046076409180ec808f0cb40b682e3015613e2019d2b710e900be18c802b02d20b7c11482830a660a0c0cc842c801f071c180802b017e0a9400780f3008e043c07f8030800f09ac2414003800e11ac9c180030142041c015802f0e8e018c019805d0b0e0e2c23a89290792257c232405d800e000c050802f0e8e018c083803308d64e0c015805d00ce0b8437b892903b20e5c04c807d016d019e0158f7c80bb001c235938300060284083802b0efa01ac7bd8f7f08ca09f44af8f7680670284031846b270600ac8b4803322f6088c04c808d0efa36ba019c46b270600ac2c382f7071611d4a2a83c90066257c02e86c480c700ac2f681271d2a1be474b405589ea054a017c00708d64e0c00180a1020e00ac08a8f851eaa0b8430981d90225001e001802b0e9206440a48d23022a3e14062823b05c1000e08380070e92009c2e780230056000c7c2800504a207140eb8555014609740b381171d5a049c98c823502c6483c3da864922de0602001c02b05c2000c06c81d701c60d3c91191c4800702f405881cb0056001408a8e1308a223dc7aa861301f6000c3b990ef00de3e2c1c58397047602340d48145012a36ea003d339020e00bc0468007017a072c015805500c60164174836f087252d2031c007020e00bc0468055002a4ee42359383004600ac084806304ba0b8418c8f851ebe09142f994210aed018e98c85ed08ee3af202ac0bd08d64e0c058802b24e2372c0cd81ad05c20ba437286f102ce03dc0e98125021100be0038325017a4ce4235938300560154079802f0212161c8708ecf003a0b84338826d054d00be174802e80ab001c05e933908d60d0c0e5802b00aa0164174836f0872247202ac0b1039a024c05e802b07f611ac9c181090b0e23e48708273024e07a40e982e108c9001e99c8325017a11ac9c183430162173c011802b0e8e041c003858707f60154031825d05c2061c0f284b101e2156a031c093017a00ac1fd8325016206a40e9825301ca049c36b88c10705015601580631d9e0b8437c86ed045e127406a830b00a9001e99c81070e8e0c9405e846b27060d0c05885cf004600ac003808724e2019c28584a503aa061c117830b1182035405786f701ce3d5a083c0230816102441f83fc80cf00ac0d4825d00ce0794032808d02a1021e07280bd0056021c10086290832138c03b91f70a15021e00a93b9010e4ce405e80490ea6025403b841910e63c949dd86290a16041c0c1877d026a512c09641838c0e53a40c1412d805618fc09685db23720c3a0c1c5ed024e11dc7598eb51bf2493475741138046044c29e84830332156a0a9c3d70986087a08ac02b0bda15ba089c023026250840c180ec821300ac0a940fb896213fc01340ed857e45b418740a38aaa129c9398326814311ac09d4099815e1d4c6ce4023837a0bd4011848d034e0264a10854e8133031c3038023091a0bd40de80990b12045428140998132008c24681bd034e0bd4196802b0146133ca8180850faa144c05040a3a90a1f543ec85130f0a140c0848135011a100204cc023011f12340de81a701f5008e063808f05ea130404c87470046134428181b9023210dc3c69161102e176c22b837f08323f3c06980d7099102660de808f05ea00ac076858927be134426181d90b76160c2d08099017a10040898e1312763e541f283f10faa1d7421a409988fa0264051840081db00ac0e8802302a603b407a847d051a16820e8c2df0d4619c498c82b681db00ac1ac828e811f0bd4076854f098206f4015808f055e07dc8b0868302f21872017c02b124200ba0e7c13b1f09072678a94ff0831070e78490d50c8906e6a778871064d06c682c813883231d240a480e8828f0cb404b81468307223c3ef888320aa4dfc9c6832681430cb417a850308020234050816905be12320c0cfdd1f7608e47e040c3838600b4045404d88fe1d1c8018f9b0186046c122804c82a309dc17093a31b5e09142aa406780ce124a073c02b01ce013208dc3f9041a0fd2073c11b041a160c18780e707e9046e28184f907f2039e18c82450a86030e1d9820d0a19026e2d081910361026623e82410b41)))) (q (q (ReplayFast.packedGroup 6 0x176c012802b0036004400a8021004600e4037402580de0044007801b0d5e00b43148e3b00521be4017802502422262012c06f00361abc008802b00620c2c18381c105ba047c46780251c1500c6037801b0d5e00ac008820303fe037c1c18e84805f0c94008402980560b640458121023e0094101814d005100b600f800f00de006c357802b002200b40178f1500ea42fc0b89439064a02f40be82b30c2e070416b88cf006a3f3c12b402f80de006c3578015002200ac16c8121023e0094017804302e2053414a402f80de006c357857b0cd500b6008801b0056005437b86f902e216d4021401580de007c008800f003613d413886a32a2a00b401788af002a1bb401b40158d4609c4457802b0c86218c378801500fa0b6417e8121004a0aca017c02d005600c40178640806300bc01840378062007ca1c806f0036003c27a951509da0044061817c806300b400784f52a2a01bc00d86a3003e004401581710dee0a543cc8132805b00ac037801b0076008c00784f52a2a004400f85db005a18a40188909007100c627686ed00fa030c0b0402d802200ac037801b0076003c00f84f52a2a1a8c138802d006222bc47c8095010e02e402482010c4e1194379840e8063004400784f52a2a01bc00d86a304e213ec276801f005600c405c835d02fe0acc0dd4031805a006c015809521c200be2d2801f005e00fc26c402f8022007c04e800f007606340118047010a00c40da402d8022007c03880770f2e21cc28540218e8213cc066401f80de004400d802b05be1a64010802f012200dc008801b05be09a49a880b1002e007c0aa882d0d4610fa00fc01b0b0e004416f826926a20c8401581710b8600b416c838d22864d0c00f4037805e024400795151d9a03949e34031848a01ca017c021002200ac00d82df0d3209a49a88011003644cc04a807505b21ab435181ea80430044015801b05be1a64010809522f601d43f5402180364c6400882df04d24d4423a85b503d50046007801b005604ec017803b00060b7c01b8031263200440108f15007a015c02295150aae05c40f1924a808b3de4040847504b2097c6db403d85be09a4015857b29fe54543ac80f280430b7c13487eb08ca00f42c382fd1c0a011410e951d015d004635782df04d200443f58021007a3b3c17e822d009245ec23a80ac806300dc017801b001e00ec00182df004604ec01580310022008476794b702e2176c01cc06300ce011a010c95f05be09a42c38275015e011437182fd004100464af8f15007208447318011217d00e604f822c806f00bc00d800f0076000c16f8409082a103405a83fc8063003c09d802b005e006c01d800305be00c401b802f0036003c01d800305be04ec0158001006200e46d78f7b004604c430382ef08ca3c54072812e807300bc00d800f0076000c16f802b0276008c09880391efe06ac1774039805e006c007803b00060b7c015813b006f01ac7be4031805e006c007803b00060b7c01581ce805f003c09d801b005600c401c8741003200dc8ac82c9005e05dc0b787c506360b4400e402fa2b200ac0174039804604c40078031005600dc0288085007200be993802e807300dc007801b0056056c0bb816f0f8a0c6c1688039003a1be406a40378062003c00d802b072211242498037017605dc8d887c505a2558c06a4051801e04ec02a4031801e04ec2008409026200c402a82ee8063006c2008131001e04ec00c82ee805f13bc01b849680530bfc176820f05a9003e017802b0036003c068800300a216042fa80d91c7200a4018815680a300ac00782da805f006c007802b032e0a3a014c01b005619043748170801f11ac00d9145004600bc18c832d0b4a003c90f801b228a008c25781f10859003e00d9145004600bc18c832d001e20ac0c4818b067a1694839948321f245b425786550a6601440148271024a208a017c00f00364514011833d0b4a0c9c0f884490a2e12bc0e5831f01321c6c13482fa801f003c00d85870ac220ac16f8179228a008c2d281f10262026419683490fae1f6c82c87a9290604ac25783f9011a092c0d9400f8036024c37c800f01aa039401740998812112424985170e3a199c103402f8036024c37c833d0c5220ac16282c7015202641aa801b05be4514011804d008e053c0174099812618a400d86ed1056062c0148e390061003e00d80930dda18a416f882b03160cf4015852901b202a41138237001e175a049c02b06d1021e0d0802280fb1a8ca2d406f8076000a033d1b9113622743c887df065a53bca81811d092d018e19387ed09b1013603d84d8803700ec001801b00c606f42538131009a220c0f9404d80c600ec19390552502032482891b90bb60cec1a087470056246200dc03b03e202c403380630056129c19393df09b202f499c849d003600441fd837d0099006e0c7804b0035019e031802b037a129c3a38327092607c41c89339097251dc4418379291d018e031803b008d019699384dc80c700ac38f80230e8e018c32186450bb6169418c832f06924d743eb848101b9018e031871f00460c643a38003065e00ac1a487d50fae41548289059250246e406485db0c8210642d2851f03ce43e438d80f30caa12c409e8137017e02f41ff812880c71c7c01183190e8e000c19786070056018c6918f9500aa0d1c3ea905100ca) (q (ReplayFast.packedGroup 6 0x174a009c01926420452008c0070182002c01582cd04760fec0d4400b8162001a004c0072076029c0014007801a001c2d28030800f001c008800b01b20034015800909d221fc00984b3000646bc19e80fc802702fc00340098c5e001e008800d0baa001c0008027005606f425c8749064e04c42588fa7001240f2008c00b0002003401586030f4a17540b8400b80160034013802b04860052005c011000e003401382430722002c0098007001a009c00c84c7066e06f42d881310056175425c822523661a6c2ed8ff50811004e263800700321364386800d096618bc1eb84a310fe01ec085844080170034013824300561d2400540118892001e006802b000e004c00880158e9a002e00581028023004c00880190666006c00a85ed001a1444013401b801a009c04b80f4802b004400c83330026003401385b1003204fc28887d50fae044408c87ad20b2159c1d690f90106125a009c011001a4abc0068027002600542f68511028e12fc26840158022003495840138022003423e8131264e0052003c011001a009c121824f08fa04c40098007097e005695884ee80270034013824f002203bc0174011801a05240068749005603a40068749001702fc259802b000200347d080270c5e428c7ca913b0c1e3ea2004c61103bd00060048551001a00ac00080110016162c3a68f8503ae0522005c011000200242a8800d005654640098f8502920c9405e80150082076c0058738802b0044006802b00023e140a484210005004e0069519002221243a440118002003401580051f0a13dc3a6400180121544006802110ba004c008800105be1b9437d920f000611bc81d8024800300440098277001a00248ba8021018e154401581750b1647cc2918001259e0522000c00d004e00ac7d580011f4e3e240e285af0b62196c0b24011802600242a8885d001a45d401080c7004e00ac3e99515032a3c5400290af05be016c0088f8b1f563a747d681750b1647cc2a2864708aa00042848fa70546052c2d3857080270084006802b05d61bec00a8013000a3e6a00ac2eb0df60084006802b02923e6a009c01300121544006925b01c5004e1708009037e0bac2a88585033a0c9412a401180121544006802b000a163429180688013002400d8013002200ac00a80eb122a0394192810100660804101879905be030a00dc013002a022400e401380260042007c00d00561d340074011802a006c006802b0b2200441e2874d02923e9ca8d85c8803b1aa419f801905b20b54137912a8037005400d862f096602fc006851f09d217442c6859b078a101a00dc02b001a05242e485d51f4e1bdc7c04015801a00ac0048029002a006c1688e63097a48440c8401b805a003400a8149018e00a400480270056006c00e840d08123e9c28886f70dba20da016c00d002a052406380290b4a147c2ea85d1017e12cc1ec840712be006c20483f9065a154a00ac02900120034015802d000a005499086f709ed0056006802d000a00ac06380270e9200cc3178fa70b5e0054187866d097100ce0c6800d000a031c2b0802700561694302867f0066011c1fb85dd095e1432019c00d004e0e440fc8326805b1084004402980260024006802901de00b2017c47d01f21122016c00d0e9a00ac063801102920c4c7d340298046004c006874d004e00ac008814903223e9c7c281a5059a16c43cd819b0819004e004800d005602f448a8013067a43ec2c94013817a0024006802b003e00a42c883fb0026012a014c00d0012007c0778023004e026c01482490926129c19381a706be41640f94029801a1d34015948e803f00343a6802b000a38d2004c00d00521d341ed8029001a1d3400f8003004e00ac0048243001f0ba47c240098e1a00ac19280bd122a00241018079001d00a60018019003e003400281270bda00ac08a86f71d29007e001802d005200bc28f801e805f000c00c81270bda003401780318c5e1722017cec30dee3a9a016c00d01c6010411081d7244500a6006874d00560ba40a48f84804b052408a4021801a1bdc3a6401f801a00ac274887f00d90076200800d004e16bc2d883f50326103200dc02b03361bdc34a8548802b00340ac4011801a500a007c00d120647ca006c01f002a0044007801b0056038419286a100064ce406b800d003a00841858307004a1be437686e10102035478a841305ba05c40928043071a0e541ae907c804b0084183830b0056006c0078011003e038419286a10006003400e80d70162005403080251e2a3b347e78211031e39940a04025804200ac00d800f0022007c07083250d42000c006801d019200540458ecf0d0219ea010c02b0036003c008801f01c20c943508003001a00740119339002a080c0be85a5107a035410886f91e2a3b3c204841507fa00cc1fc401d8d42161c2c086f70c660dc40e480c3040500360089339003e006c3508003064a005401584f3021209c435181d1001a05f49e881c300a6095c2488653003a161c377810c801b003c00f80d70036004408484f5032a1a8400186a304e20054015830701160b7409286f10de60034321401f802a00440158946802b004400d80150212007c0128029002202f401685a5009a004400f809d004a00ac00d80150042008c0078047010a0c64032805d09621832016c01f002200ac1bd81708053) (ReplayFast.packedGroup 3 0xac00282e11d290006006802b0012004c00280010016003c00d80190bda3a52005c0010016002400680ef003e159c03f84bc8003002c0038011002602f400a883d001a00240028001004e00ac3a48fa11f120fec0a1811a8017001c05e800d0012004c008800b0352063c2478145002e074c00d8833003e05ac0bd401b801a00240028003001e0064093401380360044004800703960034013802b018e001400982df00b2007c2d784b101de3e9c306804f064e0e442ee867e8027003400480050006004c007401b8012003401587490e9a006400286f905be17b40938e96802b00440038321001a00ac10086170a4e))) (q (ReplayFast.packedGroup 2 0x340118001004e011c18c8009084e0212004c00500460c64023800302e6001a002c009000a0064000808e80130024002801900161eec14185788017001400c80010099002600280190002124c1438496800b0014000800d0e9a03bc05940058002003400282e5019d0016003903b0032000409385ed001a) (q (ReplayFast.packedGroup 1 0x241938493064a002c0df833d20a6428407188590316220c2e6805e8017001400483270046003400084930982009c1c89027112a41640af4009800a) (ReplayFast.packedGroup 0 0x2800d0006008c00080070056)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37031 : (runProg 6 (evenMask 217) (s37031,get4 s37031 0) p37031).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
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
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3910 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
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
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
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
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6475 := (m.poolC false [23, 53] [60] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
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
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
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
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h14 h15 h28 h44 h64 h72 h76 h78 h80 h84 h103 h104 h106 h126
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u79 := (R u15 Z724 15)
  have u16 := (R u80 Z777 80)
  have u96 := (R u80 (R u78 (R u72 Z817 72) 78) 80)
  have u112 := (R u80 (R u78 (R u72 Z818 72) 78) 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s37031 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3689,(R Z7751 u44 44),(R u1 Z3 1)⟩,⟨Z1144,(R (R (R Z5371 u84 84) u96 96) u126 126),Z1144,Z1144⟩,⟨Z1967,Z5785,Z1967,Z1967⟩,⟨(R u103 Z2832 103),(R Z6948 u28 28),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u65 Z129 65),Z3868,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1329 u28 28),Z5472,(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨(R u45 Z2297 45),Z6032,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2999,(R Z7309 u28 28),Z2999,Z2999⟩⟩,⟨⟨(R u65 Z446 65),Z4385,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1486 93),(R Z5580 u112 112),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2518 113),Z6428,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3102,(R Z7523 u104 104),Z3102,Z3102⟩⟩,⟨⟨Z958,(R (R Z4656 u106 106) u112 112),Z958,Z958⟩,⟨(R Z1786 u39 39),(R (R Z5688 u106 106) u112 112),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨Z2665,Z6684,Z2665,Z2665⟩,⟨Z3432,(R Z7638 u28 28),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3739,(R Z7804 u104 104),(R u65 Z27 65)⟩,⟨Z1180,(R Z5389 u84 84),Z1180,Z1180⟩,⟨Z2041,(R Z5810 u112 112),Z2041,Z2041⟩,⟨(R Z2864 u64 64),(R (R Z7009 u44 44) u104 104),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z247,(R Z4254 u84 84),Z247,Z247⟩,⟨Z1355,(R (R Z5501 u112 112) u126 126),Z1355,Z1355⟩,⟨(R u109 Z2325 109),Z6116,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3028,(R (R Z7345 u28 28) u104 104),Z3028,Z3028⟩⟩,⟨⟨Z558,Z4476,Z558,Z558⟩,⟨(R u93 Z1531 93),(R Z5612 u112 112),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2550 113),Z6488,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3228,(R Z7542 u104 104),Z3228,Z3228⟩⟩,⟨⟨Z995,(R (R Z4701 u112 112) u126 126),Z995,Z995⟩,⟨Z1822,(R (R Z5712 u96 96) u112 112),Z1822,Z1822⟩,⟨(R u113 Z2720 113),(R Z6805 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3501,(R Z7677 u64 64),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3794,Z7846,(R u1 Z44 1)⟩,⟨Z1203,(R Z5416 u84 84),Z1203,Z1203⟩,⟨(R Z2133 u106 106),(R (R Z5852 u106 106) u126 126),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R Z2890 u104 104),Z7090,(R Z2890 u104 104),(R Z2890 u104 104)⟩⟩,⟨⟨(R u72 Z289 72),(R Z4298 u84 84),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1392,Z5531,Z1392,Z1392⟩,⟨(R u45 (R u15 Z2398 15) 45),(R Z6204 u104 104),(R u45 (R u15 Z2398 15) 45),(R u45 (R u15 Z2398 15) 45)⟩,⟨Z3047,Z7390,Z3047,Z3047⟩⟩,⟨⟨(R u78 (R Z722 u77 77) 78),(R (R Z4535 u96 96) u112 112),(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,⟨(R u93 Z1594 93),(R Z5638 u112 112),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2587 49),Z6556,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3295,(R Z7563 u64 64),Z3295,Z3295⟩⟩,⟨⟨(R u93 Z1076 93),(R Z5318 u84 84),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1858,(R (R Z5738 u96 96) u112 112),Z1858,Z1858⟩,⟨Z2763,(R (R Z6831 u28 28) u104 104),Z2763,Z2763⟩,⟨Z3570,(R (R Z7704 u28 28) u64 64),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3827,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1254,Z5448,Z1254,Z1254⟩,⟨Z2223,Z5956,Z2223,Z2223⟩,⟨Z2962,Z7203,Z2962,Z2962⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),(R Z4351 u112 112),(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R (R (R Z1460 u76 76) u84 84) u96 96),(R Z5552 u106 106),(R (R (R Z1460 u76 76) u84 84) u96 96),(R (R (R Z1460 u76 76) u84 84) u96 96)⟩,⟨(R u49 Z2496 49),Z6364,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3085,(R Z7505 u44 44),Z3085,Z3085⟩⟩,⟨⟨Z906,Z4568,Z906,Z906⟩,⟨Z1712,(R Z5660 u96 96),Z1712,Z1712⟩,⟨Z2628,(R Z6624 u104 104),Z2628,Z2628⟩,⟨Z3333,(R Z7589 u104 104),Z3333,Z3333⟩⟩,⟨⟨Z1122,(R (R Z5345 u84 84) u106 106),Z1122,Z1122⟩,⟨Z1924,(R Z5756 u112 112),Z1924,Z1924⟩,⟨Z2805,(R (R Z6862 u64 64) u104 104),Z2805,Z2805⟩,⟨Z3620,(R Z7725 u28 28),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3699,(R Z7762 u64 64),(R u1 Z10 1)⟩,⟨Z1148,(R Z5376 u84 84),Z1148,Z1148⟩,⟨(R Z1973 u104 104),(R Z5796 u106 106),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2841,(R Z6952 u44 44),Z2841,Z2841⟩⟩,⟨⟨(R u12 Z149 12),Z3876,(R u12 Z149 12),(R u12 Z149 12)⟩,⟨Z1336,Z5478,Z1336,Z1336⟩,⟨(R u45 Z2304 45),Z6056,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3004,(R Z7313 u44 44),Z3004,Z3004⟩⟩,⟨⟨(R u12 Z475 12),(R Z4404 u112 112),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u93 Z1492 93),(R Z5591 u106 106),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2522,Z6444,Z2522,Z2522⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7528,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z979,(R Z4674 u112 112),Z979,Z979⟩,⟨(R Z1791 u39 39),Z5694,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2675,(R Z6700 u64 64),Z2675,Z2675⟩,⟨Z3460,(R Z7651 u64 64),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3760,(R (R Z7811 u64 64) u104 104),(R u65 Z31 65)⟩,⟨Z1187,(R (R (R Z5401 u84 84) u106 106) u126 126),Z1187,Z1187⟩,⟨(R Z2051 u39 39),(R Z5814 u126 126),(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2868,Z7029,Z2868,Z2868⟩⟩,⟨⟨(R Z270 u8 8),(R Z4273 u84 84),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1359,(R Z5508 u126 126),Z1359,Z1359⟩,⟨(R u45 Z2331 45),Z6132,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3032,(R Z7349 u28 28),Z3032,Z3032⟩⟩,⟨⟨(R Z562 u76 76),(R Z4496 u112 112),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1554 29),Z5619,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2554 113),(R (R Z6504 u28 28) u104 104),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨(R Z3234 u64 64),(R Z7546 u44 44),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z1002,(R Z4708 u112 112),Z1002,Z1002⟩,⟨Z1830,(R (R Z5718 u96 96) u106 106),Z1830,Z1830⟩,⟨Z2737,(R Z6811 u44 44),Z2737,Z2737⟩,⟨Z3512,(R Z7684 u64 64),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3800,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1210,Z5425,Z1210,Z1210⟩,⟨(R Z2158 u44 44),(R Z5856 u112 112),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u49 Z2907 49),(R Z7094 u64 64),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z300,(R (R Z4308 u84 84) u126 126),Z300,Z300⟩,⟨Z1396,(R Z5536 u96 96),Z1396,Z1396⟩,⟨(R (R Z2456 u44 44) u64 64),Z6224,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨Z3051,Z7491,Z3051,Z3051⟩⟩,⟨⟨(R (R u15 (R Z748 u13 13) 15) u16 16),(R Z4542 u96 96),(R (R u15 (R Z748 u13 13) 15) u16 16),(R (R u15 (R Z748 u13 13) 15) u16 16)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R Z5644 u112 112),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2591 49),(R Z6572 u104 104),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨(R (R (R Z3314 u96 96) u112 112) u126 126),Z7568,(R (R (R Z3314 u96 96) u112 112) u126 126),(R (R (R Z3314 u96 96) u112 112) u126 126)⟩⟩,⟨⟨Z1091,(R Z5327 u84 84),Z1091,Z1091⟩,⟨(R Z1865 u104 104),(R Z5742 u96 96),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2773,(R Z6836 u28 28),Z2773,Z2773⟩,⟨Z3578,(R (R Z7708 u28 28) u104 104),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3847,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u93 Z1281 93),Z5453,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2236,Z5984,Z2236,Z2236⟩,⟨Z2967,(R Z7207 u104 104),Z2967,Z2967⟩⟩,⟨⟨(R u80 (R u72 Z387 72) 80),Z4358,(R u80 (R u72 Z387 72) 80),(R u80 (R u72 Z387 72) 80)⟩,⟨(R (R (R Z1464 u76 76) u84 84) u96 96),Z5558,(R (R (R Z1464 u76 76) u84 84) u96 96),(R (R (R Z1464 u76 76) u84 84) u96 96)⟩,⟨(R u113 Z2506 113),Z6380,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3089,Z7509,Z3089,Z3089⟩⟩,⟨⟨Z927,(R Z4593 u106 106),Z927,Z927⟩,⟨Z1735,(R Z5667 u112 112),Z1735,Z1735⟩,⟨Z2646,(R Z6640 u44 44),Z2646,Z2646⟩,⟨Z3351,(R Z7612 u44 44),Z3351,Z3351⟩⟩,⟨⟨Z1128,(R (R Z5352 u84 84) u96 96),Z1128,Z1128⟩,⟨Z1935,(R Z5768 u106 106),Z1935,Z1935⟩,⟨Z2817,Z6871,Z2817,Z2817⟩,⟨Z3637,(R (R Z7731 u28 28) u64 64),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3713,(R (R Z7775 u64 64) u104 104),(R u65 Z19 65)⟩,⟨Z1160,(R (R Z5380 u84 84) u126 126),Z1160,Z1160⟩,⟨(R u103 Z2015 103),(R (R Z5800 u106 106) u126 126),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2847,(R Z6970 u64 64),Z2847,Z2847⟩⟩,⟨⟨(R u72 Z174 72),Z3880,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1345,(R (R Z5489 u106 106) u112 112),Z1345,Z1345⟩,⟨(R u109 Z2314 109),(R Z6072 u104 104),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3012,Z7320,Z3012,Z3012⟩⟩,⟨⟨Z512,(R Z4426 u96 96),Z512,Z512⟩,⟨(R u93 (R Z1499 u77 77) 93),(R Z5599 u96 96),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u49 Z2526 49),Z6460,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7533,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z983 u84 84),(R Z4688 u126 126),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1799,(R (R Z5700 u112 112) u126 126),Z1799,Z1799⟩,⟨(R Z2679 u84 84),(R Z6737 u28 28),(R Z2679 u84 84),(R Z2679 u84 84)⟩,⟨Z3465,(R Z7662 u104 104),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3764,(R Z7818 u44 44),(R u1 Z36 1)⟩,⟨Z1195,(R Z5407 u84 84),Z1195,Z1195⟩,⟨(R (R Z2055 u8 8) u39 39),(R (R Z5841 u106 106) u126 126),(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨Z2875,Z7082,Z2875,Z2875⟩⟩,⟨⟨(R u72 Z276 72),(R Z4277 u84 84),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R Z1381 u28 28),(R Z5519 u126 126),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u45 Z2337 45),Z6148,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3037,(R Z7361 u64 64),Z3037,Z3037⟩⟩,⟨⟨(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),(R Z4520 u96 96),(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44)⟩,⟨(R u29 Z1564 29),(R Z5623 u126 126),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2558 113),(R Z6520 u28 28),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3244,(R (R Z7551 u44 44) u64 64),Z3244,Z3244⟩⟩,⟨⟨(R Z1011 u28 28),Z4720,(R Z1011 u28 28),(R Z1011 u28 28)⟩,⟨(R Z1839 u44 44),(R (R Z5723 u96 96) u126 126),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2749,Z6819,Z2749,Z2749⟩,⟨Z3536,(R (R Z7689 u28 28) u104 104),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3818,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1219,(R Z5432 u96 96),Z1219,Z1219⟩,⟨Z2189,(R Z5862 u126 126),Z2189,Z2189⟩,⟨(R u113 Z2933 113),(R Z7122 u28 28),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u72 Z329 72),Z4318,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1406,(R (R Z5540 u96 96) u126 126),Z1406,Z1406⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),Z6256,(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,⟨(R (R (R Z3075 u28 28) u44 44) u64 64),Z7495,(R (R (R Z3075 u28 28) u44 44) u64 64),(R (R (R Z3075 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4547 u96 96) u126 126),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5649,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2605 113),Z6592,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3318,Z7573,Z3318,Z3318⟩⟩,⟨⟨Z1108,(R Z5331 u84 84),Z1108,Z1108⟩,⟨(R Z1870 u104 104),(R (R Z5746 u96 96) u112 112),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R Z2782 u126 126),(R Z6841 u44 44),(R Z2782 u126 126),(R Z2782 u126 126)⟩,⟨Z3595,(R (R Z7714 u28 28) u44 44),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3854,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u93 Z1293 93),(R (R Z5459 u96 96) u112 112),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2240,(R Z6000 u104 104),Z2240,Z2240⟩,⟨Z2976,(R (R Z7240 u28 28) u104 104),Z2976,Z2976⟩⟩,⟨⟨(R u80 (R u72 Z396 72) 80),Z4369,(R u80 (R u72 Z396 72) 80),(R u80 (R u72 Z396 72) 80)⟩,⟨(R u29 Z1470 29),(R Z5571 u106 106),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u113 Z2510 113),Z6396,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3093,(R Z7513 u28 28),Z3093,Z3093⟩⟩,⟨⟨(R Z931 u84 84),(R Z4603 u112 112),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1751,(R Z5673 u106 106),Z1751,Z1751⟩,⟨Z2650,Z6656,Z2650,Z2650⟩,⟨Z3359,Z7625,Z3359,Z3359⟩⟩,⟨⟨Z1135,(R (R Z5358 u84 84) u112 112),Z1135,Z1135⟩,⟨Z1939,(R Z5774 u112 112),Z1939,Z1939⟩,⟨(R u103 Z2821 103),(R Z6880 u64 64),(R u103 Z2821 103),(R u103 Z2821 103)⟩,⟨Z3645,Z7735,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3724,(R (R Z7797 u44 44) u104 104),(R u65 Z23 65)⟩,⟨Z1172,(R (R Z5385 u84 84) u112 112),Z1172,Z1172⟩,⟨(R (R u103 Z2026 103) u104 104),Z5806,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨Z2856,(R (R Z6985 u28 28) u44 44),Z2856,Z2856⟩⟩,⟨⟨(R u65 Z221 65),Z3884,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1349,(R Z5497 u126 126),Z1349,Z1349⟩,⟨(R u109 Z2319 109),Z6088,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3021,Z7337,Z3021,Z3021⟩⟩,⟨⟨(R u15 (R u12 Z519 12) 15),Z4456,(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,⟨(R u29 Z1504 29),(R Z5604 u96 96),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2530 49),Z6475,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨(R Z3181 u64 64),(R Z7538 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z988,(R Z4695 u112 112),Z988,Z988⟩,⟨Z1815,(R Z5705 u126 126),Z1815,Z1815⟩,⟨(R u113 Z2708 113),(R Z6795 u28 28),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3491,(R Z7670 u44 44),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3771,Z7833,(R u1 Z40 1)⟩,⟨Z1199,(R (R Z5411 u84 84) u112 112),Z1199,Z1199⟩,⟨Z2107,(R (R (R Z5845 u106 106) u112 112) u126 126),Z2107,Z2107⟩,⟨Z2884,Z7086,Z2884,Z2884⟩⟩,⟨⟨(R u72 Z285 72),(R Z4290 u84 84),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1388,Z5526,Z1388,Z1388⟩,⟨(R u45 Z2385 45),Z6184,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3043,(R Z7379 u44 44),Z3043,Z3043⟩⟩,⟨⟨(R u80 (R u78 Z709 78) 80),(R Z4530 u96 96),(R u80 (R u78 Z709 78) 80),(R u80 (R u78 Z709 78) 80)⟩,⟨(R u29 Z1568 29),(R Z5634 u106 106),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2577 49),(R Z6540 u104 104),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3259,Z7555,Z3259,Z3259⟩⟩,⟨⟨(R u29 Z1044 29),(R Z4732 u126 126),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1848,(R (R Z5734 u96 96) u106 106),Z1848,Z1848⟩,⟨Z2754,Z6824,Z2754,Z2754⟩,⟨Z3555,(R Z7694 u28 28),Z3555,Z3555⟩⟩⟩,⟨⟨⟨Z87,Z3823,Z87,Z87⟩,⟨Z1231,(R Z5441 u126 126),Z1231,Z1231⟩,⟨(R Z2212 u44 44),(R (R Z5866 u112 112) u126 126),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2952,(R (R Z7151 u64 64) u104 104),Z2952,Z2952⟩⟩,⟨⟨(R u103 (R u72 Z336 72) 103),Z4336,(R u103 (R u72 Z336 72) 103),(R u103 (R u72 Z336 72) 103)⟩,⟨Z1410,(R Z5546 u112 112),Z1410,Z1410⟩,⟨(R u49 Z2492 49),(R Z6292 u64 64),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3080,(R Z7501 u28 28),Z3080,Z3080⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4553,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5656 u96 96) u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2615 113),(R Z6608 u104 104),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3325,(R (R Z7581 u28 28) u44 44),Z3325,Z3325⟩⟩,⟨⟨Z1117,(R (R Z5338 u84 84) u126 126),Z1117,Z1117⟩,⟨(R u109 Z1905 109),(R Z5751 u96 96),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2786 u126 126),(R Z6849 u44 44),(R Z2786 u126 126),(R Z2786 u126 126)⟩,⟨Z3616,(R Z7719 u28 28),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3860,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1315,Z5464,Z1315,Z1315⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),Z6016,(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,⟨(R (R Z2995 u106 106) u126 126),Z7285,(R (R Z2995 u106 106) u126 126),(R (R Z2995 u106 106) u126 126)⟩⟩,⟨⟨(R u1 Z421 1),Z4376,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u29 Z1477 29),Z5576,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2514 113),Z6412,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3097,(R Z7517 u28 28),Z3097,Z3097⟩⟩,⟨⟨Z936,(R Z4616 u126 126),Z936,Z936⟩,⟨Z1761,Z5677,Z1761,Z1761⟩,⟨Z2654,(R Z6672 u64 64),Z2654,Z2654⟩,⟨Z3382,(R Z7634 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z1139,(R (R (R Z5366 u84 84) u96 96) u106 106),Z1139,Z1139⟩,⟨Z1945,(R Z5780 u112 112),Z1945,Z1945⟩,⟨Z2828,(R Z6925 u44 44),Z2828,Z2828⟩,⟨Z3656,(R (R Z7747 u64 64) u104 104),Z3656,Z3656⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3690,(R (R Z7753 u44 44) u64 64),(R u1 Z4 1)⟩,⟨Z1145,(R (R Z5372 u84 84) u96 96),Z1145,Z1145⟩,⟨Z1969,(R Z5786 u126 126),Z1969,Z1969⟩,⟨(R u103 Z2833 103),Z6949,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u65 Z130 65),Z3873,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1330 u28 28),(R Z5474 u106 106),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u45 Z2298 45),Z6036,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3000,Z7310,Z3000,Z3000⟩⟩,⟨⟨(R u65 Z447 65),Z4386,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1488 93),(R Z5582 u126 126),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2519 113),Z6432,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3103,(R Z7524 u44 44),Z3103,Z3103⟩⟩,⟨⟨Z959,(R Z4660 u106 106),Z959,Z959⟩,⟨(R Z1787 u39 39),(R Z5689 u106 106),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2666,(R Z6688 u64 64),Z2666,Z2666⟩,⟨Z3433,(R Z7639 u28 28),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3756,(R (R Z7807 u64 64) u104 104),(R u65 Z28 65)⟩,⟨Z1181,(R (R Z5397 u84 84) u106 106),Z1181,Z1181⟩,⟨Z2042,Z5811,Z2042,Z2042⟩,⟨(R Z2865 u64 64),(R (R Z7015 u64 64) u104 104),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z266,(R Z4258 u84 84),Z266,Z266⟩,⟨Z1356,(R Z5502 u112 112),Z1356,Z1356⟩,⟨(R u109 (R Z2328 u77 77) 109),Z6120,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨Z3029,(R (R Z7346 u28 28) u44 44),Z3029,Z3029⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),Z4492,(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,⟨(R u93 (R u78 Z1532 78) 93),Z5613,(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u113 Z2551 113),(R Z6492 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3229,(R Z7543 u104 104),Z3229,Z3229⟩⟩,⟨⟨Z996,(R (R Z4703 u112 112) u126 126),Z996,Z996⟩,⟨Z1824,(R Z5713 u96 96),Z1824,Z1824⟩,⟨Z2731,Z6806,Z2731,Z2731⟩,⟨Z3503,Z7678,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3795,(R Z7847 u64 64),(R u1 Z45 1)⟩,⟨Z1205,(R (R Z5417 u84 84) u126 126),Z1205,Z1205⟩,⟨Z2144,(R Z5853 u112 112),Z2144,Z2144⟩,⟨(R Z2891 u104 104),Z7091,(R Z2891 u104 104),(R Z2891 u104 104)⟩⟩,⟨⟨(R u78 Z290 78),(R Z4300 u84 84),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1393,(R Z5532 u96 96),Z1393,Z1393⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z6208 u44 44),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3048,(R Z7391 u64 64),Z3048,Z3048⟩⟩,⟨⟨(R (R u15 (R Z745 u13 13) 15) u16 16),(R (R Z4536 u96 96) u112 112),(R (R u15 (R Z745 u13 13) 15) u16 16),(R (R u15 (R Z745 u13 13) 15) u16 16)⟩,⟨(R (R Z1604 u79 79) u96 96),Z5639,(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨(R u49 Z2588 49),Z6560,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨(R (R Z3311 u112 112) u126 126),(R Z7565 u64 64),(R (R Z3311 u112 112) u126 126),(R (R Z3311 u112 112) u126 126)⟩⟩,⟨⟨(R u93 Z1077 93),(R (R Z5322 u84 84) u112 112),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1859,(R Z5739 u96 96),Z1859,Z1859⟩,⟨Z2764,(R (R Z6832 u28 28) u44 44),Z2764,Z2764⟩,⟨Z3572,(R (R (R Z7705 u28 28) u44 44) u104 104),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3829,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u29 Z1255 29),(R Z5449 u112 112),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2224,Z5960,Z2224,Z2224⟩,⟨Z2963,(R Z7204 u28 28),Z2963,Z2963⟩⟩,⟨⟨(R u72 Z382 72),(R Z4352 u112 112),(R u72 Z382 72),(R u72 Z382 72)⟩,⟨(R (R Z1461 u84 84) u96 96),(R Z5554 u112 112),(R (R Z1461 u84 84) u96 96),(R (R Z1461 u84 84) u96 96)⟩,⟨(R u49 Z2501 49),Z6368,(R u49 Z2501 49),(R u49 Z2501 49)⟩,⟨Z3086,Z7506,Z3086,Z3086⟩⟩,⟨⟨Z907,(R Z4571 u112 112),Z907,Z907⟩,⟨Z1723,(R (R Z5661 u96 96) u126 126),Z1723,Z1723⟩,⟨Z2634,(R (R Z6628 u64 64) u104 104),Z2634,Z2634⟩,⟨Z3335,(R Z7590 u44 44),Z3335,Z3335⟩⟩,⟨⟨Z1124,(R (R Z5347 u84 84) u112 112),Z1124,Z1124⟩,⟨Z1925,Z5757,Z1925,Z1925⟩,⟨(R Z2810 u39 39),(R Z6863 u44 44),(R Z2810 u39 39),(R Z2810 u39 39)⟩,⟨Z3632,(R (R Z7726 u28 28) u64 64),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3707,(R Z7765 u64 64),(R u1 Z11 1)⟩,⟨Z1154,(R (R Z5377 u84 84) u112 112),Z1154,Z1154⟩,⟨(R Z1974 u104 104),(R (R Z5797 u106 106) u112 112),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2843,Z6953,Z2843,Z2843⟩⟩,⟨⟨(R u12 Z155 12),Z3877,(R u12 Z155 12),(R u12 Z155 12)⟩,⟨Z1341,(R Z5479 u126 126),Z1341,Z1341⟩,⟨(R u45 Z2306 45),(R Z6060 u28 28),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3005,Z7314,Z3005,Z3005⟩⟩,⟨⟨(R u78 Z491 78),(R Z4415 u126 126),(R u78 Z491 78),(R u78 Z491 78)⟩,⟨(R u93 Z1493 93),(R Z5593 u112 112),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2523 49),(R Z6448 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7530 u64 64),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z980,(R Z4675 u112 112),Z980,Z980⟩,⟨(R u103 Z1796 103),(R Z5696 u126 126),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R Z2676 u84 84),(R Z6708 u64 64),(R Z2676 u84 84),(R Z2676 u84 84)⟩,⟨Z3462,(R Z7659 u64 64),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3761,(R (R Z7814 u64 64) u104 104),(R u65 Z32 65)⟩,⟨Z1190,(R (R Z5403 u84 84) u112 112),Z1190,Z1190⟩,⟨(R (R Z2052 u8 8) u39 39),(R Z5816 u126 126),(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨Z2870,(R Z7033 u64 64),Z2870,Z2870⟩⟩,⟨⟨(R (R Z271 u8 8) u14 14),(R Z4274 u84 84),(R (R Z271 u8 8) u14 14),(R (R Z271 u8 8) u14 14)⟩,⟨Z1360,(R Z5510 u96 96),Z1360,Z1360⟩,⟨(R u45 Z2332 45),Z6136,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3033,(R Z7350 u28 28),Z3033,Z3033⟩⟩,⟨⟨(R (R Z563 u76 76) u79 79),Z4500,(R (R Z563 u76 76) u79 79),(R (R Z563 u76 76) u79 79)⟩,⟨(R u29 Z1555 29),(R Z5620 u112 112),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2555 113),(R (R Z6508 u28 28) u44 44),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨(R Z3235 u64 64),(R Z7548 u44 44),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z1005,Z4712,Z1005,Z1005⟩,⟨Z1831,(R Z5719 u96 96),Z1831,Z1831⟩,⟨Z2742,Z6812,Z2742,Z2742⟩,⟨Z3527,(R Z7686 u64 64),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3811,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1212,(R Z5426 u112 112),Z1212,Z1212⟩,⟨(R Z2159 u44 44),(R Z5858 u126 126),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u49 Z2908 49),(R Z7099 u104 104),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u15 Z314 15),(R Z4310 u84 84),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1400,(R (R Z5537 u96 96) u112 112),Z1400,Z1400⟩,⟨(R (R Z2457 u16 16) u44 44),(R Z6232 u64 64),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨Z3052,Z7492,Z3052,Z3052⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4543 u96 96),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1630 u16 16) u64 64),(R (R Z5645 u112 112) u126 126),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u113 Z2602 113),Z6580,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨(R (R Z3315 u96 96) u112 112),(R Z7570 u104 104),(R (R Z3315 u96 96) u112 112),(R (R Z3315 u96 96) u112 112)⟩⟩,⟨⟨Z1095,(R Z5328 u84 84),Z1095,Z1095⟩,⟨(R Z1866 u104 104),(R (R Z5743 u96 96) u112 112),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2776,(R (R Z6838 u28 28) u64 64),Z2776,Z2776⟩,⟨Z3589,(R (R Z7709 u28 28) u104 104),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3848,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u93 Z1286 93),(R Z5454 u96 96),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2237,(R Z5988 u28 28),Z2237,Z2237⟩,⟨Z2969,(R Z7208 u44 44),Z2969,Z2969⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R Z4362 u126 126),(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R (R (R Z1465 u76 76) u84 84) u96 96),(R Z5566 u106 106),(R (R (R Z1465 u76 76) u84 84) u96 96),(R (R (R Z1465 u76 76) u84 84) u96 96)⟩,⟨(R u113 Z2507 113),Z6384,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3090,Z7510,Z3090,Z3090⟩⟩,⟨⟨Z928,(R Z4596 u106 106),Z928,Z928⟩,⟨Z1736,Z5668,Z1736,Z1736⟩,⟨Z2647,(R Z6644 u44 44),Z2647,Z2647⟩,⟨Z3352,(R Z7613 u44 44),Z3352,Z3352⟩⟩,⟨⟨Z1132,(R Z5353 u84 84),Z1132,Z1132⟩,⟨Z1936,(R (R Z5769 u106 106) u112 112),Z1936,Z1936⟩,⟨Z2818,(R Z6873 u64 64),Z2818,Z2818⟩,⟨Z3639,(R (R Z7732 u28 28) u64 64),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3715,(R Z7776 u44 44),(R u65 Z20 65)⟩,⟨Z1167,(R Z5381 u84 84),Z1167,Z1167⟩,⟨(R u103 Z2022 103),(R Z5801 u106 106),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2850,(R Z6981 u64 64),Z2850,Z2850⟩⟩,⟨⟨(R u72 Z180 72),Z3881,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1346,(R (R Z5492 u106 106) u126 126),Z1346,Z1346⟩,⟨(R u109 Z2315 109),(R Z6076 u44 44),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3015,(R Z7321 u28 28),Z3015,Z3015⟩⟩,⟨⟨(R u15 (R u12 Z513 12) 15),(R Z4428 u96 96),(R u15 (R u12 Z513 12) 15),(R u15 (R u12 Z513 12) 15)⟩,⟨Z1500,(R (R Z5601 u96 96) u106 106),Z1500,Z1500⟩,⟨(R u49 Z2527 49),(R Z6464 u104 104),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3176,Z7535,Z3176,Z3176⟩⟩,⟨⟨(R Z984 u84 84),Z4690,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1800,(R Z5701 u112 112),Z1800,Z1800⟩,⟨(R Z2680 u84 84),(R Z6747 u64 64),(R Z2680 u84 84),(R Z2680 u84 84)⟩,⟨Z3467,(R Z7663 u104 104),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3765,(R (R Z7822 u44 44) u64 64),(R u1 Z37 1)⟩,⟨Z1196,(R (R Z5408 u84 84) u112 112),Z1196,Z1196⟩,⟨(R Z2056 u8 8),(R Z5842 u106 106),(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2877,Z7083,Z2877,Z2877⟩⟩,⟨⟨(R u72 Z277 72),(R Z4278 u84 84),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R Z1383 u28 28),(R Z5521 u96 96),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6152,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3038,(R (R Z7370 u44 44) u104 104),Z3038,Z3038⟩⟩,⟨⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R (R Z4527 u96 96) u106 106),(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44)⟩,⟨(R u29 (R u15 Z1565 15) 29),Z5624,(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨Z2574,(R Z6524 u28 28),Z2574,Z2574⟩,⟨Z3246,Z7552,Z3246,Z3246⟩⟩,⟨⟨(R Z1014 u28 28),(R Z4723 u126 126),(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨(R Z1840 u44 44),(R Z5724 u96 96),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨Z2750,(R Z6821 u104 104),Z2750,Z2750⟩,⟨Z3540,(R (R Z7690 u28 28) u44 44),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3820,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1224 u8 8),Z5434,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2205,(R Z5863 u112 112),Z2205,Z2205⟩,⟨Z2942,(R (R Z7127 u28 28) u64 64),Z2942,Z2942⟩⟩,⟨⟨(R u103 (R u72 Z330 72) 103),Z4322,(R u103 (R u72 Z330 72) 103),(R u103 (R u72 Z330 72) 103)⟩,⟨Z1407,(R Z5541 u96 96),Z1407,Z1407⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),Z6260,(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,⟨(R (R (R Z3077 u28 28) u44 44) u64 64),Z7496,(R (R (R Z3077 u28 28) u44 44) u64 64),(R (R (R Z3077 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4548 u96 96) u126 126),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5652 u126 126),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2612 113),Z6596,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3319,Z7574,Z3319,Z3319⟩⟩,⟨⟨Z1111,(R Z5334 u84 84),Z1111,Z1111⟩,⟨Z1871,(R (R Z5748 u96 96) u126 126),Z1871,Z1871⟩,⟨Z2783,Z6842,Z2783,Z2783⟩,⟨Z3613,(R (R Z7715 u28 28) u44 44),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3855,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u93 Z1299 93),(R Z5460 u96 96),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2241,(R Z6004 u44 44),Z2241,Z2241⟩,⟨Z2987,(R (R Z7241 u28 28) u44 44),Z2987,Z2987⟩⟩,⟨⟨(R (R u72 Z402 72) u104 104),Z4372,(R (R u72 Z402 72) u104 104),(R (R u72 Z402 72) u104 104)⟩,⟨(R u29 Z1472 29),(R Z5572 u112 112),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u113 Z2511 113),(R Z6400 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3094,(R (R Z7514 u28 28) u104 104),Z3094,Z3094⟩⟩,⟨⟨(R Z932 u84 84),(R Z4604 u112 112),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1754,Z5674,Z1754,Z1754⟩,⟨Z2651,Z6660,Z2651,Z2651⟩,⟨Z3372,(R Z7626 u64 64),Z3372,Z3372⟩⟩,⟨⟨Z1136,(R Z5359 u84 84),Z1136,Z1136⟩,⟨Z1940,Z5775,Z1940,Z1940⟩,⟨Z2822,Z6887,Z2822,Z2822⟩,⟨Z3647,(R (R Z7741 u44 44) u104 104),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3733,(R (R Z7798 u44 44) u104 104),(R u65 Z24 65)⟩,⟨Z1175,(R Z5386 u84 84),Z1175,Z1175⟩,⟨(R (R u103 Z2027 103) u104 104),(R Z5807 u112 112),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2859,(R Z6987 u28 28),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z232 65),Z3885,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1350,Z5498,Z1350,Z1350⟩,⟨(R u109 Z2320 109),Z6092,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3023,Z7338,Z3023,Z3023⟩⟩,⟨⟨(R u12 Z522 12),(R Z4469 u96 96),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u29 Z1505 29),(R Z5605 u96 96),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2531 49),Z6476,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨(R Z3182 u64 64),(R (R Z7539 u44 44) u104 104),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z990,(R Z4696 u112 112),Z990,Z990⟩,⟨Z1818,(R Z5707 u126 126),Z1818,Z1818⟩,⟨(R u113 Z2713 113),(R Z6798 u104 104),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3495,(R (R Z7672 u44 44) u64 64),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3773,Z7835,(R u1 Z41 1)⟩,⟨Z1200,(R Z5412 u84 84),Z1200,Z1200⟩,⟨(R u109 Z2121 109),(R (R Z5846 u106 106) u112 112),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2887 u104 104),(R Z7087 u104 104),(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨(R u72 Z286 72),(R (R Z4294 u84 84) u112 112),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1389,(R Z5527 u112 112),Z1389,Z1389⟩,⟨(R u45 (R u15 Z2386 15) 45),(R Z6192 u28 28),(R u45 (R u15 Z2386 15) 45),(R u45 (R u15 Z2386 15) 45)⟩,⟨Z3044,(R Z7380 u44 44),Z3044,Z3044⟩⟩,⟨⟨(R u80 (R u78 Z710 78) 80),(R Z4532 u96 96),(R u80 (R u78 Z710 78) 80),(R u80 (R u78 Z710 78) 80)⟩,⟨(R u29 (R u15 Z1569 15) 29),(R Z5635 u106 106),(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u49 Z2578 49),(R Z6544 u44 44),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3260,(R Z7556 u64 64),Z3260,Z3260⟩⟩,⟨⟨(R u29 Z1050 29),(R Z5313 u84 84),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1852,(R (R Z5735 u96 96) u106 106),Z1852,Z1852⟩,⟨Z2755,(R Z6828 u64 64),Z2755,Z2755⟩,⟨Z3561,(R (R Z7696 u28 28) u64 64),Z3561,Z3561⟩⟩⟩,⟨⟨⟨Z88,Z3824,Z88,Z88⟩,⟨(R u72 Z1237 72),Z5442,(R u72 Z1237 72),(R u72 Z1237 72)⟩,⟨(R Z2214 u44 44),(R Z5867 u112 112),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z2953,(R (R Z7157 u44 44) u64 64),Z2953,Z2953⟩⟩,⟨⟨(R u103 Z342 103),(R Z4344 u106 106),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1411,Z5547,Z1411,Z1411⟩,⟨(R u49 Z2493 49),Z6352,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3082,Z7502,Z3082,Z3082⟩⟩,⟨⟨Z883,Z4554,Z883,Z883⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5657 u96 96),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2616 113),(R Z6612 u104 104),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3326,(R Z7582 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z1118,(R Z5339 u84 84),Z1118,Z1118⟩,⟨(R u109 Z1906 109),(R (R Z5752 u96 96) u126 126),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2787,Z6850,Z2787,Z2787⟩,⟨Z3617,(R Z7720 u28 28),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3861,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1316,Z5467,Z1316,Z1316⟩,⟨(R (R Z2292 u76 76) u106 106),Z6020,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨(R Z2996 u106 106),(R Z7286 u64 64),(R Z2996 u106 106),(R Z2996 u106 106)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4377 u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 (R Z1483 u13 13) 29),(R Z5577 u112 112),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u113 Z2515 113),Z6416,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3098,(R Z7519 u28 28),Z3098,Z3098⟩⟩,⟨⟨Z941,Z4618,Z941,Z941⟩,⟨(R Z1762 u106 106),(R Z5678 u126 126),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2659,Z6676,Z2659,Z2659⟩,⟨Z3384,(R (R Z7635 u28 28) u104 104),Z3384,Z3384⟩⟩,⟨⟨Z1140,(R (R Z5367 u84 84) u96 96),Z1140,Z1140⟩,⟨Z1947,(R (R Z5781 u112 112) u126 126),Z1947,Z1947⟩,⟨(R u103 Z2829 103),(R Z6931 u64 64),(R u103 Z2829 103),(R u103 Z2829 103)⟩,⟨Z3672,(R Z7748 u44 44),Z3672,Z3672⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3691,(R Z7758 u64 64),(R u1 Z6 1)⟩,⟨Z1146,(R Z5373 u84 84),Z1146,Z1146⟩,⟨(R Z1971 u104 104),Z5787,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2835,Z6950,Z2835,Z2835⟩⟩,⟨⟨Z139,Z3874,Z139,Z139⟩,⟨(R Z1333 u28 28),(R Z5476 u112 112),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R u45 Z2299 45),Z6048,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3002,Z7311,Z3002,Z3002⟩⟩,⟨⟨(R Z455 u77 77),Z4388,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u93 Z1489 93),(R Z5586 u126 126),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2520 113),Z6436,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3104,Z7525,Z3104,Z3104⟩⟩,⟨⟨Z960,(R (R Z4667 u106 106) u126 126),Z960,Z960⟩,⟨(R Z1788 u39 39),(R (R Z5691 u106 106) u126 126),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2668,Z6692,Z2668,Z2668⟩,⟨Z3434,(R (R Z7642 u28 28) u64 64),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3758,(R Z7808 u104 104),(R u65 Z29 65)⟩,⟨Z1183,(R (R (R Z5398 u84 84) u106 106) u112 112),Z1183,Z1183⟩,⟨Z2044,(R Z5812 u126 126),Z2044,Z2044⟩,⟨(R Z2866 u64 64),(R Z7017 u44 44),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R (R Z268 u8 8) u14 14),(R Z4266 u84 84),(R (R Z268 u8 8) u14 14),(R (R Z268 u8 8) u14 14)⟩,⟨Z1357,Z5503,Z1357,Z1357⟩,⟨Z2329,Z6124,Z2329,Z2329⟩,⟨Z3030,(R Z7347 u28 28),Z3030,Z3030⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),(R Z4494 u112 112),(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,⟨(R u93 (R u78 Z1534 78) 93),Z5616,(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u113 Z2552 113),(R Z6496 u28 28),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨(R Z3232 u64 64),(R Z7544 u104 104),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z999,(R (R Z4704 u112 112) u126 126),Z999,Z999⟩,⟨Z1825,(R (R Z5715 u96 96) u126 126),Z1825,Z1825⟩,⟨Z2734,(R Z6807 u28 28),Z2734,Z2734⟩,⟨Z3505,Z7680,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3797,(R Z7848 u64 64),(R u65 Z62 65)⟩,⟨Z1206,Z5419,Z1206,Z1206⟩,⟨Z2156,(R Z5854 u112 112),Z2156,Z2156⟩,⟨(R Z2892 u104 104),Z7092,(R Z2892 u104 104),(R Z2892 u104 104)⟩⟩,⟨⟨(R u78 Z291 78),(R Z4304 u84 84),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1394,(R Z5533 u96 96),Z1394,Z1394⟩,⟨(R u109 Z2420 109),Z6212,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3049,Z7489,Z3049,Z3049⟩⟩,⟨⟨(R (R u15 (R Z746 u13 13) 15) u16 16),(R Z4538 u96 96),(R (R u15 (R Z746 u13 13) 15) u16 16),(R (R u15 (R Z746 u13 13) 15) u16 16)⟩,⟨(R (R Z1627 u16 16) u28 28),(R Z5641 u126 126),(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨(R u49 Z2589 49),Z6564,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨(R (R Z3312 u96 96) u126 126),(R Z7566 u64 64),(R (R Z3312 u96 96) u126 126),(R (R Z3312 u96 96) u126 126)⟩⟩,⟨⟨(R u93 Z1082 93),(R Z5323 u84 84),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1860,(R Z5740 u96 96),Z1860,Z1860⟩,⟨Z2770,(R Z6833 u28 28),Z2770,Z2770⟩,⟨Z3574,(R (R Z7706 u28 28) u104 104),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3830,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u29 Z1261 29),Z5450,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2225,Z5976,Z2225,Z2225⟩,⟨Z2964,Z7205,Z2964,Z2964⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z4354,(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R (R Z1462 u76 76) u96 96),Z5555,(R (R Z1462 u76 76) u96 96),(R (R Z1462 u76 76) u96 96)⟩,⟨(R u49 Z2503 49),(R Z6372 u104 104),(R u49 Z2503 49),(R u49 Z2503 49)⟩,⟨Z3087,Z7507,Z3087,Z3087⟩⟩,⟨⟨Z908,(R Z4572 u112 112),Z908,Z908⟩,⟨Z1733,(R Z5662 u96 96),Z1733,Z1733⟩,⟨Z2644,(R Z6632 u44 44),Z2644,Z2644⟩,⟨Z3339,(R Z7608 u104 104),Z3339,Z3339⟩⟩,⟨⟨Z1125,(R Z5348 u84 84),Z1125,Z1125⟩,⟨Z1928,Z5758,Z1928,Z1928⟩,⟨Z2815,(R Z6864 u44 44),Z2815,Z2815⟩,⟨Z3633,(R Z7727 u28 28),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3708,(R (R Z7769 u44 44) u104 104),(R u1 Z13 1)⟩,⟨Z1155,(R Z5378 u84 84),Z1155,Z1155⟩,⟨Z1975,(R Z5798 u106 106),Z1975,Z1975⟩,⟨Z2844,(R Z6958 u64 64),Z2844,Z2844⟩⟩,⟨⟨(R u12 Z161 12),Z3878,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1342,Z5480,Z1342,Z1342⟩,⟨(R u45 (R Z2312 u13 13) 45),Z6064,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z3006,Z7316,Z3006,Z3006⟩⟩,⟨⟨(R u78 Z502 78),Z4420,(R u78 Z502 78),(R u78 Z502 78)⟩,⟨(R u93 Z1495 93),(R Z5596 u126 126),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2524 49),(R Z6452 u28 28),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7531 u104 104),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z981,(R Z4676 u112 112),Z981,Z981⟩,⟨(R u103 Z1797 103),Z5697,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R Z2677 u84 84),(R Z6712 u64 64),(R Z2677 u84 84),(R Z2677 u84 84)⟩,⟨Z3463,(R (R Z7660 u44 44) u104 104),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3762,(R (R Z7816 u64 64) u104 104),(R u65 Z34 65)⟩,⟨Z1192,(R Z5404 u84 84),Z1192,Z1192⟩,⟨(R (R Z2053 u8 8) u39 39),(R (R Z5838 u106 106) u112 112),(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨Z2871,Z7039,Z2871,Z2871⟩⟩,⟨⟨(R (R Z273 u8 8) u14 14),(R Z4275 u84 84),(R (R Z273 u8 8) u14 14),(R (R Z273 u8 8) u14 14)⟩,⟨Z1374,Z5512,Z1374,Z1374⟩,⟨(R u45 Z2334 45),(R Z6140 u104 104),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3034,(R (R Z7352 u28 28) u64 64),Z3034,Z3034⟩⟩,⟨⟨(R u12 Z567 12),(R Z4508 u126 126),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u29 (R u15 Z1556 15) 29),Z5621,(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R u113 Z2556 113),(R Z6512 u28 28),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3237,(R Z7549 u44 44),Z3237,Z3237⟩⟩,⟨⟨Z1008,(R Z4715 u126 126),Z1008,Z1008⟩,⟨Z1834,(R (R Z5720 u96 96) u112 112),Z1834,Z1834⟩,⟨Z2743,(R Z6817 u64 64),Z2743,Z2743⟩,⟨Z3528,(R Z7687 u64 64),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3813,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1214,(R Z5429 u126 126),Z1214,Z1214⟩,⟨(R Z2160 u44 44),Z5859,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u113 Z2921 113),(R Z7107 u28 28),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4312 u84 84),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1401,(R Z5538 u96 96),Z1401,Z1401⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),Z6244,(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨Z3054,(R Z7493 u104 104),Z3054,Z3054⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4544 u96 96),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R Z5646 u112 112),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2603 113),Z6584,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨(R (R (R Z3316 u96 96) u112 112) u126 126),(R Z7571 u44 44),(R (R (R Z3316 u96 96) u112 112) u126 126),(R (R (R Z3316 u96 96) u112 112) u126 126)⟩⟩,⟨⟨Z1101,(R (R Z5329 u84 84) u96 96),Z1101,Z1101⟩,⟨(R Z1867 u104 104),(R (R Z5744 u96 96) u112 112),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2779,Z6839,Z2779,Z2779⟩,⟨Z3591,(R (R (R Z7711 u28 28) u64 64) u104 104),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3850,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 Z1287 93),(R Z5455 u96 96),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2238,Z5992,Z2238,Z2238⟩,⟨Z2970,(R Z7231 u44 44),Z2970,Z2970⟩⟩,⟨⟨(R u72 Z391 72),(R Z4364 u126 126),(R u72 Z391 72),(R u72 Z391 72)⟩,⟨(R u29 Z1468 29),(R (R Z5567 u106 106) u112 112),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u113 Z2508 113),Z6388,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3091,(R Z7511 u64 64),Z3091,Z3091⟩⟩,⟨⟨Z929,Z4600,Z929,Z929⟩,⟨Z1737,(R Z5670 u126 126),Z1737,Z1737⟩,⟨Z2648,(R Z6648 u44 44),Z2648,Z2648⟩,⟨Z3353,(R (R Z7617 u44 44) u64 64),Z3353,Z3353⟩⟩,⟨⟨Z1133,(R Z5354 u84 84),Z1133,Z1133⟩,⟨Z1937,(R Z5770 u106 106),Z1937,Z1937⟩,⟨(R u103 Z2819 103),Z6876,(R u103 Z2819 103),(R u103 Z2819 103)⟩,⟨Z3642,(R Z7733 u104 104),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3716,(R Z7777 u44 44),(R u65 Z21 65)⟩,⟨Z1169,(R (R Z5383 u84 84) u106 106),Z1169,Z1169⟩,⟨(R (R u103 Z2024 103) u104 104),(R Z5802 u112 112),(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨Z2852,(R Z6982 u28 28),Z2852,Z2852⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3882,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1347,(R Z5494 u112 112),Z1347,Z1347⟩,⟨(R u109 Z2316 109),Z6080,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3018,(R Z7332 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u15 (R u12 Z517 12) 15),(R Z4451 u112 112),(R u15 (R u12 Z517 12) 15),(R u15 (R u12 Z517 12) 15)⟩,⟨(R u29 Z1501 29),(R Z5602 u96 96),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2528 49),(R Z6468 u44 44),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R Z3179 u64 64),Z7536,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R Z985 u84 84),Z4692,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u103 Z1808 103),(R Z5703 u126 126),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2681,(R Z6772 u44 44),Z2681,Z2681⟩,⟨Z3488,(R (R Z7666 u64 64) u104 104),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3767,(R Z7824 u44 44),(R u1 Z38 1)⟩,⟨Z1197,(R (R Z5409 u84 84) u112 112),Z1197,Z1197⟩,⟨Z2083,(R (R Z5843 u106 106) u112 112),Z2083,Z2083⟩,⟨Z2879,(R Z7084 u28 28),Z2879,Z2879⟩⟩,⟨⟨(R u78 Z282 78),(R Z4280 u84 84),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R Z1384 u28 28),Z5522,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨Z2382,(R Z6168 u64 64),Z2382,Z2382⟩,⟨Z3041,(R Z7377 u44 44),Z3041,Z3041⟩⟩,⟨⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R (R Z4528 u96 96) u106 106),(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44)⟩,⟨(R u29 Z1566 29),(R Z5632 u106 106),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2575,(R (R Z6532 u28 28) u64 64),Z2575,Z2575⟩,⟨Z3247,Z7553,Z3247,Z3247⟩⟩,⟨⟨(R Z1015 u28 28),Z4727,(R Z1015 u28 28),(R Z1015 u28 28)⟩,⟨Z1846,(R (R Z5732 u96 96) u106 106),Z1846,Z1846⟩,⟨Z2751,(R Z6822 u44 44),Z2751,Z2751⟩,⟨Z3545,(R Z7691 u28 28),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3821,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1226 u8 8),(R Z5438 u112 112),(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨Z2209,(R (R Z5864 u112 112) u126 126),Z2209,Z2209⟩,⟨Z2946,(R Z7130 u44 44),Z2946,Z2946⟩⟩,⟨⟨(R u72 Z332 72),(R Z4326 u96 96),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1408,Z5542,Z1408,Z1408⟩,⟨(R u49 Z2490 49),(R Z6264 u104 104),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R (R (R Z3078 u28 28) u44 44) u64 64),Z7498,(R (R (R Z3078 u28 28) u44 44) u64 64),(R (R (R Z3078 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4550 u96 96),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5653 u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2613 113),(R Z6600 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3320,(R Z7577 u64 64),Z3320,Z3320⟩⟩,⟨⟨Z1114,(R (R Z5335 u84 84) u112 112),Z1114,Z1114⟩,⟨(R u45 Z1879 45),(R Z5749 u96 96),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R Z2784 u126 126),(R Z6847 u64 64),(R Z2784 u126 126),(R Z2784 u126 126)⟩,⟨Z3614,(R (R (R Z7717 u28 28) u44 44) u64 64),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3856,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1304,(R (R Z5462 u96 96) u126 126),Z1304,Z1304⟩,⟨Z2276,Z6008,Z2276,Z2276⟩,⟨(R (R Z2993 u106 106) u126 126),(R Z7275 u44 44),(R (R Z2993 u106 106) u126 126),(R (R Z2993 u106 106) u126 126)⟩⟩,⟨⟨Z406,Z4373,Z406,Z406⟩,⟨(R u29 Z1473 29),Z5573,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u113 Z2512 113),Z6404,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3095,(R (R Z7515 u28 28) u44 44),Z3095,Z3095⟩⟩,⟨⟨(R Z933 u84 84),Z4608,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R Z1759 u106 106),(R Z5675 u112 112),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2652,Z6664,Z2652,Z2652⟩,⟨Z3373,(R Z7629 u64 64),Z3373,Z3373⟩⟩,⟨⟨Z1137,(R (R Z5361 u84 84) u126 126),Z1137,Z1137⟩,⟨Z1941,Z5776,Z1941,Z1941⟩,⟨(R u103 Z2823 103),Z6918,(R u103 Z2823 103),(R u103 Z2823 103)⟩,⟨Z3649,(R Z7742 u104 104),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3735,(R (R (R Z7802 u44 44) u64 64) u104 104),(R u65 Z25 65)⟩,⟨Z1177,(R Z5387 u84 84),Z1177,Z1177⟩,⟨(R (R u103 Z2028 103) u104 104),(R Z5808 u112 112),(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨(R Z2861 u64 64),(R (R Z6991 u28 28) u64 64),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u65 Z233 65),Z3886,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1353,(R Z5499 u112 112),Z1353,Z1353⟩,⟨(R u109 Z2322 109),Z6096,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3025,(R Z7342 u64 64),Z3025,Z3025⟩⟩,⟨⟨(R u15 Z531 15),(R Z4470 u96 96),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u29 Z1507 29),(R (R Z5606 u96 96) u126 126),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2532 49),Z6480,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3183,(R Z7540 u104 104),Z3183,Z3183⟩⟩,⟨⟨Z992,(R Z4699 u112 112),Z992,Z992⟩,⟨Z1819,(R Z5708 u96 96),Z1819,Z1819⟩,⟨(R u113 Z2714 113),(R Z6799 u44 44),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3498,Z7673,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3774,(R Z7836 u64 64),(R u1 Z42 1)⟩,⟨Z1201,(R Z5414 u84 84),Z1201,Z1201⟩,⟨(R u109 Z2122 109),(R Z5847 u106 106),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2888,(R Z7088 u44 44),Z2888,Z2888⟩⟩,⟨⟨(R u78 (R u72 Z287 72) 78),(R (R Z4296 u84 84) u112 112),(R u78 (R u72 Z287 72) 78),(R u78 (R u72 Z287 72) 78)⟩,⟨Z1390,Z5528,Z1390,Z1390⟩,⟨(R u45 Z2394 45),Z6196,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3045,(R (R Z7382 u44 44) u64 64),Z3045,Z3045⟩⟩,⟨⟨(R u80 (R u78 Z711 78) 80),(R (R Z4533 u96 96) u112 112),(R u80 (R u78 Z711 78) 80),(R u80 (R u78 Z711 78) 80)⟩,⟨(R u93 Z1590 93),(R (R Z5636 u106 106) u126 126),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2579 49),Z6548,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3261,Z7559,Z3261,Z3261⟩⟩,⟨⟨(R u29 Z1057 29),(R Z5314 u84 84),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1853,(R (R (R Z5736 u96 96) u106 106) u126 126),Z1853,Z1853⟩,⟨Z2756,(R Z6829 u28 28),Z2756,Z2756⟩,⟨Z3564,(R Z7699 u28 28),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3825,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u72 Z1243 72),(R Z5443 u96 96),(R u72 Z1243 72),(R u72 Z1243 72)⟩,⟨Z2217,(R (R Z5868 u112 112) u126 126),Z2217,Z2217⟩,⟨Z2958,Z7165,Z2958,Z2958⟩⟩,⟨⟨(R u103 Z345 103),Z4346,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1412,(R Z5549 u126 126),Z1412,Z1412⟩,⟨(R u49 Z2494 49),Z6356,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3083,Z7503,Z3083,Z3083⟩⟩,⟨⟨Z894,Z4556,Z894,Z894⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5658 u96 96) u112 112),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2617 113),(R Z6616 u104 104),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3327,(R Z7583 u28 28),Z3327,Z3327⟩⟩,⟨⟨Z1119,(R Z5342 u84 84),Z1119,Z1119⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z5754 u106 106),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2796,(R (R Z6856 u44 44) u104 104),Z2796,Z2796⟩,⟨Z3618,(R (R Z7722 u28 28) u64 64),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3864,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1327,(R Z5468 u112 112),Z1327,Z1327⟩,⟨(R (R Z2293 u76 76) u112 112),Z6024,(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨(R (R Z2997 u106 106) u126 126),Z7307,(R (R Z2997 u106 106) u126 126),(R (R Z2997 u106 106) u126 126)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4378 u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1484 93),(R Z5578 u112 112),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2516 113),(R Z6420 u104 104),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3100,(R (R Z7521 u28 28) u64 64),Z3100,Z3100⟩⟩,⟨⟨Z943,Z4620,Z943,Z943⟩,⟨(R Z1763 u106 106),Z5679,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2660,Z6680,Z2660,Z2660⟩,⟨Z3385,(R (R Z7636 u28 28) u44 44),Z3385,Z3385⟩⟩,⟨⟨Z1142,(R (R (R Z5368 u84 84) u96 96) u112 112),Z1142,Z1142⟩,⟨Z1950,(R Z5782 u112 112),Z1950,Z1950⟩,⟨(R u103 Z2830 103),Z6946,(R u103 Z2830 103),(R u103 Z2830 103)⟩,⟨Z3675,(R Z7749 u44 44),Z3675,Z3675⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3697,Z7761,(R u1 Z7 1)⟩,⟨Z1147,(R (R Z5375 u84 84) u106 106),Z1147,Z1147⟩,⟨(R Z1972 u104 104),(R Z5788 u126 126),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2840,(R Z6951 u104 104),Z2840,Z2840⟩⟩,⟨⟨Z141,Z3875,Z141,Z141⟩,⟨Z1335,Z5477,Z1335,Z1335⟩,⟨(R u45 Z2302 45),Z6052,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3003,(R Z7312 u104 104),Z3003,Z3003⟩⟩,⟨⟨Z459,(R Z4403 u112 112),Z459,Z459⟩,⟨(R u93 Z1490 93),(R Z5587 u96 96),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2521 113),Z6440,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3105,Z7527,Z3105,Z3105⟩⟩,⟨⟨Z962,(R (R Z4668 u106 106) u126 126),Z962,Z962⟩,⟨Z1789,(R Z5693 u112 112),Z1789,Z1789⟩,⟨Z2671,Z6696,Z2671,Z2671⟩,⟨Z3437,(R Z7645 u44 44),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3759,(R Z7810 u104 104),(R u65 Z30 65)⟩,⟨Z1184,(R (R Z5399 u84 84) u106 106),Z1184,Z1184⟩,⟨Z2047,Z5813,Z2047,Z2047⟩,⟨Z2867,(R (R Z7021 u44 44) u64 64),Z2867,Z2867⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),(R (R Z4270 u84 84) u96 96),(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨Z1358,(R Z5506 u126 126),Z1358,Z1358⟩,⟨(R u45 Z2330 45),(R Z6128 u28 28),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3031,(R Z7348 u28 28),Z3031,Z3031⟩⟩,⟨⟨(R (R Z561 u76 76) u79 79),(R Z4495 u112 112),(R (R Z561 u76 76) u79 79),(R (R Z561 u76 76) u79 79)⟩,⟨Z1553,(R Z5618 u106 106),Z1553,Z1553⟩,⟨(R u113 Z2553 113),(R Z6500 u28 28),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨(R Z3233 u64 64),(R (R Z7545 u64 64) u104 104),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z1001,(R Z4707 u112 112),Z1001,Z1001⟩,⟨Z1828,(R Z5716 u96 96),Z1828,Z1828⟩,⟨Z2736,Z6808,Z2736,Z2736⟩,⟨Z3506,(R Z7681 u64 64),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3799,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1208,(R Z5420 u96 96),Z1208,Z1208⟩,⟨(R Z2157 u44 44),(R (R Z5855 u112 112) u126 126),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u49 Z2895 49),Z7093,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u78 Z293 78),(R (R Z4306 u84 84) u126 126),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1395,(R (R Z5535 u96 96) u106 106),Z1395,Z1395⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6216,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3050,(R Z7490 u28 28),Z3050,Z3050⟩⟩,⟨⟨(R (R u15 (R Z747 u13 13) 15) u16 16),(R Z4540 u96 96),(R (R u15 (R Z747 u13 13) 15) u16 16),(R (R u15 (R Z747 u13 13) 15) u16 16)⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z5643 u112 112),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u49 Z2590 49),(R Z6568 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨(R (R (R Z3313 u96 96) u112 112) u126 126),(R Z7567 u28 28),(R (R (R Z3313 u96 96) u112 112) u126 126),(R (R (R Z3313 u96 96) u112 112) u126 126)⟩⟩,⟨⟨(R u93 Z1083 93),(R Z5326 u84 84),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1864,(R (R Z5741 u96 96) u126 126),Z1864,Z1864⟩,⟨Z2772,(R Z6834 u28 28),Z2772,Z2772⟩,⟨Z3575,(R (R Z7707 u28 28) u104 104),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3843,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1278,(R Z5452 u126 126),Z1278,Z1278⟩,⟨Z2235,Z5980,Z2235,Z2235⟩,⟨Z2965,Z7206,Z2965,Z2965⟩⟩,⟨⟨(R u72 Z385 72),Z4356,(R u72 Z385 72),(R u72 Z385 72)⟩,⟨(R (R Z1463 u76 76) u84 84),(R Z5557 u126 126),(R (R Z1463 u76 76) u84 84),(R (R Z1463 u76 76) u84 84)⟩,⟨(R u49 Z2505 49),(R Z6376 u44 44),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3088,Z7508,Z3088,Z3088⟩⟩,⟨⟨Z926,(R Z4584 u126 126),Z926,Z926⟩,⟨Z1734,Z5666,Z1734,Z1734⟩,⟨Z2645,(R Z6636 u44 44),Z2645,Z2645⟩,⟨Z3341,(R (R Z7611 u64 64) u104 104),Z3341,Z3341⟩⟩,⟨⟨Z1127,(R (R Z5350 u84 84) u126 126),Z1127,Z1127⟩,⟨Z1930,(R Z5759 u126 126),Z1930,Z1930⟩,⟨(R u103 Z2816 103),(R (R Z6868 u44 44) u64 64),(R u103 Z2816 103),(R u103 Z2816 103)⟩,⟨Z3635,(R (R Z7729 u28 28) u64 64),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3710,(R Z7770 u104 104),(R u1 Z18 1)⟩,⟨Z1158,(R Z5379 u84 84),Z1158,Z1158⟩,⟨(R Z1976 u104 104),(R Z5799 u106 106),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2846,Z6959,Z2846,Z2846⟩⟩,⟨⟨(R Z164 u8 8),Z3879,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1344,(R Z5488 u106 106),Z1344,Z1344⟩,⟨(R u109 Z2313 109),Z6068,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3009,(R Z7319 u64 64),Z3009,Z3009⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z4425 u96 96),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u93 Z1497 93),(R Z5598 u96 96),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2525 49),Z6456,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7532 u44 44),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z982,(R Z4687 u126 126),Z982,Z982⟩,⟨(R u103 Z1798 103),(R Z5698 u112 112),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R Z2678 u84 84),(R Z6730 u64 64),(R Z2678 u84 84),(R Z2678 u84 84)⟩,⟨Z3464,(R Z7661 u104 104),Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z35,Z3763,(R (R Z7817 u64 64) u104 104),Z35⟩,⟨Z1193,(R (R Z5406 u84 84) u126 126),Z1193,Z1193⟩,⟨(R (R Z2054 u8 8) u39 39),(R Z5839 u106 106),(R (R Z2054 u8 8) u39 39),(R (R Z2054 u8 8) u39 39)⟩,⟨Z2873,Z7054,Z2873,Z2873⟩⟩,⟨⟨(R u78 (R u72 Z275 72) 78),(R Z4276 u84 84),(R u78 (R u72 Z275 72) 78),(R u78 (R u72 Z275 72) 78)⟩,⟨Z1380,(R Z5516 u112 112),Z1380,Z1380⟩,⟨(R u45 Z2335 45),(R Z6144 u44 44),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3035,(R Z7355 u44 44),Z3035,Z3035⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),(R Z4514 u96 96),(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R u29 Z1557 29),Z5622,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2557 113),(R Z6516 u28 28),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3242,(R Z7550 u44 44),Z3242,Z3242⟩⟩,⟨⟨(R Z1010 u28 28),(R Z4716 u126 126),(R Z1010 u28 28),(R Z1010 u28 28)⟩,⟨Z1837,(R Z5721 u96 96),Z1837,Z1837⟩,⟨Z2748,(R Z6818 u28 28),Z2748,Z2748⟩,⟨Z3531,(R Z7688 u28 28),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3816,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1216,Z5430,Z1216,Z1216⟩,⟨(R Z2162 u44 44),(R Z5860 u126 126),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u113 Z2928 113),(R Z7110 u104 104),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z4314,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨Z1404,(R Z5539 u96 96),Z1404,Z1404⟩,⟨(R (R Z2459 u16 16) u64 64),Z6248,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R (R Z3074 u28 28) u64 64),(R Z7494 u44 44),(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4546 u96 96) u126 126),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),(R Z5648 u126 126),(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2604 113),Z6588,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3317,Z7572,Z3317,Z3317⟩⟩,⟨⟨Z1107,(R Z5330 u84 84),Z1107,Z1107⟩,⟨(R Z1869 u104 104),(R (R (R Z5745 u96 96) u112 112) u126 126),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R Z2781 u126 126),(R Z6840 u104 104),(R Z2781 u126 126),(R Z2781 u126 126)⟩,⟨Z3594,(R (R Z7712 u28 28) u44 44),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3852,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1292 93),(R Z5458 u96 96),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2239,Z5996,Z2239,Z2239⟩,⟨Z2972,(R Z7237 u64 64),Z2972,Z2972⟩⟩,⟨⟨(R u80 (R u72 Z393 72) 80),Z4366,(R u80 (R u72 Z393 72) 80),(R u80 (R u72 Z393 72) 80)⟩,⟨(R u29 Z1469 29),(R (R Z5570 u106 106) u126 126),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u113 Z2509 113),Z6392,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3092,(R Z7512 u28 28),Z3092,Z3092⟩⟩,⟨⟨(R Z930 u84 84),(R Z4601 u112 112),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1750,Z5671,Z1750,Z1750⟩,⟨Z2649,(R (R Z6652 u44 44) u64 64),Z2649,Z2649⟩,⟨Z3357,(R Z7622 u64 64),Z3357,Z3357⟩⟩,⟨⟨Z1134,(R Z5357 u84 84),Z1134,Z1134⟩,⟨Z1938,(R (R Z5772 u106 106) u126 126),Z1938,Z1938⟩,⟨Z2820,(R Z6877 u64 64),Z2820,Z2820⟩,⟨Z3644,(R Z7734 u44 44),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3719,Z7789,(R u65 Z22 65)⟩,⟨Z1170,(R Z5384 u84 84),Z1170,Z1170⟩,⟨(R (R u103 Z2025 103) u104 104),(R Z5805 u126 126),(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨Z2853,(R (R Z6984 u28 28) u104 104),Z2853,Z2853⟩⟩,⟨⟨(R u1 Z195 1),Z3883,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1348,Z5495,Z1348,Z1348⟩,⟨(R u109 Z2318 109),Z6084,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3020,(R Z7336 u44 44),Z3020,Z3020⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),(R Z4452 u112 112),(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,⟨(R u29 Z1502 29),(R (R Z5603 u96 96) u112 112),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2529 49),Z6472,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨(R Z3180 u64 64),Z7537,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R Z986 u84 84),(R Z4694 u112 112),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u103 Z1809 103),Z5704,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2682 49),Z6794,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3489,(R Z7667 u44 44),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3769,(R Z7825 u44 44),(R u1 Z39 1)⟩,⟨Z1198,(R (R (R Z5410 u84 84) u112 112) u126 126),Z1198,Z1198⟩,⟨(R u45 Z2084 45),(R (R Z5844 u106 106) u112 112),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2881,Z7085,Z2881,Z2881⟩⟩,⟨⟨(R u78 (R u72 Z284 72) 78),(R (R Z4288 u84 84) u106 106),(R u78 (R u72 Z284 72) 78),(R u78 (R u72 Z284 72) 78)⟩,⟨(R Z1385 u28 28),(R Z5525 u106 106),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u45 Z2383 45),Z6180,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3042,(R Z7378 u44 44),Z3042,Z3042⟩⟩,⟨⟨(R u80 (R u78 Z708 78) 80),(R Z4529 u96 96),(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨(R u29 (R u15 Z1567 15) 29),(R (R Z5633 u106 106) u112 112),(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u49 Z2576 49),Z6536,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3258,Z7554,Z3258,Z3258⟩⟩,⟨⟨Z1042,(R Z4731 u126 126),Z1042,Z1042⟩,⟨Z1847,(R (R (R Z5733 u96 96) u106 106) u112 112),Z1847,Z1847⟩,⟨Z2752,Z6823,Z2752,Z2752⟩,⟨Z3547,(R Z7692 u28 28),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3822,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u72 Z1230 72),Z5439,(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨(R Z2211 u44 44),(R Z5865 u112 112),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z2947,(R Z7148 u104 104),Z2947,Z2947⟩⟩,⟨⟨(R u103 (R u72 Z333 72) 103),Z4334,(R u103 (R u72 Z333 72) 103),(R u103 (R u72 Z333 72) 103)⟩,⟨Z1409,(R Z5544 u106 106),Z1409,Z1409⟩,⟨(R u49 Z2491 49),Z6284,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3079,(R Z7500 u64 64),Z3079,Z3079⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4552 u96 96),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5654 u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2614 113),(R (R Z6604 u44 44) u104 104),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3321,(R Z7578 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z1116,(R Z5337 u84 84),Z1116,Z1116⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R Z5750 u96 96) u126 126),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R Z2785 u126 126),(R Z6848 u104 104),(R Z2785 u126 126),(R Z2785 u126 126)⟩,⟨Z3615,(R Z7718 u28 28),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3857,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1307,(R Z5463 u96 96),Z1307,Z1307⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),Z6012,(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,⟨(R Z2994 u126 126),Z7284,(R Z2994 u126 126),(R Z2994 u126 126)⟩⟩,⟨⟨(R u1 Z408 1),Z4374,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1476 29),(R Z5575 u126 126),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u113 Z2513 113),(R Z6408 u28 28),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3096,(R Z7516 u28 28),Z3096,Z3096⟩⟩,⟨⟨Z934,Z4612,Z934,Z934⟩,⟨(R Z1760 u106 106),Z5676,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2653,Z6668,Z2653,Z2653⟩,⟨Z3375,(R Z7633 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z1138,(R (R Z5363 u84 84) u96 96),Z1138,Z1138⟩,⟨Z1943,(R Z5779 u112 112),Z1943,Z1943⟩,⟨(R u103 Z2827 103),(R Z6921 u28 28),(R u103 Z2827 103),(R u103 Z2827 103)⟩,⟨Z3651,(R Z7743 u104 104),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3737,(R Z7803 u104 104),(R u65 Z26 65)⟩,⟨Z1179,(R (R Z5388 u84 84) u126 126),Z1179,Z1179⟩,⟨(R u103 Z2029 103),(R (R Z5809 u112 112) u126 126),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R Z2862 u64 64),(R Z6994 u44 44),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R Z244 u77 77),(R Z3910 u84 84),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1354,(R Z5500 u112 112),Z1354,Z1354⟩,⟨(R u109 Z2323 109),(R Z6100 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3026,(R Z7343 u28 28),Z3026,Z3026⟩⟩,⟨⟨Z554,(R Z4472 u96 96),Z554,Z554⟩,⟨(R u29 Z1509 29),(R Z5607 u96 96),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2549 113),Z6484,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3211,(R Z7541 u104 104),Z3211,Z3211⟩⟩,⟨⟨Z993,(R Z4700 u112 112),Z993,Z993⟩,⟨Z1821,(R (R Z5710 u96 96) u106 106),Z1821,Z1821⟩,⟨(R u113 Z2719 113),Z6803,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3500,Z7674,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3793,Z7844,(R u1 Z43 1)⟩,⟨Z1202,(R (R Z5415 u84 84) u126 126),Z1202,Z1202⟩,⟨(R u109 Z2128 109),(R (R Z5850 u106 106) u126 126),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R Z2889 u104 104),Z7089,(R Z2889 u104 104),(R Z2889 u104 104)⟩⟩,⟨⟨(R u78 (R u72 Z288 72) 78),(R Z4297 u84 84),(R u78 (R u72 Z288 72) 78),(R u78 (R u72 Z288 72) 78)⟩,⟨Z1391,(R Z5530 u126 126),Z1391,Z1391⟩,⟨(R u45 (R u15 Z2395 15) 45),Z6200,(R u45 (R u15 Z2395 15) 45),(R u45 (R u15 Z2395 15) 45)⟩,⟨Z3046,(R Z7387 u64 64),Z3046,Z3046⟩⟩,⟨⟨(R u80 (R u78 Z712 78) 80),(R (R Z4534 u96 96) u112 112),(R u80 (R u78 Z712 78) 80),(R u80 (R u78 Z712 78) 80)⟩,⟨(R u93 Z1592 93),(R Z5637 u106 106),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2586 49),Z6552,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3263,(R Z7560 u64 64),Z3263,Z3263⟩⟩,⟨⟨(R u93 Z1070 93),(R Z5317 u84 84),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1854,(R (R Z5737 u96 96) u106 106),Z1854,Z1854⟩,⟨Z2757,(R Z6830 u28 28),Z2757,Z2757⟩,⟨Z3566,(R Z7702 u28 28),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3826,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R Z1249 u84 84) u96 96),Z5445,(R (R Z1249 u84 84) u96 96),(R (R Z1249 u84 84) u96 96)⟩,⟨Z2220,(R Z5871 u126 126),Z2220,Z2220⟩,⟨Z2959,(R Z7169 u64 64),Z2959,Z2959⟩⟩,⟨⟨(R u72 Z380 72),(R Z4350 u112 112),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1443,Z5550,Z1443,Z1443⟩,⟨(R u49 Z2495 49),(R Z6360 u28 28),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3084,(R Z7504 u104 104),Z3084,Z3084⟩⟩,⟨⟨Z896,Z4565,Z896,Z896⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5659 u96 96),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2626,(R Z6620 u104 104),Z2626,Z2626⟩,⟨Z3331,(R (R Z7587 u28 28) u64 64),Z3331,Z3331⟩⟩,⟨⟨Z1121,(R Z5343 u84 84),Z1121,Z1121⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5755,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2802,(R Z6857 u104 104),Z2802,Z2802⟩,⟨Z3619,(R Z7724 u28 28),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3866,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1328 u28 28),Z5469,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R (R (R Z2294 u76 76) u106 106) u112 112),(R Z6028 u64 64),(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R (R Z2294 u76 76) u106 106) u112 112)⟩,⟨(R (R Z2998 u106 106) u126 126),Z7308,(R (R Z2998 u106 106) u126 126),(R (R Z2998 u106 106) u126 126)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4380 u96 96),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1485 93),(R (R Z5579 u112 112) u126 126),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2517 113),(R Z6424 u44 44),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3101,Z7522,Z3101,Z3101⟩⟩,⟨⟨Z957,(R (R Z4655 u106 106) u112 112),Z957,Z957⟩,⟨Z1765,(R Z5687 u106 106),Z1765,Z1765⟩,⟨Z2662,Z6683,Z2662,Z2662⟩,⟨Z3390,(R Z7637 u28 28),Z3390,Z3390⟩⟩,⟨⟨Z1143,(R (R Z5370 u84 84) u96 96),Z1143,Z1143⟩,⟨Z1956,(R Z5784 u126 126),Z1956,Z1956⟩,⟨Z2831,Z6947,Z2831,Z2831⟩,⟨Z3677,(R Z7750 u44 44),Z3677,Z3677⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37031 ok37031)
