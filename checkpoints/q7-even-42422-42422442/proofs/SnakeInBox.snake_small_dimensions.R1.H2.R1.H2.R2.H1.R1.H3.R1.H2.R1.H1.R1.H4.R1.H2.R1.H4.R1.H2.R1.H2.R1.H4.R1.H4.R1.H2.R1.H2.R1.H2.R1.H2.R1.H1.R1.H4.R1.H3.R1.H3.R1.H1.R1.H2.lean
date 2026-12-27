import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1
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
private def s25280 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1008900885470511148) (lf 90117) (lf 90117)) (node (lf 59926672416805) (lf 8855401011470265925660) (lf 59926672416805) (lf 59926672416805)) (node (lf 130305886822541) (lf 1130511270958104632) (lf 130305886822541) (lf 130305886822541)) (node (lf 140204310421687) (lf 1108004266595762212) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 13490004101) (lf 109964249694280) (lf 13490004101) (lf 13490004101)) (node (lf 93091568025198314593222676) (lf 1080959575597416494) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14564376776) (lf 972858892499451912) (lf 14564376776) (lf 14564376776)) (node (lf 3244301) (lf 9076861034940148318264) (lf 3244301) (lf 3244301))) (node (node (lf 9731940489) (lf 7527046280379342618640) (lf 9731940489) (lf 9731940489)) (node (lf 1548467) (lf 9371864829330008408128) (lf 1548467) (lf 1548467)) (node (lf 7315693637) (lf 972867688861040652) (lf 7315693637) (lf 7315693637)) (lf 3359063)) (node (node (lf 6509797393) (lf 9371909838938003128336) (lf 6509797393) (lf 6509797393)) (node (lf 46734412161093) (lf 1130493675819008012) (lf 46734412161093) (lf 46734412161093)) (node (lf 1080994217999302828) (lf 1062930883168043028) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 810737552788455440))) (node (node (node (lf 1597587) (lf 1080959579020197934) (lf 1597587) (lf 1597587)) (node (lf 34637904994343) (lf 810742496564248620) (lf 34637904994343) (lf 34637904994343)) (node (lf 1974497) (lf 1130538759554515012) (lf 1974497) (lf 1974497)) (node (lf 1040507) (lf 9076680881059448520742) (lf 1040507) (lf 1040507))) (node (node (lf 95117487743115) (lf 1080976071694614604) (lf 95117487743115) (lf 95117487743115)) (node (lf 31339772698647) (lf 8265042163909842763828) (lf 31339772698647) (lf 31339772698647)) (node (lf 2056403) (lf 8707601867903835865096) (lf 2056403) (lf 2056403)) (node (lf 3375405) (lf 9076861041537218084932) (lf 3375405) (lf 3375405))) (node (node (lf 99516339626117) (lf 9371729694952907980816) (lf 99516339626117) (lf 99516339626117)) (node (lf 4094074909) (lf 1008916274136907848) (lf 4094074909) (lf 4094074909)) (node (lf 7449944167) (lf 8781713105571002810380) (lf 7449944167) (lf 7449944167)) (lf 3309923)) (node (node (lf 10773348927598900822020) (lf 8855211860285916020764) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 98531217821732469624815622) (lf 138003205963790) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 62129856913457) (lf 140751985082388) (lf 62129856913457) (lf 62129856913457)) (lf 1080953530431176720))) (node (node (node (lf 10000375941) (lf 98964368547892) (lf 10000375941) (lf 10000375941)) (node (lf 1071961176664260750) (lf 9371846803936382615596) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16309182611) (lf 1130533264412213352) (lf 16309182611) (lf 16309182611)) (node (lf 141304358953199) (lf 1062950674377408560) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 7527046286980976582788) (lf 1144031961552699459) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 7010591510958326464662) (lf 1144013269855338548) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14832738461) (lf 972885280778911752) (lf 14832738461) (lf 14832738461)) (node (lf 3424567) (lf 1153055658313941062) (lf 3424567) (lf 3424567))) (node (node (lf 1543675913) (lf 8264961079325340647440) (lf 1543675913) (lf 1543675913)) (node (lf 8523341879) (lf 1144026463994871884) (lf 8523341879) (lf 8523341879)) (node (lf 16577781927) (lf 118756785651726) (lf 16577781927) (lf 16577781927)) (lf 3482023)) (node (node (lf 12282355879) (lf 9371756723147742019612) (lf 12282355879) (lf 12282355879)) (node (lf 15638012103) (lf 1130537656955863062) (lf 15638012103) (lf 15638012103)) (node (lf 16443662515) (lf 1153022669743390742) (lf 16443662515) (lf 16443662515)) (lf 864780749122306076))) (node (node (node (lf 4764917767) (lf 105558753960000) (lf 4764917767) (lf 4764917767)) (node (lf 11216124835161333661712) (lf 7896026214343152943150) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 119311441748119) (lf 140754334695542) (lf 119311441748119) (lf 119311441748119)) (node (lf 3162371) (lf 1108015258624950320) (lf 3162371) (lf 3162371))) (node (node (lf 1171591) (lf 6641530507245635469328) (lf 1171591) (lf 1171591)) (node (lf 532537) (lf 8855401025763917086774) (lf 532537) (lf 532537)) (node (lf 1876131) (lf 1108004264716713992) (lf 1876131) (lf 1876131)) (node (lf 3293511) (lf 140753998905462) (lf 3293511) (lf 3293511))) (node (node (lf 121506572181645) (lf 900799098633388048) (lf 121506572181645) (lf 121506572181645)) (node (lf 141300197728441) (lf 1130493675550572552) (lf 141300197728441) (lf 141300197728441)) (node (lf 16040943787) (lf 1108004265119367182) (lf 16040943787) (lf 16040943787)) (lf 3539325)) (node (node (lf 127555698213028) (lf 900805693018800156) (lf 127555698213028) (lf 127555698213028)) (node (lf 1679563) (lf 1130512369261789222) (lf 1679563) (lf 1679563)) (node (lf 134706416615604) (lf 1062939679261065252) (lf 134706416615604) (lf 134706416615604)) (lf 1080949679992627228)))) (node (node (node (node (lf 1138821) (lf 1080971124496269356) (lf 1138821) (lf 1138821)) (node (lf 90673421238059478307651596) (lf 1008892086760243228) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1958087) (lf 1130534360702631992) (lf 1958087) (lf 1958087)) (node (lf 1144050111280234678) (lf 1153052357497307172) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 9597722763) (lf 1080973874818842696) (lf 9597722763) (lf 9597722763)) (node (lf 101716973625493) (lf 1080959576402952238) (lf 101716973625493) (lf 101716973625493)) (node (lf 761939) (lf 1153002877594271752) (lf 761939) (lf 761939)) (node (lf 3424537) (lf 1153056756886061112) (lf 3424537) (lf 3424537))) (node (node (lf 12013707411) (lf 8855211853688846254096) (lf 12013707411) (lf 12013707411)) (node (lf 1564843) (lf 105561438453824) (lf 1564843) (lf 1564843)) (node (lf 6778560549) (lf 8707610877302113878028) (lf 6778560549) (lf 6778560549)) (lf 3490135)) (node (node (lf 6510092305) (lf 1080943083728535568) (lf 6510092305) (lf 6510092305)) (node (lf 97926681079912863791333380) (lf 1130512367516958732) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 132507192090799) (lf 8707691946493453205524) (lf 132507192090799) (lf 132507192090799)) (lf 864770297789153296))) (node (node (node (lf 1409359877) (lf 864790095440904244) (lf 1409359877) (lf 1409359877)) (node (lf 25841409253391) (lf 7379517379178834346028) (lf 25841409253391) (lf 25841409253391)) (node (lf 16175079629) (lf 1130531063107223622) (lf 16175079629) (lf 16175079629)) (node (lf 2056427) (lf 1044953871946678310) (lf 2056427) (lf 2056427))) (node (node (lf 95117487743109) (lf 117653516222531) (lf 95117487743109) (lf 95117487743109)) (node (lf 65424633159703) (lf 918833288352202804) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510321749) (lf 7231871349203642138632) (lf 6510321749) (lf 6510321749)) (node (lf 3522861) (lf 1153055658179723332) (lf 3522861) (lf 3522861))) (node (node (lf 98966046916740) (lf 7527082309176361648144) (lf 98966046916740) (lf 98966046916740)) (node (lf 8389107741) (lf 963880279742267464) (lf 8389107741) (lf 8389107741)) (node (lf 7449927719) (lf 1153052355886694412) (lf 7449927719) (lf 7449927719)) (lf 3309929)) (node (node (lf 15369412773) (lf 7379481341585722294300) (lf 15369412773) (lf 15369412773)) (node (lf 1646665) (lf 140754333843470) (lf 1646665) (lf 1646665)) (node (lf 1657386792527921200) (lf 9076861015148939018260) (lf 1657386792527921200) (lf 1657386792527921200)) (lf 79173159247888))) (node (node (node (lf 13221666949) (lf 100061195821110) (lf 13221666949) (lf 13221666949)) (node (lf 62125695688749) (lf 9371864818334892130348) (lf 62125695688749) (lf 62125695688749)) (node (lf 12544200348022960848916) (lf 140754334580840) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 1153061709118554302) (lf 1062957271447273520) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 1215997189231337482) (lf 123156242071648) (lf 1215997189231337482) (lf 1215997189231337482)) (node (lf 9076653869361651826838) (lf 8265006136212335362102) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1843297) (lf 9076680864566774104072) (lf 1843297) (lf 1843297)) (node (lf 3391803) (lf 1099005866923688040) (lf 3391803) (lf 3391803))) (node (node (lf 3825393673) (lf 7379562399781945344016) (lf 3825393673) (lf 3825393673)) (node (lf 1581247) (lf 1144037459110920276) (lf 1581247) (lf 1581247)) (node (lf 7584161893) (lf 972885281181564942) (lf 7584161893) (lf 7584161893)) (lf 3424633)) (node (node (lf 8486322024707295297670) (lf 819740899725983772) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 128106595147913) (lf 1130511269615927332) (lf 128106595147913) (lf 128106595147913)) (node (lf 9224480056519836713138) (lf 1153029266813255702) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 900827138327379996))) (node (node (node (lf 11208302727) (lf 1008913531800387648) (lf 11208302727) (lf 11208302727)) (node (lf 12282405043) (lf 7379562416274619760686) (lf 12282405043) (lf 12282405043)) (node (lf 135804116164807) (lf 6124958618387998687240) (lf 135804116164807) (lf 135804116164807)) (node (lf 3449251) (lf 140753998102576) (lf 3449251) (lf 3449251))) (node (node (lf 1140973581) (lf 7526974222785304559632) (lf 1140973581) (lf 1140973581)) (node (lf 12953526453) (lf 9371954895824997842998) (lf 12953526453) (lf 12953526453)) (node (lf 1892515) (lf 9076861008551869251592) (lf 1892515) (lf 1892515)) (node (lf 3457353) (lf 1153056760107286632) (lf 3457353) (lf 3457353))) (node (node (lf 120958896808076) (lf 8265060158517142978576) (lf 120958896808076) (lf 120958896808076)) (node (lf 140750441922748) (lf 882780298318929928) (lf 140750441922748) (lf 140750441922748)) (node (lf 62129722662989) (lf 1153052356020912142) (lf 62129722662989) (lf 62129722662989)) (lf 3441023)) (node (node (lf 127555698196616) (lf 9371846795140289593372) (lf 127555698196616) (lf 127555698196616)) (node (lf 59928551710789) (lf 1130534359494672422) (lf 59928551710789) (lf 59928551710789)) (node (lf 16443539636) (lf 8707691955289546227748) (lf 16443539636) (lf 16443539636)) (lf 107212853706780)))) (node (node (node (node (lf 1138823) (lf 864786796906020910) (lf 1138823) (lf 1138823)) (node (lf 846771849111306380) (lf 1144000075715805212) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 130855441318030) (lf 891820483057057819) (lf 130855441318030) (lf 130855441318030)) (node (lf 7986913385) (lf 1062940778772693030) (lf 7986913385) (lf 7986913385))) (node (node (lf 24740957921293) (lf 1144024264971190339) (lf 24740957921293) (lf 24740957921293)) (node (lf 134702322458773) (lf 8855256909476329340980) (lf 134702322458773) (lf 134702322458773)) (node (lf 778267) (lf 972859992011096072) (lf 778267) (lf 778267)) (node (lf 3227941) (lf 1044953873959944260) (lf 3227941) (lf 3227941))) (node (node (lf 14161436819) (lf 6715398548333900709904) (lf 14161436819) (lf 14161436819)) (node (lf 2056363) (lf 963875881695756352) (lf 2056363) (lf 2056363)) (node (lf 15638241445) (lf 1098955282677366796) (lf 15638241445) (lf 15638241445)) (lf 3318163)) (node (node (lf 1351843) (lf 6641602571436743295004) (lf 1351843) (lf 1351843)) (node (lf 918844288368394372) (lf 1130533258238197772) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 16175194287) (lf 9002893894868871446548) (lf 16175194287) (lf 16175194287)) (lf 918841536031588368))) (node (node (node (lf 4630618117) (lf 98961684193332) (lf 4630618117) (lf 4630618117)) (node (lf 91276186993368266130636814) (lf 7527136367765052981292) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 15101141137) (lf 1130538759688732742) (lf 15101141137) (lf 15101141137)) (node (lf 14020088513050138345532) (lf 1108004266729979942) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 95118293049477) (lf 10939760724) (lf 95118293049477) (lf 95118293049477)) (node (lf 93696104703966975552176150) (lf 98964368687156) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 6241820749) (lf 1153012773199069192) (lf 6241820749) (lf 6241820749)) (node (lf 3211569) (lf 1071975471858434118) (lf 3211569) (lf 3211569))) (node (node (lf 12282159251) (lf 8855247882485865283600) (lf 12282159251) (lf 12282159251)) (node (lf 12685058221) (lf 9371954905720602493000) (lf 12685058221) (lf 12685058221)) (node (lf 16040927463) (lf 738668407435853838) (lf 16040927463) (lf 16040927463)) (lf 3162479)) (node (node (lf 8412526040113556504708) (lf 6715425576528734748700) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729259970569) (lf 138003206012948) (lf 57729259970569) (lf 57729259970569)) (node (lf 16175194345) (lf 1153056754470141972) (lf 16175194345) (lf 16175194345)) (lf 1144021517400522768))) (node (node (node (lf 1006706695) (lf 1080963977066709046) (lf 1006706695) (lf 1006706695)) (node (lf 35737416605713) (lf 1008900882853265452) (lf 35737416605713) (lf 35737416605713)) (node (lf 12618104422856248672326) (lf 1108015258624950299) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 141304358772929) (lf 127557845188656) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 9731956871) (lf 1144037463741677664) (lf 9731956871) (lf 9731956871)) (node (lf 3825655861) (lf 8265042165009354391606) (lf 3825655861) (lf 3825655861)) (node (lf 17248821469) (lf 8781541966586139164680) (lf 17248821469) (lf 17248821469)) (node (lf 3522881) (lf 1099008065946943596) (lf 3522881) (lf 3522881))) (node (node (lf 466953) (lf 8265006115321614434320) (lf 466953) (lf 466953)) (node (lf 17114325175) (lf 1008923972597448790) (lf 17114325175) (lf 17114325175)) (node (lf 15638257865) (lf 1153029266276384782) (lf 15638257865) (lf 15638257865)) (lf 3187075)) (node (node (lf 12416508041) (lf 7527136358968959959068) (lf 12416508041) (lf 12416508041)) (node (lf 128107668906181) (lf 1130533259848810532) (lf 128107668906181) (lf 128107668906181)) (node (lf 7852679221) (lf 9076861016248450646038) (lf 7852679221) (lf 7852679221)) (lf 89620667334684))) (node (node (node (lf 11208417415) (lf 105564056027200) (lf 11208417415) (lf 11208417415)) (node (lf 8929043885775664726162) (lf 8265006131814288850990) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1108004270019068102) (lf 8707502788712033533960) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3383707) (lf 1153030368606601272) (lf 3383707) (lf 3383707))) (node (node (lf 3288473615) (lf 8855139796094808195088) (lf 3288473615) (lf 3288473615)) (node (lf 499755) (lf 8855337980866691924032) (lf 499755) (lf 499755)) (node (lf 1990851) (lf 1153055654153191432) (lf 1990851) (lf 1990851)) (node (lf 3457357) (lf 1153055660864077932) (lf 3457357) (lf 3457357))) (node (node (lf 1228942) (lf 963849490866536464) (lf 1228942) (lf 1228942)) (node (lf 581699) (lf 118756382826504) (lf 581699) (lf 581699)) (node (lf 68726792233005) (lf 1153003977911222292) (lf 68726792233005) (lf 68726792233005)) (lf 702640709056036880)) (node (node (lf 11745468587) (lf 8855355975473992138780) (lf 11745468587) (lf 11745468587)) (node (lf 12249124504285601153036) (lf 138001057775664) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 7986896951) (lf 1153029267752779812) (lf 7986896951) (lf 7986896951)) (lf 783720897659125804)))) (node (node (node (node (lf 1204363) (lf 95663149309998) (lf 1204363) (lf 1204363)) (node (lf 8707709974640019669132) (lf 8855220876281263800364) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1679505) (lf 1130531062973005892) (lf 1679505) (lf 1679505)) (node (lf 206716105818168) (lf 7305793449980110340134) (lf 206716105818168) (lf 206716105818168))) (node (node (lf 80999653353768227677749252) (lf 963882476215304259) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 9002839869819446395028) (lf 8855301945472603127860) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1810643) (lf 738665108900970504) (lf 1810643) (lf 1810643)) (node (lf 3211559) (lf 1108004268743245892) (lf 3211559) (lf 3211559))) (node (node (lf 5704491029) (lf 7895990169053459496976) (lf 5704491029) (lf 5704491029)) (node (lf 4362575917) (lf 9371954901322555981888) (lf 4362575917) (lf 4362575917)) (node (lf 16443547845) (lf 972886380558991372) (lf 16443547845) (lf 16443547845)) (lf 3490145)) (node (node (lf 1351717) (lf 7527046286976412385308) (lf 1351717) (lf 1351717)) (node (lf 1630279) (lf 1130494775464869902) (lf 1630279) (lf 1630279)) (node (lf 9372026984762366017710) (lf 1044953870738718740) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 963877532305375248))) (node (node (node (lf 9463472261) (lf 1008905279020490804) (lf 9463472261) (lf 9463472261)) (node (lf 131403384938639) (lf 9371810775139363586092) (lf 131403384938639) (lf 131403384938639)) (node (lf 1728595) (lf 138004682965102) (lf 1728595) (lf 1728595)) (node (lf 14093884496544902529086) (lf 1153051258119880742) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 7526974222789667537028) (lf 1008923977362178134) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 135802102669479) (lf 1008905280899776564) (lf 135802102669479) (lf 135802102669479)) (node (lf 6241755165) (lf 972878683709046792) (lf 6241755165) (lf 6241755165)) (node (lf 3424565) (lf 1153049061244076102) (lf 3424565) (lf 3424565))) (node (node (lf 14429905047) (lf 7379517363785671557136) (lf 14429905047) (lf 14429905047)) (node (lf 4362592311) (lf 9371909871923351961676) (lf 4362592311) (lf 4362592311)) (node (lf 16577847527) (lf 7231871352502177021966) (lf 16577847527) (lf 16577847527)) (lf 3375473)) (node (node (lf 10847144912193109418018) (lf 810733700471226396) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 13490512069) (lf 137998776008726) (lf 13490512069) (lf 13490512069)) (node (lf 17248952557) (lf 1153012774138593302) (lf 17248952557) (lf 17248952557)) (lf 783715955829489692))) (node (node (node (lf 1543626759) (lf 900827140743299136) (lf 1543626759) (lf 1543626759)) (node (lf 11215908654132681342992) (lf 8264952088618760306734) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 12618104422856248573974) (lf 1130538762373087342) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 141304291655872) (lf 135254426697776) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 11745222795) (lf 139646433460291) (lf 11745222795) (lf 11745222795)) (node (lf 466999) (lf 918834387863830582) (lf 466999) (lf 466999)) (node (lf 1892581) (lf 1044953869933412360) (lf 1892581) (lf 1892581)) (node (lf 3293509) (lf 1108016364713328750) (lf 3293509) (lf 3293509))) (node (node (lf 221195) (lf 7527172381168909221904) (lf 221195) (lf 221195)) (node (lf 1581121) (lf 1144037459111149664) (lf 1581121) (lf 1581121)) (node (lf 1080992019110461640) (lf 1044953870336065550) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3416479)) (node (node (lf 15637880997) (lf 8855301932278463594524) (lf 15637880997) (lf 15637880997)) (node (lf 15638012041) (lf 140754334023716) (lf 15638012041) (lf 15638012041)) (node (lf 7852564533) (lf 7231871364596804927524) (lf 7852564533) (lf 7852564533)) (lf 1008895937198424092))) (node (node (node (lf 4899086345) (lf 1144019869408149568) (lf 4899086345) (lf 4899086345)) (node (lf 64325255864357) (lf 900815591307804718) (lf 64325255864357) (lf 64325255864357)) (node (lf 1108003719927611542) (lf 6051198663690790535176) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3293449) (lf 1098997068683182136) (lf 3293449) (lf 3293449))) (node (node (lf 3288473609) (lf 6641602564839673528336) (lf 3288473609) (lf 3288473609)) (node (lf 516123) (lf 7896125303430559924288) (lf 516123) (lf 516123)) (node (lf 7315726437) (lf 8707529812508821061644) (lf 7315726437) (lf 7315726437)) (lf 3391829)) (node (node (lf 237585) (lf 1143993478645710864) (lf 237585) (lf 237585)) (node (lf 1630403) (lf 1130534357481406472) (lf 1630403) (lf 1630403)) (node (lf 1080994218402152652) (lf 9002749779680795328532) (lf 1080994218402152652) (lf 1080994218402152652)) (lf 774708755769425936)) (node (node (lf 8633859947400709554314) (lf 1080949679992766492) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 13758931085) (lf 138004279394352) (lf 13758931085) (lf 13758931085)) (node (lf 7986667575) (lf 1044953871812460580) (lf 7986667575) (lf 7986667575)) (lf 864785690951942188))))) (node (node (node (node (node (lf 90119) (lf 1008900880973979692) (lf 90119) (lf 90119)) (node (lf 59926672416781) (lf 963856090486456348) (lf 59926672416781) (lf 59926672416781)) (node (lf 1663175) (lf 1130512370469748792) (lf 1663175) (lf 1663175)) (node (lf 140204310192311) (lf 140751985213476) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 13490069641) (lf 963880284506996808) (lf 13490069641) (lf 13490069641)) (node (lf 101716973740181) (lf 8855446057362144362542) (lf 101716973740181) (lf 101716973740181)) (node (lf 123159866687688) (lf 8707529810309797806088) (lf 123159866687688) (lf 123159866687688)) (node (lf 3162383) (lf 1153051259327840312) (lf 3162383) (lf 3162383))) (node (node (lf 79724123619464) (lf 774698306382430224) (lf 79724123619464) (lf 79724123619464)) (node (lf 1548459) (lf 963875879145603136) (lf 1548459) (lf 1548459)) (node (lf 7315693605) (lf 9002749775282748817420) (lf 7315693605) (lf 7315693605)) (lf 3408215)) (node (node (lf 532497) (lf 8855446040869469945872) (lf 532497) (lf 532497)) (node (lf 42336097181701) (lf 1130494775330652172) (lf 42336097181701) (lf 42336097181701)) (node (lf 1957999) (lf 1098959680723877908) (lf 1957999) (lf 1957999)) (lf 810727102260609040))) (node (node (node (lf 7158066364012550996100) (lf 1080959575597277230) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26941189316623) (lf 8264952087519248678956) (lf 26941189316623) (lf 26941189316623)) (node (lf 1843345) (lf 140754334285892) (lf 1843345) (lf 1843345)) (node (lf 1007723) (lf 1153029267886997542) (lf 1007723) (lf 1007723))) (node (node (lf 95118293049483) (lf 112161125793868) (lf 95118293049483) (lf 95118293049483)) (node (lf 65424767508519) (lf 900818889842688052) (lf 65424767508519) (lf 65424767508519)) (node (lf 2056395) (lf 8781388844198808289288) (lf 2056395) (lf 2056395)) (node (lf 3391789) (lf 1153051260133146692) (lf 3391789) (lf 3391789))) (node (node (lf 810733704834072708) (lf 6715425569931664982032) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 8389107765) (lf 109959484964936) (lf 8389107765) (lf 8389107765)) (node (lf 7047274567) (lf 9003074034455920082956) (lf 7047274567) (lf 7047274567)) (lf 3342691)) (node (node (lf 12148121765) (lf 774704906136551452) (lf 12148121765) (lf 12148121765)) (node (lf 12027736550504384708614) (lf 1130531059349127182) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 62129722695729) (lf 9003056024455457079316) (lf 62129722695729) (lf 62129722695729)) (lf 1080943082922860560))) (node (node (node (lf 11074117765) (lf 864791194952532022) (lf 11074117765) (lf 11074117765)) (node (lf 1071961176664227982) (lf 8265060173910305767468) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1089988771729391762) (lf 1130534363923857512) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 141304358953151) (lf 1098979471933243440) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 1171471) (lf 1080987066810892384) (lf 1171471) (lf 1171471)) (node (lf 9076653869361651925158) (lf 7379562420672666271798) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510338135) (lf 8707745983091911983112) (lf 6510338135) (lf 6510338135)) (node (lf 3506487) (lf 1153056757825585222) (lf 3506487) (lf 3506487))) (node (node (lf 3825393685) (lf 8855256889685120040976) (lf 3825393685) (lf 3825393685)) (node (lf 8523341871) (lf 1008923970718318676) (lf 8523341871) (lf 8523341871)) (node (lf 15503777959) (lf 140747018207246) (lf 15503777959) (lf 15503777959)) (lf 3252619)) (node (node (lf 11745419399) (lf 7084369465202851627036) (lf 11745419399) (lf 11745419399)) (node (lf 13490512009) (lf 1130538756467507222) (lf 13490512009) (lf 13490512009)) (node (lf 16577880275) (lf 972885281718435862) (lf 16577880275) (lf 16577880275)) (lf 864776894858919964))) (node (node (node (lf 4765048839) (lf 963875879145463872) (lf 4765048839) (lf 4765048839)) (node (lf 1466419) (lf 8264961095818015064110) (lf 1466419) (lf 1466419)) (node (lf 135804250415303) (lf 8707493781512778776584) (lf 135804250415303) (lf 135804250415303)) (node (lf 3187075) (lf 140753326932016) (lf 3187075) (lf 3187075))) (node (node (lf 1433743) (lf 6715317483540607893520) (lf 1433743) (lf 1433743)) (node (lf 106115288719541) (lf 9371909859828724056118) (lf 106115288719541) (lf 106115288719541)) (node (lf 1925351) (lf 140751984984072) (lf 1925351) (lf 1925351)) (node (lf 3342663) (lf 9076861061328427384936) (lf 3342663) (lf 3342663))) (node (node (lf 103364630315148) (lf 9371846788543219826704) (lf 103364630315148) (lf 103364630315148)) (node (lf 106115624304824) (lf 1130494775062216712) (lf 106115624304824) (lf 106115624304824)) (node (lf 1941613) (lf 140751985033230) (lf 1941613) (lf 1941613)) (lf 3359103)) (node (node (lf 127554490237064) (lf 7896107269240841109532) (lf 127554490237064) (lf 127554490237064)) (node (lf 1663115) (lf 138003206160422) (lf 1663115) (lf 1663115)) (node (lf 16443654324) (lf 1098968476816900132) (lf 16443654324) (lf 16443654324)) (lf 1080971123422527516)))) (node (node (node (node (lf 1204357) (lf 94568939749420) (lf 1204357) (lf 1204357)) (node (lf 95119232770189) (lf 9371954881531346681884) (lf 95119232770189) (lf 95119232770189)) (node (lf 1630351) (lf 1130537659237564472) (lf 1630351) (lf 1630351)) (node (lf 1112522164304265398) (lf 1153055656032239652) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 11476787339) (lf 109959484866627) (lf 11476787339) (lf 11476787339)) (node (lf 134702591025317) (lf 9372026949020989390894) (lf 134702591025317) (lf 134702591025317)) (node (lf 761883) (lf 6124994647185017716744) (lf 761883) (lf 761883)) (node (lf 3490077) (lf 972886384317087812) (lf 3490077) (lf 3490077))) (node (node (lf 14161191059) (lf 774698309066784784) (lf 14161191059) (lf 14161191059)) (node (lf 2056383) (lf 1144019866924777536) (lf 2056383) (lf 2056383)) (node (lf 15906709733) (lf 1153012773467504652) (lf 15906709733) (lf 15906709733)) (lf 3359067)) (node (node (lf 303139) (lf 9372026932528314974224) (lf 303139) (lf 303139)) (node (lf 97926681115941660810297348) (lf 138003205947404) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 132507192058031) (lf 9002839851673342902292) (lf 132507192058031) (lf 132507192058031)) (lf 878307490117713936))) (node (node (node (lf 2483101701) (lf 864790088998453300) (lf 2483101701) (lf 2483101701)) (node (lf 61026049810471) (lf 7896026213243641315372) (lf 61026049810471) (lf 61026049810471)) (node (lf 15101173905) (lf 1130533262130511942) (lf 15101173905) (lf 15101173905)) (node (lf 14020088513050675347548) (lf 1062968270456193062) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 95118293082253) (lf 123151745450051) (lf 95118293082253) (lf 95118293082253)) (node (lf 93694038668630720082395158) (lf 9371864822732938641460) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 6510321741) (lf 7305658325498614562824) (lf 6510321741) (lf 6510321741)) (node (lf 3359023) (lf 1153056757691367492) (lf 3359023) (lf 3359023))) (node (node (lf 98966516703364) (lf 810727103401459728) (lf 98966516703364) (lf 98966516703364)) (node (lf 12953559221) (lf 9371909869724328706120) (lf 12953559221) (lf 12953559221)) (node (lf 7986798663) (lf 6124994650483552600078) (lf 7986798663) (lf 7986798663)) (lf 3342697)) (node (node (lf 15369281669) (lf 7895990175650529263644) (lf 15369281669) (lf 15369281669)) (node (lf 57729259987013) (lf 1130494775867523092) (lf 57729259987013) (lf 57729259987013)) (node (lf 141303419363565) (lf 1153051256911921172) (lf 141303419363565) (lf 141303419363565)) (lf 107212048400400))) (node (node (node (lf 13221798021) (lf 963877534855512118) (lf 13221798021) (lf 13221798021)) (node (lf 35737416622097) (lf 1080958476085788716) (lf 35737416622097) (lf 35737416622097)) (node (lf 12544308438262509879316) (lf 1130534364192292972) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1148555360443678910) (lf 140750642249776) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 1215997189231337478) (lf 123153624596547) (lf 1215997189231337478) (lf 1215997189231337478)) (node (lf 9076653868811560468630) (lf 8855301946572114755638) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 193520556818524) (lf 1153029265873731592) (lf 193520556818524) (lf 193520556818524)) (node (lf 3350935) (lf 1108013066178445416) (lf 3350935) (lf 3350935))) (node (node (lf 172041) (lf 7527136352371890192400) (lf 172041) (lf 172041)) (node (lf 17114341567) (lf 131949717749844) (lf 17114341567) (lf 17114341567)) (node (lf 7584161865) (lf 8707745986390446866446) (lf 7584161865) (lf 7584161865)) (lf 3449251)) (node (node (lf 12416508069) (lf 8264961085922410414108) (lf 12416508069) (lf 12416508069)) (node (lf 14564270277) (lf 1130512369127571492) (lf 14564270277) (lf 14564270277)) (node (lf 2007157) (lf 1153030366324899862) (lf 2007157) (lf 2007157)) (lf 918823944650850332))) (node (node (node (lf 13355786375) (lf 1080969474624847936) (lf 13355786375) (lf 13355786375)) (node (lf 12148170899) (lf 7527136368864564609070) (lf 12148170899) (lf 12148170899)) (node (lf 118211661586583) (lf 7231763262812585050120) (lf 118211661586583) (lf 118211661586583)) (node (lf 3482023) (lf 972885284000137272) (lf 3482023) (lf 3482023))) (node (node (lf 26939175854093) (lf 702640712344371216) (lf 26939175854093) (lf 26939175854093)) (node (lf 105565532897460) (lf 1080963974449463350) (lf 105565532897460) (lf 105565532897460)) (node (lf 1990891) (lf 1153051256106614792) (lf 1990891) (lf 1990891)) (node (lf 3375437) (lf 9076870070726705397868) (lf 3375437) (lf 3375437))) (node (node (lf 990895282651824268) (lf 8855355968876922372112) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 140750441922744) (lf 1130511267736879112) (lf 140750441922744) (lf 140750441922744)) (node (lf 68727060930637) (lf 1153056754067488782) (lf 68727060930637) (lf 68727060930637)) (lf 3473791)) (node (node (lf 1400875) (lf 918820091528314908) (lf 1400875) (lf 1400875)) (node (lf 59928551661581) (lf 1130537658029604902) (lf 59928551661581) (lf 59928551661581)) (node (lf 2023543) (lf 1153022670682914852) (lf 2023543) (lf 2023543)) (lf 1144003926019784732)))) (node (node (node (node (lf 1204359) (lf 864786790463569966) (lf 1204359) (lf 1204359)) (node (lf 1062952877763674276) (lf 7084333445201925619756) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1679561) (lf 1130512371275055172) (lf 1679561) (lf 1679561)) (node (lf 7986913337) (lf 140748628820006) (lf 7986913337) (lf 7986913337))) (node (node (lf 42333143965709) (lf 1144024269602144328) (lf 42333143965709) (lf 42333143965709)) (node (lf 6936804533563976614036) (lf 7527136372163099492404) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 680011) (lf 8707538817509052563464) (lf 680011) (lf 680011)) (node (lf 3309861) (lf 1062968272469459012) (lf 3309861) (lf 3309861))) (node (node (lf 945853788350218387) (lf 7084333429808762830864) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 1126004373065187498) (lf 9371909865326282195008) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 16443613413) (lf 140746883989516) (lf 16443613413) (lf 16443613413)) (lf 3375457)) (node (node (lf 1368227) (lf 6715389547731715719196) (lf 1368227) (lf 1368227)) (node (lf 8412634141899923931268) (lf 1130534357749841932) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 17114718443) (lf 1153029266679037972) (lf 17114718443) (lf 17114718443)) (lf 79170474893328))) (node (node (node (lf 2483200005) (lf 107214463991860) (lf 2483200005) (lf 2483200005)) (node (lf 91277957943850287122169894) (lf 7896071249239915102252) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 16174882961) (lf 140754334302278) (lf 16174882961) (lf 16174882961)) (node (lf 114852565098911132447113276) (lf 140751985229862) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 112710479093893) (lf 8322187331) (lf 112710479093893) (lf 112710479093893)) (node (lf 93696104730989123407757334) (lf 8265105214304626065460) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8389369941) (lf 118756382998536) (lf 8389369941) (lf 8389369941)) (node (lf 3244337) (lf 1098997069622706246) (lf 3244337) (lf 3244337))) (node (node (lf 14429642899) (lf 810727106085814288) (lf 14429642899) (lf 14429642899)) (node (lf 12685058205) (lf 1144024264971616328) (lf 12685058205) (lf 12685058205)) (node (lf 16577798375) (lf 7231862345302922264590) (lf 16577798375) (lf 16577798375)) (lf 3211631)) (node (node (lf 1368103) (lf 7084360458003596869660) (lf 1368103) (lf 1368103)) (node (lf 1477237857281687620) (lf 1130531059751780372) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 17248952559) (lf 738672805482364950) (lf 17248952559) (lf 17248952559)) (lf 774708756574732316))) (node (node (node (lf 1543577607) (lf 100063880175670) (lf 1543577607) (lf 1543577607)) (node (lf 62126769446957) (lf 9371954890327439704108) (lf 62126769446957) (lf 62126769446957)) (node (lf 12617996332616565440534) (lf 1108015258960576620) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 141303419248833) (lf 129756868476976) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 11745239183) (lf 131952335093872) (lf 11745239183) (lf 11745239183)) (node (lf 3825655861) (lf 8855337975369133785142) (lf 3825655861) (lf 3825655861)) (node (lf 17248821465) (lf 9002902895471056437256) (lf 17248821465) (lf 17248821465)) (node (lf 3547567) (lf 1108015265201700972) (lf 3547567) (lf 3547567))) (node (node (lf 1261038683465875464) (lf 8855301925681393827856) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 1564847) (lf 9371954913417183887446) (lf 1564847) (lf 1564847)) (node (lf 16175145189) (lf 972886380693209102) (lf 16175145189) (lf 16175145189)) (lf 3219847)) (node (node (lf 15637880999) (lf 864776895999770652) (lf 15637880999) (lf 15637880999)) (node (lf 119310502109321) (lf 1130534359360454692) (lf 119310502109321) (lf 119310502109321)) (node (lf 68727329415253) (lf 1153052356557783062) (lf 68727329415253) (lf 68727329415253)) (lf 85767544659996))) (node (node (node (lf 13355901063) (lf 105561438314560) (lf 13355901063) (lf 13355901063)) (node (lf 1482805) (lf 8855301942174068244526) (lf 1482805) (lf 1482805)) (node (lf 972895731106496662) (lf 8781289765007005958152) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3178761) (lf 1044953873154637880) (lf 3178761) (lf 3178761))) (node (node (lf 1140957193) (lf 702640715028725776) (lf 1140957193) (lf 1140957193)) (node (lf 499739) (lf 900825486912454720) (lf 499739) (lf 499739)) (node (lf 1990819) (lf 1153056753664835592) (lf 1990819) (lf 1990819)) (node (lf 3490125) (lf 1153056760375722092) (lf 3490125) (lf 3490125))) (node (node (lf 1556630) (lf 1008885487811330064) (lf 1556630) (lf 1556630)) (node (lf 614467) (lf 138003205914632) (lf 614467) (lf 614467)) (node (lf 110016382146554406048989228) (lf 738671705970737172) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 734172510832263184)) (node (node (lf 11611234443) (lf 918820094212669468) (lf 11611234443) (lf 11611234443)) (node (lf 100344827939107644646129676) (lf 138001863180336) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 8523800663) (lf 972886382169604132) (lf 8523800663) (lf 8523800663)) (lf 810742501865848876)))) (node (node (node (node (lf 1335435) (lf 1008901984982138926) (lf 1335435) (lf 1335435)) (node (lf 1062952877763625100) (lf 9371729710346070769708) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1843401) (lf 1130533261996294212) (lf 1843401) (lf 1843401)) (node (lf 206716105719864) (lf 972885282792177702) (lf 206716105719864) (lf 206716105719864))) (node (node (lf 81000833945388945089052676) (lf 1008918477656555596) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 9002857884217955877012) (lf 864790092823658548) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1810635) (lf 7231862342004387381256) (lf 1810635) (lf 1810635)) (node (lf 3227943) (lf 140751985475652) (lf 3227943) (lf 3227943))) (node (node (lf 3556941829) (lf 8264925050528321617936) (lf 3556941829) (lf 3556941829)) (node (lf 4362575901) (lf 9372026958916594040896) (lf 4362575901) (lf 4362575901)) (node (lf 16443547813) (lf 1044953870201847820) (lf 16443547813) (lf 16443547813)) (lf 3514795)) (node (node (lf 10773132750418740527108) (lf 774704903452196892) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 12027736550504451858498) (lf 1130504671069667342) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1974385) (lf 1062968269248233492) (lf 1974385) (lf 1974385)) (lf 1008895936393117712))) (node (node (node (lf 10000343173) (lf 1008913530995081268) (lf 10000343173) (lf 10000343173)) (node (lf 855780147877691534) (lf 8265042159511796252716) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 5839167571) (lf 138005085618292) (lf 5839167571) (lf 5839167571)) (node (lf 14093884496544902398014) (lf 1153052357631524902) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 7527046280383705464964) (lf 1080981565829988419) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 135802102669463) (lf 9371954894725486215220) (lf 135802102669463) (lf 135802102669463)) (node (lf 8389369885) (lf 8707691939896383438856) (lf 8389369885) (lf 8389369885)) (node (lf 3506485) (lf 9076861042636729712710) (lf 3506485) (lf 3506485))) (node (node (lf 118209782145159) (lf 7527091316375616405520) (lf 118209782145159) (lf 118209782145159)) (node (lf 4362592303) (lf 8855446073854818779212) (lf 4362592303) (lf 4362592303)) (node (lf 16040911047) (lf 972868788506902542) (lf 16040911047) (lf 16040911047)) (lf 3408241)) (node (node (lf 10847144907794593103878) (lf 8264952078723155656732) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 119310502125765) (lf 1130504671606538262) (lf 119310502125765) (lf 119310502125765)) (node (lf 17248952553) (lf 118757322522646) (lf 17248952553) (lf 17248952553)) (lf 783712101566103580))) (node (node (node (lf 2617368583) (lf 918839888039215168) (lf 2617368583) (lf 2617368583)) (node (lf 11216124835161333678124) (lf 8855247898978539700270) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 103367511432038389123694614) (lf 140754334629998) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1157564758318907584) (lf 17181638704) (lf 1157564758318907584) (lf 1157564758318907584))) (node (node (lf 1171595) (lf 139651063988348) (lf 1171595) (lf 1171595)) (node (lf 4362543157) (lf 9371864823832450269238) (lf 4362543157) (lf 4362543157)) (node (lf 1925349) (lf 1062968268442927112) (lf 1925349) (lf 1925349)) (node (lf 3342661) (lf 140753462034542) (lf 3342661) (lf 3342661))) (node (node (lf 1286173) (lf 900799095949033488) (lf 1286173) (lf 1286173)) (node (lf 4362543153) (lf 1144046255204171888) (lf 4362543153) (lf 4362543153)) (node (lf 7449976939) (lf 1062968268845580302) (lf 7449976939) (lf 7449976939)) (lf 3441021)) (node (node (lf 15637717129) (lf 864776898684125212) (lf 15637717129) (lf 15637717129)) (node (lf 8560262138234951729288) (lf 137999849750566) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7852433461) (lf 972868789983297572) (lf 7852433461) (lf 7852433461)) (lf 1008892084880957468))) (node (node (node (lf 9740205138888510980100) (lf 1144019866924638272) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 64324987297813) (lf 8265060175009817395246) (lf 64324987297813) (lf 64324987297813)) (node (lf 123709622509769) (lf 6124985639985762959368) (lf 123709622509769) (lf 123709622509769)) (node (lf 3326217) (lf 1108004267937939512) (lf 3326217) (lf 3326217))) (node (node (lf 79724190736521) (lf 6715389541134645952528) (lf 79724190736521) (lf 79724190736521)) (node (lf 417835) (lf 8265060184905422045248) (lf 417835) (lf 417835)) (node (lf 7852597349) (lf 9002677717688710758412) (lf 7852597349) (lf 7852597349)) (lf 3424597)) (node (node (lf 532509) (lf 8265105194513416765456) (lf 532509) (lf 532509)) (node (lf 1663171) (lf 1130537656016338952) (lf 1663171) (lf 1663171)) (node (lf 1080994218402152620) (lf 1153011674492731412) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 774698305241579536)) (node (node (lf 1417261) (lf 85770229153820) (lf 1417261) (lf 1417261)) (node (lf 15906611405) (lf 138005084799024) (lf 15906611405) (lf 15906611405)) (node (lf 69826975031351) (lf 1062968270321975332) (lf 69826975031351) (lf 69826975031351)) (lf 918828892922937388))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1008913530458210348) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 59926403915789) (lf 9371909845535072895004) (lf 59926403915789) (lf 59926403915789)) (node (lf 1958091) (lf 138003206307896) (lf 1958091) (lf 1958091)) (node (lf 1144050111280365782) (lf 9076861023945032040484) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 900799099506311300) (lf 1008916274136809539) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 134702322573461) (lf 1008901982364893230) (lf 134702322573461) (lf 134702322573461)) (node (lf 15034163400) (lf 8781316786604770230280) (lf 15034163400) (lf 15034163400)) (node (lf 3244303) (lf 1153052358839484472) (lf 3244303) (lf 3244303))) (node (node (lf 82814444134824463330082835) (lf 7895981161854204739600) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 2056381) (lf 1008911876090396736) (lf 2056381) (lf 2056381)) (node (lf 7852564549) (lf 1153011673955860492) (lf 7852564549) (lf 7852564549)) (lf 3424599)) (node (node (lf 794641) (lf 1008885489690476560) (lf 794641) (lf 794641)) (node (lf 55531042086981) (lf 137998104920076) (lf 55531042086981) (lf 55531042086981)) (node (lf 69826572574767) (lf 140747420860436) (lf 69826572574767) (lf 69826572574767)) (lf 819744752043212816))) (node (node (node (lf 1089541) (lf 1080971124630487086) (lf 1089541) (lf 1089541)) (node (lf 61026184060967) (lf 8855247897879028072492) (lf 61026184060967) (lf 61026184060967)) (node (lf 1974417) (lf 118760543928347) (lf 1974417) (lf 1974417)) (node (lf 2089211) (lf 972886382303821862) (lf 2089211) (lf 2089211))) (node (node (lf 112710479093899) (lf 112158508154947) (lf 112710479093899) (lf 112710479093899)) (node (lf 65424767508503) (lf 918833285667848244) (lf 65424767508503) (lf 65424767508503)) (node (lf 137453719142602) (lf 9002749773083725561864) (lf 137453719142602) (lf 137453719142602)) (node (lf 3457325) (lf 9003083072441500418116) (lf 3457325) (lf 3457325))) (node (node (lf 85771907383428) (lf 7084360451406527102992) (lf 85771907383428) (lf 85771907383428)) (node (lf 4094009373) (lf 8265105225299742343240) (lf 4094009373) (lf 4094009373)) (node (lf 7047274535) (lf 9076861010750892507148) (lf 7047274535) (lf 7047274535)) (lf 3178857)) (node (node (lf 11611185285) (lf 9371720694350722990108) (lf 11611185285) (lf 11611185285)) (node (lf 14430052551) (lf 1130537656418992142) (lf 14430052551) (lf 14430052551)) (node (lf 1657386792662171752) (lf 1153049057888632852) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 1080971122617221136))) (node (node (node (lf 13221601413) (lf 864791188510081078) (lf 13221601413) (lf 13221601413)) (node (lf 35737416622125) (lf 8855355984270085161004) (lf 35737416622125) (lf 35737416622125)) (node (lf 64327135043605) (lf 1130537662458789992) (lf 64327135043605) (lf 64327135043605)) (node (lf 1153061709118619886) (lf 140749836845104) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 9961448974183116652550) (lf 1080987063388209219) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 9076653869361651925142) (lf 7527136373262611120182) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8523620447) (lf 8781532959386884407304) (lf 8523620447) (lf 8523620447)) (node (lf 3522871) (lf 1062977069904658536) (lf 3522871) (lf 3522871))) (node (node (lf 188425) (lf 819734305340571664) (lf 188425) (lf 188425)) (node (lf 12953575607) (lf 1080987063388209236) (lf 12953575607) (lf 12953575607)) (node (lf 9076870068535266164902) (lf 972878684111699982) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3375481)) (node (node (lf 12282290311) (lf 7379517370382741323804) (lf 12282290311) (lf 12282290311)) (node (lf 128107668906183) (lf 140754333909014) (lf 128107668906183) (lf 128107668906183)) (node (lf 16577880243) (lf 8707745990788493377558) (lf 16577880243) (lf 16577880243)) (lf 878307490923020316))) (node (node (node (lf 9597689991) (lf 1008911880586788928) (lf 9597689991) (lf 9597689991)) (node (lf 3691421747) (lf 8855256906177794457646) (lf 3691421747) (lf 3691421747)) (node (lf 119311441649815) (lf 5460875831733246869512) (lf 119311441649815) (lf 119311441649815)) (node (lf 3293443) (lf 140753461166128) (lf 3293443) (lf 3293443))) (node (node (lf 1187857) (lf 7084252365015470014480) (lf 1187857) (lf 1187857)) (node (lf 12416639157) (lf 8855446061760190873654) (lf 12416639157) (lf 12416639157)) (node (lf 1990887) (lf 1153049057083326472) (lf 1990887) (lf 1990887)) (node (lf 3408201) (lf 1153051262549065832) (lf 3408201) (lf 3408201))) (node (node (lf 120956816359564) (lf 918813494458548240) (lf 120956816359564) (lf 120956816359564)) (node (lf 1153027620231151800) (lf 137997836484616) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 62129722712141) (lf 9076861011850404134926) (lf 62129722712141) (lf 62129722712141)) (lf 3383707)) (node (node (lf 1044936279761125512) (lf 8265042150715703230492) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 15772246155) (lf 1130531060959739942) (lf 15772246155) (lf 15772246155)) (node (lf 134706416615604) (lf 140748494602276) (lf 134706416615604) (lf 134706416615604)) (lf 89620667662364)))) (node (node (node (node (lf 1335429) (lf 94566322036780) (lf 1335429) (lf 1335429)) (node (lf 130303739125901) (lf 1080949680798302236) (lf 130303739125901) (lf 130303739125901)) (node (lf 1958031) (lf 1130538758749208632) (lf 1958031) (lf 1958031)) (node (lf 1144050110474928310) (lf 1153056755543883812) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 909820592747806859) (lf 109964250021960) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 134702591025301) (lf 7084369478396991160372) (lf 134702591025301) (lf 134702591025301)) (node (lf 778323) (lf 7231799291609604079624) (lf 778323) (lf 778323)) (node (lf 3178789) (lf 9002902928456405270596) (lf 3178789) (lf 3178789))) (node (node (lf 12013723795) (lf 9371720687753653223440) (lf 12013723795) (lf 12013723795)) (node (lf 1466539) (lf 8265105220901695832128) (lf 1466539) (lf 1466539)) (node (lf 16443580645) (lf 118756651433996) (lf 16443580645) (lf 16443580645)) (lf 3391835)) (node (node (lf 319523) (lf 1143993478646038544) (lf 319523) (lf 319523)) (node (lf 97926681115943859833552900) (lf 1130531059214909452) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 17114734831) (lf 1153022669609173012) (lf 17114734831) (lf 17114734831)) (lf 900827137522073616))) (node (node (node (lf 4630585349) (lf 900827139937992756) (lf 4630585349) (lf 4630585349)) (node (lf 34637770711055) (lf 8855256905078282829868) (lf 34637770711055) (lf 34637770711055)) (node (lf 16174915729) (lf 1130534361642156102) (lf 16174915729) (lf 16174915729)) (node (lf 14020088513050675347516) (lf 1071975469710950438) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 112710479126669) (lf 123158389325908) (lf 112710479126669) (lf 112710479126669)) (node (lf 93696104730989123407855654) (lf 1008905279020630068) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8389402717) (lf 972868788104249352) (lf 8389402717) (lf 8389402717)) (node (lf 3457327) (lf 1044953874094161990) (lf 3457327) (lf 3457327))) (node (node (lf 1237015) (lf 7896017190651223769104) (lf 1237015) (lf 1237015)) (node (lf 12953559213) (lf 8855446071655795523656) (lf 12953559213) (lf 12953559213)) (node (lf 7986798631) (lf 8707538820807587446798) (lf 7986798631) (lf 7986798631)) (lf 3391851)) (node (node (lf 99517413499013) (lf 8264925057125391384604) (lf 99517413499013) (lf 99517413499013)) (node (lf 40136939708425) (lf 137998641790996) (lf 40136939708425) (lf 40136939708425)) (node (lf 16175194349) (lf 1153052356423565332) (lf 16175194349) (lf 16175194349)) (lf 1144003925214478352))) (node (node (node (lf 7231862348606289805445) (lf 1008906378532118582) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 62126769446959) (lf 94566322176044) (lf 62126769446959) (lf 62126769446959)) (node (lf 1761367) (lf 1099008059705819244) (lf 1761367) (lf 1761367)) (node (lf 141304358904033) (lf 118760543928368) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 9731956875) (lf 123158389555296) (lf 9731956875) (lf 9731956875)) (node (lf 1515577) (lf 9371810780636921724982) (lf 1515577) (lf 1515577)) (node (lf 15101305049) (lf 972886380290555912) (lf 15101305049) (lf 15101305049)) (node (lf 3375425) (lf 140753059381352) (lf 3375425) (lf 3375425))) (node (node (lf 466965) (lf 864770298930003984) (lf 466965) (lf 466965)) (node (lf 12819292335) (lf 1144046255204073556) (lf 12819292335) (lf 12819292335)) (node (lf 13282160193960349040712) (lf 8781532962685419290638) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3506553)) (node (node (lf 11208532105) (lf 8855256896282189807644) (lf 11208532105) (lf 11208532105)) (node (lf 15638012101) (lf 138003206144036) (lf 15638012101) (lf 15638012101)) (node (lf 8389566579) (lf 140751985098774) (lf 8389566579) (lf 8389566579)) (lf 918820090991370268))) (node (node (node (lf 10134610055) (lf 1080969471201927232) (lf 10134610055) (lf 10134610055)) (node (lf 16308936883) (lf 864786791604420654) (lf 16308936883) (lf 16308936883)) (node (lf 135804116164759) (lf 7305550239107557474312) (lf 135804116164759) (lf 135804116164759)) (node (lf 3514795) (lf 1153029269094957112) (lf 3514795) (lf 3514795))) (node (node (lf 1140973577) (lf 7895909104260166680592) (lf 1140973577) (lf 1140973577)) (node (lf 516157) (lf 7527172407557188288576) (lf 516157) (lf 516157)) (node (lf 1925315) (lf 9003083039456151584776) (lf 1925315) (lf 1925315)) (node (lf 3391821) (lf 1153052362329145452) (lf 3391821) (lf 3391821))) (node (node (lf 12819030159) (lf 918813497142902800) (lf 12819030159) (lf 12819030159)) (node (lf 140750441906360) (lf 891787497707888648) (lf 140750441906360) (lf 140750441906360)) (node (lf 68727060930605) (lf 972859992816402452) (lf 68727060930605) (lf 68727060930605)) (lf 3506559)) (node (node (lf 3154485291) (lf 7896125283639350624284) (lf 3154485291) (lf 3154485291)) (node (lf 12249124504285601153092) (lf 1130538757541249062) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 8523800691) (lf 972885282657959972) (lf 8523800691) (lf 8523800691)) (lf 1144000075715338268)))) (node (node (node (node (lf 1335431) (lf 878307492130979886) (lf 1335431) (lf 1335431)) (node (lf 1062944631225090188) (lf 7527055302971760164908) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1843405) (lf 118760409694235) (lf 1843405) (lf 1843405)) (node (lf 7986815033) (lf 972878685722312742) (lf 7986815033) (lf 7986815033))) (node (node (lf 42334217707533) (lf 112155823800387) (lf 42334217707533) (lf 42334217707533)) (node (lf 9002857885867424759972) (lf 864790090139303988) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 679963) (lf 1153003977105915912) (lf 679963) (lf 679963)) (node (lf 3326245) (lf 1071975471724216388) (lf 3326245) (lf 3326245))) (node (node (lf 1220629) (lf 7527055287578597376016) (lf 1220629) (lf 1220629)) (node (lf 1548349) (lf 8855446067257749012544) (lf 1548349) (lf 1548349)) (node (lf 15906676933) (lf 8707691942095406694412) (lf 15906676933) (lf 15906676933)) (lf 3408225)) (node (node (lf 1400995) (lf 7084324429206577840156) (lf 1400995) (lf 1400995)) (node (lf 1026930679425286276) (lf 1130537656284774412) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 17114718439) (lf 972886381095862292) (lf 17114718439) (lf 17114718439)) (lf 107212048072720))) (node (node (node (lf 4630683653) (lf 963869282075697204) (lf 4630683653) (lf 4630683653)) (node (lf 91277957943850287122169870) (lf 8265006130714777223212) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 16175079569) (lf 138004280311912) (lf 16175079569) (lf 16175079569)) (node (lf 2089087) (lf 8781713119864653971494) (lf 2089087) (lf 2089087))) (node (node (lf 112711552966797) (lf 139646433132611) (lf 112711552966797) (lf 112711552966797)) (node (lf 101717107957911) (lf 8855401024664405458996) (lf 101717107957911) (lf 101717107957911)) (node (lf 6241820701) (lf 1062924286098276360) (lf 6241820701) (lf 6241820701)) (node (lf 3375413) (lf 1108004268877463622) (lf 3375413) (lf 3375413))) (node (node (lf 12282159239) (lf 9371756716550672252944) (lf 12282159239) (lf 12282159239)) (node (lf 12684992669) (lf 112158508220492) (lf 12684992669) (lf 12684992669)) (node (lf 15638257863) (lf 972867688995258382) (lf 15638257863) (lf 15638257863)) (lf 3244399)) (node (node (lf 30239724199943) (lf 7379508363183486566428) (lf 30239724199943) (lf 30239724199943)) (node (lf 1477220814650114056) (lf 140754333892628) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 141303419347177) (lf 7231871356900223533078) (lf 141303419347177) (lf 141303419347177)) (lf 774704902311346204))) (node (node (node (lf 2617319431) (lf 107214598537270) (lf 2617319431) (lf 2617319431)) (node (lf 62125695672337) (lf 7084360467899201519662) (lf 62125695672337) (lf 62125695672337)) (node (lf 12618104422856248672278) (lf 140754334613612) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 141304291786976) (lf 130856380121136) (lf 141304291786976) (lf 141304291786976))) (node (node (lf 1187983) (lf 131949717749827) (lf 1187983) (lf 1187983)) (node (lf 4362543159) (lf 900819989354315830) (lf 4362543159) (lf 4362543159)) (node (lf 140752589652184) (lf 9076689871766028861448) (lf 140752589652184) (lf 140752589652184)) (node (lf 3178821) (lf 140753327816812) (lf 3178821) (lf 3178821))) (node (node (lf 237595) (lf 864770301614358544) (lf 237595) (lf 237595)) (node (lf 17114325167) (lf 1080987064193646688) (lf 17114325167) (lf 17114325167)) (node (lf 15638241481) (lf 8707754993589701623822) (lf 15638241481) (lf 15638241481)) (lf 3375485)) (node (node (lf 15637733513) (lf 7896071240443822080028) (lf 15637733513) (lf 15637733513)) (node (lf 15638143177) (lf 1130537657895387172) (lf 15638143177) (lf 15638143177)) (node (lf 8389566549) (lf 1153055655092715542) (lf 8389566549) (lf 8389566549)) (lf 963859940924637212))) (node (node (node (lf 13356032135) (lf 107215269625920) (lf 13356032135) (lf 13356032135)) (node (lf 29140480991253) (lf 900815588623450158) (lf 29140480991253) (lf 29140480991253)) (node (lf 1108004270019068054) (lf 9002650693891923230728) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3211529) (lf 1062968271664152632) (lf 3211529) (lf 3211529))) (node (node (lf 26939175837705) (lf 9371648630159615164432) (lf 26939175837705) (lf 26939175837705)) (node (lf 516147) (lf 9371846814931498893376) (lf 516147) (lf 516147)) (node (lf 8929278100447367282850) (lf 8707502790911056789516) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3539277) (lf 1153055660998295662) (lf 3539277) (lf 3539277))) (node (node (lf 1556622) (lf 1080943082922999824) (lf 1556622) (lf 1556622)) (node (lf 680003) (lf 1130531058946473992) (lf 680003) (lf 680003)) (node (lf 132507057823917) (lf 972867689397911572) (lf 132507057823917) (lf 132507057823917)) (lf 702640711203520528)) (node (node (lf 15772000427) (lf 9371864809538799108124) (lf 15772000427) (lf 15772000427)) (node (lf 13758980293) (lf 138001997414448) (lf 13758980293) (lf 13758980293)) (node (lf 8523800631) (lf 9002902910864219226148) (lf 8523800631) (lf 8523800631)) (lf 819749701120606252)))) (node (node (node (node (lf 1597579) (lf 1008901980485607470) (lf 1597579) (lf 1597579)) (node (lf 1433647) (lf 7379508371979579588652) (lf 1433647) (lf 1433647)) (node (lf 1974473) (lf 1130534361507938372) (lf 1974473) (lf 1974473)) (node (lf 206715971502136) (lf 8707745999584586399782) (lf 206715971502136) (lf 206715971502136))) (node (node (lf 81000834017446539126980612) (lf 1008918473160097859) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 9002857885867424645268) (lf 9371810779537410097204) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 2056413) (lf 7305649318299359805448) (lf 2056413) (lf 2056413)) (node (lf 3309863) (lf 8707908145663846449220) (lf 3309863) (lf 3309863))) (node (node (lf 5704687637) (lf 8855220860888101011472) (lf 5704687637) (lf 5704687637)) (node (lf 8389140541) (lf 1144019866925105216) (lf 8389140541) (lf 8389140541)) (node (lf 15369543845) (lf 1062968268711362572) (lf 15369543845) (lf 15369543845)) (lf 3162467)) (node (node (lf 10773348927599370608674) (lf 7895981168451274506268) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 12027664485213765386246) (lf 1130511268139532302) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 62129856946281) (lf 1098997066267262996) (lf 62129856946281) (lf 62129856946281)) (lf 1008885487811190800))) (node (node (node (lf 11074084997) (lf 1080962877555081268) (lf 11074084997) (lf 11074084997)) (node (lf 1071961176664260774) (lf 8855337969871575646252) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16309215443) (lf 138005219836022) (lf 16309215443) (lf 16309215443)) (node (lf 14093884496544365527102) (lf 1153055656166457382) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 7527046286980976582794) (lf 117656066375747) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 135801968418967) (lf 1080962874937835572) (lf 135801968418967) (lf 135801968418967)) (node (lf 15101305037) (lf 9002839845076273135624) (lf 15101305037) (lf 15101305037)) (node (lf 3359031) (lf 1153051260267364422) (lf 3359031) (lf 3359031))) (node (node (lf 963870385950048390) (lf 819734302656217104) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 8523358271) (lf 1008918475039309900) (lf 8523358271) (lf 8523358271)) (node (lf 16040911015) (lf 9076545759876487626766) (lf 16040911015) (lf 16040911015)) (lf 3441009)) (node (node (lf 10847144912192639614982) (lf 8855247889082935050268) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 110514274869385) (lf 1130531059885998102) (lf 110514274869385) (lf 110514274869385)) (node (lf 1153054011731837160) (lf 140747555078166) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 810737553593761820))) (node (node (node (lf 4764852231) (lf 918839882200670272) (lf 4764852231) (lf 4764852231)) (node (lf 11216124826914795126800) (lf 7084369475098456277038) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 119311441748167) (lf 1130538762775740532) (lf 119311441748167) (lf 119311441748167)) (node (lf 1157564758318907584) (lf 1062977062656868400) (lf 1157564758318907584) (lf 1157564758318907584))) (node (node (lf 11745222795) (lf 6346382602065745772560) (lf 11745222795) (lf 11745222795)) (node (lf 4362543157) (lf 1080963973643927606) (lf 4362543157) (lf 4362543157)) (node (lf 1990885) (lf 1071975467697684488) (lf 1990885) (lf 1990885)) (node (lf 3162439) (lf 1108019663248212084) (lf 3162439) (lf 3162439))) (node (node (lf 1946329101) (lf 8265042144118633463824) (lf 1946329101) (lf 1946329101)) (node (lf 11806208975238779568176) (lf 1130480481410842632) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 109412288176133265261412394) (lf 1071975468100337678) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3473789)) (node (node (lf 15637880969) (lf 9371810766343270563868) (lf 15637880969) (lf 15637880969)) (node (lf 7181279307) (lf 1130504672680280102) (lf 7181279307) (lf 7181279307)) (node (lf 68727329169461) (lf 1153012775078117412) (lf 68727329169461) (lf 68727329169461)) (lf 1008913529384468508))) (node (node (node (lf 9731907719) (lf 1144021520621748288) (lf 9731907719) (lf 9731907719)) (node (lf 93091568025198314593337380) (lf 918829989817319470) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 123159866687688) (lf 7231790284410349322248) (lf 123159866687688) (lf 123159866687688)) (node (lf 3178765) (lf 140751985377336) (lf 3178765) (lf 3178765))) (node (node (lf 9731956877) (lf 7084324422609508073488) (lf 9731956877) (lf 9731956877)) (node (lf 94905178124558540946620442) (lf 8855355995265201438784) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 7047258181) (lf 1153002877862707212) (lf 7047258181) (lf 7047258181)) (lf 3473749)) (node (node (lf 794653) (lf 8855401004873196158992) (lf 794653) (lf 794653)) (node (lf 1728707) (lf 1130538755527983112) (lf 1728707) (lf 1728707)) (node (lf 1080994218401956012) (lf 972868788909555732) (lf 1080994218401956012) (lf 1080994218401956012)) (lf 783715955024183312)) (node (node (lf 26941055131685) (lf 1144000075715477532) (lf 26941055131685) (lf 26941055131685)) (node (lf 14832738445) (lf 138005219033136) (lf 14832738445) (lf 14832738445)) (node (lf 65427854778423) (lf 1071975469576732708) (lf 65427854778423) (lf 65427854778423)) (lf 94563637682220))))) (node (node (node (node (node (lf 1106053) (lf 1080958479508570156) (lf 1106053) (lf 1106053)) (node (lf 90673421238059478307651620) (lf 8855446047466539712540) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1663119) (lf 1130531062167699512) (lf 1663119) (lf 1663119)) (node (lf 1144050111280365750) (lf 1153051257985663012) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 1006739467) (lf 1008916280780783688) (lf 1006739467) (lf 1006739467)) (node (lf 103916265447573) (lf 9371954891426951331886) (lf 103916265447573) (lf 103916265447573)) (node (lf 778333) (lf 9002677715489687502856) (lf 778333) (lf 778333)) (node (lf 3391763) (lf 1153055657374416952) (lf 3391763) (lf 3391763))) (node (node (lf 10134659219) (lf 8264916043329066860560) (lf 10134659219) (lf 10134659219)) (node (lf 1564851) (lf 1080969471202066496) (lf 1564851) (lf 1564851)) (node (lf 7852564517) (lf 972868788372684812) (lf 7852564517) (lf 7852564517)) (lf 3473751)) (node (node (lf 794689) (lf 9371954874934276915216) (lf 794689) (lf 794689)) (node (lf 46734412128261) (lf 1130504670935449612) (lf 46734412128261) (lf 46734412128261)) (node (lf 13503521126143666995246) (lf 972878684514353172) (lf 13503521126143666995246) (lf 13503521126143666995246)) (lf 864780748316999696))) (node (node (node (lf 872488965) (lf 95665833664558) (lf 872488965) (lf 872488965)) (node (lf 61026184060943) (lf 810742499248603180) (lf 61026184060943) (lf 61026184060943)) (node (lf 15101173961) (lf 138003206422598) (lf 15101173961) (lf 15101173961)) (node (lf 2056435) (lf 1153030367398641702) (lf 2056435) (lf 2056435))) (node (node (lf 86321394720901) (lf 1144026463994478659) (lf 86321394720901) (lf 86321394720901)) (node (lf 65424633258023) (lf 8855355988668131672116) (lf 65424633258023) (lf 65424633258023)) (node (lf 1810525) (lf 1153011673687425032) (lf 1810525) (lf 1810525)) (node (lf 3506477) (lf 1153052359644790852) (lf 3506477) (lf 3506477))) (node (node (lf 98966516703378) (lf 7379508356586416799760) (lf 98966516703378) (lf 98966516703378)) (node (lf 8389107757) (lf 8855401035659521736776) (lf 8389107757) (lf 8389107757)) (node (lf 7449927751) (lf 1153051256375050252) (lf 7449927751) (lf 7449927751)) (lf 3211625)) (node (node (lf 12148056197) (lf 7084333436405832597532) (lf 12148056197) (lf 12148056197)) (node (lf 8486466154191170060422) (lf 1130538755930636302) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1657386792662171696) (lf 9003074038853966594068) (lf 1657386792662171696) (lf 1657386792662171696)) (lf 89619862355984))) (node (node (node (lf 11074183301) (lf 900827140072210486) (lf 11074183301) (lf 11074183301)) (node (lf 26941189365777) (lf 918828890305691692) (lf 26941189365777) (lf 26941189365777)) (node (lf 12544308438262509879364) (lf 1130538761970434152) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 1153061709118619838) (lf 118760409694256) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 1215980696489771014) (lf 1080987068958376032) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 9076626847213796245654) (lf 7896071254737473241142) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8523604055) (lf 9002893888271801679880) (lf 8523604055) (lf 8523604055)) (node (lf 3359035) (lf 1071984269159415912) (lf 3359035) (lf 3359035))) (node (node (lf 466967) (lf 9371765723749927010320) (lf 466967) (lf 466967)) (node (lf 12953575599) (lf 123153624596564) (lf 12953575599) (lf 12953575599)) (node (lf 1908841) (lf 1153022669206519822) (lf 1908841) (lf 1908841)) (lf 3408249)) (node (node (lf 15503515783) (lf 7527091322972686172188) (lf 15503515783) (lf 15503515783)) (node (lf 119310502125705) (lf 1130494776941264932) (lf 119310502125705) (lf 119310502125705)) (node (lf 16309182643) (lf 9076680872263355498518) (lf 16309182643) (lf 16309182643)) (lf 900805692213452828))) (node (node (node (lf 10134560903) (lf 1008911876090257472) (lf 10134560903) (lf 10134560903)) (node (lf 7717969971) (lf 9371765740242601426990) (lf 7717969971) (lf 7717969971)) (node (lf 135804250415255) (lf 6051171642093026263048) (lf 135804250415255) (lf 135804250415255)) (node (lf 3350935) (lf 140753863868464) (lf 3350935) (lf 3350935))) (node (node (lf 9346855575561) (lf 7379400270195359711248) (lf 9346855575561) (lf 9346855575561)) (node (lf 12953526455) (lf 1008906380411404342) (lf 12953526455) (lf 12953526455)) (node (lf 1892547) (lf 9003074032256896827400) (lf 1892547) (lf 1892547)) (node (lf 3424585) (lf 1153055660595642472) (lf 3424585) (lf 3424585))) (node (node (lf 120958896808084) (lf 7896125277042280857616) (lf 120958896808084) (lf 120958896808084)) (node (lf 1153027620231151800) (lf 1130504670667014152) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 68726792478765) (lf 1153051256509267982) (lf 68726792478765) (lf 68726792478765)) (lf 3408255)) (node (node (lf 127555698213000) (lf 900805695703154716) (lf 127555698213000) (lf 127555698213000)) (node (lf 1679437) (lf 1130533259983028262) (lf 1679437) (lf 1679437)) (node (lf 134706416615604) (lf 972878685588095012) (lf 134706416615604) (lf 134706416615604)) (lf 85770229014556)))) (node (node (node (node (lf 1597573) (lf 1144008874291871788) (lf 1597573) (lf 1597573)) (node (lf 130303739076749) (lf 9372026939125384740892) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040648847) (lf 140754334187576) (lf 16040648847) (lf 16040648847)) (node (lf 9372058511608756486326) (lf 118758396264486) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1155085) (lf 1144024267454660680) (lf 1155085) (lf 1155085)) (node (lf 134702859460757) (lf 8264961099116549947444) (lf 134702859460757) (lf 134702859460757)) (node (lf 778315) (lf 7305586267904576503816) (lf 778315) (lf 778315)) (node (lf 3195173) (lf 1153030369411907652) (lf 3195173) (lf 3195173))) (node (node (lf 14161207443) (lf 6641611572038928285712) (lf 14161207443) (lf 14161207443)) (node (lf 2056371) (lf 8855401031261475225664) (lf 2056371) (lf 2056371)) (node (lf 15638241477) (lf 1062926485121531916) (lf 15638241477) (lf 15638241477)) (lf 3440987)) (node (node (lf 417827) (lf 6420241642551826022428) (lf 417827) (lf 417827)) (node (lf 1026932878649893058) (lf 1062926486128656396) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 140203907735727) (lf 972885281584218132) (lf 140203907735727) (lf 140203907735727)) (lf 918813493921603600))) (node (node (node (lf 2483134469) (lf 98966985932852) (lf 2483134469) (lf 2483134469)) (node (lf 61026049777679) (lf 7379562415175108132908) (lf 61026049777679) (lf 61026049777679)) (node (lf 16175079625) (lf 1130537660177088582) (lf 16175079625) (lf 16175079625)) (node (lf 14020088513050675216444) (lf 1098997067475222566) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 112711552868493) (lf 131948912214083) (lf 112711552868493) (lf 112711552868493)) (node (lf 93696104730989123407855638) (lf 1080962874132299828) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510321693) (lf 9002758780282980319240) (lf 6510321693) (lf 6510321693)) (node (lf 3178801) (lf 1062968272603676742) (lf 3178801) (lf 3178801))) (node (node (lf 5838921751) (lf 8264952072126085890064) (lf 5838921751) (lf 5838921751)) (node (lf 12953559197) (lf 1008916276016054344) (lf 12953559197) (lf 12953559197)) (node (lf 6912794663) (lf 1153003977508569102) (lf 6912794663) (lf 6912794663)) (lf 3195245)) (node (node (lf 125906229502117) (lf 8855220867485170778140) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729259986953) (lf 1130512368053829652) (lf 57729259986953) (lf 57729259986953)) (node (lf 141303419363561) (lf 1153055654958497812) (lf 141303419363561) (lf 141303419363561)) (lf 1143993478645571600))) (node (node (node (lf 1105927) (lf 1008913531129298998) (lf 1105927) (lf 1105927)) (node (lf 62125695688721) (lf 8855446056262632734764) (lf 62125695688721) (lf 62125695688721)) (node (lf 65426780905495) (lf 1130537662727225452) (lf 65426780905495) (lf 65426780905495)) (node (lf 141304358904001) (lf 140750776483888) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 9731956875) (lf 1144037459110920259) (lf 9731956875) (lf 9731956875)) (node (lf 35737953558581) (lf 7896107283534492270646) (lf 35737953558581) (lf 35737953558581)) (node (lf 141302345474265) (lf 8707754990291166740488) (lf 141302345474265) (lf 141302345474265)) (node (lf 3408193) (lf 1071986468182671468) (lf 3408193) (lf 3408193))) (node (node (lf 3825377289) (lf 7896071233846752313360) (lf 3825377289) (lf 3825377289)) (node (lf 1564855) (lf 8855446079352376918102) (lf 1564855) (lf 1564855)) (node (lf 16175145191) (lf 9002893891570336563214) (lf 16175145191) (lf 16175145191)) (lf 3539321)) (node (node (lf 15637733541) (lf 7379562406379015110684) (lf 15637733541) (lf 15637733541)) (node (lf 13490495625) (lf 1130531060825522212) (lf 13490495625) (lf 13490495625)) (node (lf 7852679253) (lf 1153049058022850582) (lf 7852679253) (lf 7852679253)) (lf 918841536836894748))) (node (node (node (lf 11208351879) (lf 1080971125838446656) (lf 11208351879) (lf 11208351879)) (node (lf 16308920467) (lf 7896071250339426730030) (lf 16308920467) (lf 16308920467)) (node (lf 135804116066455) (lf 972855593964519432) (lf 135804116066455) (lf 135804116066455)) (node (lf 3547567) (lf 972886383511781432) (lf 3547567) (lf 3547567))) (node (node (lf 26939175854089) (lf 8264843985735028801552) (lf 26939175854089) (lf 26939175854089)) (node (lf 499763) (lf 8265042170506912530496) (lf 499763) (lf 499763)) (node (lf 1925283) (lf 1153052355618258952) (lf 1925283) (lf 1925283)) (node (lf 3440973) (lf 9076897092324469669996) (lf 3440973) (lf 3440973))) (node (node (lf 12751913102) (lf 9371864802941729341456) (lf 12751913102) (lf 12751913102)) (node (lf 565315) (lf 1130512367248523272) (lf 565315) (lf 565315)) (node (lf 62129722466349) (lf 8707538824106122330132) (lf 62129722466349) (lf 62129722466349)) (lf 3539327)) (node (node (lf 7181033515) (lf 8265060165114212745244) (lf 7181033515) (lf 7181033515)) (node (lf 12249052438445024641036) (lf 140754334040102) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 7986896983) (lf 8781532974780047196196) (lf 7986896983) (lf 7986896983)) (lf 783720904101576748)))) (node (node (node (node (lf 1597575) (lf 900827139535339566) (lf 1597575) (lf 1597575)) (node (lf 1062952877763674252) (lf 8264925065921484406828) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1974477) (lf 138003206406212) (lf 1974477) (lf 1974477)) (node (lf 7852597305) (lf 1153022670817132582) (lf 7852597305) (lf 7852597305))) (node (node (lf 42334217805837) (lf 112163272949836) (lf 42334217805837) (lf 42334217805837)) (node (lf 9002857885867424759956) (lf 8265006135112823734324) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 104576584825608356753915930) (lf 6125057697579801018376) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3162407) (lf 1098997069488488516) (lf 3162407) (lf 3162407))) (node (node (lf 3557007381) (lf 783705505637187600) (lf 3557007381) (lf 3557007381)) (node (lf 4362575925) (lf 1008911877969543232) (lf 4362575925) (lf 4362575925)) (node (lf 15906676901) (lf 972885281047347212) (lf 15906676901) (lf 15906676901)) (lf 3440993)) (node (node (lf 1466531) (lf 7379472334386467536924) (lf 1466531) (lf 1466531)) (node (lf 1026932878448541828) (lf 140754333827084) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 17114718383) (lf 1153030366190682132) (lf 17114718383) (lf 17114718383)) (lf 963849490866397200))) (node (node (node (lf 4630814725) (lf 1008905283517022260) (lf 4630814725) (lf 4630814725)) (node (lf 131403384971407) (lf 8855301941074556616748) (lf 131403384971407) (lf 131403384971407)) (node (lf 1080987069563076752) (lf 138004548747372) (lf 1080987069563076752) (lf 1080987069563076752)) (node (lf 14093884496544902529118) (lf 9076861025044543668262) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 6346382602072256233604) (lf 1008923970718318659) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 101717107859607) (lf 8855446060660679245876) (lf 101717107859607) (lf 101717107859607)) (node (lf 8389369933) (lf 140746615554056) (lf 8389369933) (lf 8389369933)) (node (lf 3391797) (lf 140751985492038) (lf 3391797) (lf 3391797))) (node (node (lf 14429642887) (lf 7084369458605781860368) (lf 14429642887) (lf 14429642887)) (node (lf 1564735) (lf 1144026463994544204) (lf 1564735) (lf 1564735)) (node (lf 15638257831) (lf 1153011674090078222) (lf 15638257831) (lf 15638257831)) (lf 3342703)) (node (node (lf 10846928735012479320070) (lf 7527082315773431414812) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12101532526851584983048) (lf 1130494776001740822) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 16175177961) (lf 7305658333195195957270) (lf 16175177961) (lf 16175177961)) (lf 878296495806578716))) (node (node (node (lf 4764803079) (lf 1144021519950659638) (lf 4764803079) (lf 4764803079)) (node (lf 62126769446929) (lf 7379508373079091216430) (lf 62126769446929) (lf 62126769446929)) (node (lf 12618104419007622332438) (lf 1130537662861443182) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 141304291786944) (lf 134154915053616) (lf 141304291786944) (lf 141304291786944))) (node (node (lf 11745239183) (lf 1144046255204073539) (lf 11745239183) (lf 11745239183)) (node (lf 4362543159) (lf 9371846809433940754486) (lf 4362543159) (lf 4362543159)) (node (lf 106994141370981130044981282) (lf 1153030365385375752) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3195205) (lf 1099009165458571374) (lf 3195205) (lf 3195205))) (node (node (lf 221203) (lf 9371810759746200797200) (lf 221203) (lf 221203)) (node (lf 2089151) (lf 9372026976508780085344) (lf 2089151) (lf 2089151)) (node (lf 16175145161) (lf 1153030365788028942) (lf 16175145161) (lf 16175145161)) (lf 3391869)) (node (node (lf 12416491657) (lf 8265006121918684200988) (lf 12416491657) (lf 12416491657)) (node (lf 14564270217) (lf 1130538757407031332) (lf 14564270217) (lf 14564270217)) (node (lf 8389566517) (lf 1153056754604359702) (lf 8389566517) (lf 8389566517)) (lf 963856087936163868))) (node (node (node (lf 1122313) (lf 1144019866924613667) (lf 1122313) (lf 1122313)) (node (lf 64324987412517) (lf 8265042160611307880494) (lf 64324987412517) (lf 64324987412517)) (node (lf 1108004270018969750) (lf 1152999579059339272) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3227913) (lf 1071975470918910008) (lf 3227913) (lf 3227913))) (node (node (lf 3288473613) (lf 6420241635954756255760) (lf 3288473613) (lf 3288473613)) (node (lf 516139) (lf 918839882737614912) (lf 516139) (lf 516139)) (node (lf 1876069) (lf 972858892767887372) (lf 1876069) (lf 1876069)) (node (lf 3375445) (lf 1153056760509939822) (lf 3375445) (lf 3375445))) (node (node (lf 12751913102) (lf 79173159387152) (lf 12751913102) (lf 12751913102)) (node (lf 1614019) (lf 1130533257969762312) (lf 1614019) (lf 1614019)) (node (lf 132507057627309) (lf 8707601874500905631764) (lf 132507057627309) (lf 132507057627309)) (lf 878287698908119056)) (node (node (lf 11745452171) (lf 1008892084881096732) (lf 11745452171) (lf 11745452171)) (node (lf 15906480325) (lf 16846094384) (lf 15906480325) (lf 15906480325)) (node (lf 7986798647) (lf 1153030367264423972) (lf 7986798647) (lf 7986798647)) (lf 864785697394393132)))) (node (node (node (node (lf 1335443) (lf 1008913530592428078) (lf 1335443) (lf 1335443)) (node (lf 26941189349415) (lf 7527082324569524437036) (lf 26941189349415) (lf 26941189349415)) (node (lf 1646737) (lf 1130537660042870852) (lf 1646737) (lf 1646737)) (node (lf 1024123) (lf 8781532975879558823974) (lf 1024123) (lf 1024123))) (node (node (lf 86321394720907) (lf 1008918479804039244) (lf 86321394720907) (lf 86321394720907)) (node (lf 1499191) (lf 900818887158333492) (lf 1499191) (lf 1499191)) (node (lf 1728715) (lf 972867688592605192) (lf 1728715) (lf 1728715)) (node (lf 3326247) (lf 1153049061109858372) (lf 3326247) (lf 3326247))) (node (node (lf 99516339626131) (lf 783705508321542160) (lf 99516339626131) (lf 99516339626131)) (node (lf 4094074925) (lf 8265060189303468556360) (lf 4094074925) (lf 4094074925)) (node (lf 1892455) (lf 1098997065730392076) (lf 1892455) (lf 1892455)) (lf 3195235)) (node (node (lf 10773348923200854310916) (lf 8264916049926136627228) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12027736542807803314182) (lf 1130512367651176462) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 62129856946225) (lf 1108004265522020372) (lf 62129856946225) (lf 62129856946225)) (lf 1008913528579162128))) (node (node (node (lf 13221568645) (lf 98966986260532) (lf 13221568645) (lf 13221568645)) (node (lf 1071952929991475342) (lf 900814491796176940) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 14430134419) (lf 17181925592) (lf 14430134419) (lf 14430134419)) (node (lf 115457101795695841518534718) (lf 118759604289584) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 7527046286980775231620) (lf 117660831416406) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 135801968320663) (lf 9372026952319524274228) (lf 135801968320663) (lf 135801968320663)) (node (lf 15101304989) (lf 1153022668803866632) (lf 15101304989) (lf 15101304989)) (node (lf 3408183) (lf 1153052359779008582) (lf 3408183) (lf 3408183))) (node (node (lf 188437) (lf 7896026197850478526480) (lf 188437) (lf 188437)) (node (lf 4228309039) (lf 9371954907919625748556) (lf 4228309039) (lf 4228309039)) (node (lf 16577781959) (lf 1153012773601722382) (lf 16577781959) (lf 16577781959)) (lf 3457393)) (node (node (lf 88859811120685952352403462) (lf 810733703155580956) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14564270279) (lf 1130534358420930582) (lf 14564270279) (lf 14564270279)) (node (lf 16577896691) (lf 9076626829067826954262) (lf 16577896691) (lf 16577896691)) (lf 819744752848519196))) (node (node (node (lf 2617434119) (lf 105564055699520) (lf 2617434119) (lf 2617434119)) (node (lf 11216124835161333678096) (lf 7379517380278345973806) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 135804250415315) (lf 140754334679156) (lf 135804250415315) (lf 135804250415315)) (node (lf 141303352131776) (lf 1099008059235991600) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 11745222791) (lf 6420169578360718196752) (lf 11745222791) (lf 11745222791)) (node (lf 466997) (lf 8265105215404137693238) (lf 466997) (lf 466997)) (node (lf 1876163) (lf 1098997065461956616) (lf 1876163) (lf 1876163)) (node (lf 3211591) (lf 140753864687732) (lf 3211591) (lf 3211591))) (node (node (lf 85837127663780156267462668) (lf 8855337954478412857360) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 141300197744825) (lf 1130485978969063432) (lf 141300197744825) (lf 141300197744825)) (node (lf 16040960235) (lf 1098997065864609806) (lf 16040960235) (lf 16040960235)) (lf 3506557)) (node (node (lf 101166211170440) (lf 7527172387765978988572) (lf 101166211170440) (lf 101166211170440)) (node (lf 5167996939) (lf 1130511269750145062) (lf 5167996939) (lf 5167996939)) (node (lf 16443654372) (lf 118758262046756) (lf 16443654372) (lf 16443654372)) (lf 1080953531236483100))) (node (node (node (lf 9731907717) (lf 918844288233209928) (lf 9731907717) (lf 9731907717)) (node (lf 93091568025198314593337364) (lf 1008901980485746734) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 15034163414) (lf 7305577260705321746440) (lf 15034163414) (lf 15034163414)) (node (lf 3195149) (lf 9003074058645175894072) (lf 3195149) (lf 3195149))) (node (node (lf 9731956873) (lf 7379472327789397770256) (lf 9731956873) (lf 9731956873)) (node (lf 1564861) (lf 918839885421969472) (lf 1564861) (lf 1564861)) (node (lf 7047258149) (lf 738667307924226060) (lf 7047258149) (lf 7047258149)) (lf 3490133)) (node (node (lf 4362313745) (lf 963849493416689680) (lf 4362313745) (lf 4362313745)) (node (lf 1613893) (lf 140754333794312) (lf 1613893) (lf 1613893)) (node (lf 1067481769849749676) (lf 118757188304916) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 878297594512916496)) (node (node (lf 26941055082509) (lf 8265105201110486532124) (lf 26941055082509) (lf 26941055082509)) (node (lf 15906480269) (lf 17181925424) (lf 15906480269) (lf 15906480269)) (node (lf 140204310421719) (lf 1098997067341004836) (lf 140204310421719) (lf 140204310421719)) (lf 963864884029186092))))))
set_option maxRecDepth 524288 in
private def p25280 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d0a82fc69f09ae1b2c39143c580e60f1282ec37900e611bc1d3472f8ea61cba3a1c3e109491a0e3a886828e6b1d0c39a505b840614041f58572a0b31a5c12e425f831a097a82bc5870e6f1a7c3658736a07f143c81f5055819a008a363c7650d8e0bf2829c34b0c9e0da281ec18d207941462df8604873b0dc41ce504f85424102826c34b1df540de0319041206e1a7a825c32d04210e561bb8394a08f0cbc0b14fc9810e406a12fc1bb04be1a5e7e48696a0330a840de428786ee01148234283850e0a0c1894fdf831a3f7a2b9c55b0ae50f1629a8379078a4062824c3710552408c8209033a0661b82823c401072511a623484a49f0f0de429983c51f0d411602b839e8e3f1d4c38f84d69fbf14b47ef504386de00b41c5503f86ee40fa815d02b0af140fe024903ea083063429781bca07f0f441ca503d844606ea81dc29f2073113430550378d961b8c76e503586ae05ca788c007002e3c42814d0290d3d40ce388869c88c3118425250319f521c92817c225037540b62bd902b89d6177a814c6cb0dc60e7a813c5bf0a3213d27ddc5191f7540961bb8f10a04714ac22783a08cf31c4433c42c98a7e01ac1d342c7858e0c1c1645021807203ec7fe429d831a0a7280fc13d0016407606a8084a037063411181bb018b031434d86858e861a1280cc465074d0a76292805f03790a6614e830105313d961aa8f648bd30f3428785588bc717a426e85e28b0300640528f168afb160426d857ca02f187c25b80951f2a15c410490158eba1a963a086a49613175c2ed8b088d531b4c354501383da08d2808c51d0361403e2af8598a01b022405b500b85fe05d2804c131021a0a6c1755007869a0b02802c4d909b61662801c34902e93c2e11a86211e151cae365872a8cc7198c392419f831600bc102819ea0030d2477d81731fff041c0944ffd811202ea7fdc6250cb1183604481748c131824272860c839315040e44ff98612084a7fbc32d1feb0d241b44ff386060c241b44ff1855e1da4360c74b0d813fbe29c86410c0d3fb61bb8519072d3cbe79784a49fd70d241b14f6786a63d9a7f4c6070c0a0afc2394fe7857611ca095c18502553f9604480b89fc706540f980229f8f015c7e34fe19df6048a7efc2a303791b7602b802b1f8d198e33186dd073d3f7600a84f49dbb14bc1cfc371073d0e3e1bb838e9cf73b7430b8e7a9fb70dc403183a09fb301540318cd29faf09a41894e738c2639ca7eac04902493f4e0c9853d09e93f4608581249f9f18942524fcd9f9a24cc2ea892a9f9b175c2ed89768d1f01ec34787530ce91ace3a186b29f9715340dd8f0d0e493f263a886ae9f8f0dc41cf807b0dba1d4433947638ec61d9437b4fc58c222ff27e1c1f104753f062238fbf8eb61bee3a586fa9f7b038406d80229f770ddc1e9803f07293ee627a86270b8612927dbc049072917062e085de9f6b0b641708ac29f670cec1ae4fb18eb61d2630c86698cd21d227d7c31d0c593eb6256862a87130dbc1c4439b86e20e6a7d5c68d1f531d4436e4fa7830a3e960bc89ac9f47062c0cf462d8c3e18b27d0cf1912913e7e03380848c57187c3154f9d8c3e0c8c3164f9b8a26177a7ccc107024903061ab8648817b02f400480c09f2f18842f986369f2b0c9c2b886309e0b12dc2b58f049f271894328836d86961922095c1790306275a093c127001604aa1b5c36d05fe0daa7c8c04907213e3e78087128d131d2c3444f8d86aa192a7c5c50f071d3e2627f819e8d2b0de434a4f8788c60e9a7c2c5bf0576182a7c1c6151c613e0602481289eff041c09e464b8c4a192a398c7510e613df6201846b09493dee28e804b07251b6638886d89ef31d4c347469588ca0efc1d346678cce1a527bbc093012a26827bac40b081209027b9c625039214f42a0864a9ee3064c0e44f6f897e1a2a7b6c0e304813dae27585e09ed3038c0f882409ecf038c0ba4f658c4a165c3244f638326150c0e44f61865e0da2340c7430d013d7e2df85de8daf1d4c36b47018eca1c02351c7590d453d7638087650ea91c2638d87089eb719a43824f598e121c6c3614f5789823d5619781689ea71b6438886929df3130477c4f518dae1d4c3934f4f8bae0c8c3174f4d8abe15ea39fc73f0b4d3d2e35c874b0eb53d260f8823c9e8f14cc2ac4f4589b2181a7a1c66d0ebd3d0629c86068e7f1d8c3b287388cd719ac39f4f25864a3c9279fcf010ea93cf619683629e6f0c8479b4f3b816605a279cc195032e0c4a78fc1f1042d28f678f895f04a228f2789c61f1e2519c633886bd055d3cde30f84bb0bae18ba78ac3391e293cd678d835c9e67068c19882109e630c7418c8a3e9e5f043c0b946b78eb21ada796c37b06fa1292795c43b08953ca621d84549e073c0c2d44f278ada0822792c4bb0ada18c2791c31d0636279a790c1f106620c4a78fc25304ae23fa78ec61f05ba175c1ae862d1e371d5c36744398872129278cc17b0306239a78bc16902ca0ccc0944f1584ca0aba789c4bb0c5d3c4628c83949e1f1a34786c7510d2d1b463b7835d0cdf19bc368471d8cc61c7426b4f0b8c7a1dac356c7410d593c2611a87390d571d943554f07820e008a0f2c1a703c93c162d386311e071cec3abc7590ead3c063b287629dff0d8c77ec30105853bee174832b06c53be605a868b866a05a2336c66d0d15) (q (ReplayFast.packedGroup 6 0x100c33bc45d09490a460018ee31de633a414883a907623a8402290948523000c77182911c0a13fc77585210dba19dc33c87290a9a3a062d08e608dbb1b7475d8ef319d2014c02a80511ba238dc6b28151211e3a0233bd0cd1de633a403d86dd21890a4685f82911aca1b748494291808643347308ef319d2014477580031dc614842d0822701de01ec33b86790d661ca412e90750a9a07ec75084fb20220a4477750cf845e41da866c6dd1d763bcc674802b005a3814750851d21930ee414246dd8dba010485f46dd9dd63bcc674805700063b8c290839f1de633a402b86e30cf61b7403d80f91cc11b767798ce9005600b47028ea10a3a0fe41cb40039de633a473080f900050f3628783cd0509000e7798ce900063aec36e83ad1da63a8481f90bf9b523bcc0a58ce88dbb3bac0018ebb1cc21b7429e8e368dbb3bac0018ebb0a4e3bcc67481cf0dba3812853c04920490a160228284a03700b47e3470f83a63a02001c40b000519f6294870e800739847758ef319d235940018e810cfa3c3486481d31c6d19f60018e81219a3bcc6748e6101de014477586730cfa01ec8538d25010e42fc6d490c11d76149c0e9901b1c6d42fe8538d2507523bcc67490cf1d420eb485f8ebaa19f4334287804903b20e4c70283e703fe0272853d0a71d763bcc67490bf9da60f1485f50cd9de633a401581d91c09000e7798ce9000600b40148ea11b52432e81f8ed2a19314a43a850c784f2431a341c50d0ab1000e7308eeb044e3bcc67480ef00a243243398683000543267798ce900f605240a78ed31ba236a41e2903f1d760eb475050c78a0e0682862d0c51d75429e7798ce9214e0eb40228ea0a18b3bcc674840b01da3592861cef302a233a2860cef319d205046e883c51da542fe0a28dd0a14f3bcc67483a9075a429a85ec3451df542ee26984849de73bcc76984d307ae12127a8c3891ea215327e4c05b1f9142ce02d90b2a17303ec042402f805e07fc7d150b7889a0e8a85ac05f054206f2859c08701d6406a858c3471df542be7bc87270a9942b636d8667034142ae031852f0e1d42a6843868c84bf016c111852504bd429e750850f0509429601c8084a14700fc04250a181ee23fa818d0310741427e07b8e60a13b0c2410b509b807e0e4284ccf790341425e0968170a12b0fe41c8509388163aea848c0650109423e15b80e31ec514f62978063044a402211cc2390a7a3dc282ac10720a9032e0988022819309a414940038196000c064508d844e161a845c4e30af1016602c80caa1130d4418942b5856a04f280cc05f2031421e7d48edca10b14141c55033837a40cc1d05083865e059a840c26b022541462999050818f19f434180c6a0b700fc035905a9f2b01ac7ca507f869e05da83ecbcb094941ee0338fcaa0f341d427e80350e4e1b5c1c5506780b6419a83bc525037541d627e854ca0b70e9c26c8394a09f40cc820501780ba405a804d0091db941260838fcaa04f027c01150238ca60daa80fc4bf02c9405e76e852f04464026371869f03753fa61ab81749f9704f47dbc34f02e93e5e2a183a69f2b14d41d34f89820e40227c1c3771f6d3dce2a08fe89e9f016c80d4f3b80da407a782c61f1e093c9e2928fca8e8713e43a14f25864e405a78acf831c2939ce0c98f728ecb0c9c793428586ee0a123acc05120cd1d4e2cf905a8ea3015481e474b86ee409a3a0c06320911cb61b890228e47018c82747218c2239ca38dc18b1f111c6630f8f948e23131c7cb470d89823cea319c61f0c6506760c5819c8337062c0cd41a1831606820afc15502bd0e361b7838c8e170b3c78a41bf831a06fa0dbc18d036d0e861b883a0837706340dd41b9831a06e231cc6210c7118fe310863e8c77188431d46378c4218da37fc61f1e491b4e30f8f4e8c5f187c31743a386e20e8a318c61f0c6118f6310863c8d8b1b4c36246f38e361c62378c71b0dfd1b2e38d86f28cf71b2c33d46658e221992370c7110dc11bb63a086f08dd31d0437446e78e961b9a35cc74b0d7115763ac855c8cc31d6433042fd8eb20bf2082c75902091b263ac86ec892f1d9424b46bd8eca1af233fc7530cfd00163a880048abb1cb42ae44d78e46135a343c72109ad125e38584968cc31c3424b42fd8d920bf2082c6870209001633080048ccb1994002502d8a2640b2820c063208140460c89010833f140c0cf4edd80c63b727c8c3771f2141ce1a38f3c86db18941b64f8b86ee3e2a34ac0730d29172631385c883f306540fc46458c4a1912323c6250c8d19263128648836306440d8439186ee0e421cbc377072d0e9e1bc83a684e3065c138444386fa110a789c3291e250e4e1bb8392a0bb14fc82e40c18c4a03027b1c0751ec53dee1bb8f7a850b0fe41c9421b850a0c4a10ac2150606086a164c3c706f2118c16442878a2a0a1a34fc6cb0d3d41c624c8470a0d314e48344fcb831a08942d08fcaa053148c814506f8a46198a2c0c4c10b0141b623284808df31d6437c506b831a08bc0dd438b86de0e2a0dec18d037940660c68525203141a63208604a05f039c03d41c980e2064c15f81c88003000403d40dd81ba008a387c18d205d1c1622884970e0a1d2c38750678a4a40f2832c4fd0a4216842a6506381ea01ea830c06d02e91cae33d872b0a993e362cb8f8c8e87168c2a644bd897a) (ReplayFast.packedGroup 6 0x40227a9c0371ea545c601b85091f4545be2bb80b89fbb005c7ee4f5387123d4c7d150098a5e40228b6c11d023223828b5c4fd071145a629787508abf157c32085ab0b31459e1dc916587ee3dea28ac515071d458e47c80971251458602a807aa2bf13e42a6515d89760ca43184a1587d628528adc59f20b3089482c867ca297145401f83cf229544ce08e9132a2b32564473809711fd45568aa915711fa09244a95157848a0934484515591ee24741298912a2a71acc12c515180c63c9a8a7c05707413f4e2af8fd2a29b14541e5914b87ee0e4a8a4c29f2081451e82080eb8d3a1b841d1409d810e03ac04e472b80ae168c27c83af0a461caa358cf790d61451602a867ca287020c0f15141832a064c11d513f826604dc011513d869e04e40b9513b89861314589513989ca13642f25137869e04d40b75135816605aa899c4b30bba18cc7df8f2aa263117c252512f8d9e0d722c7c319048a163a7b5c5131ed615ea842c4ab2109090e2cb823f84860c2411f47198956427c38c458f83da08221aac64d0b1e0d52896c5f31e510d561aa8648a257023c08a901ea25302b40b25127811e058a892c4ad0da52c8e2eb8b229e4b07b41238f24822710fc089512383820b1a890c24903da15bc04b8208a1ff43fc3ad511f87c6023288ec4b70c61170e2e18442a17f092485f41098b8a042288dc32b06cd44662f98f139f623c4a88bc6191d4218ea88ac34521ed443e047910e9e8744247a1815ea2270fc424784caa2230cbc887c11502c544362c286388de312a426546bb815a3d5a35ac34505ce0d9a24ac27f0d6a1aec36386f1092a112a885c1ed04920822884c571096e18ca883c4b70e3144161ae910385ea09fa880c5e31d0d43fe37d844a819f0f8c06750fd8bc63b7a86ac4c721a943ee19e863a81af035c11d50f98bae436a80dcc8f08a91cfe39f85a7091e406c39d50f785ce0d8a87ac1a304d60a4a879c4c51b6d1d8e21d85f308961d8c31d50f1866243c2876c0a921d943c613481a3052543be2c2863ca1db028401140cf819e0232875c1a303bd43a61348296a1cf178c73c50e59e6a18ba871c1c50581438613285dd219d33a6259861919d218ba86fc56b21bb0d7478d86309917322c1f650db84ca433e19190cea1b312fc0b350d3866a434a86bc591047943562f9863aa1a712fc3ac50d18eaa1b4a867c27f0d7243363ad862e9e073c0c31550cb83460a52862c0ab02c5430e0d182129647176c59150c180de008a85fc5850e7d19fe26e867ea15f17542eb8a9ea13f1d7c842c6f3099540ce6db85d50ece1d5c7d6502f85b217d46db85d51d75409625986d28e7f1cfc31e501b8d920fc2692c3531a493d2e7a5827e9ff31d9c3ab86d29f2b0a6c783c30d04253bce7fc83629ddf0d2c32883689dd712cc2ea862e9dc717547894ed38ae2283275dc6191d4319a43b44e61868e0da271bc4bf210538162fd863a9ba304bc1574db7868217d431d4d6584ca1b1a692c0d302e933a6334875a991f1c243b64c8b8d961d7a629c75b0cd21872628c5d51da11d6605581688e1f0844347c1f50af119fe27585788bd3070411d43c9897e3d521cac4bf02d1014e029839500c60184645439580a632ac02f8c8e80a7014c02a80571b6d0a46284802e84730f247ca422d80da3c1a114c52f037504260848270805301bc11c40038052103400140e7805603d43478e80818b1114842409b889a0a7c81940518a3a0f2c142402981363bcc6748d6500a200a4750802d0bd201ec3398fa90e1e38dc0018409213d026e0018ef319d200a475083ad018900a6014870f1c6e3bcc6748d6500a23144629809b1a4a3b4c81f8ee301ce381401582291dd601ec1d483f91f2108a627f802b0a4a014433a86731ef23c3438d81a10eb241dc0de8265063e08a411686c70d420822073d01b013737447718029009239848128eef09f63bcc6748d6501ce021c013805100060e541c8851d07ce381404d8675052201ea04dcef319d2009c33f8f79013606840ad8273024d39861d4870f1c6e3bcc6748d651ba23b8c292902f0ce63c343a88e609ba3432c0144da98a1e3e0a014c0291b5117a67758d64805317a47718e610e1e38dc7798ce900523594028800301de419c34e867900f605041d78dd11da63aec29d86948bd33bcc67480290e1e38dc6b28051000614c48608ebb0a5e3984077903d0d3a19e403d83ad1d4216c42f4509f9dba3aea775cef301da33a2387ceeb1dc6430c3874eeb80063bac0624fc7808a0e42775cef319d23bac7508fc70056009c702901b9a4a0fe41cb4fc78a463bcc67483af1cc235940778fc69dd7148c7798ce9075e39846b280ef20353a0627f802e872f1474025839684bb1acc12e4291875e03162048eba80073bac0018ee3052234940628e811c0a3984847c4ff0a421684857802ea05f009c028902e9d033bac0018ee31d02423a849c107051204a2847ced3211e19e43949092a11f423c6e88ef319d2427c02a80571c6e3aec2a186951da5427e0628ef319d20a44692802701e601ea849c0c51dd6000c77185210a9a41d427b8ea10796424a395c72b00f50316062908f1ba1425628e909380960e52062c2911a4a000c7718ef319d20ebc75d8ed3213e3bac34a8543081638dc6b28055045e021c06290cea11f3bcc0a28ce88dbb))) (q (ReplayFast.packedGroup 6 0x3d9c7d2874f030646c292bcfa503062c5278dcf1b1f65495639f8f050b4e03a41788f089f4b3fdc7d25253a21a3a86750861a9f4b0d247d2911b0c5a494a88dc2e92235494e0bc89ba9f4b18b492a925724b20dac16692531ece3e9292cc2e706d5495e0bc8a08a4a70c8c92b8179133e494c17e525782f2272a92ac62d02f2281a929c5d90ea949461a481728c7f0d0431f42fd8ada0bf2906c22f1c2509fe18b827ea39b15b478e505f831a417c0dc422b9e0218848e6822aa3db0c7431845d98646124678085d9092236da7dcc53f1f711a8e08e8f2a8c5b0cbc7fa42fd8bae18b213bc2d104fd081e35182fd04ee081a8d8ca35162e2c5458c920d14e129468d88b3d14a215bc5aa51b1a3da15ac8d851eda3da293a927c40d1fd149362c69194a49710348ca5249867e29c2923c32d06d1491616882ae9acb0cfc6b24aad8bb62d1a547c5d5155917262e48a8f152d172616e82d31591110622085c8a2830d4c071914087fb0ff47965243803202e2920c5dd09660474867523f8b0618da31fc4c70c7d176613285d8a47b0c8c88e523b8322064c0f051bba376093c58a5239807202e291bc12f2465176631085f5045517462e885d909ad48d629a84f4951f0b5c547520786760d0c58c51398b7e44e43034561a40e298c1a08a86846f08dc2b047498eb60b7c3a44eff83820d2477f5233868217ec7f88e04a4633cfc86a522f8a220852916c4bb219d2d4e00d800d01712b7e5a98adf15d12d4e2fa85f916a5478e91291e3017548ae2fa8ebaa45313fc0d0420986320822913c297008e0a52912c011000e02ea910c2d92441488e2ef8042a4430b84564521f8e62161a8f6c5711675122624484548827038c8c485971f1a47b4209905ca32f0ffc2be474fa32e28d412a8b148d8b1b143a7521d832a064c11e5015864e09542b68765202a18b231fc5fb0c7d486e09a80ca84db189c136513589820ccc89a52198b7e3d142ef51c586ae04e48e24dd18bf23742228cc8f08a146a61999185824246122c0c33309821c342c091a92319485e44d889f0045406e26385fb1c0a10ec097901aa42b17d467452138526146c14b40438666048414c804302c548362c2920d200a3992906c56d0b0a398c7a68e648b170d3c2c5518f84d2463a8d3d1a7241a29c2319c4b70ad618ca908c3271dd5483e223849307d948361258247146908ce1a186ab046508ae19f8f010d7a08ac36342fb86960bea8edc26923b508d61a185850469482e2a585a8a41314fc3035207867e0d0c57452058a82181a17dc64f05f5480e24686f9089547ae29891ea8e7f093c1a185850e7d48062fa8618a21b0cfc88641ad866206b48ee51ff866206b48f251fd814602328fdcfbd02e147e60f085b506d52b7e2f98adea2df45bc1085061a0c205ca8fbc331024202c40b151f58eaa3c0470251f39f7a05ba8f8cfbf0c5547be24d8410a3db0f8420851eb8a66192a8f4c5330c0d474e1a190d48e7316142b58f050b4e0bc439c81750d56474a8f3c331035a048414951e580720842783c1af1e0d478e005813ca3c314c42cc51df86923bea871ce551ca21674729458b826a438a2bac5750b153db61a98f6ca3bb02c410851db82720b128ecc12d02e5475e2fa8638a3ab04bc2fd82b080df0d5c03751d3818608d28e8c31d0c5d473e2c6864aa39b124431d4f6d8b223db28e5c30704d63ef40ba510d8bea4432115c22b0c7147260d182148ac315848cc5185834e0a4a17dc58d0c9108c60618230855b065c8d64233a30a08ca115c2fb04560ab28e3c0431ff93c861358f2081bb037c06e51c58c060b12674c5d519d144d60909134a387177c14b51c1823e048401151bf8a36177a8ded13f02e501be739806f02e946ee1258257150546e61868303052946de0b98f2f027946d6400880509e946ce46188c709e946c62b68a42a35f12dc25d89eea35b09ac01151ab8baa18620e1c1c301be08fa8d4c11f004546960b391a502d1469e1258251142d468619d91a0a34b010405d51a382d2059c0208ffca3430ce4531426d84da0c4a8cfc4dd09b2182a10cc219053546760388e72a337006409e5199811607e28cbc25704a2293a8cac3570c95464e2b68630a3230aec0b9518f869e0c4a88ec56b223908661868218a31b0ccc0b3458b866206bc0f882128b1316242c584f4a17f0d0c85f515f8a4a457a8bac4a9089540ce26290328b0300242c050ef868643ba8abc4c31e51141e2839174a267092c8ab50cb864644ca81ec33121950ad608682b48c47016c81e455d8c461572082c157020938161a08e048abf14e42af422980c608a2062c0350189442619391088eb30cd43ac472d80c21cb278ec31d1e39462e2cf8527044e156c2c34e7b9cf6184430a8e789f2f01d47cb501180964042803c1c1200d38162638e04a3130d4c071817686db193c1b651879716129283fc13920fd4616780863d0c72124415386c6a3070c2417f8212a30309347d945e981aa05d21a6c34d0bd145fe1ab8646a18716340604301861a0c0486150c1847a090404490c09e0f0cc47838294a2fb0c747754fd3898205a2159c5131fa50ac615982f5056141de02a9076a2f7019c7bf517988c61822815c513205545de2698654a2eb09ec0d043f787ee15e27a9c5091ea545ce057857884bb03c412e500980c6) (q (ReplayFast.packedGroup 6 0x18c5cf52d3a2924b4c968439b829a2eac8bd844d07354b4e031861518614526601806317b93c560e681d725a64b74185830f0586452478a914925be4b6460652dfa2920a8c61e52dd861605d2969c1cd03ae4b5480c8f0d25ba4b4c8338ba70c2a2e6a96ec30f061607340eb82c325aa3c3496f81b925b94b7e0e681d725aa406496f8bed044a103c62c52df861e0c2c0e681d70586452496c52dda2922f8a96cc61518094066786901917b545261e384651e7540665f890191772189430a8bfd17ee0b242338bf52292182296ac1d703b64b545fc8bf10c2e2fec28d86151ebe2ff296ac72503ae07340ed830b061e157c6038be525aa30a403192d90bd61d047ef82c3177a1a743708fdb089a45ec96dcbb3029a301a96cc1db039a075c392855f25aa30a496c900917c94b660ed8c4725aa30a40e68be50c4e18941128c43206e0a7c7a052d78c52189c0c883770a3a13d296ac1db25aa311c1648c34a5ab076c0e681d706f2301c314862706160c3c0c885eb05864b2427a851b0c263112966c223081e2e8a964cbe505460c44185853b047a310c1128a5f078e30d22afc629094612740c8855f06f24b2428e8fb925994b263148311061618949648bdd1802149483290751812166c29d8f750b314b261bc86290946189c24e819125923ee427a853b25aa185461052d5a0ca185462c52c98a2e146c96485250c2e2faa964c7430c2e313a2afc31106164b2496a855f0477103411d455fa35e157c6018bdd081a405c5cd51af8a4614945f0455f8c5218943a191af0a7216642cd90751836157c61151af8e86189430a8003187a46bc63052d58c52189c0c883770a3a13d429c92cca5a72f74968c61517d94b369668c05181a3eec3088c0aa59b185c96692cf8c2a30f2966cfbb0c2a3172964d2c9180630b48328617182630bc7dd8c26a593148c96487431896189461c91af18b54b2629185a120ca153427d92c90a7a2f7a964c53d25914b2e8a58c36a5932fac7dd8be2a58f30a460c83ad16e94b1627e84fb183d4b0e84a8427072d4b0629786231e1e45c2358c6b104b54afe1008fa2a57b34641d58d1684bf03c412f52bb8402340295ccfa304c31ac41304677899a19da95bd2b7131215c44b552b78ade15b44b652b580c2113c1d152b39e62434c79152ada55a3ada958c40d1db54abe311809d0d021a6a956cce3075a3a6a34bc063044a19f434b825aa0c7009c8314fdb8a5e3f6a955c037218d4aa67d483a2a37b0d248de523784ca48da8e8cfb123a10fa62ea84b70c3e10ec26186f10e261c5437c8757088e18bc31582f307d2125a3a6c7090e9943fe81285dd21fd3bfe1738efe9ed30d4c7b451af8b7245da283c4ad235d1106019850684df09bc22050c1a43a43023b1c4c70ec541560369054819701b406542ad86664704156829a9e0f143478352a788ca0e9a934d2671a7635741128d40a4cf49a49338e0ea54b0c9c31752a39e02474a1d3c073074d4a862a184f4843308641c8529fa51a4a3e660928f19b14a7626c83a6a5370c1c17f82948033006400580baa5270644949478b830a061c3c5529982fa1dda94bc37d09e2139c3038470a52b47040b3528da51a3a441d68eaca52706541095291a51a3304947c3ab19994a361d783b11d152e2e6138b8b16e630dc3958c34a51707e426491df0cb14a26286851105294a1e2628718a50b49f41c8528383f21962940c2e90cb108660258218a4ff19a430d4897895612a444b527d866604840228162895f12bc25488ea8393072423841df8322077a93dd27b0efa09143bc527b84a2092c3f7527989c213bc2bf5277a32a0d5c82e817283f310940fc41df8326077a7cac3311f2909ae135829aa4eb00ec14d431b86360c6418e89a2a1131894134908883f307e432788e58992061c095817d11c949ce2338172a4e314642ef4219866201140248218a4df0c34181829aa4db0e9c2728442a4d712b42558afea35b0ccc79c91ad062549a611382231c59499e1178e54a4cb139426c85de9fa702b47e952639a1a08146ef472b804e03d43955261895a12ac2548b34a387127c20845bf852e16fc8e1522386320c744855213863a33a28e1d2132385479e16c8936a33700448cd41f9830e193c0fc835702e616348ca85eb24b6479c0c28936a3cf0b6409691e705de488c17682aea4471af43a2818512aa46ac4a651e7830a2554674894c8c030c9c67441f986ae05cc7f480db20c23d9c2c691950666189479c925b04d2180415d81310626061c91181f923ce3ef492fc1850f15488e27684db2446032a368c33d0da243522f2c4f109be179292ec34f0bd1496e06a8fe8a4b312243695257a1de495679f911ca45b175c9165207869217a2084c10906252ae61a5911a955b146c2f04a8f951e2ab455c4a8f8bae2a3a8eec2e705d209c28ddc4df0af115862b091b1a49e0302868c1a523b9171615d82ea857b0af42e24fa58fba05fc43445c5821a17123a7ca0902fe2c5a2e2c5c504e115862b0874f03062c623a7c62d0ac205e450545d98bb2434239cc6d11c0915867d2856103062c5a2b0cfa524ae1ce42b0824f1ece481a2b0cfa502561d3c77c91b11ece15ac25b92070ac2161492a4739a4ae3e94095874f1df246c41a78f67240e46ec39c5207830629c239cd2070e7146c60c18afa8e9f) (ReplayFast.packedGroup 6 0x3ee43088c588abb18a4251849d17ea2fec7dc8fc48a8b151427d8bf28a8b19f427d8c130a77102460e44fba022012c188830514c10a2e27c84fb189e459c61741bd97ee19f45cc405980a6189c02c805300020a2c29d81bd0e5219e42a2805500a60004145853b0e4a19f48338c1d173a103c8438c128a8b00b407c9160837b4b1402a867d20ce14940de829f108e15342ae86110b9e00b41b79077049e093410f80550cfa14940de818d22c219d433c86d722d6151482145cf8c4e18946108f411839157662b840d1749151631285db0baa173c34383dd0aba1d9c8868b1d05d22b0229dc52517e60fdc5fd85450e4e1b5c0628bad008e0a240948107028a2ee21fbc62700b10a2e000805307ee14ec292854505162fea2a2c62509f615345fb859b22ee2ffa145c51d0c4e0a2c2f3453b8e5219e439280550a7615140798b848a8b1474864908717e914ee03d8027170a01445fb43f780aa19f4000906725ae0fdc39287290cf2418c2a2853b0d0a299e2068b9e8d0b000402a906f07ed151628e8b932192421c61643f780aa19f496b804b0002014c0ec884707ee14e4625914d18710fde42380550cfa419c96b851d0c52151429d8685000616b41fb4545a5ae15148b38c4a908f168c8af46858c224b5c3138545081a2e9402cc28b1559000602c805303b2017c5ba8be517f201543428c290812102c6218ba30a5219f4077869d1e9e19e400046858a7a405c4238c4280b3014c0ec805f16ea2f9402a8bf915c64b1c61a84091886089433e869b0d0a102c5d180ef00b22ef403984652092052c5d94a6180a2453410b4847881a2e8a029c05300be079a2a7c05f00f60d961d48a6680a72efc02f830506160c3c029854f0a66154416188471dba0d947da48578be63182423c1910a2248d484a8edd110630ca029c1910a2248d45308bbf00a618a431392d709ea215c42383a90ab216ec61948478c4e189442386050272181a423cbe106160c3c1618c310546211c1ea8c2690af0c2c18792c9075a4b3c1618bc3061e0c2c161862510ae2ff42ab88930bea211a5fecedd17dd215e15188570be6413a5e1cbfd17da4b442ab8bc30a7a3162968c2d9108d4b3e96483ad0c4e18943028607089a119c14f8be3209f413c7ed52c998462eee2dd8edc94c32eec5df805300be06445ba8511246a2dbc53092d7259129865b1852f00c62d94188830b0c4a0c3c299853105862df411e8b791fbe0a8c112869d14c21b8485b52c9a46a2dbc5b186270c4a4b245be809b175e4b362338604813714bc03186270c4a181404d8606a5932dbc5b182a3206e0ea42ac85bb16fd48d6314862706f248d28f4c6171875053e0a78bb0a293147431385dea033185c5bd4f158a722de2604c61124ca302a5dfcbbf18024b5c5dd8c070a9e2f7676e8c0e977f017c0f3805f16ce2efc60183ad17ba2fc478a853118113c565f88bdd1e2a302629e8c089e2b2f0c2d78c0e978718a43128599043a40225dfc6290c4e06441bc8bbb180e144491a4bbb80be151c0f34b99984e305c61c853b25ad2b8e1d4909495c30ebc1d88c1294cf4254963484b986a0ebc5b94053861e0c2c160805f0942079c5d3884b0a3e153c298853508f2014c76e8c6080a7014c185830f05822e645338311061608f43128bf517c230b4151822514c1299e188830b047a18945338bb717d20a942278a6115c616145704a678c4a3f7c151869d0dc24ad45df8a61044a2ee2530ca610be6299a5ccc311061608f418782c117e22f745dd8c0318120aa42278b989107308c1d68b7e90970644187830b0582017c0f38511174e18a431392d709ea079c250837908f20c3c18582c11786220c78a884b16fa30c41d68c209097189442582a305522eea78acb6317c20eb45ef4bc386f20c3c18582c10752155c5e18edd17de12841bc84790c4a3184151884b90ae17cc4254edd860a0c2c31283630cad2f0e5ee8bbb18061d04606488389420de423c830f06160b0431288471106224c2fd8c0d17da0a845e14baf96e6309c1d68c16974f189c31291e897330894530405f80be0e82391cc0f0c2a31822afc4291ff616f202fc05f007a0ea47cf830b08df03fc0ba43c3a59e30121cdcc270756305a02fc1d7039a076c185830f25aa3c341cd8c0717ca2fe402f8bbd08de30a41e182c9078e311c16192c9254d11be1cd81db25aa07348438be48787076c1cd8c3480bf017c39182a10cfa30a40db92cd18850e6e1cd83a1861605ca1cdc1cd03ae4b5480c855f0e4e1b5c1cd851f0a4a2e648d7439b839a075c96a90191e1a189c312839b0786419c0de829f174e0e8429f846f0c1d0e867d48f0d0cfa06f414f86270c4a0e8430785391dba30b21d0c44d08ce0e846134ba7a5aa3c3433e81d7174e2e6c604840f210e300a5d3d2d51e1a19f47d48fdf174e31642078edd18610f0e1cd81cd25aa3ea41e1839f17c10f0e0e681d717ba0f0c9684b99839a0de401e86290c4e064496b84f517be146c0d48beb018a3ffc5d543c385922f8a1cdcf1507360f0c82e439b9e2a07340eb92d520323c341cd806325b22e64112840d18592e66031914903720a7c0a68c27175e119c8bd439b839a075c78a92d51f5200f40c8839b17c201745cc86270c4a44f40988fbd09ce18121cdcbe10736452278ac1cd03ae3c5496952d9a0ce)))) (q (q (ReplayFast.packedGroup 6 0x1abc311451f8a3e0de412d8e4d059a0de46f981b306ee3a2c0f0835b0b36142401b85b10b6e3ac4757822504021ac495f451f86f2309c30a83a909da139c26f84f10a3e1d4c07f87a51d6e153c21b91b303023cb426087e28ea70de41bb8e8b04b637cc01b8615001e00746a987531cde07747268ead20ce1a647bc8e810e3634640fd8201104b040405d83ff1d5d1d4e1bc8e4d06f2354c28f825b1be6185411188250ea603c43d24753859a0de40808d1906b607fc43790731011147e1bc854b0a3e3ab2357cf0f1d01096e1bc861503b63ab4726852504b603fc0808d532166346212dc25b06f218540ed8ead1c9a075c7378c2707520d6c12f87a510de03dc1b58d190a9e0ff421b425f86f2309c2d18eb71d5e153c21b83fb1e59096e1bc861503b63ab472681d71cde166c12f83791d5a149412d83791c9a166c1bb8e8b001e007475b85b30b723ac475782250ab6105c2c380bb0e663464397875284b70de42cd8e6f1c9a3ab41ad852503f63adc2d985b91d623abc112855b04b6487c357425f81fe097c6a94a619ca226be1d58e46908f0cb482948239bf20804762474b83fe3472395ceb3075a3a5a342ce47075a393233ac021001e04a2339c52b256918561bb83790c2a4a341d484e709be15641bb83790c2a4a342dd92ac8c2b185433a85bb0ce519d61bb8379255919ce1bc8377251d198e27684e709be13c48d9889f0ad6233230ac4df09ce0ea41bb83792522156466c45e7801e007426a84bf0171173e27691ba8b9b103466e455fa45636da2aec4df09e2177a2a7c37b06fa1344252451b86ee146a2a2cf0f218d14fe2dd85588a77018c11290570cf9147e1d484e709be156228ec4bb1916457228dcc171e5913ee3128f2c87ef168482c425f86b6097a1e5c3cb0202345a1e5ce47039a386c29180e501fe3f246a443b989fe15321cfc2730bc10e761ce80f901e231ba1cecd4101da32ca1c5c3270ada12b431843658a064afa15cc03707150a7629f874a85131c8c62441cf80aa456a0dec611185d0566080816882af189c31285410572181a002c15702b200120d5cc490c22317a0d4c62522ed06363d5856b0f21053e26986250b76195207acae116de0eac5b54053825623944a8817b11dd012e3088b7a804f039461c80ff17422fdc5f185a100b64162000c001004e014c0e58c0302a2012a029c001039e072c025819100a2146c2a181ab03520e8434a805f00a6301a02fd1e91809014e7ff814e80a318a431383792541012e01380010396073c02f86290c4e06445ba8b6716de0de42a1804b09e9009e013805f0002073c5ba81cb16ce189c02886170bbe2dea028c001039e017c0138b7503962d9c025c51b2031009e1cc8001039e017c02983650002073c02980570732012c0c686e30cf603d40138b8d00a230d20c6c04b25ae147c822404b8002073c029805707323064016804b01eb00040e78bf901f2153a025c0570ce63ea40258c470a560e7a062c3050616134c1b18ffa8097015c025844d0739014e000805325ae150406286170c2a452462e40c58002014c96b8541039630246064053875e148c02b8001039603140de8bf11802302c0c681a7034603d4029907481eb00b439387290dae19e48b5807b07ce039407a80ef170e3ff45cd41bd818a00040de8c3b02922f0430a8c5d08ce012a0dec627237d06363138aac818b00040e580c50c2e3002062c00103960ebc29180570cc60312025c6270c4a012a062c52320ea185c029c59b17b9012e2a086048003017c029800100962d8c0c68bdf076206f48d78be305121c9c36b80c48513189483a859b22ee2fba062c04b0002017c5b1818d17be0ec402983f717d603145d58047051204a40838145176d0a2e0239092837b2f8c1fb8beb037a18445f641bd8c4e18940de418d8096014c000818d17c20ddc0c8851d093a18a42518fb917da0fdc107c61117d50636025800117b6017c5b18be30a3a0f2c142916517061cac5f340598c4e1894904404b80b21c94786805f00a6012c5b2800107ee2dec3088b7d16e6063414f82bb053a2d7a0c6c6270c4a45e47a08b6f21562de202cc05f00a6012c312805916d62dcc5bf84d3250213ea02cc05f00a6012c5b280010a4a01645bd8b730c4e18943088b7d16fe06341d58b6f037b14fc2318604831b189c312907520ca166c5bc865705ce3d0202cc3f700a5012e000805900960ebc02a90288097016478687250002012c0c68bf7182e0ec48328c390812309a0c6c1bd212a06341dc8bf4837b459c613418da12a0ea41dc88471855012e02c86990002014c0ec82cd060a12740c883f7037a0ddc025851d25ae0a2c27d83cb229a0144172828905d23dec0b5855d041e06342048539185e1844618418d8b4614940c683110616189411e855f0b9e08942ad8823151626bc5448a650e3e17d42e68f12841f18a4251849d189e30ac7dc8611000506f602983f700b23c34392869d0cf21a6436b8055000218a40de83a9077e2fd46099063108e00b48b58b8918560f9c28b820f0afd06f60de802d076201ec24284d301f22ffa0dec6251826307c3088c231842134c8bc82e70cb1016602a800100a601641d883af037a0fdc2a281a90bce2fcc609867d0a75179e1bb805503221574833867d0b9e102453345cf8c52128c24e8c57185a) (q (ReplayFast.packedGroup 6 0x6346284527830a4a62280c32f06c50f2e0698fe886ef0c7488e427b875209ea1b6c187084a16341b6925e852b0b8c1b3416b919a22b42ea84b3052a21a41bb83cb0c9e23440b585010eaa1d6c78086fb1e56112c45c848d227a36dc4274501852a21a41a488cd115a12cc3698efb10750f2e14a886906ee19541a588cd07961f7427684df09e213ec7f484c102e615e433188ad0bbe1754768847f08ce492a1bec32f21ed0dde14a8869079618b43ee429586ee0d6414a8fa524b61e7a14ac8cd063a0ddc27d84a7052a18bc3ad86690df605ac1bc837d115a3cac45c913d05c2213c0c191ab06721e7c2f583fd08e2149c219848486ef0ddc0c1879e86ef234419e82950a0220ec1ac84df0042005c00784f106ee00744668659063a05ec3ee83331fa622b42ef921722fa3aa43b083810cde0b84443835d0866149a14ac2951199149e280883b06663f4c27684e709be13c4463857904a609348da881f01563c7a28fc3811c95140645688cd0bba12cc0b582dd22fa433c3ad82650df6213c795913d11710f2e28083cb10760b9c42782650a020b341e5883b02d648b44664501919a0f2c41d84bb064205ac369875f0cda057c1a48363065a201404892070f3d05ae280816b0f3e20ec8ef818310d105ae0b58083110e09ee242803082d705ac13d450585d20daa1e5c17b23be21a20b5c11509da137c27883770a0a1e7c0a588ad023a20ec199816b113e058c05583cb0afe330c22285df19cd05ae26080ad02d514160a5850109be13c441d814d030621a446688ad0bbe0ba42ea8cbc84f709ec3ee4501823a22b2218c4c1225110be32e856087fb0c7487243fb86463cd48124301860240f214ac5d5115902fe27684df001e0074217829507f605741fe80bf0afe349c0be83cb919a15c44024295885e13b426f83cb0fd20a542bf87b70ae236aa1e5c3fd02fa0f2a217c89f02fa1f3a14ac3fd1fee0a543ee43fd82fa05ec7fb886887f71f740c281870eee481c3e243cb900a003c00e889f017e025c67e4295830e1f1213dc11911590566796862509ce13c413d81590c0a31842ea88db0be622fa0acc27b187e056423d830500020c3c010800f06ee308c2228bb502520a5431284e709e2175446683cb0c0e0b8c0c388748797189446d830500020c3c14a8c610bea0b9442a41598042003c1bb8c23088a2ed409281590baa223213dc377184614140008305061e0084007827b10660a6c09283cb075205621e5c377184600045ec8037215a0ae21bdc60510ad05661bc8c3306ee0c1400b800f11060564042427b80022f64010800f04e609ec0948bb484c30dec1be8c5f0949097e7c784ca84bb097407980f91a1d097665a80f718c5096e2068f9283b7097420d81db04b5097612e81db086200c442c8889256622346928817049a496c449858508563c1443f425d83b610bc21a825b80621e340c1885883b7076c81181db06d610542a7841b09da137c2bc80311112223443f856b186d076e20d82e903b612fc197867502cd076e01887c90042003c174882d0246045c2f288810bb636720e6c32d1de5031e1a38fc2813312fc26a4031818e185401881db1c06026412e8063039a031c12d83771d363b5404e80870d1a358c786867d2561097606386150062075471941cd8c2a00c40ee81d5013238fc7078063039a1a347868fa920823f7c14f8e591c1e14bc03184e709e242dc30541cd86ee18540188e4703b6377c01b825b1ca614040ee8e3f09be13c486381a1073e395a063c0310752139c26f853e813b08048b8408784024b02018c25b013218541bb83fb0062166c0438e911ab23b14280825f0b663b1c72885270ab6089c8c5826107fa1ccc71483831ef2073495f8df8810f00c41fd825b01320ddc1d58d491d26391c043837701320eac30a80310a460fec6a4825b1d2613e404e8ded018e097470d81d11cd61a440ce827304f2179474b425d8b360ddc72382230c46097434d40c781320eac1bb861500620fec6a4825b1d2602746f6820114c1027629181cd1c8e386c311869b010f1cd48c58e950b663a6a018c6150752005c007808507f6096c04c861506ee03940808a6107963a446ac8ec51a360174018820307d6021c063809c8797026430a837906ee0eac95e8e930796080c2d182151011146e2068e9487fb3b142ad82610b0e38a439981cd0e5e208c2b943fb801e0ea400b901d0c290986293853a84b709841ff825a84c309841fd85b70b723b321fdc37b04b60fec1be84a509da137c1828311000208442bd426184b60fec04c83ab0a35096e12d85cf0b72097e766809907560ddc74d425b8b6e173a04cc61506f2008400783771d16096c71281cd03aa39346f98ead006e147c348868104be039407f81011aa6346404381ff0132056c0ae81251b29097e30a837904b6389472681cd1be607547568261184e0ea412f86af1d5e0804404821507fa10dc2a785e687fb0de461383fc8d5f0ea41bc861504b6389472681d51d5a098412f87a50b9e0ffc07b8d188a3f0de41bb8e8b0a1200dc007801d1d021c6c95f8d1903f62092130c3790c2a096c71281d11cde39340e68df303aa3ab400783a9002e166c04280e5020234641ad81ff04c23a0212dc3790c2a0ea400b800f04b637cc28f8e6f03ba39347568525010a03fc0808d531a32) (ReplayFast.packedGroup 6 0x14c4314862503a62fbc29780631fb61b8c34f81bb043a16c42cc407b987e071c619800117b213fc2a380590622189c182862500f6055c5f780e716fe07f41d58c231f76452c62f8bff18aa084c2d18201045e3d0414f90410d323de40ce85d70bb62932117c00117b22ffc62a820106220c141098bef0616316c11e85bd044a28620fec05900f6055c5f7800117b213fc0e38c33013614e462d915117fd039e02c807b02ae2fbc0e38c330a4600045ec830b0c4a00ac1d7809b09b214e462d80e7229e11348c8860881cf00045ec86290dbe1b847bc87290e360ee40fd859b0b3a15ec62a407b838e30cc291800117b21284630822f16fe00ac02b83af01ce2f1423c844f0e5a2ca436f86e30dc23de433d872917fe3a0438d807b0c220ee40fe901481cf071c619822f16fe0ebc0008bd90056318429184ff0a8e0dc40c5862501ce2fbc0d582a5053e0a24820904f18aa1a6434f85f30bde3de426b8b330ace1c6a152c1c718660ebc0008bd90056148c27f8625054a0afc2fc82b3229e3eac7d142bfa09e17cc56b42b383f6151c0d583af00022f64015852309fe0dc40c585f90be2453c36f86e11ef21c7c39481a10ace0ee41398c550b363daa152c625166617d456a4291948217d451442898c4e3e6a073c1c71866016415b8bff001e0ebc291800117b2151c31380e7077206ac2d085a318b60acc62a40e7875e00045ec805701ce2e5c01585230e4e1c943948f791f5219e438d914f00f607ec100844d01ca31548cd83ff23c508be6308059051207440e38c3317de019c0008bd917fe0a941178c2300ea2e5c8548290845f151c11742a5838e30cc2a383ab045e308a144cc61038e30cc0008bd906220c14185830f09422f1423c844f05122fbc165874105520eac611914b17fe084c62a820114550a260e88058845f3eec0d541c7861605cc8368c3e8277102c0ba40758202429202cc059181e01d45d38c610c26137c62f4075981e189462486170e46486462f405980ea04ec6198f9700b231243918463187d016603a813b1866150c02c830b061e30fc7c392a7058904ee007807503260a24607800117b218a41888627060a0c3c09d8c490a6e13d4286850f0a164a2462f888318aa2ffc10982790402287209dcc0f05122dfc2738075057e1c8a03ac29f181e00045ec828916fe00ac1858625061e2fbc16182c120ba30cc82086991ef2431c62f8c3f0592119c0d0905109fe312202ccc0f00022f641448b7f00560c2c312830f00b20a7c03a81c717de0b0409d80731866410434c8f79218e317c82882c9245231220e3c1c500b101d6185830f058601c41624059981e0a245bf86290c4e128402c807500e230cc5e2822f18c211e4152844f159e071c44183af1fba143c624422f8c4e18949024059871231841178059186508be5f7852f07123184607800117b20a245bf802b0c4e189461f84ed18be431c3468f0d045242d45e2806d08ce2ea4307822f0a72316a276c62524310e265f7804f181e00045ec828916fe00ac1518fdf0d323de48638c5f09da01cc6198389206d13b6607828916fe139e0a48bc487133c444414289987e0a241c481d50c4e0c2c312830f05860b0429992cc89bf189c26f43898512189c1c484df8a1a177a1c4cba718c2303c3098c5e8513303c14482c980022f6413982790bc6317a144cc49187e0a241648c330a4600045ec84ff17fe137c7dd8c23006e0eac0d086931ef21b6439383890a9a1d0c1f3859b2056315226fcc49181e185c62f44cf80763e7a1f4cb23215e2a8a1bcc10b1e5e0bfc0b343038696192a13dc329012e3d0a0edc30d06060a4a0c6c00f014e409a0b5c6fb0ddd003e00784e702d5005e2ea84b30ec5003e00b800f0f1505662f59156817f15ac7784017884a137c00b816b02b213c42ef80be82b3076c00784cf09f6195a05fc1db099a056200bc4c904f6003c20f818710b1003e9038527069216dc00b84e702d602fc0b9800f0f6246541f484670a75003e2db8527002e13b426f8579001e1dfc3d2818d09ce02fc31a8590801f003c19683788a4f003c273816b1df2149a2dbc4e70b6d164632a85851dd90de62c8907286db131487740bb9a8648347324031868e3d22010c0ab0421005e212801709ce44f420e816b090600c405d401789ce05ac1b683790042005c1a48173027a10742429296803b097c879400fa40e003c27385ce801f0074212800e803b139c13d816b001e107405d400f89ce003c316865509f63fa4260801d0bc919d61978fea817706143c6401d801e007407e80ba89cf076c26984e68abb0c442ae44e783b6133426f84f10bbe056205fc0bf02d61084273463d896610ec08e90fe84c30d3c0b9415982b209822f2d001208d16461a4802109e2153c0f885e4817f139c1b680bf0b2221f421281890f61164626280bf0c7a225c26584e70b061c4c7808590817f139c2d9863d09920084007867505fe02fa33ac4e70b663fd205fc32f1fc202fa1f4c7950f561e641f487908c2b332c30a8cd68cc713f401b8f508c7b105c27345918c7a0cf41a18591102918561d58ce48bcf421c346809c8bcb477418945cf8b9e05f40b545cf8eee16de0c2816a8ae70cb4777455d8002084a2a7c00106220c1410944e789ce13b49278f670b3114ee3ca87a509da137c2bc855d0f56))) (q (q (ReplayFast.packedGroup 6 0x13d2011c00f0045017e32a856080b33c644a48179139d00a6918917c804f016401380c50051014625990fe805300a4013862901ce064c02883c300be0a7407e405181ea039c0c98029004e305c07e805101361c9c5fb9065081230e204dc001179a00dc27f8f7922e2068404d8513186e08045fb40fd8c4e18942508f73078503d6013802901ce03d42e5805e81eb064c0008bcd187613fc07a839b182e014420480370816144c61c8ba1186e14842ce855b01fa1ccc7bc92bf17ed03f68468bf681eb003c0c986290c4e146427a85410785039e01380010052151c0f0409b980a09e461d407180e2026c50f856b1449026e2b8856d154d01c65548a270ade2af2014c059004e2eec01440698a1616d42bd4029804e4b6c014800103c20c2c01d806908de0212014c00103d1009e02c814f004e01c4614802916ea2fe496e80ff00ca00045e78075010a07445c6803f17ca07fc60c806322e21a34786867d081a310a014cbf900022f3c0158c350352134c2cd85b91ff603e462083590402140c95c4027829e0004014802700ee078a013c02700e30c2c09d404b87f23ff2013c059056601c40de802900020c44185804b013603d411e802716fa2fb45eb8c3d18b206ec031822509a616841fb8a1703121a5a013c059009601c41598029013603d40a7862501ce18240ab846710960e6c07e802700ce428a0abc4a1217611ca07ac6270c4a12842d981a9187a3d047f39068813730c431280e70c120c2c9398c26809701641598071037a00a48d7800106220c2c312804b013603d45e584ff02ae066c2d985b9047a30b4615855b044a286c3f885f50bda417a0cdc1a9184d055e0008bcb040207fc6158b890b72465a07ac5eb0566016425080f5033603f60008bcd0402055a07ac059056600a404d81bd235e000407e8bcd0c2203d207ec059056600a404d81bd000206a4269859b0b663fec07e83590d2e2f4a0dec3050aba08bc2dc81a9073506ee250820102ae066e0d484d30b72120c0cd847900ce01d20abd2cb073503f61d58059056600a404d91af0a96184407a81a909a616cc7fd83590d2e315c1448c1c81eb128c182849d09420e6c61d803f0a32429c1c8828502ce2ec41f3918700664abc07b815d174203fc46e409b97c20eac5ef8289041d01c61598029029e01640008311060a0c2c03881bb01fa026c5e3817302ea019c07f8075042203d45c140fd80020c44182830b179605cc0ba806701fe01d41088b8901eb07fc850409b80c617ac01491af0566016400086250942026c2fa85f91fb62cac37186e108e21a7c39481a90cfa166c2d983b917a5026e2f5805900520c14185849d0c4a0c3c15f904f059617cc033807505ce05a47fd865715ea10d478c4071800201c45b18b6116fa2dbc27f809b22a23c52038c00100e203f407a84ff09fa13e45e4914b17a103f6000862706162f1c0b98067057601d47f78b83211e2fa207ac0010946127425080f520fa026c8a8853917a503d6313830b01ea05cc03382bb00ea3fbc5c4908f185903d6185809b22a214e40b9817500ce07f45c990a9005d01c6000830b17da2f5c618806309fe05d4793840d18b100a6159805902ae074407e807116fa012c0ab8b7d00022d84185817302ea0adc0148b790b42423c5ae80f5038e0a1c5b540f580020c441828625042608ec148407180b203f40e8815701ea01c207ec15706220c2c2508f971eea3d8c15b82e708ea134c7fd407180b2055c1858173056e01c485d8625094211c45958acf0bea30f2038c305093a0c2c0b982b700e211347bf816702ea00a415980f900b2053c0e882cd0c4a06f47fd865509060ba42dc82b901fa2e2a15cc92712c648dc49c41bd8c4a134c61c85a1037a108c329895e837b195c21a8fa081eb0ebc07a8c31051206f2025c0f50512012a159c059056612145fb42b389a62fda152c2e90bc50a263139270847700045b0820116ed066e000823b03362f4211dc20103fe2e42117c00106220c1410882870ab907f601c90b8838f2de40008b61006e13f4314852120ca198c39383e70dae3de415c9171034207ec2bf85130bb62dea0ddc00103c5053e0e9814e8337080c5c0414f861604ec0a7405580aa08048ad414f80b2053c02c862906220c2c312819b0b5e14c411d8598833701640cd862503ba30e42dd8655082a3e2c5d78be30a7a2fda0cdc19b17c230c42968001179618a418883050c4a07745b78bf5005601540e38c2b0a0608047d1868d1e1a06ec33e821d185a16bc8f041c78a1616d42bd857907fe08420cdcba701cf0aec1d0407b8a5e018c8a3405980f631240e38c3300b21284144819b02ae2e9c0fe8bef057614bc073847283370a2403d8c49038e30cc02c84a118c214ac11781d308e22fbc073c1c71866018c073807b189201640008bd903ba2dfc4418bff0056143c81f8285176a2e5c0ff819b25521a320cdc00117b2189c220819b073e317a144c44d045f120461f41fd8c4e1894299860481cf01ec624805903fa003c0e38c3300f6312407386290c4e18941178c5b0a622ffc14484f5111e1134313862506f50a260008bd90a1e142c61185e718a908be0e38c330a7a2ffa073c07b1892071c619805901ce316c11786e30d3e074c5f780630cfa2ffa117cfdb03fb074c5f740e780f631240e38c3300b2) (ReplayFast.packedGroup 6 0xcd42dc9292843b13e43c340c7843a031c435858f0f0d0cde19b859d0b610cde19b859d85fe17a219bc191032a008412584e9032613cc949821107fe158c2da859d066e0d3c00a87c110f221c4421860722ba17d43aa8f010c72089411380d51a7916760c9819102ea0da607d81e284970cb4949824b069216e41b4424b865a4a4c2b185bd0b6213b42db824b22ba1d547808179222a1e842ce87ac816f02dc6b482231c7516f60ca81970c4a0d2c18945b789f61e9c12788d284971dcc27d824f0fbd031e125824d0f4100c610e8193001a06540c880310b2a0cb4063854f004e08447f283a907ce10042078193032216dc8048bc71ea62f7a2dbcbcb1ea6304a010c335004116ce03487f71ece077c93d8187086a14fa2d8c4ef09c206540c8821122e64a4a2a1c54300d1167688687848b330614432422b8bea08aa2cac3470a85163e12b824f1021162604a858e858718141614567905200560bd83590326065400a819703221f9418e82e10b121fac19e85950faa435436885f30ed219a430c861b0b96159c2a384f90f7a1dcc69287b9048a1ecc1988f33207a078c14d82e501f63dfc0b845958b121fac3f282e1063a1f4467485f5227a1efa2c4c35906ae13e42c445938c9a430a2c8c0d51f9516262f487728b03060c0c3879a8abb099492045418bf218620a0cce31b9a05046d0453f9002091440d40d7832606541a980d68a4b13a42708193001a00540c880850ab2078a1ffc62506ae3ce217bc3ff05ee20ba273c467090511d623a84e70ef2094c3d044758f0e21ac12a87f683bf077c3f7881104a620820efc1df0fee093440341df848a09244354181840218c205bc5830176089c1128d3e80d30d2427084f3016e18941828efb0bc206040ef83690caa166c1fb8027075213bc0c9819117aa2fac5fd81ff04022e54627927900d20f9c2008c45183e149433141df816e0c141b481811df6138405b84ef0ca615ec0ef84150a81077e27084f30bc20fdc62741819df6138427980b70bc213bc405847518be0604329857b100e313c2b584150ff5060677d84e109e602dc2f08475101618944078c5f004e1fcc4008655095a13142ab86d324761d541738f011b6e1fd2080c5411016201c2b587fa816f1384279818103be14fc79c832b065e1784006819100360fdc2378101016d14fe0ca819706260cbc3d9853f02f2108c3bc45418a82234c2b788a28a8315c42b688a088df11bc10282031bc511be68182011a21077e0c081df0a820cbc19584e1001a007c27981911fc2178423784750aba35ec1008d848abb1574100814b194d15760a58cb688df06447338e0b08de36ba2a0c1df06d111be100846e83bf06540cb831306c2077a29fc7b302fa20020c0cf3906560cbc0c0920709c2003400f84f30322006c05b87730f021de47f085e10a4e045c67d8d7903fe360a284cde91c8207fc68a43cf9b12369c13c8d7683033ce4197800d0036039405b832b0326005400f81910302150412e8de11c220f3c72485090a7e39742928fe1010a36042ae83a9006514fe27484e107b2077429f836a879f003400a83cf0109150627784e10b01060679c832b065e1504006801b01ca02dc27784e1030216062bd841724f1060607880f719ea10340c980f71a12065411e8d21044a206c0c087b88a83003400d80e5016e138427985e10aba16242c080f71a4610842a0458989de1384210857a8b03157427084f30bc2003400d80e5016e343c72f854108ea025404884290f95157627084f30bc2003400d80e5016e13bc2cd857b0aba343c72f847501221ef42b3c5d70fc9157627784e10b3615ec27985e101ee095423a8d228a9b23242b688008a8706540cb832d0625150641e85d711a514ee41b85d71191149e3d385d70f011486290818702fa1f02290c7d902f62192281c50319720534640450382a2052c6c344ff89fe05140a58d6c89ff320409f8c9089f70cb400681950322006c8b7929285ef045c3e842098eba1d84352866f04120bdc1ae44f9830605e43e044f5905221ac91e885a89e304b491944ed89de138477c83350af24a4a273c25104ae201a26fc5fb07850ffe08c811d0f790fde1ff83f7107d0ffe2eb83fe88eb1fcc2eb880a88df1fcc08b87b287ff176c45843f78baa20ba1e1c26524890e864c385f512810e7e73a86131da10e6e95b8901121215ac485413b8482487406e400180020c442ae82110b5604ea165c61f0966198215cc2cb15ca0ae40c38aca871303540b8437b86ae3fa40a783e11e5d0c3e1a982ac85970ae456582cb0306250a165c2b91596434c5168aeb15ba0b8418c917d0ec234943378a65059309147d942c5822a4632160c5db0ec50ae642882bf05722b9215fc32f097e0e5415b8166857306149038942856f49441449002856719441a58646855b05d40078172853b175c16e91d0852316542c9809a85130224020800e850f05d417f8168806700cc2a690790e4e047484c423b8c4a0d5c797422d8876130c229400f801e08b2117c00f2379083e007929483fb003c15641c7801e46b20dec00f238106ee007921a8353003c8fd419b801e16020c4c00f23e5055e00791ca829f003c7de40dd801e037209dc00f218103fe007858881fb003c89f40f5801e43b2073c00f20a9032e00780ca818b003c7f1409b801e)) (q (ReplayFast.packedGroup 6 0x349486988b310321ff418e84ec845708ac0c182910f5108ae22d80e5097e12c419e836f06ea0a44270913d1a4a0b8418c8853104e09141ae86cd0d9e08ac37c826508920b14420445b8522116a1fbc3f709ce0a4445e44ed848a3cd4883439187220e3c003929c89d322bc14888d489c3116c270880c89cf0fdc45444e1a1a61ea21ffc3ff02f61f9c27384e1096222ca273c3ff02f61f9c25f86eb0dea3c0435484e7101a15bc18c84e9050e3d9c06a88270b121ea2274c80d011e442c7b3882689cf12fc19a8f6f0146059c05881950326209c1ab834f11b2443442944e186de0dcc1f683ef0ade023c7b7880c8767152c1d944758ad611d2241c4091d4d11d61b783730a39116e0bd87e688a30a44454444791b210ae14888b4884f12fc19a8f6f080306ec0b343ff863a12dc1bc43f7867a0dee1ba83710be64354263845086f30dbc1b9856b1916447210ec21d0e06114a1b4c89922121ffa1afd1070ae21d7437683f2861f0dbc1ba878910c20c3c3e190d30ff221cc25983270baa3f04775430f90e60b0c43042f78e061be422442c389760dbc1ba8ee30baa3f0215fc37506e217cc22d42b7897612dc3e642ad8ad64572148c36f06ea17542598fc122f90a262ea84b3088d092e1958fd6847b09a417291a90b160032117c22f1d3e0eb475c422f87620ebc747421d86e60dd433041258082490c092421381ea05ca107c4ad1ff243ca0fec345200e448c0e0830d0bd648fc11e41df86f212920dec1bd022e04744f041bd936a046454f41b780ca01d200dc22300b606da000c001003506ee000828883530004148419b80020dea0cac001061d064e00082ac8323000415b418d80020afa0c4c0010319003e000800e83030004117414f800248d2091c001041d03fe00081fc81fb00040de40f5800206ea073c00103510376000819a81af00040c440cb8002053a04dc00101b9020e00080fe80d3000407e4023800203d2010c00101cd007e00080ca802b000404d400d8046000600680830246007c92d801501ae000403484c90cb20004438925d064e12b443c84e909e60644303884321e617d43b38e0d0eae060200fc123010600342648015032a064401084ef09c2064c00f83331fa615fc73185ed0bdd007e27084f30bc2007c73341938992005427084f30cb2197c1ff903503260ccc2f0801f03be48ec175913d0906395a0efc4c90b5e46542738e56803f061c00f88708247020c264800d002a092a080c3431e15020e00680150106040443281230c1e1e6a091c1950322008406b8122820300340808015032a064401080d7086a077a0c9c1930322155c8a14101801a005421084ed08e9020e00680830842003400a84ed0202195c92d841b0a49040627084ef0af6398c080842b084e1492041c01509de138404184ed0af615340cbc65f1cc5020e00a81930322065c2ab81e30106092a0cbc4851cb6092c92d865880d3091403441238a7e2192034c1871021007e2eb8828802b138403484f309da005417485e103f6000400f83f71ccd007e27084f30bc206540c880690042194c1af85bd17f614ec0c28526802b01a41969293032606448fc400d802a06540c88197043a01a4302832d09f607ec1098b5307ce100416182e90a4a0ea427084f30bc2003400f812303220bdc1fb8d791ea63642161c015032e0874034832d1fd5065e0c98191032e01a430283490a860cb47fb854f0b62400c2da8368832f005443887c10652185c0cb884305b221c492d88790bea33a442f419789d2064c279819724b60d3c89e82e50585185e43887c109c2003400f84f31052178409182df0bae045c6c5925d05d507e60fc90c28c1f09440004605832a064482580688bdb061c2f645ef8fee21c42b8885a8bdb232440085711135179e1998fd28bcb16748958208815b02b426080d5050d173e92d865a8a9b153446145bd866a3ce22dbc4ad213e40922d9c75b0ec21ae433791048b3b0b7418e8f1d1f3a0bd47a545998be63a8486a459583ce00f40f0458f8b7240aa2c0c4ad0bae3ec436945678016001c09e452189a60f54241427b897209ea27cc2d1246d13d615c89cc840f0c7c103433785a63aea17ed061236d08ce310823284eb466c8f142198a2a0862107c333041d087e18f82fc82af094c8e640c785b2374205cc50b1e0d00c60cb8156803705cc0738fe88003031c2d98193032a00c400082ff065a0cd486b821e800300340ca801f0322084400d80ab017200043be81850842206a05cc1950322084400d80ab017220440c1877c849716042cc8786817306547b6401ba52615dc0ca81910422003400d80b90496035c10f424b801a007c12580019cc20d1c000859484971ee40be881b0443194c7fb4031818e16cc276824b0b62088401887b902f21df2018c4ed0061092e276832d0443450410fc0151021031e2d98193032a06441258337018e008427c801510d61f040aa85b110e20c54198861f0976159c2908215011e02bc42d84f50ad61d543af8e391c0e19b410f822102be09d4363452190e206440ca80210f8221ac27784e10ac615e48ae87551e0210ac432925b06da21e227cc191032a16cc0638021049614842d98435018f092c27c8787018e10842cc44f98496031c2108580866f092c19b80c70b1e13e400a458f84960cdc063821d09f3) (ReplayFast.packedGroup 6 0x22dc46084ad08a2218c1a5906111520a242ea82c50df620d43ad80dd1f5a0da444c856b108e22ea148c2b705220d7c0c287ae86bf481c215887a85230adc1de925b095a0dbc1b990351fd20a44047808900d202cc058878f06be1dea148cfe9206a04cc89e80cb095a0dc4823816306660a441e9c18710c10a4614882c510550dc61b78371022a012409085e307a6175474b84651d190f4e4248831078f0b7c87c43bd830a0ada1ddd1f701950ed61ab860323b50ece323864b0b1a197a15bc22b119e0adc11583b305f623121d9c22b076612cc45543b3845622ac11582890baa1bec3ad92a50c56200c2b58ef911390e5e88382451e350dee21f8133023e420210ec21d0456061c3ed421d845608743ed437986de0dcc26587190e2a1dec3648335224e0fba15bc2b711550c5611584ad096e2272187c0cd02e10be61b7837306bd03462b883f30dde1bec14440cd81a20334006416f86a6026c0b742f789660b1215fc0d1226d08760c284e082d705ac10e8185030e21849038792845b17cc279421d82d608ac455416b84560dd41b882bf0c42131c11687db05f2232c259816b0f3a0bdc0c18867069205cc0968453043a1c1c18a86e9076a22120b5c22b061e227446584b302d612741bc82c510710de61cb836f06ea0ccc93e92851fda0de437b8449022a0a6c0b18307061a027c83081c686f3131c1ba83710e02125c2298145062905ae259822b06de0dd41b98759100615c48658839066646340b48115011e11240b583f2861f08ac46584c1061e1e747e983330c7a20e2187c22b119612cc263836f06ea0dc40c1886721060d2408a84490dee1c048ec845285f308ac11682bf089a0c3c1bd8379098e18841b78375092e087437b82f886f708ac1b78371182a30445b483c708f90c3e115822d057e0c3c1bcc4b311950c3e26382f786de0dd41b8814502960bdc229422d857e1134115836f06e20c3c1bc8c15182211f41e3822d16d10de615f830f089a08ac1b8837908fa309482d822d16e10de615f830f06e20c54116c4a906de0dd41b8814502960bdc1164315862a30941e98b6c862b0eec1de8b70861f12a41d942c3a40e1ea215fc22b057e0b0c4678185030e0c3a161c22b05860c543ed81870f850c5681a812d06e20dd48bf85eb08ae1c0c3ab86f904560dbc18a90c310ce232c2b088c509660c743ce8449223a227408a8430862b06140c38524858740d4096837106ea45fc2f584570e061be418a81850c5a496c3ba42bf84560b0c46787db206a3fa403682bf0c9e0c5446588c50df612cc16285d50eb620e431580dd0ad6227215fc22b10ce060c15f431584560a2446542c3830a061c161830f8f5e481c43d42f9827e1122161c4a909860dc481a812d045a3d6c38b84ca857f496c3ce42b784560a44433422b85860adc11582bf05f21fb425f83c92106023c08a84fb06de0dd41b9831485870adc16182f989de08aa161c22b240e05e43d742b7857e0adc1618155096a08ac928812d06f10b0e20a822b06f60b0c0c687cc85870b0c15b84c705f21bac380822b06ea0dc418742f985f208ac1b7837307da0fbc2b18571011e0f243da832d213a491a1bdc37b04550c3e23a845285870afc25884b308b50ade15b82c30a4e1f5a161c2bf056e0b0a17cc2bf056e149c2748527061e0afc27687e709660be2276c527061e0afc25a82f8861f08ac32882bf0836224446c87ed09da3b8c28e830e8a4f0634115437b831a1f9a17cc3b305f20dea274c7d705870b0c45e422b84560adc43184e90f86055415f84b502320dbc1ba84490dee125c43d81790a4b496c3c4449786ea0dcc31084c7092d13a615f822b06de0dd429284e90e061be422484b310e513a615b822b10c6149c43d84c706ea0dc4229812d025e13a2293c525057e0adc115886306de0dd41b88357206a3fa4096842710e61fe4259832708921bdc37d87010eb6115c2f591cf232621b2292c4bf057e08ac08a811d231a20aa28ec7570dc90afe11582bf10c113ee20a88a6857f0afc45a84ef9f260ede2069002857f0edc27d84ef056e49440c6812d0fae0afc7ad87691ece474c3dd44fb84562182279c2df0c3113be15b84c7031a1f5a274c26110890ede1158861076e131c0aa841b24a204b41bc82bf09761c1c7ad86e90ed2222c27483b50f5113a669291d3104d11d60969250876f0adc45443b38c420dd41b88373098e17cc38243798c42131c10e431589620fbc0b58448861f0dbc1b883b285130dbc1ba8288856f0adc0c6822b061e1084115841510ba0adc436887304563d9c40984bf096e0de479283b7062a1fe4415839502ce47dc051811f00d2039a1dbc32306f10ade23a817908ea105415b841b0f8e1f3421087e1076e15ac3f343b78a960dbc1b8837307da1bbc36486e70e760edc07c920a88eb105427484230f1e1dd423a87a889db194c32888d689d3108421187a289cf152c88685f505b23a82270c775240e1f0a15bc2b70fce12e4452421d86ea0dc410e445b882a2292115c22b082a229420a822b05222252223d1eb0ab1103e7f4840f24ed0ffe034817087ef009c2524195866a3dbc051816701620652162c36f06ea40942ee8fc0845708ac22382c521860ffc32684e8876b0dbc1b8807907690b161ff84e884570cf41fb822b05c205ec0c187d30f26))))) (q (q (q (ReplayFast.packedGroup 6 0xeee4a1827d12610dbe4bc894704fa24d219bc34902e604b4801913d066e25141a081b512660b441b74337869205cc0998ef924c2400c19b83bb0196491c05881a507f716e410a43bb8776245c4b2892b12ea0c8c92a836c877713142db83bb121d0fce49d827d12510eee26285b7023624c21b7c26507e50cde0da9002855706140028187227a24dc1558955129a09f40da8924855744f449b817502e20c244a6833700d247dc4aa892504fb0b442ae41ef86f647dc07380cb026e01a40628336836b0dec1dd411b84be0db2002cf67227a2394196834902e63bec1b1812d059a06140fd84af02fa237c3b888e311c20cfc13283f311ea211c47888f30c3e1b4c2eb83230b021d543ad90cf0bee17c435e86b90cd2046c155827d0c3a06d42a4871b0d1a00141b781ef0d8d0fce2fa8ff121e50fbe2f58efe87a7160c8e143c3816200321decf6714dd0df623f8e5a84ff176c08e827e86f302947ab419b898218940cd437386ae17ac1d943698b86129218ac31506e506560ca81b106d2065409d81b102f2063450141958326060c0d840d1897e0652002c0d100090dd606885d086e70344343437181a2135a1b7c0d10e390c560688664856b030c84b4241866a084a0c9c193048206c40bc813b084204ec15a841502750ad650081b113da400c06182b5140a0c54136c58504d90ad680180c31f2619442c1826d1eca26aa136c56b049e3c142d382f105da3c22120c193036205e44ea41ad9f8e3e4480f41939ece04ec0c681b114de064c0c681ad14663c942148af8840f0ccc10941ad831a12fc19a8ef902ce084c57c81150b262b1c25b8b130bea2c0c16c85d52356157c9018746832704ec0c68a6f03620634587819314663c9420a8af88327063425f83351df21a2c0b38af9011e028c05884b70ad6064c39f8357162504ee11b82b5027606c2091c7570c3e47b40918fae8277060c58641238916081a06fc33f0785020e0f8833506a615d413681ad0106090409d80df01b2048c790436983062c4219bc3e323f9048e24e8122862b3d9c4d542c5823a367215ac23716a20d240d8817302ea2d0c23f85d51df62acc2f1811d1cae367407b81bb1a3d0a4616f8580846f06140d8422b8baa3c0a0d8c97f0362253c11b817b11da12fc1158357206a3fa48308427120a0a4449f859323360ce416a897d0246094c49683fb12e10a4611b81b1129e05ec476822b1fd240d4213890506ae0c7410982c5066625f4170892d04a615b410f85d70bc908ae0d8894f02f623b418e823713020b84115892d0bae0a4449f85f5053b0cdc6db848705390a4611b81b1129e0c740bd88ed13020b84115892d069e05d40b98427120a0a442eb81b1129e0cf411b824507fa12dc20a8966842712fc1ca81670082084a115c4bf066646341ca8971024233a41158213869e183410941b1846e0ad4777832b125a19441b58573120a0bdc476897f1f260acc29c834b022e175c801925120c23e1415d919f0ace3dfc2108f4d036240342378da6856b08dc0c688ed12fe0ca425d8237056a24148ef892d022e0b7c79b85d7245a1d6c3af82650d7219b449f828102be10840cc808f040a07fc17385091ed6390a15ac8ed06920cb41b182cd056a24b408b922d04ca0b9c49f42b591da0d241968363059a260419490bd127e17d46748970846f25ec1b48315069625fc1b788ed065e1404829897d059a0cbc1a5862512f63fa481a906112e20ad41898371120a08dc19391950bd633a21b8c5d5095a3be44b3856b0c561d6c33491ab0bd6492a1b7c17d12f50c564bd831506d3061c4a74315862a26021afc5f51cb10c564bd817d11da0c54482897f06d20d7c49643699df2259c26290bd127e43cc842876c862b0c54496897f02fa23b41afc20f127e0d461a2837c862b25fc19390bd127e25c477582f99e7e43ca17bc32f1ddd0b1632683550852192448c89670b5a09142b88e6285233d9c48c42898ca23d92115c5f5127d08761a88603076505ae28c838e81a303440be80d1045605ac0bd886682ef07dc07a416b8456034490381790f39037632f8560816701a40bb40a5814a02cc006400186ae0002068c16b043a0a2406880dd05210b0e19a90c481bb0b0c16284c5030a481c1a4900302e61e4c09982f70f06037409080ca81bb0d24830879305ee1e0c06e878f095a0de2162c2c307a60bdc0c3818510561e24199837b1fa62174162816902c6126c0908374858b12b404780ab05f21fe2161c4c5058a226445484ad06de0dcc16184cb0e2a1b2437c83ef056e0d7a162c2c50d760b0a162c1850f2d0b0e0c3886285230b0c14880d085870b0c068c289043a05ac11588b704560dbc1b988cb06d2219c19782c51006400c1a48173115612cc903879d062a059c82384c1011e034444e4315896608ac1b78373022a06ec1af8f570dfa22743768571012a0fca162c22b06d2219c465822b20060d240b988ab02663be418a822b058a0eec41c43698456232c0c183690f3a349440e837110060cd405587591156058c24d82f71072047c8fb8375819a0c3c0ba8069061202321b8c31d067a08ac122835d0d9e1d5c88380ad11390da611582d5227a21321afc36f06ea12cc2244289843a05ac1158289119605ac10e828905220b0e0c38872856f023c8884291830a0b0a144c22b0522) (q (ReplayFast.packedGroup 6 0x28e438c8b1c809f44ec5898389025a17a417f925d159a035425584cb0e2a1d5c37c87130e0221dc05582cb163a058c585849307ba0f7c2b5911d0c560454824915708920bbc2e9804f0bfa041418a42cb8eae2c74585911d08760b2a15cc101084a12ac00e84c5240e497415c83bd09961c4c780836d1c0a0fb21dec3bd098a12ac08d42b985722c3c70285fb025e1da47ad8f29160d0fee1a480ab208e41841f9cf7f02e50fb67b38a5c856f05c48bd810284bf17cc1484101803a481c89d817d13ba00740be89d5020207f67b389a6820312ac12f91d281b317e430040a78692140431680ab208e05cc14583fa80df05f40c288e8803b3d9c00e404385ce07f200cc01902510076037801d008614fc31a817d030a245447482fb07e5010e00e806f0a7e0fb419782fb0086061448f891d01b2245a021c06f003a14fc1f6800505f615f4801913d06964184739832f095606141cd851303da029c4a2833f0952036c08080fd0a320ba40d380390526010c0f2850d0b81040616c89771266178c7e6831f04ca047424a40a780de007429f800507da0cbc17d81850a260e6c1a581730266400c19391070eba19ac15b8249014e040490580d90b52160c047895b0a8e192c82383a50952119c09083fc856f441c3ae86ed0eb61bec15b89748a27242c48480d912050fb617c817d030a001446e9003069605cc25588f30ae2441c3ae86ed0cd60bec25488f10492029c90587190b52160c473848f0a8e192c04083a507da119c1bf83da892b313424a41018a921a9c885401d820200740be818513ea25bc04f913d16822aac56d827d166d040600e853f227a13140c2893b12da40bc4b2401d8a8201bc00e81010a9a400c89e8349030a481c002898d0a260e6c4bc89470ebe152413e808f126a1464254454d898a44f41a48185240e00141cd854d217e3bec0e4454d800a13144c487191211152625586f30d96444a080c01d00de05f40c290030186481c00288f111ba23d42c281ed0492131408045418a7e00140c2892111ee247c89e8571122240cc48b42f982fa061446f41c9921623ec47c827d12050076037913d003a15040be8185240e18b417c401d80de15242a084c9030a44f40e4801d12f226344a3827d251624d200ec4ab0a9a00744a2454d898a1c64481902f11f507261a481730266418480180cd0312411c7aa807f008e126421985bb090a07240f142b78baa15c42558719091e12341f882b722e915262a0806f02fa061489e920705f323d447188dd05f223ca2a1c4c504be18da2a0c0050a7f481c03740339a3233dc6808d071a36345c29783ab006514762b78ed287e714744b5896f03da09241a5896d0a3a0e2c3ae86a50eca023c8018965227a12a4823812107e5144e4c69107121909fe170827e83c3144c07281e0835f0c840d7453b866243d2125c3450495137e1a084de89fb07c41a6403389fa00ca104c3190411137e09784de8a730b642a0451d800a240217cc2f9220d0e1e2be839b22aa398a1c2c51d11c90c561c383850629149e16a830e8a4b046454a406f830e01ba1cbc06902e50b2618c82c8861f0c741cb40a7864e0924782409f86f60c3c053809f019a0ffa28bc61f0bba0b44132811d09290c3e1bd8519061e01a4066828680df44f4037851702fa14742928acd163a03542f4838905fe04cc09b818902c60a1c07e8b0b04fa2a72292d25b00dd147692d89dc8a330ccc09081628a2f01bc9358635099219640be851701aa17a41c482ff061204cc09b8189223e058c07e843108560bac8804517803a270a037c06f030a24dc4a584ab003a46c44ab401d898a0072289c51314e609545094513849e091c51b43c3830e252c4aa8957250e23f2143c17506120f0c14341e184ae44cc1288a1880df01bc20e851280df01bc26490350cb101be28984c92506144c17585bb026e132432c806f03c1144e264865e8a133fa432e41e183c2079c01e808489f73d8c0e4847289e717d448844ed8a6a11c2270c34109c113a673d8ec8852b0d1414a44e1868624420e4cf63039102ee1969114816f02dc05d429b8a260a6a26bc349095112d629783a2895f142c917427789ba3d120d2c1a523c9085e10b82770af112a60b981330195125e26c908a89171c3c10a447d9cb6338c0778d62828735fc71f81431b7509de10b8517042106be132811704ed06a60d781a884330e3c28c8218822701a40894475a27a270a237c3af1d99116e8b688eb022e24aa229c2e123cd031610b8215008e0312228c33502cd10c617082d905be2a32215cb091536175454a42f38b564652165c2f3059510a62ea844a878f028c1e343fd9f0200ec1ed422f845e18521e3c0b100d10f0e24d808c866f07c419b43bb8162069410a4337866a4342155c0a30785083e18490610189026e1a9817502e604cc04d41b5841e238a06cc4ab0baa15ac7d6875b0eba1d7c37d86ed0de6132c247848d07e2443c8ba4005800a0cd40da835303e205d40b980d921a201a20dac005055606141a481730266400c89e8337036a263403788471df20cd406580b1208e011c01d81e306df084410a850b0d1d06d619b834902e604cc77c9261200644f40da8ef9019602c4823811506de211c1e383bb07e50f1e49e83c712550eee1dd856b0baa18ac3ad875f0df61bcc8ba848d0de1) (ReplayFast.packedGroup 6 0x15442aa801484e3438c138859f0b423b12138cecf0b463b1a0f0c32b052901be1239012803b49943414001830e00740378001240e2952000c1e1240e00020f0d20703c107e619686b480df01bc00e80d9015e0be2000c00114d507862f3817d134d01be00e8187030a244a00ec01d24b601ba00ec06f240e00740c3807d00de02b40be89b2838f171c138419b8126024450f411b8d3e0dc2037c01d006201bc00e8187030a24940f0832f0e1a066a037c01d00de00c206bc5d5137101be00e818701ae061449a80af00dd035e0c28924815f0cbc1ef403182fa0614470401d815e496c05783571df6007200fc12f0bf2115200ec0af0992007400288e51fd2036c1ab9061206a0cc431291f701fa0ecc01880cb038e007c0b1919f0b7e082c7af8f88803b07e406f801d0992197c1be401d91ca0d5c31284c9003a0dec89a83e10982035c252846d076502be0c3817d07da481c03e85e713ba13144ed84ad015e046c4ec40af8bce27740578995064e10a44ea91d30ece1d5c77589d28853274c262902f08e90fb60c383ec87f70b6490043eda3be0fb447284c507f606144aa913d129a40bc49b43fb81b213041a18195030a25548c6894d022a005a1f6d1df07790f7e2609083032205a21eec11912f10f0e16b83c2815f02bc2bb91c8876b0b941da43c38bf2484a1c9c5d70c321d143a387010eae49621c5ccbb029636221c2c04907250db65478e86863f041c7ea41a98352323c31f41a9898e06a20acc4c709be17ec097815884df0c7c13782c885df0c9489042cf85de19c2059c3e30165048e18e82cf024644ba1a8c33d0e71008e0118102862b0b748c040cf83e6033a178c2d30bb10b06928812d057f131c2f98f291eba3baa15cd1f11e550ad621d842880530cf4014429b8652131c92b423585ae44343b7866f0ed61ab43b486c10bea460417882ef046a0ad4157426da2560822074c4b70ad609b4074873e84df124436641db89aa101c230413b89160c3414d40d9899200740ed813b0986036403e8001030a40d449d896d12ca04b42fc82d91e521d348d541e1803a076c0ca80d90002061449d892912da0b642fc858083b7496c03e40d980fa189400081e1030e06147f4826f066609a48c780d90116252c0ed82e3230909be0c28001003a132492e813b038b24a44b6863d12c9036681a82bf1fd204c40c485190199034e08b8119154901f6000806f00fa061c580407d800201bc0c2920712dd01be2628001003a061c0c2806f15f2252c92e8ac51c0a04bc2fd87691eb63ca457b406f830a0004262801d00de0714903893b1c0a04bc2fd87691eb63ca44b2406f830a0004037920712d901be03e800100de061406992071ece0d24262891521de1d9c3ab838b1202400c0b9896501b6007c31e91f71251034e00e81c480fb000403e8185240e25aa037d20700dd01f6930818703c2000400e80d316722c045a0832f04de2aac0c2896f166e0d2403e90bd06c6292456d82cd01b109be00e8001167218f459b40d383c209bc06942b18ed23d6c794426f830a131400091df15fe252c57b902f24ba2b12069c185000209bc0698a93155224a41a480a70be6140450f82cd064e33a455240d3830a000427c82b101a6097c56c40d38002034c12f8a7d166a0d0c08e82c08563097c4b6426f803a06549038af883c3061c000817d00de481c4e841c5a40e06520d4c12f0bf63ca2069c0d31f6d05667ac8f2880fb0cd4055807d0a32058c08f80cd056d03fe16a82b081bf07848aa4021866a02ac0104001830e0002027c12f01bd00060c2800102b2013c00e80ff09860c541b64159809e40d40968fe90352071419782fb240e144c26184ab09961c64389840d12ee1c040ac9194838b06a4261817d240e23cc38c88dc8353007490381b081ff496c0d84001809e12ac00e81c506a20ae48fb8001032a253426183571fd240d4830812d12aa07e44a9856b09961c4c38a87010eae455c31585eb0b96032c06d919504de06a407f4001809e0ae48fb8331015600040b14351838a007418a8195124a255431e894c862b496c02742b982fa18d41c241c5809e007418a81c506963fa481a90612336159c09e800f05d214ea0e2c4ab038a0fec0d884c309961c5c33482b91f9a14e20e2c17d0956071218ad0bd06a205f4255801d038b481c0d888e10986132c38a86f9038a23aa010d0351fd2159c010816283b703d481a41c58bb61a8a0bbc2ef0d7a031a03ec0ab05ca068c79981db03e603f403e81c521d5013e0c3804e820305dc8c7404f809e040418a83bd830a255a1b6c8fd0e32255218ac185009e04041e18185062a12ac00e804f0202065489d85f306da254c2a185830b0a3da4489436d8be60db44928083122625348e987691eb63ca4096812f02e60d3c49b436d8be60a444aa4315809e2394080c04f020206141a4801d032a263418a8efb12690c5631e8978820b06140be88f48203013c0828100859742f409e42b99246251431e893c820b06140824237926218f44ba410586923bec00e8195069214041668f67057204143b48669046d0ae62f98291046e243c9518744846f17cc7e686188203013c08084c50956132c38987151e021d5c702817d030a238c47990bd224a2382082d1d3123d040600e8236809f007421281010572481c89d8b1b009e))) (q (ReplayFast.packedGroup 6 0x3142dc8654807300ec01c9046801f063432a4001a40e02d4928919b00020de419780af04ea003c0b14001816a0d2419a8349065e0d8c1a48173065e0d2405a80b10146481c7b3818d200606ec03690830002167415584a70ce21994086817d067e07ac23a82e90bb10de605a8349066b159c0b940b1a0c202c206cc6710bb213e42a440b5869205cc09881351f9604c409a8379031a02d482382ab20420362105c38b02a2053464140d988fe140c17186830bc6337c0a58d9c816b04d40c6832f037605a424e82e7016a0cd407e40b588fe3ffc34185e30076337c0a88e7881630fcc0b1400f8692400c0078172800302d4051834901620e5c92880f52006418409e810d041618b4000864f08fe03643048d9f0296338420e8f3a8003041c801813103e203941a48001233a11fc21b840b081a0ea4325919f1ebe49bc3418e571d6638bc29e8ed6821b0d24197900302e604340078313093a420a109c67b05c2084c2af8147029a041489e8601062e1c0c37c82b50be1084e33d82e105be174c16683b924b6084a1dcc62504d204ac8d48333206a3fa407a83358116463a109c2e10c7d07f62c4856b0b19029681883b880bf2af43438ab50ba2017c4de818d15320c741708aaf09660f0c2ea8eeb00522a443ad8abf069e084c37d903520c20cd47958131144a045480f8189014a2a9c0fe89308d0f2abc343868b137a049c08c85e30baa36ba345d13d0d0e17440c685e308620bac2ea8e868d0f1744343865115320c741708aaf1dd61d84337817b137a3fa41798a2503060b244988d2514b51a1e2e8805f137a063432b405f82f224c40bd920715310006000805e874300041d0442f800210ba2b0c0010ac11a0e0008a8e8d03000452845c98002172233dc001244119e600091a08ce300044a046658002246a331c001142d19860008a848c9b00044c1464980022d52323c0011679190e0008a088c7f00044a84639800225a2318c00114c518be00089ca8c530004568462780022b22310c00115cd185e0008ae88c2b0004590460f800229fa306c001168d181e0008b488c0b00045924603800227fa300c001161917f60008b4e8bef00045a845f180022c5a2f7c00115f517b60008aee8bcb000458a45e18002288a2ecc001125d174e0008a968ba3000455b45c780022aea2e2c001120d170e0008a428b83000451a45bf8002293a2dec001133d16de00089d68b67000450545b1800227922d7c00113dd16b600089ba8b5700044fb45a7800223ba2cec001130916360008a7a8b1700044d6458980022a0a2c0c00114e115fe0008b3a8af70004503457980022d122bbc00115c915d60008b2e8abf000458c455d80022d5a2a8c001167d15360008b588a9300044c3454380022a1a2a0c00114a514fe0008b2c8a770004598452580022c7a28dc00112b914660008aa089fb000453b44f1800228ea274c2771e8d132e00086250cb626144b9892f0bba317a264c0e309f913167e6812708b636ba05fc9611f9a256405f895e81f7022407d9238898717d42a59252895b00042118b1685e7109c81a42af8002099481a82f3025a17ac3859249055d115600089cb02fe2b2221dc0010e9d10b60008a0b02fe2c62104c4bf2319057616e8253043e15b4248815d04110ef63958cde8767348c0798ce686fb0df4274439f8bc615f47e6839b1da10df62e587211cf63b2a1b9c001146a2c5c57d8f2514e10426321860302110db600085e306d909161228001234d09160008951120e091448d4351800224bc48d8985130e17644a04291800224bc4c28941092a25ca12fca7514ae297c24a8a7884a313c40b942358ada0824895845483fb09442b880950412441a002c65f0009071e1268234836b09141a841879f7e0ad20c2d1f50c5d05f60008972820b000458240dd8002037206cc00115bd01f621d80508063146c6a44005800215844a84001830e05f4148800100fa3d9c9038005038e04140188185036a44f412f819480fb00040fe84cb052200041be89b3000a277426284ad13b23fe487740019ece01f42618001052206141b98195227a03621b9c37304be0a421b9c005077906d64708005036a23d2148c185052101f6002807c86e308b43a287471e021adc881863a85230a44479920713b50a46002807d0986255203ec0af00f90016002837081b3253413e8936800b036400284c906e60a4206cc185030e036413980050992255481a82df085a178c215865f22fe171474340059ece481c0c28519095a00040e380d905f605f47f480c3015e0e7c14885250eaa17ac0ca86ab232a001489e85830765149631e88ea8a3303640be80af11e5145e7bb8a44858f14dc163451389be1492280c5f30bf22b3226fc117023a274a11dc23b0885132e20b80d8898702b406c44ab863a437a137c2dd04dd0ad625982b4892b12cc87044918bae167218bc4c722590c5618b83148917000452c41c784e60002088c111038d033e05080ce88eb0c8c28b43fd87fa04a222ac3170b650e7e36988e080070e7c001420388aa498c10192ba88ab37ec3a58e528893025c47d4429a4fe1cf2179c2f322fd0fb67b388de87bf44f40ca43b391e2237446f88e304920cfc80941b5836a23ca1bec27306e33d9c000428f8baa3ec4952421b851e086a17ccf9921d10a5601e9274802b) (q (ReplayFast.packedGroup 6 0x19e03385d280ff07bc095406784fa0412011c4190046481c2cd8f6703221a042be819680473d9c05692070832496c055802300ce085c06640678046106405680ab0a0e481c7b382170bde174c2db82ad0646045c3af866d02be0e2404780d5019e01fa011c067019e03542f48389061204cc09b806923fe008a033d207015a3d9c20c925b0156033403380a101520e2407a8679033e05ec0f08282819b16042f7855f0c020a6c2db40678b3610641c4806703460236198821502760842033c331020e019c003859080cf0334046810300ce0032055c28b01560354067838900ff040c03f8068851702ac161925d01aa0ada141c507063a43742b5817b0b5d085e0bd831d0a0e162c2d785ad049a0cec2b582db21b9078616a862e838f0b9487840ad9ece09d4903859b03c218d432d86610b0a399480281c7015a107c306838f0c8e147c10b4275a4b6153210bc0390a7d06a6313855f035204120f9c1f5164d02360f980a1011a0f9410b424793f228340b18a0e8437086c57e823704362bf4000817913e108de90381088437086c0c181088437108c2bf40c5818a43520fac0e502f606d6084925d0212086c0fa84f513f20b54084925b1a4a434c5408b4d14960c640da421b8af207d692e81f509ea0f0c92d8b5a83eb17cc094901b025a098427a41099312086c02f85d70212254c16e81f512ea178c259917d1d0e1d6c37d82eb0d4609d210dc1f512ea04244a9917d0eb619a42ea831d0c9a0b840bd8ce911e217ac103917f128648044c541f58436250c0fa805f04fa25d20fac10903ea195a10dd13d0362193410d88f1040e08da10dc10902f6254a084c64d24a2000409688f10976091c02f811705be175c10d865121b6262c4a1810904eb44f40d8421b848e017c2eb82df000223c408b84bb0436436c4a1421b848e017c2eb82df000223c408b83490c9a494489e81b12232262c15982bb06ce0cb4484827b0435091e4ba82091316494409690bd02c6250a10dc41512d5082e16f8108841319343288ab883eb19340fa84ef12a507d6326817b11e207ae199839504123fa40dd9034832306442e0824d0cc507862f8824d0cc1071e2f8817b0c85067e126817b0b15064612482530b0106363428cb28073108c01c418985aa05ec4e2403980723d9c27e41238ada0c9c19c8253031900e62ba925d0c520cfc0c485b1007217b4126819109e207b42b681230a32179c2938524832315d40c485b1007217b418e824d24ba18a419f87591df2129c292856b031b0b5486e4189a40e05ec2f6416385b20622084c4c70be60e4a03ec07d134606342eb82731336049c2f182c481fb0d040e3407d933606440c680fd134a16f408e807d1342194c4ca89a305b612540148993227a267203ec18d032203f44d285bd00fa44f423d8993132e0b4c2618163131e265469281088323063413980fd134a266c03e913d1326049c2fa85db023a36c489c8dae80fb266c0c6811d133a063403e89a2831b04344ca80fd134a268c18d899b0052267489e899305ae4852094c4c7056243ea086c5bd1322043407e89a5133a131c928812d0be606444c981e10ca626840c680fd134a43bc09441919322043407e89a5133a17cc2639251025a38140c6c7691eb63ca44cd410d933604344cb913d13264944096832b069203f44d2816306ce0b344d181898bea0d042ea83fb030333a4167874482c703f44d285bd0ca6268416c84c302533d9c4c7410d883616f207ec5bd021a194407e85bd021a266c4d182b30bd60c8c16f8ce8821b265492d81098306237207ecab9132103166478316816308040cf868d1e1a08a4086824f0792145a057c9990ada27ca053c9a10a3a27c2007c54b201100060c68001227a02bc00780a701620bec01c86390b3a05f42e284b70ce20e8416c828e807302c4000834902e604cc8309003227a06341978d25019a06247b0803902c605a402384990b7610cc24284fb03c502c61a485e90002029c057857d031a1a04007834920c2400c89e832f0ce216740be91a3093a0b642ea827d0162176482382e92042082a058c115052202c407e8e7f0116086a05acc530c55029e05a832f069200040b983c702c6045400780af227a063477d86750c5a4004166828b066e0a44053865506de46740f140b5865e0d240008173078e058c09980391df604a2007c001001e0bec0c680b51fee0cbc1a48173078e05a424e816301ca04cc057900303de10dc205840d060617fc084846703ea00541fe400f831a0d24000800f227a185c2a6860704fa3bec2e340b5815e003c0c680b503d60bec340857d021a00041a490612006063406d84a9007203140c880fd030107ae2a885411e4a15320c0c6830bc60eca086c24f048e16fa062cd81029632d205ac00f000202bc801913d031a031406d818100720434071858d0cc2198c2a180b50ae20bec2be82e904150436000818d2006036c062834920c244f407e8f670169003e0009003001e00e426b40b58cc218c413e848a816303f40458282801f02c40728675021a02d431a800f031a1074242410d869205cc80180af0516471c82340b58c5a18d400785bb016903160c68f670c1d02d61978001015e039480180b12346126489e81e31ece13ea007c00f0c5902c631a8001069205cc0999061031a0cbc1e381630c5a) (ReplayFast.packedGroup 6 0x5d420380cf084204b4060841b0bd21054003803f009a195c04c404d80a2106c2f48058807f0004195832d024e06f42be81db017a0e6c8ac8cf8800f44f40038f67017e3dc40288033060a05cc0ba8407019e04b4060841b0bd21054054800106560cb40268f7b1f1600fc0f1404d817a10842be81270bc6030c2ac851104ee01340ee80b0815344f40038f6700a205cc0ba84210182106c2f480ab099e429480f80a881570144019830502e605d420380cf08361054055805102e605d4210821681574ab47c580ab19c502fe0288033060a05cc0ba8407019e04b4060841b0bd244f47b39265017e12940e8846d082a108426c838f1ece125c32b800106560cb41b08127017a140c01e80d301860754058c0b10006080c038811700f902c605e8cf7000635fc6ba8d951afa02c41cd40d3837a076c0c682d9127102fe20d841509b20e3c2108499097e134423884970a6602a4195832d0186076c05f40c3817a049c09d81cb043a024c0698196806700cc0b980c102e902ae2378eb680670144210841b084605cc09c84151ece05d406d816101520144061831102ea101c0b980cf0952105421180db02c23d9c210841b026e04e4096830d0066040c0f284cf007a08240de85e3041a0b34055420d819e0d9c26884a508da0df2104c2e90525079610482a50bc649947b881e48413082409382e9244d0826104850283b705e40ed89a8831b25844ad8939092a249a081c12d02060634104c2cd05d206f4055c25f03b625844ac84b70155076e0bc89e70412277c07489e8831b140c093801d244d00ce0288421082a030c1888175080e05cc067842301b60584254841b027204b401981031f1600741b18efb031a0764093804d077a02f41068fcd00f205e466e8cdb0b3e0822081c1dd06c500ce0288421082a030c188817302ea101c067842301b605842548f67083604dc09c812d0206133c852803f007a00cc7f98efb042a163c0e5821d01ee076a10ec45b1f9a36720e5d2bd1a3500ce01e803f061a46642be84eb09b6138c7b885df052a0e7c0198093039500ce138803282073d9c09b813906224a7c7bd80490a06040c0f142178182195a033c18302f2019c4ec89dd09ce270a104c24709e907be47988f511d6058c47141e188a625b44a5921312c9076e72889af1c990436127825714d9030e06180510836009a061c051082a17a40ba817301b60584086831303b6126c26880cf06ce030c17482bc83b7014420a85e902ea05cc06d8161021a0d8c0ba817302660c4c20384a5087a47720e8c1db00a1072e0cb817912da24ec4b7819f82c625920cbc9f313d6271c0b189f48323258449c895b02c6258a0b0c4bf084e4692086c17302ea0304086413b9b2a36641d58d8e818301448ca80c108da101c2688fce821b17a4028841b00b244f47b3842100c1040e0288f7103a6074426c838f253e101c067c4cd08c1030e83884d4815b178c26240a980b20186030845305c20b64052c17913850186030810902f2060c4ec406180c2060c033817913ba130c4e1406782f2269a030c061122605ec46f406180c2255c261893680c30184261817b11c501860bd88f480a301bc000821300a2019c030821d01ba1a0c2f182eb083a02562428e7880c301440378001085e084c03386590d06178c05482eb053e04e46ea8061090a01fa030c59b089a0ea41d285571d823b9c030904f0a46029471e81cb1c1501fe32c868321f901be89e806f00fe014404a827d015902560bc85aa80df01bc32140938126025403e407f80ce16b4037c17900a30144011806f084a1922037c05101aa019c212907f0046017c034c57704fa15e2028c0670bb21674034863f00de0424028863906ee1d843378f67062a1992028c06f00ce1764034863f0b3a05ec2d383e1098205f42f1811d00a2132c21c406f80de105c31c406f80ce1764034863f0b3a05ec2d382db096e1b4c3aa86bd1ece44f433283510ce20c3c1ab8fe9055e17141dd84a880d3167400085a700ce176408b913d0ce20994168922c80cf019c03483b504e6033c000807f015a03348018f6701863e9c0bc833f021a16ac19382d91dd633a43aa85eb0d560c0c2c1806e80ff01a40679207000201fc03383b50412169c338859d0b8a0554194861f05b21bfc3aa875b0eba1aac33486a5020618e4209866502fa0cfc0f6824923561b1c15382312005040e1778f670cc9033e03f806700d20ed4050818324b619c4084859d0b8a048c259817c80ff019c034924d05f610942f580a10306084c2ce922300fd019e0f7806700d20d5c77d8052819b05e4321406980d2019e90380e500ce027c011817b084a15ea034d1df00d102b60bc862e80ff33a40be40699ece084c056807f0a92199431f8053227a0dec09081ef0ce2039c0658069048a17140ba83e3050e0c640f682c90616058436684a5046611ac1e9407f815a04ac89e807f06f6048412280e7019601a40ba83e3050e0c2c0b0818308c212942af862708da0d7a056d13d015a0ccc02940ad815a04ac0b3807f0982060c1b940ad82fa0e8431f821324261672055c963124e24e41788960815319641b640678c7e035483f8627095a02a404f8066815318fc10984ad0b6e0ca4050855f01aa41fc31385f519d20412050d25b0c7e44f431385f11ece037420b837300fe)))) (q (q (ReplayFast.packedGroup 6 0x15240be859d00520f7a021c0d9013e0b94021809f0666036413480e9019201a48e281a308fe040407a9007048a050a080c1a7013d03d604f80d900860ccc3128069042604041228e3e81d3167404f817d022a0364034863f096617548be875b0df63cac1da819481b303640be40e188b2123422b40d980d218fc2ce8671078600fa04fc5d900d218fc0be811d05b61674148863d07bd01be16f85f3098e0dc202cc34101e900e60378039013e0162061c5d5030900e6072803900de17b421a80d880df01bc04f80c302f2481c28d406fa40e01bc07484ef01c103a604f80c302f22584194806f032a494409682bf12b501be04f806f0846027c0618179069205cc0969003227a096c0c8409f8002027a06dc21f0bae1d2204fc0390bda105401c809f01b600042108af081b700e406d409f8072027c06dc0010bd9027e000803915da2bcc01c809f0072166c06c80e91e4a2bd451780c185e63fa204fcf6714d100e601c809f0182164c06d40c1813e0d640608059007207ac0c189270bae258206dc0c106b2036c0ca809f1fd200e402c82f3147a07ac170815b030606d4493896111fe08d410f40db8182027c7f4803906b201641798a3d03d60b8489e82eb0bc60fa472140c1a4b6027e04f817b0185027e01c8423013e036c4b1403982064974060803924b614ea04fc039018244f431a8359013e081c24080990cae10d40c1819512c2256c31e8926813f15d430280290c2900e601c85f505ae060c4b0921312b500e604f80391a4a05ec06190d3022629e41378a3e822717d42eb829c813f17d416b8575063a33a430a40398bea0b5c01c817b0186044c04f843503e5044e8698f31154633a454f41038306146a07ac2d90bea0fec88b8747090e480a073cedf1d9a184477040e18a76038406181790846258a070c53b1656036c000896315ea00e421a81f481b7060c0008af481b32bc401c894881ab238404989b681a7066c8b140cb9c8e49a41018a151ca5030e4f380c3139e0d240658efb1369032e06589e30c7a2782067c5eb0565033616c85d503021862065c5b10186273c80180cb04b627a2065d13d0182278406189cf24a204b40b140c386b20164061925d0181030e92d89e9053e062479185f519d22782060c0c10c5200e421a8ad2818324e40608ac3000205e44e240c1830624e2041c02300a501de000858b240e05e433240698002010a023c1fd0cc1010e02980c10b4e011c2ec80770b3a12ec36985d70eaa1d6c780866906d6193c2a480831b6e19c403486650106010c09c822d0361030602385d90b4e167425d86d30bae1d6c35c82e7035e19c2023c047018101a68e98068808f030c2a4808305c619c4023902f02f9030e17d807780ee0ba403b80c186563faa03bc5a701821764190811705be167425d8f370bae1d6c86d86890d7219a481a8671050204b40cc861d02a6151c03b82e703d103060be80c10ce21524041802101861d9c3a390ef0cca032c85e85d881970b7c2ed83ef0c31030e2d387571dc61672060c0690a92020c1a085f50c761da433486c1053e1134304844d0a920d042fa829f01b20b6406391d50a7204bc195859904c606cc2e5854705d2079c6df917b052d019625f901f02ce4294032900a809b013402f40a1814218fc338833905aa0c741ae86cf0eae45f40be40a180a60ccc20b81830c4e00140828169231a048408f80a1055602fc2af80512036064a05fd03500da3fa2050c00502d2468c91280e700a24122045c5ab02fe0412041c4c700d1011e04185f1008e020c13a86210be201442fb812f0bf604a4306408380020334903859c80d301440d840218c9200840418068807f01440ca4021810615dc02f803f0212192404585e505aa05ec2bd85e7013e086c05083cb0042162418785be8143017c04585e502f615ec01f8109013e17f42bc80830aee406c2ae408b807e08da041d25d021200fe0bc81830af600042f240058c7e04ac31f80050abe014408284c1093a17c4300901b0c7a189c2e98333007e0d3c8c791f702ea022c0b94005820a130400285f10c7e0284300863d0ba60ccc01f90351fd2084c8fb80830b0202fc31390890117022c07a40bf8baa17e429c833f19d205dc3a240b18bb627ea030c145190501362eb85db1695011e0c1859c807f3d9c1b940098a5241aa003c051082a001c17f803f0012011c8f7842302e20134210841b069e0d5c1a4835300c20d2402c404d872a0f1c8d24047807e001c1a4835306120bfc0b68047009a014406a842109a602c2059c13f1b1902c60558067034a037c6de813f1b0902ae0a581451ae1019e644813f192901360238051000e106c0b680d5069e0d5c1a4835305fe11cc210849902ce01640b38060808f0144003841b02da035401f834f06ae0d2417f803b009201041ca804708ee108402c84e9253d011e028800705fe00fc0208395008e106c06a834f06ae0d241a98309082a108402c84d3072a019c1088386807f001c18380ab009a00fa055c41107c60ffa026c00706160144065804d097e101c0ef404d800e05b4065843f08f20d5c1a7805108e6038420d84151f220354042834909a60132054c94d02f623aa026c27708423d1c1178058800f001c25480070166104201fc0db0226032a019c51309be26ca003d13d1ece0144019830502e6) (q (ReplayFast.packedGroup 6 0x73c1b2868d1e1a45a40184057805a154c010859f015e1374285850f0a22006401a865f0caa0ba402b8def008210347c68d33044601da02bc0210b3e143c286802b06ca1a3478691690d06015a057c01903ba143c6658e8f0a16143c00c8ea3003214442878df109ba154c285850f0a2200b400c803500560d943468f0d228a45a46a8840d1d4d015e6a7840d1d4900d60e981dd1c3a32a46ec802b06ca1a347d48e2303a638640ee8ca91c36015c26980210b3e387c0208e210a560e8c22685208033074c2aa801902c200d409280af1c4d049601a85550032058401685110a1604940d784d31d7e451434c8f790341049601a81250d323de40d284d3035f00bc01a41a5803215540b0802d0a22142c0d0cdf7013a3af2092c0350aaa00640b0802d0a16154c09281a10ac204dc02141a1881a06847618405099a108c20a81a51aaa30ac252801b08be0a7c8cf41a59aae136426e80ef00360e6c14f854f2262182a0d0c52d0ea2355a092c035015f134c01740419fde19040d740358aaa00640b0802d03a60774288850b09ba02bc7128df3013a1a3478691451d623adc2068d530036188c14f852d1fde3ad200cc02d03a60774288850b09ba006464e8cab199e078404e402f8aaa121200cc1d303ba155400c8125195a12140ee81d309a632c200cc03503ba14442aa868d0032327c0d28484803300b40ee850b0aaa13dc01b9171013a068401781fb19b609cc63184850082108c20a8018824b15540ee802d1e1a14bc31180630cfa3ea40be844d090217346374035805a074c0ee85110a1614342aa81e5006a04940ed8cd3195e339c1b280871fb21a3463a8f0d0cfa103467641e598fe31ec63c8c8300c600dc1b280870d1a3194786867d081a3212092c125005a074c0ee85110a16137464e8cab199e11040f0c68d1e1a1cc40ef8cd1081a31b400d8623053e14b466a8fef19ad077e2cf855b044a14a42c34125888a00d401681d303ba144427b8125071a1b5436d8f0d0cce110464b80630a5e188c33e8c67081a328a092c5550aa60f9c09b8437024a07742888c9f034b134c653412587ce154c2aa8137086e00b40e981dd0a22142c220868d1e1a3ea40d280af195a0804031867d0b9a04920d2c1d303ba15542698481089a32c40bec063096900b60ee850f0aaa00b42058047090a155428781dd005a102c02384d30365011e0d28e4c805b400c0e981dd0a1e142c2a98555005a14240d98409008d00b60ee850f0aaa00b426981df036500b628880ed03a60774287850b0a1a155427b8e571c1e394c6598e47005a058472680f39a8203cc2048e548197154c2aa83e7019610da092cc6f195a327c9608ccc8197102420581370aaa01a41f381d303ba1444285850d0aa605f426684bf019602f409281e11cae0e747e641e1809a07920bec1d30aaa04dc034817d03ba1444285850d09ee07820f2c23f24d2357c66f80ef122d032e11f85110a1e142c25780df019634320f0c4090816009c0f081e38dba12020f0c23f24d2245c03c8cad19b633746378cdf01e6327a0efc3c502e104960928f94809b01347e641d189a20fda09bc13703a102be0578cda83b737d40b08ca483a3154c21180208327064c51840b1816226fa0e5cec51d5e05dc66d41c199d63af40b08ea2837f336c0dece9300723b1209accdb1d2602be0b08eae806700cc093842b1b15029e053807d0ade02ba030c061029604fc649406180c235ba08bc9fb022e04c65588119137d036606c807c81073e2c6c7404fa4ba014a006c04f001a020c071c4250041013e029800d826216b43218f670b16003431785d7009e038a098d04d001a18bc16c83490b6600343178efb0b5a099402882510c05038e0288602809f17e402786c50a710036028860305ce06f42c580e32312070477f90b1069a04d40988243047e17ac2d681f7001a16cc2c18595098e151c31b876905be49fa0dec2e7068a06f40df8f3d00a20bec321802100fa15b42d5847f0baa39e48168e74837f0d1416f8efb0b5906f62d982e7068a190c79e80510c060d0c86a87670eae01f490885aa836b049c6ce41b39c96393c0b08cb6834f008c02141a599660584723419b8086060c02980052319062e0b9812d0415013602682570855011e11f85610086398c05b8419008d03ce0c585290012156c34c869f06ea4262076cddf034e0f5c64c81a501e603b40a5814519fe066c69841a5834e107c0d28042835f0b9c32e41a7890a06962698de4833735cc0dd8db2833317d40f041978306010a0c9c193030624020c9c5c3026e10d410d4191a1aa005c3b381150eae38dc0c28eea830f04640c3418d8416243a0c3c1871dd5062606185a8830b0ca4193807c83031754095417f896e12aa01cc3b1007105f61c1803882ef0ebc01c4161875a00e20a9c3ab0071030e2a58038815712cc06140678156019a0a1c00101b903ae29780ea82770f447c540c5867a0312004c05b001104e61e0840e826f108c011412b895a2552075c06301d606fa094c50f0709044e02f8301146d040e0f8832d068e0c4a080d2c3042901e603c803881ab15b4259822a802f005c15a85d509660bb437d90cc81a7034c06a40f585c2252a074c10b021e13fa06cc11702322882064cd8b029632f204fd29f007101a61c08038808701a431f80d90086) (ReplayFast.packedGroup 6 0x144428780ed1a8606cc0db84af00b6344a02ac0310aa6000c0178213082a13642aa850d0a16143c28880190042167c026840d00aa38240db84af00b634a2026c0030a2215546ab8d3702c2027463b868d03aa3ea469f80631fbe015c6b540318aa6000c01782130a1a142c28785110032392c6f882010062167c753804d081a3542026ce4b1d521054211805f0602013202fc0f1073500c601780030a1e143475485111be209e472580190a16154c06540218816102401881d51f2e100c20480270042017c2cf8edb00ef19dc109405f996e396c34a81491b79008620180210846042433b847c806308fc05b8077006237747098e3d1c7609e4100859f14320c0402f4031815e03642948009006206e482e82a31ad503667328ef51ad2184c00d8ef7054241746e940af8d321a6c7bc8735012a02740ef8e08812b03b49558e6680ef388c7258d511d4e077c39b800880af136426e9041207605f202acebf02c233ba018c529001242d4697402f8aaa154c013800300321444287850b1cda3a0c7228deb013a1a34398802f03aa32fc0b08e711cfa10242018f971d0a19dc2cf8020805f385c0ef8e850812103402a4003805e134c001402b85320132001c50d0a16143c288801900ee02540ea84f7000603b47298e571c8e383c01b90c70d1a3c347d4802b1c9a102c079402b89b21374031904102fa3f7c14f844d0c163962001c5550aa61434285850f0a220064001802f00ee02540ea842309a2194401384f701ba03640158e971bda3a4c70d827904020d6c297819d02261a342cf8f0d0c4600c2015c5530a1a142c2888019000600bc328842300ee15542878095004e13440ea80dd01b202bc02b8ecf1c5637ec76882250055036606c8eae81bb102c20484030472090c06f84692306192a06ccdf31d660d6c10082790226167c75886410c263ad202bc5530a1a142c28785110032000c0178077012a07542118651015e036406e8dfd0b3e015a06ec06309b2137404e868d1e1a3ea433e90411fbe05f414f90391db103667178ddb1c5a09e4100859f01970d6c08940af8c8210342cb80df03f602bc06592c11c5e184c71840cb9ac2184c6af40af9bfe184c700409583aa39d46f38e6b1c7e385404e868d0e62077c73b8409081a39bc0438d4480ef155400c8003005e140c268802702723fa481a816d081a101c083864b000e0da2017c07700860064288850b0aa600bc0e680dc805f154c03b8555008600bc01080030032143406e834b1df61a0c72b82550bc20b7c04a40778aa6481c2e74003815e03bc286850b00ee006426980cb065e445400140cb89a603bc28580770aaa009c00c85110a1a0364065800281b3134c07780770032142c28680d9068a000a06cc0ef00320d8c211841509a603bc286850b00ee0064288832d01b1000e13b800281b302f41018127017a347406c83cf01a503be2a98656819746e412540af8aa61952053c179001901de2a986550032144428585530cae07342a9841508460e6c0bc8001014d016e1f582050325015e2a98021082a086c1f585550846042428880f11a0206dc69a40559ce2385c6f580871a8d00ae0158228805b00b4678403582c20544738402d9d520584760402b806e1512012c1611d6d0066016802b01e200d40158019005a074c2858409004a089c1118e34804b006420581d3081208fc012855500aa04dc034891680ab015420a84231229015602184190b1900d6012802d00ae027434886b30402015401a802b01e2006420581d30812108c20a823f24ce245412c83590195015e02a8035005a00ac07880190a22154c20484231bfa167c084403580aa00d4016802b01e2009400c81d30a2214342a980210b3e197c1ac82e900ae10246fe4057813a080434886b304b2088c3418e2e80ab00641e28041881605c201ac0350056009400c802d03a607742888cb1194e02743468f0d0012102467740358a22380c015802d03a603bc71980190402073c2048eda805700ac00c840b0a1600d46ad83c5028a34b201ac02b0032102c0e980351a760f140a28d2a806b00ac2aa80350032102c016851109b210240b883a708ca34d402a8d5c8057009400c840b005a074c0ee85110a1600aa01ac0250032102c01681d303ba144428580f9005731a46338c71013a1a34398840903be31ca012c02d006a03e401a8019081600b40e985110a1e142c0128d331a9634e410081cf08123532012c0350032143c28580251d260f140a28dc4804b00d40128019005a074c288850f0aa6155426c804100560d940a2868d1e1a015c82e83a708ca3a6470d852d0c45015e6da8dc30c46148429684631b8d01066f684d3034e008201ac019081600b40e981dd0a22143c2858c9b1952330c635820100b603c48ad8409198900960ee850f199600b407c8025003200b40e985110a1e388c6f88201039e120a012c50f0a163a8a00cc0250a1e00642aa80af21763a2a012c0af0a1e00640ee8057004a134c6604025805a142c28781dd0032015c66185111936080428680af09ba154c01a84f70042167c662804119920774663852f081a31ac31186990d3a3de437084411f4606743398c7d004a09cc7ff8c8c80af02bc00c850f0a16155402b90bb1d25015e05784dd0aa6142c2878511005a006401a805709a637b407c802b0402))) (q (q (ReplayFast.packedGroup 6 0x338c76680391d35006e00d8eb91d1e00e466b40259d6203c474a401b8036054c0bb8cca803733940b08e9e80273a6c0128ce2801702542dc80f30016102c00580270116100c0b880e300e6043c07c400b8b72145402f808b00aa009c00984a5080a101c0038171001641ea009c0f50afa125c00d400b8016004c042401b812a01540138101013a02ec33f801b0222040c807805f238604140188442820b002c8484101811604042068007093e19fc11d86568203127c2088f671fd2403a07cc40b1efa3f2a07ac5b501e7125c006409f813e3d1a078c16119b903be35a83451df903b67188e2f0c263852072c07700190306006804f09d90016060800481c7074400240df8482001206ec1010009036625e800480cb019400240d1840e0012067c1eb000903360d6800481970bdc00240b98512001205bc2b30009026604c8004815f15cc00240ad9c6e0012055c6770009029e80f800481473e4c00240a188f6001204fc65300090276328800481371354002409589a60012045c4d1000902262668004810f12fc002407f882a0012031c14b19b5017600284a1093a128c02e806300fe009c00284d307ae049c5bf814b176901fe00284d3004e11ec1eb83d506162dfc0a8814b02e641846078bb51efe0a340d582bb18c101de210800480c712740b38169000a134c185802707ae2dfc0a28bc5037605d202fc4230009017626a841b03a1016e86c800480af106c002405587b6027a021cf6f0009008e0688004801b000c2ac4005800a010c01180e2800b029c000800d01ca0012006c17902860032029c17913a5014602782c70ab1013e0018f46809b01340278051009a013c01b8053128e25e416c8495003624d2029c573008501460ad801b08b5013e084802f055a1d7c336856b006e0ca425c815b008600a405e857d012e349c0af865107b901360ad802f0086194c1a48221223600a422d8fcd04f500de01a81090086194c0ad8349223602b201ac329005e44743aa8f01006a00dc89e802f09720ca488e875b0df61d54780804d24ae1234886893d0baa0464225404d807e0d048eb403f9ece244201bc711036100d601a858524a23d9c096891109c213cc0668916806b161489e81b1217a49447b3812d031900c6206840b000d00be018893b227a06c401781c4806300bc01a8928805f010c017894b12da00044748329217a24ec16c803112de0acc2f58ce912c900c6017894b217a24ec4b69251025a067a017c96d007e065401b8929005e25bc018893b069e062a01fc037125244f401a893a806f00bc4b78359008605ec4748207033224ea01ac96d006309f44b2402f82f6010c4748593206a07ac0848fe9084e24a4480802f06b2010c19d891506aa03d4084825300864adc4b6815d043e124413688e8805f055c4b64029805a23f401481b1005e24340bd807d008607ac89e81c8805f00b447e82e1005206c489e88fb0bea240c909890a805b242c01481b11206010c000913d24a2061447d812d05b2058c67480cf121900a601488fd120600b448680431216064417682c0805b010c17b807d121606140c3402b8006111a014c029005623e44859223008607ac03e8187120500a6485890d0052240a015c90b0c7a240a00cc44911c500464b688f3012e242a002c0050022010c0c185d2802300440028019227a11fc03f4011832e0064082855f0c4e056401f4005800a013c0218005001a10ec1948019085a022c22a805101560652002c333032e00140cd8169023e0044051823d007e189c00c855f20360412008c1970336047c09085f100320044050824502de026c09e81950386160c0d440118336047c199800502d20d3c11e913d002202248248172804301a49074019804244f492d82fb008600640c185f08033496c00c82fb008606540c181050c7a174a010c2fb24b6006402885c905d611fc34190e680330bec02180530666060c00c401b86560ba477d81a3253640ac7794019800200140b480011fd240d40028400801305e40c189d08007000c00c836b005e155401380030a22143c285850d00363a8c7788e07006e431c3468f0d0012359c205840d03823af477681d51cc642ac71c40099cc600240e08ebd03aa38e42978622801310242018eed001238e47cb80771da9006e017800300321444287850b0a1a154c2aa84d9004200c4026801b012a393c0d9868d00ba07547868fa91c263f7c02b8e68803701340188553000600bc1098423082a142c28684d90aaa143c28880190042006c0168035194e09e41ad80f1124a02e41cd401b809a00c42a98003005e084c21184150a16143426c85550a1e144400c802103aa0154111801b1bee08a41ad80f10d364adc8a9401b813a021c3468ec11e1a006c1508dcb099e00aa02acddd1c7a09e41ad80f107360c04492404d8062154c001802f0426105426c85550a1a142c28785110032008402d805504360fac031868d1e1a1cc4026840d00be07540db8d0b03be34a202fc555000613642a9850d0a16143c2888019005e008410984150062016c02a821b07d6018c3468f0d009a017c100802d04f2032a02fcdf71a0a058402f4063834202740b08d371a0a017e0db8ca680ab155400184d90aa61434285850f0a220064017802104261054018805b0b3e015434c8f79013a34dc2068e0880b7) (ReplayFast.packedGroup 6 0xbc084856b12f2175449a85e305be09f402889468023001404e801903f201dc02f807f000a02dc00c85eb01960274084802d073615f405e801101b6349c85e80d28023017c03b807f017a15f41cd80111a4d006602f8077000a02dc2f580cb0696027403f802f02120084016839b0afa02f405c801911e6247c4a2801102aa0c9417781ed171e1a846b2911b01ad006602f807f017a00bc8838d270eb6006404b866905b246ac4754021815e001200fc05f01b9001603b805f00fe00bc002812b096e04242b5894d030218ac3ad875d0df61bb402b807700be01fc01784b7021215ac010400f8036015c240400580ee017c03f802f0212003c002802500460ddc00f875b05ea0cf435c8979128e05ec13f88f501a224d2012c07700be04241ac8253005200fc013817b000a003c0318024807f01dc02f8109049a003c01f400580ee017c00781090086094c014804902f60014471404980ee017c084804304a600a4126817b0992001446f402780ee017c08484c9004d010e03b805f00fe042401780230ad60ddc3ae866b00ae0622012c05f128e037c47a401580ee017c0ee807f021200540ec8025050a0122007c07700be0d6400781950212010c03f802f014e008c091802902f6019c17085d5016a030c0508339003e093403083ec80cf017c475801b00c301dc00286570131010e03b805f00fe00bc084856b0045003e03b805f06720424007824d0046007e02f807700fe0b84084817f005d003e02f807700fe0ce41708109005e003c0bf8022801f017c03b807f021200bc007848f0926018400f400f80be01dc084807f00ce094c014812f0bf20b84017800f0b42186c3a2874702f61c0436487570085019e02f8077021201fc09785f906720b8401785690aca168c30d87450d7a1c0406380ff01c2063c133852f023608a2007c05f00ee042403f8253005204bc2fc802f001e03fc0bd86bf0d861b243ab870900870ddc02183f1090e1222021c05f011e010c479400f80be01dc03f812f0bf20424017800f01c20186381875706ee008a007c05f00ee17e41708109001e10a42d2402380be008c030406380be0d3c0b9913d025a03140d8402380be018c01480050046037c03b805f0212263448f80fd1289018e03b805f00fe0b84017810903f6094c18c856f00c615f403380cf0bc63f3472f406780ee017c0438359131a195c368809b00360652031c05f00c305ec479401b80be01dc00d405b82a2018a02ac05f08b6017c7e685e3024e368a029c09500a900ce1758032809f0b9c07740458006027a01dc273024e178c01d80e502f2012c022403b82f2013c4f5827300960c8c4fc86330eb619a42b582df0bc601444e483fb0c3200ec4fe405185ce02ec2be8e7e809f177408e82730bc6049c022cd9d012a36ba01dc5eb016d006602f80188073017c054818300a5009e02f810d122e09344a6401b81420112009c0270712006c0098039021601dc01d840900d601d409f8da51b0a36b467e85a101ee042201dc13f0126365a013c0130072009c0ee81470165009e00983890076024200dc0f90027004c02d806100ee00e400d8067008e013c29b80f5028a335c0288cb08037004c04480270a8e006a030c013011201dc013800d00c2006e0f1801a80cf051467240618026016e030806680a30aa4227807a8027004c0428ecd00a2338c0bb80d91d6d014608180e6802701441cc80131b520502028c077008e3ada01cc07f00ae01446e78dcd0072372c0a9817700b500e60448bc5021e00e436e810500d649b202dcdc921363252028c0e907b201dc0ee8047001a03cc02d804f1b820dac6e584d90a6e374c6eb8dbd06b601446dc82250a020a8c07540e980ee325402b80471b96019c0b081291b9100e664a8dcd00ce0efc03080391b9101160328095008a009c04386dd000e03cc00d40e391c601344a2407380aa102c042817100aa100c07180e908d601cc93640939b26054c6d240198126006206bc001137e05e490389328163012c0bc92071f9900c6018900280b7013c0798644809702c42eb80d6808b021c02f8061008a016c22881650096402a032c065021700ec2678091a12205c2008c0110216024c04889f2821700440498a4680bb0c1402e4105887e1202019c431006504065028a1113fa432c4e040a7896e12c44bb4049842a080c0144045808a012405340e5826209cc08e811681bb25dc08c88f280c703240a68c868083010406e80630396025477281771d7901860448f9107f20fd403083f680c7018c0208135012a0702031c50f01ca3e0c03140e580fe04ea06ec04101ca04d408081cb079a318c02f81d9196a037465081ff04ba00a2080c04101ca072c09a807f0252140a072c09519d50186024810b1e2e3f42020c06101560dfc0df906d008102ae29a80e480c301fc03080ab1882306c287814e815701842018105072202ac080410580ee01840238e9c82033e2c76240618202330c0308cda820701fc0b540d980fe41747c884fe80c304442328061022211745bb80d8820304040818105022301fc1c8410f88060fda082c46500fe01867c880608207040403f8f9100c7018c6cd41018a8e06f404a8ea281f301fc84d40f59d563b0c0b08cf2808f14d40064025808e004c00581350b3e0092079c531001903c60058214810b)) (q (ReplayFast.packedGroup 5 0x24002800b063e0034003805308ca01ca006c2cb00050026004800b824e000400140098a0a000a002c07f00060004016807f0006400c00080fb000a009401e800b00120cb40788ff48017477c001400580060d240408efb0006400c00080fb000a0d24004832d01760d8c00989b91362075c001832d24a2000410a82110ac6083c099801d20360402004c0030bc6000400a8019003e02c4691400580060edc051400380fe015c001808700560334005809b000a0024039400b80361202001c013000601f402b800d0016004c061801113a603544ed400d80260044006400986ae009a001c07f0026003c00180110072002489e800d13b612cc2b589c30baa0b6405a80570185000e00e8003002e172c2f181c7001e045400980110072002400689db096615ac15c401784c2003c00b833105ca09a491382f8802f003c0098011007226cc31e89da8007003c0018fe9206a159c00b8f99017e04f401485e303460082014c0290662068c1354029802200ca007c00f00c1000e00e8013002200e4001901b13b9001e0558029000d000e0528002805b01dc01d80028057017c032402980ee03ca004c0090005009e03b802a804b017c848402380f2000a010c0770119007e02f80d2803b017c0ca401980ee01c200bc05f1fc9005603b857c802705e400140118306000a006c07713b1002e12a8002800b01dc32b400380ee017c002800300fe00440178109014e002c2b58035002623ac2ea862b0eb619a41fd80e3217a178c22d8019002e02840d8400b800a000402f800512ee01fc008801f001600342e585e300b20052005c05f000a23cc00f80030022028400581b1217a3f3406b832100dd003600f800d0033017c7e681b4801b477c002400b80be000c05081b100fe0014008863524a2000409680e303de406c01b8976800701dc02f807f000a0044084800b00ee017c08480030362030c240807f000a0044017901b00d2004c07190bd00aa116c09380828007000c04a800c80270004002400d80060014009846508ce000403b805f0212030c008800500fe00640068f8b0a6e013c07182d90bea3a240ee80f48033017c008800500fe3ba402a85f5002b42f4071400380be01dc08480030136126406080c31d99000e03b805f0022001403f81090006002e4bb8035000223aa001c05f00ee01fc005844d000a0044017810900d200641cd80c300423a44022800d008e007407980031d32139427185371d1617d400a807b01d9008603f80cd1f16086402a401980be01fc01780690082426c749401180be0044002898d00fe006400090bd009a23d200cc05f00ee0044002898d00fe) (ReplayFast.packedGroup 2 0xae0004240803100050006000800500ae022c0118ce28003000c1a4900300020174018840705f9000600385e300020014004800d00b6000c00080ad001500362f18003000202b400280c90017004c025400985ce000a003d0bd0005000602b800324a2041c801806d0002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25280 : (runProg 6 (evenMask 217) (s25280,get4 s25280 0) p25280).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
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
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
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
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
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
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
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
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 53] [60] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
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
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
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
  have Z6679 := (m.poolC false [53, 57] [60] 0 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h12 h16 h44 h60 h64 h76 h79 h80 h84 h88 h103 h104 h106 h124 h126
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u109 (R u103 (R u79 Z2423 79) 103) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s25280 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4350,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1108,Z5179,Z1108,Z1108⟩,⟨Z1969,Z6496,Z1969,Z1969⟩,⟨Z3038,(R Z7550 u44 44),Z3038,Z3038⟩⟩,⟨⟨(R u84 Z183 84),(R Z4564 u106 106),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1333,(R Z5568 u106 106),Z1333,Z1333⟩,⟨(R (R (R Z2292 u76 76) u106 106) u124 124),(R Z6757 u44 44),(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R (R Z2292 u76 76) u106 106) u124 124)⟩,⟨Z3375,Z7725,Z3375,Z3375⟩⟩,⟨⟨(R u104 Z392 104),Z4804,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R u93 Z1485 93),Z5724,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2528 49),(R Z6952 u44 44),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3716⟩,⟨⟨(R u16 Z792 16),Z4893,(R u16 Z792 16),(R u16 Z792 16)⟩,⟨Z1723,Z6048,Z1723,Z1723⟩,⟨(R Z2786 u126 126),(R Z7233 u88 88),(R Z2786 u126 126),(R Z2786 u126 126)⟩,Z3998⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4406,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1153,(R Z5436 u106 106),Z1153,Z1153⟩,⟨(R u104 (R u103 Z2064 103) 104),Z6564,(R u104 (R u103 Z2064 103) 104),(R u104 (R u103 Z2064 103) 104)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7595,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z276,Z4606,Z276,Z276⟩,⟨Z1368,Z5612,Z1368,Z1368⟩,⟨(R u109 Z2323 109),Z6801,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3527,Z7761,Z3527,Z3527⟩⟩,⟨⟨Z502,Z4825,Z502,Z502⟩,⟨(R u29 Z1506 29),(R Z5769 u106 106),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2576 49),Z7027,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3773⟩,⟨⟨(R Z907 u20 20),Z5098,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1789,(R Z6144 u44 44),Z1789,Z1789⟩,⟨Z2847,(R (R Z7277 u44 44) u64 64),Z2847,Z2847⟩,Z4034⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4463 u126 126),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1198 u88 88),Z5472,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u109 Z2128 109),Z6656,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z3242,(R Z7638 u88 88),Z3242,Z3242⟩⟩,⟨⟨Z299,Z4691,Z299,Z299⟩,⟨Z1407,(R Z5652 u126 126),Z1407,Z1407⟩,⟨(R u109 Z2364 109),(R Z6841 u44 44),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3575,(R Z7795 u64 64),Z3575,Z3575⟩⟩,⟨⟨(R u12 Z567 12),Z4844,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u29 Z1566 29),(R Z5816 u126 126),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2616 113),(R (R Z7111 u44 44) u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3830⟩,⟨⟨(R u84 Z967 84),Z5126,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u104 Z1850 104),Z6284,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u113 Z2928 113),(R Z7352 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩,Z4146⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4527 u106 106),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1227 u20 20),Z5526,(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨Z2219,(R Z6712 u64 64),Z2219,Z2219⟩,⟨Z3317,(R Z7680 u88 88),Z3317,Z3317⟩⟩,⟨⟨(R u103 (R u79 Z344 79) 103),Z4755,(R u103 (R u79 Z344 79) 103),(R u103 (R u79 Z344 79) 103)⟩,⟨(R u60 (R u12 Z1432 12) 60),Z5694,(R u60 (R u12 Z1432 12) 60),(R u60 (R u12 Z1432 12) 60)⟩,⟨(R u113 Z2510 113),(R Z6867 u44 44),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3649,(R (R Z7832 u44 44) u64 64),Z3649,Z3649⟩⟩,⟨⟨Z715,(R Z4866 u126 126),Z715,Z715⟩,⟨Z1645,Z5976,Z1645,Z1645⟩,⟨(R u113 Z2720 113),(R Z7156 u44 44),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3879⟩,⟨⟨(R (R u84 Z1037 84) u88 88),(R Z5150 u106 106),(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6416,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R (R Z2994 u124 124) u126 126),(R Z7507 u88 88),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩,Z4175⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4356,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1119,(R Z5185 u126 126),Z1119,Z1119⟩,⟨(R u104 (R u103 Z2009 103) 104),Z6520,(R u104 (R u103 Z2009 103) 104),(R u104 (R u103 Z2009 103) 104)⟩,⟨(R Z3048 u124 124),(R Z7563 u64 64),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R u65 Z221 65),Z4576,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1347,(R Z5582 u126 126),Z1347,Z1347⟩,⟨(R u45 Z2298 45),(R Z6763 u64 64),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3434,(R Z7732 u64 64),Z3434,Z3434⟩⟩,⟨⟨(R u65 Z440 65),Z4809,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1490 93),(R (R Z5736 u106 106) u126 126),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2532 49),Z6966,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3722⟩,⟨⟨(R u16 Z797 16),(R Z4899 u126 126),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨Z1735,Z6068,Z1735,Z1735⟩,⟨Z2817,Z7243,Z2817,Z2817⟩,Z4007⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4426,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1160,Z5444,Z1160,Z1160⟩,⟨(R u104 Z2070 104),Z6580,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7612 u44 44),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z285,(R Z4651 u106 106),Z285,Z285⟩,⟨Z1380,(R Z5623 u126 126),Z1380,Z1380⟩,⟨(R u45 Z2330 45),Z6808,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3534,(R Z7767 u64 64),Z3534,Z3534⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4829,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u29 Z1510 29),(R Z5777 u126 126),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2588 49),(R Z7033 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3799⟩,⟨⟨(R u84 Z924 84),Z5105,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1818,(R Z6168 u64 64),Z1818,Z1818⟩,⟨(R (R Z2866 u40 40) u64 64),Z7285,(R (R Z2866 u40 40) u64 64),(R (R Z2866 u40 40) u64 64)⟩,(R Z4043 u126 126)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4487 u106 106),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1205,Z5480,Z1205,Z1205⟩,⟨(R Z2158 u44 44),(R Z6672 u64 64),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R Z3261 u111 111),(R Z7647 u88 88),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨(R (R Z324 u15 15) u39 39),(R Z4702 u126 126),(R (R Z324 u15 15) u39 39),(R (R Z324 u15 15) u39 39)⟩,⟨Z1411,Z5658,Z1411,Z1411⟩,⟨Z2435,Z6846,Z2435,Z2435⟩,⟨Z3591,(R Z7820 u44 44),Z3591,Z3591⟩⟩,⟨⟨(R u12 Z573 12),Z4849,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u93 (R u79 Z1582 79) 93),(R Z5846 u106 106),(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,⟨(R u60 Z2639 60),(R Z7130 u44 44),(R u60 Z2639 60),(R u60 Z2639 60)⟩,Z3860⟩,⟨⟨Z988,(R Z5131 u106 106),Z988,Z988⟩,⟨Z1854,Z6364,Z1854,Z1854⟩,⟨Z2942,(R Z7361 u64 64),Z2942,Z2942⟩,Z4152⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4536,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u93 Z1281 93),Z5532,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2229,Z6735,Z2229,Z2229⟩,⟨Z3333,(R (R Z7687 u64 64) u88 88),Z3333,Z3333⟩⟩,⟨⟨(R u16 Z355 16),Z4759,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨(R u84 Z1450 84),Z5701,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u113 Z2514 113),Z6876,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3656,(R Z7842 u64 64),Z3656,Z3656⟩⟩,⟨⟨(R (R Z721 u77 77) u80 80),Z4871,(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨(R (R Z1656 u80 80) u88 88),Z5989,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨Z2746,(R Z7169 u64 64),Z2746,Z2746⟩,Z3883⟩,⟨⟨(R (R u84 Z1041 84) u88 88),Z5156,(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨Z1930,Z6436,Z1930,Z1930⟩,⟨(R (R (R Z2998 u106 106) u124 124) u126 126),Z7517,(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩,(R Z4184 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4378,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1142 u88 88),(R Z5192 u126 126),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R (R u103 Z2029 103) u111 111),Z6533,(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,⟨(R u60 Z3054 60),(R Z7573 u88 88),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z261,Z4587,Z261,Z261⟩,⟨Z1353,Z5594,Z1353,Z1353⟩,⟨(R u45 Z2305 45),(R Z6772 u44 44),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3491,(R Z7748 u44 44),Z3491,Z3491⟩⟩,⟨⟨(R u65 Z452 65),Z4814,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u93 Z1497 93),(R Z5741 u126 126),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2552 113),(R Z6979 u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3756⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5089,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1760 u106 106),Z6084,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u103 Z2823 103),Z7254,(R u103 Z2823 103),(R u103 Z2823 103)⟩,Z4016⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4443 u106 106),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1169,Z5455,Z1169,Z1169⟩,⟨(R u104 Z2074 104),Z6596,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R Z3182 u64 64),(R Z7616 u44 44),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z290,(R (R Z4666 u106 106) u126 126),Z290,Z290⟩,⟨Z1384,(R (R Z5636 u106 106) u126 126),Z1384,Z1384⟩,⟨(R u45 Z2334 45),(R Z6817 u64 64),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3546,(R Z7778 u44 44),Z3546,Z3546⟩⟩,⟨⟨(R u79 Z550 79),Z4834,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u93 Z1531 93),Z5782,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2602 113),(R Z7083 u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3818⟩,⟨⟨Z934,Z5115,Z934,Z934⟩,⟨Z1834,(R Z6208 u44 44),Z1834,Z1834⟩,⟨(R u104 Z2872 104),(R Z7292 u64 64),(R u104 Z2872 104),(R u104 Z2872 104)⟩,Z4048⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4498,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1215,(R Z5501 u126 126),Z1215,Z1215⟩,⟨(R Z2210 u44 44),Z6681,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3300,(R (R Z7667 u44 44) u88 88),Z3300,Z3300⟩⟩,⟨⟨(R u79 Z331 79),Z4708,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u12 Z1416 12),Z5667,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u104 Z2475 104),Z6852,(R u104 Z2475 104),(R u104 Z2475 104)⟩,⟨Z3619,(R Z7824 u44 44),Z3619,Z3619⟩⟩,⟨⟨(R u16 (R u12 Z582 12) 16),Z4854,(R u16 (R u12 Z582 12) 16),(R u16 (R u12 Z582 12) 16)⟩,⟨(R u93 Z1592 93),(R Z5855 u126 126),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u84 Z2664 84),(R Z7136 u64 64),(R u84 Z2664 84),(R u84 Z2664 84)⟩,Z3866⟩,⟨⟨(R u84 Z1023 84),Z5139,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1858,Z6384,Z1858,Z1858⟩,⟨(R u60 Z2950 60),Z7390,(R u60 Z2950 60),(R u60 Z2950 60)⟩,(R Z4162 u106 106)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4546 u126 126),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1304,Z5537,Z1304,Z1304⟩,⟨(R Z2236 u111 111),Z6743,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3341,(R Z7704 u64 64),Z3341,Z3341⟩⟩,⟨⟨(R u16 Z361 16),Z4764,(R u16 Z361 16),(R u16 Z361 16)⟩,⟨(R u29 Z1470 29),Z5713,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u113 Z2518 113),(R Z6882 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3675,(R Z7847 u64 64),Z3675,Z3675⟩⟩,⟨⟨(R (R (R u79 (R Z772 u77 77) 79) u80 80) u111 111),(R Z4883 u106 106),(R (R (R u79 (R Z772 u77 77) 79) u80 80) u111 111),(R (R (R u79 (R Z772 u77 77) 79) u80 80) u111 111)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6001 u44 44),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2754,(R Z7187 u64 64),Z2754,Z2754⟩,Z3977⟩,⟨⟨(R u93 Z1070 93),Z5161,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1948 u40 40),(R Z6452 u88 88),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u60 Z3003 60),(R Z7530 u64 64),(R u60 Z3003 60),(R u60 Z3003 60)⟩,Z4315⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4395 u106 106),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1146,Z5427,Z1146,Z1146⟩,⟨(R u104 (R u103 Z2060 103) 104),Z6548,(R u104 (R u103 Z2060 103) 104),(R u104 (R u103 Z2060 103) 104)⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),Z7588,(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩,⟨⟨Z268,Z4599,Z268,Z268⟩,⟨Z1357,Z5604,Z1357,Z1357⟩,⟨(R u109 Z2314 109),(R Z6794 u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3500,(R Z7752 u44 44),Z3500,Z3500⟩⟩,⟨⟨(R u12 Z472 12),Z4820,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R u29 Z1502 29),Z5746,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2556 113),(R Z7002 u44 44),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3762⟩,⟨⟨Z883,Z5093,Z883,Z883⟩,⟨Z1765,Z6120,Z1765,Z1765⟩,⟨Z2835,(R Z7272 u44 44),Z2835,Z2835⟩,Z4028⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4451,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1193,Z5463,Z1193,Z1193⟩,⟨Z2083,(R Z6640 u44 44),Z2083,Z2083⟩,⟨(R Z3233 u64 64),(R Z7626 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z295,Z4676,Z295,Z295⟩,⟨Z1395,(R Z5645 u126 126),Z1395,Z1395⟩,⟨(R u45 Z2338 45),(R Z6832 u44 44),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3566,(R Z7786 u64 64),Z3566,Z3566⟩⟩,⟨⟨(R u79 Z557 79),Z4839,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u29 Z1554 29),Z5806,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2612 113),Z7097,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3826⟩,⟨⟨(R Z958 u20 20),(R Z5120 u106 106),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u104 Z1845 104),(R Z6248 u88 88),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u104 Z2880 104),(R Z7331 u64 64),(R u104 Z2880 104),(R u104 Z2880 104)⟩,Z4134⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4516,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1222 u20 20),Z5516,(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨(R Z2214 u44 44),Z6696,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R (R Z3313 u124 124) u126 126),(R (R Z7671 u44 44) u88 88),(R (R Z3313 u124 124) u126 126),(R (R Z3313 u124 124) u126 126)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4731 u126 126),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u60 (R u12 Z1423 12) 60),(R Z5678 u126 126),(R u60 (R u12 Z1423 12) 60),(R u60 (R u12 Z1423 12) 60)⟩,⟨(R u113 Z2506 113),(R Z6863 u44 44),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3639,(R Z7828 u44 44),Z3639,Z3639⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4859,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1606,(R Z5868 u126 126),Z1606,Z1606⟩,⟨(R Z2675 u124 124),(R Z7152 u44 44),(R Z2675 u124 124),(R Z2675 u124 124)⟩,Z3875⟩,⟨⟨(R u84 Z1030 84),Z5144,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R u104 Z1863 104),(R Z6400 u64 64),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u60 Z2961 60),Z7491,(R u60 Z2961 60),(R u60 Z2961 60)⟩,Z4170⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4550,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1322,(R Z5549 u126 126),Z1322,Z1322⟩,⟨(R Z2241 u111 111),Z6750,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3357,(R Z7715 u44 44),Z3357,Z3357⟩⟩,⟨⟨(R u16 Z370 16),Z4800,(R u16 Z370 16),(R u16 Z370 16)⟩,⟨(R u29 Z1475 29),Z5719,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u49 Z2523 49),Z6912,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3708⟩,⟨⟨(R u16 (R u12 Z788 12) 16),(R Z4888 u106 106),(R u16 (R u12 Z788 12) 16),(R u16 (R u12 Z788 12) 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6016,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2781 u126 126),Z7212,(R Z2781 u126 126),(R Z2781 u126 126)⟩,Z3990⟩,⟨⟨Z1091,(R Z5174 u106 106),Z1091,Z1091⟩,⟨(R u104 Z1963 104),(R Z6472 u88 88),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u60 Z3009 60),(R Z7546 u44 44),(R u60 Z3009 60),(R u60 Z3009 60)⟩,Z4327⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4351,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1111,(R Z5181 u126 126),Z1111,Z1111⟩,⟨(R u104 (R u103 Z2004 103) 104),Z6500,(R u104 (R u103 Z2004 103) 104),(R u104 (R u103 Z2004 103) 104)⟩,⟨Z3044,(R (R Z7551 u44 44) u64 64),Z3044,Z3044⟩⟩,⟨⟨(R u84 Z186 84),Z4568,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1336,Z5577,Z1336,Z1336⟩,⟨(R (R Z2293 u76 76) u124 124),Z6759,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨Z3382,(R Z7726 u64 64),Z3382,Z3382⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R Z4806 u106 106),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u93 Z1486 93),(R Z5732 u106 106),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2529 49),Z6956,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3718⟩,⟨⟨(R u16 (R u12 Z794 12) 16),Z4894,(R u16 (R u12 Z794 12) 16),(R u16 (R u12 Z794 12) 16)⟩,⟨Z1725,Z6052,Z1725,Z1725⟩,⟨Z2787,(R Z7235 u88 88),Z2787,Z2787⟩,Z3999⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4407,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1154,Z5438,Z1154,Z1154⟩,⟨(R u104 (R u103 Z2065 103) 104),(R Z6568 u64 64),(R u104 (R u103 Z2065 103) 104),(R u104 (R u103 Z2065 103) 104)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z7596 u64 64),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z281,(R Z4614 u126 126),Z281,Z281⟩,⟨Z1369,(R Z5615 u126 126),Z1369,Z1369⟩,⟨(R u109 Z2325 109),Z6802,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3528,(R Z7762 u64 64),Z3528,Z3528⟩⟩,⟨⟨(R Z506 u76 76),Z4826,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u29 Z1507 29),(R (R Z5772 u106 106) u126 126),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2578 49),Z7028,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3774⟩,⟨⟨(R u84 Z920 84),(R Z5100 u126 126),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R Z1791 u39 39),Z6148,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2853,Z7280,Z2853,Z2853⟩,Z4035⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4470,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1199 u88 88),Z5476,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R Z2133 u106 106),Z6660,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3244,(R Z7640 u88 88),Z3244,Z3244⟩⟩,⟨⟨Z300,Z4694,Z300,Z300⟩,⟨Z1408,Z5653,Z1408,Z1408⟩,⟨(R u45 Z2383 45),Z6843,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3578,(R Z7796 u64 64),Z3578,Z3578⟩⟩,⟨⟨(R u12 Z568 12),Z4845,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u29 Z1568 29),(R Z5838 u106 106),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2617 113),(R (R Z7117 u64 64) u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3854⟩,⟨⟨(R u84 Z968 84),Z5127,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u104 Z1851 104),Z6288,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u113 Z2933 113),(R Z7355 u44 44),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z4147⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4531,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1254,Z5527,Z1254,Z1254⟩,⟨Z2223,Z6726,Z2223,Z2223⟩,⟨Z3318,(R (R Z7681 u64 64) u88 88),Z3318,Z3318⟩⟩,⟨⟨(R u103 (R u79 Z346 79) 103),Z4756,(R u103 (R u79 Z346 79) 103),(R u103 (R u79 Z346 79) 103)⟩,⟨Z1440,Z5697,Z1440,Z1440⟩,⟨(R u113 Z2511 113),(R (R Z6868 u44 44) u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3651,Z7835,Z3651,Z3651⟩⟩,⟨⟨(R (R Z718 u77 77) u80 80),Z4867,(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5980,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨Z2734,(R (R Z7157 u44 44) u64 64),Z2734,Z2734⟩,Z3880⟩,⟨⟨(R (R u84 Z1038 84) u88 88),Z5151,(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z6424 u44 44),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R (R (R Z2995 u106 106) u124 124) u126 126),(R Z7509 u88 88),(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R (R Z2995 u106 106) u124 124) u126 126)⟩,Z4176⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4362 u126 126),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1127,Z5186,Z1127,Z1127⟩,⟨(R u104 (R u103 Z2010 103) 104),Z6524,(R u104 (R u103 Z2010 103) 104),(R u104 (R u103 Z2010 103) 104)⟩,⟨(R Z3049 u124 124),(R Z7565 u64 64),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4583 u126 126),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1348,Z5583,Z1348,Z1348⟩,⟨(R u45 Z2301 45),Z6766,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3456,(R Z7734 u44 44),Z3456,Z3456⟩⟩,⟨⟨(R u65 Z441 65),(R Z4811 u126 126),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1492 93),(R Z5737 u106 106),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2549 113),(R Z6970 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3733⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4900,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1736,(R Z6076 u44 44),Z1736,Z1736⟩,⟨Z2820,Z7245,Z2820,Z2820⟩,Z4008⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4427,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1161,Z5448,Z1161,Z1161⟩,⟨(R u104 Z2071 104),Z6584,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R Z3179 u64 64),(R Z7613 u44 44),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z287,(R Z4655 u106 106),Z287,Z287⟩,⟨Z1381,Z5624,Z1381,Z1381⟩,⟨(R u45 Z2331 45),Z6809,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3536,(R Z7768 u64 64),Z3536,Z3536⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z4831 u106 106),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R u93 Z1527 93),Z5778,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2589 49),Z7055,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3800⟩,⟨⟨(R u84 Z925 84),Z5109,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨Z1821,Z6184,Z1821,Z1821⟩,⟨Z2868,(R Z7286 u64 64),Z2868,Z2868⟩,(R Z4044 u126 126)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4492,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1209,(R Z5490 u106 106),Z1209,Z1209⟩,⟨(R Z2159 u44 44),Z6676,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R Z3263 u111 111),(R (R Z7651 u64 64) u88 88),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨(R (R Z325 u15 15) u39 39),(R Z4703 u126 126),(R (R Z325 u15 15) u39 39),(R (R Z325 u15 15) u39 39)⟩,⟨Z1412,Z5659,Z1412,Z1412⟩,⟨(R (R (R Z2456 u40 40) u44 44) u64 64),(R Z6847 u64 64),(R (R (R Z2456 u40 40) u44 44) u64 64),(R (R (R Z2456 u40 40) u44 44) u64 64)⟩,⟨Z3613,(R Z7821 u44 44),Z3613,Z3613⟩⟩,⟨⟨(R u16 (R u12 Z576 12) 16),Z4850,(R u16 (R u12 Z576 12) 16),(R u16 (R u12 Z576 12) 16)⟩,⟨(R u93 Z1583 93),(R (R Z5848 u106 106) u126 126),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u60 Z2645 60),Z7132,(R u60 Z2645 60),(R u60 Z2645 60)⟩,Z3861⟩,⟨⟨(R u84 Z1017 84),Z5133,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u104 Z1855 104),Z6368,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨Z2946,(R Z7369 u64 64),Z2946,Z2946⟩,Z4154⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4538,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u93 Z1286 93),Z5533,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2230,Z6738,Z2230,Z2230⟩,⟨Z3335,(R Z7690 u44 44),Z3335,Z3335⟩⟩,⟨⟨Z356,(R Z4761 u106 106),Z356,Z356⟩,⟨(R (R Z1462 u76 76) u124 124),(R Z5703 u126 126),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u113 Z2515 113),(R Z6877 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3671,Z7844,Z3671,Z3671⟩⟩,⟨⟨(R Z722 u77 77),Z4872,(R Z722 u77 77),(R Z722 u77 77)⟩,⟨(R (R Z1657 u80 80) u88 88),Z5992,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨Z2748,(R Z7172 u64 64),Z2748,Z2748⟩,Z3884⟩,⟨⟨Z1042,(R Z5158 u106 106),Z1042,Z1042⟩,⟨Z1943,Z6440,Z1943,Z1943⟩,⟨Z2999,(R Z7521 u64 64),Z2999,Z2999⟩,Z4186⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4379,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1143 u88 88),Z5420,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u104 (R u103 Z2057 103) 104),Z6536,(R u104 (R u103 Z2057 103) 104),(R u104 (R u103 Z2057 103) 104)⟩,⟨(R u60 Z3056 60),(R (R Z7577 u64 64) u88 88),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z262,Z4588,Z262,Z262⟩,⟨Z1354,Z5599,Z1354,Z1354⟩,⟨(R u45 Z2306 45),Z6774,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3495,(R Z7749 u44 44),Z3495,Z3495⟩⟩,⟨⟨(R Z455 u77 77),Z4815,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5742,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u113 Z2553 113),(R (R Z6981 u64 64) u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3758⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5090,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1761,Z6088,Z1761,Z1761⟩,⟨(R u103 Z2827 103),(R Z7256 u64 64),(R u103 Z2827 103),(R u103 Z2827 103)⟩,(R Z4023 u106 106)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4444 u106 106),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1170,Z5458,Z1170,Z1170⟩,⟨(R u104 Z2075 104),(R Z6600 u64 64),(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨Z3183,(R (R Z7617 u44 44) u64 64),Z3183,Z3183⟩⟩,⟨⟨Z291,(R (R Z4667 u106 106) u126 126),Z291,Z291⟩,⟨Z1385,Z5638,Z1385,Z1385⟩,⟨(R u45 Z2335 45),(R (R Z6822 u44 44) u88 88),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3547,(R Z7779 u44 44),Z3547,Z3547⟩⟩,⟨⟨(R u79 Z551 79),(R Z4836 u126 126),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u93 Z1532 93),(R Z5788 u126 126),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2603 113),Z7085,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3820⟩,⟨⟨Z936,Z5116,Z936,Z936⟩,⟨(R (R Z1839 u40 40) u44 44),Z6212,(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨(R u104 Z2874 104),(R Z7308 u88 88),(R u104 Z2874 104),(R u104 Z2874 104)⟩,Z4130⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4507 u126 126),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1216,Z5502,Z1216,Z1216⟩,⟨(R Z2211 u44 44),Z6683,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3310,(R (R Z7668 u44 44) u88 88),Z3310,Z3310⟩⟩,⟨⟨(R u79 Z334 79),(R Z4714 u126 126),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u60 Z1417 60),Z5668,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u104 Z2478 104),Z6853,(R u104 Z2478 104),(R u104 Z2478 104)⟩,⟨Z3620,(R Z7825 u44 44),Z3620,Z3620⟩⟩,⟨⟨(R (R u12 Z589 12) u44 44),Z4855,(R (R u12 Z589 12) u44 44),(R (R u12 Z589 12) u44 44)⟩,⟨(R u93 (R u79 Z1593 79) 93),Z5856,(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u84 Z2667 84),(R Z7138 u44 44),(R u84 Z2667 84),(R u84 Z2667 84)⟩,Z3868⟩,⟨⟨(R u84 Z1024 84),(R Z5141 u106 106),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1859,Z6388,Z1859,Z1859⟩,⟨Z2952,(R Z7394 u64 64),Z2952,Z2952⟩,(R Z4163 u106 106)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4547 u126 126),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1307,Z5538,Z1307,Z1307⟩,⟨(R Z2237 u111 111),Z6744,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3351,(R Z7712 u44 44),Z3351,Z3351⟩⟩,⟨⟨(R u16 Z364 16),(R Z4766 u126 126),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨(R u29 Z1471 29),(R Z5715 u126 126),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u113 Z2519 113),(R Z6883 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3677,(R Z7848 u64 64),Z3677,Z3677⟩⟩,⟨⟨(R (R (R u79 (R Z773 u77 77) 79) u80 80) u111 111),(R Z4884 u106 106),(R (R (R u79 (R Z773 u77 77) 79) u80 80) u111 111),(R (R (R u79 (R Z773 u77 77) 79) u80 80) u111 111)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6004 u44 44),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2757,(R Z7203 u88 88),Z2757,Z2757⟩,Z3978⟩,⟨⟨(R u93 Z1076 93),(R Z5163 u126 126),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1949,(R Z6456 u88 88),Z1949,Z1949⟩,⟨(R u60 Z3005 60),(R Z7532 u44 44),(R u60 Z3005 60),(R u60 Z3005 60)⟩,Z4318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4402,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1147 u88 88),Z5430,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u104 (R u103 Z2061 103) 104),Z6552,(R u104 (R u103 Z2061 103) 104),(R u104 (R u103 Z2061 103) 104)⟩,⟨(R (R u60 (R Z3077 u44 44) 60) u64 64),(R Z7590 u44 44),(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩⟩,⟨⟨Z269,Z4602,Z269,Z269⟩,⟨Z1358,(R Z5606 u126 126),Z1358,Z1358⟩,⟨(R u109 Z2315 109),Z6796,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3501,(R (R Z7753 u44 44) u64 64),Z3501,Z3501⟩⟩,⟨⟨(R u12 Z473 12),Z4821,(R u12 Z473 12),(R u12 Z473 12)⟩,⟨(R u29 Z1503 29),Z5749,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2557 113),(R Z7016 u44 44),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3763⟩,⟨⟨(R Z904 u20 20),(R Z5095 u106 106),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R Z1786 u39 39),Z6128,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨Z2840,(R Z7273 u44 44),Z2840,Z2840⟩,Z4030⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4452,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1195 u88 88),Z5468,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u45 Z2084 45),(R Z6644 u44 44),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z3234 u64 64),(R Z7629 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z296,Z4679,Z296,Z296⟩,⟨Z1396,Z5646,Z1396,Z1396⟩,⟨(R u45 Z2339 45),Z6834,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3569,Z7789,Z3569,Z3569⟩⟩,⟨⟨Z558,Z4840,Z558,Z558⟩,⟨(R u29 Z1555 29),Z5807,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2613 113),(R Z7100 u44 44),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3827⟩,⟨⟨(R Z959 u20 20),Z5122,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1846,Z6252,Z1846,Z1846⟩,⟨(R u104 Z2883 104),(R (R Z7336 u44 44) u88 88),(R u104 Z2883 104),(R u104 Z2883 104)⟩,Z4135⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4518,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1223 u20 20),Z5517,(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨Z2215,(R Z6700 u64 64),Z2215,Z2215⟩,⟨(R Z3314 u126 126),(R (R (R Z7672 u44 44) u64 64) u88 88),(R Z3314 u126 126),(R Z3314 u126 126)⟩⟩,⟨⟨(R u103 (R u79 Z341 79) 103),(R Z4732 u126 126),(R u103 (R u79 Z341 79) 103),(R u103 (R u79 Z341 79) 103)⟩,⟨(R u12 Z1425 12),Z5679,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u113 Z2507 113),(R Z6864 u44 44),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3641,(R (R Z7829 u44 44) u64 64),Z3641,Z3641⟩⟩,⟨⟨Z671,(R Z4861 u106 106),Z671,Z671⟩,⟨(R u16 Z1623 16),(R Z5871 u126 126),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u49 Z2682 49),(R Z7153 u44 44),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3876⟩,⟨⟨(R u84 Z1031 84),(R Z5146 u126 126),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1868,(R Z6404 u88 88),Z1868,Z1868⟩,⟨(R u60 Z2962 60),(R Z7494 u44 44),(R u60 Z2962 60),(R u60 Z2962 60)⟩,Z4171⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4551,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1327,Z5554,Z1327,Z1327⟩,⟨Z2273,Z6751,Z2273,Z2273⟩,⟨Z3359,(R Z7716 u44 44),Z3359,Z3359⟩⟩,⟨⟨Z380,Z4801,Z380,Z380⟩,⟨(R u29 Z1477 29),Z5720,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u49 Z2524 49),Z6914,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3710⟩,⟨⟨(R u16 (R u12 Z789 12) 16),Z4889,(R u16 (R u12 Z789 12) 16),(R u16 (R u12 Z789 12) 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6020,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2782 u126 126),(R Z7214 u64 64),(R Z2782 u126 126),(R Z2782 u126 126)⟩,Z3991⟩,⟨⟨Z1095,(R (R Z5176 u106 106) u126 126),Z1095,Z1095⟩,⟨(R u104 Z1964 104),(R Z6484 u88 88),(R u104 Z1964 104),(R u104 Z1964 104)⟩,⟨Z3018,(R Z7547 u44 44),Z3018,Z3018⟩,Z4334⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4352,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1114,Z5182,Z1114,Z1114⟩,⟨(R u104 (R u103 Z2006 103) 104),(R Z6508 u44 44),(R u104 (R u103 Z2006 103) 104),(R u104 (R u103 Z2006 103) 104)⟩,⟨(R Z3046 u124 124),Z7559,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R Z189 u76 76),Z4571,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1343,(R Z5579 u126 126),Z1343,Z1343⟩,⟨(R (R (R Z2294 u76 76) u106 106) u124 124),Z6760,(R (R (R Z2294 u76 76) u106 106) u124 124),(R (R (R Z2294 u76 76) u106 106) u124 124)⟩,⟨Z3385,(R Z7729 u64 64),Z3385,Z3385⟩⟩,⟨⟨Z429,Z4807,Z429,Z429⟩,⟨(R u93 Z1488 93),(R Z5733 u106 106),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2530 49),(R Z6958 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3719⟩,⟨⟨(R u16 (R u12 Z795 12) 16),(R Z4896 u126 126),(R u16 (R u12 Z795 12) 16),(R u16 (R u12 Z795 12) 16)⟩,⟨Z1729,(R Z6056 u88 88),Z1729,Z1729⟩,⟨Z2796,(R (R Z7237 u64 64) u88 88),Z2796,Z2796⟩,Z4002⟩⟩,⟨⟨⟨Z35,Z4408,Z35,Z35⟩,⟨Z1155,Z5439,Z1155,Z1155⟩,⟨(R u104 (R u103 Z2066 103) 104),(R Z6573 u44 44),(R u104 (R u103 Z2066 103) 104),(R u104 (R u103 Z2066 103) 104)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7598 u44 44),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z282,(R Z4615 u126 126),Z282,Z282⟩,⟨Z1370,(R Z5618 u106 106),Z1370,Z1370⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u111 111),Z6803,(R (R u109 (R Z2328 u77 77) 109) u111 111),(R (R u109 (R Z2328 u77 77) 109) u111 111)⟩,⟨Z3531,Z7763,Z3531,Z3531⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4827,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u29 Z1508 29),Z5774,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2579 49),Z7029,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3793⟩,⟨⟨(R u84 Z921 84),Z5101,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u103 Z1796 103),Z6160,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R (R Z2861 u40 40) u64 64),(R Z7282 u64 64),(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩,Z4036⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4471,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1203,Z5477,Z1203,Z1203⟩,⟨Z2156,Z6664,Z2156,Z2156⟩,⟨(R Z3258 u111 111),(R (R Z7642 u64 64) u88 88),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨(R Z321 u15 15),Z4695,(R Z321 u15 15),(R Z321 u15 15)⟩,⟨Z1409,Z5654,Z1409,Z1409⟩,⟨(R u45 Z2385 45),Z6844,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3579,(R Z7818 u44 44),Z3579,Z3579⟩⟩,⟨⟨(R u16 (R u12 Z570 12) 16),(R Z4847 u126 126),(R u16 (R u12 Z570 12) 16),(R u16 (R u12 Z570 12) 16)⟩,⟨(R u93 Z1580 93),(R Z5843 u106 106),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2626,(R Z7121 u44 44),Z2626,Z2626⟩,Z3858⟩,⟨⟨(R u84 Z970 84),Z5128,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1852,(R Z6292 u64 64),Z1852,Z1852⟩,⟨(R u113 Z2934 113),Z7357,(R u113 Z2934 113),(R u113 Z2934 113)⟩,Z4148⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4534,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u29 Z1255 29),Z5528,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2224,Z6731,Z2224,Z2224⟩,⟨Z3325,(R (R Z7684 u64 64) u88 88),Z3325,Z3325⟩⟩,⟨⟨Z353,Z4757,Z353,Z353⟩,⟨(R u84 Z1441 84),Z5698,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u113 Z2512 113),(R Z6873 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3653,(R Z7836 u64 64),Z3653,Z3653⟩⟩,⟨⟨(R (R Z719 u77 77) u80 80),(R Z4869 u106 106),(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨(R Z1654 u88 88),(R Z5984 u88 88),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2737,Z7165,Z2737,Z2737⟩,Z3881⟩,⟨⟨(R u84 Z1039 84),Z5152,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R u109 Z1917 109),Z6428,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R (R Z2996 u106 106) u124 124),(R (R Z7511 u64 64) u88 88),(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩,(R Z4182 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4363 u126 126),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1131,(R Z5188 u126 126),Z1131,Z1131⟩,⟨(R u104 (R u103 Z2013 103) 104),Z6528,(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,⟨(R Z3050 u124 124),(R Z7566 u64 64),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R Z244 u77 77),(R Z4584 u126 126),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1349,Z5587,Z1349,Z1349⟩,⟨(R u45 Z2302 45),Z6769,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3488,Z7738,Z3488,Z3488⟩⟩,⟨⟨(R u65 Z446 65),Z4812,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1493 93),Z5738,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2550 113),(R (R Z6975 u44 44) u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3735⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4903 u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1737,Z6080,Z1737,Z1737⟩,⟨(R u103 Z2821 103),(R Z7247 u64 64),(R u103 Z2821 103),(R u103 Z2821 103)⟩,Z4012⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4432,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1165,Z5450,Z1165,Z1165⟩,⟨(R u104 Z2072 104),Z6588,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R Z3180 u64 64),(R Z7614 u44 44),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z288,(R Z4656 u106 106),Z288,Z288⟩,⟨Z1382,(R Z5633 u106 106),Z1382,Z1382⟩,⟨(R u45 Z2332 45),(R Z6811 u44 44),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3540,(R Z7776 u44 44),Z3540,Z3540⟩⟩,⟨⟨Z512,Z4832,Z512,Z512⟩,⟨(R u93 Z1528 93),Z5779,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2590 49),Z7063,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3803⟩,⟨⟨Z926,Z5110,Z926,Z926⟩,⟨Z1822,(R Z6188 u88 88),Z1822,Z1822⟩,⟨(R u104 Z2869 104),(R Z7289 u64 64),(R u104 Z2869 104),(R u104 Z2869 104)⟩,Z4046⟩⟩,⟨⟨⟨Z87,Z4495,Z87,Z87⟩,⟨Z1210,(R (R Z5492 u106 106) u126 126),Z1210,Z1210⟩,⟨Z2189,Z6679,Z2189,Z2189⟩,⟨Z3298,(R (R Z7653 u44 44) u88 88),Z3298,Z3298⟩⟩,⟨⟨(R u79 Z328 79),(R Z4704 u126 126),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1413,Z5662,Z1413,Z1413⟩,⟨(R u104 Z2472 104),(R Z6849 u44 44),(R u104 Z2472 104),(R u104 Z2472 104)⟩,⟨Z3614,(R (R Z7822 u44 44) u64 64),Z3614,Z3614⟩⟩,⟨⟨(R u16 (R u12 Z577 12) 16),(R Z4852 u106 106),(R u16 (R u12 Z577 12) 16),(R u16 (R u12 Z577 12) 16)⟩,⟨(R u93 Z1590 93),(R Z5849 u106 106),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R Z2651 u20 20),Z7133,(R Z2651 u20 20),(R Z2651 u20 20)⟩,Z3863⟩,⟨⟨(R u84 Z1018 84),Z5134,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u104 Z1856 104),(R Z6376 u44 44),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u60 Z2947 60),(R (R Z7382 u44 44) u64 64),(R u60 Z2947 60),(R u60 Z2947 60)⟩,Z4155⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4539,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u93 Z1287 93),(R Z5535 u106 106),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2231,Z6739,Z2231,Z2231⟩,⟨Z3337,(R Z7696 u64 64),Z3337,Z3337⟩⟩,⟨⟨(R u16 Z358 16),Z4762,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨(R u29 Z1468 29),Z5708,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u113 Z2516 113),Z6878,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3672,(R Z7845 u64 64),Z3672,Z3672⟩⟩,⟨⟨(R u79 Z767 79),(R Z4874 u126 126),(R u79 Z767 79),(R u79 Z767 79)⟩,⟨(R (R Z1658 u80 80) u88 88),Z5993,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨Z2749,(R Z7181 u44 44),Z2749,Z2749⟩,Z3885⟩,⟨⟨(R u29 Z1044 29),Z5159,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1945 u40 40),Z6444,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u60 Z3000 60),(R Z7524 u44 44),(R u60 Z3000 60),(R u60 Z3000 60)⟩,Z4187⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4380,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1144 u88 88),Z5422,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u104 (R u103 Z2058 103) 104),(R Z6541 u44 44),(R u104 (R u103 Z2058 103) 104),(R u104 (R u103 Z2058 103) 104)⟩,⟨(R u60 Z3061 60),(R Z7581 u44 44),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z263,(R Z4595 u106 106),Z263,Z263⟩,⟨Z1355,(R Z5601 u106 106),Z1355,Z1355⟩,⟨(R u45 Z2308 45),(R Z6778 u64 64),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3496,(R Z7750 u44 44),Z3496,Z3496⟩⟩,⟨⟨Z459,Z4817,Z459,Z459⟩,⟨Z1500,Z5743,Z1500,Z1500⟩,⟨(R u113 Z2554 113),Z6987,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3759⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5091,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1762 u106 106),Z6092,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u103 Z2830 103),(R Z7258 u44 44),(R u103 Z2830 103),(R u103 Z2830 103)⟩,(R Z4024 u106 106)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4447,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1172,Z5459,Z1172,Z1172⟩,⟨(R u104 Z2076 104),(R Z6632 u44 44),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z3211,Z7623,Z3211,Z3211⟩⟩,⟨⟨Z293,(R Z4671 u106 106),Z293,Z293⟩,⟨Z1389,Z5639,Z1389,Z1389⟩,⟨(R u45 Z2336 45),(R Z6824 u88 88),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3563,(R Z7780 u44 44),Z3563,Z3563⟩⟩,⟨⟨(R u79 Z555 79),Z4837,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u93 Z1534 93),(R (R Z5800 u106 106) u126 126),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2604 113),(R Z7088 u44 44),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3821⟩,⟨⟨Z953,Z5117,Z953,Z953⟩,⟨(R (R Z1840 u40 40) u44 44),(R Z6232 u64 64),(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨Z2877,Z7322,Z2877,Z2877⟩,Z4131⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4508 u126 126),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1217,Z5510,Z1217,Z1217⟩,⟨(R Z2212 u44 44),(R Z6688 u64 64),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R (R Z3311 u124 124) u126 126),(R (R Z7669 u44 44) u88 88),(R (R Z3311 u124 124) u126 126),(R (R Z3311 u124 124) u126 126)⟩⟩,⟨⟨(R u103 (R u79 Z335 79) 103),(R Z4715 u126 126),(R u103 (R u79 Z335 79) 103),(R u103 (R u79 Z335 79) 103)⟩,⟨(R u12 Z1419 12),(R Z5670 u126 126),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R (R Z2484 u80 80) u111 111),Z6854,(R (R Z2484 u80 80) u111 111),(R (R Z2484 u80 80) u111 111)⟩,⟨Z3632,(R (R Z7826 u44 44) u64 64),Z3632,Z3632⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4857 u126 126),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1594 93),(R Z5864 u126 126),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u84 Z2670 84),Z7140,(R u84 Z2670 84),(R u84 Z2670 84)⟩,Z3873⟩,⟨⟨(R u84 Z1025 84),Z5142,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u104 Z1861 104),Z6392,(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R u60 Z2958 60),(R Z7396 u64 64),(R u60 Z2958 60),(R u60 Z2958 60)⟩,Z4166⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4548 u126 126),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1315,(R Z5544 u106 106),Z1315,Z1315⟩,⟨(R Z2238 u111 111),Z6745,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3352,(R Z7713 u44 44),Z3352,Z3352⟩⟩,⟨⟨Z365,Z4767,Z365,Z365⟩,⟨(R u29 Z1473 29),Z5716,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u113 Z2521 113),Z6896,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3679,(R Z7850 u64 64),Z3679,Z3679⟩⟩,⟨⟨(R (R (R u79 (R Z774 u77 77) 79) u80 80) u111 111),(R Z4885 u106 106),(R (R (R u79 (R Z774 u77 77) 79) u80 80) u111 111),(R (R (R u79 (R Z774 u77 77) 79) u80 80) u111 111)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6008,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2773,(R Z7208 u44 44),Z2773,Z2773⟩,Z3979⟩,⟨⟨(R u93 Z1077 93),Z5164,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u104 Z1951 104),(R Z6460 u88 88),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u60 Z3006 60),Z7536,(R u60 Z3006 60),(R u60 Z3006 60)⟩,Z4322⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4403,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1148,Z5433,Z1148,Z1148⟩,⟨(R u104 (R u103 Z2062 103) 104),Z6556,(R u104 (R u103 Z2062 103) 104),(R u104 (R u103 Z2062 103) 104)⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),Z7592,(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩,⟨⟨Z270,Z4603,Z270,Z270⟩,⟨Z1359,Z5607,Z1359,Z1359⟩,⟨(R u109 Z2316 109),Z6797,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3505,Z7754,Z3505,Z3505⟩⟩,⟨⟨(R u12 Z475 12),Z4822,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u29 Z1504 29),(R Z5752 u126 126),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2558 113),(R Z7017 u44 44),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3765⟩,⟨⟨(R Z905 u20 20),Z5096,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R Z1787 u39 39),Z6132,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2841,(R Z7275 u44 44),Z2841,Z2841⟩,Z4031⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4454,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1196 u88 88),Z5469,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u109 Z2121 109),(R Z6648 u44 44),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z3235 u64 64),(R Z7631 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z297,(R Z4687 u126 126),Z297,Z297⟩,⟨Z1402,(R Z5648 u126 126),Z1402,Z1402⟩,⟨(R u109 Z2357 109),Z6836,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3572,(R Z7790 u64 64),Z3572,Z3572⟩⟩,⟨⟨(R Z562 u76 76),(R Z4842 u106 106),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1557 29),(R Z5809 u126 126),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2614 113),Z7105,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3828⟩,⟨⟨(R Z960 u20 20),Z5123,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1848,Z6272,Z1848,Z1848⟩,⟨(R Z2888 u88 88),(R (R Z7342 u64 64) u88 88),(R Z2888 u88 88),(R Z2888 u88 88)⟩,Z4138⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4519,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1224 u20 20),Z5521,(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨Z2217,Z6704,Z2217,Z2217⟩,⟨(R Z3315 u124 124),(R Z7673 u88 88),(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩,⟨⟨(R u103 Z342 103),Z4753,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u60 Z1426 60),(R Z5689 u106 106),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u113 Z2508 113),(R Z6865 u44 44),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3642,(R Z7830 u44 44),Z3642,Z3642⟩⟩,⟨⟨(R u16 Z682 16),Z4863,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R Z1628 u64 64),Z5956,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨Z2705,(R Z7154 u44 44),Z2705,Z2705⟩,Z3877⟩,⟨⟨(R u84 Z1035 84),Z5147,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R u45 Z1879 45),Z6408,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2965,(R Z7500 u64 64),Z2965,Z2965⟩,Z4172⟩⟩,⟨⟨⟨(R u84 Z173 84),Z4552,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1329,(R Z5557 u126 126),Z1329,Z1329⟩,⟨(R (R Z2290 u76 76) u106 106),Z6754,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨Z3372,(R (R Z7717 u44 44) u64 64),Z3372,Z3372⟩⟩,⟨⟨(R u104 Z383 104),Z4802,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R u29 Z1483 29),Z5721,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u49 Z2525 49),(R Z6916 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3712⟩,⟨⟨(R u16 (R u12 Z790 12) 16),Z4890,(R u16 (R u12 Z790 12) 16),(R u16 (R u12 Z790 12) 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6024,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2784 u126 126),(R Z7220 u44 44),(R Z2784 u126 126),(R Z2784 u126 126)⟩,Z3994⟩,⟨⟨Z1096,(R Z5177 u106 106),Z1096,Z1096⟩,⟨(R u104 Z1965 104),(R Z6488 u88 88),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨Z3019,(R Z7548 u44 44),Z3019,Z3019⟩,(R Z4343 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4354,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1117,Z5183,Z1117,Z1117⟩,⟨(R u104 (R u103 Z2007 103) 104),Z6512,(R u104 (R u103 Z2007 103) 104),(R u104 (R u103 Z2007 103) 104)⟩,⟨(R Z3047 u124 124),(R Z7560 u64 64),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u1 Z195 1),Z4572,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1345,Z5580,Z1345,Z1345⟩,⟨(R u45 Z2297 45),Z6761,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3403,(R Z7731 u64 64),Z3403,Z3403⟩⟩,⟨⟨(R u65 Z434 65),Z4808,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1489 93),(R Z5734 u106 106),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2531 49),(R Z6964 u44 44),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3721⟩,⟨⟨(R u16 (R u12 Z796 12) 16),Z4897,(R u16 (R u12 Z796 12) 16),(R u16 (R u12 Z796 12) 16)⟩,⟨Z1730,Z6060,Z1730,Z1730⟩,⟨(R Z2810 u39 39),(R Z7241 u44 44),(R Z2810 u39 39),(R Z2810 u39 39)⟩,Z4006⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4415 u126 126),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1158,(R Z5441 u126 126),Z1158,Z1158⟩,⟨(R u104 Z2067 104),(R Z6576 u44 44),(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7604 u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z284,Z4619,Z284,Z284⟩,⟨Z1375,Z5621,Z1375,Z1375⟩,⟨Z2329,(R Z6805 u64 64),Z2329,Z2329⟩,⟨Z3533,(R Z7765 u64 64),Z3533,Z3533⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4828,(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R u29 Z1509 29),Z5775,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2587 49),(R Z7030 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3794⟩,⟨⟨(R u84 Z923 84),Z5104,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1815,Z6164,Z1815,Z1815⟩,⟨(R (R Z2864 u40 40) u64 64),Z7284,(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩,(R Z4042 u126 126)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4476,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1204,(R Z5479 u126 126),Z1204,Z1204⟩,⟨(R Z2157 u44 44),Z6668,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R Z3260 u111 111),(R (R Z7645 u44 44) u88 88),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨(R (R Z322 u15 15) u39 39),Z4696,(R (R Z322 u15 15) u39 39),(R (R Z322 u15 15) u39 39)⟩,⟨Z1410,Z5657,Z1410,Z1410⟩,⟨(R u45 Z2394 45),Z6845,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3589,(R Z7819 u44 44),Z3589,Z3589⟩⟩,⟨⟨(R u16 (R u12 Z571 12) 16),Z4848,(R u16 (R u12 Z571 12) 16),(R u16 (R u12 Z571 12) 16)⟩,⟨(R u93 Z1581 93),(R (R Z5845 u106 106) u126 126),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2628,(R Z7127 u64 64),Z2628,Z2628⟩,Z3859⟩,⟨⟨(R u84 Z972 84),Z5129,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1853,Z6352,Z1853,Z1853⟩,⟨(R u113 Z2939 113),Z7360,(R u113 Z2939 113),(R u113 Z2939 113)⟩,Z4151⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4535,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u29 Z1267 29),Z5531,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2225,Z6734,Z2225,Z2225⟩,⟨Z3328,(R (R Z7686 u64 64) u88 88),Z3328,Z3328⟩⟩,⟨⟨Z354,Z4758,Z354,Z354⟩,⟨(R u84 Z1444 84),(R Z5700 u126 126),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u113 Z2513 113),Z6875,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3654,(R Z7841 u64 64),Z3654,Z3654⟩⟩,⟨⟨(R (R Z720 u77 77) u80 80),Z4870,(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨(R Z1655 u80 80),Z5988,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2743,(R Z7166 u64 64),Z2743,Z2743⟩,Z3882⟩,⟨⟨(R (R u84 Z1040 84) u88 88),(R Z5155 u126 126),(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨Z1924,Z6432,Z1924,Z1924⟩,⟨(R (R Z2997 u106 106) u126 126),(R Z7515 u44 44),(R (R Z2997 u106 106) u126 126),(R (R Z2997 u106 106) u126 126)⟩,(R Z4183 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4366,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1140,Z5189,Z1140,Z1140⟩,⟨(R u103 Z2022 103),(R Z6532 u64 64),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z3051,(R (R Z7571 u44 44) u88 88),Z3051,Z3051⟩⟩,⟨⟨Z247,Z4586,Z247,Z247⟩,⟨Z1352,Z5593,Z1352,Z1352⟩,⟨(R u45 Z2303 45),Z6770,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3489,(R Z7740 u64 64),Z3489,Z3489⟩⟩,⟨⟨(R u65 Z447 65),Z4813,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1495 93),Z5739,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2551 113),(R Z6977 u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3737⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5088,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1759 u106 106),Z6083,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2822,(R Z7250 u44 44),Z2822,Z2822⟩,Z4015⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4442 u106 106),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1167,Z5454,Z1167,Z1167⟩,⟨(R u104 Z2073 104),Z6592,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R Z3181 u64 64),(R Z7615 u44 44),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z289,(R Z4659 u106 106),Z289,Z289⟩,⟨Z1383,(R Z5634 u106 106),Z1383,Z1383⟩,⟨(R u45 Z2333 45),Z6815,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3545,(R Z7777 u44 44),Z3545,Z3545⟩⟩,⟨⟨(R u12 Z522 12),Z4833,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u93 Z1529 93),(R Z5781 u126 126),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2591 49),(R Z7067 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3811⟩,⟨⟨Z927,Z5111,Z927,Z927⟩,⟨Z1828,Z6200,Z1828,Z1828⟩,⟨Z2871,(R Z7291 u64 64),Z2871,Z2871⟩,Z4047⟩⟩,⟨⟨⟨Z88,Z4496,Z88,Z88⟩,⟨Z1211,Z5499,Z1211,Z1211⟩,⟨Z2209,Z6680,Z2209,Z2209⟩,⟨Z3299,(R (R Z7659 u64 64) u88 88),Z3299,Z3299⟩⟩,⟨⟨(R u103 Z330 103),Z4707,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1414,Z5666,Z1414,Z1414⟩,⟨Z2473,Z6851,Z2473,Z2473⟩,⟨Z3615,(R Z7823 u44 44),Z3615,Z3615⟩⟩,⟨⟨(R u12 Z579 12),Z4853,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u93 (R u79 Z1591 79) 93),Z5853,(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u84 Z2661 84),Z7134,(R u84 Z2661 84),(R u84 Z2661 84)⟩,Z3864⟩,⟨⟨(R u84 Z1019 84),Z5138,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u104 Z1857 104),Z6380,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u60 Z2949 60),(R Z7387 u64 64),(R u60 Z2949 60),(R u60 Z2949 60)⟩,Z4156⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4540,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1299 93),Z5536,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2235,(R Z6741 u44 44),Z2235,Z2235⟩,⟨Z3339,(R Z7698 u44 44),Z3339,Z3339⟩⟩,⟨⟨Z359,Z4763,Z359,Z359⟩,⟨(R u29 Z1469 29),Z5712,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u113 Z2517 113),(R Z6880 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3674,Z7846,Z3674,Z3674⟩⟩,⟨⟨(R (R u79 (R Z771 u77 77) 79) u80 80),Z4875,(R (R u79 (R Z771 u77 77) 79) u80 80),(R (R u79 (R Z771 u77 77) 79) u80 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5996,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2750,Z7183,Z2750,Z2750⟩,Z3886⟩,⟨⟨(R u29 Z1057 29),Z5160,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R Z1946 u40 40),(R Z6448 u64 64),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u60 Z3002 60),Z7527,(R u60 Z3002 60),(R u60 Z3002 60)⟩,Z4314⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4384,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1145 u88 88),Z5426,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u104 (R u103 Z2059 103) 104),(R Z6544 u44 44),(R u104 (R u103 Z2059 103) 104),(R u104 (R u103 Z2059 103) 104)⟩,⟨(R u60 Z3067 60),(R Z7587 u64 64),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z267,(R Z4596 u106 106),Z267,Z267⟩,⟨Z1356,Z5603,Z1356,Z1356⟩,⟨(R u45 Z2312 45),Z6793,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3498,(R Z7751 u44 44),Z3498,Z3498⟩⟩,⟨⟨(R u12 Z471 12),(R Z4819 u106 106),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u29 Z1501 29),(R Z5745 u126 126),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2555 113),(R Z6994 u44 44),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3760⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5092,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1763 u106 106),(R Z6100 u64 64),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u103 Z2833 103),(R Z7264 u64 64),(R u103 Z2833 103),(R u103 Z2833 103)⟩,Z4027⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4450,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1190,Z5460,Z1190,Z1190⟩,⟨(R u104 Z2082 104),(R Z6636 u44 44),(R u104 Z2082 104),(R u104 Z2082 104)⟩,⟨(R Z3232 u64 64),Z7625,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z294,Z4675,Z294,Z294⟩,⟨Z1394,Z5643,Z1394,Z1394⟩,⟨(R u45 Z2337 45),(R (R Z6828 u64 64) u88 88),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3564,(R (R Z7781 u44 44) u64 64),Z3564,Z3564⟩⟩,⟨⟨(R u79 Z556 79),Z4838,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1553,(R Z5801 u106 106),Z1553,Z1553⟩,⟨(R u113 Z2605 113),(R Z7094 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3825⟩,⟨⟨(R Z957 u20 20),Z5118,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R Z1841 u40 40),Z6244,(R Z1841 u40 40),(R Z1841 u40 40)⟩,⟨(R u104 Z2878 104),Z7323,(R u104 Z2878 104),(R u104 Z2878 104)⟩,Z4132⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4512,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1221,Z5511,Z1221,Z1221⟩,⟨(R Z2213 u44 44),Z6692,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R (R Z3312 u124 124) u126 126),(R (R Z7670 u44 44) u88 88),(R (R Z3312 u124 124) u126 126),(R (R Z3312 u124 124) u126 126)⟩⟩,⟨⟨(R u103 Z336 103),Z4719,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u60 Z1420 60),Z5671,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u49 Z2505 49),(R Z6855 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3633,(R Z7827 u44 44),Z3633,Z3633⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4858,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 (R u79 Z1595 79) 93),Z5865,(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨(R u84 Z2673 84),(R Z7144 u64 64),(R u84 Z2673 84),(R u84 Z2673 84)⟩,Z3874⟩,⟨⟨(R u84 Z1029 84),Z5143,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R u104 Z1862 104),Z6396,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u60 Z2959 60),(R Z7397 u64 64),(R u60 Z2959 60),(R u60 Z2959 60)⟩,Z4167⟩⟩,⟨⟨⟨Z141,Z4549,Z141,Z141⟩,⟨Z1316,Z5546,Z1316,Z1316⟩,⟨(R Z2240 u111 111),(R Z6747 u64 64),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3353,(R Z7714 u44 44),Z3353,Z3353⟩⟩,⟨⟨(R u16 Z367 16),Z4799,(R u16 Z367 16),(R u16 Z367 16)⟩,⟨(R u29 Z1474 29),(R Z5718 u106 106),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2522,(R Z6910 u44 44),Z2522,Z2522⟩,⟨Z3707,(R Z7851 u64 64),Z3707,Z3707⟩⟩,⟨⟨(R (R u79 (R Z776 u77 77) 79) u111 111),(R (R Z4887 u106 106) u126 126),(R (R u79 (R Z776 u77 77) 79) u111 111),(R (R u79 (R Z776 u77 77) 79) u111 111)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6012,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2776,Z7210,Z2776,Z2776⟩,Z3980⟩,⟨⟨(R u93 Z1082 93),(R Z5173 u106 106),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u104 Z1962 104),(R (R Z6468 u44 44) u88 88),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u60 Z3008 60),(R Z7538 u64 64),(R u60 Z3008 60),(R u60 Z3008 60)⟩,Z4326⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4404,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1149,Z5434,Z1149,Z1149⟩,⟨(R u104 (R u103 Z2063 103) 104),Z6560,(R u104 (R u103 Z2063 103) 104),(R u104 (R u103 Z2063 103) 104)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7593,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z275,Z4604,Z275,Z275⟩,⟨Z1360,(R Z5610 u106 106),Z1360,Z1360⟩,⟨(R u109 Z2322 109),(R Z6799 u44 44),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3506,(R Z7758 u64 64),Z3506,Z3506⟩⟩,⟨⟨Z491,(R Z4824 u126 126),Z491,Z491⟩,⟨(R u29 Z1505 29),Z5756,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2575,(R Z7019 u44 44),Z2575,Z2575⟩,Z3767⟩,⟨⟨(R Z906 u20 20),Z5097,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R Z1788 u39 39),Z6136,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2844,(R Z7276 u44 44),Z2844,Z2844⟩,Z4032⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4462 u126 126),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1197 u88 88),(R Z5471 u126 126),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u109 Z2122 109),(R (R Z6652 u44 44) u64 64),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3237,(R (R Z7636 u44 44) u88 88),Z3237,Z3237⟩⟩,⟨⟨Z298,(R Z4688 u126 126),Z298,Z298⟩,⟨Z1406,Z5649,Z1406,Z1406⟩,⟨(R u109 Z2359 109),(R Z6838 u64 64),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3574,(R Z7793 u64 64),Z3574,Z3574⟩⟩,⟨⟨(R u16 (R u12 Z566 12) 16),Z4843,(R u16 (R u12 Z566 12) 16),(R u16 (R u12 Z566 12) 16)⟩,⟨(R u29 Z1564 29),Z5810,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2615 113),(R Z7106 u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3829⟩,⟨⟨Z962,(R Z5125 u126 126),Z962,Z962⟩,⟨(R u104 Z1849 104),Z6280,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u113 Z2921 113),Z7351,(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z4142⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4526 u106 106),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1226 u20 20),Z5522,(R Z1226 u20 20),(R Z1226 u20 20)⟩,⟨Z2218,(R Z6708 u64 64),Z2218,Z2218⟩,⟨(R (R Z3316 u124 124) u126 126),(R Z7679 u88 88),(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩,⟨⟨(R u79 Z343 79),Z4754,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u60 (R u12 Z1429 12) 60),Z5693,(R u60 (R u12 Z1429 12) 60),(R u60 (R u12 Z1429 12) 60)⟩,⟨(R u113 Z2509 113),(R Z6866 u44 44),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3644,(R (R Z7831 u44 44) u64 64),Z3644,Z3644⟩⟩,⟨⟨Z696,Z4864,Z696,Z696⟩,⟨Z1639,Z5968,Z1639,Z1639⟩,⟨(R u113 Z2708 113),(R Z7155 u44 44),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3878⟩,⟨⟨(R (R u84 Z1036 84) u88 88),Z5148,(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨(R u45 Z1880 45),Z6412,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R Z7505 u44 44) u88 88),(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R (R Z2993 u106 106) u124 124) u126 126)⟩,Z4174⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4556,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1330,(R Z5567 u106 106),Z1330,Z1330⟩,⟨(R (R (R Z2291 u76 76) u106 106) u124 124),Z6755,(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R (R Z2291 u76 76) u106 106) u124 124)⟩,⟨Z3373,Z7724,Z3373,Z3373⟩⟩,⟨⟨(R u104 Z386 104),Z4803,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R u93 Z1484 93),(R Z5723 u126 126),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2526 49),(R Z6947 u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3713⟩,⟨⟨(R u16 Z791 16),(R Z4892 u126 126),(R u16 Z791 16),(R u16 Z791 16)⟩,⟨Z1712,(R Z6028 u64 64),Z1712,Z1712⟩,⟨(R Z2785 u126 126),(R (R Z7231 u44 44) u88 88),(R Z2785 u126 126),(R Z2785 u126 126)⟩,Z3996⟩,⟨⟨Z1107,Z5178,Z1107,Z1107⟩,⟨(R u104 Z1966 104),(R (R Z6492 u64 64) u88 88),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨Z3037,(R Z7549 u44 44),Z3037,Z3037⟩,Z4347⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25280 ok25280)
