import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s33218 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16912769040) (lf 101160438923312) (lf 57349)) (node (lf 30239724216359) (lf 1080976071224557596) (lf 30239724216359) (lf 30239724216359)) (node (lf 15302492360) (lf 131955757334612) (lf 15302492360) (lf 15302492360)) (node (lf 13429720636300764741676) (lf 7969633025762309292040) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 92368171745412) (lf 123157382455348) (lf 92368171745412) (lf 92368171745412)) (node (lf 3154468875) (lf 138554572521502) (lf 3154468875) (lf 3154468875)) (node (lf 13624729743) (lf 1130538755796418572) (lf 13624729743) (lf 13624729743)) (node (lf 7986667575) (lf 639588116121894924) (lf 7986667575) (lf 7986667575))) (node (node (lf 10035389090457605750796) (lf 123155905757200) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 1369121227708629008) (lf 963875884916981804) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 14564376776) (lf 891802896575283236) (lf 14564376776) (lf 14564376776)) (node (lf 3490065) (lf 8707601871202370748430) (lf 3490065) (lf 3490065))) (node (node (lf 237595) (lf 131955757334544) (lf 237595) (lf 237595)) (node (lf 9076626847213796245654) (lf 1008923976355463220) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1990819) (lf 108862053679174) (lf 1990819) (lf 1990819)) (node (lf 3457353) (lf 972859988790083606) (lf 3457353) (lf 3457353)))) (node (node (node (lf 729663413244969092) (lf 131951864864796) (lf 972878680488017976) (lf 729663413244969092)) (node (lf 127005338427527) (lf 1008898686111252510) (lf 127005338427527) (lf 127005338427527)) (node (lf 15503909063) (lf 747682759421771784) (lf 15503909063) (lf 15503909063)) (node (lf 139104127393965) (lf 6125057697579801018376) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1155085) (lf 16107700387) (lf 1155085) (lf 1155085)) (node (lf 59926403915789) (lf 1080962877890134056) (lf 59926403915789) (lf 59926403915789)) (node (lf 5839167571) (lf 1071941932995690510) (lf 5839167571) (lf 5839167571)) (node (lf 974905) (lf 6789077436038792790028) (lf 974905) (lf 974905))) (node (node (lf 46732801187861) (lf 819749693805658128) (lf 46732801187861) (lf 46732801187861)) (node (lf 64324987297813) (lf 138553498894380) (lf 64324987297813) (lf 64324987297813)) (node (lf 1827027) (lf 891803996086911014) (lf 1827027) (lf 1827027)) (node (lf 3490079) (lf 1098956382189256718) (lf 3490079) (lf 3490079))) (node (node (lf 990878240020267148) (lf 6641584557038233780252) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 106115288703145) (lf 1080976072969388086) (lf 106115288703145) (lf 106115288703145)) (node (lf 16443547813) (lf 138004279394384) (lf 16443547813) (lf 16443547813)) (node (lf 3539287) (lf 6789149506826970382372) (lf 3539287) (lf 3539287)))) (node (node (node (lf 1351813) (lf 131951999082526) (lf 9076897071433748742214) (lf 1351813)) (node (lf 57728185999399) (lf 1135006072747491358) (lf 57728185999399) (lf 57728185999399)) (node (lf 14564270279) (lf 1130534357481406472) (lf 14564270279) (lf 14564270279)) (node (lf 16040911023) (lf 828737101985349640) (lf 16040911023) (lf 16040911023))) (node (node (lf 112711552966797) (lf 15033073731) (lf 112711552966797) (lf 112711552966797)) (node (lf 1433647) (lf 1008916278968647720) (lf 1433647) (lf 1433647)) (node (lf 103366625961301253300994070) (lf 972862741596012564) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 2056435) (lf 1071933684510490636) (lf 2056435) (lf 2056435))) (node (node (lf 30238650327059) (lf 918833285130780688) (lf 30238650327059) (lf 30238650327059)) (node (lf 828761849185206420) (lf 1135017068937674798) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 15101304989) (lf 101165472088112) (lf 15101304989) (lf 15101304989)) (node (lf 3457325) (lf 828743699055116308) (lf 3457325) (lf 3457325))) (node (node (lf 15101075613) (lf 1135001674566696988) (lf 15101075613) (lf 15101075613)) (node (lf 1466539) (lf 138551888445512) (lf 1466539) (lf 1466539)) (node (lf 15638257831) (lf 1071984265065775208) (lf 15638257831) (lf 15638257831)) (node (lf 3162479) (lf 7305739405685070168100) (lf 3162479) (lf 3162479)))) (node (node (node (lf 10134610055) (lf 900814488306475052) (lf 10134610055) (lf 10134610055)) (node (lf 128104447402149) (lf 1008916278297559070) (lf 128104447402149) (lf 128104447402149)) (node (lf 59928820162635) (lf 137998104920076) (lf 59928820162635) (lf 59928820162635)) (node (lf 9224480056519836713138) (lf 8560181037701221892104) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 96217938911367) (lf 810733698323546128) (lf 96217938911367) (lf 96217938911367)) (node (lf 105015105872015) (lf 864786797509853228) (lf 105015105872015) (lf 105015105872015)) (node (lf 9076798002144061571222) (lf 1130512368188047382) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3383707) (lf 6051198666989325418510) (lf 3383707) (lf 3383707))) (node (node (lf 1543675913) (lf 16107700240) (lf 1543675913) (lf 1543675913)) (node (lf 93696104730989123407757334) (lf 963875885453852724) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 843877) (lf 135250333057072) (lf 843877) (lf 843877)) (node (lf 3408183) (lf 9076843000750429503508) (lf 3408183) (lf 3408183))) (node (node (lf 88253503491431971867082756) (lf 1135007172124917788) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 516127) (lf 1008918480139419720) (lf 516127) (lf 516127)) (node (lf 132506789159081) (lf 1130538762775740532) (lf 132506789159081) (lf 132506789159081)) (node (lf 92369915805712) (lf 9076843009546522525732) (lf 92369915805712) (lf 92369915805712))))) (node (node (node (node (lf 90119) (lf 774708756574732316) (lf 1098979471933243440) (lf 90119)) (node (lf 88859811120685952419553314) (lf 1008923974744850460) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 15302492292) (lf 16913399892) (lf 15302492292) (lf 15302492292)) (node (lf 132507057873069) (lf 666607514862911496) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 109962438189190) (lf 918834384642531382) (lf 109962438189190) (lf 109962438189190)) (node (lf 15772000427) (lf 7527046293573482151976) (lf 15772000427) (lf 15772000427)) (node (lf 130856783528134) (lf 1130493675953225742) (lf 130856783528134) (lf 130856783528134)) (node (lf 135805928259798) (lf 5534689831825006821388) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 12013707411) (lf 783718697226534928) (lf 12013707411) (lf 12013707411)) (node (lf 7717953587) (lf 7527172396562072010796) (lf 7717953587) (lf 7717953587)) (node (lf 761939) (lf 972867689868099620) (lf 761939) (lf 761939)) (node (lf 3490073) (lf 747675606690611214) (lf 3490073) (lf 3490073))) (node (node (lf 1286299) (lf 16913399824) (lf 1286299) (lf 1286299)) (node (lf 3825655861) (lf 138554572701748) (lf 3825655861) (lf 3825655861)) (node (lf 7852597349) (lf 1130531063107223622) (lf 7852597349) (lf 7852597349)) (node (lf 3457357) (lf 7969822184643240591382) (lf 3457357) (lf 3457357)))) (node (node (node (lf 2483101701) (lf 774708756708950046) (lf 8781623057767711047736) (lf 2483101701)) (node (lf 8486285992611741450374) (lf 7379472335485979164702) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1646665) (lf 828747552714588168) (lf 1646665) (lf 1646665)) (node (lf 9298240007368015970476) (lf 738665111048454152) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 24740957921293) (lf 918844280247222339) (lf 24740957921293) (lf 24740957921293)) (node (lf 90673421238059478307651596) (lf 7896026211044618059816) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 133055269986450) (lf 1130538755930636302) (lf 133055269986450) (lf 133055269986450)) (node (lf 958569) (lf 9076473701182937939980) (lf 958569) (lf 958569))) (node (node (lf 85771907383428) (lf 94563637493776) (lf 85771907383428) (lf 85771907383428)) (node (lf 93091568025196665124454420) (lf 1135006073821233198) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1728715) (lf 972868789379727398) (lf 1728715) (lf 1728715)) (node (lf 3227941) (lf 675621311187435540) (lf 3227941) (lf 3227941))) (node (node (lf 10551960982613777399830) (lf 756690504942682140) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 105565532897448) (lf 138550679601206) (lf 105565532897448) (lf 105565532897448)) (node (lf 7986815079) (lf 138005084799056) (lf 7986815079) (lf 7986815079)) (node (lf 3473755) (lf 8560036937906308562980) (lf 3473755) (lf 3473755)))) (node (node (node (lf 2617319431) (lf 105564391890984) (lf 1108013059601662032) (lf 2617319431)) (node (lf 57727649128485) (lf 819741999237611550) (lf 57727649128485) (lf 57727649128485)) (node (lf 119310502125705) (lf 1130538755527983112) (lf 119310502125705) (lf 119310502125705)) (node (lf 132507124990184) (lf 1071931485487235080) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 918828892453707914) (lf 131955757334595) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 61026184060943) (lf 1008918477991936040) (lf 61026184060943) (lf 61026184060943)) (node (lf 119311441748119) (lf 1130533258775068692) (lf 119311441748119) (lf 119311441748119)) (node (lf 139105000063196) (lf 7969822179145682452492) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 118208171532435) (lf 131953475354640) (lf 118208171532435) (lf 118208171532435)) (node (lf 1098979476296204436) (lf 1008923975952810030) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 778327) (lf 10402529328) (lf 778327) (lf 778327)) (node (lf 3457327) (lf 7305739396888977145876) (lf 3457327) (lf 3457327))) (node (node (lf 15033958558) (lf 864790094971043868) (lf 15033958558) (lf 15033958558)) (node (lf 2056363) (lf 138552156880972) (lf 2056363) (lf 2056363)) (node (lf 16577781959) (lf 1130538761970434152) (lf 16577781959) (lf 16577781959)) (node (lf 3252619) (lf 9076626836764408348708) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13355901063) (lf 131952939393068) (lf 13355901063) (lf 13355901063)) (node (lf 101716168319113) (lf 7896125284738862252062) (lf 101716168319113) (lf 101716168319113)) (node (lf 12249124497688531386380) (lf 1130512367516958732) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 7852433461) (lf 1044909887320621064) (lf 7852433461) (lf 7852433461))) (node (node (lf 783713206178758790) (lf 918820090991050768) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 855780147877691534) (lf 7527082324569524437036) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1777753) (lf 1130531059885998102) (lf 1777753) (lf 1777753)) (node (lf 3293449) (lf 6051207674188580175886) (lf 3293449) (lf 3293449))) (node (node (lf 5972877321) (lf 123158724673552) (lf 5972877321) (lf 5972877321)) (node (lf 105015777091751) (lf 7527172400960118521908) (lf 105015777091751) (lf 105015777091751)) (node (lf 843811) (lf 101165472284728) (lf 843811) (lf 843811)) (node (lf 3391803) (lf 738672805482364950) (lf 3391803) (lf 3391803))) (node (node (lf 99517413531813) (lf 963875883843239964) (lf 99517413531813) (lf 99517413531813)) (node (lf 12819292335) (lf 1008923977697640520) (lf 12819292335) (lf 12819292335)) (node (lf 1080992019110232232) (lf 630578717843881992) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 98966985670672) (lf 91264834207782) (lf 98966985670672) (lf 98966985670672))))) (node (node (node (node (lf 1204357) (lf 900805692213452828) (lf 135247849717808) (lf 1204357)) (node (lf 100617059377319) (lf 138553498763292) (lf 100617059377319) (lf 100617059377319)) (node (lf 12027736542807803314182) (lf 16913400032) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 132507057823949) (lf 7969660047360073564168) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 80396297311661228071944203) (lf 138550680248374) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 1417261) (lf 864786797241417768) (lf 1417261) (lf 1417261)) (node (lf 130856783495310) (lf 1130504671069667342) (lf 130856783495310) (lf 130856783495310)) (node (lf 135805122822326) (lf 6789068428839538032652) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 14161436819) (lf 918826688060915728) (lf 14161436819) (lf 14161436819)) (node (lf 12282388627) (lf 918828887621337132) (lf 12282388627) (lf 12282388627)) (node (lf 680011) (lf 1071946881670430756) (lf 680011) (lf 680011)) (node (lf 3440925) (lf 1044913185855242254) (lf 3440925) (lf 3440925))) (node (node (lf 1286173) (lf 6715326497336932417564) (lf 1286173) (lf 1286173)) (node (lf 466999) (lf 131954281726006) (lf 466999) (lf 466999)) (node (lf 15906709733) (lf 1130534361642156102) (lf 15906709733) (lf 15906709733)) (node (lf 3391829) (lf 972859988790345750) (lf 3391829) (lf 3391829)))) (node (node (node (lf 10000343173) (lf 105564056305694) (lf 1044943972181082182) (lf 10000343173)) (node (lf 26940786663461) (lf 1080958479172468766) (lf 26940786663461) (lf 26940786663461)) (node (lf 57730333745223) (lf 85221278613512) (lf 57730333745223) (lf 57730333745223)) (node (lf 7449927727) (lf 9076536749378697986056) (lf 7449927727) (lf 7449927727))) (node (node (lf 81000833945388945089052676) (lf 138551887462467) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 130303739125925) (lf 900825489865244712) (lf 130303739125925) (lf 130303739125925)) (node (lf 102762974726248130400632852) (lf 1130494775867523092) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7852597305) (lf 7969732107153134878732) (lf 7852597305) (lf 7852597305))) (node (node (lf 98966516703364) (lf 138550008184848) (lf 98966516703364) (lf 98966516703364)) (node (lf 134702591025331) (lf 1135007173332877358) (lf 134702591025331) (lf 134702591025331)) (node (lf 1663131) (lf 1062940781927301158) (lf 1663131) (lf 1663131)) (node (lf 3227943) (lf 9076473705580984451092) (lf 3227943) (lf 3227943))) (node (node (lf 12819095703) (lf 6715389547731715719196) (lf 12819095703) (lf 12819095703)) (node (lf 499755) (lf 131956429209654) (lf 499755) (lf 499755)) (node (lf 7449927751) (lf 1130531064315183192) (lf 7449927751) (lf 7449927751)) (node (lf 3162467) (lf 891802890870849572) (lf 3162467) (lf 3162467)))) (node (node (node (lf 4764852231) (lf 138549739937832) (lf 9003056061838852423768) (lf 4764852231)) (node (lf 31339370061833) (lf 1135007172259135518) (lf 31339370061833) (lf 31339370061833)) (node (lf 15638012041) (lf 698139315498287116) (lf 15638012041) (lf 15638012041)) (node (lf 16175169768) (lf 828737103596027912) (lf 16175169768) (lf 16175169768))) (node (node (lf 25840603766799) (lf 16107962435) (lf 25840603766799) (lf 25840603766799)) (node (lf 61026049777679) (lf 138549740077096) (lf 61026049777679) (lf 61026049777679)) (node (lf 135804250415303) (lf 1130538756333289492) (lf 135804250415303) (lf 135804250415303)) (node (lf 3162371) (lf 972854491232206860) (lf 3162371) (lf 3162371))) (node (node (lf 118209782210711) (lf 963870381587218448) (lf 118209782210711) (lf 118209782210711)) (node (lf 65424767508503) (lf 138553498910766) (lf 65424767508503) (lf 65424767508503)) (node (lf 1843423) (lf 127553751547952) (lf 1843423) (lf 1843423)) (node (lf 3244337) (lf 891794095449096212) (lf 3244337) (lf 3244337))) (node (node (lf 1351843) (lf 1080962877084827676) (lf 1351843) (lf 1351843)) (node (lf 4094074909) (lf 16913006676) (lf 4094074909) (lf 4094074909)) (node (lf 1908841) (lf 1130537662727225452) (lf 1908841) (lf 1908841)) (node (lf 3219847) (lf 972867685371740196) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4899020807) (lf 810743601377476654) (lf 4899020807) (lf 4899020807)) (node (lf 828755251310133384) (lf 123155906199582) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 15906480331) (lf 1044920335097200652) (lf 15906480331) (lf 15906480331)) (node (lf 1135041812513980596) (lf 8560262102494514708488) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 26939175854089) (lf 131951864545296) (lf 26939175854089) (lf 26939175854089)) (node (lf 1071961176664227982) (lf 7527091331768779194412) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 5973401673) (lf 1107970730551590934) (lf 5973401673) (lf 5973401673)) (node (lf 3244301) (lf 9076473702282449567758) (lf 3244301) (lf 3244301))) (node (node (lf 5973155861) (lf 963882476215304208) (lf 5973155861) (lf 5973155861)) (node (lf 135802102669479) (lf 1135017069340327988) (lf 135802102669479) (lf 135802102669479)) (node (lf 1925349) (lf 1130531062167699512) (lf 1925349) (lf 1925349)) (node (lf 3350935) (lf 7969732112650693017622) (lf 3350935) (lf 3350935))) (node (node (lf 99517413499013) (lf 7527172387765978988572) (lf 99517413499013) (lf 99517413499013)) (node (lf 12953567416) (lf 131955086229580) (lf 12953567416) (lf 12953567416)) (node (lf 15906726091) (lf 8559919828922833928200) (lf 15906726091) (lf 15906726091)) (node (lf 12886237200) (lf 1098969576328527910) (lf 12886237200) (lf 12886237200))))) (node (node (node (node (lf 1335431) (lf 963856087936163868) (lf 1108015258624950320) (lf 1335431)) (node (lf 127005875314855) (lf 864783498035396638) (lf 127005875314855) (lf 127005875314855)) (node (lf 15503794375) (lf 698139315229851656) (lf 15503794375) (lf 15503794375)) (node (lf 132507057627309) (lf 6789077433839769534472) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 11476787339) (lf 12885590083) (lf 11476787339) (lf 11476787339)) (node (lf 26941055082509) (lf 864790095776350248) (lf 26941055082509) (lf 26941055082509)) (node (lf 1513254010118275088) (lf 137998239399950) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 7986913369) (lf 8781316788803793485836) (lf 7986913369) (lf 7986913369))) (node (node (lf 29139004465171) (lf 131952669949968) (lf 29139004465171) (lf 29139004465171)) (node (lf 1482805) (lf 131952938745900) (lf 1482805) (lf 1482805)) (node (lf 1810643) (lf 91269867372582) (lf 1810643) (lf 1810643)) (node (lf 3359007) (lf 9076626824669780443150) (lf 3359007) (lf 3359007))) (node (node (lf 10478164998020038606860) (lf 7895918118056491204636) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 466985) (lf 1080973873946099766) (lf 466985) (lf 466985)) (node (lf 16443613413) (lf 1130538759688732742) (lf 16443613413) (lf 16443613413)) (node (lf 3359063) (lf 9076861016248450646038) (lf 3359063) (lf 3359063)))) (node (node (node (lf 11074117765) (lf 963857187447791646) (lf 9076770970644182138950) (lf 11074117765)) (node (lf 31339370061863) (lf 810734799982854174) (lf 31339370061863) (lf 31339370061863)) (node (lf 48933703852041) (lf 1044920334828765192) (lf 48933703852041) (lf 48933703852041)) (node (lf 16175194343) (lf 747672310303211528) (lf 16175194343) (lf 16175194343))) (node (node (lf 112711552835723) (lf 131955086164035) (lf 112711552835723) (lf 112711552835723)) (node (lf 129753983303844) (lf 131954281611304) (lf 129753983303844) (lf 129753983303844)) (node (lf 65426915254343) (lf 1130504671472320532) (lf 65426915254343) (lf 65426915254343)) (node (lf 729145) (lf 828739301008605196) (lf 729145) (lf 729145))) (node (node (lf 3691241495) (lf 123156979630096) (lf 3691241495) (lf 3691241495)) (node (lf 101716973625493) (lf 131954281660462) (lf 101716973625493) (lf 101716973625493)) (node (lf 6241820701) (lf 1130537658029604902) (lf 6241820701) (lf 6241820701)) (node (lf 3457321) (lf 738671708118220820) (lf 3457321) (lf 3457321))) (node (node (lf 8191210140077751713934) (lf 774704903452196892) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1564851) (lf 109964048367688) (lf 1564851) (lf 1564851)) (node (lf 6912794663) (lf 1130537661385048152) (lf 6912794663) (lf 6912794663)) (node (lf 3228009) (lf 1062939679261065252) (lf 3228009) (lf 3228009)))) (node (node (node (lf 9597689991) (lf 819749701120606252) (lf 9076861061328427384936) (lf 9597689991)) (node (lf 89462576903014139050622984) (lf 131954281529374) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 13758980235) (lf 747682759690207244) (lf 13758980235) (lf 13758980235)) (node (lf 16443662515) (lf 9002839845076273135624) (lf 16443662515) (lf 16443662515))) (node (node (lf 9961448981879765196806) (lf 16913399875) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 91277957943850287122137102) (lf 131956429094952) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 135804116164759) (lf 85222217875478) (lf 135804116164759) (lf 135804116164759)) (node (lf 3293443) (lf 8560262104693537964044) (lf 3293443) (lf 3293443))) (node (node (lf 963870386419851410) (lf 109964048269328) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 93694038668630720082395158) (lf 1080963978207084596) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1826975) (lf 130852286480432) (lf 1826975) (lf 1826975)) (node (lf 3424565) (lf 1098959680724140052) (lf 3424565) (lf 3424565))) (node (node (lf 1351717) (lf 7527091322972686172188) (lf 1351717) (lf 1351717)) (node (lf 4228309023) (lf 16107962560) (lf 4228309023) (lf 4228309023)) (node (lf 132506789404841) (lf 1130537662861443182) (lf 132506789404841) (lf 132506789404841)) (node (lf 3506559) (lf 1098968476817162276) (lf 3506559) (lf 3506559)))) (node (node (node (lf 4899282953) (lf 138550143377454) (lf 4899282953) (lf 4899282953)) (node (lf 1044936279962468488) (lf 1080981568916996126) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 14832738445) (lf 1130534357749841932) (lf 14832738445) (lf 14832738445)) (node (lf 138554908639412) (lf 9076842994153359736840) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 44531361882121) (lf 900806791724777488) (lf 44531361882121) (lf 44531361882121)) (node (lf 26941189333009) (lf 1135007173198659628) (lf 26941189333009) (lf 26941189333009)) (node (lf 729161) (lf 90170355744804) (lf 729161) (lf 729161)) (node (lf 3293455) (lf 7305649321597894688782) (lf 3293455) (lf 3293455))) (node (node (lf 1261056277933637652) (lf 15033073680) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 135801968320663) (lf 1135019268363616308) (lf 135801968320663) (lf 135801968320663)) (node (lf 1990887) (lf 1130534360702631992) (lf 1990887) (lf 1990887)) (node (lf 3293511) (lf 747680004737122326) (lf 3293511) (lf 3293511))) (node (node (lf 8412490009117514285188) (lf 1135017067729715228) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 15369609417) (lf 131956429389900) (lf 15369609417) (lf 15369609417)) (node (lf 15772246187) (lf 5534662808028219293704) (lf 15772246187) (lf 15772246187)) (node (lf 117653516083216) (lf 9076626837863919976486) (lf 117653516083216) (lf 117653516083216)))))) (node (node (node (node (node (lf 90117) (lf 16911982608) (lf 972878680487821360) (lf 90117)) (node (lf 30239724199943) (lf 123155771981852) (lf 30239724199943) (lf 30239724199943)) (node (lf 13691846788) (lf 138552827101268) (lf 13691846788) (lf 13691846788)) (node (lf 1639370194458083372) (lf 9076437670186895654920) (lf 1639370194458083372) (lf 1639370194458083372))) (node (node (lf 109960357789828) (lf 138550546030644) (lf 109960357789828) (lf 109960357789828)) (node (lf 7181033515) (lf 6420241649148895789096) (lf 7181033515) (lf 7181033515)) (node (lf 16040681615) (lf 698140415144149006) (lf 16040681615) (lf 16040681615)) (node (lf 7986667575) (lf 6789041407241773760524) (lf 7986667575) (lf 7986667575))) (node (node (lf 10035389090457605734408) (lf 131951998779408) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 1466419) (lf 123158188621868) (lf 1466419) (lf 1466419)) (node (lf 123159866687688) (lf 1130512369127571492) (lf 123159866687688) (lf 123159866687688)) (node (lf 3375385) (lf 8781388847497343172622) (lf 3375385) (lf 3375385))) (node (node (lf 253979) (lf 138552827101200) (lf 253979) (lf 253979)) (node (lf 9076653869361651826838) (lf 1135024765921837108) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1089999768121016482) (lf 138001997496390) (lf 1089999768121016482) (lf 1089999768121016482)) (node (lf 3375437) (lf 1107967979624464406) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1089541) (lf 138549405122588) (lf 1044936275599687736) (lf 1089541)) (node (lf 127005875298439) (lf 1080956280149180446) (lf 127005875298439) (lf 127005875298439)) (node (lf 14430036103) (lf 1130494775062216712) (lf 14430036103) (lf 14430036103)) (node (lf 9298240007368016167116) (lf 738665108900970504) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 15944059559947) (lf 16107700291) (lf 15944059559947) (lf 15944059559947)) (node (lf 90671650296583557193433100) (lf 1135006073418580008) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 16309215443) (lf 1130534357884059662) (lf 16309215443) (lf 16309215443)) (node (lf 7986815065) (lf 675616915288408076) (lf 7986815065) (lf 7986815065))) (node (node (lf 99516339626131) (lf 105564659351568) (lf 99516339626131) (lf 99516339626131)) (node (lf 93089501971846011145191444) (lf 138554572636204) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1827019) (lf 1130512369261789222) (lf 1827019) (lf 1827019)) (node (lf 3522847) (lf 1107963581578215438) (lf 3522847) (lf 3522847))) (node (node (lf 1302559) (lf 864783497901178908) (lf 1302559) (lf 1302559)) (node (lf 864792845495992488) (lf 1135019268497834038) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1876133) (lf 129752774836304) (lf 1876133) (lf 1876133)) (node (lf 3359067) (lf 7305658340891777351716) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1105927) (lf 138549068849182) (lf 1044953867785797712) (lf 1105927)) (node (lf 57727112241161) (lf 864791194616905758) (lf 57727112241161) (lf 57727112241161)) (node (lf 15638012103) (lf 1098963530357309448) (lf 15638012103) (lf 15638012103)) (node (lf 1080995317913796782) (lf 74772159791112) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 774704907278172292) (lf 16106815555) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 26941189349415) (lf 1080973873006575656) (lf 26941189349415) (lf 26941189349415)) (node (lf 103367511432038939215151126) (lf 1044920335634071572) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2056427) (lf 1098955282677366796) (lf 2056427) (lf 2056427))) (node (node (lf 47832446984211) (lf 98961684070416) (lf 47832446984211) (lf 47832446984211)) (node (lf 1098979476296319140) (lf 1008918478394589230) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 16980353229) (lf 138001057775664) (lf 16980353229) (lf 16980353229)) (node (lf 3506477) (lf 81369229557780) (lf 3506477) (lf 3506477))) (node (node (lf 12886196380) (lf 6715398554930970476572) (lf 12886196380) (lf 12886196380)) (node (lf 1466523) (lf 963882483328925772) (lf 1466523) (lf 1466523)) (node (lf 16577847527) (lf 1130534363923857512) (lf 16577847527) (lf 16577847527)) (node (lf 3244399) (lf 828752496758816804) (lf 3244399) (lf 3244399)))) (node (node (node (lf 11208351879) (lf 918828892922937388) (lf 11208351879) (lf 11208351879)) (node (lf 101716168335497) (lf 1080973872335487006) (lf 101716168335497) (lf 101716168335497)) (node (lf 59928820162573) (lf 828747552983023628) (lf 59928820162573) (lf 59928820162573)) (node (lf 2007157) (lf 9002902895471056437256) (lf 2007157) (lf 2007157))) (node (node (lf 10671480967) (lf 819740897712504848) (lf 10671480967) (lf 10671480967)) (node (lf 131404458746023) (lf 7527055302971760164908) (lf 131404458746023) (lf 131404458746023)) (node (lf 9076770979996205891734) (lf 85222218137622) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3178761) (lf 666610813397794830) (lf 3178761) (lf 3178761))) (node (node (lf 3825393685) (lf 16913006608) (lf 3825393685) (lf 3825393685)) (node (lf 101717107957927) (lf 123158188687412) (lf 101717107957927) (lf 101717107957927)) (node (lf 876645) (lf 138005219033136) (lf 876645) (lf 876645)) (node (lf 3424567) (lf 9076861015148939018260) (lf 3424567) (lf 3424567))) (node (node (lf 88255274378863047984037892) (lf 900825489059938332) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12953575607) (lf 123158724771912) (lf 12953575607) (lf 12953575607)) (node (lf 1080992019110461640) (lf 5239505895649074839560) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 94568939094032) (lf 9076861023945032040484) (lf 94568939094032) (lf 94568939094032))))) (node (node (node (node (lf 77978150488493595035746308) (lf 783715955829489692) (lf 1107986671322202160) (lf 77978150488493595035746308)) (node (lf 88859811084653856798556166) (lf 1080981568782778396) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1630279) (lf 131956429471830) (lf 1630279) (lf 1630279)) (node (lf 139104127639757) (lf 6789068426640514777096) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 109962438189188) (lf 123157517459510) (lf 109962438189188) (lf 109962438189188)) (node (lf 11745452171) (lf 1008900885805629480) (lf 11745452171) (lf 11745452171)) (node (lf 122059348295822) (lf 747682759824424974) (lf 122059348295822) (lf 122059348295822)) (node (lf 135805928259766) (lf 6051198665889813790732) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 14161191059) (lf 819747494782369808) (lf 14161191059) (lf 14161191059)) (node (lf 12282405043) (lf 900814489111822380) (lf 12282405043) (lf 12282405043)) (node (lf 761931) (lf 1044925283906158628) (lf 761931) (lf 761931)) (node (lf 3522841) (lf 828740400520232974) (lf 3522841) (lf 3522841))) (node (node (lf 1302683) (lf 6198817663272125448220) (lf 1302683) (lf 1302683)) (node (lf 3825655861) (lf 900825490804768822) (lf 3825655861) (lf 3825655861)) (node (lf 7047258149) (lf 1062958374113345606) (lf 7047258149) (lf 7047258149)) (node (lf 3178833) (lf 9002839852772854530070) (lf 3178833) (lf 3178833)))) (node (node (node (lf 2483134469) (lf 783715955963707422) (lf 9076770962947600744504) (lf 2483134469)) (node (lf 8486322021408760414342) (lf 7527046288075924013086) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 48933703852103) (lf 1130504670667014152) (lf 48933703852103) (lf 48933703852103)) (node (lf 9298226494919463764140) (lf 7969732104954111623176) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 42333143965709) (lf 109956800512067) (lf 42333143965709) (lf 42333143965709)) (node (lf 90673421238057828838834188) (lf 1008906383363850280) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 64327403610133) (lf 738675560972320788) (lf 64327403610133) (lf 64327403610133)) (node (lf 958553) (lf 738667307924226060) (lf 958553) (lf 958553))) (node (node (lf 98966516703378) (lf 963864884028997648) (lf 98966516703378) (lf 98966516703378)) (node (lf 93091568025198314593222676) (lf 7379517380278345973806) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 2056403) (lf 1130522264866586662) (lf 2056403) (lf 2056403)) (node (lf 3309861) (lf 6789077440436839301140) (lf 3309861) (lf 3309861))) (node (node (lf 10551960982613777399822) (lf 1008898685977034780) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 105565532881064) (lf 1008923976489680950) (lf 105565532881064) (lf 105565532881064)) (node (lf 7047274567) (lf 135250333057104) (lf 7047274567) (lf 7047274567)) (node (lf 3539291) (lf 8781397866791225835556) (lf 3539291) (lf 3539291)))) (node (node (node (lf 4764803079) (lf 123156577935400) (lf 1108015258624950352) (lf 4764803079)) (node (lf 31338833158153) (lf 7896026205547059920926) (lf 31338833158153) (lf 31338833158153)) (node (lf 128106595147913) (lf 639588114712608780) (lf 128106595147913) (lf 128106595147913)) (node (lf 132507124990184) (lf 1098953083654111240) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 7527046286980775231620) (lf 138552827101251) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 25841409253391) (lf 1135019267558309928) (lf 25841409253391) (lf 25841409253391)) (node (lf 122610110881991) (lf 1071941933398343700) (lf 122610110881991) (lf 122610110881991)) (node (lf 1139548161054703836) (lf 8560117989505461846028) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 118209782145171) (lf 138550545121296) (lf 118209782145171) (lf 118209782145171)) (node (lf 1499191) (lf 1080981569990737966) (lf 1499191) (lf 1499191)) (node (lf 6376054815) (lf 16844980272) (lf 6376054815) (lf 6376054815)) (node (lf 3506479) (lf 828743700665794580) (lf 3506479) (lf 3506479))) (node (node (lf 15033958556) (lf 7379508363183486566428) (lf 15033958556) (lf 15033958556)) (node (lf 2056347) (lf 117660629778516) (lf 2056347) (lf 2056347)) (node (lf 16577781927) (lf 1071986464089030764) (lf 16577781927) (lf 16577781927)) (node (lf 3424633) (lf 891802891542118436) (lf 3424633) (lf 3424633)))) (node (node (node (lf 13356032135) (lf 131952938606636) (lf 13356032135) (lf 13356032135)) (node (lf 128105521160357) (lf 1008918477320847390) (lf 128105521160357) (lf 128105521160357)) (node (lf 100344827939109294114947084) (lf 85221547048972) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104664576181) (lf 1071931485487497224) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 9346855575561) (lf 85767544340496) (lf 9346855575561) (lf 9346855575561)) (node (lf 1071961176664260774) (lf 1008905284120641580) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 5973401685) (lf 1062934734277804054) (lf 5973401685) (lf 5973401685)) (node (lf 3326217) (lf 675618012652552206) (lf 3326217) (lf 3326217))) (node (node (lf 5973155863) (lf 131954817695760) (lf 5973155863) (lf 5973155863)) (node (lf 105015777091735) (lf 900818887158333492) (lf 105015777091735) (lf 105015777091735)) (node (lf 876579) (lf 138001057972280) (lf 876579) (lf 876579)) (node (lf 3440955) (lf 6789140491931134230550) (lf 3440955) (lf 3440955))) (node (node (lf 95119098552453) (lf 123158188490780) (lf 95119098552453) (lf 95119098552453)) (node (lf 12819292319) (lf 1135024767264014408) (lf 12819292319) (lf 12819292319)) (node (lf 1080992018976014504) (lf 6789032397843495747592) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 98960543219728) (lf 972868784883105830) (lf 98960543219728) (lf 98960543219728))))) (node (node (node (node (lf 1335429) (lf 918823944650850332) (lf 1044953867785797680) (lf 1335429)) (node (lf 96218610196615) (lf 138554572505116) (lf 96218610196615) (lf 96218610196615)) (node (lf 98531217821732469624815622) (lf 630578716434595848) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 132507057823917) (lf 8559955857719852957704) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 9597722763) (lf 109964048269379) (lf 9597722763) (lf 9597722763)) (node (lf 26941055131685) (lf 7379481348182792060968) (lf 26941055131685) (lf 26941055131685)) (node (lf 1071978770662473870) (lf 891797947900542990) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 1112522164304265398) (lf 666609716033650700) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 7748434236364146507923) (lf 92364614205456) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16308953267) (lf 7896125292435443646508) (lf 16308953267) (lf 16308953267)) (node (lf 614427) (lf 1130537657895387172) (lf 614427) (lf 614427)) (node (lf 3473693) (lf 1107963581577953294) (lf 3473693) (lf 3473693))) (node (node (lf 10478020865789331144716) (lf 7379409283991684235292) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 3825639465) (lf 138551351492662) (lf 3825639465) (lf 3825639465)) (node (lf 16443580645) (lf 1098987171132375110) (lf 16443580645) (lf 16443580645)) (node (lf 3424597) (lf 1107967979624726550) (lf 3424597) (lf 3424597)))) (node (node (node (lf 11074084997) (lf 105563720015902) (lf 1098987168514834502) (lf 11074084997)) (node (lf 31338833174565) (lf 783713202218582046) (lf 31338833174565) (lf 31338833174565)) (node (lf 48933166964745) (lf 137997836746760) (lf 48933166964745) (lf 48933166964745)) (node (lf 1648378493627318318) (lf 747672308155727880) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 81000834017446539126980612) (lf 112155823800387) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130303739125901) (lf 918839888374759464) (lf 130303739125901) (lf 130303739125901)) (node (lf 12544308436063486623764) (lf 85222083657748) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 7852466233) (lf 8560027917512914272268) (lf 7852466233) (lf 7852466233))) (node (node (lf 1237015) (lf 105564793585680) (lf 1237015) (lf 1237015)) (node (lf 99517816152213) (lf 900825490267897902) (lf 99517816152213) (lf 99517816152213)) (node (lf 9224371956932425629850) (lf 1130533259983028262) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3309863) (lf 6125057704176870785044) (lf 3309863) (lf 3309863))) (node (node (lf 14966579351) (lf 864785696924467228) (lf 14966579351) (lf 14966579351)) (node (lf 516147) (lf 138553498976310) (lf 516147) (lf 516147)) (node (lf 7449927719) (lf 1062968269717995608) (lf 7449927719) (lf 7449927719)) (node (lf 3309923) (lf 90165322580004) (lf 3309923) (lf 3309923)))) (node (node (node (lf 2617434119) (lf 783720904101576748) (lf 9076843038133824847960) (lf 2617434119)) (node (lf 57728186064937) (lf 900825489194156062) (lf 57728186064937) (lf 57728186064937)) (node (lf 128107668906121) (lf 1130484879725854732) (lf 128107668906121) (lf 128107668906121)) (node (lf 1990771) (lf 7969822176946659196936) (lf 1990771) (lf 1990771))) (node (node (lf 25840603750411) (lf 16913268771) (lf 25840603750411) (lf 25840603750411)) (node (lf 91276186993368266130636814) (lf 1008923975550156840) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 119311441649815) (lf 738675561106538518) (lf 119311441649815) (lf 119311441649815)) (node (lf 3187075) (lf 1071933684510752780) (lf 3187075) (lf 3187075))) (node (node (lf 118209782145159) (lf 123157516566544) (lf 118209782145159) (lf 118209782145159)) (node (lf 30239992635415) (lf 138554572652590) (lf 30239992635415) (lf 30239992635415)) (node (lf 15101321375) (lf 138004279394352) (lf 15101321375) (lf 15101321375)) (node (lf 3309873) (lf 8560181044298291658772) (lf 3309873) (lf 3309873))) (node (node (lf 1368227) (lf 1135006072613273628) (lf 1368227) (lf 1368227)) (node (lf 4094009373) (lf 123159665180758) (lf 4094009373) (lf 4094009373)) (node (lf 7047028777) (lf 1108015258624950299) (lf 7047028777) (lf 7047028777)) (node (lf 3416479) (lf 1044925280483409956) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1140924421) (lf 819750800632234030) (lf 1140924421) (lf 1140924421)) (node (lf 1044936279962468516) (lf 131951999221790) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 13758980237) (lf 1130531059214909452) (lf 13758980237) (lf 13758980237)) (node (lf 138554908754100) (lf 9002983960264349253640) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 44531361898505) (lf 756691601501437968) (lf 44531361898505) (lf 44531361898505)) (node (lf 8781505959233624260750) (lf 7896026213243641315372) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 729175) (lf 1130538756467507222) (lf 729175) (lf 729175)) (node (lf 3162383) (lf 6125057700878335901710) (lf 3162383) (lf 3162383))) (node (node (lf 5973155849) (lf 123158993141776) (lf 5973155849) (lf 5973155849)) (node (lf 135802102669463) (lf 918833285667848244) (lf 135802102669463) (lf 135802102669463)) (node (lf 1990885) (lf 1062950677531951160) (lf 1990885) (lf 1990885)) (node (lf 3547567) (lf 8560027923010472411158) (lf 3547567) (lf 3547567))) (node (node (lf 125906229502117) (lf 900805693018800156) (lf 125906229502117) (lf 125906229502117)) (node (lf 581699) (lf 1008923977966075980) (lf 581699) (lf 581699)) (node (lf 15906726059) (lf 9002641686692668473352) (lf 15906726059) (lf 15906726059)) (node (lf 12885450768) (lf 1107976775717486630) (lf 12885450768) (lf 12885450768))))) (node (node (node (node (lf 1204363) (lf 123155771580444) (lf 1108016358136594480) (lf 1204363)) (node (lf 127004935774343) (lf 7527028273677414498334) (lf 127004935774343) (lf 127004935774343)) (node (lf 13490512007) (lf 698140414741495816) (lf 13490512007) (lf 13490512007)) (node (lf 139104127590605) (lf 675614716265152520) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 13624270987) (lf 117660629778499) (lf 13624270987) (lf 13624270987)) (node (lf 59926672416805) (lf 7379508369780556333096) (lf 59926672416805) (lf 59926672416805)) (node (lf 184723389874192) (lf 972862741193359374) (lf 184723389874192) (lf 184723389874192)) (node (lf 7986913337) (lf 9002677717688710758412) (lf 7986913337) (lf 7986913337))) (node (node (lf 3557007381) (lf 138549739716624) (lf 3557007381) (lf 3557007381)) (node (lf 31339638464533) (lf 1008923975818592300) (lf 31339638464533) (lf 31339638464533)) (node (lf 1810635) (lf 137999849750566) (lf 1810635) (lf 1810635)) (node (lf 3408159) (lf 891790796914212878) (lf 3408159) (lf 3408159))) (node (node (lf 85837127663780156267462668) (lf 1008893188418813980) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 106115288719541) (lf 1135017069474545718) (lf 106115288719541) (lf 106115288719541)) (node (lf 1941733) (lf 118757658394704) (lf 1941733) (lf 1941733)) (node (lf 3408215) (lf 9076870023447705403414) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1155205) (lf 123155905798174) (lf 9003056051943247773766) (lf 1155205)) (node (lf 26940786663433) (lf 7896017198347805163550) (lf 26940786663433) (lf 26940786663433)) (node (lf 57729796874249) (lf 1130531058946473992) (lf 57729796874249) (lf 57729796874249)) (node (lf 132507192058031) (lf 7969741112153366380552) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 95118293049477) (lf 138552155930691) (lf 95118293049477) (lf 95118293049477)) (node (lf 129753983303820) (lf 138551351377960) (lf 129753983303820) (lf 129753983303820)) (node (lf 48934106488855) (lf 891797948303196180) (lf 48934106488855) (lf 48934106488855)) (node (lf 7047159865) (lf 76971183046668) (lf 7047159865) (lf 7047159865))) (node (node (lf 5838725143) (lf 138550142418960) (lf 5838725143) (lf 5838725143)) (node (lf 134702591025317) (lf 138551351427118) (lf 134702591025317) (lf 134702591025317)) (node (lf 6241755165) (lf 1107976778201088038) (lf 6241755165) (lf 6241755165)) (node (lf 3375405) (lf 7969732111551181389844) (lf 3375405) (lf 3375405))) (node (node (lf 12953313437) (lf 7895981168451274506268) (lf 12953313437) (lf 12953313437)) (node (lf 1564843) (lf 963880284305670216) (lf 1564843) (lf 1564843)) (node (lf 16040927463) (lf 1130538760896692312) (lf 16040927463) (lf 16040927463)) (node (lf 3309929) (lf 1071946878650023972) (lf 3309929) (lf 3309929)))) (node (node (node (lf 10134560903) (lf 105564660326444) (lf 9076897090125446414440) (lf 10134560903)) (node (lf 89464347826477860678582280) (lf 138551351296030) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1925323) (lf 1130494775330652172) (lf 1925323) (lf 1925323)) (node (lf 16577880275) (lf 9076626821371245559816) (lf 16577880275) (lf 16577880275))) (node (node (lf 96217938911371) (lf 711654505045000208) (lf 96217938911371) (lf 96217938911371)) (node (lf 96218744414351) (lf 138553498861608) (lf 96218744414351) (lf 96218744414351)) (node (lf 135804116066455) (lf 137998776008726) (lf 135804116066455) (lf 135804116066455)) (node (lf 3326211) (lf 9076770938758344933388) (lf 3326211) (lf 3326211))) (node (node (lf 963870385950048390) (lf 112163071557648) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 93696104730989123407855654) (lf 1135007173735530548) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 15101321433) (lf 138004682096688) (lf 15101321433) (lf 15101321433)) (node (lf 3473717) (lf 9002983966861419020308) (lf 3473717) (lf 3473717))) (node (node (lf 29140078370853) (lf 7896026204447548293148) (lf 29140078370853) (lf 29140078370853)) (node (lf 516151) (lf 16913268928) (lf 516151) (lf 516151)) (node (lf 128108608430249) (lf 1108016360619688046) (lf 128108608430249) (lf 128108608430249)) (node (lf 85766403489808) (lf 1107975676206120996) (lf 85766403489808) (lf 85766403489808)))) (node (node (node (lf 79791760605864921497911300) (lf 819754099167117364) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1044936279962452104) (lf 1135024764445442078) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 15906480269) (lf 1098963530625744908) (lf 15906480269) (lf 15906480269)) (node (lf 2023543) (lf 9076861008551869251592) (lf 2023543) (lf 2023543))) (node (node (lf 44533509398541) (lf 918821190502694928) (lf 44533509398541) (lf 44533509398541)) (node (lf 26941055115281) (lf 900825490133680172) (lf 26941055115281) (lf 26941055115281)) (node (lf 123709622509769) (lf 137999715532836) (lf 123709622509769) (lf 123709622509769)) (node (lf 3375377) (lf 738668409583337486) (lf 3375377) (lf 3375377))) (node (node (lf 1261056277933637640) (lf 16106815504) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 7010591510958326464662) (lf 123157382594612) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1892515) (lf 1130537659237564472) (lf 1892515) (lf 1892515)) (node (lf 3342663) (lf 9076545764274534137878) (lf 3342663) (lf 3342663))) (node (node (lf 8412526037914533249156) (lf 918820091528314908) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 13758963845) (lf 138553499156556) (lf 13758963845) (lf 13758963845)) (node (lf 9224444023324234301610) (lf 639585917098639368) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 15033720848) (lf 8560181054193896308774) (lf 15033720848) (lf 15033720848)))))) (node (node (node (node (node (lf 286725) (lf 711654507528044572) (lf 1044936275599491120) (lf 286725)) (node (lf 56628540203047) (lf 131951865004060) (lf 56628540203047) (lf 56628540203047)) (node (lf 125358017413252) (lf 16107962452) (lf 125358017413252) (lf 125358017413252)) (node (lf 139104396091627) (lf 5534689829625983565832) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 900812293645844612) (lf 138550545244212) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 11745468587) (lf 864785697729773608) (lf 11745468587) (lf 11745468587)) (node (lf 14966907023) (lf 1130485979371716622) (lf 14966907023) (lf 14966907023)) (node (lf 135805995245751) (lf 639588118269378572) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1543675923) (lf 138549068546064) (lf 1543675923) (lf 1543675923)) (node (lf 3691421747) (lf 131954281644076) (lf 3691421747) (lf 3691421747)) (node (lf 15034163400) (lf 90170356006948) (lf 15034163400) (lf 15034163400)) (node (lf 3408153) (lf 9002749776382260445198) (lf 3408153) (lf 3408153))) (node (node (lf 221203) (lf 16107962384) (lf 221203) (lf 221203)) (node (lf 9076653868811560468630) (lf 131956429193268) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1876069) (lf 1130522267014070342) (lf 1876069) (lf 1876069)) (node (lf 3391821) (lf 7305739397988488773654) (lf 3391821) (lf 3391821)))) (node (node (node (lf 872488965) (lf 138548934631452) (lf 1098979471933440056) (lf 872488965)) (node (lf 6715398561535624495238) (lf 6715389548831227346974) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 15503777927) (lf 85221278351368) (lf 15503777927) (lf 15503777927)) (node (lf 9298240007368016167084) (lf 6789140484234552836104) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 24740957888523) (lf 16913006755) (lf 24740957888523) (lf 24740957888523)) (node (lf 90673421238059478307651620) (lf 864791195287994408) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14430134419) (lf 1098963530759962638) (lf 14430134419) (lf 14430134419)) (node (lf 7986815033) (lf 7969669056758351577100) (lf 7986815033) (lf 7986815033))) (node (node (lf 99516339626117) (lf 900814488306286608) (lf 99516339626117) (lf 99516339626117)) (node (lf 93091568025198314593337380) (lf 1008905284254859310) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 2056415) (lf 91269867634726) (lf 2056415) (lf 2056415)) (node (lf 3178789) (lf 9076842997451894620174) (lf 3178789) (lf 3178789))) (node (node (lf 10551816850382935736334) (lf 7379454319987958022172) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 105565532897460) (lf 123157516812342) (lf 105565532897460) (lf 105565532897460)) (node (lf 1892455) (lf 130852286480464) (lf 1892455) (lf 1892455)) (node (lf 3391835) (lf 747687703466000420) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1006706695) (lf 774711505823563816) (lf 1108004263508508752) (lf 1006706695)) (node (lf 31339370061861) (lf 7379517371482252951582) (lf 31339370061861) (lf 31339370061861)) (node (lf 13490512009) (lf 1130537656016338952) (lf 13490512009) (lf 13490512009)) (node (lf 132507192107241) (lf 972852292208689160) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 918820095354028164) (lf 16912769108) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 26941189316623) (lf 1135017068535021608) (lf 26941189316623) (lf 26941189316623)) (node (lf 119311441748167) (lf 1130531059751780372) (lf 119311441748167) (lf 119311441748167)) (node (lf 139105000128748) (lf 1107962482066325516) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 47832447049751) (lf 963869282075574288) (lf 47832447049751) (lf 47832447049751)) (node (lf 1098979476296319124) (lf 123156979941422) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 14832738461) (lf 108862053597232) (lf 14832738461) (lf 14832738461)) (node (lf 3359023) (lf 972858889278455828) (lf 3359023) (lf 3359023))) (node (node (lf 15033680028) (lf 7379481341585722294300) (lf 15033680028) (lf 15033680028)) (node (lf 2056371) (lf 123158994092108) (lf 2056371) (lf 2056371)) (node (lf 16040911047) (lf 1130537662458789992) (lf 16040911047) (lf 16040911047)) (node (lf 3342703) (lf 7969822192339821985828) (lf 3342703) (lf 3342703)))) (node (node (node (lf 13355835527) (lf 918828887084392492) (lf 13355835527) (lf 13355835527)) (node (lf 128105521160359) (lf 1135017067863932958) (lf 128105521160359) (lf 128105521160359)) (node (lf 12249124504285802504266) (lf 1130504670935449612) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 7852679221) (lf 9076689871766028861448) (lf 7852679221) (lf 7852679221))) (node (node (lf 11745222791) (lf 105563585478672) (lf 11745222791) (lf 11745222791)) (node (lf 131403384938639) (lf 1008901985585709100) (lf 131403384938639) (lf 131403384938639)) (node (lf 9076798002144061472918) (lf 1130522263792844822) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3211529) (lf 6789068429939049660430) (lf 3211529) (lf 3211529))) (node (node (lf 5972877333) (lf 918844280247222288) (lf 5972877333) (lf 5972877333)) (node (lf 101717107957911) (lf 131954281709620) (lf 101717107957911) (lf 101717107957911)) (node (lf 876647) (lf 891813891691561016) (lf 876647) (lf 876647)) (node (lf 3506487) (lf 9076897043945958047764) (lf 3506487) (lf 3506487))) (node (node (lf 88255274414891845003001860) (lf 918839887569453084) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12953575599) (lf 131954817794120) (lf 12953575599) (lf 12953575599)) (node (lf 1080992019110461608) (lf 5460866824533992112136) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 94562496643088) (lf 9076870031144286797860) (lf 94562496643088) (lf 94562496643088))))) (node (node (node (node (lf 1106053) (lf 105564056289308) (lf 118753162035248) (lf 1106053)) (node (lf 88859811120682653817520134) (lf 1135024764311224348) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12027736550504451858498) (lf 138553499238486) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 139104127639725) (lf 7305577260705321746440) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1138699) (lf 123157516673078) (lf 1138699) (lf 1138699)) (node (lf 15772016811) (lf 1080958479843557416) (lf 15772016811) (lf 15772016811)) (node (lf 130855441318030) (lf 1130494775464869902) (lf 130855441318030) (lf 130855441318030)) (node (lf 135805928128694) (lf 6124985642184786214924) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 12013723795) (lf 105564390883344) (lf 12013723795) (lf 12013723795)) (node (lf 12148170899) (lf 1008916279237083180) (lf 12148170899) (lf 12148170899)) (node (lf 761883) (lf 1130531060825522212) (lf 761883) (lf 761883)) (node (lf 3375389) (lf 78070694674446) (lf 3375389) (lf 3375389))) (node (node (lf 1269907) (lf 6346391615862070296604) (lf 1269907) (lf 1269907)) (node (lf 3825655849) (lf 963875885588070454) (lf 3825655849) (lf 3825655849)) (node (lf 7315693605) (lf 1130533262130511942) (lf 7315693605) (lf 7315693605)) (node (lf 3244369) (lf 9076626829067826954262) (lf 3244369) (lf 3244369)))) (node (node (node (lf 2483200005) (lf 810737553727979550) (lf 9076861034940148318264) (lf 2483200005)) (node (lf 8486322024707295297670) (lf 774706002963824670) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729796874311) (lf 891797947497889800) (lf 57729796874311) (lf 57729796874311)) (node (lf 9298240007367613317292) (lf 8560027915313891016712) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 42334217707533) (lf 963880277192015939) (lf 42334217707533) (lf 42334217707533)) (node (lf 90673421238059478307602444) (lf 1080963977401778216) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 12544308438262711230546) (lf 1130493676355878932) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 958521) (lf 6789140486433576091660) (lf 958521) (lf 958521))) (node (node (lf 98966046916740) (lf 123156845395984) (lf 98966046916740) (lf 98966046916740)) (node (lf 101716973740197) (lf 1008906383766503470) (lf 101716973740197) (lf 101716973740197)) (node (lf 1728667) (lf 1044926383417786406) (lf 1728667) (lf 1728667)) (node (lf 3162407) (lf 675621313334919188) (lf 3162407) (lf 3162407))) (node (node (lf 86441664369572064459407374) (lf 1080956280014962716) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 516157) (lf 1080981570527608886) (lf 516157) (lf 516157)) (node (lf 7047274535) (lf 138005219033168) (lf 7047274535) (lf 7047274535)) (node (lf 3318163) (lf 9076545771971115532324) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1543626759) (lf 123156577148968) (lf 1108019656671526992) (lf 1543626759)) (node (lf 57728185999397) (lf 1008906382692761630) (lf 57728185999397) (lf 57728185999397)) (node (lf 15638143177) (lf 698136016963354636) (lf 15638143177) (lf 15638143177)) (node (lf 16175186156) (lf 1107960283043069960) (lf 16175186156) (lf 16175186156))) (node (node (lf 918828892453707908) (lf 16107962403) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 61026049810471) (lf 123156577288232) (lf 61026049810471) (lf 61026049810471)) (node (lf 135804653084887) (lf 1130534358286712852) (lf 135804653084887) (lf 135804653084887)) (node (lf 974959) (lf 9076626823570268815372) (lf 974959) (lf 974959))) (node (node (lf 100615985488007) (lf 900819985864507408) (lf 100615985488007) (lf 100615985488007)) (node (lf 31339772698647) (lf 1135024765519183918) (lf 31339772698647) (lf 31339772698647)) (node (lf 778271) (lf 118757658394672) (lf 778271) (lf 778271)) (node (lf 3178801) (lf 7969822183543728963604) (lf 3178801) (lf 3178801))) (node (node (lf 303139) (lf 7527082315773431414812) (lf 303139) (lf 303139)) (node (lf 1126004372394033306) (lf 15033958484) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 15503777959) (lf 1130534364192292972) (lf 15503777959) (lf 15503777959)) (node (lf 3449251) (lf 7969885242734605287460) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1122313) (lf 138550009159724) (lf 1122313) (lf 1122313)) (node (lf 128104447385737) (lf 1080976071358775326) (lf 128104447385737) (lf 128104447385737)) (node (lf 12249124504285601153036) (lf 972862741059141644) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 139104664461493) (lf 1098953083654373384) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 26939175854093) (lf 963856087935844368) (lf 26939175854093) (lf 26939175854093)) (node (lf 1071952929991475342) (lf 1080962878158569516) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 5973401685) (lf 1071941933532561430) (lf 5973401685) (lf 5973401685)) (node (lf 3457291) (lf 6789077437138304417806) (lf 3457291) (lf 3457291))) (node (node (lf 3825377289) (lf 138551887462416) (lf 3825377289) (lf 3825377289)) (node (lf 135802505339063) (lf 7896107282434980642868) (lf 135802505339063) (lf 135802505339063)) (node (lf 106994141370981130044981282) (lf 1130522266074546232) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3473723) (lf 7305649325995941199894) (lf 3473723) (lf 3473723))) (node (node (lf 125905692598437) (lf 131954281512988) (lf 125905692598437) (lf 125905692598437)) (node (lf 12819226783) (lf 138553499123784) (lf 12819226783) (lf 12819226783)) (node (lf 7449976939) (lf 630578719991365640) (lf 7449976939) (lf 7449976939)) (node (lf 100066497314832) (lf 1044926379994775590) (lf 100066497314832) (lf 100066497314832))))) (node (node (node (node (lf 1138823) (lf 918820090991370268) (lf 1108004263508508720) (lf 1138823)) (node (lf 127005338443943) (lf 6346436652957855711262) (lf 127005338443943) (lf 127005338443943)) (node (lf 12027736550504384708614) (lf 698134917183275016) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 139104396091597) (lf 9002677715489687502856) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 11476770955) (lf 112163071557699) (lf 11476770955) (lf 11476770955)) (node (lf 26941055131661) (lf 1008901985317273640) (lf 26941055131661) (lf 26941055131661)) (node (lf 44535388905489) (lf 1130512367651176462) (lf 44535388905489) (lf 44535388905489)) (node (lf 974965) (lf 7969660049559096819724) (lf 974965) (lf 974965))) (node (node (lf 1220629) (lf 963862685005709328) (lf 1220629) (lf 1220629)) (node (lf 16308920467) (lf 1008918478260371500) (lf 16308920467) (lf 16308920467)) (node (lf 12765570287955020955674) (lf 1107975678689460260) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3490077) (lf 828740402130911246) (lf 3490077) (lf 3490077))) (node (node (lf 10478164980977407000588) (lf 7526983236581629083676) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 3825639465) (lf 7527172402059630149686) (lf 3825639465) (lf 3825639465)) (node (lf 1908965) (lf 1130537660177088582) (lf 1908965) (lf 1908965)) (node (lf 3473749) (lf 9076770944255903072278) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1122437) (lf 918821190502998046) (lf 1107994367903793222) (lf 1122437)) (node (lf 22542605918217) (lf 1008901984646184990) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729259986953) (lf 972862740790706184) (lf 57729259986953) (lf 57729259986953)) (node (lf 16175194347) (lf 6789149491433807593480) (lf 16175194347) (lf 16175194347))) (node (node (lf 95118293049483) (lf 963882476215304259) (lf 95118293049483) (lf 95118293049483)) (node (lf 130303739076749) (lf 105564391243816) (lf 130303739076749) (lf 130303739076749)) (node (lf 12544308438262711230484) (lf 137998641790996) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 860249) (lf 9076536751577721241612) (lf 860249) (lf 860249))) (node (node (lf 2080563219) (lf 900815587817930768) (lf 2080563219) (lf 2080563219)) (node (lf 134702322573477) (lf 963875885051199534) (lf 134702322573477) (lf 134702322573477)) (node (lf 1810525) (lf 1071947981182058534) (lf 1810525) (lf 1810525)) (node (lf 3326247) (lf 738671705970737172) (lf 3326247) (lf 3326247))) (node (node (lf 12819095695) (lf 7379472334386467536924) (lf 12819095695) (lf 12819095695)) (node (lf 417835) (lf 138554572718134) (lf 417835) (lf 417835)) (node (lf 7986798663) (lf 1130533263338471512) (lf 7986798663) (lf 7986798663)) (node (lf 3178857) (lf 972867685371478052) (lf 3178857) (lf 3178857)))) (node (node (node (lf 4764917767) (lf 810742501865848876) (lf 9076861052532334362712) (lf 4764917767)) (node (lf 57727649128457) (lf 105563720155166) (lf 57727649128457) (lf 57727649128457)) (node (lf 1044953874296258696) (lf 698140415009931276) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 16577896691) (lf 8560117987306438590472) (lf 16577896691) (lf 16577896691))) (node (node (lf 81604190059559036492267526) (lf 16913268899) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 91277957943850287122169894) (lf 1080981569588084776) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 135804250415255) (lf 747682760361295894) (lf 135804250415255) (lf 135804250415255)) (node (lf 3195139) (lf 1098955282677628940) (lf 3195139) (lf 3195139))) (node (node (lf 819742003734659206) (lf 131953609588752) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 34638307581975) (lf 864791196093300788) (lf 34638307581975) (lf 34638307581975)) (node (lf 1827031) (lf 129752774836272) (lf 1827031) (lf 1827031)) (node (lf 3375413) (lf 972858889278717972) (lf 3375413) (lf 3375413))) (node (node (lf 1400995) (lf 864791194482688028) (lf 1400995) (lf 1400995)) (node (lf 1564735) (lf 131955758202966) (lf 1564735) (lf 1564735)) (node (lf 13282128667113555558440) (lf 1108015261108060268) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3359103) (lf 1062939679261327396) (lf 3359103) (lf 3359103)))) (node (node (node (lf 2751602697) (lf 105564794544174) (lf 2751602697) (lf 2751602697)) (node (lf 1044928033423917192) (lf 138549068988446) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 130305886871693) (lf 1062934733606715404) (lf 130305886871693) (lf 130305886871693)) (node (lf 134706416615604) (lf 9076770936559321677832) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 44533509398543) (lf 774706000279355408) (lf 44533509398543) (lf 44533509398543)) (node (lf 26941189365801) (lf 1008906383632285740) (lf 26941189365801) (lf 26941189365801)) (node (lf 5973385289) (lf 747687708499165220) (lf 5973385289) (lf 5973385289)) (node (lf 3211535) (lf 738668407435853838) (lf 3211535) (lf 3211535))) (node (node (lf 1261038683465875464) (lf 138552155930640) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 135801968418967) (lf 1008918478797242420) (lf 135801968418967) (lf 135801968418967)) (node (lf 1876131) (lf 1130533261190987832) (lf 1876131) (lf 1876131)) (node (lf 3162439) (lf 8781388851895389683734) (lf 3162439) (lf 3162439))) (node (node (lf 6641602578041397330052) (lf 1008916278163341340) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 614467) (lf 1080981572004003916) (lf 614467) (lf 614467)) (node (lf 16040943819) (lf 9076428662987640897544) (lf 16040943819) (lf 16040943819)) (node (lf 112155286855696) (lf 828753596270444582) (lf 112155286855696) (lf 112155286855696))))) (node (node (node (node (lf 1335435) (lf 123156242333724) (lf 891813886658396216) (lf 1335435)) (node (lf 100617059360903) (lf 756691604454309918) (lf 100617059360903) (lf 100617059360903)) (node (lf 127008023060679) (lf 738675560167014408) (lf 127008023060679) (lf 127008023060679)) (node (lf 139104127590573) (lf 7969669054559328321544) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 13624500363) (lf 15033958563) (lf 13624500363) (lf 13624500363)) (node (lf 59926672416781) (lf 810740297540993064) (lf 59926672416781) (lf 59926672416781)) (node (lf 1513254010118275088) (lf 1044920335231418382) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 974953) (lf 9076464693983683182604) (lf 974953) (lf 974953))) (node (node (lf 5704491029) (lf 783720896249823248) (lf 5704491029) (lf 5704491029)) (node (lf 64325255864357) (lf 1135024765384966188) (lf 64325255864357) (lf 64325255864357)) (node (lf 2056413) (lf 828753601303609382) (lf 2056413) (lf 2056413)) (node (lf 3440927) (lf 972855590743834638) (lf 3440927) (lf 3440927))) (node (node (lf 10537312397) (lf 1080950782456741916) (lf 10537312397) (lf 10537312397)) (node (lf 101717107974313) (lf 7896125297933001785398) (lf 101717107974313) (lf 101717107974313)) (node (lf 15906676901) (lf 138003205521488) (lf 15906676901) (lf 15906676901)) (node (lf 3424599) (lf 9076897045045469675542) (lf 3424599) (lf 3424599)))) (node (node (node (lf 11074183301) (lf 123156242350110) (lf 9076843028238220197958) (lf 11074183301)) (node (lf 57727649128487) (lf 1008905283181117470) (lf 57727649128487) (lf 57727649128487)) (node (lf 57730333745161) (lf 1062934733338279944) (lf 57730333745161) (lf 57730333745161)) (node (lf 16175194287) (lf 8560036922513145774088) (lf 16175194287) (lf 16175194287))) (node (node (lf 112710479093893) (lf 117653516222531) (lf 112710479093893) (lf 112710479093893)) (node (lf 1062944631225090188) (lf 900812290088566824) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 65426780905495) (lf 1130512368053829652) (lf 65426780905495) (lf 65426780905495)) (node (lf 13872483031964266987576) (lf 972854491231944716) (lf 13872483031964266987576) (lf 13872483031964266987576))) (node (node (lf 3691175943) (lf 105565196288016) (lf 3691175943) (lf 3691175943)) (node (lf 134702591025301) (lf 1008916279371300910) (lf 134702591025301) (lf 134702591025301)) (node (lf 15101305037) (lf 1130538757541249062) (lf 15101305037) (lf 15101305037)) (node (lf 3391789) (lf 747678905225494548) (lf 3391789) (lf 3391789))) (node (node (lf 15100797085) (lf 1008900885000323100) (lf 15100797085) (lf 15100797085)) (node (lf 1564827) (lf 123158725656648) (lf 1564827) (lf 1564827)) (node (lf 16577798375) (lf 1062977065811017832) (lf 16577798375) (lf 16577798375)) (node (lf 3342697) (lf 1098968476816900132) (lf 3342697) (lf 3342697)))) (node (node (node (lf 11208302727) (lf 105564659540012) (lf 9076870070726705397868) (lf 11208302727)) (node (lf 101716168335525) (lf 7527172388865490616350) (lf 101716168335525) (lf 101716168335525)) (node (lf 1663115) (lf 76969035390988) (lf 1663115) (lf 1663115)) (node (lf 16577880243) (lf 891787498379329544) (lf 16577880243) (lf 16577880243))) (node (node (lf 10671480971) (lf 756690501989793808) (lf 10671480971) (lf 10671480971)) (node (lf 131403384971431) (lf 138554572603432) (lf 131403384971431) (lf 131403384971431)) (node (lf 9076798002144061571270) (lf 1130504671606538262) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3449251) (lf 9076842996352382992396) (lf 3449251) (lf 3449251))) (node (node (lf 963870386419851398) (lf 117660629778448) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 93696104730989123407855638) (lf 900825490670551092) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15101305049) (lf 134150821412912) (lf 15101305049) (lf 15101305049)) (node (lf 3506485) (lf 9076770943156391444500) (lf 3506485) (lf 3506485))) (node (node (lf 29140078338053) (lf 1008906382558543900) (lf 29140078338053) (lf 29140078338053)) (node (lf 4228243487) (lf 16913400000) (lf 4228243487) (lf 4228243487)) (node (lf 132506789388489) (lf 1130538762373087342) (lf 132506789388489) (lf 132506789388489)) (node (lf 89620801110032) (lf 8560262117887677497380) (lf 89620801110032) (lf 89620801110032)))) (node (node (node (lf 110512261111943) (lf 105565197197364) (lf 110512261111943) (lf 110512261111943)) (node (lf 1400875) (lf 131956429013022) (lf 1400875) (lf 1400875)) (node (lf 1062970472097464460) (lf 1130537656284774412) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 974935) (lf 5460875833932270125068) (lf 974935) (lf 974935))) (node (node (lf 44533509398537) (lf 86867055984656) (lf 44533509398537) (lf 44533509398537)) (node (lf 11215841098488869093392) (lf 918839888643194924) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 123159866687688) (lf 828752501791981604) (lf 123159866687688) (lf 123159866687688)) (node (lf 3408145) (lf 7969732108252646506510) (lf 3408145) (lf 3408145))) (node (node (lf 1261056277933621256) (lf 16912121872) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 9076653869361651925158) (lf 131953475616820) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1990891) (lf 1107986673805738040) (lf 1990891) (lf 1990891)) (node (lf 3375433) (lf 828744798566744086) (lf 3375433) (lf 3375433))) (node (node (lf 8412526040113556504708) (lf 7896125283639350624284) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15369576581) (lf 138554572898380) (lf 15369576581) (lf 15369576581)) (node (lf 1941613) (lf 6789041405042750504968) (lf 1941613) (lf 1941613)) (node (lf 15032934416) (lf 1044926379995037734) (lf 15032934416) (lf 15032934416)))))) (node (node (node (node (node (lf 548869) (lf 756694358065217564) (lf 1071957873766367280) (lf 548869)) (node (lf 88858040197222780681601030) (lf 138548934770716) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 15302459524) (lf 16913268820) (lf 15302459524) (lf 15302459524)) (node (lf 132507057873101) (lf 6051198663690790535176) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 900812293645844612) (lf 105565331415094) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 11611234443) (lf 7379472340983537303592) (lf 11611234443) (lf 11611234443)) (node (lf 16040648847) (lf 738675560569667598) (lf 16040648847) (lf 16040648847)) (node (lf 135805189939383) (lf 9076437672385918910476) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 10134659219) (lf 774711497837576208) (lf 10134659219) (lf 10134659219)) (node (lf 3557187603) (lf 138551351410732) (lf 3557187603) (lf 3557187603)) (node (lf 778333) (lf 137999715794980) (lf 778333) (lf 778333)) (node (lf 3424537) (lf 9076536752677232869390) (lf 3424537) (lf 3424537))) (node (node (lf 221195) (lf 16913268752) (lf 221195) (lf 221195)) (node (lf 1515577) (lf 138553498959924) (lf 1515577) (lf 1515577)) (node (lf 7315726437) (lf 1044943975603830854) (lf 7315726437) (lf 7315726437)) (node (lf 3440973) (lf 828744800177422358) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1409359877) (lf 756694358199435294) (lf 1107986671322398776) (lf 1409359877)) (node (lf 8486322024707362447522) (lf 864785697058684958) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1035945575462789254) (lf 137997836484616) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 8855504637150434525356) (lf 7305649318299359805448) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 42333143932939) (lf 16913006659) (lf 42333143932939) (lf 42333143932939)) (node (lf 90673421184014633310388236) (lf 7527091329569755938856) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 16309182611) (lf 1107970730014720014) (lf 16309182611) (lf 16309182611)) (node (lf 7986683961) (lf 8559964867118130970636) (lf 7986683961) (lf 7986683961))) (node (node (lf 810733704834072708) (lf 918828887084204048) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 93091568025198314593337364) (lf 1080962878292787246) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1826971) (lf 137999850012710) (lf 1826971) (lf 1826971)) (node (lf 3195173) (lf 9076861011850404134926) (lf 3195173) (lf 3195173))) (node (node (lf 10551960965571011592206) (lf 7527028272577902870556) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 101717040857256) (lf 131953609834550) (lf 101717040857256) (lf 101717040857256)) (node (lf 7449944167) (lf 138004682096720) (lf 7449944167) (lf 7449944167)) (node (lf 3440987) (lf 7969741127546529169444) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1543577607) (lf 783718705078321192) (lf 1099005860212703312) (lf 1543577607)) (node (lf 26940786647049) (lf 7527091324072197799966) (lf 26940786647049) (lf 26940786647049)) (node (lf 128107668906183) (lf 1107970729612066824) (lf 128107668906183) (lf 128107668906183)) (node (lf 132507124990184) (lf 1044909887320358920) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 918828891447050372) (lf 16912121923) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 61026184060967) (lf 918826688598081576) (lf 61026184060967) (lf 61026184060967)) (node (lf 135804250415315) (lf 1062934734143586324) (lf 135804250415315) (lf 135804250415315)) (node (lf 139105000128732) (lf 828739302619283468) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 100615985488019) (lf 123157382332432) (lf 100615985488019) (lf 100615985488019)) (node (lf 1098977826827436180) (lf 131953072963630) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 16980353181) (lf 138001997414448) (lf 16980353181) (lf 16980353181)) (node (lf 3440943) (lf 1098959680723877908) (lf 3440943) (lf 3440943))) (node (node (lf 123158188507292) (lf 1008901984511967260) (lf 123158188507292) (lf 123158188507292)) (node (lf 1400987) (lf 131955087114316) (lf 1400987) (lf 1400987)) (node (lf 16040911015) (lf 1108013062084804712) (lf 16040911015) (lf 16040911015)) (node (lf 3482023) (lf 8560118002699601379364) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11208417415) (lf 123156846370860) (lf 11208417415) (lf 11208417415)) (node (lf 128104447402121) (lf 918821191039942686) (lf 128104447402121) (lf 128104447402121)) (node (lf 12249052440094493458444) (lf 891797947766325260) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 7852564533) (lf 972852292208951304) (lf 7852564533) (lf 7852564533))) (node (node (lf 11745353871) (lf 900805692213133328) (lf 11745353871) (lf 11745353871)) (node (lf 131404458745999) (lf 7379508371979579588652) (lf 131404458745999) (lf 131404458745999)) (node (lf 9076798001593970114710) (lf 1044920335768289302) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3227913) (lf 666610815545278478) (lf 3227913) (lf 3227913))) (node (node (lf 3825393673) (lf 963880277192015888) (lf 3825393673) (lf 3825393673)) (node (lf 135802102669491) (lf 138551351476276) (lf 135802102669491) (lf 135802102669491)) (node (lf 843843) (lf 1130512370469748792) (lf 843843) (lf 843843)) (node (lf 3359035) (lf 6125057705276382412822) (lf 3359035) (lf 3359035))) (node (node (lf 88255274414894044026257412) (lf 105563585937436) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12953575583) (lf 138551887560776) (lf 12953575583) (lf 12953575583)) (node (lf 1049465172316979368) (lf 5534653800828964536328) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 95668450738192) (lf 828753594659766310) (lf 95668450738192) (lf 95668450738192))))) (node (node (node (node (lf 1138821) (lf 105563585798172) (lf 134148203872304) (lf 1138821)) (node (lf 88859811120685952352403462) (lf 131956428996636) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12027664485213765386246) (lf 138554572980310) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 139104396091621) (lf 666607517010395144) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1006739467) (lf 131953610481718) (lf 1006739467) (lf 1006739467)) (node (lf 8633859947400709554314) (lf 6715398561528040243240) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 130856783528078) (lf 85221681004558) (lf 130856783528078) (lf 130856783528078)) (node (lf 1112522164304265398) (lf 666609713886167052) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 14161207443) (lf 900812289282998288) (lf 14161207443) (lf 14161207443)) (node (lf 16308936883) (lf 1080973873275011116) (lf 16308936883) (lf 16308936883)) (node (lf 778267) (lf 1062939682415673380) (lf 778267) (lf 778267)) (node (lf 3391773) (lf 972855590743572494) (lf 3391773) (lf 3391773))) (node (node (lf 1269899) (lf 6641539521041959993372) (lf 1269899) (lf 1269899)) (node (lf 3825655849) (lf 123158188703798) (lf 3825655849) (lf 3825655849)) (node (lf 7852564517) (lf 1071965573368102982) (lf 7852564517) (lf 7852564517)) (node (lf 3375445) (lf 9076689879462610255894) (lf 3375445) (lf 3375445)))) (node (node (node (lf 9463472261) (lf 819744752982736926) (lf 972886377069412422) (lf 9463472261)) (node (lf 1384489) (lf 1008900885134540830) (lf 1384489) (lf 1384489)) (node (lf 44535120453641) (lf 1130512367248523272) (lf 44535120453641) (lf 44535120453641)) (node (lf 1957999) (lf 8781388844198808289288) (lf 1957999) (lf 1957999))) (node (node (lf 42334217805837) (lf 131954817695811) (lf 42334217805837) (lf 42334217805837)) (node (lf 95119232770189) (lf 1135007172930224168) (lf 95119232770189) (lf 95119232770189)) (node (lf 12544200349672429731860) (lf 747682760227078164) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 7852597337) (lf 738667310071709708) (lf 7852597337) (lf 7852597337))) (node (node (lf 810733704834072708) (lf 131952938418192) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 101716973740181) (lf 1080963977804431406) (lf 101716973740181) (lf 101716973740181)) (node (lf 2056395) (lf 1130531060959739942) (lf 2056395) (lf 2056395)) (node (lf 3211559) (lf 7969669061156398088212) (lf 3211559) (lf 3211559))) (node (node (lf 10671546511) (lf 1134999475543408668) (lf 10671546511) (lf 10671546511)) (node (lf 499763) (lf 1135024766056054838) (lf 499763) (lf 499763)) (node (lf 7986864231) (lf 1044953871208480856) (lf 7986864231) (lf 7986864231)) (node (lf 3514795) (lf 828752495148138532) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2617368583) (lf 138549740724264) (lf 8707908156658962727000) (lf 2617368583)) (node (lf 57727112224777) (lf 1080963976730689566) (lf 57727112224777) (lf 57727112224777)) (node (lf 14564270217) (lf 666609712476880908) (lf 14564270217) (lf 14564270217)) (node (lf 16175186152) (lf 7305739390291907379208) (lf 16175186152) (lf 16175186152))) (node (node (lf 1171471) (lf 16107962531) (lf 1171471) (lf 1171471)) (node (lf 34637770711055) (lf 131952670310440) (lf 34637770711055) (lf 34637770711055)) (node (lf 122610110881943) (lf 1130537656821645332) (lf 122610110881943) (lf 122610110881943)) (node (lf 1720439936224313406) (lf 8560181039900245147660) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 118208171532423) (lf 918834384642424848) (lf 118208171532423) (lf 118208171532423)) (node (lf 65424767508519) (lf 131956429144110) (lf 65424767508519) (lf 65424767508519)) (node (lf 15101321431) (lf 138003205521456) (lf 15101321431) (lf 15101321431)) (node (lf 3211569) (lf 9002839851673342902292) (lf 3211569) (lf 3211569))) (node (node (lf 319523) (lf 1008905283046899740) (lf 319523) (lf 319523)) (node (lf 4094074925) (lf 16107700308) (lf 4094074925) (lf 4094074925)) (node (lf 9076870068535266164902) (lf 1099008061853302892) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3187075) (lf 8560181053094384680996) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1140924423) (lf 138550008373292) (lf 1140924423) (lf 1140924423)) (node (lf 128105521160329) (lf 1135019266887221278) (lf 128105521160329) (lf 128105521160329)) (node (lf 12249124504285802504204) (lf 1044912086343442444) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 138554908754148) (lf 1107960283043332104) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 44531361898509) (lf 123155771523088) (lf 44531361898509) (lf 44531361898509)) (node (lf 1071961176664260750) (lf 7379517379178834346028) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 5973401673) (lf 1130534358420930582) (lf 5973401673) (lf 5973401673)) (node (lf 3195149) (lf 675618014800035854) (lf 3195149) (lf 3195149))) (node (node (lf 5972860937) (lf 112155823800336) (lf 5972860937) (lf 5972860937)) (node (lf 101717107859607) (lf 1008916279773954100) (lf 101717107859607) (lf 101717107859607)) (node (lf 1892581) (lf 1044936279022436408) (lf 1892581) (lf 1892581)) (node (lf 3506491) (lf 738672807629848598) (lf 3506491) (lf 3506491))) (node (node (lf 99517145063557) (lf 138551351279644) (lf 99517145063557) (lf 99517145063557)) (node (lf 12953575609) (lf 123158993207372) (lf 12953575609) (lf 12953575609)) (node (lf 16040960235) (lf 7969624018563054534664) (lf 16040960235) (lf 16040960235)) (node (lf 100060054863888) (lf 1071947978161651750) (lf 100060054863888) (lf 100060054863888))))) (node (node (node (node (lf 1204359) (lf 85767544659996) (lf 1108013059601662000) (lf 1204359)) (node (lf 100616656707719) (lf 6641584558137745408030) (lf 100616656707719) (lf 100616656707719)) (node (lf 14430052551) (lf 698136016694919176) (lf 14430052551) (lf 14430052551)) (node (lf 139104396091565) (lf 675614714117668872) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 13624254603) (lf 12886237268) (lf 13624254603) (lf 13624254603)) (node (lf 24741897609229) (lf 1080959579355201576) (lf 24741897609229) (lf 24741897609229)) (node (lf 184723389907016) (lf 85221681266702) (lf 184723389907016) (lf 184723389907016)) (node (lf 7986913385) (lf 8559955859918876213260) (lf 7986913385) (lf 7986913385))) (node (node (lf 1946329107) (lf 123156576927760) (lf 1946329107) (lf 1946329107)) (node (lf 8929043885775664726162) (lf 1080976072298299436) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1827037) (lf 1130538757407031332) (lf 1827037) (lf 1827037)) (node (lf 3522845) (lf 7969822180245194080270) (lf 3522845) (lf 3522845))) (node (node (lf 10478164998020038606868) (lf 711654508668895260) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 466997) (lf 1008916279908171830) (lf 466997) (lf 466997)) (node (lf 15638241445) (lf 1107994370387132486) (lf 15638241445) (lf 15638241445)) (node (lf 3539285) (lf 9076843001849941131286) (lf 3539285) (lf 3539285)))) (node (node (node (lf 10000375941) (lf 86867056287774) (lf 8560262136579375169606) (lf 10000375941)) (node (lf 57727112241189) (lf 6715425577628246376478) (lf 57727112241189) (lf 57727112241189)) (node (lf 57730333810761) (lf 1130522262853320712) (lf 57730333810761) (lf 57730333810761)) (node (lf 132507192090799) (lf 7305658325498614562824) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 112710479093899) (lf 123158993854540) (lf 112710479093899) (lf 112710479093899)) (node (lf 95119165653132) (lf 123158188589096) (lf 95119165653132) (lf 95119165653132)) (node (lf 1761367) (lf 828747553519894548) (lf 1761367) (lf 1761367)) (node (lf 860217) (lf 747674507178983436) (lf 860217) (lf 860217))) (node (node (lf 3691175955) (lf 963865983540641808) (lf 3691175955) (lf 3691175955)) (node (lf 134702322573461) (lf 123158188638254) (lf 134702322573461) (lf 134702322573461)) (node (lf 6241820749) (lf 1130534359494672422) (lf 6241820749) (lf 6241820749)) (node (lf 3424553) (lf 6789140490831622602772) (lf 3424553) (lf 3424553))) (node (node (lf 105014031999119) (lf 7527046286976412385308) (lf 105014031999119) (lf 105014031999119)) (node (lf 11584834534455200006170) (lf 918844288031883336) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 7986798631) (lf 1071975468972752984) (lf 7986798631) (lf 7986798631)) (node (lf 3211625) (lf 1044925280483147812) (lf 3211625) (lf 3211625)))) (node (node (node (lf 4765048839) (lf 810742495423397932) (lf 9076897081329353392216) (lf 4765048839)) (node (lf 57728185999369) (lf 123158188507166) (lf 57728185999369) (lf 57728185999369)) (node (lf 1679563) (lf 738675560435449868) (lf 1679563) (lf 1679563)) (node (lf 16443662547) (lf 8707691939896383438856) (lf 16443662547) (lf 16443662547))) (node (node (lf 9961448974183116652550) (lf 16913268803) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 91277957943850287122169870) (lf 1135024765116530728) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 118211661586583) (lf 1130494776001740822) (lf 118211661586583) (lf 118211661586583)) (node (lf 3219847) (lf 1107962482066587660) (lf 3219847) (lf 3219847))) (node (node (lf 963857191810515078) (lf 138550679355408) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 65424633159703) (lf 1008906384169156660) (lf 65424633159703) (lf 65424633159703)) (node (lf 14967038111) (lf 138004547862576) (lf 14967038111) (lf 14967038111)) (node (lf 3391797) (lf 1044916484390387732) (lf 3391797) (lf 3391797))) (node (node (lf 1466531) (lf 7379517370382741323804) (lf 1466531) (lf 1466531)) (node (lf 4228309039) (lf 138552827969622) (lf 4228309039) (lf 4228309039)) (node (lf 132506789404873) (lf 1130538762238869612) (lf 132506789404873) (lf 132506789404873)) (node (lf 3383707) (lf 1071946878650286116) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4899086345) (lf 123156979802158) (lf 4899086345) (lf 4899086345)) (node (lf 8560118005452542083208) (lf 1008923974879068190) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 15906611405) (lf 1071941932861472780) (lf 15906611405) (lf 15906611405)) (node (lf 1135041812513980596) (lf 9003056017858387312648) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 26939175837705) (lf 819741997224149008) (lf 26939175837705) (lf 26939175837705)) (node (lf 26941189365777) (lf 1080963977670213676) (lf 26941189365777) (lf 26941189365777)) (node (lf 729173) (lf 1130494776941264932) (lf 729173) (lf 729173)) (node (lf 3244303) (lf 6789140487533087719438) (lf 3244303) (lf 3244303))) (node (node (lf 1261056275651919880) (lf 117653516222480) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 105015642742935) (lf 1080976072835170356) (lf 105015642742935) (lf 105015642742935)) (node (lf 1925351) (lf 1071957876786708536) (lf 1925351) (lf 1925351)) (node (lf 3227975) (lf 9076536757075279380502) (lf 3227975) (lf 3227975))) (node (node (lf 8412526040113757855906) (lf 1080973872201269276) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 680003) (lf 1135024767532449868) (lf 680003) (lf 680003)) (node (lf 16040943787) (lf 5460875831733246869512) (lf 16040943787) (lf 16040943787)) (node (lf 5637693456) (lf 8560118003799113007142) (lf 5637693456) (lf 5637693456))))) (node (node (node (node (lf 1335443) (lf 123155771842588) (lf 8560181064089500958776) (lf 1335443)) (node (lf 127005875364007) (lf 7895963155152276619294) (lf 127005875364007) (lf 127005875364007)) (node (lf 118210990497927) (lf 1130493675550572552) (lf 118210990497927) (lf 118210990497927)) (node (lf 130307497500845) (lf 9076473698983914684424) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 7453250302387237781643) (lf 15033958467) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 33538124849165) (lf 1008905283852206120) (lf 33538124849165) (lf 33538124849165)) (node (lf 1728595) (lf 1062934733740933134) (lf 1728595) (lf 1728595)) (node (lf 974937) (lf 675616913140924428) (lf 974937) (lf 974937))) (node (node (lf 5704687637) (lf 810742494416699408) (lf 5704687637) (lf 5704687637)) (node (lf 64325255864341) (lf 131956429127724) (lf 64325255864341) (lf 64325255864341)) (node (lf 1810587) (lf 1130504672680280102) (lf 1810587) (lf 1810587)) (node (lf 3473695) (lf 1044913185855504398) (lf 3473695) (lf 3473695))) (node (node (lf 121506572181645) (lf 6346436651858344083484) (lf 121506572181645) (lf 121506572181645)) (node (lf 106115288719529) (lf 1008918478931460150) (lf 106115288719529) (lf 106115288719529)) (node (lf 2007269) (lf 127553751547984) (lf 2007269) (lf 2007269)) (node (lf 3490135) (lf 747687701318516772) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1220741) (lf 123155906060318) (lf 9076861042636729712710) (lf 1220741)) (node (lf 31338833174537) (lf 1080962877219045406) (lf 31338833174537) (lf 31338833174537)) (node (lf 12101460473106039095304) (lf 1071941932593037320) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 16040943791) (lf 8781397851398063046664) (lf 16040943791) (lf 16040943791))) (node (node (lf 112711552835717) (lf 15033720916) (lf 112711552835717) (lf 112711552835717)) (node (lf 129753983254668) (lf 7896107275837910876200) (lf 129753983254668) (lf 129753983254668)) (node (lf 103367511432038939215151174) (lf 85222083919892) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2072827) (lf 1044912086343614476) (lf 2072827) (lf 2072827))) (node (node (lf 5838921751) (lf 900818886352863248) (lf 5838921751) (lf 5838921751)) (node (lf 134702322458773) (lf 1080973873409228846) (lf 134702322458773) (lf 134702322458773)) (node (lf 16980386013) (lf 101158828245019) (lf 16980386013) (lf 16980386013)) (node (lf 3440941) (lf 9076545763175022510100) (lf 3440941) (lf 3440941))) (node (node (lf 15101075615) (lf 1080958479038251036) (lf 15101075615) (lf 15101075615)) (node (lf 2056383) (lf 131954818678856) (lf 2056383) (lf 2056383)) (node (lf 15638257863) (lf 1130533264412213352) (lf 15638257863) (lf 15638257863)) (node (lf 3244397) (lf 1107975676205858852) (lf 3244397) (lf 3244397)))) (node (node (node (lf 13355786375) (lf 900814494413422636) (lf 9076897092324469669996) (lf 13355786375)) (node (lf 92919941079177) (lf 900806792530427934) (lf 92919941079177) (lf 92919941079177)) (node (lf 1679437) (lf 85221546786828) (lf 1679437) (lf 1679437)) (node (lf 16309182643) (lf 7969885227341442498568) (lf 16309182643) (lf 16309182643))) (node (node (lf 11745222795) (lf 774704900767711248) (lf 11745222795) (lf 11745222795)) (node (lf 131403384971407) (lf 6641611587432091074604) (lf 131403384971407) (lf 131403384971407)) (node (lf 8191327264458147414166) (lf 891797948437413910) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3514795) (lf 9076861010750892507148) (lf 3514795) (lf 3514795))) (node (node (lf 7896026205551422750854) (lf 15033958416) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 93696104703966975552176150) (lf 105565196550196) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 123709958095064) (lf 138005084799024) (lf 123709958095064) (lf 123709958095064)) (node (lf 3359031) (lf 9003056024455457079316) (lf 3359031) (lf 3359031))) (node (node (lf 55528894341157) (lf 1080963976596471836) (lf 55528894341157) (lf 55528894341157)) (node (lf 516143) (lf 918844280784126024) (lf 516143) (lf 516143)) (node (lf 132506789388457) (lf 1108019659154571380) (lf 132506789388457) (lf 132506789388457)) (node (lf 86865915133968) (lf 8781623046772594769956) (lf 86865915133968) (lf 86865915133968)))) (node (node (node (lf 110512261111941) (lf 123157383241780) (lf 110512261111941) (lf 110512261111941)) (node (lf 3154485291) (lf 138553498779678) (lf 3154485291) (lf 3154485291)) (node (lf 16040681671) (lf 1107970729880502284) (lf 16040681671) (lf 16040681671)) (node (lf 974903) (lf 6051171644292049518604) (lf 974903) (lf 974903))) (node (node (lf 10035244958226898321416) (lf 963857187447488528) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 1369121227842846736) (lf 105564659679276) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 15034163414) (lf 1130504672546062372) (lf 15034163414) (lf 15034163414)) (node (lf 3457297) (lf 8560027918612425900046) (lf 3457297) (lf 3457297))) (node (node (lf 1269787) (lf 123159664312336) (lf 1269787) (lf 1269787)) (node (lf 9076653869361651925142) (lf 138550545383476) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1925283) (lf 1130538758749208632) (lf 1925283) (lf 1925283)) (node (lf 3408201) (lf 82468741185558) (lf 3408201) (lf 3408201))) (node (node (lf 1368103) (lf 1008918477186629660) (lf 1368103) (lf 1368103)) (node (lf 15369609349) (lf 123159664312404) (lf 15369609349) (lf 15369609349)) (node (lf 59930564993069) (lf 639585919246123016) (lf 59930564993069) (lf 59930564993069)) (node (lf 16107462672) (lf 9076861025044543668262) (lf 16107462672) (lf 16107462672)))))))
set_option maxRecDepth 524288 in
private def p33218 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3dbc7ed804723721bac37487710f5a1f1439985af1f4a46b60e785b706ae08322d7c5bf088e109c2688fdb03a61a847e18265045217a4160863d1fae17b42d78632a3533f4c7e591ad23523f4a8e2c1671edd470e01f91b2a383073c2dc820ca37b170486551a9a36e46a47ed91bb8b6a44728d4d1a91f4a012c8db807b0dd21eb43a991bd1ede46ec1b891bf82ce3f0a8ddc5c103a646ea8dec5c103a60de48ddc22d05820bfc7d951a9809646dc8d4807aa37301ec8dbc023236b16548d9c44d080d46c60d78efaa35b3f4435c8fc3235a3e942e091a4a35b3f447e591ad23463ecc35c8fc306e616e40e7804b07e605bc2798f39082642743bc81af0f5a3bec39991af858a082a8d6cfcb0b72073c7e8804b1fb646743bc87750f5a1f3c39986e3041a01ec1ab816f004645ac7b78f39033a03328d5c779230e082a8d4c6eb234f1dc43bd9116a34b432c8d1c1691edd46860b98fc2a33f067401b80cca33b0fcc2da84b90825466e006906ca33306748cbc00d232b005c09451938d523f628c8c37309aa1a328c7c5c3231b1aa48c5d0a91fb146260068017067a04b28c3c7ad0e65461634e8fdaa30715f432144cf899e13242995181a22a001e87187b4800b019c7d280691f9616e40308efb000600040028007058a456c10581a30e6a1dc43bd8413096e12e40ac856b86e63f6a2b2c56b0aca45fe163820aa2fb15f4337517b8dd643be3b8877b2229103e1f9840e89cb111487744e389c6148427251798caa45de2cf8582a2eb141420b84fea2e7167c8785171806e45be0ce9120a29f0d5c8a7516d8d761abc7e1833d1fb145ae01480251d5d45a62da84bd0825459e3d686e8a2cb016c04343838b92017c213438187020ee41c15163805e44b28b0c5930bcd457e026808f00154576337830f0c59453e0e7914ea2b7073c162820b01aa456639891578f921bda8aac4d3084d454e008800d02a945460068156a29f16b4029820ca29b09bc8a5c453011545262aa841709b9422e035908a82bb00bc0408015018d05660ae801702b119e622b848a8ce7041c093462d8cf215cc33946298c5a15c431447418f8e1d028a3c66917a145162488489013603a28a1c27f05ad45062d181fca27f024c061513d87d20dea89dc10702ad44e62b785710c8544de05689fe8f7b1dc43de51358f9e1dd488a41e3839a00ac15081e2a267041c09651318bde18aa897c09301d144b604980c68d23195433a468d8d1a15e4348512b83a6172c116512987ca425a893c53d08111d8e3e68762a24b15cc204512385720afc14380c4a243024c06250cf831e06240625013a19e404a88fc1d5050e008288ec04b21f5446e1a7820ca23300642c151178b7244561f98410a2270fcc02b8412a2230c2c1e6510f807e04a2886c1d30b8e160a885c7b10dc543ae21790eaa2131544245510784c6171c02e8228a20b03ec07e8df4a207252c334897c8e4f01ec39387d10dc91d463e48750a203175410590ff8f621ed287bc7cf0e9943ae87590f700f543f6871878aa1f70fcc20890f980f61dd487bc7cf0dc543d634b8daca1e70a141744ccf9af60c6c66747938f9a1e4a878c44f21df00d420350ed8b061b0432d8532a1d70fcc0e7872d0eea0834340841283cf0734015858b03cd43a622685e2a1cf16ec2f250e587222e2a3e5c00b0e4a1f3c36846dd8dba1f2a206c3f30819438e3e78774a1c307340f150df80b6020a86dc6c121b5437619883cca1b7195c299450b850a026407440cd820e04a2064c0c9001e0332237c18307b204e40d4446988d2142c23750d98986435e3cf871c8d93150c36450d58d7e1b1c36486550b32160a095c12b002204c2869c1d10066168419d826903f5022e045800d0111434601f84028daf002c36b86d48e0f1f343835013a02640143539016a19f433c80186a52029433e35d86a3201543362ca8400a197074c1b78265045543262c581e2a18f134421350c581320b6c07450c3839215040e150c186260f3285fc30b06f942ee0d790bb01d142f601f812ca177006c0ab50b9888e193a0d0c189034142de083815aa16b07440208020a167166c23b84088f831f3c3e04ca19946328429950b1a1561eda857c5a300821012856c1af02aa006c07450ab8fa21c9a854c6550d1d429e08483cca14b041c01e833f0259027e0c7809ea037169c2d4901aa147172c11550a183a608b284fc10d02a942760838154a137115c247509981ce0bba84bc28505dd42560e985cd04591bc63e486f08f7f1f243df50938caa19ba848d0911822186459050918c2a188458f508f8a7e423635f86c8a117173411547998fae1e6239ec7d30e791e7e36e879c8ecb1e7c3d78764a1131d643e68710a10f0f7c599508580ea388a841c6dd0ec60d72840c28505d541fe2de85e2a0fb0a1430f81ed057117ae2b7868a8bd317a42b785eaa0f7170c345507983aa075c1e65077850a0aea387c6bf0c421b2a380c7d30e1d1b7e36f8700a0eb07a415b47578fa61d5a839c4eb094212c2838c30b20df0a141e646e18dc21e64261506d8b3e101a3d8c7cf0e591b4e36987b10ad91d263e387488e8b1f5c3a2506b820e008238cc7d70e3141a63ec87218f5e1c823eac7d70fa9419e36f8714a0cb060405481990203040437ec70f0fa61bf2831c5fb078e14ca830c45b0911) (ReplayFast.packedGroup 6 0x16fc8ed400581123f4c7e5911b000a01747d280591df63ecc162804300b63dbc2dc81cf04de0fcc8a68fd10976104c3bc87ad0e66083c1ab8fdb0b7a468a002cfd301123f2c1978fa50b7238a488d91d31f66018477d8043047603c48d7872d0f9e1b8c03d91b7000a3f428d7c1cf047646ba8e9cfb31ede38a48e981611e7203dc8cc8eaea3a738a47b781691fa246dc1978fcb1f4a010c8ef807b0b720fcc37586e90ee21eb43bd8733082604fc8e051cda18607248e5c5510abd46c632a8688865f38a40318efb00ce3dbc88d82650b823f2c0218019001a005c0b08f39231246c4906832ea3633f641b891d2865f341c68283a70752089c19783e505820f3416e8fd723e21ddc3e486f701ae04a4047819d1d5d446e8d88fc300b63dbc88d80591df6114c8e58fb301da47da8e5c05d1f4a3f0c02d8f6f069a016477d8fb3129a0b141cb8935127e0c2c89e51b19f863f2c71491cb1f86010c00691f300ce01847d28efb02da3ce48d880eb233e3aba8d8c5b9047e073c8db807b239a1ba47ed87ad09aa1ccc8e080cd09fe0d2c0de8158a30f16442f786450c4d15961a691c081133f4c2b28e290112112c37a844b1f86461c8aa8fd1247e020a8c3cf6f1f86112c8eb456b8062020a044c56b0aca38a47e98fcb011209bc04091b1237a3e948c38fb2a36315947148fd30ad60224137808100623ce48a68fd102ca3dba044cfcb1f8648f47e180891ede0fcc11782671f4a3ecc0e780570b72461c0418453246a481420987790f5a1ccc8e0820b06960b148d8909ca40b12dc7d28057020e48140ad52359f8648ec7e851878b72015c0e7800f002200bc75780ed1df606bc0748155222e0b041a591870ef1022692192350111490e02a83f3045e099c7d285b9069a470439a87710ef6104c25d8fd108a6475e92180828ad715947148fd323ae15aa920c1d32115475e2df844b084e49048aa84db1fa23f6c9248fc304de45848eb52498b7e112c213924109b63f6c8aa86a71fa14906920924784de478a920cf6f1f86446c7e18f6f0896431c9209245810e490e01881631e7149067b78fc31fb60d4413383811299486e02b921aa47f00c491dc1711e71469e02b91a70f8948d6229911b82d63f422b5cfcb07e615947148fd3246a09bc91d8f6f237a3e9402b85b90dea114c7e88081002200bc2b58eaf08261ddc3e486f72236454c0d181af1df63ecc04782c501a9446e1b9911aa47709bc37a84531fa2457e0b2923a8db71b6c3bb46f584de022a2b5c4b7097215ac0ad46db8f921bdc06a46d58b72015c0e783f3011e0b148af86db0db21b543b887ad0fa21dec39986f50826083c0a280d4a46b3f2c7e19235247b022c2298fd102e248ee79c92398062020291acfc3045e099c7d2923508a63f442dc805707e60e4427991c1240e104a91acfc301060e441cb8031246a253291bc0d722ae1dda8c3d187041d48d649f923386160d02918d13d07d20f04174522f805e0202916c20b05fe43de87b872ca45716e402b90eea45300bc04151e18b82099c8d1c45123c115967e991a30ac9489e1a6820ca3ff00ec8ff52259f4a43bc8e052238742070a910c4d5243f0dcc0ac521d867a0eaa90dd19d240e1f160e787c4a433059c0b98f6f22aa3f4290bc19d0189483e25b868ca34701d48d1920f1d5d48560ce81c2a347468c7e585950076484e2218406a2ab16fc8aa52118aba14128aac44722a9483e07b8fb2a41b03c47d9520b8c3219328fdc57b0041468e8fd91a2a4130fcc1ab91692382481e8c38778a40b0d2c8d391c0a3f73ecc07880f71df63abc2e081d31a0e34148fd8fc304ca08a411583e905b6480e1b183cca403164401d844323ff11ec20251f988f211cc29951db8b2a476a8d1cfa523f23f447d980f101ee3bec8d18eaea3fb155429951f9a3f23eca8fdc16702da3dbc8cf8f38a34716e402481cf23460b0410591a7a34e1cd28d1d12f035e468a8fcc0f723ef3abc2ca844d23eb00ec20345038ab6140a863c5bd088e431a8f9d1c51f8547c62d89114a2df00dc078916f1df547be0ce8037018943be8778734a39b01241a7820d0e5a1f3c37191cd00f547b6025919ca3d719641e646738ac244722d7c07b02e605a40b7802322d63f0c7b78f39033a0cf433945659fa616bc2b251e98d2a3f628f3c1611edd47960e9822aa3c716fc22191e18b2a179a865c03f226516be2d78fc321963e948efc23b1f65477619e8674a3af1a647ec51d38d2a3f6a865c5c121963dbc8e991d582d23f428e9c1611e7246a62ca91c28b5f09447d945659fa616bc8d491d51fa2159488dc69f1fb51f162db911a8acb16fc2c891d71f4a01248e986eb0dd21dc43d687c50e66110c2f186451fae3ecc2d98565058e18ca8edc4430bc5475e2df81d323ae3f0c13291d986e208aa8ebd1cb23ab16fc223842709a23f6c2c885e30c8a473e3668fd6a39b46dc8e551a58b7244722d7cfd31faa46a42d78fd1234a3e9402491d30dd21eb439991cf069601240e785bf23aa3f6c2db820b239a3f5c1638fb2a3ab1a2c32a86ab1fb1474e03d8023088647462ca8406a39f01240e786e90f5a1ccc10682070b663f5c8e6c4871df60b147d951a59faa16bc7e885bf239a46947e151cd9faa16bc8e5c1731fa14726380871aa38f0a341e645af8b7e111c21384d309a2)) (q (ReplayFast.packedGroup 6 0xdbc85b44918976104a116ce2923420222098c1cf22fd02260988fd11c52341c682822d0852124426584d3098a3dbc0b080891e71124611684290a023f42116c1311fa238a42488f39045a134c8f3422d9c523f44116813109223ce40b68fc302c23dbc26680690b920dcc1d3815b215204341a346e9897e14543ce87cd0f4d12460988fd11fa63f4423a8fc3026238a42488f6f00d2041c0ad837309991246002804709223e9437485790ade17248ee916f1fb51ba6002825522aa1ba403d80f123aa3bea374c0050b5a1ba43d6873323aa46fa8aad16b233211048aa508b86de422a8ecc5ad235d475603286ea826304c47e851bfa35e3bea84fc0f700f504c623a8fc302623e947e580051c52427c7b791bf230946062d59180a37f012c00285ab04aa48840d78efb01e247ca84fc4751f8604c47d28fcb1c52012c002843504aa48247ed81611e72464c7eac6550b3e4772098cfcb1c52012c00284350b560fcc116825503a611d47e191bf096e104c3bc87750f5a1f3c3a986e302623dbc033836f213e089479c82c11faa0bfa098c0051f9616ac1f98e29086a012c8df84b708261dd43e786e308ea3f0c0e9822d04aa058479c8fd5007e01ec8b59199033a04c419e8fd90d2e3f6c8e2c5cb23b146fe23a84911f8511d635b8004845b00142e8827508ea3dbc033822d236f173426986eb8882109a116c0050ba209ec23a8f6f04ea019c0e98e2904aa341c6828fcb07e616ac21a804b045a12dc20987750f9e1b8c84f8f39020e00fc7ea80cd004201ec8b5819f012e133a116c04b000a10d41b7806703a6341c682815b02b2041c0868f39213e1bac0d887710ef647c47eb85c7045a0b741e6519185660f3284fc04b000a10d41b7806704aa341c682802700f603c477d81af215a427c86282e1079946368c88fda88eb00142e8827b04ea11d424884d1230945be34b8fd8a2ab109c7e9c4d1099b3f4c7ed44759c52058479c8047026600142e8827b04ea09547e583f30b5610d423a803f092212dc27d84130eea1f3c37184cd1faa01ec8b5819d026204a41d0810b038e155c2734fd5807e074c6838d0501e203dc77d8eaf00c6024c8b7802108f211cc08591fc899b00fc0028255099a131c7ea807b22d6067409883a103953f566838d0501ee3abc8fc916e892300148c280050b960dc48c64475800a3f2c21a85ab07e6095428084b708261de43d687bb08ea124401184070b0a1752248c0051f9616ac1f98435096e104c3ba87cf0dc6074c12a807b0a0a03c407b854f1df63abc2738063012600dc252802088eb14049088d071a0a1334263853308ea45ac23990d088eb00142d583f3086a095428084b708261dd43e786e30ef21eb43dd807b01ee3abc8b7847509211ef637587bd0ba93f4e34e80048def1ef437544919faa161c2ea4089a1a2141429e8490800b46dc0028e290112491c7e94005a37e477c7e98089000a10a437b8f6f00d245547e8859523891bde37b91bf06ae3f6c8ea86f70696446c04446f79fa63ecc2ca86f6a39f01a48aa46f7800a10a437b8fd1238b47148c4c16f1e71121624285328def1bdc7ed8089236e473c0348f6f02c23ce48c491e8a39f1bdc7ed800508523f4c04485bf1a0e34142138555098a4844299847f239d1bde00284291fa602242df92051ede47548df8049039e02247e990c70dee01948ed8206a40b01a426d84268def1cc43e486f7237e01247e98089218e01a40328f6f1df603c416280d7011e058475791991e7146fe7d280891fa646dc13291e2a36f46fc8db8f39006202240028429237e47de02f8082a36f46dc7e881711f8546de7e98089237e017c8aa91b6a3b70b1477d51bf9f86022471491bf1c523f0c7e992190111471601f8406a37f01a48e2408981120034002842923a23f4a248c4570a6512362468523092102267e5800508523f4c04491bf1fa210cc714826f23af00d404346f38f9e1bca3e1c7c90f8546fe7e9914d1c523f4c00291a91e72475c2e08fa51f6608ec0b08f6f0b4a012c0e785bb1fae0b1c10587310f921bdc2ca8429080e00ec75780f7237e068c0d78efb011e03528dfc00508523ecc7148fd30b2a475c2e08fa50b763f5c8d48f39047605847b784070022169402581cf058e082c39a87710ef646fa8ebcfd3000a38a42ca8fb30852475c07b91f51d5d475e7d98e2923b63f4c00284290b2a179c1328fa50b7208bc025840723ae3bec8f9c2c523a5475e0088fa50b720fcc0d7915302ae0d2c25b91d72381478687b82fca3b73f4c8d491e71e71475e39a87710ef610528e9c1cf245902260448fcaa387023406b472d835e055a044c0890e5a38a40028429237146fe1f98157096e10528dcc035010546de7e180050852475c7b7472d9f4a3f0c7d9823900ae00142148fd300da09c42ca85e70b7616f47eb8fdb058e1f1439687cf0e9a101c01d82ff01ee3aba044d1b701123f428dbc0051fa610cc8f08e2881133f0c7e991b901123f6c8db85930d363f628dccf6f1fa63f0c0028429237e38a41339244a36f3f4c2e08fc3000a10a42f382671c5205b48e18f388ecf1f5c3b383b68113001421484d50a0100167e98089000a019477d805f1c5201a47b7806b1f4a010c8ea8fb3039e08ec07882c523721ba43d68733235e081c2db834b1fb6446e268868c865f) (ReplayFast.packedGroup 6 0x43a68748fc71f4208f47d752358b3646fa916c05f20c94866913921908563ed411c8fa6a44f3f042158fc49ee33dc42158f6c88b3116404f4d039a02340c29952259ee610b47b652199f463f0411c8fb0a42300d486f520d81ea03bc75552099dfe1a8c783520588ba123a8ffd1ff1df23bcc8e2d1c51f6547fe24d878b0f62438c8ff8fcf1f663ea28ffd1f91f4611d411651f9809e0b142d6820aa3e31e3424d51ed8b8a109a8f4ceff085a3be28efcfb1085a3eda8ecc5ab222a471687e849aa3833bf421b8efea2b3013c162820b22b203628decfb3240e3f628d7c2ff21ee081a8c2c2c5011e16e4883516d80a2445a875d0eb1f6545a62cd8404a2b71484294848aa28319142f1512584e6422c85151179f6616e416290eaa20f035c8ac820aa147428c7e6842d1fb944067d985b9058a08e4875c77b23b6082a874d0e91f6e08e47d450e98482094c7cf50c98b8e08a2831c51720c543162a88678a1770d2c0ac50ad8f8618ca851c43708563f3a845c5cd084d41962df8426a0c7146c2454efb8b6e43aa36ac0ed0da93416027915a8faf0f4c83247d3806e45b23e8c5ad1a091f3e2e1908a8f9b16c477d47c9802244923e3c06121591ece03090ba8f5f1b0c83147ad808a47623d5c049235d1ea602b92088f4f0fcc8b4456580ae15923d2c1cd21911dce2ca90e8832f06040cb41a5830606920d5c183035507860e681e083cb07340f24199830206620cdc1810335064e0c08192832b06040ca41ad830606b20d4c1830351069e0c181a6841f073c1074207839e081a209c3f30825082e0e7820a8413073c104441587e61052391c7730e451c5e3b987168e171dcc38547098f5e1c2236cc7ad0db11de63d687788df31eb437c40918f8e02423c4c7c70f111e063e387808e731f1c39c46ff8f8e1bfa3acc7cd0eb11cde3e687368ed71f4c3b546d18fa61b423c2c7d30f091db63eb876c8ebf1f5c3af478d8f921e32377c7d10ddd002e3e7800a8adb1ecc2b645158f5614523d1c7a70a291dbe3d485148edb1e8c28a476b8f4a14521dbc76f076d1da63b583b68ddb1db41db46d18ed20eda048c6ed0121002e368800a8db31b64005509580a247c27edc05b245d3f6602b91c09fa310cc8f64fcb83a245027e1c1d3220d078e2c681e29f67015c88b46c98d7e1b227d2c0632189044e0c681128cc31b04330428f83aa0a3a114c1d30451089e0e9822683fb07440fe41fb83a207ea0fbc1d103ed07e60e881f8844b074c11245fb8d8617ea363c6bf0d8d1b1635f86c4862f075c18b41f583a207d20dcc18b03711b2e35f86ca9e73019c8514eaf8b9248123cec06723791c3e0359094899b150c387447580a2015c779408987820eec1be4005800a3abc7e5847500ae3e94044879d00b613348519184899b3abc7e5847500ae3e943ce808904c613347e14eaf8112001479c8eaf1fa13dbe2b186329e731e7400286bb0d461abc7e18fdb1fb2136c2e4837321511e760448f6f0f3a01747d98fc302c63ce42b58fb31f863dbc0b58fd10112112488080551f95457e31e864a9f673ecc7e8910101123ecc7e8879d04c63dbc02a8fcb0892022a7d9c0890f3a098c02e915f1edd1e767b78fa50f3a02240298fb2a35700d42228086a327023c06b518d8c7a193a8b6c19d024e006c061510181123ece23a80051d5f1cd48c24d05847a440239ac44909a20e0a23ac089000a3f2c23a873508623f448b98fd90d621a5c8c68fc28e6b00148ef8fb3000a1cd48c247718bde188a39ad1c50e6a3f0c23a80051f9616ac04491dd09aa0dcc7d2823d22023aba39ac475000a3f2c2d5839907224894266c0050d7634147e84475800a02247b784751e72059426645af8346072223acfb301123f2c0028475086213368c98fd088eb3dbc7e5800508ea3e9411e92091fb613342c28589238a3f647e8865522da19d2266cfcb000a08f42d583f30b5e1dc439a91c1027e46aa23ac4751f8602248ee84cca3cf166c8ff507187d241c238ac715076e1ebc3b7422b84c601740e991070b8e0b74171822aa3bf1ad47e851dd80ba098c7eb51db8ee21cd2682c6a51fb6172c26a8d049fa709047e951d588b211f2115d20304554716044858521e1464e8b99192a37f115c23e5101839e0b1c88050ffa1fe17528d5c0070825459601a844f22c946862f79060a1df16ac87750a383a60de48514007800e17528c7c52909cd462e2aa84e0a313074c1b885cb044d45fe22b84889faf074c8e24eaf9d5e3f5a3c8c7d30f211e763ce8fd089230fcc248516f8b960dc48545155a1b614cc85bc10f0951422e8c18688841b073c1064fd3839e16b4913408981123eca208c3f3069610448e04efb839e47c416891aa9d5f463c0024e298b5645ea208c7350ee21042683c0eb00f534161bc8d0488231dec2084d05800a1ac48c545af8ef60014116c5ab222902267148089045a12dc2d78fcb000a05a47b784db1a091e7635a80048eeb158c2ea45af800a10f412a83f30b56012c20987750f9e05cc0b4816f0dc63f0c7b78f39020e1abc7ec833d0b5e03dc7578037033a049a116c0051c5202243ce822d02d23dbc034816f1e7242dc1b98d058d463f6a55fc1d321152af606f80208f3b0014714808909d2174422a822d0f3a09d40028255087a2afc2768abc8f3b46240b48f6f00ce))) (q (q (ReplayFast.packedGroup 6 0xe0c77e816b1ded0e0e22783829d67083c06c83831d663ce4783844f1dfa3ad43ce86a71ded3ad610780d91d660e0c2278efd1e724822759c20f01b2099c1318eff0d6e3bda758c4450705083e1078451070511d6028840f0eee456c8ab91c32479083e06c805d070610a40028475081601447e6826323ba48bc1078fe11d6616d4077808f222a1ddc8ab80d705823f0c246420f9f9a036402e8263245e477400291df08ea0e0c7e680d9089e014421485ab222a1ddc8ab805d04c648bc8ee820f1d62023c7ee80d71fbe0b047e14eb19d621a8c75a4fdf9fca1a8c7ef4fcd8706113c7e6516d856642ee2f98094a153117c311420f841e3ed27eec051212a0b2491b4fcd9f9a475c7ee4fcd8d6a45b27e2c40b09193dc62e5822888eb0e0c23a84e9238111d606c847504c60174782c03501010a3614685829df31484294848e88eb0e0c8eb8fc508e93bce3e691149cff149c298848a8d1f15640dc4095812a0a3a23ac4751f9e114c7e644758892112c7ee420f8d761a8c7d791dd1f7d03661c180d91ee203643478ef5000a42ec07d8e7f1fb63ba47798383088a3be42dc8475085212ec209877b23b61ad477f85651dee471417c820f06960d5c78385bd21521aac78251c5841a0d2c09c83a9143e06fc56945658472159285dc0d91de600141c184451df210a48e240d98706483400280d91f3e10a42288fa901ea42b602891d881b30e0c2288383085248340028fb30ef6476c3bb91570b72014420590ad01ea0b1406c820f217604e492750ad870647fc85650bba1760362906c383088a11447e786b52381481e2d6823d214547fe35a8fb6a177068c85d820ea3e716ec2c886450bc947a60e190c30341477e077869d1d69475e35a86b91f8d470622784451f9945b67ee8fc58d6e3f1288bc53d0abd440606c8139041d3f4e23c84089f83016c0404f6ba0c6472a3e1c36502b51ace0298fd28d1f0e0c214822f1ed6114c22585db04de1a3c7d086b91f4d1a3e7e08ef71dfa3be435986a71e0a3c1c32a87c30d1d3f060278fc11f9a445c7da4fc1a20245b435c8fc0a2031ae47d74f6b870608bc2148f6b1dfe3ea47db916d088a3f3a7b6d0c30abe07227b5c383220200141c18f6d085201342228f6b1f3e3e8c07a91d89ed70e0c11784290d6a42b48fc87330ef23ecc7b54f6d87063db4880c6b51ee3113c77e4f6d800a0e0c222822f0852493c7b68f9f01ea47fa7b6c0050d6a16b41178f6d069605640d18f71215b113c7da4f6d885246f47b5c44f1f993c0e0ce812a800f001c88a47758f6a13f68718fb28707001427e838300ba1dd48eb805d21163be4117826704c63bfc77b8ef50b563c0c3dc878d245239fc07d80350806117c24e4f038baa162435d8f0522e63bf23bac38300ba1dd413385c1045217a42f385911e0318f432647758eea022a3e6d0fd09311dd6002921109fa0e0c3e682630eea3ebc0b58fb71f5e3ed48b986b11f791f367b9805d21163db42d58051222a1ddc3c68f6901ea126a281c3e307e10e0e2818383245a3be477992111dd213f4045822f04de1f32281c38309fa4844002808b045e09bc2818f6b1e023e7c3bac0f50ee93c060289117249a3eba281c26f245a44021c1c50324223bcc27e8eff1dea0e0c0024563841a481c20943839dd20e0c77c823d0b5a158c7d980fb21c639fc3da85d50b0e479c780438380be0e0a770c13f0825158e3ba8ee8870708f42d68053070647b47838f03229e0b1c3e887310ac642b23e6d24d1ded140e045850309fa4844002924f009a08bc77080f51f6e3ec47cf85ab0f9a46f47d987a91f760d2c8718fbf0f6a170c8548fbd1eeb16242ea4ee18eea493a3e1c34b2379140e02f91d700be109c2d291ed09fa4844002822f0a06017c041802f241a1dd64b3813f0276253447c86f58ab20fac0dc4633858a082a281cf731ece3dd402782d104161cc43d887c30f6a1dd431944fd8116484427e8ee9000a1bd428191a91dc209bc0b18ef68a0747a477f838322e63c1c34b8f0489fb140c02e908b0dea00d427e91c10805140e281808aa35f00d48acc59508093cce31e848c8a07477c28186f524220014117826f24323ccc8ac80f51f5e45cc3568fbc9e6709bc7d091a902c63cca8acc0052422140c11791df04de486402691591f823ebc2dc91f2a2b3140c11791df0dea00149089219009a0d348d785b90aca1ccc3bc8415244a04ec8ac5225a352058c79a51af9f620b148d752199eda3d9c7b480510b7203d48f951df8116140c002921924224894117804d23be0b1491380f523a5489e2d685b91f9d48667d1842d1f5147062ad8678a20f0c2c1a145038dea017c8f684270ade140a851c2c5220d140e01a840508ae140c2474f7181ea456237ac0051ee21bd48e08efd245a10ac77c4f71806a0174845808704ce428a37ac0051ee2449437a90a2a3ef16f42f35125806a47da7b8c0052422449492480f524323dc40269227246210ac7d385b90aca4564399877902761052918c16b1f99449601a805f20ca449404351019f823db47d1834d1f6203d4162894d246224d27b5c0511ed63d9c8808f68a49f3d9c0278f6d1ee63da411e9116a49b0d348de524b812e0312924cfb508563ec2923c267248b017404252438b7a46c291fc1d3004148f60e985c723ca008491dc3110225) (ReplayFast.packedGroup 6 0x48c4816927124e61ec487186f324da3ffc2e0826501ae02340478edf212a40fc035924104520da41778285249e067401b80cb08be412c92c927780f6126493ac78d0dcd493e7939231205a013473d905d203249cc3d8926d1ffe1e749275273a46240b4938804d1cf6406407880451dfe1b8c03d804d1cf6437c81f92451ec646a482a8439209549c60268e7b004600a40138fe31ec649be135859724d70ce40fd5231809a39ec93580271ec646a49185095a1be4252936c5b30f55499e18e9266a4d7406482e8eff0592013473d80f1008a4834373875105fd48360268e7b00f649ac81f904b087241548d491cf241949ae0268e7b08664972928c5b3004a03ac928526982da40b2933c58f03c949962d89263804a03e488e526186160dfa92fc4fd0dc549760b6905523523d8a92dc1af1f3149660268e7b085e478c81f52578b7e110c8b05255a48a3d8a929c5b3009203cc928c2d100f64846885820a9dff3bfc9089059009a39ec80c823b04a2091c7ff902d1fc61e7401e924f9a0a3e62924c5bf248f111c2f35245809a39ec0b0816f1f32473c82a523d809a39ec3ce91cf246f40b4918c17320a9489e0b08f98a44b3f0c81f50c9845e013473d8dd71baa165c0fd92191f3243240339208a433013473d816702c240b419c8f62a423013473d8255203147162218404a38317341144eff809a39ec77f8fe3048e406286fc04d1cf63f0e217904a9dff013473d8fc3205a3bfc864cfff047640627e1c04d1cf6094480c4eff845e013473d901904aa41642cb879d03f63e6419c8d0582c23d8a026c04d1f863bfc682822f2032114c82c823d1ffe01749174fc39f8634160268eff1a0a40fc02f84492451341677f802f009a43248168d050b5616e482c8fff08a609bc9224d05809a43248168d05229a4162682d0191a0a437c02e80591ffe3c9c8fc87b10f6a470286fceff005e020c227804c9dff437c11790c9205a098c7ff90191dfe3e64029826f20b216b41348fe31dbe00ac14c87a50e4a1ec43198f2704160b1c82e90ab0f6e3414243903f2383412c8c2c42d0ba9437e8258edf009a437c8c28035089e021a8c2d01901f6010c02f805d00b240fc7ff91851e4d437e80c804d006a113c043805d1ffe08c411e8fe320b2165c2f485e70b76193277fcedf009a4594864902d203208bc134826f04c63f8c82c8fff0b160a642d691010e4a1ca485587b10ea21edc8fc8f27209603ec2ea82fd085a3bfa864c04d2192114c8e290df24223e6286fc1332032412c86f8edf01f643241c3826d04ce3f8c15f8fff07020a641a68920a1bf01348648453005e437c7cc91a9238148368e08f98a38b01348a590c8a383058c7b1510180560a648704fe180a60d341064d05809a16248b9905e8f471e4c3d149678b4207ea23ac59703f1013601a9055009a11d481f8d0512ce416402d8efd88a2020a4b3cfe3006a3bf42c584310b56259c7e082631ffe3f363ba85d49a0b013482a80331a0a416435d902d04d23f02682c033009a09b47e04967a03208bc4b38fe300663f024b3c2490462091482c8fff0f3a40b223ac035009a111486f4135845e0202042c19d03890136026903f00be04d476f802f088a020a026cf9912ce3c9c09a8edf005e415420584e308ea01347ff805d248e021482c82631df9013602690190b7234143bd91db0c663f0e117808a9a0b470482544759f3212ec793804d203210a423a90590b56104c3bd91db1a0a3ffc11e86329a0b412c23a8f9909763c9c80c80f51302192c31e8fc31f9911d62148f990976102c793804d2032412c07a840f0eee1dec246915723b616ec6828fff04ce0174205848d045248e416084749a0b013480c82c50b7244024b3c1351dbe00bc02c80811f3241548e289671ffe098c1338fe092cf10a468289671fc608bc2dc8fcd09fa09bc3da905923af162c2ea51c5826a3b7c02c9228a38312ec21584129dff0b1c77f903e92cf09a47e641359f32415409a8f2712ce01648eb496792ce3416222903e92cf41547cc89671a0a102c25d84e3122a114482c901904a6092481691c11fc5341680c80fb2095259e82a822f08523e6480c920d1ffe05ac816826904de3f8c82c802b0532162c2d687a50db742ac3db85d4826b3e6482a9019011e03b44b38429026a068c8e286db247208bc6828fff241b098c7e64d05a03234142dc85ad207e112c82c46db809a406402f805d207e3ffc25d85b9058a1b6c20951c5a38a3e62904c5c10b2e1b568f2822903f641c40fc413592ce10a480c80ed1f324154222903f09c612ec0b588ff205a059409a8f6324121b547ff805d04c648e2904c03100563f8c134833923bf168c0fd51d9826a002a4b3d01901da033c7cc905523be47647cc84f912ce04ec47c51dfa0aa477c90484f312cd482634783e709e225728efcf9920aa4766271805f23af020c01891c582ca3d8a8e1c5a303f1470686986af20bd07d601981f4a1931adc82c4fe58d52417a7f0cefd20b13f7e35a90589f9b05ac8164f3980660202783c05901053bfe243905c9dfb1aec8164ee98b5a090c1054eb58b72015c16390ea9d670b942e390a09d630b948644c898422039c0ac449187d60dfa1c1c4a70cba044a115c3190255083e02a849081b3083c06c8eb1070612346448c8704550e0e1078eb31dd2)) (q (ReplayFast.packedGroup 6 0x484c81f40b1a0ba4164319803f24ba41b482f858905fe3ffc0268e7b04863c9c075808f004a011420384030b46117c7f180b10dca000a058c04d1cf6009437790ab016207940c8822aa4bb0bfc7ff804d1cf6417482c82431e4e10a468386e321c64a0482a844124b94a067ef905d9e4e013473d80eb004a18cc01f82ff1ffe46a482a9281207e16e4219911d046a4172940c6330b2a00fc9094633809a39ec7b1863324d1491601c81f88f570c6c0f046339ec618cc82c87ab20313f0e2d192808f570bfc7ff804d1cf6090c0138f27008a03c48fc873322ce000e001807a8c67013473d802705fe3ffc79380450f563f8c11a9245207e16e480c80f10c661ccc8b38fc300f549767d9903e8f5740641358597000216ec0268e7b004e0bfc7ff8f27008a08ec0789245207e16e43d585e724b71ccc214916700f50bfe0268e7b05fe416492e902d0f3a3e6468282ff20b24974816879d24b54a1e01e926ea4b73e640268e7b2352496a92ec04d1cf60bfc82c817324b94a0e1e692598cb20c5a36ac5a300821b527e2c06706de47923a9c03d0b420cfc0fd42ff8ea640fc7e282ff009a39ec793901901e21ad482a90c9888225aa779c03b08051d4e0268e7b2032095479380f11de50bfe793901905fe43243a94ef3809a39ec02292791fc616ac21a91f108be3bcc825520d8b1644028f8c5a300821022864c5d10ca11d4e117804d1cf603c402290590bc209841328fe3205a00a490686e50dce42ac3a892670602417c14c8edf0ae300ec83642ff9e4e406400085c70ae24164825928705fe40b40268e7b01e20114006806b207e1d4c123905da1923f8a3a9c04d1cf610bc938807b23e21b9a17fc04d1cf603c4022905d009a39ec12880010b8e375c6ea822905820bfc3a99167241a008c01492588ae300042e3857125064a1e31e8228a507013473d905d80ce41722b8c04d1cf6095407880010b8e01146eb8dd5205a15c4113924123ca0b8c16e903f002e003493c8fe3079a0cb418b857303f515c6816804d1cf6095407880010c7a15c293cc5ab086a49e22b8c36306d200042e3804d1cf601141148015001a01ac81f84350b5615c47f192798052162c3de45719bae37542b8928324f23b7a941c5ab009a39ec21a8025223915c60fc857124ff0a3c1e652638bee0a3a92dc16920a941760b38f98811b15f42b886748003023482c905d1dfe496c0008fe30b16169c2ea927f1f32013473d87bb22ce4a0a36dc58b0b4e1b6c8804d07804a01146834001a512415494391670f76496c0008edf20ba023482c85a71dfe013473d85d50b0a412c0209263250a40fa944d2870dc61ec482e8eff009a39ec9448fff009204c480c5289a50e459c3dd925b20ba023482c85a71dfe17542c285890d76010482f902d067609740fd5287a4fe3e640268e7b25074a0c0218049008a012c7ff8f27207e46dc82a81af009a39ec0b781731ec640b41b7909ca507496c0268e7b00023b7c0128eff250549fe92d804d1cf6000476f80251dfe011c93f928380f603dc80c527fa4fe3f8c0268e7b008e496c0008edf20ba023482c85a71dfe412c931927b207e16140209283205a1aec82a92858882101a941d27f1fc6023482c80011dbe412c020804d1cf6417477f925b008e49ec2c4905f0b0a1b8c3d8833b03f6097480c81311ffd4a060208406a4ff023482c905d1dfe496c2c5804d1cf6000476f8047209649ee01285a701f21ef63de807aa4b7023482c8fc5809a000c73d44cb899613142994001811a41640268e7b0002000e21d904a8003023482c80031fc6162c82e85a71dfe3f143de80009f8b013473d8043008e0124022806f1f323ffc7938fc5207e023477f81af225e192c48c896b082e3222000c001247b3bfc0268e7b00f648de91e90189fa703cc825419f809a39ec0b0925a80073f1481f80031ec64064046904b009a39ec07e864b12d605bc22090548007013473d80391f8a40fc0e880031e4e01940498021020e3e6402380011dfe3f4c03d86e70f1a042c7e2903f1bae3754242904b033e126422f91209fa749ec82540038072000480c804d1cf6011482e808d20b2169c77f82c901e201ec37391670ea21eec17e85d5052216247e5833f20bd00067e2903f009a39ec6eb8dd50002008c0018029004e3f8c7b1904b24f63f4c793905d011a41642d38eff009a39ec80c864b214624644b58fff0882097491b527d82e640b27e9c5a30126019485a810b1fa6121293dc04d24aa39ea93cc2af079949ce0ce8107242f0ce40934fc580763f14049804d1cf6012c82e808d20b2169c93980271ec6485c22f904b203203f47795273a096013473d905d011a41642d38eff223a495607e9018800f169c003408d809a39ec80c808d247b03f4825408d809a39ec91e903f1f86417491e903f20323bfc0468eb51ffd023682e923d207e16c40268e7b011a3bfc6eb8dd500c649547f18029223949560209208a49f00fc836476f8f121dba91ec04d1cf6493c02380491f3248f47ff524fa4aa412c0268e7b24da493c01180291fc6165c909526d809a39ec21c91a920a9493e8258eff009a39ec03d86e70f1a00fc9278498a4b33f8c904c2612411493e22f92318b2a4712242c481090904c62d98130a12b067489f408da0323bfc82e804d1cf63c9c02282c901e2) (q (ReplayFast.packedGroup 6 0x11f4960822f258a4b1e62c8231047a315c23a8c70a58b06340c7829d2576118c85a8d2504620012960c487031a063c960829d2576118c85a8d251b02008400285b900ae15d40f184050e4a44d62149134a58306340c7818b2586315c14d8021258221a2961c18d031e42d2960c63d01d14afe885807aa57b074401052bb831a063c4318020a5734ae4118824718414ae667a823b18394ade95b8249047a33d295bcd0b046234b295ac3c7057606340c7802118ea0744687829903122024959886301561f8a959c5310a3e11f2958c5310a3e4abc23e8404a55f11142218274a55b06340c7923ea55716ac88e52a9831a063c4298020a54f0a6c62b41a78276069a36ac5cd00d61b520fbc33b03ed4a9605781988c0f181c30885829e67105c0738f32a54705240a78020a543086413a4511867e144294fc28b05dd4a7630786050b054a6e335866d0b054a6617d807502054a5e2bc856f0ce94a5692781a08763167c9278407055b02f40d042a7855a0ec4153518f8aaa463c249529387a602a40cc529184220bb2947c4cb09154a362a3908ca2bb45741a045118b4207f2178c511095d0bb617883bb05d94a2e17a827f05514a262fe908ca50319f4912527d8cd22f9a939c5cb044d49c62528112a4df018c1125269a4821232933c3cf03b60e54195525d88ba027a92ac59d03f102c6363908d0b3202c431351838af2460a926c65b095141a62658500835b1b3c83481aca47b16740fb52378ec61da2916c20105a51d0e1da832483371d0c833819aa45707dc2d0859d0d95486639e87572431489e1da829306491096212848ca44b128427584c2a4330aa41da8326a4271b642b6517b8c2643ee30485828a47148c23e50df8b36101a835c53f0d8d417e1ae905d8ec61c7282cc53f1fa541562e38226a097018c177503f846a3fb2816c7170f2d406615b8fff8b3a07ea7f2c1e906853f8e210858286d715cc1b54fdf85860d6a7e9c61721193e662e186889ec7046c0cb4f2787820ae277fc3050ecd3b7e090819a9d6316840fb4e7b8e021c12207c59b056e0a24311436b8afa188a167c21105d1067e2cb81f6809b1bfc38f4003889648b2000c40f06d6013473d8001004600a47f18597080d00060cf80010006121c81f804d1cf6412c21782cf1dfe3c9a0cfc0010006103c243903f009a39ec825842f059e0dac0cf8eff0dca1b8c85590e31f6644547ff856104c2099480c8fe3205a4404014926703ca3b7c82f831b1ec600dc836440f859e0dac0cf8eff0006013473d84290886113481f90551d621b9437190ab21c63ecc88a840f1ffe158425d81d300c609841328f9920323f8c81691010052079476f831b012600ec8358f629d63412c21482cf1dfe013473d8eb11e4f495403d4eb186d6113482a804d1cf649c493e4dd780c2374e08390b49a0b16e41054727a22219d2376d10101ee1c9a167c001000601341678e7a86d7000c000804d1cf60dac167c04b059d0dae0018001059e013473d86ed0046009c7b180251dbe0dac7f185a31a0a0ce482e4d0586d63f8c2d19059205a1ac490947cd9fbe07f2376c04d1cf6416421a85ab22f648f2319c0631d6517de2c580290dca1b8c85587b10f4a079477483cf04fe0bfa1b5c04d1cf641641b5903f086a16ac0148eff246e44722b1c02901ee1c9c906436b8006121c00042ff8b5a012477482ff0419067e0018001090e067a17fc30507ae0b5c3a486ec85cf16b48eb419f809a39ec91b903f033e3f8c000800304563ffc2dc82e7009a39ec01480491dfe43ea173c0030002121c86f903e833f000c000804d1cf6067c2439224833f0004001819f059f121c81f419f859e000c6eb8dd5033e41642cb856305ce0bfc7cc85f7065a01040fc911f079a06dc1b581548bef067c82c8597008207ea17fc04d1cf60bfc68242e78ac6013473d82ff1ec6067c82c8597000216ec00182cf03a2375c6ea801103f60cb419d92270036043c33085830bee0f3417381b701d1158e0268e7b05fe49a47b14411835e057a17fc19f20b20004167800304563ffc01e926f05fe041c2dc804d1cf6012477f8003035e1cb484e84b70696158a0cfc001000608ac7ff85b9009a39ec0248eff033e48647cc84111fb2082c1a582c10f8d10460008003045648ac7ff419f80061f343198f63033e3e64000800304563ffc2dc804d1cf6012477f85a303f610448a947cd809a1f3473d42cf809a39ec00180611f320b3c82c87cd82c23d8c319c7531fc90bfe000800304563ffc7cc8eff249a40b2167c00300c23e640068597243207ea115c0631d6102c62be8674800718cc17f8fff009a39ec79380451ba600fc058925d045641548d490590f9a3f8c01482cf000601347e98e7a859f162c01485ad008a1b9437190ab0f621e940f287ad1dd2083418283cf05960b3c936c7670e760aa23e6c2ff1ffe18cc01f925d045641540268e7b1e4e168c8f89285080e117c81f842920963ecc07987cca4bb18cc17f8fff009a39ec11a823f04863f8c816926f20b108ae3198f27009a39ec92e9059209603cc936822aa4bb013473d8f27087a3f4c115c22b01623b7c319803f009a39ec793804500f605a40b980291f3240b49398fe2a427417c19f905d83fa10247efc0c1025508ae7ef86e321c618cc01f82ff1ffe1654825926d1f66) (ReplayFast.packedGroup 6 0x8cc7ec472b98be074467c802b03a634641e382b7031208d40248845100e1cac054842900f61b8c87184431f6635126e7c18d031e47ea58bc5310a4e16ec584c5bf09110ff62bb862a8543008c004859118be0f0c0208035007e33e46128cb305420ff42268b171a9203e45848d190bc6179c1328d410682373c31686152199373e3568d5c9b9716448a04b09961235142dc842f22392c5e6598c25031616942e085bf1a323514024816119b22c5c25b915306963f64655c7330ef2105258bc18d0316055a395cd4d0a4e147c2af8d4908722b02150c22f049608d46a08d190f3a170466c807102ca3532038c44d0bcd00266e58071008200d467c8c2507fa0024117824f046a354468c8595089a17042f340099b9601c46aa8c5f07fa010467c82a1006a309401181e30e521cac3789167162e35446a4846301f210ec059800900f52c5e22685310a3e11f48664b09a39e2a360b08cd887fb00fc6598035184a05bc6a640719b9601c41fe49b7924a26d40558b088f4b149c245458f84aa4aaa1fecc750046010401a803f254e343c61e8cc7048e03dc1fe858f02de36cc0b08ceb136e36f43d287250f6206340c5816d22a6055c6b9834b09a60dbc6c58fd91a6126de011816119d6473c6c5804b00f610bc6d1458f848e1b9485590e103c216142c783191b9e1004364862c87fb00d461e80f70082343c123803f198e008c1fe89b70dca1b8c85590e321c20784906858f063236f46e78443089a362c6d98fd10cea19546ea49b7885201ec0b7804b1b6611046c548df83122c4408e89b68c07023c07680b280e30f1c15d8dcb00e248fc14e85310a3e00d423e8c3108c603ec49341178b26178a038c18d031e42d40388c6b01fa372c01192a718ae163412381170bdb2a343944117a54e438462b40718bda03dc14e80711b960f1c15d85310a3e11f430188df08c6367c6c0804104aa00140e6920d0e4a121c64b8045022d237e298851f08fa03dc14e83c70576249a42bc11d1975180e298851f08fa17b414e8dcb078e0aec30187bf8ca22c5a301c04b01ee118c6cf804104aa49e400245ed9b96180c2f641178046062449388df0fca118c053803f0016045c65f4603848e163488087290f7e215c14e860290af091c2c6802308c6215c21484430dda012c6c0485788be43323d7c16f1b3517b607b829d25860f1c15d85310a3e11f40028463124d01c66e583c7077a01c417588570f5e091c02085ec8f5f215c11783c7077a01c4175851f0a4e14c429687af1b96004c1e192c115be09241228c39185217042ca8fd70b06198492b848890af01c41608dcb10ae32ac01a8c1501f630c2655ccab247f00d460a4cab853a0bf43a790ab03c62b7e02080351839215e1e383bd00e20bac1608dcb00464b0c95385ed0b1a4384394875105fa1ef607e80f718d5194e1b791528c0332ec0b68d648bdb00fc18dccab01a706340c5816d02c233f4669836f02a901c66e583c705764b0c95380d325820c6c0388c1d01ee17b4300923f19e9180696192c100e217b418d8c1d01ee0f1c15d8dcb254e008c300865321421ef4132885719f92a363a8830090af05b436947bd983a09ec1b78cd302c21b4e01f8caa8ca716942e685c11a02342c0258587086a1ef2300d2b1151917b660e822f2572095411485c11a1501c696092c300e208bc95c8247049208a42e08c3880e3163418d92c1078e0aec6e592c301a617b495381e30e521efc300846318620c6c1e382bb1b964b0c06985ed254e16340f187290f7e180423187510e5603dc17e82c71a4a07349538dcb00460f1c15d85310312149c01f8cbf091217341148653137e029c038842908861b6c6cf407190d606244df8b0f022e01c436c4653997e192c132816d1ad10c6e96083c70576372c96180d3254e147c29385310a5a1ebc0118c57182a163412390e10e4a1ec4954831b18b20124098431b8bda315c2c68023048e438485587b70e4a4b2463885c104ca0c6a318c17318d90c6e6318c57039a004c1e1803f0b2a31441a085830636194c42b8adf0c621b4a964c5a70baa10d421e8c6718da00fc8db92c798a24b160b08c54a5530f1c15d92a9151a4ac462c52c1806a372a571c2c901da0bf2069d2a71a22034c01a8c3e81a731dc011824703c61ca437880d3007e332a069cc7701ee31dc298851f08fa36942318531031a149c28f852d03162b8c51580b301a632840b781611b6e33b424484d30e594ace2e08228a56308a4956c5c10c954aa6163823b150548fe16385b3009243de17e90f70415372e0c6818f216a4ab41e382bb031a0ef40c792b12566372c91f82ea9b974a9c0c7818b25524b049628dcb059203a464f52c5a5524aec0c6818f08c63694163923f1a494b06954818d031e31dc163923f18b14a9e96092a718e94b0614c829d1a1d4ad695a82c9058a34d295ac5310a4e147c2968c8b058e3282958c3c7057614c428f8d552562317a956c3c7057614c428f92ad1aaa317c96192b188fa33e415092bb08c63522956c18d031e42d41de83c705764ab496082e9256a06340c792c525620082962cc59189a315c162829b25514ac695a829d078e0aec95a92c1255a4b1442285750a62149c958848aa58b4ab4298851f258e11f496252bd831a063c95e52c7845e4b1a960d2b5078e0aec95685310a3e))))) (q (q (q (ReplayFast.packedGroup 6 0x73408c82951872063c0c681d3004200fc661816119ce46dc3db42958012324c14a431b84ca47ca0e3c3bd07e2147c293855f0312062c0e342a18c62318a14ac0090b22063c0c6811903a600840af8531078e149c1e190b5088600fc15b908b091e17b43de82a1052a1d341a0874f0f560a6418d47ab831226d4573811b198205cc65b474f98a205b4631474d8a4e14b41328abf23ee138214ac18f031a074c010803f088642d42e6829504ca01c214ac18b019e05fc0c483c306821d3447c88e7124a24fc4a683d1060a0f842a681ab0e361b44149829518ad0a860af800902320f1c0c7818d216a0adc2f687bd03a6008401f82a118d6314421c8c6d239e4b12150c18f031a074c010803f054232fc3d791cf02c2338a150c43905411d361de83c3218e473c1bf42a18542063c0c690b50b9a1d3414c8d09218e1b3468a474d8b221d34483824700e234223a6c3bd04ca0fc449145ed831e06340e98021007e008c60a8c3115be03ec14c91e3183208bc1328c290bda1eaa08cc15f031a063c08c8c151862308407d881d1a7630fc16385b3216a3074015829905fa1d3c3a690ab0f823dbc870481d82be06340c790b525710466004881d0b22057c08c822f0476094495c8d1d250e4924657816f1a51046664d811918b201240af87bd031a063c85a8d3b0b1e31dc6b7c07b221604c264dc11918d6207421c8c6d2352473c9634119903a046464d8d25087234a48d491cf195e058466a4c9b8232207469d8c9b1b4a10e41504d3b903a324c00442a19b6e46a48e782a0993701240af87bd03c30b1c2d991d28233057c3de881d00120f1c0c6818f216a110c15b8c93023201240238d3519aa3abc3668d3a8233009403d86e70f1a046424d8d248233009403d86e70f1a1b8c3d886e52156063c0c690b50312073c0988d1105320784430885f136a008401f8ccb02321b5c05384991b49324e322832e903b07340af83c7031a063c6388c391a5a03dc11d90b5056e342c13a8299120d1ede0b78dae8de309446b746db98b234d4690881d1915180e123825119f916a613285e4822f147c08b458f8052009462b4511807a14420f2c04b21f23f420e6c0090b1e0794214815f031a063c2cd90b5039a305460e8c31053200ac124920d085a1ca461686f1090e305c301845f080107361e3818f031a079485a82b70b1e10a40af818b087a095421d84350f7a366c635916b000a36040e68299241a121c8f68725192e134c3f288f5011e01148ec8ce28b1f06340c790b503ca10a40af858f182a30fc60e8c3105320924906842d086e03ec3948c2d186a1d4417e82c71842422c268869d188d163e0c6818f087a095421d84350f7a366c6358da5000a360414c920d0e521d4417e82c71a4a074c8db802119c600fc0b08cbe8543332c0b08cec83cb057c3db82550d6a1ef42d4818f031a42d40af87b70f7a1ad42c786db0542079464d42a182be1ad468487b70f7a163c36d90c902be1edc12a86b50f7a373c01282a125864aac36dc2550ba214c4293851f0a5a340c2b186db009201140238d8f1a42324c66f822b1d660dbc13d42a18f6e057c35a8dcf031a063c1508c9b216a342264dc2550ac61b6c0228db7090e326a150c15f0f6e1744150864e8dd715f431542a1831a063c2e290b50d3a0a8426886ea83cb09542b186db008a011c0f28ced090e320a6e7c7bd04aa16a66368dcf22de315c2c580291fba459c3dd85d50b4e16a42208c77054213448f64fdd80f6011c7ee516f84aa373c0c6818f03a2008401e8c5102c23f760f28c549b9f06340c790b51519163e012858e951b315c63388b7809649e2433c5310a4e12223e8c0570fa1207604780ed1fb9201e124920c8f6f1ad461a8c1502be06340c790b5183a162c124920d21561edc2ea85a90b5616b435486b7188e30b46108c43185213448b7472b90d21a461fd80208543095463f8d150ac61b6c02580451bb6365c2438ca6852f17bc886415f854235440af82970d763502329c3f103850a5e0af82a11aa206340c5829702aa0dcc3518d60852f33641508d5102be1a8c6b0816519663f543578d5c82bf0a846a8829702be194c01a8c248ca7093c12b824319f2350468c803d1966062c3298a8c82bf0a846a8829702be00d4612843b1a9107960c6818b09a6055a0afc297006a0a846a882970d221cac0118d4d18be30940af81e505fe01ea348c58b008233e20f2c6e521561a746b08023008200fc67c8cb303ca0c6419086911ab9057e0c6818b009601240238d451a323364269815f06f20dbc6b086a51a811cae2cd800885ff03e46a44297852e353214fc22f04ae093c6a0926b19f10a5e1508d5118be00240c6817f031e352401081d103a615d467c8d190056162c2d682370e5617543db87b50f7642ac3d8916721c2079414f829721be43c42208c251a8a499468382fe8e5715d42148406854306340c782a10e56008208bc1170d8d1cae3958d4d054200242c891b28e57317c0e88cf90056074c1508dcf00121cac117881d0852352495784511a8a3094025880701f21b8c03d481d83a20f1c15b859118be178c27481890a4e147c2af881d10ce02bc45b861511a91cae274872b184a0a846e791a2900f074c68c80570b72074467c818d03161ec4871820f233a104c66c8d61096e057c1b9834b1a82) (ReplayFast.packedGroup 6 0x12ec5d6472b9842309461f82c723a51be62988527045e47cc24446d3839a011c0af8c1700c2306c0318c2100ca30b4612804f0086149c2968691187e191414a8c3509be12ec4c04295839a17b421482948d230b1c8f081308bdb1644173c5bb22810a560e6804702be305c0308c1b00c630840328c2d184a1ea475a8c47187e16f43228772839b011c0af8c1700ca30b40318c210b72018460d8c15184a013c00c8c39047a07341638c3f186210b43d48c470b860a542f79179188616247e642959862309460a8531078e147c15d8c3d08fa0a7423187be839b305c0318c2518720a5413c8c17052a018c610823d0086019461685b904161cc43a881cd187a1cbc8558807183a1674006818903160b9c17fc291244607f2173cc1700c6308411e804300ca30b42dc90f6852b018c610823d0086019461685b904161cc43a881cd187a003405282fc82bf3054612804f008e010c047815f185a01ac6108295240e30e214acc25008e057c616806b00d20ef406783c705d2308416282950d22306c60a800d05fe02942c882e70bda0ada348cc1b18420ef41e18c2906f608e41a68a8e8bdb49249438c3502ca3062173c47505cd0bfe14a8c25008e057c616806b18420b141de80cf078e0ba460a800d057630f423a829d05cf4ae45414295984a011c0af8c2d00d6308416283bd019e0f1c1748c15009e0a5415d8c3d053a247214ac295019e14c429382e70c8a123a173c15f185a011c20d82950b22057c61685bf0bc50a56117804702be30b4612806b18423054047804f008630e42d690a2839b0a7417e415f819e17b2052c2910149034e0c4818b0389029614c92551839013e052804f01a61ef460a4119831a0624013858f242e3142069c0a5009e03ec07b8c30814b013c0238059014a313407d8c96814b03b407a8c6a809f011c62f804f191e03bc6a4404f80b20bfc6124047808e013c0e981cc809f0f1c1de818f0316013c05282eb01d1029602780d3078e0a5415b811902be063c0c5858501d2319c052863d01f624ba052c5310a4e147c2968c670532340a027c3c7052a0adc08c804702be0b9c02780a5053203ec3f181cc81af32741628d2c814b33d41628c86809f04640af82e701f60ef41e382e901a60a5415b80090a620624293869110a6202c14c80a51a0233d4643804f091e035c37c8733192633d495b91f91a151a4602381cd831a063c0e642e7808e06340c781cd02320ef41e382e902be316462680f5058a1f9a069c5310a4e102c245840b078e0a5415b8119008e057c00480d305ce219a339c96511ce02bc492462591ba2444057890685cf06340c78035004203ec0c7818b01d218f43ff40d3881614c42938c5918ae0b9c638845101a61222173c231085a1dd417345ed8a62102c3d24295808e06340c781d10066008208cc2951b0231ac0af8585192e03b408c4585878e0ef40c7818b01d20c6e24382ea852b3494635815f0a62149c0c7818b0816015c2dc829501da325c07484890c8218f416092c3000a08c4105872f0e6642ac3bc920d22023ecc6cf85850852178a14ac18d031e42d4635804702be0f1c0c6818f056e001414c87e3039b00d401041199a4a31ac023815f078e06341de818f05d2325c16287e7004200cc15b80050532247208bc40b10cd011e0238c3102323604025811702be1ef463581cd0bda14c42938489091618943008d2504560c6c11782950009189608c815f039a17b400483c7031a063c21480d3216a0ada300c23b2349045e0c6818f216a163a023c04708be057c0e681190bda002429883c7031a149c0c790b5056e1802023c18d031e011c08b90b518390c6e130822a822f011c08c85310a4e12241e381d9056e30540af82990012073408c85ed0b2206340c786450b76461c39585e281a7164408b40478012057c0e681190bda16441e3818d031e011c214842f216a0adc0698d8f022f17bc32285bb022e1892069c5310a4e18bc244404782be1ef408c818d031e011c63380d3048e0c6a069c18d031e034c18dd0b518ad034e025802924ed011e023815f01a6091c1e381d9056e0c6c3de81190d224aec01f88df0ce632ea348c3c703b20adc0af81cd023217b40c6818f0d22008442f85e110d11a461e381d9056e057c3de8119031200fc1fd89b51616215c339c247004a012c14a431b831a063c4228a890d222a1a069c15f039a04642f680090a620f1c0c685270a3e14b40c792c3056e340c18d92b903a6034c36980208637012c01287bd0b22499403d8d110dc619148c390e30ce5011e0af81cd023217b414c80470dc6438c18d92c30a62149c28f852d1a0633f4025874d04ca1e747eb8cd30f4e345218dc0470dc6438c0af8299052200240e681190bda1644128831b24ca4b0c6888645230e19ce339874d9f6633d2339c5bb031a063c0e9802107f6178a300d18709110c6e14c818d031e42d4680404782be0a640e681190bda0c6c0258049008e34846808cdf257a1e7401e86008637057c14c80250f7a073408c85ed00f608ec128831b1a4234046b2879d250e337c0b08cba8637057c128823b05321ef40e681190bda00240c6818f09321e2c87191150b6242d467a8d11063633f2318cd111aee4a1c66545ed98e230e46cf8d870f7a012c2178025031a063c85a8d0b048e0a5633986ec8233)) (q (ReplayFast.packedGroup 6 0x339c64e8d2d01ae05fa059c0650a62149c059848e8017325c6718c6b1a4a159c012808f058a002a059c019001217bc2ce85c50b060194034806b008604d40598c8b190631342d6802500f61b8c8b387b10f76453c2ea8ca70b12195465240b380d6010c00681350ace1b9437186ef0f6247e462c8025011e00242ce800d0312062c17f80b308be106c857456780f6341c08c441f808e01940358069003204d40048d19191e354462f8cd91a9216b4012843b24a6341c6ac86e322ce17bc2e287b10f76453c6b091791eea357214ec047009e04d414e8d511a9210ec2b3429d808e0194035804f026a0a7406b841f0acf106c487441f887634941628c96853b0ef40238065078e01ac174804f121104d6004822f038e04d414e841f0ac6011c035829f845e071c09a841f0ac6011c14e8063053d107e20f8d51049e33e220fc255048e342a14fc1350a62149c14f8492826b071c09a822f014a309461c85630492307214fc1c7045e0a742e3841f1f8a0a7c12a824719ce342c2ce8563008e00340fd833902c2330a14fc1c7045e33646a8824f19f216742b18047001a0a7c0b08cb2883f107c12b82551a81107e3788d50838f071c0c483bd0316194a0e3c1c70b7a16dc11785910ace158c023800d03f6149c29691f706020e6c346841f00e2137a2dbc22f0ace158c8f9804700d214c42938061092516a636d8d18838f2c5c2b3822f0ac6011c00684750b2207ec0e883c30a5a16dc0e3833b0cc216a22dbc22f0b2214c429391f30bce111c24445a9a1f617922b1c0390ac5159e2c88135045e14c429385670b52309460e8245185247cc2db85f7249212222fbcc470d3e30d22d4c1350ace08bc2d48cf90c0616448f985b71a2a219c924869f1a1116a6117824b048e35048f985a90b6f0f1c1de918920963f5a2d4cd610b521a546ae45a99ac217042c885a922c2191443384470d3e35322b3d2b91a3233e411a8c248ac7167415a81f8826b04d414cc00d005e011a09ac135040f14c42938059053100260048da2839f00c4094417f804a341c047800b80161b8a0afc91f015e25020a1c3c70312063c06280c900720ae2053c18d031e074c03580208013029c0048c75078e050615c80d58312063c01d80c2814f06340c790b5028214c4293848b1aaa016461e80d51a6205046c580a7001231d407e823b24be010c03d80272332331a0a0c06919d6019464f805f187a010c05380d51a620f1c1de81411aaa0ba4162823b152611040b48db28283327c0798ceb014e0354698800918ea00e411781411b7a059c6b98d55058a1eb439887330ea2459c17e807b0522009c7e58339198d05066758c9f1a620f1c1de83c3088609ac6aa82e91ae60dec162834d1655029e0a08c3d087610e42b38dbd1b6633ac8d480a682834b0c214800918ea00e41e1805f1b1610b42158dbd1b6609b42cb91a9233607ec8a6834481ab14c429392c300c61bca053c161198d00260508141193e16dc39486f9187a03540bf86f9187a03e40a08c9f0142081c6de8009004a012403d86e321c61ec437281cf0a62147c050847d0312062c03280611b1633ac0af83f30b723f64209826b028a050c50d898b014e1b5a103c6f9187a03e4012804900f61b8c87187b102fe050464f818d031e16b410690b500ca01846c58ee119d505fe37c8c3d004a03e40a0817f1a1e081c6de843b049e162c3958d31009249ec03d85630bed1cae0a08c9f0142018c00442078282327c05082070e5334c40318046840f343c2db86f9187a08d410345b78df230f405085b6840f1be461e80490b2a009407c85310a3e028423e807b0dc6438c394820708091ca62218fb31b151be60a08c9f01421be20a0c141187a033c29880a10a4e122c02f80088283033c29880a10a4e050402386f380d6122a0a0cd3101aa02840a085b78a62147c23e842f0876362c6de8595238a081e00680088283023c07780451a62050467580251a0e1b8c00582c51aa9050669880450282159c68386e321c63ecc6c585b70f6208341a582068b6f16b42db8dbd1baa110c7574567885e10ec21c8d8b1b7a473c6d942078dc6438c0c6818b1f66362c0348154828334c406ac23b1aa9002e0e786f30f62082c10380d50ace050400547258a9a06aa37cc05900111b4e2c382430ba9159603591c0897712ec2b280eb01de30c22b2cc1501e631aa25dcc17189a03e464b43018312062c0e1429d853a346412a8d2c853b08ec1218d5083c7011c298852703c60a6602f848a852b14c4293848e83c7013c0c488dd014a011c00683c7077a191448d860f0c2e185448381f9122202bc62f81e3189a01ac1748c59058a24220f1ca8d18e10736217926482bf33ac0b38d72814b013c023800d078e30940af8c1700ca018c0308c2d1842306c0e680a505760a5414c81e304d630a42b2829d0e61078e023800d184a057c60b8063039a0f1c05282bb052a013c61e8c15183a078c394829d8ea2305461e829d06010a66023800d184a057c60b8063039a0f1c05282bb052a30f460a829d00ca30b461080611836062c50a8475183a078c39287b102723f6214ac22f08ea4ae2052c1cd008e057c60b8065185a018c61085b900c2306c60a8c25009e010c0068527077a0f0c29686f90da60a640528c1d04d630a41bd834d0e56191414a8c3509be) (ReplayFast.packedGroup 6 0x35423e428da0f20a341e64475807211d2484c13303fe0462483c0631fad23ce03191e491bf417408c48b781a206aa434c1450349219e501829517dd217e144858290af2b2414a89aa903b00ec204480b8cb6160a403c05d04491f9e06081ca8f9b026414747c385721f0619683cc8f7f030415d42e781a20b9a3dec1d904e51ede1f583cc8f5f05142a581a88f5b1dd432447ab8c6a18e42c14491861612423d4c1f30f4f0a1415c47a5815a4a623bcc41709c51dd631b863b0b051dce2a292948e9f00dc3e6474d8aa211da369c5ad0da51d0e1e79226800f10b400347318b5646121d8c59f0761069e2a581a680e31654038472d87a23d8a395c0610e59043608687c28123061c048472987a616c237cc551222d1bce29e91be83ef16840fb46f1807e4a12377c23d23f11bb602a87a68b0b15642c241e38b3a078a08bc337022d032e2cf80ca8dcb01048e146db8a8e1b1a318c451235d180e035908a8bef01047e545ed8e860a8a2d8c53b254916a6108913c876310042a283b08b1f14e494942958a760a522c2c3ed01ce06e22b4d00d02d23dfa2b0c1510de9149e86c81a888ef123c28d855e86c3152c09d81a8859f0fa4167435f9e4e0d0a173c13903490a86031912a840f081c247429d807e437a14cc6210d910a560558198840f44bc032848883cb07a413d41e380720ad40fe417f88e211dc299411986c20ecc1af411782124962065c03f081102ce2ca84e4814b3bd478482351bf5002e87f820a8013002c0598299001202940f18046814b032c14c80a5026a0024293852d00be017403e805900b6137c08b81e3009d045e1de83c705d2062c48488f3122a04ec66c8cd5058a320a065c299040e020a052c0a50196017c224811681970464052c00b019600248f380a48233032c2988527020a045e91480468197113c065410580b2122a06bc0570c05032e00580b380120464052408f8c320312005c0090166002c214859105ce219c32980a7011e01942c2408f8012194c05380b30b7e0f1c1de82e90bee0a52005c17f001604d4065808f008e013c02180090166319c012807b0dc61ec473f80631a4204c406b8d8e801704d432980cb011e011c027800b020a002405985912389002e0218d81014e01a40328ce30016059c6b4410588be011c02780cb0ca6002405983c7077a045c08280a700ca0ba449a8c93256904160238043009e023c09a8104822f117c0238043009e023c059813508860416633802524ed023e059808f004a009c0bf858f18a246a494382a0811f045c0478009016616442f78645020a11ec31141058ca6023c0048189031e031431080c2811f102c00480b3008e023c06bc5ef0c8a16ec06b408f809604d4027807b0dc61ec4372804707e6032c05985310a4e147c29681e5053a019c88e85610ad216c463b8ca119da1bb404786d7020a059c318429d881616a495a8d0483cb013c02380630c0244742d88d3481af14c429386db0c85032e05981350012035c6a285ed1a92079406586f11ab21bcc02386ef05391bce00481e523cd1bc600481e51a92035c6a285ed026a49948f38c5e8ddf16f46e540cb804a032c62f41e5816611340f2429d9ac20a740798c8f00c6018468c87a919b10a768dd8d6083cb352400480d71a8a17b402580b30b2204d428f8d4d02fe011c0278c5f00320094932807b03ca35643738d610bde19142dd878d05391b6e072848a8bdb10bc6a440d78db610a43778065191e194c0538d19009202cc09a80090bda356406b82d10e62455c900804f2326317a36dc6ef00ca323c32980a71a320124059813500121b6c6a684470bda35649288c5f0196494c6a446db8dde01a436d46ef8166002490080468db705a466c4653801a00ec02346038b7243aa2fbc5ef0b6f19143214567823e0474470441f8236064a17fc1d1007200820f1c47b219d02ce0bf80b2819706240c780ca82ff002408cc189031e00ec23d80c48197008c0148cf908f60ad406540b3826a011c059817f00c604640f182ff18b2348469a92651a490bfe09a804702fe018c08c80b303c6107c0308567004a009c62f8c6718aa0bfc63b8c510fa2059c2c48c631faa31ea2b3c5ad008e010c027813500f61b8c3d88ee90ace0b1c88e8d448acf011c02181350b5a013c03d86e30f6208341a590e300c2363c67687a90826483c6ed441f808e010c0278d5118e234b46e080251add0a7686a90a90931046600485ef008e05fc03080630166010c027829d0232011c00c80090b36160a14ec1350b860a746c38c671a42337c6c08d97004a10ec95f914e853b04d417f8025083e0a746968ce70f52371a20fc5a5086a22dc03d86e322ce438c3dd85d50b12107c66a8ce31df633c220fc7a71a2a377c0b38d7d06764a5a17fcc7118aa316463f84350f510466023817f00c2003417f802518aa059c08c8c6285ff04d40278047008602cc0bf806300c2107c17f8d51053a1804696441f9b0e319c6908cdf1b02009421d807b0dc61ec48a78d970d5219546c942ff8b5610d402781352239078e0f18435053b10bc6cf41e39b0e10ec6c0417f9cfe02ce027804700da04d4004806b00ca02cc13a829503c6246206bc5b30262082c1688c8e816701b4023806b053a09e4006804f083e02cc21490df001102ce032806900d6010c09a80b318e2))) (q (q (ReplayFast.packedGroup 6 0x1c1c0be817900ee04cc09f8ac115a6155c56c86171316423442f85190b8a170c273498b8c2e35342eb885f984a1b14641866b10bd0ace015870f1a06034c5848c251aa20e6c159905521ce262a584c6bf0a8e1b6c6ae928c931735045d880d300561afc0e28b4f161208046ac8f9f1fda262c1278ca5001a34824c5c98b17612c26584800d1a4a2ec2159c70f1a06034c015839b0d7e0acc9378225001a019c5848d1d0a8e1b6c6aec33d066246440d04d1d8d1e0712584c299251a1b1419d912285671c3c68180d3005635441cd86bf161218346ac8d5d056634742a386db1ac30cf40d04d1d838a2d3c03a8d1d194a00346908bb09a3b34745d84ca59f8232940404d5d80561afc0699079184a0a646a083cd056e0c3c19886db0d8e145c28d84890b0617242df8d5d04b201d4723869d1c9935760e280c5224200540dc8421021935661968d18961300ac35f8d030e1e034c83c8c25053235446a0928d0d8a4234641866b0676145c28d8289057e448c0178583161201d47238d559c4608dc7194d518e1e00ac30b8c250d8a320c33581d50512160c31c86170c99352608e90729a070fbc3874c8399061b12387c70f18af0f941f841f183e21f2a12cc1f104b11c3e387802b152a0fc41f183e7038a2aac62b928d0c2e340c6784d07a47200c48ca470f99aa0fc41f1802b038a4a3430b8bb11a0e35041008a7d071a1c3c7f34d07965a28d43878d48984b19b430e86c48e1f00ac0ff870f044e4154939926f044a201c2e080671a9a350461280d11a0d353630b86489a9335041c78fe704022d3a6a2c0ab0329350617c8b4e9a77094412a823b1fed34a6694871c9a6b106424645fba2f617ec2c1498b80ea347230fc4a10a4d07ce0c582851f8a23cc8f2890f037207cc30f85250bde1f0a30fc98b221907ce006801503e60ae415b861f018934c6185837a81470a140514d2d80ee13e40bd4d298e0e05ea663c075198e3472692c0751a433c1468ec2f9040238ca68cc2b10799023e04782b69a2b03743474d119bf63a0407c8f0c9a1f342461582531875342e1cc8d009a13309c6a182571aa5341e54a8b2d071e402c340918f169134166fd8de901de390a681c2f915b1340603a8e40984b37ec61282571e21323e6478cfd80b6055267cce331e1203ac75b4cf59a86346c11f8c2699e32884676c139072233ae78587c71ef9337e20b8cd98aaa1222663c05b194924967858eeb02d63c3a46fc3c1056d1d2e2aa89248e8f0f34297809e8e6f016439b80808e7316f43454737801e03a2199c33307991b7e3af870c8c6f06bc04f402b97b6331c1f78bdb198e0e6c5d9873714fe04e41c386df00561cdc0e281890c6d1cde015825b850a096a31bc8d5210218dc60846df993e19fc0ff88de84b72b7c6084259805e0ada051c0e705d100ae5ed8cc707420e6c56d807517660e1c5a88c5905f20f5c0158a7f05ce04e438f871d0e721d8c12d869d023100ae5ed8cc707422b6c5a882f9073601d45d9867f0056201c9398e4c80572f6c66383a107362b6c03a8c5916a20be46088bb30cfe06ec508818b070e235c46a88d305220c6468d8ff31c661a34045855719b20f3413e82870056033c0dc8035254500ae1eb82f900ea0b4c78487470e9606bc39b86df1ef2096412d80ff027a04dc051802a99b30c3c198868b1fe2175c3548fec998f2f6c2818cc68cf719ec3674cc799b229fc6638adb17b62ecc1f883e516a2316406882f9071a30921afc1f306bd33665ed8cd587ce0fc2669c7910e09332e02d8fc10022056a3d4c21f05d518ee02e91e48c6f1ea431b863b13161dd2663cbdb07e20f9c663498b8d82262a663c1e917b60fc41dc83bb010b0d040429074998700540624cc181ce44a265fc031069132ee3af8702996f454c7e04c7f850a2b7a3d4c6130f512b7e1f68c7e8f9702ec15b42d9826606e20f3c71f01a21d24169402b83ce00ac3e542d585b20ed416982d5019e1b3456f81b885b30d641ad81330d9a06e406782d8996704e41ae4caf80da01dc13a85e117d9329e1e08340994b01643474c97a0aa325a64fc54d08dd32762a291be9937456c26f4c978e1e49bc2464c93827e1a0c08c42e796a229fc1738bb2991f0c34083834098b331645d94c8b87820d1a643ca2f116e2b92641c33b057131fe31e909898f7163c6034c778bfa1b1263ac0a1015a06842a28bfa98e307a4636c619057d10963208021157a1092492c92509bd31ae30b928c98cf2d141008ba498c7033c1694c5f8c2a1b2262ccadb04022d4262bca9501a2288262ac4170919314624a846885e7123492082f2989b156431e80e7213526d60eb89b48a47145c2914c4387720d0261fc6c305120f3245bc54d116d2afe55f8b4e925f030449740dd81c6037261ec3b5059a0d6a61ac3dd03552af60728abc9507038454142ad824a0ab2614c38d04023096785926f1fcd30863a08712983b271c14a8b42983308044d54c17a25e00348964c1580ce08a258bc123024a008256fc13302312afe0688a7c81bb03740104a93827e05e2546c3c1078e0a32543c3c106852a0e06d8020942b0d0c1a2803d03f117ee22d85fa936b0c34010498ba0de41e41878582926b24d43864965819e03fa49ac719035524be2a281a0924b14a4244491d80720d1a487c2eb11e60bba06ac51f0a62) (ReplayFast.packedGroup 6 0x1afc04d880706160fac60c83cc990f341468880eb01e63aea5ffc4f717fd31ee07f80cf1b1530662a3928d0db642ec6b04807840a079c261809b251a1b6c2cc866b17b20ea444e929d0bb21eac32744c3839608160f386bf013600ac1f780d3040a151c94686db067a0cc46ed81a0840b00ac04d83870742079c63d81c51aa20fbc1cd83df190e09fc403807513562aac566818107a6130c27b811d0b1e1d9c388870702f215641a98204900f071464383a11aa2034c1f7839b0d7e201c2a18c5f0d921b1c3058331079a0a3c85d800f002a0264112808119f237a45d880a91831201e6a880c918ce37a44038d0713562b34647c11d1d1d319e0549136900f37a44038d071d6e3a3c1008c67023a2772643c3a11aa20fbc1cd8af51516323c33f820100ea201c6434c7b938e2b9454a8b4500ea04742c78e7b1a4931d60158b2118ea045468e8c06855b151415641e798f6079c675c1bb17b5331e2f0864e993b48e491781a083cf00ac04d81c9074235441cd81e71641323e5728af5151601d46638d20990f38cc8c48e4c98f700ac04d81c503960e841cd8b211aa22d440e58c0709ee2ecc63d85570d1a13fc33f901498f70f9c1c38a1118b231ec102870c985312942994b3783fe0dea584c71d142b1c1c0bc483d8cc60454839430d891e123422d8fe285cf0b44922834085a30d042d083448137026c41e41b38366455204dc2d117b20b4459b802b160622746cf86db0cd64a342fe82e718be4a745e280ad142a295c36d866b251a166444e87ab253a18145e685470d7e062427b8b091852123404d81b5035e0c3419b8d1500760682614d1750b9240a4366902a813715642468489036a026a584c55916120e445c7830b07d60864393837d1a620a3c2e481af08ba124a50ac27f07be034445b871b0e3e1cf437f8749054e03fc16981d900da08d40ff8ab70bb209da41ec2d117b51ef622d862a8ee7115c24786351ac91bee18587b685cf373c59b42d19b3e06ec1688a7d00561bec1688d7d07e203441f18ced17610b466cf81bb0df60b9c36d866b0056317c3b983f105ee4a341f187bd107a29ac526867f253a02b41c88eb9182e402c785907b200e402c16885cb1fcd1ef61f1827f05ee0f7c94680d1116e1c6c38f873d0dfe1d2416981ff01a20bdc2fe8a1519da222c5cf929d015a17643de82a6942b0bdc61480ad01fe01d46788aaa8ee70f7c5178c870e3a1c843b187d90a0615340688af5027219fc1c886cf02320b1c67546fb85ce367c36d8663037628d45a284f707e20f8c5968139193e19fc1c8871d0e0e1d8c36e817b02321af4036807503fe174413c8a948c3f152c276861e85cf30446cf81bb14fe1dcc6c382e70df628541f883b907aa0d0c1a2803d16a209fc06888b70e3e1d2416b862f0c9e178486f4a159b3e06ec1738d870ee61bec0158a150616079e5a8827f03cd28561a1859d14291dce6cf81bb0ee629fa492c7d90d9d1a0603a8ada85cf367c0dd8a7f1b3e06ec5a8802b0d0217f46c3827f05ee0f7c06882e7014202b464e83f107c622dc38f874905a607fc5fd854503421444092827304e217846478505010601644924c9d9b3e06ec5a88d870a0609fc17b81e787be079a173c0d104fe0bdc1ef82e7116e1c6c38f873d0dfe1d2415380ff05a607640ff8cae8d03367c34080a10376361c0568773193a29aa3b9cb5101a2361c13f86fb07be22dc38f874905ae18bc32646fb96a200ac17b8b2085cf0f7c53f8adb116e034437d41e794fe0b9c62c81e68df701d46ea46819b3e2d440dd83f107720f8c1ef8a7f17660b9c34081390e3a19fc1c883af21051a060158ddf07be2c8413f82f71b3e034434086fb0e7603fc151807503b22b6c32883410bc206743b94ddf96420bdc53f8bb301a20e4475c8c171e1530a65cf8a6b159203446144ddba1760f326eac04d01fd372e2a18dca9b9f0bdc5814dcb8c2a1b2a6e0c34307720fc2610cc2105510b560a88d30840b0f7c3a2875f05a9080e1028203242536f613f83d70ecd36de1cc807502f936ce2e090a09b5f01640404da5807644fa6d1c45722a9367e43381ca9b3744bc006913e9b2f14e408e84f70969364e388870702ed363e1cc817a9b17155c0a881b89b0f00ac590486799aa0712261c73b0e1a0f4c05484c3055217f436446818e3222da261c3d30b1e219a0a2c681094213ac0a284c29b03172c3454d7d85ee2c7a6bbcc21054535ce1268fec813714bc04d845b24fd35be59080a9142135a671a8e21049a38f26b2c48f0c7245da6aec0f91bf935466a88d5585ee0be45454d51952a0bec5724d25968a347627b817c810b13dc602402b810a2f640158c6b010a072a293c54b0a4d340e73d817c990714e46414cc3a25e00348904cc1a45e00bc6614ca5994a3edc81f8e46994b3554121824f1f3d320e08e819684474a6c0108223029a34c219ac3c1066a0ae2584c399156d262e1f581c890bf03ac720470f956e0be459b40a3867e0ad40d0408581460e8404283f085673014507839109ee14e40be8e7b032902160f483a107720eec1f38084814700ac38780a3056507ce35f87c30572147c19d86ca81470f940698b09038a0f941cd8cc10146171c0f942b3856600ac5668299159214dc38784f707362aac425838707de034c58481c51356047405581950e22)) (q (ReplayFast.packedGroup 6 0x304e0f580bf057d0b7e0158b8714220b0c6ef83e707e20e1c60883d11b162d445d9811b060a0b7c3868755052a064c1918bfb0142076463642df8ebe1f54182811b07a2060433f876706b630f40ff86cf0a0e1cb438887070eb20c9c19186ab03b232bc0be42c38396071416f82c31516377c0158aeb15ea26f41e881810cfe00ac575838907b60c1473f8b1e883f178432842df83960b0c1f282df0056107c4d589cf1bbe07141e783f113ba0e1c1828a0f18be33c426180c907b6304c7404c4b8caa1a2a609c38701ce079c73f8c4b04c603c46094e8193ba0f6c67889cf060a317473fcadf121209f491b441f838a0b0c20f8c571cfe16140f3836f1aa139fe62b863d03ce099432749098b0a24240f3441f80562e141618ad90152377c1e98bb107b606041f28ddf07e20e1c5d8858501ce0c14099841f0ebe1d9c1ac827d03fe0ba273dd0890325377e1f1896485870b0c0e24ddb8cd20c9a6d1c5bf0b0535be2a18615237d0b0e16181ca859b04ac74942c385be0f9c0c586bf005635bc4de8a8b15d62b940c083d107be2c7c62f83f109862c540648387073e0a5457a870d060a19fc3af876706b609f416682c3079a3b04762865d20f535be16f83e7005635bc62f8c670192368c4d589cf138e0f3c17b827f07be0fc462e839f13ba33c41828ec524da17f46eac6c51b9f195494b868a9b470b7c6b78c5f019200ac1e98cd5070e368c54a8b25183a0e7c5a2c71102362cb43ac8305064e19a45a24da398ce00ac17b8d9f1b4636f608e8b7a9b4700ac63382f70236367e0958e8e9adf35bc50747698eb21da26b7cad91ade2d3c6c580a900562e1413f83d31b0d362e1ef83db1659361e0c08bb102360c146bec715032535be1f38964942b0f944b2c39f07e10b7e16f81c48e8f285438842df8e8e072a102c2df04091d1e56d8d6f14221d1c5d98c1100562e1c1c5830507a2060459083e70236064c38687130e221d7c37f8759064607646be8b510cfe0f6c1ad876703fe09f414982e9195e25926bec02b170e0c146de8b208e8f0e7c60887471afa2d423a3c02b170e2c845088d6f05ee1d1a20fc70d083d35f610881e68e8f046c1cb87469a3b1d7c3b3827d0b0a039c09982e903fe0d62683c5fd0ca1341614983b692cf09f456f47d38b3a1f4a42fc2b9007207ee2cb81fa900f093c80247d3806607ea3d7cc751816046c39684f31a051d1e75c87d31e81124e2e088f2884b0f4429c8121032d0cde018812685e70f643d742e7850a0ace1f68806855b01048ef42238e221d641914221a1120c9a092c011002e0202069c2bb057200e44b3409b803a004c0624085807200dc1a040699d8e39440758f14809b3ae442f8f0a805700ac04d804d010a034c0e48069024a062435f83ed20f21b6c94685470cd619b407385590c7e124c31385f1091d049636d866d0cd64a3462f81890d7e0fb483c8547253a1dd410a85d904420bb40d09163225a048e0f7827480d3013406986db0cda4a340c486bf013602140e483ed0a8e00ac034830b1a22048c31380e70b0a15642b08da28247013406986db0cd6062435f809b010a07241f6802b18be19b403487270516151c091833d1a0e0682091c09b009a1afc06986db031219b404281c907da19ac034872705160c2c688802b20f2151c17381a1024a048c1114069810a2f64042804d01a60ea4015809b03921b6c0c486bf07da41e42a380e70b0a18f415681a1066e0494091874700d21232156c63d05ce0f041dc82f281a7072c042c04d0d7e026c1f28d1d1a0a0e6c1d080d320f20acc0dd86db066234441e6802b01360a2c67682ad176229f463a8085027219fc7228e1724423932156c04d0a8e1b6c19e81a1251a19b40158627055a19ac04d922f002e109488c42b380563474682839b07422c7c5d88a0f01520aca6b2c03f06810b9e0ce82e689af005400680c6892716142ac8457092614cc26b91548567283c63a8c05023a0aca6b0c54d07c206a2392c3e10e49347604d83e507e20e841cd8d1d1aa3039c60c4d1d809a1afc0698c5f013600ac0e285470db60cf419881a1079a0a2c683c03b018d2f8e27c84f717c5326e31e909a98eb01d456c4739882e155464d404d9a3a01341cd8bda809b01345ed41e781ce341a026cd1d03ce06ec39c83a1070e026c5d9868114fe0f842a68c9f0cfe04e438e87210e0e1d8c3ec8c7502321b3c02681ff0c5e033c1764d078c7a0bb260cc63d1239013607f804d0349247693482ec8e730e846a841e79a3a0fbc1d0809b038a341c68e83a107de354404d802b176635bc56d86810cfe079c48e8ec31bd21aa43558ebf229a3af20f3c33b03ce37a47628eab23ba195475b868b046e16f475f41e79832079c0068e4d1fae195439c8ca4923b306401b891c9aa300ac692cb2105f62b6a3a3c02115060a2c3a34d2185f62ada68ecd0517b5088668e812502462a0c94f82ed0442008268ec1d503a60baa168c34105a207e2688c6c3238d18fe31f86410b05051e0a681470041341e1e0880781ce1614403806705d1341662b809a99f333e476686b11db933e634d86971d9533c633f89dc99db2b6417d8b1e900f201c1774c19a27e030c00a828b253e201e17485c723c9130e63389bd01562c52102c09924c5079e917802f002a030a04dc2050392079c26181890056) (q (ReplayFast.packedGroup 6 0x207623d881c9c03093c11a8ffc95232a4483e80fd1c013a0674084028bf7160c14485faa0fb2a4478e506f8ade109a82fc3d3032d41761dc8342a097415411483eb029a1a3a81fc01b0022031a815c10b025140a611882471c713fc60e88ff0a02b151c365500787f2160a687cca50f82354c61382431a3534266878d089d83149429784888df7062c37d4d0f9a1e094412a8d709a7734ec7604ff183aa0ae27f6c59d0c553fae01d847c9fc717f40044349a15e1004868859f06913f7e2cc917d0c553f762c9859706853f5e07d8dee9fa307bc01f83489d0301047404fcb9bd6390407d8e509d63145c7584fc19f6a3fac11a8e449a7734ec7e0823d04a638d27e0cd3b1c7a08e472a4fa782520b42375c5730dd538ee3078615081126d64da83450686074458b4e2b9f4e38ec1188e2a9f4f091c11d8fa69f533ea447a4f4583a23d127d4c8db0e5223ea7bfc0ab13190ff62b783fc9eeb00d42024f6f801e00340744f4583a609c27a0d02f208610d47334d698b36100240ec59b103926561dc834684af02b40548994847f08fc12b8f41046e093c6b44257847e095c1208d689e8338941218fa0847f08fc7a08233049635a27a0cff7046a395211fcfc71f5208fc7164edf8b3e19ba760cec11fce3fb412b8e329d833b0472382411c813b06121823f20093aee213857909513a0615f82b9006e322a63dc0ab13652b8617b8b34952303c407a8e66926724cc63d8e81150924ce5708a9105f624ca759c5790ade19ba758c51b09113a0617a82f71219361e6768e4502da3d126a0cf811c8a05847a245698ad2390a676d0031c8205bc7a04cb3807209ea63dc2f905ea248a63bc51f251204d263accb3060a3aec3b04c1d82762c241b041378cd204da608c3db1dc130160398984969f12f47b44b1f879a0d8c1744ad987b23b0255fc39102f519c62d0867094fb30745c34a0f873e0e8418b48cf9cb21aa472a47cb8b3a07f20f5c1eb0f9522de6f68ed102de3a4a405c01b002e03a23d7c80b0a651c9e8ff8fb48bdb0f442f646c985b60e122f6c5391dbd01ce015807317090e5611b8e68864b0f7c45b42cb82360b2a039c0731b0e00ac56c8bd9119e0c940c48c110d7e1b6c9468599072a350414283e5079a0fc432c86c9074d0e5694686db0b32151c03982990d7e361c56c83950376062403988cf1b0e00ac63a8e8107c60fc42f68285079a1964364c3631d6517b653e83e1169e2afc45b871f0dfe03fc05080cb03410c960398d8715b2283c1e88c110d7e0a645fc80ab0a760a5438987110dfe1c1c3ac8395038a062c1f383251a8231d4142811b02fa0f343558303064d0c9656c839500560f9c1408c7518f61eba152ceb1247a1b12039c02b00e62e1460886db0cc62f646c38ad9163e0e541e781db054a2ec41828324854b361c36d928d07c62c7c0ed83cf0b3217f433186bf031233b42f682a504fa0f3418987268bdb2c7c39f875924ce047c60245b1a47200c400b812c864b0c943aa87190376327c53e407380562e146088d8719da01cc5078b1f07a202a41ca81db0d922fe42d887130e221d043ac85ed054e198c63b46c980e62c7c0ed8a0f0152150c36486c70bfa198c153873f0eb23d8e08d92669b0f08bc6c34d1d87da3472793c03d056d3c460a885849e1b00ec8964f05894614ca77fc5c921d93ba624a81029dc3327c33f8ec18e3a1d8c6594ebf89f205f275dc27f079e1b42757c6190f7d32ce18283891965361e6c381c91bbe00ac5c283971d5d3ace31f82ea9d5f00ac740cb8514fa2ec464f830507c219fc09c905e88b7116c3134e7f87120c9a6c5c0bb0341361e03981bb17b108860f5822099e3167c33a413787a204dc2124b37876a0c0c59b82d2995f0e241ae4c3d8cd241ca60ec669180d2d161eb8efe952713cc54948d187a206043b448cda1121cb2111c3cd03b20c0c1e8811b04461cb242bc037024d088605f82b680e701cc1104665894e1982039c07303951336360831507990b0e00d80110189096e00d80c480e70714161807307ca0a14015818b04b6284435f83cd10ae283a12dc0730586062c1f282850056096c35f83cd10ae2e1401582c300e6096c0c583e5050a1afc1e68857099a0f44332829517f1199601582c300e6096c0c583e5050a1afc1e688570cca0c0c46648578c2e215a466c70d072e0f440c083e517620f6c68e48578f4e1b140f68856899b062c1f282850d7e0f3483e84cd10af196433a466787120c8a332c28501ce0b3a194c663065101ce03981c485bf105c22a42cb823e280a141c6190ca101ce03981ca84e707440e9827285030f9c1d383f080e701cc110cadb00562a7c4d583d105860a6442b87110f262b6430b86c50cc6365c566407385860b7c0398ddf00562d5c33f89cf170a185c3628b7b02564a5c08e822080e70b0c16f802b1bbe01cc6788a0f0c2e1b14501812b252e047c110c4f71896080e7ae841f0a0901ce1618ddf05be0e5c14c83d100e62d1460e407385320f440398617211a1b1429a866302361cb438887590f260c9c1828d97174904de090822080e70f446c5807317622fe4182867f052a02ac3868d870ebe3f7a039cd8b02360f4446688d117622fe4182867f052a02ac38687130e22361c3af86ff0eb20a04141835d06b60c9c09b82cb0cce199407f80730405) (ReplayFast.packedGroup 6 0x459c69e86ed00f6335c0138cb1067244ca02ac051041201540f084110c031aa4622420b8b921344344405583c2082c02a8435009243ba02ac20b0f621ed40f085ad041208bc36086bf00aa1804351c5a30d8614bc1e585250a3a074435885891b2a36e477f86a31bc1015610587b10f6a1ccc8b381e10b5a082411781d10822168c35880490b0e162402a8d5f1b2a374421d909f0882479c63e46b18d6210ec2ea46b18d8614bc1e585250a3a360c6d48eff21e9082e02481e1045e082c21d84351a961bbc0988da71b06121c64c420b83c2082410586778d52357c208c5a30d821afc19d8676841701240f085ad041208bc098820b1b4e03f4208833b067237646668589004e19c62ea86f72215104602481310dde328c2d185ad041a0d2c361852f0796149428e81d10822377477f8d910d26427c63c81e31b9a1b4c3da90e3220204fc67780610ce11a4e37190e3241e4402208c04902621b0435f8697082119c602481e30126373485a86d3020e1eec6669167004e01ea105c1e10dde458c11785ad0092083410486c10d7e170c3498e29213e082c35886d30d2e1acc3e281e30ce231f23e2c6c10d7e19c46e846b38b461b0c35f833b03d2374463e847b0c551ac60f0820900924604349420b8092427c1a58ca91b5a320407e807b004e334419c81e300021b4c3da90e3220212dc09f820b19e51a4e8b185c30b8a1b0435f8d990d2e3654300c33b0ce110463388dd883c3035c104826b00a230ec69780491aa608bc3608da101fa10440f08dc3090e36248de860106960094013907b18e633146e4809306ae375c67444118a5e1494851848b0b8a458a107c29122c601246a985c51b86368407e86908417018408384108413458c10485c90b863b02104c2090416083c3508dc88417082c8b145db8d861b046d144fd804a009c629440d8d6236a218dc6b1188909a63528d98841f458c1048d710417176c7e1420980a2174413c405180a2035e2148fc280ab16246d4405184da014406b80551b11035e028826d01ae097c27e8d2e80ab09b412f826900a243846a9405181ae438c3d8826904be08bc1df83c50d6601441bd80550b5a1bbc105820900a63f840988c911af235b410784871acd082636085250a563374642820919e6103467084df00ae1a4c09885c319dd0826672834f24360822105c6ef0b5a082c66e8c85063633cc1a78fd90413082467082c7090e33ba18dc7351f663382105c5ad1fc2453c6bf87351f66359a02ac25f00a2035c8718cd70636455c69180552229014602885a522c50146117825f04d2035c35987b10d82014464686ef04160834160834b0f8a32842e484db0d253286871822f0f6204c4106834b04160b04377852f0d82149428e852b19b61a4c2e187c71941336e25b84130f8e32523e2c34b04d21f143e38c908f8b08bc06b87b10f8a1f1c6544c8d80a2097c06b90e306364454691431b84be09a468f840d2279014618d8051081b17248b14051863608bc12f826901ae1acc3d8805100ae36146468cdb058e10346c84cdb845e08241a587c6991b0f241df8c8c80a3097c18d80d721c60f241df8051191b0bac206c5c322c501466918051191a10343d9431b845e097c13480d70d66438c3d8831b19b6361469180511919361637780571929336e66d822f1b0a0b0488c805704120d3c6cc5119878a0efc1be8d23035e0564206c4b7081936161e283bf06fa1f1a66dcd6700ae347a18dc25f04d208bc06b86b30f620c6c89f86ef19521a94648431b878a0efc12f826906fa0f2418d87c68d671ec468d8d430d66336c3528d630d76353c39a84d51a8e446434640d784d209b406b8d531a861ac46af86bb22e6353a06bc7b504d2097c136822f1b0a35c469791411b12469c136825f045e09a43da8d851a5e45046c480d704da37248a08d8904be34bc11786c1058e370c8de834b20f5458e36186c103a2168c2c1514184da097c13490e19a5e35c436183c90a5e1b041e58525077e14741e281d10b46111477f85831b920df42e2834f05d6370c1638b2a9b0b1b0c29783cb0a4a14740e88d850b463bfc8704d85a28236128abc5ab0b5a348a8a0c6c30d8207442d185830b86438289fcd1f227b1a9469e50e1a1c21aec3518d7ea1c343846b68d7f22e61a5c6bd50e18d6243843528dbaa1c345cc3528de09b0b43846b386b10d7636548b98d84a1c3438435b8d78a1c316ac2ea85891d6a347c69c86bb22e634aa14dc29b21c144de2dd85c704e9105602a84bd0829002e2d6800aa25704743a38c82a24704e42378389161144661a58fd8a2270d2c3d88fd8a13f009411d909ea217012411d807aa20316e488950ff82ce3e4287dc2331c7143e60ed83931f5d43b6290855e958743b456150f787760fc2876c077123143ae2a081a0a1cf0f440cb4d4580c64aca0a2c54b028921a629d8d448ccb0f644344315862a199286cc3c7001217f415d40b18a7e02c2867c555251d43261e792189df7015c77d44cd831a13327e0ce2b1f810d7e2c9835e84a7094c12882451c593fa61e98b069c87390c11a8fe8a18f16548fa506fa0de101a85dc59f081142ae033913a986b034461a50a9990e03c407680f51bd9428e292852f091d42662aa84de9bc703f407d8de2a117005400680c2a10717342c1507d807610127fed07d2019)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x82c10487530c6e1f12043c5250b46000427290f10a56458c2e184dd23e2015420880510dca035c36081d1020a434c10787ab010d082e29285a300021394878852b09ba47c402a841100a21b9436086bf095619bc105420f9a8e350c68d82411ac5082665e8cb5199233441048cb0841736546e88d5f1bc234e4104c619097208f456a41058d5e37446af8619010f2b3c600823d0dda348a02ac0010822458c02885a30dca14942958a8f00aa11442278dbf1b1236c42b18c731aa603ec04390d30c6e371466291f10956186408282090b86372426e84b912ed08266978d5307920efc1758dc3058e2d1a082c6c30d821bda043c00100aa11446a9844f1b622a3c6c491630b46035c36186c11ae2021c37b8d2e810f08e490d8eb51b92170c6e1405580022a3c02880410a5e14940828086800310442d180510436015431b82090002083c8b185a501ae01446c68d89197a158c2dd85c1004e31a46a38d91152e348a000c20900a2168c02a8637055a0cec10d841122c61694372829101ae1b0c36081d1000236346ca8cbd0ac616240138c69186e351c12a86710d62348c3dc910d0ea2364417e8ae302c20b0464a8ce106de49ba000c1d10b460c6c02a86d322c60144156820903a2168c18d85d1191a30dc292851d0d8614bc1e58eff00aa0cec10d84110b4a035c024800100f6459c3dd86a308823f0a104c051055a015419d821b185e3114104820b1875015610d91630b460144361852f079614941df851d078a07441348c2f1856082418d8eff0b8a30ec611837d18920d3c02a42698436458c24c85c10b9a172c6c482691acd126661b821b00a21b9414891630932083c6c48d471ace348c2dd825100921a446c84499986e086c20891630b4a035c02885d11a1212642b184fd18d2351c6b38d23004a1ec435282c71b32170c6c844fd8ba230dc8b185a500a21b9414885a301ae1b0c29783cb0a4a14740e88eff0b8a319427e85cf1a8635e454b8d1e8b9f44f402486a51ac61a446ee449980a21b9414891631b1a355c69985c500921a446e6421b88161b0c36085a30dee10448b180d700a2086c2e78c370cee355c6a98d1b0ac616ec6308d5b039a33d47d992870eee32d43c6816f0932353c22f86b28cef035c8b1821b0b9e30dc20885a500a219dc2dd85c31b7e34bc2b1823b09fa447233bcc370096458c2d280d70d2634bc33b8251222a347c3bb92870f1a32c424c816f08be34ac359c44d215d1a4e61b841122c6014406b823b1d6a37346e185630b7a1acc6ee80251df5173e20587331875086e06b821b0b9e309c6118c41047a3ad22e7c5d10816458c2e7841100a20ab406b804b191a19dc3498c3700f6009435985630dde355a61bc41100a203f407c8d570ac63182349c6e322261a4a359cc611d6a31e233bc41100a234cc69b8563039a316a10dc5d122c6014415685c30436323433b8d1b1a7a1acc3528d1e8cef458c2e18411000230dc6b186a50cee350a61bc04b01ae03f461b910a800317442d18051004e13f42b1800119921a9431b8d74986f035c71444fd8b46014401284fd0c6e319210dd1630b8601441568c490d4a30ac19d821a8823458c2d285a301ae0144297852503a217f461b8c7d190230ec6138587082230bc24485c7184608f47e64411984e30ec1e483bf06361714611864b18820bac11e841099032a3c02880410a5e14946d7848a98fb32148b142418482486a632cc7319021a946324c37986e01b48b18c7d041e1ccc22a8fc2990b08243994c7d986e01b48b185d11f86106422a4c37a2c631f42e38fc3088211342d28051055a035c61b8587191a17543da90e3190a03f46a38fb31a35321661b916300a20ab47e1844d18fa171c6468c85123130de0288c8522c631f42e185c71f8611042268c3701ae36246a98d2f1b9208ec56a86832379323603683c907960efc68482551a1d32167e1844d1a0d31f67e184411d8130de7e180510dca47c4297851d0bfa11f405c91630082149429581d1088230dc76085c309ce4a8c030864101d130de8f884fb0882113402886e50a5e14742fe847d018202e48b180410a4a14ac0e88c3718fa170c27392a3038931f629283bf0b9e13540dc81c4986f458c2d180510d860f243608525077e14ac88685cb05de139c03390b502960892338c2430b5a03f43384a97858e1ec2105c6970d5e31241058c36951f0144019805f01011f1635786bb1af51ec611d80f70092484488547338b763b0237bd10d1d811bbe75a8dcc8ddb12e469e4637807a49aa2cbc69d0d2a3712208c2c7152d083e10481d10b460c6c69780510dca354c11d820e84371a5c62240559882308c1e483bf05d6309c11e8054841307442cb85da80ab0b1c547405180a2082402a825d03a2086c2d0831b1ace059c670816d214a32f210dc0510412015412e83c90a5e074402085a322c60c6c10c821b1ace059c670816d197a0334083909d233e42f431b89b486371b0c360908280a3082402a825d04c2014436186c103a230ec6158c2f0b9a160c2d0831a8413015420586c30a5e1b0429285a3221a12220f0c5cb0d11015610481e100aa10443548d3884171b0410546d38a4a07442d1851d0d8614bc1e58eff1a7a104434b8d388d67349c2088d390b1210d402591630082001c39880fd1a6e1ed43dd85c321c6) (ReplayFast.packedGroup 6 0x6400e834d07aa0fac1b683e9106203a443a80d1064a0bdc13f8f130e3e1d2436682d6869b06b464088a4863706b443e885b1932004c0ea801f03ae0074061880d0386049c4d087b684e73d146508272858b151c0d041ad8b02173c1f1857b0d161f743a183e507ce0f540e98019003e0c6c1d08155069a1ec42a6838f108e19fc09c8f7b058a0b1c0d6438f83a6074433f81391eee08c47bd434d869a19fc0e98ff31f06080409c882a869b209c33f81391f050c6e2c085cf07c615ec34587dd07ce074c18d838f09fa0d345718f7c869b0d5c1a68fe689fb402c1a68f82871f006400f81548637173c2c083e30af61a2c3ee83e503a613f41c787e3063621121c7c1d303a2211c33f838f1ff208c47e447e385ea0bdc3f044fd9e8a1d0c65a85cf0af60f941f3857f0026006400e80e90106178422584fc8fbb173c1f18013111622448478e3b111d1d0e2e783e70e860f944158829100220b41f1801f003205543f182f70fb91f8e1f383e3105e0e240e983ef1fce15ec7be900906ae312c80547439002173c1f28743003e173c1f1801907ce05541f2801d01d20f542bd85810d161f8c42c887b0fda0bdc068839707de3c2a3f1c1d30fc603443f482f71dc221523f4cf091e260d5c77547e383061fa43f1867f18e91d0e42983e307ca21cc438818307ce006400f815502721d0c38d8d608e870f8c1f2887307120c141e783d50eae1b443a183ef1ef92006462866320d621fc33488be8b9f32bc2e786bf11a9173e43685cf195e004c00e8c8d0382030c35f88831002208c4d0c0a90236314a436ccaf0d7e21b22e7c5cf07e232bc1cd89a1195e16042bd868b19721afc33f88909973074c0e88d631a2e08c469e4cb5874209ca4d0c6bf109d1f160e981d10f8a354c67d82371a351f160e981d113421f146864cb183a6074475b8de9046a3aaa657c1d503ae32641e648c5910619a44624cad847a38b256ac22f15a932a63498ca39c8208d47f3493581ea24d2650c01300323bf264cc013003200740c480c3008d32560ea81d71fe23f8c1e6408f802607540e8801d011e3fc2648c6231fe13236009801f0382049a645c1a30385321e3418c78990b198c193452589da1492409c013003a416462f80c69013202405688128137004c00e80c30532026a640c1890d7e41e263ec0771d7d31e61828cae98e7084485f4c69990e42a46f18dff01ee3a12632c67f12a531866308e1b1f0e05b47964c6198c2383c0b38f4a98c3058c0b08e5098b70bbc14b82e8988b00ac4b44015802a00340624c438aaa105c33c47bf8c421efa178c53b023a1cbc38987110f121e4c178846697632ec45c84c418b26424a5d8c1c1176130f6864871a986f19a42584351a0e60d441b04c23882e42625a3c285016a037c92e4b09961206a2206c5390242103230fc13b0c3d0d463c9871c869b0d441a68ff295c73e0c1a78f7895ab004c00c8080845b10b424b90fd04592a762f785c50b051bf607f86fd03312a5e01d881d08122a3e2cf86ca86ef10b485641b780ce06dc1bb909c935300dc84a4321806a100a112cf7106fe089218fc6c30d7e1644311431d80020c7467f8d13063e32b218ecccf063a0c8465c463b8b82099c31d49a18002092411e8cf692ef00041248255183d23461cf85648fa31b0435f8ede8f8b09241188d2e8f63209c41582f510511e1e2d591d68ed308c41238c228ea3000468d8cfb046a309a399c56f0d111cc693e8b708e5f04740ca46f783b60a9a082c3971531035e08280d68ddf00448a846ed8f261e1a359c3e30d651b561cd90be8da70f9484046bb87a6320a359c39b24c11ac61f083608d2343a43488245049208c47fb46918d2208cc6b946a7800a40a472146a5848e08c41248e3c8d470f2400082b68d273e847d7823b1c491a467f38237200919de17d81db1d5519c608e88688c4f00041e482b88b9f0e841f845b582da3cba168c30b05a11696641811d1a0516367158d408a5f047c8914525827e44aa28ec11b02f113f6321848c8973310c1f844ab84c60bb224cc6152519105629c8c3c8823185c362440d884a40b425843cb89ea01e40be43bf84fa2342191c76906450df630b87a686f70e6c281431b8cfe0e3c1008ff885fb0c2c1cd83e306f50bae29f91ca8583153c26f429b87ca43ca134c58d0535090629f854f0abd086e2da841482631cbc098420f83d2322c83a420b86d2480a104c56f0aee189a082c11f023626a206bca9d023a2682022c04501e610ec03d40558b16092439840518082000405386d4800301540008d9d22c6014415681051ad60cec6d486af0d32035a082c6a70d76035e6d685bd1b41021e015891680ab021c00080551b41021e2268fc280ab01540008d6b081a168c36086bf0cdd01560008051055a0cec6d4808722c601542e590f4810f458c02a85c1010d0156000916300a21b9402a8da10b761134857920b0bd1015602a800100a236b4156833b0d2e36a2043c0011b41015602882ad0676458c2e185bd0b92000406b8d4b1b0636a46938da11b4e16243e840018002168c36186c109ca1bdc2d1800109ca3b048f885a3000243c427280550822458c02886e50a4a14ac2e184dd010e36d46a78d2b1b76186411e867d15a9021e29285a300021394878852b22c6170c26e91f100aa104402886e5010e)) (q (ReplayFast.packedGroup 6 0x20440c1854d00ee1db43be843f09ea205a439c54f10e614642af48738df206fc41a887302722224099854f09c2137c2e48685117222ec0e9908e90e71be40df88350a9e15341f085150a6a157a438c8250a7622ea436c66909650ec61d886da90c7206427888108983435c26047818f022162430d0d11de643aa42dc3f3205e449403b8e6690b30fcc03b843e90ab125445548538a9a1db2427c4011ad22a3a376c76b115e22c482c886088cb1194256c6ed095920de29f855e900b19a420647ffa05a320a3d1c3f70ffd1dae3b587a3100a06fc4214805914e1e8e402876b1066154c29f83f707ea157c44c84fb037a226c4078549030214e43d183f70a7213dc3ff48058a7e41ac0df86630ed60fdc1f991cb09d213ec0e088371072201429c84ad0cfa152425f884b8f321e3a424c1bf038220123b5c76b0a7e21223fdc6631b2d1dbe3b784668a2b060c1fb83f50a2a1c8c0d4476b8ff61dac465854f0abe14f42a088c711762094401811d0a6a0fdc434879b8e221e4c27b84ae8ed71fec8e5854b0a6a231c27687f10ed61e6a424c7fb23951ffe08e84ae8ff713ec3ff87910ff613a4423c54b0fe21e8439186b0908b070440b476b8a96060c3b547fb917a232c42287fa8fff13ec274879b0ffe141c3f888bd108b14e440c81c111351ffe27d854d0ffd20c60e088188fff1e6c274818307ee0fd43f888bd11961e8c3fdc4e907ee12b42578663023a1b6c40c47f187ee0fcc09d84c0896b01d41c9817c896712cc28484b48fc30674793812c855f0abc2e747af8056257a3d6c02b130d0bfe142831105720bfc83b46df8e5a1b7c63c476b87ea0fdc3b5460b8c16014a032c06520c91eae82e8d308eeb16f41b98c4a84b700d422891d0806f00dc12d81288ee7186483b46938476091c7d6463f988a2dba303c55122fd17ee2fd811b023e27ca2fdc9cb023a2daa009c0131539176e00985da8bcb004c2fd45838026401a2bfc0130f5d15ee0098b16828f004c0a34575802618fa27ec0130ee50c36009830c87ab004c3d5438f802634521a6c0131579037600980dc857b004c5414245802645ea11cc0130ee907e600987ac83a7004c94e41d18026181a0d6c0132535030e0099178811f004c86a40538026160a010c0130041013640681f8803f014c8d64019a3d61b1a009c01f1142007c00c86bf002608bc2bd857503a6074406183ef0bca1a4200fc019009a06b400f87f08033235445281c1114a06b40098019071e023c009887905f21ffa00cc013047222941ea8019045e48bc15e83f107c60e344484239914a004c0e982390ea20fbc061423995aa004a0eac239048a388204dc541239500760b2816f1c2d004e3f08693069a07540e88013003e0adc3f881c10135004e349834d002622940e0808e80271a4c1a684fd002615fc2ba80c11921004e34984fd069a004c00e80c508f63fc23f0c8d5003e1fea349c84f003e1f821f6c3ed06a90af60e981d10d260af465141ed83da1e9a417c21301ca0bb22a1c5430d9520b632785ef0ca120ae19d81e290530c44938480180d620023c3c4350f0d0d8e2c985910d95056e008800d02b5044e1b783630225209e15682be90473d340b08e5290270fa41e0831318b520360008d188e5f14e43974415824210523bcc22b0ef1202606790a89003000490446d587c61b522c0c3bb0b011fb65d889de8fd3000467b47e38002307a3eec0011a191f160008cfa8f830fa458f47b787662cda186c55506191ec66b48e808ef3171c82545fb8f5617ea3a1c391152519be0008d5886bf16441af45cf80021f022c0c3c915190db61428eae86ab1afc1e642bd83a607440ebc6930462091c71a40c3992a06b2026c6171fe1007e026801f03aa07440398617057a4a3404d404d8026007402680c718be007c039404d803e01346b78072814b0f4414a404d802600640618081018606b41b6801f009a151c052404d818606b41b6801f009a0684052c3551962212a026c0c3035a0db400f81d303a2075c0e581c9190206d44258cb1014a03ac7198e23046601321b6c84905f6216a0ebc1ad003e072c0d6801f13163202026c019018648e4026412f89f61de200fc01f0382007c36d836d003e14fc00981d5003207440d081c1056e216c0618081109201d41cc82fb243a390200fc01f1142026c1ea401f81360f5482c809b03ae173c1aa85750026007c2c0880d10fa19d40978897024219a474d41d7a0b2026c29f86bf18be0d5433783d5112e216c40681d103ae0d041c3857b03a607542c083d30aa2157c27481c30df644ac08e88870d163a341ab8e9c8cdf004c00f812886ab0d5440445cf8a7e15d42c086150cea1b2a026c3a9009913f645083d583aa074415b81ac846f38dc11b8e60871f08bc0e986d307ca3fc464a91f30f890b561f582d486ab02a4055886286a70e74639434d818606b43f8431b89ee44aa139c0a90325030e139834d063606b406184f7112d030e0d68887113a004c00f80c306a620c40de812886a704541c3813902f21c0c38c8c9e818706b4443889d10b60e1c0e9801303a2007444b838f037a030c406818107a602a408e912b0b1e3a2c7468e8f06aa0d4c8338d04871f06b42ba858103ae074486181c303420d1c337836d902622821a6c31b04e606b41d2431b84e60e7418d81ad10b6) (ReplayFast.packedGroup 6 0x2b4c58d8bf303b602b475547df802e003409647db834a070427e82c91bbe00ac3dfcb8114ee30445d547a3834a070460547818036042493f44fd837606960ca8bd30a7e2f5482c81a50c2a126436580d50aa246fc6d284fc834b1e8c0e18bd30aa2065429f8bd50abe416416481a50f02079c073863d091a193c2238602834b06545e98bd505921e8c0d2476b9da61b3476b41a58aa214fc2af84e920b206945e18b0113d21ca41e987130e221bfc3a087930ed62eec5e587bf06c22d823dfc6c7211a19b433585fd03a60f541548d3504fe039c59a47a388ce06523d0c017084d1e6e86d8cf089fb115c86d84fc817702ec010418383ba077c0c14795823e05e23c7c65b216d183630e860d00a51e0e33f8b8c8f032b84580476f8cfe2eb236cc67f155106661e8819889eb14cc32f84a888ef033c23b44b9807644820c1c6d9030506960d280ad015626ea0d2cb13015227f20cacc0d034a06543b78c0e834b2d340ca8c0d05922f5c27a8a7b064a1c6c3808c0f0a7a07045068781014202a48df8619163906565eb8bf705921e0c27a8a7b0f1e2834055853b032a2d343ca8b1d25260bec3868ad70e32285464f8bae832b0f7406882f705f22c7456b8ddf175e04e40d2871b0e020654396811517060e840f484b88f072fdc60682c909ea29ec3c18b4d0f1e2834055853b0f2a2c7406492930e1a1c4c38c86ff0e4a327c3b580cf175e2fac50a8ad700ea303c31e8de90c9e114c3a64795981e099631e864d04ca193a3c7c1c118191e0e192871b0e02070450680ab0f031cbc601477f811608fa2b6c6c12181060e0c1856c8db3060c36c46d783061b5a3b7c76f0efb18f437c90b90c0d1dbe2a8876e8c13437c37942658bfa00242c88c57050a44a4369860904ca170447980530d82082a3b7c63d1936193c03286068e471c8c379476d84fe0bdc15444f5837e3032178c0ab092a13d4178476b80ee3ba2391cf6f21bd1c2e1d081e48ddb19fc52546d58d6642ac36a4647848a0bfa164c98312fe0b2482c8980859324ac4ae898312fe423c83581bf0bfa198c47f83e10a9a260462f89710dda23b41e980af0e521c3438987110e321f543a087590e4a0b2449b846f12a228541bd89151ec62512164c27f25160aa448a82c91bbe191c36746ed838225fa374cad908dd191e33f89508be3104430b8c250cd60f542f285d70c8d145614287be89e30a64277c4011ad2167c36243f78b3e10021f9c5dd0ca1060e0c188c103060fcc1fb8539023a1ff401588810f36109225fc717084912ce2f8908c895f0c141c5813688db105c22b8cd887e7060c1f984f7118110fe0d7848c817b155c0c48457188614cc1fd84a501b902de05b80bd00410fce236818307e60e5c25743f38306227c0c1843f107e23041f9811f095f220401587fc87e7060c46b83f30a9a060c3c787970e321c2c237817d111a1ff4192807510ee2854426443f830610fa256c48509cd11b60c1881e87e70fcc25944678a8e2a5c162803f019610242cd901488cb05f466984ae887f06ec44f43f5840204621f9c6630db50d8608f886c83070fd40c1876b07ee0fcc21f88931136203c2a481bd10660f8409d84f109820d8221fc3f510920f8423283f5087e060c3b5813b03521c743cf87f10382218a232c3f5030620c221fc1830a92153440c81bb10710fd61fa843f112a229c62f88a2887f10fc1fa876b037e119c279867d0a920fdc1f984bf0f421c8c423884318be1192233c67d07ee22a441a84ef07c204ec29344658d62210221fc3f5030622d40c188cb18be23221fac1810a760fd421f81810a7606fc23243f589e60fd2232c1830ed6224c44d84ef07eb0fdc1f983f50a9219f4374443f83061dac4568839087e1fe20c1c467095a14ec0c08465030613a41fb83f50fee11b408e87df095e214c3c744ad88ce11940c184e907ee1fd43fb8539023a12bc3cb87170d76200c14c87e488db06fc28a446788ca1db43ed44658a2a060c274876f08da12b423288b310b21dfc3c8877d0f451196256846d0a2a060c274846510b21dfc3c2884507ea02ac29d846688cb11b428a84650dda1e540e0877d10491bb6256846d030613a43c044ad88da1dbc3b588a9115622c4232c537030613a41fb83f5211e41ac2fe866308c911b63b7876b08da22bc24a88b888db1dac3b787830a2a11b424a88bb0382416440a88650efa40b435d446d8ede060c274876b07ee0fd445488b10dda14dc847906b015a17f433184ad08d91e8e0e088148f072154459476f8ede230c3b78c5f118d1dbe3b7877d0f2e1c5c385818309d21e0c08e84250d761cbc6db88d9110a21bc0508c7110a11e0e3cb87170ede317c14c86bb10d51df629c818309d21e8a3b7c76d1042317c412476d838214560c188990ed613a445385150762203a28ac3f70a72047425787970e2e1aec42e90591145060e0c186f9112a14543b584f9112510fe24a854d087d14563b588930a2a12543f945158fe61dac42d8892887f14ec21f418390e6153c3b581c10306157c29f8803092a22c20c1c87307ee0fd40c181bf0fb61f7c0c0853b0a9a0f843b685150e1a04e439687ef06f61faa0c1c8730a9e06fc0c1443f87ee0fd40c080ab0edd060e41b845f10e20fdc1fa8183030202ac23387830eda153442141838ed60fdc1f983f51092))) (q (q (ReplayFast.packedGroup 6 0x21f677c887d22b5224e2a3928d0c0a222212bc89304ae28aa48ac63d19bd22ce05588b29217087c3f748ff885e40da43bca9110ee3ff247bc1ef197d020602e80808367062c0d948f38f3a193a271c4e309bd16d62da8e1c91db184432848eb85ee450a46dc27f05ea48b246cc093004107860f08d30844b089417e42719b6609c246bc0ab01522ba246ac5590aca1de48bf48b19162320a1a2c3a106891e0e33e878288b30a1c22c4323860a0f5c19147b7819e1eda218ce691e8210c472e48cb820e443a00ecd41003a3ca40b48e089193170c0294685870a164c34246838a921a0a35ec2430d79231e1f0867d0c3d231619e82c491330f4c44c4795911a04fc27687948a13046c0bc85090dc1230e28284e08a13142438141218cd20484212908924cd199623786e922461c6c34c866491831a7c7df48bf82720e4418d480589e62ffa3abc017001a3e9a332c757104d0b761e682dd070917b6276912a828b051486b8664882b17b4816841489d71284275880486870e741a1406580ca123a45ed1c9186922ae30986508cf7153433d48138cd6074a1aacd69219a194219ac30507b63472198c0af1aee1ca218bd06b211e166429f86bf07ca0a1462b814306aa00640e083310c1a15d436988ab042a0c5c00882c31099086610c81ac81a70cd406947bf850a0fa43df474781ce204a370c7470e59142628486e0917704fc09d8a46917322d44e6811f13f522d608d811d16e522c6458870c9167253c0548af091631e64912474782361d1a0d0c57b034122be09f813b14851a0e09f868324491e5665d879481c30fac0c5828501c122b61ce8d30907b0e6c91947a980ea363a323c13f027623da1a0c39712790bfe185839d03d20d0441e8fe481c303842b68613048a08e43d442e9908604b2070c28507d6062483b82b90c4e02d432383cd05d2038417f48aba2521b4c40b821f0c191e561c4879491530e441e78305023e376a453c72d123d229601e82748def0bec37b48a38742315a450c3e92221227e46d80af11e90df647180ad136109ae0008646820b0e6408241f398ae0f94142841106fa185c0f980d304d619420f9c61703e522769488420913704e41c88b0891331ca40578c208e2b060438a9292912f0e341fa4205840a41843e6489583460712449c0ad1efd20a60a88829071d14761cb851c813f447c04f404d8b3a013243ed18310f9209e1e8882686c313dc1b0489187c644423c3c24f0f0d22361ed888c888b1114892488f80b248ba400c0a710010d4e1f48352911b04fc643488b813a0a3a33dc3e1082e155438c87d5035606a4067813318aa456c317867b09cd22260d686c6910f19b433583d5061922160578922910704745af488181421cba43fcb3905ee2c1243ed139002521ee01a82748c8f0a1432341438012050c86c4259806600c4653825890f300d42044637925e030431b483f907e309a43bcf0f01e6391242fc22720aa4ab2415c619083d1086327864d091a164420b84210bcd1a1634286871055138e42f84e28b6f17bc2dd85b690eb01648dc47c38c4e1f0c1f8487387c615b2438c62d062921be20b84e690db4a5c3624647843a191c96183cc902f0a1440b404f8012013c0a1c5fd0285191e189821f0c8d0a6e10e829a90d719a453a482b86ce20aa432cf1501da3b1a2f5c5730bd5218e78a900101e2394242fc4a30d15217605d819d1053052c414485b84ea44dc8504817a0ee205c15c485990be0aea42ace671da203dc8064853800a214c72882351fe9214e12590fa85cf3c44173485180c6016413c484d850a406483b48499b0e33b40b981711c11211e722816b1c2d211607381c4908706348534841802a48a241cc075107120fe4bb8c3a907332943528cad1c4120d60ce8c6090633d5473381611f2118de15b88310c6d20ce4058f6f025920c615d859d056d027e01080bb013d20ae61f8052904f0c1408d8e7e8e7306c439c4825806a1152410c3d5084245fa1a7c34f12151ec62e485bd08a9167e200859f0f6112ce259808e903f3f0c15f48198a32128c36387db21190fb614283ec902f00e48904815817e304c41347eb829e1faa408c03522d111fe23f84ca8fd703743f5480f831a30a23f5c7eb017200822b3c56711d6046c4a1480388aa1ff62ca8408817b151405e47f980c242723fbced71cde03ac79147f587220e5c5aa47f3a28e2d9a3f8c39115491fbe18583848fd71fac010429d853a11f2199c00106651fae88f845883d70a140f547e58946198205dc0b501751f6e30e86748f7f0c441aa47a3850a0ada288c3a110cd13f6380872e82bb05740ca87a3034a151c7e981c105921f6c56982fb163505760ca87a3034a151c84686db1fa6317c0e082c902ba315c3f981950f4606940ae8c570db6151c7e98c5f03820b2416285110fd505760ca87a3034a151c7e98c5f038213f416487bf0fca067426b903f182e05740ab8a77169203443f847e58f7e06540d287a30db6151c7e98c5f03820b24162851100561f923dfc1950f4606942a3908d0c0a1b6c7e98c5f038213f40c486bf1bbe1fd481f916d0fde13fc3df47f5832a1e8c36d8c5f01960b123dfcddf0d1a404c2ec81ad0f7d1fce41587db02ba00ac5c08ad31636076c84247f19dc63bac0b08dfa8fdf0fbc1d092828fd70cf43ed87e59702) (ReplayFast.packedGroup 6 0x14ec055811b07a20b5478885610396033c0378ddf054a060c04881008307355457289451529024624a82950e1a1d1429d80ab134e01d454a8a8b15820f7c13f82d70336105c31785fd1d624232037c3d1052a1c343a287130a7602ac08d88d316a22c841ef82f704fe066c47589a70fae1c5419882d30bfe16cc037846106120c1c048818285df0f5c10183d102360b541778359072e301c0958a7d0c5a13dc7ac8f4708d703f42d2435983960b5430b841110ce21b41ac42ef83960f5c10183d1052a1c443ac82d50aae0bbc5d98a7d104d0bbe1e882950e221d647e9841110ce14643318dcf070e209c5d282f106362e5c099886e84070b544f58a1105de185c20882cb140604ac433886d09ee0d644ee8dcf050219fc101435998fe0f9c0c5856102a2377c071865101a608a434242ef88be0f5c16a81a3131a032405682ef1bbe286c152867685df0f5c4c680ad079e117c06483e705aa2774182838907b612fc4e388670b0a039c799863d03ce0bbc09989f503fe1e7413e849506b219243b085fd0f0a1b44289850d08d512fe1ed8305079e0bdc13f8c5d24da19fc2fe8dd51d890f5e1eb88ef05aa251c4bc83f5897e1e5c1b043d78376257a16ac02b05aa261c62f83ca85ab0b541e589870be2167a16ac9730f5e0f9c1eb839b1e2215840a8926105aa038c6ef8f7087af1ebc0dd88ef125a1ca4386875f0e8a254c1c883cb0c360f5c4a98867074231941fa891687af06ec1f381330d1e033c1eb8511122d186e4a9893918ca2422305c61b0c1525ae44b8a9e92c33e1c72881692041090e1218ffb046a3f3a121c24f04863e8a2fac5f508f9255648c842d1ce10e560028e01072a38e248cc43111fe10dc2158e6091ff10ec21c88fe886310c47a0843d086640c2481c34706160ea2478c42308361402468c4cb1d75206645d813914d1150e7e18d6521be100c836854281632fe45e380b1037e29b40e08bf107c2153450084f7023a226c1bd8ba081632f1c5fc88f1026606fc536813b02722fd45d0854f07c62ff429f906b211a16640588675062e206432a865909ce0e14468837e91e324745e38bf9037e07045368a011ac20f4438d870119062fc2425c84b2449142648e811f14090f2e4c283cb120606fc4b043cb931225844de89850a9a0f2c164813b072e19f427981c10a1223c21e5c985137226f4608895512f60f8c1cb811b07a226142a7906b0a7e42342cc8319084a04dc18d808d0cea4a5c38883030266023c251870706fe13841cf84fb12320f2c4b549bd8a9a0f844de8955137e25ec478811d13cd26fe4c281c112c126f64b089bb86f624724dcc1c111e1207e6b4881e936700ac496498d936626e44c681bf137926e64dc89be835315341f08d29035126e60d189c1038626ec4de8a21118e26e24e0ca2b138226f42a7853f0abe13ec1aa4a2b98be2702510c1bf1319286e4d581bb1441066e1e9819b0551199e08d8e7b0ccd28366d286f293fb251c1c989168b6b27f42da817302e238124fece191f1205bc7954653831a194c1a643c7827604fc5274047808e4b0c0a04145954e2b1c0a28a1a82830f1c00485fd02811e062a3908d0c0a1e04162809513f91e062a3908d0c0a1afc1f7878113fa0a3c007812c93fb0fbc2a386c7211a16640c480190ce927560dd890112a6251c2a686e998ca1ba24e8c1910395199e182811b0ccd270e2ca859b0ca117e675991608be7098c040457d8d7e1bec1f58553031614fc185857d0aee17cc2fc86890d9614cc8aa84a906fe1fbc00b839d0451242e1f486871215252635d87110f26365a48ecb85123a28fc0df8b64923b2d944a4891d13a2270c08e8b7c9387153448e89d113861c3438887190e0e327c61a8b59164e2df450a84f71b6e2a824e1c86917122ddc14c8aed04e70f4c139491d970a07045b244ab89c618e43a541ab93c21fb438e89d513ba416462f81bf11c603244c883e10a9a0c940d589c3019e315c31e8c69095624724f9c9f30492093c61349f39876091c6a948b5916a27924f4c0e7038508e62fe8613001208e21e5c39907950eee1dd837e93cf13dc44d49258e42153449243518a9604ec276861f06a21a6c58449a78a7602ac37e47718b221dc2361c6c10d86014a4cfc9e7133e02b44d349e7815202ac54449df8c32304a240c481099521ae4358a4093b3390480080f91d7126c60798f0a93432c0c690895e9317218c07a80fd1bf9260e56886691545260688f80bb056d20be135863d01ca20bc48e497f8d52414a4bbc5510a650af60798e2485373f4c03940bf80fa09d205cc62703160fa41429077079a02fc05c8311057a0a6c010497188ae47f2364c6c90ad909ae0c4897084730a141f4856d047209aa4b8cb470c7a09ae14283e90ada420410f826b048a0ae24aec39718f90ca60ed86f7054617f41da83290d89254663d8afc928b02a433b4199a11648a2080c1010331250e02d815686fb22cc1be48ed8bbe23b20cfc19f0ca108f67b48f67047a3dca441c883127b046c08f89e691b70fa448e40d38782034a198c3d306610f5e1eb88da926f14e46a448d5989a2352495c549250120a61f588288f7f06343df43ed83160fb222cc0b908b11f863f0812a895b155425644b38a3612ca3c0c18d0f01006636080189247317c277437d86fa276248fc0af1241)) (q (ReplayFast.packedGroup 6 0xb2c627832702621d52011c1bb10360f3c01186f705520aac0ee867f022e1d544548a028047317c0dd89ff0e761d7c011413187b61d9a011c1bb04062234504400b879e0e2460282c718be1afc4cd8189251a1b6c2fe8605001640fc92c8023146a025413f82f70eda0f3439d83ef1a7e2d12011c99b0db6198c0c48c5f079e0e2418286bf07ca0f3413e828b018e008c098873f0eb20c9c08f8a708263266c94685fd10760f3c37b82a90cfe045c3aa88a914e1045e1ed8389060a1f543af876718f20d6c2878185030e04f436786d70261002e4cd86db0cc64a342fe8189079e0e241828c050d7e0b1408a8117064e1d543ad875d0ebe1d0438486f714361db451a83e5079a09f41ed895d0cfe0aac3b38a6118f20d6c0ef85e1027a002c63742938322071460282c705262d5c62f88b3017a2eac20a8ba4852730141638c5f05262bac58a80a50e1a1d7c05e888d16350a4e602829318be2dd439487110e0e36f43a180bd17010a4e1e98c0518be064405780c903020c1408d86670326419c0958e8f05260f6c1db42c798be254c4b989d5128e23bc182838902360f4429d90e70e221d641938663082224b44548978823330142d7846b0232153416389530dd2251a163c4e3023213c416383870a0a153423787210fb21c74383813907c2304433f8d2d095514165968b57174a0c9438d879106c113c628284f112a514162a6846f0e3a1d8c09c8c110cfe25ac59244f1965a2aac5ab8ba5064a047c27b84bf8e3a1c1c6db42c78232138c62f886718d64a3436d89d50bfa198c25f8b9f165a2bd45ab8ba5064a0bdc0568397023e30f208cc4e307c21534015897912a624e409c846f0e3a1c843b187d918ca13dc1c8889702321b3c043862f058e0e8466385052005138e2a681a318ae07141c386db0cc6138c01583a1010e25e44a98c6509ee04e423781a90e3a1d8c36e86bd0231138e0f981a3038a2754946860f0bfa1b6c62b838718be0e9c33a8dcf0cae0f842a684bf16ae2e9408f84f7118e2c245d581330c7a155466388c2897f0f842a6846f182219fc38d872116ea2bac3c287d9015a3144255c6cf0c7e18bc663446b9766261c0158c11170d10c6218891911fe255472f4461903222ec5ce44598ae61cca21fc66918110f5e361828c87930e5c1cc8a9e86cf1fa43e2823b0fc50d6648e8a2303b628c219ac7e5062a055a198c53d08ae25da070c0e103950ca605e81a4815f319c4b980af11dd088614882210ce602a44f84309861205bc0b28de686133a240b48de4860f1afc5ee42f1891a06d410242ef8336254405489e485cf220c49e89c8859b247408d85088443066c3394205887e08841e480bd0c0e155c0c581bf0d1e06f475884890e9614a425682050b7a12cc27d8bc113de258c5e482f117a108163278557017a1d2c27d8585040a06fc151c4f117b90a8613a827b06e20a82110cec10442062c1e680bd0aae06fc151855d091a12240d78529095a1974166836705cd0b360c583cd017a0a8c24681af0aba155c2448529095a197427d81bd037e088416686fb05cf1a2c2de82d58c9e2f72166c0bd0c0e0b342f58400859b04ac32e855720c202f430388290d0e014c5ee82d512962d7409582cd020a177c32742cd8c5a0b343f9902485ab04ac1cb82a505aa01dc16680351ca10b56316812b0bf61cc47a742cd892a01dc45a80351c150a96316812b0ace440c7a742a3891a06bc3a54281845e1dfa110c0bd0c0e14fc2ab855f211a13ec6b441fb8d8e423400c87da817b02f4037846719d601ba05ec06f037607ec05e86bf17b507ee03781bb07622f6a0a7c1fb0ca10526308882103a101be1eb8149142201bc15189fe829301bc1eb82d5050205245fd8b7500e60d645cf84af17dd0526140814f054a0f5c16a8299170e046c0a480730c32235440a812b1052316479e41498502072c1eb814913be01ca0a4c3e707ae155c0a4868f00e6377c905882b0c72121c28284e2829305243f5414f8b0a039c14282e70292053c22c822100410a9614083d705aa0a645c3811b07a229f4316812b180e0e5c27b846b1eb10a0603783d7050202a4152428180de0f5c14082a596422c54151cc5f00e50a061eb828100e60f5c16a8c4d18be2e1c5a882f7189a0f4c0c0811b03261c3438987450e82072c1f38c5f16a209fc1ef876705462d140ed8bb315b615840a8839f0f6d0a061e9818100de0f5c16a8bfb16ea046c0c9870d0e261c443a087590502072c1948ac91bbe2e7c182838907b61d9c68e827f16850a0616a8b7507ae0bdc5e28b431e22315c5cf8387066901be1eb806f00e5066e05580ad131902461e0831105720aec01c80dc80df0f5c16a806f139e2e1c048835916c605d630b8b7b05020bc420f863e81230b544e783d715d60f4c0488b571e2215840e58b25019e0bdc4d38ddf00ea2a7a048c2d516c60b544e7845f07ae2bac394870d0ebe03240558867070e024433f890881232bac4e78b2505ee04ac6478b7a80df080c177806f08be0f5c06480ab0122046c16a82cc81230f5c1e882950e221c1c08d8557092a066c0e5809101fa219c1c3817502fa04cc27482a505af105c25542a5961a0bdc59e419b8b0a072c62b863d11e6079a048c11b012104061c388668123117c1eb80c901560b546cf406f88be0f5c17780c90406) (q (ReplayFast.packedGroup 6 0x77452f811d0d7628a414c8a5d10d223e2068c06f03be03440df906b0cc61c443c9808903ba365c52f412386f6065a068c1df01a21c3438c8d610266048c64f8196824701bc835866b0cc6423c04481dd05fa1acc2e581d30c1a2f944a48b0e81a301bc0ef908f20d6166406887110e0e1c3438c86b1193e2db40cb891d1bbe2a6c1cc9297058e19d418986570245077e0ef80d10e221c1c3868719011207745b88a6517ce25b408e84f71b6e2b1445183251681077e0df806e830f07a46e040d180de02240ee87110eb203440cb84af032e02240ee88270cc641ac5f340d180de06fc0688a6300de0c6416380d10e221c1c386871907962f941cb832509ee2cfc0be84b5142a2b0a068c0d100de0c64388870701120b1c095818717ce18b41cb873109ee3d3c1cf8ac5096a25b20c3c319011204ac03782c7211e41ac82c8c5f0a7e183c30292970cea023c1898657072e048c28081df01923a7434f8e94824701bc6ef908f0c1e179c29f8605011e0f8c2a791cb09d205e409984e7070a46342b240d1832e0c1404481dd07a20c64388875900de0e2c25782c705562f9a037c08902462dbc068870d03fe1c643af8197193e223403740d192d202240ee812316de0f44068818683ff25a404481dd02462dbc08d87110e0e377c5608be30969048e1bd800a81ff0b0c42b406f97d201bc53040d1852a2fb462f8be0811303440e0896900e6022462f8bec81a32ef404481bd14a625641f080ff16660344192871f0e92048c31788eb06b5048e0de84570aa2123c103872281ff2ef4044818901fe0cc435f8bc081ff2ef404486f9037a294c07f863d177d03fe295849f0a9a13a422b85510a8a0624303848f0816132c067815d0e4a04ec2604089864602242a08501239502261d9808906462efc843895916662edc2a08bc120b2423483581bd15f617f43078a53015a0bdc13f832501a21c6c38f873d0dfe1d243b682a701fe23ac16983cf03b201b403a862f03fe2d7455888930cd617641868277182e2312044c323037a0c8c1d98bbf12b20ebc31e854114a615341f08bc1211a41ac8e5860f177213a42808089032e439409c852f113606a45ae811500da01d4449866b058a2ac410a830d225a176409140899772423430786050d7e0f842a6863d031202245ae92970cea0e5c08f808f09462c2409984ad1139022635f818911262284485821f0d0e04cc0448353070e2ac403a81a887670704191c969177a30145f08bed0016151c6358ddf161a02b419143afa0b22f021c6c38d0d561a544bf438d871a416c34f9050871b1a7435a905686bb0d7434a86a91ec10d767af869d1ec90d6e5e08afb065341645df43238c7e0c644b48291158248ac17d81db0cee135c917908485db1ac40ca42cb96d210945ef42c7838217ea15dc4ed023a364c64142ab990a41aa154c51921d90a4e470819b1399057e46b815e84af095c44f88fa8517066c4fd80a916210a261848e94844b04ec09c8aa884430e4c1c68b5484072adc1c98b6284030b2c6de89ce83bf08844db41dd93ee07744c981df0402065c4f189f513f241644c68c5f1bbe239c0648221134a022c03a8de8840327d44fc9059131a077c1f0867f0722327c09c871b0e3a317c39e8763211e08841ae85fd076a0ebc15441df93f227d44f188e713ee41644c682f705f627144d28ddf1146065c60889ca83bb27d40df89e2832f2e2c4a68b971736065c4eb81bf148a07745778b9918be2e5406487290e1a1c6419287251656033c31e88090c9e18ec17641dd972e2e6c82c8b98832f2e2c0e08b96830f01cc4b4418593aa04da0c0c30b07c6089209bc1c50396335409b839b001504de4c38cd5070e23bc4a38c0500160e7c48b89790236317c4b9853b07a2065c38887590e1a1d14334812109ee13ac09b832b125a169416483b5076607cc11a82470ac2318c49c413d826605442f68194823310fc48e40878402021a08bc9ab05f2271a005c00b12be002c08c802b14ae2e3c5b183290f2a2f3204ec09d0799021e34187651925002e08c800b176629fc4c38c050f5a2e1c18281bb14220f4408d818107b6021c5a88117076e419c0c98869014202a45fd87731641045e60287ad170e261c043896716a1021e1ed8389060a06ec50883d102363014043811704fa04f40c9870d0ebe22340bac0bd181904f659080a101560aec8488bfa822f0f4418283db010e2c840c083b70646419c0ec819310d202846368bfa810f0604054827f1af9002e08c8c05001600ac4bc8953120206ec477811d010e26cc35d870d0f321a0c05e82c8810f0f9c0dd818b0056254c2088617184a07cc3e188670cd6319449c828907420cf4029808710be248c2eb82011a9a170c79f400b980a04640058c6b08223f4c3318535022e04f44cd8131147904f663582c718be04f405789ff1406080c3ca8a08827b3f4c29a84110cc6317c098817516e904c64668826822f30140058c6b1fa614d4208866318be04641638a4d173e2d5c4ee8ba5014a046c388879320e602f45d5400b82320a4c011800b149a06ec4ee4023945e06ec4c6400b82320a4c0578c05058e317c011800a815f28f40dd89ce804702bc05681bb14d5002e1498c0502320b1c62f800b03760324011827d04fe2b7c4e3402383760f3c1c48305004617f436286630256) (ReplayFast.packedGroup 6 0x4e40c185070cc9060e1cb81310dc21a6436f4171829a13ec2004127850a0f941e64077831a0cc2028c07700dd01062d180411f8601442208127011105ae253857482cf060c11a4127a24e472a053c98b10c626c4720405180823f0c220805104ba168c272806b1002029c093816705ba262c8cf884882cf049c05380a11f861104028825d0b4613944b0816705a639020b3c0fd200605a47be4127814e3f0c22085a309ca059c149812710ee05c40b9919f1c1d059e0538fc30882168c272829310ee05c40b58173059e467c0b382d981ea37e2149c2d9014f014412e85a309ca31a405381b7836e27620efc849052606de0ef8fca814f01040538fc30b461394220805104ba0bd40db8293852603f407b88b685270bac0b8829285d7383c07d8de4836f010405385a309ca014412e8fc308820bd408a81b7024e03f407d8def02d60baa17ac84902ce06de0d781b722663e9419942d98082168c16c84088307060c2da42d980d6010404980210002029c7e1844100a209742d184e508f20b640c182f50b690b4e0008041014e3f0c220805104ba168c272806b131637ac0498021081211e417a82d304690bd6087848485d701047e184410b461394028806b10020bac6f28de7035e105c89d42eb85b2381416ec1af225e0b7c64442d98126168c8f782d3935207a43a742939fae21520d9c5bf0902109a0afc15f052501a603481b31aba3a0a167ce091c1e03d46fb42c7906631a215ccab305f62bf202bc05719550a3677281651dd90a1e17c8b38846b16d4411816502d2382a0b3c84702e6059c7c04127824e05cc87f42239062088c0b2816f1c35088e7aa8f2d02d2383a0f9c87d0aea3be20ecca19118e2ad20c9ce49046a3fba0c1c16302d6059c7084175872e247209ec3e11839049e733816b1c35040629f809881b7166c878404f82f60f4408d81910986064c388870701920e5c01581cb02563a440278e9b0cd21aac00584b5073e2b32027c191005604ac0bd811b0192130c0e583971d220fbc6298e8f009e0f440c987110e0e257403787590cc64a5c195832703b20c0c005839f030646342ee828d0caa3a7434f851d02fa04cc07e82dd0ed502e617d8b208123064404880a5038902460bd8c5f0322071405c802b1bbe0f244338adb00ea186462f83d1012204f460340a5814a185c06d80751bbe2b6a06dc0a50c2e05ec08d810121ce1c4438380db02fa13cc0ba40a582f6046c08090e70e221c1c05280db02fa02f440241018a6a14ec093409187c602f434780910201049e7e98bfa820315641cf862703160f8c08d868f0ca235141c284590b7a490c2f284110cb6065432684f3090605f429987050a6a1c0487340db83220402052cddf00ea062c1f1817b07a2046c015819107922b2429d80a50e221d6406d8287024e0cac0ec82bf018b00ec06241278cd22b3206dc62704460ae205cc18b07c605ec08d802b03220a140f982c710e60f2405c80db0d02049a06dc2850c2608e406d8c5a824f0a1483b86270572205c66082c300721f040938e0a8173186405c42c7908a0b3a0bdc9d1005606441638a3d07ce2e1c0398c5f00162dd46ef853b153e0f2403a80bd0ab22e04279867d05962bac1e9929305f61c444d38707019e0b640bd42cb8822080409584ff252e46c47ae42c783222252155c9c308110a9e51388c715fd09ce0ff900a83a3184413981d0852b393c7c281611e910776346878303b909ce3618f04840b1cb408d8d0283ff3b3407d902683bf03f407b8ec683bb409c07e8e5a83730e643f841b381e603bc6f5419790ca061607a80fb1d0501e603c806e829b1154218806e826f270c203412388ce025600583eb012a005c006814d071d025622b8dcb0a8e062c04c80950aae1e6a04ac0991b96023494b800b2362372c1f5854703161afc0d98123037214cc86d84a902160444162892f079a0e1416d80948247148409180b7033a48ea091c6150a45034632c86c8813300ac044c95f00160dec4af8137030a06ec4808c051bbe245c4c385471fa648ac9468605128e24b40ed808918ae02640c486db0d7e0f842a689fd0c7a4a5c0e9865712f213dc08f88c71612057409984ad08410266047837306e216f4343823d02760b22044c185026e30146ef8917128e261c2a38fd3125a48ac49c878105ea43e2037c06f178201bc0688bbb177202240ee8099032e048c57d83d321ca1492091c06f06522ef204cc06f177a0d6c037812314a602240ee8bb9177a03445dd84eb16ba1afc37d830b09da04741f585530a72256414892930e1a1c443cc8707125636dc0998ab103720e742d480990afa0a3a068c06f177a077c29f86bf0246294c0c5835b177e07fc139906b01a219b43358481036a0f541024273811201bc0ee8bb912b214e494987110f260d845ae41ff80de0bac5de41df80de2f02091c06f0112322a068c88720d501be03781bf03be034462f81ff079503460ff812301a202240ee82cb0a761cb449f41ff80de077c09180d101120774163886904e60b2c14c8b0b084a2b9a0efc0d1011207740ef842517cd077e5b8812383be07fc1f0854d0112077414a811d13ce048a14ac06f01a202240ee829517be1ca4585905917c90a5662f8be483ff077c5f380d101120774641811d06f6065c1d6854d13cd077e53280d10112))))) (q (q (q (ReplayFast.packedGroup 6 0xf440174055806231fc018802d00aa2f72070c0c1006200b40708abb0a7e0fb402a80d381a61b2a02ac05507d90386060805b006200b40b18a8501c2268c08e80a90b1e1c443838abb09ee038c54c8105082a05f40d2824100a1038e1f5818b06160a4c68881ad043e079a070c1bd01832684018802d01c22f6202dc03100b631fc5e7405b956a0bec57f40558c3a1d1a018c70f12660a1c0189059157500c63878933050e416417c8b3a805f13dc2d2402d84420ea40dc80310e1e0a1c016802f196e1cdc02d81a50d1a19f478c80f5204d00be01680310e1e0884071805501da03040de922f005e106c11a40ed89f61ce2071c02d006224cc387822101c636bc4478f3901820afc27d8417104a16dc178402d80620a1c38781b9075208841d9802d0f8e016c0d2868d0cfa409a060c1b907520694346867d03fd016e2a884fb05ad015634783db199500c60188d5105660a140b140318386430c0188163183218f40728c9d03720ea411081b703ba11b4786403180aa00c40e18285218606e41d4822101da039464e81b71ca203048b88f4b18c205bc0ac84fb204100c60dc83a9006200b202ac0731aa20722016c02d037206da016c02d00b601540c2416b869a0cc40b58606830b1be40164055805a088402d844d103a194402a828680b71f9c4d0405584421df40b1829917b900c6110844f01ea015444780311e2d015607d80311d9100b60dc8221005a13a401883b3036e45c40b381af02b2454c3fe82de806303d407d8055030a36bc0188e9102ca3a840d78cb680ab223c917805b23320a32016c0f501f60884016844f1e2e223c764402d81fa08841d981b71ca645c4705844d088247c440e8e551c9e389472b802d0492015485882688443022c110805103720ea40db8e5100de02c44e1907c844308840b18287050a06e404580c10566070a060c637018206da110c08b037208841d491e7036d08861108f01126508860dc808b04420e8c30c881507660ccc0288e510506393a199c48723c6192a141c32923a23952110c283241616ec2f383a906bd06761108aa507122a62076c1c907663c540768ec70116070c0ce8f4b1fb63e1c0b2902108a613ec811868d0d3a409a16cc2d91c350896036822501320ccc053825115560e2454f4333884a089611280f101fa0ccc0788376844b014403683b3037e03c407e84fb0d1a05647918eef0cfa01d41128a1e87670ea40dc80a686ef01b454880fd0d561a7c7908f230f62312a199cf1d06660c8c78d91e31e3d0c9e4c682fb1355096e4098292806700bc01988de846b154433c924b2211073632e868882c72ae417d8b048167001c7da88c10166388c0038fb502e63ebc0b78f35039a3edc3578162839b02cc71180071f6a05cc7d781691ed207343ba8fbc839b001c3558fb4816702cc00384510e4d058e7ea8fbc81ff06f404c40b3800e3ed40598fb1064e001202bc5b900ad02ce00280071f6a0c0c0598fb680f70aa4160404b833a03fa003c42b1c46096c00281631f6e001c77a80f306ee10ba003c25b085e058c7db842b000e3294117822b0852241c80d8e2304b6001402583b3046a1dda003c25b085e01ec75583c91f3e10ac711842904b600140b18fb70b56012c40e8fb90b0e0f3c00387b5076a3eea03dc3c91f3e10ac7118429000a096c0b18fb701f200942208fb10b56012c0e6807b1f761b8c1dac22b05ca18cc87182a106de0ed45a78fbe879310ac711800504b6058c7db85ad009210b475580f9004a01ec373916708821e343dd8fb107920f3c0e684630b123bec7dd8fb91f7a3efc061c5ef018510b612d842d085f11047d8442d8856058c71180491f6e16b412d881d1f72161c1e791350f6910ae227825a88533ebc0b186b71f6d109604c83a684b7058c7db825b1c460c34002425b82c63edc00283291f6245cc39a8fbd0d2e3efa0b1c16304b6388a0b1c163000908d63c68075076d058e0b18fb1089a0caa0b1d1cf1ed2109402f91cf1ed2111c2148593046a3ebc0b1856b1e6910a67de87350d2a3efa212ce2302c246a479a44219cee411c195903a8827070404442bd800a036415e8ef68823366c391417b89e61ea2011c11b004502be0bd80ae87b713ec20b8f6a877f1cdc24684490e990c1686d888b003109fe53a8a7104fe28b482c8a7284ff29d4182827f11fa0bdc52a8a71211e17f40e089971132299c62f8a72860b295412b8a7114660f9453a853f20d6423c6ef86630bfa166445181c11492002433a8a39132e0f6c1828827077e006213ec39d150d095e12b8a54848313ec120425794ea23f450e8075082228b417d8c7714e629c4835908f0b3217f429f8a2d11fa317c0e08a6704ae265c44c853b07a61bf413e827f019e28cc1f2801918b510465398a7120b229d21f3c6551191030e2e180c287b30bf4511428795720a1c1e5407b885201ea1e7c4290ba90f26214849c876f10a424d43b58852104a1d9c42922290ebe214849680df1254037438f89f201ba1c5c43900dd0d6e21a806e866710cc037432b885e01ba194c42d00dd0c9e215806e864710f4037430d887601ba181c43700dd0bf62e9806e83030e6c0c041878742061a0a4c55502910bd6779881e85d719143b842dd82022222169c4d90f1d0a4e835809884df1b0c2bf423584de49220c1c11b07b2) (ReplayFast.packedGroup 6 0x31840ce806b052a003404f83290656456472a409f8016026c02e892f00ce0754041821d074606f4875809f08ce0942040c00b0106026c0ea81bd0a82038c875892f1b160204084821d00ce0e8c04f84fb08050426005810910ba47942b785c102e10426920806b10b9038e07182850fc1038e041809b03aa06240088017094a042408380e30016153c2e585cd09cd038e14291e507d215b407183d7060e184c313408381360a140c4821103ae3604360865d079a0b8c170808322361232041c00b0136084c10881bd0232075c6c081ed213a128c0f582c1010601044c040838136084404181d71b020db43e441ed80160a1487580bb0706133426d82e305c212320ebc00b0106416404d821303d6075c3168315017604b487541198016020c04d821103aa06f408c81ed0f46098412e825f02b206943fa82b903f507b604d80830232084c05d800b20b221c40ebc215048a1e9c13081ed03f10466108868c813f48540b340838016026c109821103d6075414281bd03121fd41d28119010614a429583cd05c2027c25282328107002c0de81d50136084410a821303d615040418c4b0d8e2f72041c00b074a1fd40418159213a153c875892f03ae13740208445065e09ea0ebc00b09f63bca041c00b0a820624119854f09c213ec0418307039214cc13d845723e1046604d828507720f1408c8843168e0a4208cc00b21d624bc15e409b8016026c00581190536075c0ea81bd0fea0e94128862d12c601443f98e5884a3002c1d287f509f606940ac8251115e38641598f7c84a318b40ac91030c8e3e2a08cc00b04a20b2c04585b10536075427d81a508a6075c0de8cb7074604643488aba8597002c12881d703aa06f416584fb05a908ce11981a485ab06941d287f50465046600583a50fea43ac15a86510c5a04641e38f8a859707ac041829b03aa20bc5ee42bd903a47c43d3429b8a2a119a128c09b001508ce34681590f0622bc7c641fb8cfa191c7c641d783ae0a141f4800b0a8206240fd41d787d2075c0ea8bdc83af18f484041d58382002a0e4c5950bc507160e480b3038a32a20e4c1d704a207520e2c233049638ca0b9cf371e7605cc703419f8d221f4c69d40898bbe22aa039c9c31ee900ae22b855503a1008e832800d22b1002e04482bd038a002c0e4829b15b6008c0e4829b164200ac0e482cb00e60a6c0ed8b8680e7002c015802300e602cc91e819e8597002c01181c9038a0a6c69241978aca3514246400b8392377c005414f9ffe053a05ec1970179008e005802300e607240e2829b005609ac5a88a7f170e0c9438d879106c2301a0e4c1c9057b008c00540338066049a0b4c16900da15a407b8ea2857309ec05381b710a20ad48af912e856701b407b80fd106a3a8a0b4c0f901fa3af40b48e9e82df05bc078c2b301e203cc7a142b39dce03f477142a785b2385a14dc1c1180a317c233429183d6084c010423d8b3621e2100cbcd20b22f3a0e5ce4d0d9a39220ddc18f031a00820d6c59520fd0486090894112b6104c47481ad11f602244ba83cb20b225bc493837b07a622fc4a7412192b60f2c04481ad11f6070447489750306253c82c8ddf124e2444090896e835b02240df895a824702240e08089126206fc47a83e10a9a41ac331898d0796317c493853b125204744f38d9712421e5c1bd8717114d02be0b08ea4814b247c471409182720e3c55f404f89f6472a011cc050112048c0dd8023015e013c0488b20809f048c0dd802318be029402740af824606ec0118291015e317c02740af824600ac0dd812b04022e1c3168a7d1e8e0e5c057839f0359048e0e581c902462f6a101c28f0f9a481207fcca5015b1a9411e4095837602b40de82a7012a2f6a05eceb9200203bc78540ad81fe02f405681bd03762f12056c1bb075606f404482b300ea080c5ed8b630a8e0a6c581922b03b602b415e8e25111e3ab2159c1bd03762ada153c1bd180902f60de80bc810f24ec4ab808712f9055e00a82c302ad0a3629e91d4850f02c403783ca8507240c1d542699c260ca470642218cc60a4a04ec09d0a650826104908c83ff19f43b741f58cfa1b620f3c11d023e263a08dca07023607765bf811d13a507661aa82cc83673b648278463208504060378962813306cc29e90cd06f606cc2ae80990202145c28c81c302a2158426f848705a906ce1bd810117b502662a08098822f45241b98c22804728440d18ddf1356022401581b3022e008c05e8a090cfa13cc1658c048047022426180c90045045e08b832718fe30120d9cc0518be28420d6c62d040204ac53e8f4e830b0d9c3b4875082c73f8c06a40ed8caa33c2071c28507d241c417440e1917a4a4a069c5510a7a099464d863d23961df40728653141a193c8bf86110bb606ca05cc4fb0df102be0058a1115b6024405c4023811202bc03a8de9024a0cdc0fa8e8f0cee008a060c217017d016e02d8e4d01ea39ba02dc0f101e6404202ac10f19f900be2a7871908ee1c92016c02d02c626840178abb03b2069412081c309320d52017c02d13420bec58382a7034a09041d881c2805b016c06080e105f600b40b18b07037a263408e84f71b6e1c143808c5f10d20ae2016c0c1006206f40168c7f13d900b607080750182016c018818b005a01543139071005e2f7429f80d307d900be82c8b670726)) (q (ReplayFast.packedGroup 6 0x2f2414f81bf0c9e18bc537835506120b5c0ca429f86aa2f241a58daf05d2114c14f42e997920d2c1748dae853f112c0df829e86970d5411e841e85d3193c0df83668047180c85782e9004621ea186c1d501920994661416f82de21da172c60304c20b94148424f8a760812106c10b221d07f60df81588093128c2804045894a140201ccfc3194900a609d813f14a1009e0fc8532804b0c3401280271eee093c02481fd1de203cc0229275076d009e03680390d523e72012c5d1004a00a40138ea91eee3cc42d191f10e9e0ce41d140498f721e341868049076d07f6127858b0f0e0f3c7c785a7090e3e6a024c0fd1f0500e670f85a107660cec3168049007207f41098f8301fa0f2a024ce1f061a3aa401280f90092075409585671e6101261d283ab069608bc12e8f7b009216b410643b39f1a05b4798833f1e0604ac75481d501f20d021d1cf8d0d6e3e5a1c9c3c506c50dbe328821517b90d8e3e88346841b496c106435b83ae11fa19bc07f11490cce861804e86573a5c3548e9a8487090c773430987c224943584289910a2392057c309015d090e6fb80f91cf902be14480af1bdd076612181d8863b474418ac421062a0d6c1948e6c862b398c1869032859b317c2fc4235a24208d2152c2a918450a7e1b382e084d3267c31240ef8fee03bc07c8e0284b731a44b1423784b608520eec1dd06560c346c441dd98760ca461741d9846e389a0b0c32b0485056e46882bc82a70584199406588ae07e4032829082970f1c5d6813914f1047e0ad8159037a033208dc5310a3e47447f590cc8227077418c811f023502de279808322063d6a03cc2a512960e4c48d40698ca2193c41689c30b8e1b0c0bf862a80170d8c005901d061a407a005c35b0656408a002cfc322ca01a428084d30992054c0a58079001606240e083b103aa044c002896300de2f2405b83a28227002c0ea83b11575002e03c91650a02134c03481530296002c08981511f8607640e1883d01ad076626981530296002c089815109a63f0c0e1883d059a07643288119010211c414f84ce80f3459428084d300d2054c0a5800b022601e4134400ba1a2232c865803f0af602dc005426980a2244c08e88dd03aa2432002ce69000a0e54126836f06c5044e13481131ea60cac7ab400ba1be002a0a0c1f90911044e1348315061a3d42034c14100d2056c1d940698226075c8b284c9063a01a419b81bf04be454c836433787621afc0e1818b02fe0852034d16503ae0c740a0806922a60a5a034c1bf035e258c1d481b900d10c767e184030802213c00691530ade47940df83a9066d0c0e2388d6882833f0c18185711de611cc8cf91e70d8a14048b2831d0282133a18ec3c5068e0e9c18e894b00a202021d9c29708050e8e4b8821d0d820524183438b8d7e2aea1c4c69d1cd10e0e62f8fd301910dde07b86a906db39a472380fb1be10d9e31e8f6e86c7394472783291ca90cde5e48abb12c601bc4294333897a3972198c19d06c50cbe3168105012a386472c813b10d50c9e2268650820304045e4432388ae0464265821d057a00ec20385730ade1e842544317889e0c82134c2691c1d00d601a838f062e40e41949044862f026c8b98035062e0ca4354904c862f026c01a91730d52410204dc035013639941869034806b40f401a8e790656412201ac317006a437a18bc0351e0e3c9482490170ca203d41e5431586b60ca470742f185e2276a188c3ab0fde0ea2181c1191de50bee35f8532839316ec0e442f98a5a14ac8aa42f1827e04e44cc42e993861012171cca50d261a9471842e19d62038a16fcb05015227b2145c5992125057e145866902bd03de16f82e11daa03dc73642e181fa03ec6f942df9d86403c07c8e4a851b00fc859400b851a002a027c04f001501ee03d800a81a7034c00542418482002a16cc3bf001508d611a800a85af0f6c005402f805e002a16ac411001505ae0b5800a817302e4005407780ee002a165cf6b001505c60b8800a85530aa400542c1a212002a15ec33100150ae6506800a856720dc005429b862e002a14bc60900150a56430800a8523181c0054261a18a002a097c12f0015097e835800a84a343ac00542398e9a002a119d1170015087e37c800a843b1bcc0054215a11e002a109d059001508462a7800a83f713ec00541f98aa2002a0f6c553001506f60de800a837f06fc00541eb8abe002a0ebc55d001507062a0800a833b14fc00541198a7a002a089c55b0015042600585c70a7a0a5c2fa8052816b16fc0e4409f8016115c29e80b5013e044c6e390491b920e2c08490528227002c22b853d06460c346d590451b5a0426265906e813f39bc73c8303013d02d600584570a7a004405a8e6f1cf2311c62483030662234473a40b58016115c29e80b51b8e41246e483310716234482940b58016115c29e8323061a36ac8228dad11a20cc204fc00b08ae14f46238c4920d239d204dc32906b639ba041c00b03820e6c2b340818d7e18b43008c3a80cf002c2a08189050a075404d80830102019c64e809f21d624bc6c580b5017604241f4856d043e0c443df83d7079a14ac0898105185635ac08c86030656359a08ccbdd04720fca084d1e50ade1022071d1cb0015027e005808303aa06f41429215056e00f442640678fbe026c03381d5010608741d1805d125e) (ReplayFast.packedGroup 6 0x140a037c21504be030c921864e805f1adc35086b9005e01bc35680ca80df084c1c381bf18be0e440ea83f101920f8c0fe806f0592253c05286471d5101be1be8ed71db63b747548ec508c24414229806e805f04dc0ca8391072e06fc017837b14a2231c5d441378d5a1a841c3839907220e5c5c98abb16ce2f5c5e883530a922cec1ef8137037a12444f781618266055a09bc61f14b5032e62f80cb219a17842eb82370209032e829905b0a02113c73c816d01963d8201ac391006a2e4c04c8b90806b0e5c1c3803502c2247201ac397006a2d9c04cc241124500d610883990d721ab435b8387006a1a1c11b8abb02e602640fd804f04660ccc82881c11792158414584b9036502661c386ad073200d43438237157605cc09b403586160e641c3803502d22aea01ac6b90d421adc01a81fb0bc2414a01ac6b90d421adc04c80350bb20c040154137842202640f584d1030a04dc18a41858516194209bc8f7026d05ce10885e1188202640f584d109aa05cc13682670f5505ce7e8831c80574334863802b237d00d68298dc71b92075c0fd803508fe193a0b4c2410a8505865ee819d0616013c2a1415b87d607842484157909624da090c2ef051204820a0c0b1049e2472054c13b027e191c51280a9132101ce22c826e80c301840398061081607e4093c8750cf101862058061024e04640fc917f08ae1914863847c824f4334030412384be0652030c40b0a02053202bc0571fb1010609181c5008201842e0822f045618f464b82290ef2003428181c308ce049c08280a712c5049e03081270811048e0e2804103f201842e0822f032e19342c881c70d860504923924101c60acc11c81c101ce0b6c4f4804504ca224409581df0ace05cc09181db129505060cb848d0282124c0ab8c5713d1055e2c8826b08ce1ef20aad1031c2904d60dc83a90015001e0c98006824f0c2c7ee40ef98be0652062cedd1d4e12f476740ad845e0eac0cf409388a2022a035c7f701de3a1c0798df48073046410f80390316063c0c4818d026a17f48df803b004223c4130804580b2070a01cc22f043e0104022829100d6024c8f980db1f860e540ec8161065238b435280388127087c117806b0a020114130804108ae07e408c91bf0076223c02c90c71f8615c4002823f072a0eac0ee82bd101e131c06e8311242a2652035c04504c2087c08c806b237e0164226836e80d7087c0228093045e01ac15686e50cde0a6430c83ef17b901ae020821f045e011414891f3089e061415e83f903f2468408c804f04c2115c22f86a7194a07641d7878b21c601ac31c83d504de129c171872b043602b2035c04100d5024e1488261045e010404991f301b634ea049c041023208bc8df888f089a34ea022c21f045e23c40208457023201148d58441030a056a022c21f008208bc0928185057a1104022406b90720f2a020c1f9023208bc049806b008e07ac117809300d646ac2e680b30082159422b81190882031426582e4822701645ee40c593e620fc00382550fb902ce038821e80830104049406180c2094c059824b049a391a030c0611c4a02cc12a8fc681270984115829080c3018472a82491c8101861238806805f07545bf802f170606fc4638a40805f274c089812b16fe08440df894b148201841198b7910d21c3438c802f064a2ca2017c63d005d01860df8a41129613a40fd805100c22ca42a683e111362d6c50a8aa3011636dc7078e090e0a03ec27e4061837e29041ee84e912961534192889b0e3a2d6c3838ddf1b6e2a8a02cc09303aa031423d8457037e07540fc82b90076049c10381bf03aa0ae401d8127225e018c0308059090e189c0aa803b043e46d408c81f90ca200ec89c81570f9e013c2034157837e0ef41e1852d09ce0e140a581ff19ce306c0128ce282ab075415c803b024e055c0aa9183002a19420abc03b218e194489c840682ab0af40df81d5057200ec093880b0232013c25441278ca6189c1a6812702220af200ac1f9002a11341194015837e07540fc80c9002a0b0c661830d02860a6c285881718ae164418f82eb06d6188c09386d320c2283c1059240828b103c15f41299ede200a057c23905b2337c4058f6f0e5604a40b3407b83f601ea025c0b117920d5414f804b0c9e1944057822f024201d40a28c69037e158c5378155073220e45fb80a70b8e04ec7e282a6828b193c117822b23e220e2057cacb1792012c14f91f104f60e841cf8b79174606fc6088a6e80972f240df812106aa178414f8bc90096033c1868145015e0654537813b034e1c74383817b159500760ef801d07de07f403087b306ca0dec1b983d70c5a0cd2057c1fb009e0aa40ef851b003a045c48a87c6803b007411180fb015d05165e4804b03aa0d540a281fb02560dec3fc82a4828b2f24025830d03aa033c1aa85e1028a06545e481d5053e465c53784f3227604ec0b48e1c828b065408a8bc909d204ac537837b034e12fc0a2404b86aa178414f8bc90096055c01bcc6903aa00da0abcbc9053e31a41aa815503aa055c1678195117229bc1bd813b054e01d411281f51f05012e5e48355053e0554634868d06f6075402588b9059f03c4167415598d207540fd8037002a0b0c43b816f059e059445c82a706f6055214fc355053e0ba4229844b05950ba614f835505d20b5c33e819485d3))) (q (q (ReplayFast.packedGroup 6 0x76002863d0c9a002c0328196802b07040d0400b801607e415980050c7a08cc0f582e10472146c28f81c1231a039c4f4804504ca0f9432686eb1fbe16442c085e7121e337c225837b032a04ac00e80b700f1002e0fc82b3000a002c7b6826500c9002e002863d01ce08e2002c041002a07b400282b31576258c03a80310552002c7228d0b071e13cc1d481170349002e00a81ed000a08cc318801503da0014119823d0ca10016002844f00b6193c31c808700b60104038864f0ca224cc00580391a7632940c7859d2261021e02d864f0ef20052038c05b000a07ec00a80410316084c4b18abb006201d4328809500e2021c7238d0b07d60c2c34e880d1c9a0dc441c4095889e0012043c02f075618b44674071805e0ea43468e550d3a396a02dc44d0009002e0178041002a025455d890d042608dc1d581b718be0322002c041000a433401c82cd1b962aea002cfc30a02022c0178041000a01c409a800b0756016c1b88687046e2aec01c81010729016e00a808b008204d42b0802f001607b4273805b0a5208ac66c4071800a00540f68fc30a0201040c5856509a2131402d828115760e2c0ce884f02fe194202dc3a907d60c42026d15d0c5901060df801583f206cc00a811908ae18648df82070ca218e40594037889a087a00ac1b3006e0054020844d0a0101060fd82f4802b00dc0d980150286071c0c68651048a184c36080410a020d6c0b84041836601343288613038e091401b8015032606340fd8195103a102400683670dde08a46348143120a246c09d839901fe0ac44398086806f00540c9818d03f207ac01b814d0ca215942438d69103a42cc8f8828d05ae31a4377819509e6163448d4037809a0aa40d9801503aa071c0c9818d0b6e0bd42ee85e500b6121c20b8195006e18b40958859078243dc33083a7016e04dc0b78877054e05941674037832606340d981c7009a005417a805b082e06542ee85e505520dec1878227006e1a340ac866100e201043a9816680e30cec2798fc080b704a41654037890e105c34681f51236016c01b816f1c05013602691cd038e01c2026c1c3032606340268abb0ca234ec05689631072158c19c8250809b070c8e684e9038e064c0c68227182a08a400691f121760a540fd8195157601341c38283022a04f412b890514de128429b807508c901364b18075220e0cba00ac1f9002a3db4327844d03b100560ec81b30c9e050c226864d0366193c0ea81f903d60b8411c80150a36106c7b7850b015e0adc1f7814f065a01320ecc1b3038e193c2f386130c99071e31c81d9038e193a0b8c14d02e214020ecc6390ade34d47b78408838f16fc2468f6f22b106ce0c981b300cb18e42bc864f0c9a175c1fe814900c906ce0c9818d0366071c01c81630dca076431a89c3123600e40fc8457023207543618053057a436c32f820d068e260c06b80f700b20b3a0ecc21f03aa07e484d917f0c9e111c16a41c78326071c0ec81db8c9e065c32641d98326071c31a89c3080218ac19341c781c6071c0e2865113861004221840906ce418a0e3c2390c9e0b847b79230836706cc01c8193157506ce0c981b30c9e19440e2c59b226106ce0fc80711ed9065e0fc86eb0b22014c92391a08327063462f8193032e067c0ce8213046e48ac62f81d5042a097c1f88041070604ac0e9865507c609a406b8e9d044e37947478e931d1a3a4407e834e832f064c0fc8c5f042615e42b78639033e0754327825f07e216fc33a83b90eae45120c9c1f918be084c0c9818f0af215bc2bb8203032e067e23381c2832f067484685fd0d7e097c1f7800921ba19d20c7c213033a07e411b83ab042a097c1f785fd0c0a063a0c9c213033a07e431a863905ba0eac10a825f07de17f40c7c1d300120c120c6c08b089e111439b82ca830b06741c1417389520bea03ec03b11b1008603f807d004105b62a5813b09e6047429c8351075a01bc895869b116105a636084a7057905860b0823b048e3eaa0b0ce2f046238fa0adc2af08e904de26d921e818747c411e82be80930a4415e81c900920f5204cc099088a2f7404c887503f2067433c884e81330f2c028838f0186399c5ee819d060e140415181371cd21a741d88e6f0386131c04c8214826f07240d68e6b0d9a39ba061c3cb00a20c045ee8307050e0a6422b82bd01860386280821e81870674183821103d6433c26584c719b2072404d869d076236941b640a59cde386c1ab8e388133166c0f6818b0a6605fc22d403596b60384557402f805e00d41c3813703aa06fc87b80a507320e441cb809916b62abc06180e191462cc2061cb5b155e29444ab89e117521534192853901c21c6c57c8701110241d201ac02f02b600d41e5839907220e5c55687ed176a24740df88a3149e2e9c597854d023a14e419280e10e36030c57b415b814a04de01a802e81870a643808869016100be09b80c3005e055e1c88b90826f00bc0618bdd0d5a1a841c3817517aa15241498bcf0cd604dc4638a58826f2f540de815b02c227b2061c02f0d5a1a841c883971376030a065cddf159d030e5d687ed0a9206fc1e38157174d01be3ff8936805f1ab4017806f070e1a3422c80c307320e5c55d8bd716ce032c52d88c717a1032e1858bd7037a27bc8498bd11fca24dc08e8539160e1e5c38b905e818700bc34680a5870e) (ReplayFast.packedGroup 6 0x10403b800511da17f4004802b105a193c00981d703f2170c22b826e812b0f8434a852680d7070c1f5868d036a258c03580938cfa069203dc1f9078a13d2023c13d14b5004e0fc8041008601ec346804703d600ac03b864f0092004c2cc838c80f707e40f581c1008200ac00280770c9e0124243804d8dea377c0e14049808200ac41290b2808f07e402381eb03820acc02082330056001403b864f0dd6377c7b686f5090e12e4061814c808f07e40208233005615cc327863d0045010e020841700f501060fc8047008643348e890c7023200340208049084e115c8df816303a101260fc8047219a47440208043009a1b0c11981630091011e023808f83f20c842228126808f193c0fc808f0ca20d540238232811f0c0c328404783f214040eb8fc3000a437c6b4800d008e44dc0e84087833a0822042c16b04c100de1f48036810700141ac407d800a0f6203cc02b231901de20f800480e720ac002407183f6308a033c1fb229101960ae8a0a80c7001456e4061800a26b202fc0051571016e14c829a80af00142f4404d8bbe0012021c5d90009010630c8c13000900de32a80d080630794002402d94260fd4604402b8bc20012014c6bf04fa1bea012c2e70655007606480b1033600740288287102237b200ec0b10c5217f40fd801d140a282c46389ed037e267200ec1fb033600bc00e8c0116321ca438687190d622f3c0df8a72803b14ec0fd84e9023a1cbc38687110e321c1c3c9817d003a03cc00f84a1034a06fc3928a78803f30dc25882211239007639787130f1211a2000c025003a117c0008047185a30e4021822c80030a4422b81f90916046400080290c6a468410e908d0225000614886390c8215e400f845703f2122c08c8001037a0754405817317b9000622b81f90916009400f82910c821ecc2e385c30c7215e407083fb023200040e18bdd079603740da86bf053221fc03b8111070a07fc7264001837e202c254910f0a6602041e2800106c500a600f80e1004a0fe41fd829108ae07e424581190b061b0c86d82bd02d6197c321800518be00a423d837712c6075410683450ace0552014c651004b007c01b80e0803f007400f80b9004a002461685fd0652046c61c402581720a4408c82bd03ba16ec01581c8803f007c10f800d098e07ec14b90c72336026c34a831c803f1294251801f03f6046422b829103f2122c03e847d246a0a5c0a485751ede06fc04c401f8522115c0fc848b023205342dd859500fa007a00ec01d043d007e02991a108f900766198c31057a00741698e6f08ae04640fc84cf05f239b400f91cf0d2e39a200fc10f08ae07e4395848a803b115c0fc8e1b003e009473780290916397425e81a502ba06fc022801c8053007c0128e6f043e14042238388804b30cc61882bd003e00942e4865b0d11009632d8f990521007e6198c31057a007c263821e803f30cc61884570232007c265821e803f39bc6198c31057a128c0fc84570232203c70d803919b2122c72e821b0ef6476c00f8e3900c601f491a8108803b087c6198c31057a115c01c8119246a007425b84cb098e128c66c8e5d021238e40528056803b386c10f801d1c1e046491a8457186630c415e81f90a0211041fd848b052239740b58025101605a40df8f99034a054c7374025986249342548e6f21b612f4091401d823248d422b8c3318620af4106810b053a1bc40ea81fb1cba069492684bd1cdd000e3468003003a075417882c9032a009409c854d07c2052c1098c5f030a0df457984611dae3b1449a8728804b00bc091866303aa0bc416481951496052c0028c5f030a1184139853b074204c451d401d8d1a000c0ea813f027613cc3238991005e00a40a580050426317c0c280a908c209cc76b8ec50a760e8407e8205146d000e0ac868d1f063e4c00e82c90006387c01684f31f2a11340128f96805b0e3c2808f9480071a340ac8f83003a000c0fc802d213609842e2805f084e1124119402d8d1a05647c1801d000604641648059246a43c42798f948007000c1e5864f0c7a270c011c00510f20aac8f8800d10b500767c980fb01ea00b2001c68d02b23e4c00e8023050e0f2c018807f00063e0c0ea80fb046a3aa2011c5e100c2008c7c7401d800a0f2c04980050d1a056400e81ff0063387c07980f9005b3bc402c8ea8803b1a347c98e1b00ea07d200cc4410cf1002e0928942800f07040c48072800b0014003803918be2aec0ea80d2800f001431e80070016236c84b400b800a001c1328c7f01be039400581c3000a0a1413282130c7a0704135806707520d7c2bd81f1136a1934051804c801746340024007800a18f4327800b000a18f4003848d088e16fc2f3833103b5001e005800501ce001c0cf80e501be007400c8962803b001c180800501ce070c0cf80e501be18f41d483ab07d20c2c2bd801502b60d1c7ef864c8033070c00c810503720c2c2bd8015010a0b4200cc02d2296340455d4007800a007462b825f03ee002c8a683870c7a1934302859101ce0c3432983e503aa033c27481d70062179c0298237011e07ec00c83a701a23e94099800701060b240bc87030e0a1c6438081a71f51001e002863d0016075409580070d9a010403a86a71bea03ec0e5404181ae09a474e400780820584003404181ae09a474c4031800a18f432685d71ad1)) (q (ReplayFast.packedGroup 6 0x8541fd816308ae0674016404180c6010401c80b900fe0652020c04b01461ca4386871901020bb200ac0150082016c0258041009202040ca404982da0122040c67b0e1a0044024405b802a016a034c0ad0181016e0208191215e010c42080bc8087014405883f71cda1a543548e6f014e39a2020c4ef033a038c0fd806900b60204021811d002e010404991c90111020609d86b10e3a1c1c057807f82da068c33e80bf000501a6100816d0349018e0c88c8a802b06440d181c3002a0a6401c80631bbe228c03481830055005614c80150a9a025438d87910e020a6401c806300fe1cb401580490ff6061a03fc2990a72012203dc19d08ae0fec016c07b0059003e003800d816a02cc148400783f6036c86f847b007e003c0068081000e01fa040cfc307260144040407f81b6115c08c81fb099601440004007831601fc00380e88077115c8df8261219e00ec47881ba805b0fe435f82bd0156182c20c84a9010a202a002c005005900463388010803b001400e8010803f001400f40c1800a050205fc005019502f60028144817700140ab40b5800a02d205bc00505be0042059c005039102c60028286810f001404340af82f60042056c00502e902ae00281f281530b3c008405180a20042053c005035902960028a8081470014591409d814e004204dc1b7002102663d28010812f36dc0084095986a0042049c86900210226192801080ff12ec008407b83f2436a03cc0ab002101de081801080eb01d4008407381e60042037c0f9002101ae00287ec80d300145da4065800a2e42026c005179d01260028c08808f00145024043800a3002020c005169500f600280648063001452c402b800a2472012c0051609008e00289ec80430014509401b800a267200cc2f70021005e00280b0802b00145a94013800a2f72008c0050795001e0fc84570232203c1a68653057a132c251829107fe15d2002c07903f2001c02080050382013c0f587b30022001402081bd0382013c00386ef055500460fc8019008100160088013002a00140508195000e070c0d781330082258c4f780ab17a22f2408e8073002e3fa415d806d01d6090a002c011002a06540038013038606bc0998005233e258c4f784f317a2047439787110e0e03c40bb40179196001a002c011002a06540038013008200ac0028017023e041c06681cf025600f41ce827700620de467c89ef1fd201bc5e840178022005c75980152362001c00981c3035e258c0498e871dae03d476240178026001400b820f008200ac01240178022004c0038133005e27bc7f4831b17a100560038013038606bc16b80408027010403b801303f6013c20b80488027001c00980048023001c020800504820044009cddf03f900461098c5f0242004c00881c30602032401781f9000e06c402082410d7e06740158ecb0d3a3b3434682d306ea02740a340138082001c12080110f66317c10980c90082001403f800d001e001c0158c6904f6374c0f7856706823a42008c04100ee001c0e181b10082090418082130d7e181471d800f001a0a3c08683cc800f005400380110555001e00a8041005620b432780770026010c0028017004601340358007008e006c03f80688037006c023806b009a075412d401b83f20104015864f00ee20b400a80790046013400280170086004c0358007073a18e402385fd0012075c16286db03a6006c1b48304800f010401580050c72001c010800f012e0b04224827b1fda224c3e54021808200ac00280211966031a003c5fd0012075c020802b000a001c01091f104f5001e0fc845d24ba01ec00383ba80d701340de8079002a3dbc1554069800a0e740968250809b005402683170025013600b8005009a07e400a8023002e01e402080770bfa0024015864f105a004c0eb8043000a121c24191f11386443c950827b054218ac11b839f0f36069403480410056159c1ae4069808200ac06480f702be1aa4062402383f2005c02080770bfa0024015864f0026075c02180050426377c01181c30dea0fac241807b008e1a8c29984a9249a195c1bf8385073a098c4b187f301ed011e020881d00ed008e00b804100ee00ac002802301760ad40604023800a022400b8041005620b4327807700860944023802300360f9c2e181cd03d20d0a023c251022a06f40218213032a001400b8ddf002613a410b8069070e011a034c251037a001400b8ddf042601e4009806b106601a405e896280d70104015800503ca09640f4898080d3010422782c70681008e020802b000a0e041ce801b04a2078c05f80ba803701040158005066e04b200bc079002a0104015864f000a005c0448022802f005402080770056193c0e28079002a0104015864f00ee183c0114015802a01042208012802b01e402080770c2a01cc2fe8009005620b40098043000a113c40e80950036005c147806904ea09e42fb85cf07420054035406983f2010403b8615000a23b403985fd001200ac416864f00d2129c886409583f2010403b881d0026113c04c802b000a0fec30a804301de23b403985fd0012193c41684e9013609d413d8069221a127c32b867901ba18cc1cf896314b603dc09d8094813707e440e8041000a0fec30a85f70cf2037404d825d0c661acc4b1802f036d026e020802b000a09e419c83a123d101e603c80408133) (q (ReplayFast.packedGroup 5 0x1400480071c163d2c03780731d220164772400d8002001c0ea81e6800b001409581d5000d001600381d5001a0014003839b001706fc0014005800e06fc0068005232e44ec62b818100050016005833f000e06fc0069197002a00140088087000646c436a400580160cfc00680050026087a00ac007114600243858ddf04e1004e004844d04f5004600080a4800b1404002400d80160034927400b8002002a002c051071e0024003802f1ca60e8419e8057000a39ca006c8cb007e40ac038400980020024005c25f001a0292004c0090016195476f400b811e090400380090d1a0f8c00980ec80130034003801100060f8c0048965001500260008007001a004400183e30d66023431692970d7e08542fe859900a60c4c1bf8385073e434c2f9805d04520024019803701060362008c011011e04bc006808f00aa019a008c00707c60044316801387360fc2008c241011d000e00180010cfa1bb2006c1bf000f000401881bd0046004c006804d000e1c1438080110532005a003c00d009a0674003871100221cbc00b80a10c4246fa003c001009a047427b809700be003401885390f261e7c00a801d034a007c05d800702f204cc00c401f83d2062c1f5830b02a222b40148c3f0431007634182ff00c900660008031009a047427b853903160064331825e803307ec3c986bf033a12c424f80272316426420e84b2802b1e4c0268361005500360ce8191005e013405b80250a7213dc08e872f07a6169438880510f26007c250804f0349001e1c78006800b1aa47384001802a006400089ef005e0014015800d135e0e8400e802100da016404d400d8032000400a89ef001a00140158195027602bc38187070e320bcc1bd81aa80430064000801513de0014015802f07420074036809c803b005400e800d032a04ec274802f0351003600e8019034607ec0108119001a003c8df80450ae2098401d88f1088a134401a4021803a0064000801513de001401581fb00420e840458042804307ec1a44015833a00640008021002a00f44638046802b0064000801d09d200bc0278051002a06a409c8ddf00d5008600c8c8a803b006400080e3033a008200cc1d500260ec40ea81a3002607040278189251a097c03d8466802b0184045805700720bf40588e68800f01440be4001802a00b400c8191043e140410f8051003a000405a842309a2001c10e80d5064615c401ac597013d007608c819901b646fa00cc06300a20e3c0588191002e01a400e831900f2014405187290e261c4437f870700ee0264048801906f600d2016c191002a0104016801d833a085400e80e2805b068c020824104be) (ReplayFast.packedGroup 3 0x12000400b80128003005c00c8001001607ec058800f043900060008007037e09fc00c8011000a07ec0014005800e06fc002800900a200540068e0e8033000400381bf01c6067405240178002001c0df801704fd002e008800b000d00361d0800c802f005c0008007037e00140ea80090152047400d401780b2001a00ac001000e06fc004805100ae01f47344013805e026a008c007037e001c1bd8001005e09fc27b8005000e0034008839f002614e400a805100ea285c33484eb081a1b8450f849f026607ec8c580ed1eb50056102802a8027000400381d500350046000827f001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33218 : (runProg 6 (evenMask 217) (s33218,get4 s33218 0) p33218).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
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
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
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
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [12] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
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
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [12] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6033 := (m.poolC false [5, 9] [12] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [12] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6077 := (m.poolC false [5, 51] [12] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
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
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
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
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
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
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h60 h63 h64 h72 h76 h80 h88 h94 h98 h103 h104 h106 h124 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u34 := (R u98 Z1712 98)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u128 := (R u64 Z3264 64)
  have u62 := (R u64 (R u63 (R u60 Z3265 60) 63) 64)
  have u56 := (R u64 (R u63 (R u60 Z3269 60) 63) 64)
  have u48 := (R u64 (R u63 (R u60 Z3270 60) 63) 64)
  have u32 := (R u64 (R u63 (R u60 Z3271 60) 63) 64)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s33218 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4042 u62 62) u72 72),(R (R Z7635 u88 88) u104 104),(R u1 Z3 1)⟩,⟨Z941,(R Z5161 u56 56),Z941,Z941⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u106 106),(R (R Z5839 u56 56) u106 106),(R (R u98 (R Z1759 u97 97) 98) u106 106),(R (R u98 (R Z1759 u97 97) 98) u106 106)⟩,⟨(R Z2757 u56 56),Z6741,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R (R Z188 u72 72) u76 76),(R Z4451 u48 48),(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨(R u29 Z1056 29),(R (R Z5308 u56 56) u62 62),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u103 Z2016 103),Z6096,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u60 Z3009 60),(R Z6889 u88 88),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R Z377 u16 16),(R (R Z4779 u48 48) u72 72),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R (R Z1227 u32 32) u56 56),(R Z5458 u32 32),(R (R Z1227 u32 32) u56 56),(R (R Z1227 u32 32) u56 56)⟩,⟨(R (R (R Z2292 u76 76) u106 106) u124 124),Z6366,(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R (R Z2292 u76 76) u106 106) u124 124)⟩,⟨Z3397,Z7090,Z3397,Z3397⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4890 u56 56) u72 72),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1410,(R Z5638 u48 48),Z1410,Z1410⟩,⟨(R u113 Z2519 113),(R Z6570 u104 104),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3656,(R Z7336 u88 88),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),(R Z4175 u56 56),(R Z7705 u104 104),(R (R u65 Z34 65) u97 97)⟩,⟨Z981,(R Z5203 u48 48),Z981,Z981⟩,⟨(R u103 Z1808 103),Z5978,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2780,Z6793,Z2780,Z2780⟩⟩,⟨⟨Z247,(R (R Z4538 u32 32) u56 56),Z247,Z247⟩,⟨Z1114,(R Z5348 u56 56),Z1114,Z1114⟩,⟨(R u45 Z2084 45),Z6154,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u64 (R u60 Z3059 60) 64),Z6921,(R u64 (R u60 Z3059 60) 64),(R u64 (R u60 Z3059 60) 64)⟩⟩,⟨⟨Z478,(R Z4801 u72 72),Z478,Z478⟩,⟨Z1327,(R (R Z5501 u48 48) u62 62),Z1327,Z1327⟩,⟨(R u109 Z2318 109),Z6414,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3465,(R Z7149 u104 104),Z3465,Z3465⟩⟩,⟨⟨(R Z722 u94 94),Z5075,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1450,(R Z5676 u56 56),Z1450,Z1450⟩,⟨(R u113 Z2557 113),(R Z6608 u104 104),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3724,Z7490,Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R Z4239 u56 56),Z7794,(R u98 (R u65 Z71 65) 98)⟩,⟨Z998,(R Z5245 u62 62),Z998,Z998⟩,⟨(R u98 Z1846 98),Z6016,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u103 Z2832 103),(R Z6818 u88 88),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z293,(R (R Z4655 u48 48) u106 106),Z293,Z293⟩,⟨Z1148,(R Z5377 u48 48),Z1148,Z1148⟩,⟨Z2211,Z6206,Z2211,Z2211⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6978 u88 88),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z524,(R Z4829 u72 72),Z524,Z524⟩,⟨(R Z1354 u94 94),(R Z5549 u62 62),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u109 Z2359 109),(R Z6450 u88 88),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3531,(R Z7227 u88 88),Z3531,Z3531⟩⟩,⟨⟨(R u80 Z819 80),(R Z5100 u62 62),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u93 Z1493 93),(R (R Z5715 u32 32) u62 62),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2605 113),Z6658,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3818,Z7513,Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4331,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1019,(R Z5272 u48 48),Z1019,Z1019⟩,⟨Z1927,(R Z6056 u88 88),Z1927,Z1927⟩,⟨Z2942,Z6850,Z2942,Z2942⟩⟩,⟨⟨Z343,(R Z4755 u72 72),Z343,Z343⟩,⟨Z1191,(R Z5420 u32 32),Z1191,Z1191⟩,⟨Z2238,Z6260,Z2238,Z2238⟩,⟨Z3341,Z7039,Z3341,Z3341⟩⟩,⟨⟨(R u12 Z567 12),(R (R (R Z4855 u32 32) u56 56) u72 72),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1385,(R Z5602 u32 32),Z1385,Z1385⟩,⟨(R u49 Z2490 49),(R Z6486 u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3574,Z7281,Z3574,Z3574⟩⟩,⟨⟨Z904,(R Z5136 u62 62),Z904,Z904⟩,⟨(R u63 (R u29 Z1569 29) 63),(R Z5756 u48 48),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨Z2673,Z6704,Z2673,Z2673⟩,⟨(R Z3986 u72 72),Z7555,(R Z3986 u72 72),(R Z3986 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z4130,(R Z7640 u88 88),(R u1 Z8 1)⟩,⟨Z958,(R Z5178 u48 48),Z958,Z958⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u106 106),(R (R (R Z5848 u56 56) u62 62) u106 106),(R (R u98 (R Z1763 u97 97) 98) u106 106),(R (R u98 (R Z1763 u97 97) 98) u106 106)⟩,⟨Z2764,(R Z6752 u88 88),Z2764,Z2764⟩⟩,⟨⟨(R (R Z192 u72 72) u76 76),Z4479,(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨(R u93 Z1077 93),Z5318,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R (R u103 Z2024 103) u104 104),Z6116,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨(R (R Z3046 u124 124) u127 127),Z6901,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4785 u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1261 29),Z5464,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u45 Z2298 45),Z6374,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3437,(R Z7095 u88 88),Z3437,Z3437⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R (R Z4899 u56 56) u62 62) u72 72),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u12 Z1416 12),(R (R Z5648 u56 56) u62 62),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u49 Z2524 49),Z6580,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3675,Z7346,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4194,Z7714,(R u1 Z38 1)⟩,⟨Z985,Z5212,Z985,Z985⟩,⟨Z1818,Z5986,Z1818,Z1818⟩,⟨Z2784,(R Z6798 u104 104),Z2784,Z2784⟩⟩,⟨⟨Z261,Z4555,Z261,Z261⟩,⟨Z1119,Z5357,Z1119,Z1119⟩,⟨(R (R Z2133 u97 97) u106 106),Z6164,(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,⟨(R u64 (R u60 Z3063 60) 64),Z6930,(R u64 (R u60 Z3063 60) 64),(R u64 (R u60 Z3063 60) 64)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z4806 u72 72) u106 106),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1332,(R Z5519 u62 62),Z1332,Z1332⟩,⟨(R u109 Z2322 109),Z6422,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3491,(R Z7176 u88 88),Z3491,Z3491⟩⟩,⟨⟨(R Z747 u16 16),(R Z5081 u106 106),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R Z1464 u76 76) u124 124),(R (R Z5691 u62 62) u106 106),(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,⟨(R u49 Z2577 49),(R Z6620 u104 104),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3738,Z7495,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4270 u32 32),(R Z7806 u104 104),(R u1 Z91 1)⟩,⟨Z1002,(R Z5251 u106 106),Z1002,Z1002⟩,⟨Z1853,Z6024,Z1853,Z1853⟩,⟨(R (R Z2888 u88 88) u128 128),(R Z6825 u88 88),(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨(R Z297 u72 72),(R Z4679 u56 56),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1158,(R Z5385 u48 48),Z1158,Z1158⟩,⟨Z2219,Z6216,Z2219,Z2219⟩,⟨(R (R Z3208 u94 94) u128 128),Z6985,(R (R Z3208 u94 94) u128 128),(R (R Z3208 u94 94) u128 128)⟩⟩,⟨⟨Z551,(R (R Z4834 u56 56) u72 72),Z551,Z551⟩,⟨(R Z1359 u94 94),(R Z5572 u48 48),(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R u63 (R u45 Z2394 45) 63),(R (R Z6462 u88 88) u104 104),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3540,Z7239,Z3540,Z3540⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),(R Z5116 u32 32),(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u93 Z1497 93),(R (R Z5723 u32 32) u62 62),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2615 113),Z6668,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3854,Z7520,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4354 u56 56),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1029,Z5279,Z1029,Z1029⟩,⟨(R Z1947 u34 34),Z6068,(R Z1947 u34 34),(R Z1947 u34 34)⟩,⟨(R u60 Z2962 60),(R Z6857 u104 104),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R Z347 u72 72),(R Z4759 u72 72),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R Z1195 u88 88),Z5434,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2242,Z6272,Z2242,Z2242⟩,⟨Z3357,Z7054,Z3357,Z3357⟩⟩,⟨⟨(R u12 Z574 12),(R (R Z4863 u48 48) u72 72),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨Z1391,Z5608,Z1391,Z1391⟩,⟨(R u49 Z2498 49),(R Z6502 u104 104),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3591,(R Z7308 u88 88),Z3591,Z3591⟩⟩,⟨⟨Z920,(R Z5142 u32 32),Z920,Z920⟩,⟨(R u93 Z1590 93),(R Z5774 u48 48),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R Z2679 u124 124),(R Z6719 u88 88),(R Z2679 u124 124),(R Z2679 u124 124)⟩,⟨(R Z3998 u72 72),(R (R Z7570 u88 88) u104 104),(R Z3998 u72 72),(R Z3998 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4151,(R (R Z7665 u88 88) u104 104),(R u65 Z21 65)⟩,⟨Z967,(R (R Z5185 u48 48) u62 62),Z967,Z967⟩,⟨(R Z1788 u39 39),(R (R (R Z5864 u48 48) u56 56) u62 62),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2772,Z6757,Z2772,Z2772⟩⟩,⟨⟨Z218,(R Z4506 u62 62),Z218,Z218⟩,⟨Z1095,(R Z5329 u32 32),Z1095,Z1095⟩,⟨(R (R u103 Z2028 103) u104 104),Z6128,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨(R (R Z3050 u124 124) u127 127),Z6906,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4790 u72 72),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u93 Z1292 93),(R Z5474 u106 106),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u45 Z2306 45),Z6386,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3454,(R Z7112 u88 88),Z3454,Z3454⟩⟩,⟨⟨Z671,Z5061,Z671,Z671⟩,⟨(R u60 (R u12 Z1423 12) 60),(R (R Z5659 u32 32) u56 56),(R u60 (R u12 Z1423 12) 60),(R u60 (R u12 Z1423 12) 60)⟩,⟨(R u113 Z2549 113),Z6588,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3708,(R Z7370 u104 104),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4210 u32 32),(R Z7770 u104 104),(R u65 Z63 65)⟩,⟨Z990,(R Z5218 u56 56),Z990,Z990⟩,⟨Z1826,(R Z5998 u104 104),Z1826,Z1826⟩,⟨(R u63 Z2805 63),Z6804,(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨Z269,(R Z4583 u62 62),Z269,Z269⟩,⟨Z1128,(R Z5363 u32 32),Z1128,Z1128⟩,⟨Z2159,Z6184,Z2159,Z2159⟩,⟨(R u60 Z3067 60),Z6952,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R (R Z4811 u62 62) u72 72),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1337,(R Z5530 u62 62),Z1337,Z1337⟩,⟨(R u109 Z2326 109),Z6430,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3501,Z7186,Z3501,Z3501⟩⟩,⟨⟨(R u80 Z756 80),Z5090,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u29 Z1470 29),(R (R Z5698 u48 48) u56 56),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u49 Z2587 49),Z6632,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3765,(R Z7503 u88 88),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4307 u62 62),Z7820,(R u1 Z101 1)⟩,⟨Z1006,(R Z5256 u62 62),Z1006,Z1006⟩,⟨(R u98 Z1860 98),Z6034,(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨(R (R (R Z2892 u88 88) u104 104) u128 128),(R Z6831 u104 104),(R (R (R Z2892 u88 88) u104 104) u128 128),(R (R (R Z2892 u88 88) u104 104) u128 128)⟩⟩,⟨⟨Z308,(R (R Z4695 u48 48) u56 56),Z308,Z308⟩,⟨Z1167,(R (R Z5401 u62 62) u106 106),Z1167,Z1167⟩,⟨Z2223,Z6228,Z2223,Z2223⟩,⟨Z3317,(R Z7009 u104 104),Z3317,Z3317⟩⟩,⟨⟨Z557,(R Z4843 u72 72),Z557,Z557⟩,⟨Z1370,(R (R Z5579 u48 48) u62 62),Z1370,Z1370⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z6470 u88 88),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3547,(R Z7257 u104 104),Z3547,Z3547⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5123 u56 56),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1506 29),(R (R (R Z5736 u32 32) u62 62) u106 106),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2628,Z6680,Z2628,Z2628⟩,⟨Z3868,(R Z7539 u104 104),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u12 Z150 12),Z4370,(R u12 Z150 12),(R u12 Z150 12)⟩,⟨(R Z1036 u88 88),(R (R Z5293 u48 48) u106 106),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u98 Z1956 98),Z6078,(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨(R Z2994 u124 124),Z6863,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z359,(R (R Z4764 u56 56) u72 72),Z359,Z359⟩,⟨(R Z1199 u88 88),Z5445,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u12 Z2251 12),Z6286,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3375,Z7066,Z3375,Z3375⟩⟩,⟨⟨(R u12 Z581 12),(R Z4870 u72 72),(R u12 Z581 12),(R u12 Z581 12)⟩,⟨Z1395,(R Z5615 u62 62),Z1395,Z1395⟩,⟨(R u113 Z2507 113),Z6512,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3613,Z7313,Z3613,Z3613⟩⟩,⟨⟨Z926,Z5148,Z926,Z926⟩,⟨(R (R (R Z1654 u88 88) u94 94) u128 128),(R (R Z5798 u56 56) u106 106),(R (R (R Z1654 u88 88) u94 94) u128 128),(R (R (R Z1654 u88 88) u94 94) u128 128)⟩,⟨(R u113 Z2713 113),Z6725,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨(R (R Z4006 u32 32) u72 72),(R Z7575 u88 88),(R (R Z4006 u32 32) u72 72),(R (R Z4006 u32 32) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4167,(R Z7680 u88 88),(R u65 Z26 65)⟩,⟨Z971,(R Z5197 u32 32),Z971,Z971⟩,⟨(R u103 Z1797 103),Z5962,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2776,Z6768,Z2776,Z2776⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4527 u32 32) u106 106),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1107,(R Z5341 u32 32),Z1107,Z1107⟩,⟨(R (R Z2053 u39 39) u56 56),(R Z6140 u104 104),(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,⟨(R u60 Z3055 60),Z6913,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z465,(R (R Z4795 u56 56) u72 72),Z465,Z465⟩,⟨Z1307,(R (R Z5490 u56 56) u106 106),Z1307,Z1307⟩,⟨(R u109 Z2314 109),(R Z6402 u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3460,Z7126,Z3460,Z3460⟩⟩,⟨⟨(R Z695 u16 16),Z5067,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u60 (R u12 Z1433 12) 60),(R Z5668 u56 56),(R u60 (R u12 Z1433 12) 60),(R u60 (R u12 Z1433 12) 60)⟩,⟨(R u113 Z2553 113),Z6596,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3716,Z7390,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4231,Z7780,(R u65 Z67 65)⟩,⟨Z994,(R Z5240 u106 106),Z994,Z994⟩,⟨Z1836,Z6006,Z1836,Z1836⟩,⟨(R u103 Z2819 103),(R Z6810 u104 104),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z283,(R Z4607 u56 56),Z283,Z283⟩,⟨(R (R Z1143 u88 88) u94 94),(R (R Z5369 u32 32) u56 56),(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨Z2197,Z6192,Z2197,Z2197⟩,⟨(R u64 (R u60 Z3071 60) 64),(R Z6971 u88 88),(R u64 (R u60 Z3071 60) 64),(R u64 (R u60 Z3071 60) 64)⟩⟩,⟨⟨(R u12 Z518 12),(R (R Z4821 u48 48) u72 72),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨Z1347,(R (R Z5538 u32 32) u56 56),Z1347,Z1347⟩,⟨(R u45 Z2336 45),Z6440,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3512,(R Z7207 u104 104),Z3512,Z3512⟩⟩,⟨⟨Z776,(R Z5095 u106 106),Z776,Z776⟩,⟨(R u93 Z1489 93),(R (R Z5710 u32 32) u106 106),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2591 49),Z6644,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3795,(R Z7507 u88 88),Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4322,Z7835,(R u65 Z115 65)⟩,⟨Z1010,(R (R Z5264 u32 32) u56 56),Z1010,Z1010⟩,⟨(R u109 Z1906 109),Z6050,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2928 113),Z6836,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z325 u39 39),(R (R Z4715 u56 56) u62 62),(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1173,(R (R Z5408 u48 48) u56 56),Z1173,Z1173⟩,⟨Z2231,(R Z6246 u88 88),Z2231,Z2231⟩,⟨Z3325,Z7016,Z3325,Z3325⟩⟩,⟨⟨(R Z561 u76 76),(R (R Z4849 u32 32) u72 72),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1381,(R Z5594 u56 56),Z1381,Z1381⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z6478 u88 88),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3566,(R Z7269 u104 104),Z3566,Z3566⟩⟩,⟨⟨Z883,Z5129,Z883,Z883⟩,⟨(R u29 Z1565 29),(R (R (R Z5743 u32 32) u48 48) u56 56),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2661,Z6692,Z2661,Z2661⟩,⟨Z3885,(R Z7543 u104 104),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),(R Z4414 u62 62),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R Z1040 u88 88),(R Z5299 u56 56),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u98 Z1968 98),Z6088,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R (R Z2998 u106 106) u124 124),Z6872,(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨Z366,(R Z4774 u72 72),Z366,Z366⟩,⟨Z1207,(R Z5452 u62 62),Z1207,Z1207⟩,⟨(R u60 (R u12 Z2262 12) 60),(R Z6354 u88 88),(R u60 (R u12 Z2262 12) 60),(R u60 (R u12 Z2262 12) 60)⟩,⟨Z3388,Z7086,Z3388,Z3388⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R (R (R Z4884 u48 48) u72 72) u106 106),(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨Z1406,(R Z5623 u62 62),Z1406,Z1406⟩,⟨(R u113 Z2512 113),Z6520,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3649,(R Z7320 u88 88),Z3649,Z3649⟩⟩,⟨⟨Z932,(R Z5155 u62 62),Z932,Z932⟩,⟨(R u98 Z1750 98),(R (R Z5807 u48 48) u56 56),(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨(R u113 Z2726 113),Z6732,(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨(R Z4027 u72 72),Z7586,(R Z4027 u72 72),(R Z4027 u72 72)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4043 u62 62) u72 72),(R Z7636 u88 88),(R u1 Z4 1)⟩,⟨Z953,(R (R Z5173 u48 48) u106 106),Z953,Z953⟩,⟨(R (R u98 (R Z1760 u97 97) 98) u106 106),(R (R Z5841 u62 62) u106 106),(R (R u98 (R Z1760 u97 97) 98) u106 106),(R (R u98 (R Z1760 u97 97) 98) u106 106)⟩,⟨(R (R Z2760 u56 56) u62 62),Z6746,(R (R Z2760 u56 56) u62 62),(R (R Z2760 u56 56) u62 62)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),(R Z4462 u62 62),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R u29 Z1057 29),Z5313,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u103 Z2019 103),Z6106,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u63 Z3018 63),Z6890,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨(R Z379 u16 16),(R (R Z4780 u56 56) u72 72),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1254,(R (R Z5459 u32 32) u48 48),Z1254,Z1254⟩,⟨(R (R Z2293 u76 76) u124 124),Z6368,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨Z3432,Z7091,Z3432,Z3432⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4892 u62 62) u72 72),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1411,(R Z5641 u62 62),Z1411,Z1411⟩,⟨(R u113 (R Z2521 u97 97) 113),(R Z6572 u104 104),(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩,⟨Z3671,(R Z7341 u88 88),Z3671,Z3671⟩⟩⟩,⟨⟨⟨Z35,(R Z4182 u62 62),(R Z7706 u104 104),Z35⟩,⟨Z982,(R Z5204 u56 56),Z982,Z982⟩,⟨(R u103 Z1809 103),Z5980,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2781,(R Z6794 u88 88),Z2781,Z2781⟩⟩,⟨⟨Z249,(R (R Z4539 u32 32) u56 56),Z249,Z249⟩,⟨Z1116,(R Z5350 u62 62),Z1116,Z1116⟩,⟨(R u109 Z2121 109),Z6156,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u60 Z3060 60),(R Z6924 u104 104),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z491,(R (R Z4802 u32 32) u72 72),Z491,Z491⟩,⟨Z1328,(R (R Z5504 u56 56) u62 62),Z1328,Z1328⟩,⟨(R u109 Z2319 109),Z6416,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3467,(R Z7150 u104 104),Z3467,Z3467⟩⟩,⟨⟨Z724,(R Z5077 u32 32),Z724,Z724⟩,⟨(R Z1460 u76 76),(R Z5678 u62 62),(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R u113 (R u98 Z2558 98) 113),(R Z6610 u104 104),(R u113 (R u98 Z2558 98) 113),(R u113 (R u98 Z2558 98) 113)⟩,⟨Z3733,Z7492,Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z88,(R Z4247 u62 62),(R Z7797 u104 104),Z88⟩,⟨Z999,(R Z5247 u32 32),Z999,Z999⟩,⟨(R u98 Z1847 98),Z6018,(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R Z2835 u127 127),(R (R Z6821 u88 88) u104 104),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R Z294 u72 72),(R (R Z4659 u56 56) u106 106),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1149,(R Z5378 u56 56),Z1149,Z1149⟩,⟨Z2212,Z6210,Z2212,Z2212⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6979 u88 88),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z528,(R (R Z4831 u72 72) u106 106),Z528,Z528⟩,⟨(R Z1355 u94 94),(R Z5554 u48 48),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u109 Z2363 109),(R Z6452 u88 88),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3533,(R (R Z7230 u88 88) u104 104),Z3533,Z3533⟩⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),Z5103,(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨(R u93 Z1494 93),(R Z5719 u32 32),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2612 113),Z6660,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3821,(R Z7514 u104 104),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4334,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1023,(R Z5273 u56 56),Z1023,Z1023⟩,⟨Z1940,Z6058,Z1940,Z1940⟩,⟨Z2946,Z6853,Z2946,Z2946⟩⟩,⟨⟨(R u103 Z344 103),(R Z4756 u72 72),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1192,Z5422,Z1192,Z1192⟩,⟨Z2239,(R Z6262 u104 104),Z2239,Z2239⟩,⟨Z3351,(R Z7041 u88 88),Z3351,Z3351⟩⟩,⟨⟨(R u12 Z568 12),(R (R (R Z4857 u32 32) u62 62) u72 72),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨Z1388,(R (R Z5603 u32 32) u48 48),Z1388,Z1388⟩,⟨(R u49 Z2491 49),(R Z6488 u88 88),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3575,Z7285,Z3575,Z3575⟩⟩,⟨⟨Z906,(R Z5138 u32 32),Z906,Z906⟩,⟨(R u93 Z1580 93),(R (R Z5769 u48 48) u106 106),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R Z2675 u124 124),Z6713,(R Z2675 u124 124),(R Z2675 u124 124)⟩,⟨(R Z3990 u72 72),Z7559,(R Z3990 u72 72),(R Z3990 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4134,(R Z7641 u88 88),(R u1 Z18 1)⟩,⟨Z959,(R Z5179 u56 56),Z959,Z959⟩,⟨Z1765,(R (R Z5853 u48 48) u56 56),Z1765,Z1765⟩,⟨Z2768,Z6753,Z2768,Z2768⟩⟩,⟨⟨(R (R Z193 u72 72) u76 76),(R Z4494 u48 48),(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨(R u93 Z1082 93),(R Z5322 u48 48),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R (R u103 Z2025 103) u104 104),Z6118,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨(R (R Z3047 u124 124) u127 127),Z6903,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4787 u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1281 93),(R Z5466 u106 106),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u45 Z2299 45),Z6378,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3439,(R Z7107 u88 88),Z3439,Z3439⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5057,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u60 Z1417 60),(R Z5653 u32 32),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u49 Z2526 49),Z6582,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3689,Z7350,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4198,Z7716,(R u1 Z41 1)⟩,⟨Z986,Z5213,Z986,Z986⟩,⟨Z1823,Z5988,Z1823,Z1823⟩,⟨Z2785,Z6799,Z2785,Z2785⟩⟩,⟨⟨Z262,(R Z4563 u106 106),Z262,Z262⟩,⟨Z1120,(R Z5358 u48 48),Z1120,Z1120⟩,⟨Z2152,Z6178,Z2152,Z2152⟩,⟨(R u64 (R u60 Z3064 60) 64),(R Z6947 u88 88),(R u64 (R u60 Z3064 60) 64),(R u64 (R u60 Z3064 60) 64)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z4807 u72 72),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1333,Z5522,Z1333,Z1333⟩,⟨(R u109 Z2323 109),Z6424,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3495,Z7177,Z3495,Z3495⟩⟩,⟨⟨(R Z748 u16 16),(R Z5083 u48 48),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R Z1465 u76 76) u124 124),(R Z5693 u48 48),(R (R Z1465 u76 76) u124 124),(R (R Z1465 u76 76) u124 124)⟩,⟨(R u49 Z2578 49),(R Z6622 u104 104),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3741,Z7497,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4294 u48 48),(R Z7810 u104 104),(R u1 Z92 1)⟩,⟨Z1003,Z5252,Z1003,Z1003⟩,⟨Z1854,Z6029,Z1854,Z1854⟩,⟨(R (R Z2889 u88 88) u104 104),(R Z6826 u88 88),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨Z298,(R Z4687 u62 62),Z298,Z298⟩,⟨Z1160,(R Z5388 u62 62),Z1160,Z1160⟩,⟨Z2220,Z6218,Z2220,Z2220⟩,⟨(R Z3209 u94 94),Z6986,(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨Z554,(R (R Z4836 u62 62) u72 72),Z554,Z554⟩,⟨Z1360,(R Z5573 u56 56),Z1360,Z1360⟩,⟨(R u45 Z2395 45),(R (R Z6464 u88 88) u104 104),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3542,(R Z7240 u104 104),Z3542,Z3542⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),Z5117,(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u93 Z1498 93),(R (R Z5732 u32 32) u106 106),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2616 113),Z6674,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3860,(R Z7531 u104 104),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4355 u56 56),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1030,(R Z5280 u48 48),Z1030,Z1030⟩,⟨Z1948,(R Z6070 u104 104),Z1948,Z1948⟩,⟨Z2979,(R Z6859 u104 104),Z2979,Z2979⟩⟩,⟨⟨Z354,(R (R Z4761 u72 72) u106 106),Z354,Z354⟩,⟨(R Z1196 u88 88),(R Z5438 u48 48),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u60 Z2245 60),Z6274,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z3359,(R Z7056 u88 88),Z3359,Z3359⟩⟩,⟨⟨(R u12 Z575 12),(R (R Z4864 u56 56) u72 72),(R u12 Z575 12),(R u12 Z575 12)⟩,⟨Z1392,(R Z5610 u106 106),Z1392,Z1392⟩,⟨(R u49 Z2501 49),(R Z6504 u104 104),(R u49 Z2501 49),(R u49 Z2501 49)⟩,⟨Z3593,Z7309,Z3593,Z3593⟩⟩,⟨⟨Z921,(R (R Z5143 u32 32) u48 48),Z921,Z921⟩,⟨(R u93 Z1591 93),(R Z5777 u62 62),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R Z2680 u124 124),Z6720,(R Z2680 u124 124),(R Z2680 u124 124)⟩,⟨(R Z3999 u72 72),(R Z7571 u88 88),(R Z3999 u72 72),(R Z3999 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4154,(R Z7667 u88 88),(R u65 Z22 65)⟩,⟨Z968,(R (R Z5188 u56 56) u62 62),Z968,Z968⟩,⟨Z1789,Z5953,Z1789,Z1789⟩,⟨Z2773,Z6758,Z2773,Z2773⟩⟩,⟨⟨(R u65 Z221 65),(R Z4515 u32 32),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1096,Z5330,Z1096,Z1096⟩,⟨(R u103 Z2029 103),Z6134,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R Z3051 u127 127),(R Z6909 u104 104),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z455,(R (R Z4792 u72 72) u106 106),Z455,Z455⟩,⟨(R u93 Z1293 93),Z5475,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u45 Z2310 45),Z6392,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3455,(R Z7116 u88 88),Z3455,Z3455⟩⟩,⟨⟨(R Z692 u16 16),Z5063,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u12 Z1427 12),(R (R Z5661 u32 32) u62 62),(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u113 Z2550 113),Z6590,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3710,(R Z7375 u104 104),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4211 u32 32),(R Z7773 u104 104),(R u65 Z64 65)⟩,⟨Z991,(R Z5228 u106 106),Z991,Z991⟩,⟨Z1827,(R Z6000 u104 104),Z1827,Z1827⟩,⟨(R (R Z2810 u39 39) u56 56),(R Z6806 u88 88),(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨Z270,(R Z4595 u106 106),Z270,Z270⟩,⟨Z1131,(R Z5364 u32 32),Z1131,Z1131⟩,⟨(R Z2160 u34 34),(R Z6186 u88 88),(R Z2160 u34 34),(R Z2160 u34 34)⟩,⟨(R u60 Z3068 60),Z6953,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z512,(R (R Z4815 u32 32) u72 72),Z512,Z512⟩,⟨Z1341,(R Z5532 u32 32),Z1341,Z1341⟩,⟨(R u109 Z2328 109),Z6432,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3505,Z7202,Z3505,Z3505⟩⟩,⟨⟨(R u80 Z757 80),(R Z5091 u32 32),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u29 Z1473 29),(R (R Z5700 u48 48) u62 62),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u49 Z2588 49),Z6634,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3773,(R (R Z7504 u88 88) u104 104),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4314,Z7821,(R u1 Z102 1)⟩,⟨Z1007,(R Z5258 u32 32),Z1007,Z1007⟩,⟨Z1864,Z6036,Z1864,Z1864⟩,⟨Z2893,Z6832,Z2893,Z2893⟩⟩,⟨⟨Z314,(R (R Z4701 u48 48) u62 62),Z314,Z314⟩,⟨Z1169,(R Z5403 u48 48),Z1169,Z1169⟩,⟨Z2224,Z6238,Z2224,Z2224⟩,⟨Z3318,(R Z7012 u104 104),Z3318,Z3318⟩⟩,⟨⟨Z558,(R (R Z4844 u48 48) u72 72),Z558,Z558⟩,⟨Z1374,(R (R Z5582 u56 56) u62 62),Z1374,Z1374⟩,⟨(R u109 Z2412 109),(R Z6472 u88 88),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3550,Z7259,Z3550,Z3550⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5125 u62 62),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1508 29),(R (R Z5738 u32 32) u48 48),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u60 Z2648 60),Z6681,(R u60 Z2648 60),(R u60 Z2648 60)⟩,⟨Z3875,(R Z7540 u104 104),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u12 Z152 12),Z4374,(R u12 Z152 12),(R u12 Z152 12)⟩,⟨(R Z1037 u88 88),(R (R Z5294 u56 56) u106 106),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u98 Z1957 98),Z6080,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R (R Z2995 u106 106) u124 124),Z6866,(R (R Z2995 u106 106) u124 124),(R (R Z2995 u106 106) u124 124)⟩⟩,⟨⟨Z360,(R Z4768 u72 72),Z360,Z360⟩,⟨Z1200,Z5448,Z1200,Z1200⟩,⟨(R u60 (R u12 Z2252 12) 60),Z6288,(R u60 (R u12 Z2252 12) 60),(R u60 (R u12 Z2252 12) 60)⟩,⟨Z3382,Z7082,Z3382,Z3382⟩⟩,⟨⟨(R u12 Z585 12),(R (R Z4871 u48 48) u72 72),(R u12 Z585 12),(R u12 Z585 12)⟩,⟨Z1396,(R Z5618 u106 106),Z1396,Z1396⟩,⟨(R u113 Z2508 113),Z6514,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3620,Z7314,Z3620,Z3620⟩⟩,⟨⟨Z927,(R Z5150 u106 106),Z927,Z927⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5802 u48 48),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2714 113),Z6728,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨(R (R Z4007 u32 32) u72 72),(R Z7576 u88 88),(R (R Z4007 u32 32) u72 72),(R (R Z4007 u32 32) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4169 u48 48),(R Z7683 u88 88),(R u65 Z28 65)⟩,⟨Z972,Z5199,Z972,Z972⟩,⟨(R u103 Z1798 103),Z5966,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨Z2777,(R Z6771 u104 104),Z2777,Z2777⟩⟩,⟨⟨(R u65 Z233 65),(R Z4531 u32 32),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1108,Z5342,Z1108,Z1108⟩,⟨(R (R (R Z2055 u39 39) u48 48) u56 56),Z6142,(R (R (R Z2055 u39 39) u48 48) u56 56),(R (R (R Z2055 u39 39) u48 48) u56 56)⟩,⟨(R u60 Z3056 60),Z6914,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u12 Z471 12),(R (R Z4797 u62 62) u72 72),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1321,(R Z5494 u48 48),Z1321,Z1321⟩,⟨(R u109 Z2315 109),(R Z6404 u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3462,(R Z7137 u104 104),Z3462,Z3462⟩⟩,⟨⟨Z696,(R Z5068 u48 48),Z696,Z696⟩,⟨Z1440,(R Z5670 u62 62),Z1440,Z1440⟩,⟨(R u113 (R u98 Z2554 98) 113),(R Z6602 u104 104),(R u113 (R u98 Z2554 98) 113),(R u113 (R u98 Z2554 98) 113)⟩,⟨Z3718,Z7393,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R Z4233 u48 48),Z7784,(R u98 (R u65 Z68 65) 98)⟩,⟨Z995,Z5241,Z995,Z995⟩,⟨Z1837,Z6008,Z1837,Z1837⟩,⟨Z2820,Z6811,Z2820,Z2820⟩⟩,⟨⟨Z290,(R Z4615 u62 62),Z290,Z290⟩,⟨(R (R Z1145 u88 88) u94 94),(R (R Z5371 u32 32) u62 62),(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨Z2198,Z6198,Z2198,Z2198⟩,⟨(R u60 Z3072 60),(R (R Z6974 u88 88) u104 104),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R u12 Z519 12),(R (R Z4824 u62 62) u72 72),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨Z1348,(R (R Z5540 u32 32) u62 62),Z1348,Z1348⟩,⟨(R u45 Z2338 45),Z6442,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3527,Z7208,Z3527,Z3527⟩⟩,⟨⟨(R u80 Z806 80),Z5096,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u93 Z1490 93),(R Z5711 u32 32),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2602 113),Z6648,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3799,(R Z7508 u88 88),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4326 u32 32),Z7840,(R u65 Z116 65)⟩,⟨Z1014,(R (R Z5266 u32 32) u62 62),Z1014,Z1014⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6052,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u113 Z2933 113),Z6837,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z340,(R Z4751 u72 72),Z340,Z340⟩,⟨Z1186,(R (R Z5410 u48 48) u62 62),Z1186,Z1186⟩,⟨Z2235,(R Z6248 u88 88),Z2235,Z2235⟩,⟨Z3327,Z7020,Z3327,Z3327⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4850 u32 32) u72 72),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1382,(R Z5596 u62 62),Z1382,Z1382⟩,⟨(R u80 Z2468 80),(R Z6480 u88 88),(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3568,Z7275,Z3568,Z3568⟩⟩,⟨⟨Z894,Z5132,Z894,Z894⟩,⟨(R u63 (R u29 Z1566 29) 63),(R (R (R Z5745 u32 32) u48 48) u62 62),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨Z2664,Z6694,Z2664,Z2664⟩,⟨(R Z3979 u72 72),(R Z7544 u104 104),(R Z3979 u72 72),(R Z3979 u72 72)⟩⟩⟩,⟨⟨⟨Z164,Z4422,Z164,Z164⟩,⟨(R Z1041 u88 88),(R Z5301 u62 62),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u98 Z1969 98),Z6090,(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨Z2999,Z6876,Z2999,Z2999⟩⟩,⟨⟨Z369,(R Z4775 u72 72),Z369,Z369⟩,⟨Z1213,(R Z5454 u32 32),Z1213,Z1213⟩,⟨Z2273,(R Z6356 u88 88),Z2273,Z2273⟩,⟨Z3392,(R Z7087 u104 104),Z3392,Z3392⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),(R (R (R Z4885 u56 56) u72 72) u106 106),(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨Z1407,(R (R Z5633 u48 48) u106 106),Z1407,Z1407⟩,⟨(R u113 Z2514 113),Z6524,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3651,Z7330,Z3651,Z3651⟩⟩,⟨⟨Z933,(R Z5158 u106 106),Z933,Z933⟩,⟨(R u98 Z1751 98),(R (R Z5809 u48 48) u62 62),(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨Z2731,(R Z6736 u88 88),Z2731,Z2731⟩,⟨(R (R Z4030 u48 48) u72 72),Z7599,(R (R Z4030 u48 48) u72 72),(R (R Z4030 u48 48) u72 72)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4123,(R Z7637 u88 88),(R u1 Z6 1)⟩,⟨Z954,(R (R Z5174 u56 56) u106 106),Z954,Z954⟩,⟨(R u98 (R Z1761 u97 97) 98),(R (R (R Z5843 u48 48) u56 56) u106 106),(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,⟨Z2762,Z6748,Z2762,Z2762⟩⟩,⟨⟨(R Z190 u72 72),(R Z4463 u62 62),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u93 Z1070 93),(R Z5316 u32 32),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u103 Z2021 103),Z6108,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z3041,(R Z6893 u104 104),Z3041,Z3041⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4782 u62 62) u72 72),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1255 29),(R (R Z5460 u32 32) u56 56),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R (R Z2294 u76 76) u106 106) u124 124),(R Z6370 u104 104),(R (R (R Z2294 u76 76) u106 106) u124 124),(R (R (R Z2294 u76 76) u106 106) u124 124)⟩,⟨Z3433,Z7092,Z3433,Z3433⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R (R Z4894 u48 48) u56 56) u72 72),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1412,(R (R Z5643 u48 48) u56 56),Z1412,Z1412⟩,⟨Z2522,Z6576,Z2522,Z2522⟩,⟨Z3672,Z7344,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4183 u62 62),(R Z7709 u104 104),(R u1 Z36 1)⟩,⟨Z983,Z5210,Z983,Z983⟩,⟨(R u103 Z1810 103),(R Z5982 u88 88),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨Z2782,Z6795,Z2782,Z2782⟩⟩,⟨⟨Z255,(R (R Z4546 u32 32) u62 62),Z255,Z255⟩,⟨Z1117,(R Z5352 u32 32),Z1117,Z1117⟩,⟨(R u109 Z2122 109),Z6158,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u60 Z3061 60),Z6925,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z502,(R Z4803 u72 72),Z502,Z502⟩,⟨Z1329,(R Z5516 u48 48),Z1329,Z1329⟩,⟨(R u109 Z2320 109),(R Z6418 u104 104),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3488,Z7161,Z3488,Z3488⟩⟩,⟨⟨(R Z745 u16 16),Z5078,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R (R Z1462 u76 76) u124 124),(R (R Z5688 u48 48) u106 106),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨Z2575,(R Z6614 u104 104),Z2575,Z2575⟩,⟨Z3735,(R Z7493 u104 104),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4254,(R Z7801 u104 104),(R u1 Z89 1)⟩,⟨Z1000,Z5248,Z1000,Z1000⟩,⟨(R u98 Z1848 98),Z6020,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨Z2867,(R Z6822 u88 88),Z2867,Z2867⟩⟩,⟨⟨(R Z295 u72 72),(R (R Z4666 u62 62) u106 106),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1154,(R Z5380 u62 62),Z1154,Z1154⟩,⟨Z2217,Z6212,Z2217,Z2217⟩,⟨(R (R Z3206 u94 94) u128 128),(R Z6980 u88 88),(R (R Z3206 u94 94) u128 128),(R (R Z3206 u94 94) u128 128)⟩⟩,⟨⟨Z531,(R Z4832 u72 72),Z531,Z531⟩,⟨(R Z1356 u94 94),(R (R Z5567 u48 48) u106 106),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u109 Z2364 109),(R Z6458 u88 88),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3536,(R Z7231 u88 88),Z3536,Z3536⟩⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),Z5105,(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R u93 Z1495 93),(R (R Z5720 u32 32) u48 48),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2613 113),Z6664,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3825,Z7515,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4335,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1024,(R Z5275 u62 62),Z1024,Z1024⟩,⟨(R Z1945 u34 34),Z6060,(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨(R u60 Z2950 60),Z6854,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R u103 Z345 103),(R (R Z4757 u32 32) u72 72),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1193,(R Z5426 u48 48),Z1193,Z1193⟩,⟨Z2240,Z6268,Z2240,Z2240⟩,⟨Z3352,Z7042,Z3352,Z3352⟩⟩,⟨⟨(R u12 Z569 12),(R Z4859 u72 72),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨Z1389,(R (R Z5604 u32 32) u56 56),Z1389,Z1389⟩,⟨(R u49 Z2495 49),Z6498,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3578,Z7290,Z3578,Z3578⟩⟩,⟨⟨Z907,(R Z5139 u32 32),Z907,Z907⟩,⟨(R u93 Z1581 93),(R (R Z5770 u56 56) u106 106),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R Z2676 u124 124),Z6714,(R Z2676 u124 124),(R Z2676 u124 124)⟩,⟨(R Z3991 u72 72),Z7562,(R Z3991 u72 72),(R Z3991 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4146 u32 32),(R (R Z7660 u88 88) u104 104),(R u65 Z19 65)⟩,⟨Z960,(R Z5181 u62 62),Z960,Z960⟩,⟨(R Z1786 u39 39),(R (R Z5855 u48 48) u62 62),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨Z2769,Z6755,Z2769,Z2769⟩⟩,⟨⟨Z194,(R Z4495 u48 48),Z194,Z194⟩,⟨(R u93 Z1083 93),(R Z5323 u56 56),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R (R u103 Z2026 103) u104 104),Z6120,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨(R (R Z3048 u124 124) u127 127),Z6904,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4788 u32 32) u72 72),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1286 93),(R Z5468 u48 48),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u45 Z2301 45),Z6380,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3451,(R (R Z7110 u88 88) u104 104),Z3451,Z3451⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5058,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u12 Z1421 12),(R Z5657 u32 32),(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u49 Z2529 49),Z6584,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3691,Z7351,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4202,Z7725,(R u1 Z43 1)⟩,⟨Z988,(R Z5215 u106 106),Z988,Z988⟩,⟨Z1824,Z5994,Z1824,Z1824⟩,⟨Z2786,Z6800,Z2786,Z2786⟩⟩,⟨⟨Z263,Z4567,Z263,Z263⟩,⟨Z1121,(R Z5359 u56 56),Z1121,Z1121⟩,⟨(R Z2157 u34 34),Z6180,(R Z2157 u34 34),(R Z2157 u34 34)⟩,⟨(R u64 (R u60 Z3065 60) 64),Z6948,(R u64 (R u60 Z3065 60) 64),(R u64 (R u60 Z3065 60) 64)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R Z4808 u48 48) u72 72),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1335,(R Z5527 u48 48),Z1335,Z1335⟩,⟨(R u109 Z2324 109),Z6426,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3498,(R Z7180 u104 104),Z3498,Z3498⟩⟩,⟨⟨Z750,(R Z5084 u56 56),Z750,Z750⟩,⟨(R u29 Z1468 29),(R Z5694 u56 56),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u49 Z2579 49),(R Z6624 u104 104),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3756,Z7499,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4295 u48 48),(R Z7815 u104 104),(R u1 Z99 1)⟩,⟨Z1004,(R Z5253 u48 48),Z1004,Z1004⟩,⟨(R u98 Z1858 98),Z6030,(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨(R (R (R Z2890 u88 88) u104 104) u128 128),(R Z6827 u88 88),(R (R (R Z2890 u88 88) u104 104) u128 128),(R (R (R Z2890 u88 88) u104 104) u128 128)⟩⟩,⟨⟨(R Z299 u72 72),(R (R Z4693 u48 48) u56 56),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1161,(R (R Z5398 u48 48) u106 106),Z1161,Z1161⟩,⟨Z2221,Z6220,Z2221,Z2221⟩,⟨(R u64 (R u63 Z3216 63) 64),Z6990,(R u64 (R u63 Z3216 63) 64),(R u64 (R u63 Z3216 63) 64)⟩⟩,⟨⟨Z555,(R Z4839 u72 72),Z555,Z555⟩,⟨Z1368,(R Z5575 u62 62),Z1368,Z1368⟩,⟨(R u63 (R u45 Z2398 45) 63),(R Z6466 u88 88),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3545,Z7241,Z3545,Z3545⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5118,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R u93 Z1499 93) u94 94),(R (R (R Z5733 u32 32) u48 48) u106 106),(R (R u93 Z1499 93) u94 94),(R (R u93 Z1499 93) u94 94)⟩,⟨(R u113 Z2617 113),Z6676,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3861,Z7532,Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z141,(R Z4362 u62 62),Z141,Z141⟩,⟨Z1031,(R Z5281 u56 56),Z1031,Z1031⟩,⟨(R Z1949 u34 34),Z6074,(R Z1949 u34 34),(R Z1949 u34 34)⟩,⟨Z2990,(R Z6860 u104 104),Z2990,Z2990⟩⟩,⟨⟨Z356,(R Z4762 u72 72),Z356,Z356⟩,⟨(R Z1197 u88 88),(R Z5439 u56 56),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u12 Z2246 12),Z6278,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3366,Z7057,Z3366,Z3366⟩⟩,⟨⟨(R u12 Z579 12),(R (R Z4866 u62 62) u72 72),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨Z1393,Z5611,Z1393,Z1393⟩,⟨(R u49 Z2505 49),Z6508,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3594,Z7311,Z3594,Z3594⟩⟩,⟨⟨Z922,(R (R Z5144 u32 32) u56 56),Z922,Z922⟩,⟨(R u93 Z1593 93),(R (R Z5781 u48 48) u62 62),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2682 49),(R Z6723 u104 104),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨(R Z4002 u72 72),(R Z7572 u88 88),(R Z4002 u72 72),(R Z4002 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4155,(R Z7671 u88 88),(R u65 Z24 65)⟩,⟨Z969,Z5193,Z969,Z969⟩,⟨(R Z1791 u39 39),Z5954,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2774,Z6761,Z2774,Z2774⟩⟩,⟨⟨(R u65 Z226 65),(R Z4519 u32 32),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1098,(R Z5335 u48 48),Z1098,Z1098⟩,⟨Z2043,Z6136,Z2043,Z2043⟩,⟨(R u64 (R u60 Z3053 60) 64),Z6910,(R u64 (R u60 Z3053 60) 64),(R u64 (R u60 Z3053 60) 64)⟩⟩,⟨⟨Z459,(R Z4793 u72 72),Z459,Z459⟩,⟨(R u93 Z1299 93),(R Z5476 u48 48),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R (R u45 Z2312 45) u61 61),Z6394,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3456,(R Z7120 u104 104),Z3456,Z3456⟩⟩,⟨⟨(R Z693 u16 16),Z5064,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u60 Z1428 60),Z5663,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u113 (R u98 Z2551 98) 113),Z6592,(R u113 (R u98 Z2551 98) 113),(R u113 (R u98 Z2551 98) 113)⟩,⟨Z3712,Z7381,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z4219,(R Z7774 u104 104),(R u98 (R u65 Z65 65) 98)⟩,⟨Z992,(R Z5230 u48 48),Z992,Z992⟩,⟨Z1828,Z6002,Z1828,Z1828⟩,⟨(R u103 Z2816 103),Z6807,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z281,Z4599,Z281,Z281⟩,⟨Z1140,(R (R Z5366 u32 32) u106 106),Z1140,Z1140⟩,⟨(R Z2162 u34 34),(R Z6188 u88 88),(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨(R u64 (R u60 Z3069 60) 64),Z6957,(R u64 (R u60 Z3069 60) 64),(R u64 (R u60 Z3069 60) 64)⟩⟩,⟨⟨(R u12 Z513 12),(R Z4816 u72 72),(R u12 Z513 12),(R u12 Z513 12)⟩,⟨Z1342,(R Z5536 u32 32),Z1342,Z1342⟩,⟨Z2329,Z6434,Z2329,Z2329⟩,⟨Z3506,(R Z7203 u88 88),Z3506,Z3506⟩⟩,⟨⟨(R u80 Z758 80),Z5092,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u29 Z1477 29),(R (R Z5703 u56 56) u62 62),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u49 Z2589 49),Z6636,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3793,(R Z7505 u88 88),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4318,Z7825,(R u1 Z103 1)⟩,⟨Z1008,(R (R Z5261 u32 32) u106 106),Z1008,Z1008⟩,⟨(R Z1869 u104 104),Z6038,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u113 Z2921 113),Z6833,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z321,(R (R Z4702 u48 48) u62 62),Z321,Z321⟩,⟨Z1170,(R Z5404 u56 56),Z1170,Z1170⟩,⟨Z2225,Z6242,Z2225,Z2225⟩,⟨Z3319,(R Z7013 u104 104),Z3319,Z3319⟩⟩,⟨⟨(R Z559 u76 76),(R (R Z4845 u56 56) u72 72),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1377,(R Z5587 u32 32),Z1377,Z1377⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z6474 u88 88),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3563,(R Z7265 u104 104),Z3563,Z3563⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5127 u32 32),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1553,(R (R Z5739 u32 32) u56 56),Z1553,Z1553⟩,⟨(R Z2651 u56 56),Z6682,(R Z2651 u56 56),(R Z2651 u56 56)⟩,⟨Z3880,(R Z7541 u104 104),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),(R Z4378 u32 32),(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R Z1038 u88 88),(R (R Z5296 u62 62) u106 106),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1960,Z6082,Z1960,Z1960⟩,⟨(R (R Z2996 u106 106) u124 124),Z6867,(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨Z363,(R Z4769 u72 72),Z363,Z363⟩,⟨Z1202,(R Z5449 u48 48),Z1202,Z1202⟩,⟨(R u12 Z2257 12),Z6350,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3384,(R Z7083 u88 88),Z3384,Z3384⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R (R Z4874 u62 62) u72 72),(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨Z1402,(R Z5620 u48 48),Z1402,Z1402⟩,⟨(R u113 Z2510 113),Z6516,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3642,Z7316,Z3642,Z3642⟩⟩,⟨⟨Z930,(R Z5152 u48 48),Z930,Z930⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5803 u56 56),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2719 113),Z6729,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨(R Z4015 u72 72),(R Z7580 u104 104),(R Z4015 u72 72),(R Z4015 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4170 u48 48),(R Z7697 u104 104),(R u65 Z29 65)⟩,⟨Z979,(R Z5201 u106 106),Z979,Z979⟩,⟨Z1799,Z5974,Z1799,Z1799⟩,⟨Z2778,Z6772,Z2778,Z2778⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4534 u32 32) u48 48),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1111,(R Z5345 u106 106),Z1111,Z1111⟩,⟨(R (R Z2056 u48 48) u56 56),Z6146,(R (R Z2056 u48 48) u56 56),(R (R Z2056 u48 48) u56 56)⟩,⟨(R u64 (R u60 Z3057 60) 64),Z6915,(R u64 (R u60 Z3057 60) 64),(R u64 (R u60 Z3057 60) 64)⟩⟩,⟨⟨(R u12 Z472 12),(R Z4799 u72 72),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1322,(R Z5497 u62 62),Z1322,Z1322⟩,⟨(R u109 Z2316 109),Z6406,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3463,(R Z7145 u104 104),Z3463,Z3463⟩⟩,⟨⟨(R u80 Z708 80),(R Z5069 u56 56),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨Z1441,Z5674,Z1441,Z1441⟩,⟨(R u113 Z2555 113),(R Z6604 u104 104),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3719,Z7395,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4234 u48 48),Z7785,(R u65 Z69 65)⟩,⟨Z996,(R Z5242 u48 48),Z996,Z996⟩,⟨Z1838,Z6010,Z1838,Z1838⟩,⟨(R u103 Z2823 103),Z6812,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z291,(R Z4651 u106 106),Z291,Z291⟩,⟨(R Z1146 u94 94),(R Z5375 u106 106),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z2209,Z6200,Z2209,Z2209⟩,⟨(R u60 Z3076 60),(R Z6975 u88 88),(R u60 Z3076 60),(R u60 Z3076 60)⟩⟩,⟨⟨(R u12 Z520 12),(R (R Z4827 u32 32) u72 72),(R u12 Z520 12),(R u12 Z520 12)⟩,⟨Z1349,(R Z5546 u48 48),Z1349,Z1349⟩,⟨(R u109 Z2357 109),Z6444,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3528,(R Z7215 u88 88),Z3528,Z3528⟩⟩,⟨⟨(R u80 Z807 80),(R Z5097 u48 48),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u93 Z1491 93),(R (R Z5712 u32 32) u48 48),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2603 113),Z6654,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3800,(R Z7509 u88 88),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4327 u32 32),Z7844,(R u65 Z117 65)⟩,⟨Z1017,Z5268,Z1017,Z1017⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z6053 u88 88),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u113 Z2934 113),(R Z6848 u104 104),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u103 Z341 103),(R Z4752 u72 72),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1187,(R (R Z5413 u56 56) u62 62),Z1187,Z1187⟩,⟨Z2236,Z6252,Z2236,Z2236⟩,⟨Z3333,Z7025,Z3333,Z3333⟩⟩,⟨⟨(R Z563 u76 76),(R (R Z4853 u32 32) u72 72),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1383,(R Z5598 u32 32),Z1383,Z1383⟩,⟨(R u80 Z2474 80),(R Z6482 u88 88),(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3569,Z7276,Z3569,Z3569⟩⟩,⟨⟨Z900,(R Z5133 u48 48),Z900,Z900⟩,⟨(R u29 Z1567 29),(R (R (R Z5748 u32 32) u56 56) u62 62),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2666,Z6696,Z2666,Z2666⟩,⟨(R Z3982 u72 72),Z7546,(R Z3982 u72 72),(R Z3982 u72 72)⟩⟩⟩,⟨⟨⟨Z177,(R Z4426 u32 32),Z177,Z177⟩,⟨Z1042,(R (R Z5303 u48 48) u56 56),Z1042,Z1042⟩,⟨(R Z1974 u104 104),Z6092,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u63 (R u60 Z3005 60) 63),Z6884,(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨Z372,(R (R Z4777 u72 72) u106 106),Z372,Z372⟩,⟨(R Z1224 u56 56),(R Z5455 u32 32),(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨(R (R Z2290 u76 76) u106 106),Z6358,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨Z3393,Z7088,Z3393,Z3393⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),(R (R (R Z4887 u62 62) u72 72) u106 106),(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨Z1408,(R (R Z5634 u56 56) u106 106),Z1408,Z1408⟩,⟨(R u113 Z2515 113),Z6526,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3652,(R Z7332 u88 88),Z3652,Z3652⟩⟩,⟨⟨Z934,Z5159,Z934,Z934⟩,⟨(R u98 Z1754 98),(R (R Z5812 u56 56) u62 62),(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨Z2734,Z6737,Z2734,Z2734⟩,⟨(R (R Z4031 u48 48) u72 72),(R Z7606 u104 104),(R (R Z4031 u48 48) u72 72),(R (R Z4031 u48 48) u72 72)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4126,(R Z7639 u88 88),(R u1 Z7 1)⟩,⟨Z957,(R (R Z5176 u62 62) u106 106),Z957,Z957⟩,⟨(R (R u98 (R Z1762 u97 97) 98) u106 106),(R (R (R Z5845 u48 48) u62 62) u106 106),(R (R u98 (R Z1762 u97 97) 98) u106 106),(R (R u98 (R Z1762 u97 97) 98) u106 106)⟩,⟨Z2763,Z6750,Z2763,Z2763⟩⟩,⟨⟨(R Z191 u76 76),(R Z4470 u32 32),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u93 Z1076 93),Z5317,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u103 Z2022 103),Z6114,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z3045,Z6899,Z3045,Z3045⟩⟩,⟨⟨(R u65 Z434 65),(R Z4784 u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1260 29),(R (R Z5462 u32 32) u62 62),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u45 Z2297 45),(R Z6372 u104 104),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3434,Z7093,Z3434,Z3434⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R (R Z4896 u48 48) u62 62) u72 72),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1413,(R (R Z5645 u48 48) u62 62),Z1413,Z1413⟩,⟨(R u49 Z2523 49),Z6578,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3674,(R Z7345 u104 104),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4190,(R Z7710 u104 104),(R u1 Z37 1)⟩,⟨Z984,(R Z5211 u32 32),Z984,Z984⟩,⟨(R Z1815 u97 97),(R Z5984 u88 88),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2783,Z6797,Z2783,Z2783⟩⟩,⟨⟨Z256,(R (R Z4547 u32 32) u62 62),Z256,Z256⟩,⟨Z1118,Z5354,Z1118,Z1118⟩,⟨(R u109 Z2128 109),Z6162,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u60 Z3062 60),Z6926,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R Z506 u76 76),(R Z4804 u72 72),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1330,(R Z5517 u56 56),Z1330,Z1330⟩,⟨(R u109 Z2321 109),(R Z6420 u104 104),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3489,Z7165,Z3489,Z3489⟩⟩,⟨⟨(R Z746 u16 16),Z5079,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R Z1463 u76 76) u124 124),(R (R Z5689 u56 56) u106 106),(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,⟨(R u49 Z2576 49),(R Z6616 u104 104),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3737,Z7494,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4258,(R Z7805 u104 104),(R u1 Z90 1)⟩,⟨Z1001,Z5249,Z1001,Z1001⟩,⟨Z1852,Z6022,Z1852,Z1852⟩,⟨(R (R Z2887 u104 104) u128 128),(R Z6823 u88 88),(R (R Z2887 u104 104) u128 128),(R (R Z2887 u104 104) u128 128)⟩⟩,⟨⟨(R Z296 u72 72),(R (R Z4667 u62 62) u106 106),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1155,(R Z5383 u106 106),Z1155,Z1155⟩,⟨Z2218,Z6214,Z2218,Z2218⟩,⟨(R (R Z3207 u94 94) u128 128),(R Z6984 u104 104),(R (R Z3207 u94 94) u128 128),(R (R Z3207 u94 94) u128 128)⟩⟩,⟨⟨Z550,(R (R Z4833 u48 48) u72 72),Z550,Z550⟩,⟨(R Z1358 u94 94),(R (R Z5568 u56 56) u106 106),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u109 Z2365 109),(R Z6460 u88 88),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3539,(R Z7235 u88 88),Z3539,Z3539⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),(R Z5110 u48 48),(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u93 Z1496 93),(R (R Z5721 u32 32) u56 56),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2614 113),Z6666,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3830,Z7516,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4350 u48 48),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1025,(R Z5278 u106 106),Z1025,Z1025⟩,⟨(R Z1946 u34 34),Z6066,(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨(R u60 Z2961 60),(R Z6856 u104 104),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨(R u103 Z346 103),(R Z4758 u72 72),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1194,Z5433,Z1194,Z1194⟩,⟨Z2241,Z6270,Z2241,Z2241⟩,⟨Z3353,(R Z7045 u104 104),Z3353,Z3353⟩⟩,⟨⟨(R u12 Z573 12),(R Z4862 u72 72),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨Z1390,(R (R Z5606 u32 32) u62 62),Z1390,Z1390⟩,⟨(R u49 Z2497 49),Z6500,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3589,Z7307,Z3589,Z3589⟩⟩,⟨⟨Z908,(R (R Z5141 u32 32) u106 106),Z908,Z908⟩,⟨(R u93 Z1582 93),(R (R Z5772 u62 62) u106 106),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R Z2678 u124 124),Z6715,(R Z2678 u124 124),(R Z2678 u124 124)⟩,⟨(R Z3994 u72 72),(R Z7567 u88 88),(R Z3994 u72 72),(R Z3994 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4147 u32 32),(R (R Z7664 u88 88) u104 104),(R u65 Z20 65)⟩,⟨Z962,(R (R Z5183 u48 48) u56 56),Z962,Z962⟩,⟨(R Z1787 u39 39),(R (R Z5858 u56 56) u62 62),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2771,(R Z6756 u104 104),Z2771,Z2771⟩⟩,⟨⟨(R u1 Z195 1),(R Z4498 u56 56),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1091,Z5328,Z1091,Z1091⟩,⟨(R (R u103 Z2027 103) u104 104),(R Z6122 u88 88),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R Z3049 u124 124),(R Z6905 u88 88),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4789 u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1287 93),(R Z5469 u56 56),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u45 Z2305 45),Z6382,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3452,(R Z7111 u88 88),Z3452,Z3452⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5060,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u60 Z1422 60),(R (R Z5658 u32 32) u48 48),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u49 Z2531 49),Z6586,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3707,Z7368,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4206,(R Z7769 u104 104),(R u65 Z62 65)⟩,⟨Z989,(R Z5217 u48 48),Z989,Z989⟩,⟨Z1825,Z5996,Z1825,Z1825⟩,⟨Z2787,Z6802,Z2787,Z2787⟩⟩,⟨⟨Z267,(R Z4575 u56 56),Z267,Z267⟩,⟨Z1127,(R Z5361 u62 62),Z1127,Z1127⟩,⟨(R Z2158 u34 34),Z6182,(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨(R u60 Z3066 60),(R Z6951 u104 104),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R Z510 u106 106),(R (R Z4809 u56 56) u72 72),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1336,(R Z5528 u56 56),Z1336,Z1336⟩,⟨(R u109 Z2325 109),Z6428,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3500,Z7181,Z3500,Z3500⟩⟩,⟨⟨(R u80 Z755 80),(R Z5086 u62 62),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 Z1469 29),(R Z5696 u62 62),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u49 Z2586 49),Z6630,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3763,(R Z7501 u88 88),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4306 u62 62),Z7818,(R u1 Z100 1)⟩,⟨Z1005,(R Z5254 u56 56),Z1005,Z1005⟩,⟨(R u98 Z1859 98),Z6033,(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R (R (R Z2891 u88 88) u104 104) u128 128),Z6830,(R (R (R Z2891 u88 88) u104 104) u128 128),(R (R (R Z2891 u88 88) u104 104) u128 128)⟩⟩,⟨⟨Z300,(R (R Z4694 u48 48) u56 56),Z300,Z300⟩,⟨Z1165,(R (R Z5399 u56 56) u106 106),Z1165,Z1165⟩,⟨Z2222,Z6224,Z2222,Z2222⟩,⟨(R u63 (R Z3237 u61 61) 63),Z7003,(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨Z556,(R Z4840 u72 72),Z556,Z556⟩,⟨Z1369,(R (R Z5577 u48 48) u56 56),Z1369,Z1369⟩,⟨(R u109 Z2409 109),(R Z6468 u88 88),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3546,Z7245,Z3546,Z3546⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5122 u48 48),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1505 29),(R (R (R Z5734 u32 32) u56 56) u106 106),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2626,Z6678,Z2626,Z2626⟩,⟨Z3866,Z7533,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u12 Z146 12),(R Z4363 u62 62),(R u12 Z146 12),(R u12 Z146 12)⟩,⟨Z1035,(R Z5283 u62 62),Z1035,Z1035⟩,⟨(R Z1950 u34 34),Z6077,(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨(R (R Z2993 u106 106) u124 124),(R Z6861 u104 104),(R (R Z2993 u106 106) u124 124),(R (R Z2993 u106 106) u124 124)⟩⟩,⟨⟨Z357,(R (R Z4763 u48 48) u72 72),Z357,Z357⟩,⟨(R Z1198 u88 88),Z5444,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u60 Z2250 60),Z6280,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3373,(R Z7060 u104 104),Z3373,Z3373⟩⟩,⟨⟨(R u12 Z580 12),(R (R Z4869 u72 72) u106 106),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨Z1394,(R Z5612 u48 48),Z1394,Z1394⟩,⟨(R u113 Z2506 113),Z6510,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3595,(R Z7312 u104 104),Z3595,Z3595⟩⟩,⟨⟨Z923,(R (R Z5146 u32 32) u62 62),Z923,Z923⟩,⟨(R u80 Z1638 80),(R (R Z5797 u48 48) u106 106),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2708 113),Z6724,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨(R Z4003 u72 72),(R Z7574 u88 88),(R Z4003 u72 72),(R Z4003 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4163 u106 106),(R Z7676 u88 88),(R u65 Z25 65)⟩,⟨Z970,Z5195,Z970,Z970⟩,⟨(R u103 Z1796 103),Z5958,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2775,(R Z6767 u88 88),Z2775,Z2775⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4526 u32 32) u106 106),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1101,(R Z5336 u56 56),Z1101,Z1101⟩,⟨(R (R (R Z2051 u39 39) u48 48) u56 56),(R Z6138 u104 104),(R (R (R Z2051 u39 39) u48 48) u56 56),(R (R (R Z2051 u39 39) u48 48) u56 56)⟩,⟨(R u60 Z3054 60),Z6911,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u12 Z460 12),(R (R Z4794 u48 48) u72 72),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1304,(R Z5477 u56 56),Z1304,Z1304⟩,⟨(R u109 Z2313 109),Z6396,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3458,Z7121,Z3458,Z3458⟩⟩,⟨⟨(R Z694 u16 16),(R Z5066 u106 106),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u60 (R u12 Z1429 12) 60),(R Z5667 u48 48),(R u60 (R u12 Z1429 12) 60),(R u60 (R u12 Z1429 12) 60)⟩,⟨(R u113 Z2552 113),Z6594,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3715,Z7386,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4227 u106 106),Z7776,(R u65 Z66 65)⟩,⟨Z993,Z5235,Z993,Z993⟩,⟨Z1835,Z6004,Z1835,Z1835⟩,⟨Z2817,Z6809,Z2817,Z2817⟩⟩,⟨⟨Z282,(R Z4602 u48 48),Z282,Z282⟩,⟨(R (R Z1142 u88 88) u94 94),(R (R Z5368 u32 32) u48 48),(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨Z2189,Z6190,Z2189,Z2189⟩,⟨(R u64 (R u60 Z3070 60) 64),(R Z6959 u88 88),(R u64 (R u60 Z3070 60) 64),(R u64 (R u60 Z3070 60) 64)⟩⟩,⟨⟨(R u12 Z515 12),(R Z4820 u72 72),(R u12 Z515 12),(R u12 Z515 12)⟩,⟨Z1343,(R (R Z5537 u32 32) u48 48),Z1343,Z1343⟩,⟨(R u45 Z2334 45),Z6436,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3510,Z7204,Z3510,Z3510⟩⟩,⟨⟨Z767,Z5093,Z767,Z767⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z5708 u32 32),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u49 Z2590 49),Z6638,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3794,(R Z7506 u88 88),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4319,Z7830,(R u1 Z104 1)⟩,⟨Z1009,(R (R Z5263 u32 32) u48 48),Z1009,Z1009⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6046,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u113 Z2927 113),Z6834,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z323 u39 39),(R (R Z4703 u48 48) u62 62),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1172,(R Z5406 u62 62),Z1172,Z1172⟩,⟨Z2230,Z6244,Z2230,Z2230⟩,⟨Z3320,(R Z7014 u104 104),Z3320,Z3320⟩⟩,⟨⟨(R Z560 u76 76),(R (R Z4847 u62 62) u72 72),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1380,(R Z5593 u48 48),Z1380,Z1380⟩,⟨(R u109 Z2421 109),(R Z6476 u88 88),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3564,(R Z7266 u104 104),Z3564,Z3564⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5128,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1564 29),(R (R Z5741 u32 32) u62 62),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2660,Z6684,Z2660,Z2660⟩,⟨Z3881,(R Z7542 u104 104),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),(R Z4403 u48 48),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1039,(R Z5298 u48 48),Z1039,Z1039⟩,⟨(R u98 Z1967 98),Z6086,(R u98 Z1967 98),(R u98 Z1967 98)⟩,⟨(R Z2997 u106 106),Z6871,(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨Z365,(R Z4772 u72 72),Z365,Z365⟩,⟨Z1204,(R Z5450 u56 56),Z1204,Z1204⟩,⟨(R u60 (R u12 Z2258 12) 60),Z6352,(R u60 (R u12 Z2258 12) 60),(R u60 (R u12 Z2258 12) 60)⟩,⟨Z3385,Z7084,Z3385,Z3385⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R (R Z4883 u72 72) u106 106),(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨Z1403,(R Z5621 u56 56),Z1403,Z1403⟩,⟨(R u113 Z2511 113),Z6518,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3645,Z7318,Z3645,Z3645⟩⟩,⟨⟨Z931,(R Z5153 u56 56),Z931,Z931⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5805 u62 62),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2720 113),Z6731,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨(R (R Z4023 u72 72) u106 106),Z7582,(R (R Z4023 u72 72) u106 106),(R (R Z4023 u72 72) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4171 u48 48),Z7699,(R u65 Z31 65)⟩,⟨Z980,Z5202,Z980,Z980⟩,⟨Z1800,Z5976,Z1800,Z1800⟩,⟨Z2779,Z6777,Z2779,Z2779⟩⟩,⟨⟨Z244,(R (R Z4535 u32 32) u48 48),Z244,Z244⟩,⟨Z1112,(R Z5347 u48 48),Z1112,Z1112⟩,⟨Z2083,Z6150,Z2083,Z2083⟩,⟨(R u64 (R u60 Z3058 60) 64),(R Z6920 u88 88),(R u64 (R u60 Z3058 60) 64),(R u64 (R u60 Z3058 60) 64)⟩⟩,⟨⟨(R u12 Z475 12),(R Z4800 u72 72),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1323,(R (R Z5499 u48 48) u56 56),Z1323,Z1323⟩,⟨(R u109 Z2317 109),Z6408,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3464,(R Z7146 u104 104),Z3464,Z3464⟩⟩,⟨⟨Z715,Z5073,Z715,Z715⟩,⟨Z1444,(R Z5675 u48 48),Z1444,Z1444⟩,⟨(R u113 (R u98 Z2556 98) 113),(R Z6606 u104 104),(R u113 (R u98 Z2556 98) 113),(R u113 (R u98 Z2556 98) 113)⟩,⟨Z3722,(R Z7489 u88 88),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R Z4235 u48 48),Z7789,(R u98 (R u65 Z70 65) 98)⟩,⟨Z997,(R Z5243 u56 56),Z997,Z997⟩,⟨(R Z1840 u34 34),Z6014,(R Z1840 u34 34),(R Z1840 u34 34)⟩,⟨(R u103 Z2829 103),Z6814,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z292,(R (R Z4654 u48 48) u106 106),Z292,Z292⟩,⟨(R (R Z1147 u88 88) u94 94),Z5376,(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨Z2210,(R Z6202 u104 104),Z2210,Z2210⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6976 u88 88),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u12 Z522 12),(R Z4828 u72 72),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1353,(R Z5547 u56 56),Z1353,Z1353⟩,⟨(R u109 Z2358 109),(R Z6449 u88 88),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3530,Z7225,Z3530,Z3530⟩⟩,⟨⟨(R u80 Z813 80),(R Z5098 u56 56),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u93 Z1492 93),(R (R Z5713 u32 32) u56 56),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2604 113),Z6656,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3813,(R Z7510 u88 88),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4330,Z7846,(R u65 Z118 65)⟩,⟨Z1018,(R Z5270 u106 106),Z1018,Z1018⟩,⟨Z1924,(R Z6054 u88 88),Z1924,Z1924⟩,⟨(R u113 Z2939 113),Z6849,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u103 Z342 103),(R Z4753 u72 72),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1190,Z5418,Z1190,Z1190⟩,⟨Z2237,Z6258,Z2237,Z2237⟩,⟨Z3337,Z7029,Z3337,Z3337⟩⟩,⟨⟨Z564,(R (R (R Z4854 u32 32) u48 48) u72 72),Z564,Z564⟩,⟨Z1384,(R (R Z5601 u32 32) u106 106),Z1384,Z1384⟩,⟨(R (R Z2482 u104 104) u128 128),(R Z6484 u88 88),(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩,⟨Z3572,Z7280,Z3572,Z3572⟩⟩,⟨⟨Z901,(R Z5134 u56 56),Z901,Z901⟩,⟨(R u63 (R u29 Z1568 29) 63),(R Z5754 u106 106),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨Z2667,Z6702,Z2667,Z2667⟩,⟨(R Z3983 u72 72),Z7548,(R Z3983 u72 72),(R Z3983 u72 72)⟩⟩⟩,⟨⟨⟨Z183,(R Z4450 u48 48),Z183,Z183⟩,⟨(R u29 Z1044 29),(R (R Z5305 u48 48) u62 62),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u103 Z2015 103),Z6094,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u63 (R u60 Z3006 60) 63),Z6887,(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨(R Z374 u16 16),(R Z4778 u72 72),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R (R Z1226 u32 32) u56 56),(R (R Z5457 u32 32) u106 106),(R (R Z1226 u32 32) u56 56),(R (R Z1226 u32 32) u56 56)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u124 124),Z6360,(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R (R Z2291 u76 76) u106 106) u124 124)⟩,⟨Z3395,Z7089,Z3395,Z3395⟩⟩,⟨⟨Z618,(R (R Z4889 u48 48) u72 72),Z618,Z618⟩,⟨Z1409,(R (R Z5636 u62 62) u106 106),Z1409,Z1409⟩,⟨(R u113 Z2517 113),Z6528,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3653,(R (R Z7335 u88 88) u104 104),Z3653,Z3653⟩⟩,⟨⟨Z936,(R Z5160 u48 48),Z936,Z936⟩,⟨(R u98 Z1757 98),(R (R Z5838 u48 48) u106 106),(R u98 Z1757 98),(R u98 Z1757 98)⟩,⟨Z2744,(R Z6740 u104 104),Z2744,Z2744⟩,⟨(R (R Z4034 u56 56) u72 72),Z7625,(R (R Z4034 u56 56) u72 72),(R (R Z4034 u56 56) u72 72)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33218 ok33218)
