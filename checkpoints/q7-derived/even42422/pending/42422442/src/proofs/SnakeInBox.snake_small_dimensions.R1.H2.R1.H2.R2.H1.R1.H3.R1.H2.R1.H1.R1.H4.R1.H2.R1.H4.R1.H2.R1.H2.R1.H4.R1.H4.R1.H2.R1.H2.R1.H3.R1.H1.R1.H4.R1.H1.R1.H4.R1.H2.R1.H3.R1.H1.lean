import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1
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
private def s33011 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375485) (lf 891820483728162884) (lf 57349)) (node (lf 8633859947400709554314) (lf 12885540928) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 121509793800333) (lf 1130522263792844822) (lf 121509793800333) (lf 121509793800333)) (node (lf 17181819116) (lf 891789697402585100) (lf 17181819116) (lf 17181819116))) (node (node (lf 2751537159) (lf 15033983072) (lf 2751537159) (lf 2751537159)) (node (lf 134702322573461) (lf 7895990184446622285868) (lf 134702322573461) (lf 134702322573461)) (node (lf 119311441748119) (lf 129752774836272) (lf 119311441748119) (lf 119311441748119)) (node (lf 16712130805) (lf 1153011674492731412) (lf 16712130805) (lf 16712130805))) (node (node (lf 14161207443) (lf 918841539252813888) (lf 14161207443) (lf 14161207443)) (node (lf 1564851) (lf 963870381587415094) (lf 1564851) (lf 1564851)) (node (lf 8523604055) (lf 17181925456) (lf 8523604055) (lf 8523604055)) (node (lf 3293449) (lf 1153052356557783062) (lf 3293449) (lf 3293449))) (node (node (lf 1400995) (lf 7896071240443822080028) (lf 1400995) (lf 1400995)) (node (lf 11953832472922519257092) (lf 698140415009931276) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1958119) (lf 882806691161735176) (lf 1958119) (lf 1958119)) (node (lf 3162439) (lf 8707745999584586399782) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1597579) (lf 10469531676) (lf 972886377069412422) (lf 1597579)) (node (lf 1062952877763674252) (lf 14362001486) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 100949364644899552838074382) (lf 891802896575283236) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16443662517) (lf 675618014800035854) (lf 16443662517) (lf 16443662517))) (node (node (lf 13624254603) (lf 107213658636328) (lf 13624254603) (lf 13624254603)) (node (lf 1499191) (lf 9371864818334892130348) (lf 1499191) (lf 1499191)) (node (lf 6510288983) (lf 16845832272) (lf 6510288983) (lf 6510288983)) (node (lf 9445854497302812229816) (lf 1153030366190682132) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 5838659603) (lf 112161125417036) (lf 5838659603) (lf 5838659603)) (node (lf 499765) (lf 9371954901322555981888) (lf 499765) (lf 499765)) (node (lf 17248821469) (lf 140754334629998) (lf 17248821469) (lf 17248821469)) (node (lf 3473693) (lf 1071946878650023972) (lf 3473693) (lf 3473693))) (node (node (lf 8412526040113757855906) (lf 105564391079976) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 98531217821732469624815622) (lf 1071941932861472780) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1876137) (lf 8707754990291166740488) (lf 1876137) (lf 1876137)) (node (lf 3342673) (lf 108863999754288) (lf 3342673) (lf 3342673)))) (node (node (node (lf 10000343173) (lf 1144003926019784732) (lf 140753461166160) (lf 10000343173)) (node (lf 131403384938639) (lf 8264916056523206393896) (lf 131403384938639) (lf 131403384938639)) (node (lf 14430134419) (lf 137999849750566) (lf 14430134419) (lf 14430134419)) (node (lf 69826975162423) (lf 7969741115451901263886) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 13758472331) (lf 107213927071788) (lf 13758472331) (lf 13758472331)) (node (lf 135802505322647) (lf 8265006131814288850990) (lf 135802505322647) (lf 135802505322647)) (node (lf 16711885001) (lf 138001863278660) (lf 16711885001) (lf 16711885001)) (node (lf 141304358953151) (lf 828753600967917590) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 5972860937) (lf 1144050655733727352) (lf 5972860937) (lf 5972860937)) (node (lf 8523341879) (lf 138003205521435) (lf 8523341879) (lf 8523341879)) (node (lf 1892547) (lf 7305577260705321746440) (lf 1892547) (lf 1892547)) (node (lf 3359023) (lf 8781532974780047196196) (lf 3359023) (lf 3359023))) (node (node (lf 100617059360903) (lf 123156845821996) (lf 100617059360903) (lf 100617059360903)) (node (lf 44535120437257) (lf 972862741193359374) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315742797) (lf 666609716033650700) (lf 7315742797) (lf 7315742797)) (node (lf 3473761) (lf 140750776483888) (lf 3473761) (lf 3473761)))) (node (node (node (lf 4764852231) (lf 13087801408) (lf 4764852231) (lf 4764852231)) (node (lf 3691405331) (lf 9150485872852442087464) (lf 3691405331) (lf 3691405331)) (node (lf 1098999269854691524) (lf 1107976778201088038) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 140204310323383) (lf 972855590743834638) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1216014783430647814) (lf 819754099167117364) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 136902151184553) (lf 864790089736650804) (lf 136902151184553) (lf 136902151184553)) (node (lf 2056403) (lf 1130533262130511942) (lf 2056403) (lf 2056403)) (node (lf 3162371) (lf 101165136740374) (lf 3162371) (lf 3162371))) (node (node (lf 10537312397) (lf 9371702679952213475356) (lf 10537312397) (lf 10537312397)) (node (lf 17248559295) (lf 891797947497889800) (lf 17248559295) (lf 17248559295)) (node (lf 2007269) (lf 738665111048454152) (lf 2007269) (lf 2007269)) (node (lf 3506491) (lf 8781623046772594769956) (lf 3506491) (lf 3506491))) (node (node (lf 11342766245) (lf 112162266251316) (lf 11342766245) (lf 11342766245)) (node (lf 5302231115) (lf 972862741596012564) (lf 5302231115) (lf 5302231115)) (node (lf 69826438291535) (lf 891789696731316236) (lf 69826438291535) (lf 69826438291535)) (node (lf 3285391) (lf 1062957276547874884) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506557) (lf 1153030369411907652) (lf 77978150488493595035746308)) (node (lf 26941055082509) (lf 139650862661696) (lf 26941055082509) (lf 26941055082509)) (node (lf 1062962225558880396) (lf 1130538756467507222) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16577896691) (lf 972854491232206860) (lf 16577896691) (lf 16577896691))) (node (node (lf 9740205152082650513412) (lf 16644595832) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 101716973625493) (lf 8264952087519248678956) (lf 101716973625493) (lf 101716973625493)) (node (lf 119311441649815) (lf 134150821412912) (lf 119311441649815) (lf 119311441649815)) (node (lf 16712130777) (lf 101165002260500) (lf 16712130777) (lf 16712130777))) (node (node (lf 1946329093) (lf 1008911880586788928) (lf 1946329093) (lf 1946329093)) (node (lf 1466539) (lf 9371954895824997842998) (lf 1466539) (lf 1466539)) (node (lf 17114587351) (lf 1130534362850115672) (lf 17114587351) (lf 17114587351)) (node (lf 3244301) (lf 828753601907441700) (lf 3244301) (lf 3244301))) (node (node (lf 88253503491431971867082756) (lf 9150503880653881835548) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13758963909) (lf 85221546786828) (lf 13758963909) (lf 13758963909)) (node (lf 16577847527) (lf 1062950676256882696) (lf 16577847527) (lf 16577847527)) (node (lf 3293511) (lf 1153030367398641702) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1089541) (lf 783715955829489692) (lf 8707836089169320017990) (lf 1089541)) (node (lf 26941189316623) (lf 123159664394326) (lf 26941189316623) (lf 26941189316623)) (node (lf 53331750395977) (lf 1130522264732368932) (lf 53331750395977) (lf 53331750395977)) (node (lf 16443547829) (lf 738668407435853838) (lf 16443547829) (lf 16443547829))) (node (node (lf 7453250302387237781643) (lf 1144006675268616232) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11437512780695877238806) (lf 9150548925446248644652) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6510288969) (lf 138004548485228) (lf 6510288969) (lf 6510288969)) (node (lf 208914994790460) (lf 1153040261795479572) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 10256777044238822162438) (lf 1008918479804039244) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12953559221) (lf 8265105225299742343240) (lf 12953559221) (lf 12953559221)) (node (lf 876645) (lf 140754334695542) (lf 876645) (lf 876645)) (node (lf 3195173) (lf 882806693040783396) (lf 3195173) (lf 3195173))) (node (node (lf 1368103) (lf 117659019165736) (lf 1368103) (lf 1368103)) (node (lf 963880284776317062) (lf 738675560569667598) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1646761) (lf 1062924286098538504) (lf 1646761) (lf 1646761)) (node (lf 3473751) (lf 130854232637488) (lf 3473751) (lf 3473751)))) (node (node (node (lf 11074117765) (lf 11543273516) (lf 9076897092324469669996) (lf 11074117765)) (node (lf 1071952929991475342) (lf 7895990182247599030312) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 14564352149) (lf 1130511269750145062) (lf 14564352149) (lf 14564352149)) (node (lf 136905775538391) (lf 972855590743572494) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 13758472325) (lf 1116987276527599660) (lf 13758472325) (lf 13758472325)) (node (lf 9076653869361651925142) (lf 7896107279136445759534) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 778267) (lf 1130533261996294212) (lf 778267) (lf 778267)) (node (lf 9445881521099733975230) (lf 8781397859094644441110) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 153937533648904) (lf 98966515908636) (lf 153937533648904) (lf 153937533648904)) (node (lf 17114341567) (lf 698136016694919176) (lf 17114341567) (lf 17114341567)) (node (lf 1925283) (lf 6124994647185017716744) (lf 1925283) (lf 1925283)) (node (lf 3309873) (lf 8707755005684329529380) (lf 3309873) (lf 3309873))) (node (node (lf 8486285992611741450374) (lf 100067235512366) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12101460473106039078920) (lf 140754333843470) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 7315497005) (lf 6125057699778824273932) (lf 7315497005) (lf 7315497005)) (node (lf 3162467) (lf 17180524592) (lf 3162467) (lf 3162467)))) (node (node (node (lf 9597689991) (lf 13423370312) (lf 9597689991) (lf 9597689991)) (node (lf 16308936883) (lf 9371864816135868874792) (lf 16308936883) (lf 16308936883)) (node (lf 1098999269451923604) (lf 140754334040102) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 9372063017957968363702) (lf 8707836058382994440206) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 9597722761) (lf 963869282075574307) (lf 9597722761) (lf 9597722761)) (node (lf 1116998273120780456) (lf 963869282075787316) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 9224371956932425629850) (lf 1130537660177088582) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3227907) (lf 882787995705966614) (lf 3227907) (lf 3227907))) (node (node (lf 8117414155484147122316) (lf 9371720694350722990108) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1153027620231151800) (lf 972862740790706184) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15906676933) (lf 7231871349203642138632) (lf 15906676933) (lf 15906676933)) (node (lf 3408193) (lf 101166210220070) (lf 3408193) (lf 3408193))) (node (node (lf 101716168319113) (lf 136351522422836) (lf 101716168319113) (lf 101716168319113)) (node (lf 1679437) (lf 140747891441684) (lf 1679437) (lf 1679437)) (node (lf 17114718443) (lf 1098955282677366796) (lf 17114718443) (lf 17114718443)) (node (lf 3277173) (lf 1107994372333289542) (lf 3277173) (lf 3277173))))) (node (node (node (node (lf 1335429) (lf 3408255) (lf 1107993268392165444) (lf 1335429)) (node (lf 95119232770189) (lf 123158724870216) (lf 95119232770189) (lf 95119232770189)) (node (lf 52232238784583) (lf 747687708499165220) (lf 52232238784583) (lf 52232238784583)) (node (lf 9224480056519836713138) (lf 9076861010750892507148) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 13490004101) (lf 774711505823563816) (lf 13490004101) (lf 13490004101)) (node (lf 134702859460757) (lf 8265006130714777223212) (lf 134702859460757) (lf 134702859460757)) (node (lf 9076798002144061571270) (lf 17180262427) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 141303956283609) (lf 882806691967041556) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 12147925139) (lf 918844280247222307) (lf 12147925139) (lf 12147925139)) (node (lf 2056363) (lf 918839882334961728) (lf 2056363) (lf 2056363)) (node (lf 1585320401457315920) (lf 1099008061853302892) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3326223) (lf 7969741127546529169444) (lf 3326223) (lf 3326223))) (node (node (lf 99517413531813) (lf 1144000075715428380) (lf 99517413531813) (lf 99517413531813)) (node (lf 8412634141899923931268) (lf 882790748511567884) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16577781927) (lf 7305793433487435923464) (lf 16577781927) (lf 16577781927)) (node (lf 3375437) (lf 140748629082150) (lf 3375437) (lf 3375437)))) (node (node (node (lf 4630585349) (lf 878307490923020316) (lf 1153051260267364422) (lf 4630585349)) (node (lf 61026049810471) (lf 139653010145376) (lf 61026049810471) (lf 61026049810471)) (node (lf 1513262256791076936) (lf 1130534359360454692) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 69827109511271) (lf 738668409583337486) (lf 69827109511271) (lf 69827109511271))) (node (node (lf 24740957888517) (lf 878300894926897196) (lf 24740957888517) (lf 24740957888517)) (node (lf 105015777091751) (lf 9372062976718496792620) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101272279) (lf 138005085356148) (lf 15101272279) (lf 15101272279)) (node (lf 2089087) (lf 828752501456273430) (lf 2089087) (lf 2089087))) (node (node (lf 117657878806662) (lf 117660831105102) (lf 117657878806662) (lf 117657878806662)) (node (lf 12685058205) (lf 9150548943038434689100) (lf 12685058205) (lf 12685058205)) (node (lf 106994141370981130044981282) (lf 7969624018563054534664) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3162407) (lf 1062950678135930916) (lf 3162407) (lf 3162407))) (node (node (lf 88858040197222780681601030) (lf 95669054717996) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1646665) (lf 137998239137806) (lf 1646665) (lf 1646665)) (node (lf 16040960235) (lf 8781623031379431981064) (lf 16040960235) (lf 16040960235)) (node (lf 3359067) (lf 107757508788272) (lf 3359067) (lf 3359067)))) (node (node (node (lf 13221798021) (lf 12080930868) (lf 13221798021) (lf 13221798021)) (node (lf 35737416622125) (lf 8264952085320225423400) (lf 35737416622125) (lf 35737416622125)) (node (lf 16443482329) (lf 137999850012710) (lf 16443482329) (lf 16443482329)) (node (lf 140204444672183) (lf 7305793436785970806798) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 95118293049477) (lf 864786796906020910) (lf 95118293049477) (lf 95118293049477)) (node (lf 106115288719541) (lf 1008901980485697582) (lf 106115288719541) (lf 106115288719541)) (node (lf 1810635) (lf 1130538759554515012) (lf 1810635) (lf 1810635)) (node (lf 141304358969569) (lf 891795194289455126) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 1286299) (lf 112160655638556) (lf 1286299) (lf 1286299)) (node (lf 1581121) (lf 747682759421771784) (lf 1581121) (lf 1581121)) (node (lf 1876069) (lf 7305586267904576503816) (lf 1876069) (lf 1876069)) (node (lf 3391797) (lf 1153030367264423972) (lf 3391797) (lf 3391797))) (node (node (lf 26940786663461) (lf 11677581358) (lf 26940786663461) (lf 26940786663461)) (node (lf 14564270279) (lf 85222083657748) (lf 14564270279) (lf 14564270279)) (node (lf 130307900154029) (lf 7305649320498383061004) (lf 130307900154029) (lf 130307900154029)) (node (lf 3309923) (lf 140751984590896) (lf 3309923) (lf 3309923)))) (node (node (node (lf 10134610055) (lf 1335374) (lf 10134610055) (lf 10134610055)) (node (lf 8929043885775664726162) (lf 8265105207707556298792) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 48934106488855) (lf 107762541953072) (lf 48934106488855) (lf 48934106488855)) (node (lf 9372058511608756486326) (lf 1153052356020912142) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 9530605704) (lf 1116991674574110772) (lf 9530605704) (lf 9530605704)) (node (lf 516123) (lf 9150593965840568942644) (lf 516123) (lf 516123)) (node (lf 1810637) (lf 118757658394704) (lf 1810637) (lf 1810637)) (node (lf 3416479) (lf 7969885235038023893014) (lf 3416479) (lf 3416479))) (node (node (lf 15033958556) (lf 7895990175650529263644) (lf 15033958556) (lf 15033958556)) (node (lf 614467) (lf 1071941932593037320) (lf 614467) (lf 614467)) (node (lf 15369543845) (lf 8707610875103090622472) (lf 15369543845) (lf 15369543845)) (node (lf 3522881) (lf 140748628820006) (lf 3522881) (lf 3522881))) (node (node (lf 828755251310133384) (lf 112162400469046) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 59928820162573) (lf 85222217875478) (lf 59928820162573) (lf 59928820162573)) (node (lf 17114718383) (lf 101164465651724) (lf 17114718383) (lf 17114718383)) (node (lf 3309943) (lf 135252279214160) (lf 3309943) (lf 3309943))))) (node (node (node (node (lf 1335431) (lf 1335363) (lf 1153040265016705092) (lf 1335431)) (node (lf 130303739076749) (lf 117661435084876) (lf 130303739076749) (lf 130303739076749)) (node (lf 61028331806735) (lf 101166076878884) (lf 61028331806735) (lf 61028331806735)) (node (lf 8121131061) (lf 6051207674188580175886) (lf 8121131061) (lf 8121131061))) (node (node (lf 1006739467) (lf 864783498371137576) (lf 1006739467) (lf 1006739467)) (node (lf 9002857885867424759956) (lf 7896107278036934131756) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9076798002144061472918) (lf 138001864130628) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 17249018073) (lf 1098979474081218580) (lf 17249018073) (lf 17249018073))) (node (node (lf 12147925125) (lf 963880282359513160) (lf 12147925125) (lf 12147925125)) (node (lf 4362575901) (lf 1144019866924728384) (lf 4362575901) (lf 4362575901)) (node (lf 193520556769360) (lf 140753327317100) (lf 193520556769360) (lf 193520556769360)) (node (lf 3490073) (lf 891802890870849572) (lf 3490073) (lf 3490073))) (node (node (lf 99517413499013) (lf 94569274638376) (lf 99517413499013) (lf 99517413499013)) (node (lf 47834057990151) (lf 85221547048972) (lf 47834057990151) (lf 47834057990151)) (node (lf 1892521) (lf 8781532959386884407304) (lf 1892521) (lf 1892521)) (node (lf 3457359) (lf 9076861025044543668262) (lf 3457359) (lf 3457359)))) (node (node (node (lf 2483200005) (lf 963877533110681628) (lf 1071975465952673872) (lf 2483200005)) (node (lf 131403384971431) (lf 7379472340983537303592) (lf 131403384971431) (lf 131403384971431)) (node (lf 1761491) (lf 140748494503963) (lf 1761491) (lf 1761491)) (node (lf 66528440148023) (lf 9002749776382260445198) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 9887797121270128132100) (lf 918828887084204067) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 135802102669479) (lf 819750794927980590) (lf 135802102669479) (lf 135802102669479)) (node (lf 136904298930391) (lf 17181925560) (lf 136904298930391) (lf 136904298930391)) (node (lf 1720444884026638398) (lf 7969732112650693017622) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 963870385950048390) (lf 1008923977362178134) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4362592311) (lf 1117010363385823310) (lf 4362592311) (lf 4362592311)) (node (lf 1876163) (lf 7969633025762309292040) (lf 1876163) (lf 1876163)) (node (lf 3309863) (lf 7305793448880598712356) (lf 3309863) (lf 3309863))) (node (node (lf 100617059377319) (lf 109962706092076) (lf 100617059377319) (lf 100617059377319)) (node (lf 48933703852103) (lf 1130511268139532302) (lf 48933703852103) (lf 48933703852103)) (node (lf 16040943787) (lf 1153051256106614792) (lf 16040943787) (lf 16040943787)) (node (lf 3318163) (lf 108857020432432) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2617319431) (lf 12215148598) (lf 2617319431) (lf 2617319431)) (node (lf 1369129474381430824) (lf 7527172394363048755240) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 16443449493) (lf 1130533259983028262) (lf 16443449493) (lf 16443449493)) (node (lf 140204310421719) (lf 1153029266276384782) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1171471) (lf 918841538044854318) (lf 1171471) (lf 1171471)) (node (lf 136902151184567) (lf 9150548926545760272430) (lf 136902151184567) (lf 136902151184567)) (node (lf 1827019) (lf 138001997496390) (lf 1827019) (lf 1827019)) (node (lf 17249018081) (lf 1107967979624464406) (lf 17249018081) (lf 17249018081))) (node (node (lf 33537050976269) (lf 136349911810076) (lf 33537050976269) (lf 33537050976269)) (node (lf 1441187619047702576) (lf 101165472743432) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7852564549) (lf 738665108900970504) (lf 7852564549) (lf 7852564549)) (node (lf 3424567) (lf 1098968476817162276) (lf 3424567) (lf 3424567))) (node (node (lf 10920688686960707141640) (lf 139649654702126) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 13490495625) (lf 882790749048438804) (lf 13490495625) (lf 13490495625)) (node (lf 130307497500845) (lf 1153011673955860492) (lf 130307497500845) (lf 130307497500845)) (node (lf 3309933) (lf 140753998102576) (lf 3309933) (lf 3309933)))) (node (node (node (lf 13355901063) (lf 14362001475) (lf 13355901063) (lf 13355901063)) (node (lf 11363716799950764785684) (lf 9371954888128416448552) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 103367511432038939215151174) (lf 10402529328) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1693419988264583256) (lf 738671705970737172) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 5570207763) (lf 1008913531129298998) (lf 5570207763) (lf 5570207763)) (node (lf 1548467) (lf 9371810780636921724982) (lf 1548467) (lf 1548467)) (node (lf 6510338135) (lf 130852286480464) (lf 6510338135) (lf 6510338135)) (node (lf 3547567) (lf 140747555340310) (lf 3547567) (lf 3547567))) (node (node (lf 352291) (lf 9371756723147742019612) (lf 352291) (lf 352291)) (node (lf 1663171) (lf 140754333794312) (lf 1663171) (lf 1663171)) (node (lf 7449927719) (lf 891787497708060680) (lf 7449927719) (lf 7449927719)) (node (lf 3227973) (lf 140749837746214) (lf 3227973) (lf 3227973))) (node (node (lf 11611234443) (lf 136351656640566) (lf 11611234443) (lf 11611234443)) (node (lf 130305886871749) (lf 882790749182656534) (lf 130305886871749) (lf 130305886871749)) (node (lf 1958125) (lf 882782498147827724) (lf 1958125) (lf 1958125)) (node (lf 3506553) (lf 140753327554668) (lf 3506553) (lf 3506553)))))) (node (node (node (node (node (lf 90117) (lf 3391869) (lf 7969885260326791331908) (lf 90117)) (node (lf 1417261) (lf 117660629778496) (lf 1417261) (lf 1417261)) (node (lf 130305886822541) (lf 1062934734277804054) (lf 130305886822541) (lf 130305886822541)) (node (lf 1990771) (lf 7969885229540465754124) (lf 1990771) (lf 1990771))) (node (node (lf 4899020807) (lf 16643981347) (lf 4899020807) (lf 4899020807)) (node (lf 103916265447589) (lf 8264925065921484406828) (lf 103916265447589) (lf 103916265447589)) (node (lf 122610110881991) (lf 138004547862576) (lf 122610110881991) (lf 122610110881991)) (node (lf 136905775554745) (lf 828753600833699860) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 7748434236364146507923) (lf 105564055650368) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1564843) (lf 8265105215404137693238) (lf 1564843) (lf 1564843)) (node (lf 8523604047) (lf 1062968269717995608) (lf 8523604047) (lf 8523604047)) (node (lf 3326217) (lf 1153055655092715542) (lf 3326217) (lf 3326217))) (node (node (lf 1466531) (lf 7527172387765978988572) (lf 1466531) (lf 1466531)) (node (lf 97926681079912863791333380) (lf 738675560435449868) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 2023655) (lf 891813890416492552) (lf 2023655) (lf 2023655)) (node (lf 3211591) (lf 1153029267886997542) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1335443) (lf 13087506460) (lf 1062958370958999622) (lf 1335443)) (node (lf 8707709974640019669132) (lf 15033172046) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535523156041) (lf 1130512369127571492) (lf 44535523156041) (lf 44535523156041)) (node (lf 16712114405) (lf 8781325797102559870990) (lf 16712114405) (lf 16712114405))) (node (node (lf 11476787339) (lf 1008913530189774888) (lf 11476787339) (lf 11476787339)) (node (lf 65424633159703) (lf 963864884029276204) (lf 65424633159703) (lf 65424633159703)) (node (lf 5973401673) (lf 118759605100632) (lf 5973401673) (lf 5973401673)) (node (lf 2089211) (lf 972858889278717972) (lf 2089211) (lf 2089211))) (node (node (lf 5838659591) (lf 112163272900684) (lf 5838659591) (lf 5838659591)) (node (lf 4094009373) (lf 918844280381472840) (lf 4094009373) (lf 4094009373)) (node (lf 17248821465) (lf 140753864188020) (lf 17248821465) (lf 17248821465)) (node (lf 3490077) (lf 1098968476816900132) (lf 3490077) (lf 3490077))) (node (node (lf 8412490009117514285188) (lf 109962437656616) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 98531217821735768159698950) (lf 1130534357749841932) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16711983273) (lf 8781541966586139164680) (lf 16711983273) (lf 16711983273)) (node (lf 3162451) (lf 12348686384) (lf 3162451) (lf 3162451)))) (node (node (node (lf 11074084997) (lf 1144021518205829148) (lf 8781713147352444665944) (lf 11074084997)) (node (lf 131404458745999) (lf 7379481348182792060968) (lf 131404458745999) (lf 131404458745999)) (node (lf 16309182611) (lf 101166211096614) (lf 16309182611) (lf 16309182611)) (node (lf 69826975031351) (lf 1153012773601722382) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 112710479093899) (lf 963877534184423468) (lf 112710479093899) (lf 112710479093899)) (node (lf 135801968320663) (lf 9371810776238875213870) (lf 135801968320663) (lf 135801968320663)) (node (lf 1117015867454570696) (lf 972885282054144068) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 140204310388959) (lf 7231871356900223533078) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 153933104447496) (lf 92369446043676) (lf 153933104447496) (lf 153933104447496)) (node (lf 8523341871) (lf 17181925403) (lf 8523341871) (lf 8523341871)) (node (lf 1892515) (lf 666607517010395144) (lf 1892515) (lf 1892515)) (node (lf 3178801) (lf 9076680879959936892964) (lf 3178801) (lf 3178801))) (node (node (lf 127005875364007) (lf 136350985551916) (lf 127005875364007) (lf 127005875364007)) (node (lf 48933166948361) (lf 1062934733740933134) (lf 48933166948361) (lf 48933166948361)) (node (lf 7315742765) (lf 6051207673089068548108) (lf 7315742765) (lf 7315742765)) (node (lf 3490145) (lf 118753162035248) (lf 3490145) (lf 3490145)))) (node (node (node (lf 2617434119) (lf 13422362659) (lf 2617434119) (lf 2617434119)) (node (lf 92487031301390908245950482) (lf 9371846801737359360040) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 990910679371776148) (lf 1130538757541249062) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 140204310192311) (lf 1062927584633421838) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 11745222795) (lf 864790095440904244) (lf 11745222795) (lf 11745222795)) (node (lf 864792845495992488) (lf 7896071253637961613364) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1728667) (lf 1071965573368102982) (lf 1728667) (lf 1728667)) (node (lf 3187075) (lf 972878684648833046) (lf 3187075) (lf 3187075))) (node (node (lf 12684861589) (lf 6641602571436743295004) (lf 12684861589) (lf 12684861589)) (node (lf 12953559225) (lf 1130512367248523272) (lf 12953559225) (lf 12953559225)) (node (lf 1876165) (lf 7969732104954111623176) (lf 1876165) (lf 1876165)) (node (lf 3522875) (lf 9076770951952484466724) (lf 3522875) (lf 3522875))) (node (node (lf 101716168335497) (lf 12080234548) (lf 101716168335497) (lf 101716168335497)) (node (lf 15772262603) (lf 1062934734143586324) (lf 15772262603) (lf 15772262603)) (node (lf 69826438094895) (lf 76971183046668) (lf 69826438094895) (lf 69826438094895)) (node (lf 3309935) (lf 140750643200068) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 1106053) (lf 3539325) (lf 972885277557784644) (lf 1106053)) (node (lf 59926672416805) (lf 112163608428616) (lf 59926672416805) (lf 59926672416805)) (node (lf 1062970472097464460) (lf 140747554906134) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16443662515) (lf 1062926485121794060) (lf 16443662515) (lf 16443662515))) (node (node (lf 11342520455) (lf 17046986878) (lf 11342520455) (lf 11342520455)) (node (lf 134702591025317) (lf 7896026213243641315372) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804250415255) (lf 138005084799024) (lf 135804250415255) (lf 135804250415255)) (node (lf 16712130745) (lf 882786895388868628) (lf 16712130745) (lf 16712130745))) (node (node (lf 3557007381) (lf 1008913531800387648) (lf 3557007381) (lf 3557007381)) (node (lf 1466523) (lf 900825483825446976) (lf 1466523) (lf 1466523)) (node (lf 139653010940118) (lf 140754334449752) (lf 139653010940118) (lf 139653010940118)) (node (lf 3162383) (lf 7231871364596804927524) (lf 3162383) (lf 3162383))) (node (node (lf 88255274378863047984037892) (lf 9371864809538799108124) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13490495621) (lf 137998104920076) (lf 13490495621) (lf 13490495621)) (node (lf 16040911047) (lf 1098979473275912200) (lf 16040911047) (lf 16040911047)) (node (lf 3342663) (lf 972868784883367974) (lf 3342663) (lf 3342663)))) (node (node (node (lf 872488965) (lf 810737553593761820) (lf 8781623065464292442182) (lf 872488965)) (node (lf 61026184060967) (lf 136353804124246) (lf 61026184060967) (lf 61026184060967)) (node (lf 12396644407632502292552) (lf 1062939682415673380) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 1117027414004498612) (lf 828752500919402510) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 1155085) (lf 783720904101576748) (lf 1155085) (lf 1155085)) (node (lf 11437512784544503480342) (lf 9371909854331165917228) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 8120967257) (lf 130854233006190) (lf 8120967257) (lf 8120967257)) (node (lf 25502318652) (lf 9076861015148939018260) (lf 25502318652) (lf 25502318652))) (node (node (lf 118209782145171) (lf 1117004870861127756) (lf 118209782145171) (lf 118209782145171)) (node (lf 12953559213) (lf 9150548940839411433544) (lf 12953559213) (lf 12953559213)) (node (lf 827459) (lf 828739306377019400) (lf 827459) (lf 827459)) (node (lf 3227941) (lf 891813892295540772) (lf 3227941) (lf 3227941))) (node (node (lf 30239724216359) (lf 123156577386536) (lf 30239724216359) (lf 30239724216359)) (node (lf 1035937878814244998) (lf 1130493675953225742) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16711753897) (lf 1071931485487497224) (lf 16711753897) (lf 16711753897)) (node (lf 3490135) (lf 135252279214128) (lf 3490135) (lf 3490135)))) (node (node (node (lf 13221601413) (lf 13087637548) (lf 1153056760375722092) (lf 13221601413)) (node (lf 1071961176664260750) (lf 8264925063722461151272) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16443400389) (lf 891803996086911014) (lf 16443400389) (lf 16443400389)) (node (lf 136905775538359) (lf 140747018207246) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 11611119757) (lf 1116999921515298860) (lf 11611119757) (lf 11611119757)) (node (lf 9076626847213796245654) (lf 9371846805035894243374) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1558297153620230170) (lf 1071964473856475204) (lf 1558297153620230170) (lf 1558297153620230170)) (node (lf 9445881521099197104318) (lf 1153012774138593302) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 153937533632520) (lf 100066027552796) (lf 153937533632520) (lf 153937533632520)) (node (lf 12819292335) (lf 698140414741495816) (lf 12819292335) (lf 12819292335)) (node (lf 1990851) (lf 675614714117668872) (lf 1990851) (lf 1990851)) (node (lf 3277107) (lf 8781541981979301953572) (lf 3277107) (lf 3277107))) (node (node (lf 8486322021408760414342) (lf 105564793733166) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 119310502125765) (lf 738675560972320788) (lf 119310502125765) (lf 119310502125765)) (node (lf 13429720636300764741676) (lf 738667307924226060) (lf 13429720636300764741676) (lf 13429720636300764741676)) (node (lf 3195235) (lf 1062968266563715120) (lf 3195235) (lf 3195235)))) (node (node (node (lf 10134560903) (lf 13691543628) (lf 10134560903) (lf 10134560903)) (node (lf 12282388627) (lf 963862685006020648) (lf 12282388627) (lf 12282388627)) (node (lf 1098999269854576788) (lf 12348424219) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 9372063017957968232630) (lf 8781623034677966864398) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 1171597) (lf 963869287243235380) (lf 1171597) (lf 1171597)) (node (lf 1116998273120764072) (lf 8265105214304626065460) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 1843421) (lf 1130538759688732742) (lf 1843421) (lf 1843421)) (node (lf 3293443) (lf 8707745990788493377558) (lf 3293443) (lf 3293443))) (node (node (lf 1581213) (lf 6715398554930970476572) (lf 1581213) (lf 1581213)) (node (lf 1597507) (lf 1130522262853320712) (lf 1597507) (lf 1597507)) (node (lf 15906676901) (lf 7305658325498614562824) (lf 15906676901) (lf 15906676901)) (node (lf 3440961) (lf 91264834207782) (lf 3440961) (lf 3440961))) (node (node (lf 12416524453) (lf 139650057355316) (lf 12416524453) (lf 12416524453)) (node (lf 59928551710733) (lf 140754333892628) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040943791) (lf 140746883989516) (lf 16040943791) (lf 16040943791)) (node (lf 3309941) (lf 140750777417798) (lf 3309941) (lf 3309941))))) (node (node (node (node (lf 1597573) (lf 3441023) (lf 140750642348100) (lf 1597573)) (node (lf 130303739125925) (lf 136352864600136) (lf 130303739125925) (lf 130303739125925)) (node (lf 61028331806791) (lf 1130494776941264932) (lf 61028331806791) (lf 61028331806791)) (node (lf 2007157) (lf 6051198666989325418510) (lf 2007157) (lf 2007157))) (node (node (lf 13490266249) (lf 783718705078321192) (lf 13490266249) (lf 13490266249)) (node (lf 134702322458773) (lf 9371810775139363586092) (lf 134702322458773) (lf 134702322458773)) (node (lf 8191327264458147414166) (lf 17181138992) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16712114393) (lf 891813891221798932) (lf 16712114393) (lf 16712114393))) (node (node (lf 99516339626117) (lf 918844288233209928) (lf 99516339626117) (lf 99516339626117)) (node (lf 9224227824150015983770) (lf 8265060184905422045248) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1585320401457315920) (lf 1130537662727225452) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3277079) (lf 1153012775078117412) (lf 3277079) (lf 3277079))) (node (node (lf 95119098552453) (lf 9150548916650155622428) (lf 95119098552453) (lf 95119098552453)) (node (lf 1630279) (lf 1130511268005314572) (lf 1630279) (lf 1630279)) (node (lf 15503777959) (lf 882780299124572168) (lf 15503777959) (lf 15503777959)) (node (lf 3391821) (lf 8707836071577133973542) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1409392645) (lf 85767142006812) (lf 1153052359779008582) (lf 1409392645)) (node (lf 61026049777679) (lf 139654620758136) (lf 61026049777679) (lf 61026049777679)) (node (lf 1513262256791060552) (lf 1130537657895387172) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 69827109511255) (lf 7969732108252646506510) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 42333143932933) (lf 819749701120606252) (lf 42333143932933) (lf 42333143932933)) (node (lf 105015777091735) (lf 8264952088618760306734) (lf 105015777091735) (lf 105015777091735)) (node (lf 14564384969) (lf 135252279517302) (lf 14564384969) (lf 14564384969)) (node (lf 1720444884563640414) (lf 7231862349700968775702) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 117659959222418) (lf 123158389325902) (lf 117659959222418) (lf 117659959222418)) (node (lf 12684992669) (lf 9371954907919625748556) (lf 12684992669) (lf 12684992669)) (node (lf 1892581) (lf 8707493781512778776584) (lf 1892581) (lf 1892581)) (node (lf 3211559) (lf 1098979475154960420) (lf 3211559) (lf 3211559))) (node (node (lf 88859811084653856798556166) (lf 98967589650476) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535120453701) (lf 101165472792590) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906726091) (lf 1153040260990173192) (lf 15906726091) (lf 15906726091)) (node (lf 3391835) (lf 972885277557686320) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1105927) (lf 12080144436) (lf 1105927) (lf 1105927)) (node (lf 35737416622121) (lf 7379517376979811090472) (lf 35737416622121) (lf 35737416622121)) (node (lf 14832836757) (lf 972868789379727398) (lf 14832836757) (lf 14832836757)) (node (lf 136905775440087) (lf 882783597659455502) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 112710479093893) (lf 900815593925050414) (lf 112710479093893) (lf 112710479093893)) (node (lf 101717107974313) (lf 1116988373153202222) (lf 101717107974313) (lf 101717107974313)) (node (lf 2056413) (lf 140750642962500) (lf 2056413) (lf 2056413)) (node (lf 141304358969537) (lf 82468741185558) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 1269907) (lf 10469621788) (lf 1269907) (lf 1269907)) (node (lf 1441187619047702576) (lf 1130494775062216712) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7852630117) (lf 675614716265152520) (lf 7852630117) (lf 7852630117)) (node (lf 3424565) (lf 972867685371740196) (lf 3424565) (lf 3424565))) (node (node (lf 22542605918217) (lf 117659421818926) (lf 22542605918217) (lf 22542605918217)) (node (lf 13490512009) (lf 137998641790996) (lf 13490512009) (lf 13490512009)) (node (lf 15906676941) (lf 738667310071709708) (lf 15906676941) (lf 15906676941)) (node (lf 3178861) (lf 1108015258624950320) (lf 3178861) (lf 3178861)))) (node (node (node (lf 11208351879) (lf 639043) (lf 11208351879) (lf 11208351879)) (node (lf 1482805) (lf 9150548923247225389096) (lf 1482805) (lf 1482805)) (node (lf 65426915254295) (lf 138001863180336) (lf 65426915254295) (lf 65426915254295)) (node (lf 2039929) (lf 828744804740546580) (lf 2039929) (lf 2039929))) (node (node (lf 1204243) (lf 900819985864613942) (lf 1204243) (lf 1204243)) (node (lf 417835) (lf 9372062981116543303732) (lf 417835) (lf 417835)) (node (lf 1810589) (lf 138003205521488) (lf 1810589) (lf 1810589)) (node (lf 3449251) (lf 1153030366324899862) (lf 3449251) (lf 3449251))) (node (node (lf 1335331) (lf 7527082315773431414812) (lf 1335331) (lf 1335331)) (node (lf 680003) (lf 1130534357481406472) (lf 680003) (lf 680003)) (node (lf 1892455) (lf 1153012773199069192) (lf 1892455) (lf 1892455)) (node (lf 3547567) (lf 101166210482214) (lf 3547567) (lf 3547567))) (node (node (lf 1400875) (lf 12214452278) (lf 1400875) (lf 1400875)) (node (lf 59928551661581) (lf 137998776008726) (lf 59928551661581) (lf 59928551661581)) (node (lf 140203773485231) (lf 1062950676525318156) (lf 140203773485231) (lf 140203773485231)) (node (lf 3408249) (lf 17181376592) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 1597575) (lf 112163272884259) (lf 9076861041537218084932) (lf 1597575)) (node (lf 846771849111306380) (lf 123158993305676) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 61028197523471) (lf 138001058660388) (lf 61028197523471) (lf 61028197523471)) (node (lf 13724918087124272316468) (lf 6124994650483552600078) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 5033271307) (lf 900812295390167080) (lf 5033271307) (lf 5033271307)) (node (lf 9002839869819446395028) (lf 9371846803936382615596) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9076798001593970114710) (lf 108864000450630) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17249018041) (lf 140749837598740) (lf 17249018041) (lf 17249018041))) (node (node (lf 810733704834072708) (lf 963880284506996808) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 532541) (lf 8265105220901695832128) (lf 532541) (lf 532541)) (node (lf 15101321433) (lf 140754334613612) (lf 15101321433) (lf 15101321433)) (node (lf 3375389) (lf 90165322580004) (lf 3375389) (lf 3375389))) (node (node (lf 125906229502117) (lf 95668786282536) (lf 125906229502117) (lf 125906229502117)) (node (lf 98531217821735768226848834) (lf 972862741059141644) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16711999657) (lf 1153029265873731592) (lf 16711999657) (lf 16711999657)) (node (lf 3178833) (lf 1153052357631524902) (lf 3178833) (lf 3178833)))) (node (node (node (lf 4630683653) (lf 1008895937198424092) (lf 140751984590928) (lf 4630683653)) (node (lf 131403384971407) (lf 7527046293573482151976) (lf 131403384971407) (lf 131403384971407)) (node (lf 1990867) (lf 140748495478820) (lf 1990867) (lf 1990867)) (node (lf 69826975260759) (lf 9076536752677232869390) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 9887797121271134789636) (lf 918828892922937388) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 135802102669463) (lf 7896026214343152943150) (lf 135802102669463) (lf 135802102669463)) (node (lf 136903762043081) (lf 891820488761327684) (lf 136903762043081) (lf 136903762043081)) (node (lf 14093884494345342271550) (lf 8781388851895389683734) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 1543675913) (lf 1117010366271782998) (lf 1543675913) (lf 1543675913)) (node (lf 4362592303) (lf 1144031961552699470) (lf 4362592303) (lf 4362592303)) (node (lf 1876131) (lf 8707502788712033533960) (lf 1876131) (lf 1876131)) (node (lf 3326247) (lf 882795692287361060) (lf 3326247) (lf 3326247))) (node (node (lf 96218610196615) (lf 112161729380396) (lf 96218610196615) (lf 96218610196615)) (node (lf 44535120453641) (lf 891797947900542990) (lf 44535120453641) (lf 44535120453641)) (node (lf 15772246187) (lf 6051171644292049518604) (lf 15772246187) (lf 15772246187)) (node (lf 3375457) (lf 972886377069330480) (lf 3375457) (lf 3375457)))) (node (node (node (lf 4764803079) (lf 12214362166) (lf 4764803079) (lf 4764803079)) (node (lf 1369129474381414440) (lf 900812289685913640) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 16443482309) (lf 1071947981182058534) (lf 16443482309) (lf 16443482309)) (node (lf 140204310421687) (lf 891790796914212878) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1215997189164187654) (lf 95668451000366) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 106115288703145) (lf 9371909855430677545006) (lf 106115288703145) (lf 106115288703145)) (node (lf 2056415) (lf 972886381565771846) (lf 2056415) (lf 2056415)) (node (lf 17249018049) (lf 140747555078166) (lf 17249018049) (lf 17249018049))) (node (node (lf 10478020865789331144716) (lf 139648446742556) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 175926223028272) (lf 138001058430984) (lf 175926223028272) (lf 175926223028272)) (node (lf 7852564517) (lf 828752500516749320) (lf 7852564517) (lf 7852564517)) (node (lf 3359035) (lf 1107975676206120996) (lf 3359035) (lf 3359035))) (node (node (lf 1333088032240467976) (lf 100067638165556) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 14564270217) (lf 891797948303196180) (lf 14564270217) (lf 14564270217)) (node (lf 1067481769849749676) (lf 747674509326467084) (lf 1067481769849749676) (lf 1067481769849749676)) (node (lf 3342701) (lf 891820490707484740) (lf 3342701) (lf 3342701)))) (node (node (node (lf 13356032135) (lf 14362894422) (lf 13356032135) (lf 13356032135)) (node (lf 101716973740197) (lf 7379481350381815316524) (lf 101716973740197) (lf 101716973740197)) (node (lf 103367511405016791359471638) (lf 16844980272) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 206716307161176) (lf 828752501322055700) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 10134659219) (lf 1116992774085738550) (lf 10134659219) (lf 10134659219)) (node (lf 1548459) (lf 7896107283534492270646) (lf 1548459) (lf 1548459)) (node (lf 6510338127) (lf 138004682096720) (lf 6510338127) (lf 6510338127)) (node (lf 3178761) (lf 1153040261929697302) (lf 3178761) (lf 3178761))) (node (node (lf 417827) (lf 7896026204447548293148) (lf 417827) (lf 417827)) (node (lf 1728707) (lf 698136016963354636) (lf 1728707) (lf 1728707)) (node (lf 7986798663) (lf 74772159791112) (lf 7986798663) (lf 7986798663)) (node (lf 3260741) (lf 7305793449980110340134) (lf 3260741) (lf 3260741))) (node (node (lf 15772000427) (lf 139650191573046) (lf 15772000427) (lf 15772000427)) (node (lf 112713566560397) (lf 891797948437413910) (lf 112713566560397) (lf 112713566560397)) (node (lf 17248936173) (lf 7969876222341210996748) (lf 17248936173) (lf 17248936173)) (node (lf 3539321) (lf 140753461772398) (lf 3539321) (lf 3539321)))))) (node (node (node (node (node (lf 90119) (lf 3416479) (lf 8707755023276515573828) (lf 90119)) (node (lf 26941055131685) (lf 123158187999296) (lf 26941055131685) (lf 26941055131685)) (node (lf 1062970472097464516) (lf 1071941933532561430) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 7986913395) (lf 8707754992490189996044) (lf 7986913395) (lf 7986913395))) (node (node (lf 4899020805) (lf 16644333688) (lf 4899020805) (lf 4899020805)) (node (lf 103916265447573) (lf 7527082324569524437036) (lf 103916265447573) (lf 103916265447573)) (node (lf 122610110881943) (lf 130852286480432) (lf 122610110881943) (lf 122610110881943)) (node (lf 17249018103) (lf 7231871355800711905300) (lf 17249018103) (lf 17249018103))) (node (node (lf 1220629) (lf 107215269249088) (lf 1220629) (lf 1220629)) (node (lf 1564827) (lf 9150548930943806783542) (lf 1564827) (lf 1564827)) (node (lf 15101321431) (lf 1130533263338471512) (lf 15101321431) (lf 15101321431)) (node (lf 3178765) (lf 1153056754604359702) (lf 3178765) (lf 3178765))) (node (node (lf 1351717) (lf 7896107269240841109532) (lf 1351717) (lf 1351717)) (node (lf 11953940559313576148996) (lf 1130493675819008012) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1892551) (lf 101164197216264) (lf 1892551) (lf 1892551)) (node (lf 3227975) (lf 891803991053746214) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1597587) (lf 756694358065217564) (lf 1071965570347958342) (lf 1597587)) (node (lf 1062952877763625100) (lf 16643981390) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 53331750412365) (lf 90170356006948) (lf 53331750412365) (lf 53331750412365)) (node (lf 136905641205941) (lf 1153003977508569102) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 13624270987) (lf 1116985077504344104) (lf 13624270987) (lf 13624270987)) (node (lf 11437512784544503578662) (lf 1116987273641574444) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 8120901719) (lf 138003206307928) (lf 8120901719) (lf 8120901719)) (node (lf 2056435) (lf 1062930883168305172) (lf 2056435) (lf 2056435))) (node (node (lf 5838921751) (lf 963882483530252364) (lf 5838921751) (lf 5838921751)) (node (lf 499757) (lf 963880277192065096) (lf 499757) (lf 499757)) (node (lf 1153045214564942040) (lf 140754334679156) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3522845) (lf 1107975676205858852) (lf 3522845) (lf 3522845))) (node (node (lf 8412526037914533249156) (lf 112161460944936) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 118210990497927) (lf 1130538755796418572) (lf 118210990497927) (lf 118210990497927)) (node (lf 2040009) (lf 1153030365385375752) (lf 2040009) (lf 2040009)) (node (lf 3293523) (lf 118759604551728) (lf 3293523) (lf 3293523)))) (node (node (node (lf 13221568645) (lf 11275624488) (lf 9076861052532334362712) (lf 13221568645)) (node (lf 855780147877691534) (lf 7527055300772736909352) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 14564352197) (lf 138001058676774) (lf 14564352197) (lf 14564352197)) (node (lf 113038991888536552793096246) (lf 101164599607310) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 10537246853) (lf 1008900885470511148) (lf 10537246853) (lf 10537246853)) (node (lf 7010591510958326464662) (lf 7527172397661583638574) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 778323) (lf 1130522266879852612) (lf 778323) (lf 778323)) (node (lf 9445881521099734106334) (lf 7305658333195195957270) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1261056275651919880) (lf 94568469331996) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 12953575607) (lf 698134917183275016) (lf 12953575607) (lf 12953575607)) (node (lf 1990891) (lf 1153002877594271752) (lf 1990891) (lf 1990891)) (node (lf 3211569) (lf 891802891542118436) (lf 3211569) (lf 3211569))) (node (node (lf 127005338427527) (lf 139649520484396) (lf 127005338427527) (lf 127005338427527)) (node (lf 48933703852041) (lf 1071941932995690510) (lf 48933703852041) (lf 48933703852041)) (node (lf 7315693645) (lf 828744804203675660) (lf 7315693645) (lf 7315693645)) (node (lf 3514795) (lf 129749620490288) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4764917767) (lf 13423108168) (lf 4764917767) (lf 4764917767)) (node (lf 12282405043) (lf 7896125290236420390952) (lf 12282405043) (lf 12282405043)) (node (lf 1098999269854691476) (lf 140748628738075) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 135805189939383) (lf 1071934784022380558) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 11745222791) (lf 918841538447507508) (lf 11745222791) (lf 11745222791)) (node (lf 1116998273120780468) (lf 9371846808334429126708) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 2056395) (lf 1130534361642156102) (lf 2056395) (lf 2056395)) (node (lf 3195139) (lf 140749837615126) (lf 3195139) (lf 3195139))) (node (node (lf 12684861581) (lf 7527046286976412385308) (lf 12684861581) (lf 12684861581)) (node (lf 17248559293) (lf 85221278613512) (lf 17248559293) (lf 17248559293)) (node (lf 1876133) (lf 1153011673687425032) (lf 1876133) (lf 1876133)) (node (lf 3350935) (lf 9076861023945032040484) (lf 3350935) (lf 3350935))) (node (node (lf 12416524455) (lf 117659824472116) (lf 12416524455) (lf 12416524455)) (node (lf 13758980235) (lf 1071941933398343700) (lf 13758980235) (lf 13758980235)) (node (lf 13503584176538450182190) (lf 972854491231944716) (lf 13503584176538450182190) (lf 13503584176538450182190)) (node (lf 3342703) (lf 108863999836230) (lf 3342703) (lf 3342703))))) (node (node (node (node (lf 1138821) (lf 3359103) (lf 1062957271447371844) (lf 1138821)) (node (lf 59926672416781) (lf 13422411848) (lf 59926672416781) (lf 59926672416781)) (node (lf 8707854107422429315212) (lf 140747891458070) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16577880243) (lf 140746884251660) (lf 16577880243) (lf 16577880243))) (node (node (lf 13490004103) (lf 17046683715) (lf 13490004103) (lf 13490004103)) (node (lf 134702591025301) (lf 864785691690139692) (lf 134702591025301) (lf 134702591025301)) (node (lf 122609976533143) (lf 135250333057072) (lf 122609976533143) (lf 122609976533143)) (node (lf 136905775325369) (lf 891794094777827348) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 99516339626131) (lf 1116998271643877440) (lf 99516339626131) (lf 99516339626131)) (node (lf 2056371) (lf 9150485886046581620800) (lf 2056371) (lf 2056371)) (node (lf 1843297) (lf 1071986464089030764) (lf 1843297) (lf 1843297)) (node (lf 3211535) (lf 7305658340891777351716) (lf 3211535) (lf 3211535))) (node (node (lf 88255274414891845003001860) (lf 963856087936253980) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 15369609413) (lf 101165472776204) (lf 15369609413) (lf 15369609413)) (node (lf 16040911015) (lf 1107986672530669576) (lf 16040911015) (lf 16040911015)) (node (lf 3408201) (lf 1062940778772955174) (lf 3408201) (lf 3408201)))) (node (node (node (lf 1409359877) (lf 819744752848519196) (lf 1153040265150922822) (lf 1409359877)) (node (lf 61026184060943) (lf 139652339056726) (lf 61026184060943) (lf 61026184060943)) (node (lf 1513254010252525640) (lf 1130533259848810532) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 2023543) (lf 7231862345302922264590) (lf 2023543) (lf 2023543))) (node (node (lf 24740957888523) (lf 878297596391964716) (lf 24740957888523) (lf 24740957888523)) (node (lf 101717107957927) (lf 9150593961442522431532) (lf 101717107957927) (lf 101717107957927)) (node (lf 8120901705) (lf 138004682702958) (lf 8120901705) (lf 8120901705)) (node (lf 25502253116) (lf 6125057705276382412822) (lf 25502253116) (lf 25502253116))) (node (node (lf 118209782145159) (lf 1144026468625399884) (lf 118209782145159) (lf 118209782145159)) (node (lf 12953559197) (lf 9150593976835685220424) (lf 12953559197) (lf 12953559197)) (node (lf 876647) (lf 7231754255613330292744) (lf 876647) (lf 876647)) (node (lf 3309861) (lf 101166076264484) (lf 3309861) (lf 3309861))) (node (node (lf 30239724199943) (lf 136350717116456) (lf 30239724199943) (lf 30239724199943)) (node (lf 8486466154191170060422) (lf 747682759824424974) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1117019166727536808) (lf 140746615816200) (lf 1117019166727536808) (lf 1117019166727536808)) (node (lf 3211609) (lf 17181376560) (lf 3211609) (lf 3211609)))) (node (node (node (lf 11074183301) (lf 11678277678) (lf 11074183301) (lf 11074183301)) (node (lf 1071961176664227982) (lf 7379508369780556333096) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14161584277) (lf 1130512369261789222) (lf 14161584277) (lf 14161584277)) (node (lf 140204444672231) (lf 101164599869454) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 13758603405) (lf 810743601377476654) (lf 13758603405) (lf 13758603405)) (node (lf 9076653869361651826838) (lf 918829986730311726) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1827037) (lf 1130534361507938372) (lf 1827037) (lf 1827037)) (node (lf 9408965512754617893054) (lf 101165136478230) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1269787) (lf 105563585773596) (lf 1269787) (lf 1269787)) (node (lf 17114325175) (lf 738675560167014408) (lf 17114325175) (lf 17114325175)) (node (lf 1990819) (lf 828744803935240200) (lf 1990819) (lf 1990819)) (node (lf 3309875) (lf 9002902910864219226148) (lf 3309875) (lf 3309875))) (node (node (lf 8486322024707295297670) (lf 109962840309806) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13490512069) (lf 747682760227078164) (lf 13490512069) (lf 13490512069)) (node (lf 15906726093) (lf 828752500785184780) (lf 15906726093) (lf 15906726093)) (node (lf 3228003) (lf 1071975465952673840) (lf 3228003) (lf 3228003)))) (node (node (node (lf 11208302727) (lf 13690830915) (lf 11208302727) (lf 11208302727)) (node (lf 16308953267) (lf 1116985074618318888) (lf 16308953267) (lf 16308953267)) (node (lf 1761367) (lf 12349300784) (lf 1761367) (lf 1761367)) (node (lf 9150697582724241866934) (lf 1153040261392826382) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1171593) (lf 1008905283517022260) (lf 1171593) (lf 1171593)) (node (lf 516157) (lf 9150548929844295155764) (lf 516157) (lf 516157)) (node (lf 15101305037) (lf 140750777180230) (lf 15101305037) (lf 15101305037)) (node (lf 3326211) (lf 1153029266813255702) (lf 3326211) (lf 3326211))) (node (node (lf 1843357) (lf 7379481341585722294300) (lf 1843357) (lf 1843357)) (node (lf 565315) (lf 1062934733338279944) (lf 565315) (lf 565315)) (node (lf 16443547845) (lf 747672310303211528) (lf 16443547845) (lf 16443547845)) (node (lf 3473729) (lf 972868784883105830) (lf 3473729) (lf 3473729))) (node (node (lf 11342749833) (lf 105565330604086) (lf 11342749833) (lf 11342749833)) (node (lf 59928820162629) (lf 738675561106538518) (lf 59928820162629) (lf 59928820162629)) (node (lf 17114718439) (lf 882806691430170636) (lf 17114718439) (lf 17114718439)) (node (lf 3252619) (lf 118759604551760) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1138823) (lf 3506559) (lf 8707836088069808390212) (lf 1138823)) (node (lf 130303739125901) (lf 139651399532616) (lf 130303739125901) (lf 130303739125901)) (node (lf 44535523106831) (lf 90170355744804) (lf 44535523106831) (lf 44535523106831)) (node (lf 8121131123) (lf 828743704826249230) (lf 8121131123) (lf 8121131123))) (node (node (lf 900812293645844612) (lf 810740302842593320) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 6936804533563976614036) (lf 7527172396562072010796) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9076798002144061571222) (lf 17181925424) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16712114361) (lf 101165002522644) (lf 16712114361) (lf 16712114361))) (node (node (lf 10537312389) (lf 109962102161480) (lf 10537312389) (lf 10537312389)) (node (lf 4362575925) (lf 963875879145553984) (lf 4362575925) (lf 4362575925)) (node (lf 193520556818520) (lf 1108015261108060268) (lf 193520556818520) (lf 193520556818520)) (node (lf 3408153) (lf 101166076002340) (lf 3408153) (lf 3408153))) (node (node (lf 125905692598437) (lf 9371909845535072895004) (lf 125905692598437) (lf 125905692598437)) (node (lf 47834058006599) (lf 891797947766325260) (lf 47834058006599) (lf 47834058006599)) (node (lf 2040039) (lf 7969876220142187741192) (lf 2040039) (lf 2040039)) (node (lf 3457357) (lf 8781623047872106397734) (lf 3457357) (lf 3457357)))) (node (node (node (lf 2483134469) (lf 107212853329948) (lf 1153056757825585222) (lf 2483134469)) (node (lf 91277957943850287122169894) (lf 6420241649148895789096) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1728595) (lf 1107975678689460260) (lf 1728595) (lf 1728595)) (node (lf 69827109511223) (lf 8707601871202370748430) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 42334217805837) (lf 864785697394393132) (lf 42334217805837) (lf 42334217805837)) (node (lf 135802505339063) (lf 7084369475098456277038) (lf 135802505339063) (lf 135802505339063)) (node (lf 16711885015) (lf 138005219573878) (lf 16711885015) (lf 16711885015)) (node (lf 1720444884563640382) (lf 7305649325995941199894) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 963870385950048390) (lf 136352529055822) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 864795044384964764) (lf 9372062994310682837068) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 1925349) (lf 6124958618387998687240) (lf 1925349) (lf 1925349)) (node (lf 3227943) (lf 1107986674409717796) (lf 3227943) (lf 3227943))) (node (node (lf 88859811120682653817520134) (lf 100067101294636) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 48933166964805) (lf 138001058480142) (lf 48933166964805) (lf 48933166964805)) (node (lf 15906726059) (lf 8781713103371979554824) (lf 15906726059) (lf 15906726059)) (node (lf 3490139) (lf 1062957271447273520) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1006706695) (lf 13087703092) (lf 1006706695) (lf 1006706695)) (node (lf 35737416605737) (lf 7896026211044618059816) (lf 35737416605737) (lf 35737416605737)) (node (lf 16443449541) (lf 1130522264866586662) (lf 16443449541) (lf 16443449541)) (node (lf 136905775440055) (lf 7969876223440722624526) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 112711552966797) (lf 900827139535339566) (lf 112711552966797) (lf 112711552966797)) (node (lf 136901614297269) (lf 1144009971320078382) (lf 136901614297269) (lf 136901614297269)) (node (lf 1810587) (lf 140754334285892) (lf 1810587) (lf 1810587)) (node (lf 17249067233) (lf 972859988790083606) (lf 17249067233) (lf 17249067233))) (node (node (lf 1269899) (lf 117658213859356) (lf 1269899) (lf 1269899)) (node (lf 1441187619047702576) (lf 85221278351368) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7315693637) (lf 7969669054559328321544) (lf 7315693637) (lf 7315693637)) (node (lf 3359031) (lf 1062939679261327396) (lf 3359031) (lf 3359031))) (node (node (lf 26940786663433) (lf 123156980039726) (lf 26940786663433) (lf 26940786663433)) (node (lf 14564270277) (lf 101165472841748) (lf 14564270277) (lf 14564270277)) (node (lf 15906676909) (lf 7969732107153134878732) (lf 15906676909) (lf 15906676909)) (node (lf 3195245) (lf 140753461166128) (lf 3195245) (lf 3195245)))) (node (node (node (lf 13355835527) (lf 1597518) (lf 13355835527) (lf 13355835527)) (node (lf 64324987297813) (lf 9371909852132142661672) (lf 64324987297813) (lf 64324987297813)) (node (lf 47834326425623) (lf 108862053597232) (lf 47834326425623) (lf 47834326425623)) (node (lf 66528440393817) (lf 675621313334919188) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 1543675923) (lf 963870386754863158) (lf 1543675923) (lf 1543675923)) (node (lf 11584834534455200006170) (lf 864791189248278582) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 14832738461) (lf 129752774836304) (lf 14832738461) (lf 14832738461)) (node (lf 3482023) (lf 972859988790345750) (lf 3482023) (lf 3482023))) (node (node (lf 303139) (lf 7896017197248293535772) (lf 303139) (lf 303139)) (node (lf 1614019) (lf 1107970729612066824) (lf 1614019) (lf 1614019)) (node (lf 7986864231) (lf 101164196954120) (lf 7986864231) (lf 7986864231)) (node (lf 3178821) (lf 1062950678270148646) (lf 3178821) (lf 3178821))) (node (node (lf 3154485291) (lf 117659958689846) (lf 3154485291) (lf 3154485291)) (node (lf 12249124497688531386436) (lf 101165472858134) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 140203773452463) (lf 140749837533196) (lf 140203773452463) (lf 140203773452463)) (node (lf 3424633) (lf 140751985377368) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 1204363) (lf 136350381572163) (lf 1153051260133146692) (lf 1204363)) (node (lf 1062952877763674276) (lf 136353133035596) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 100949364644900102929465414) (lf 882795697320525860) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16712114419) (lf 675618012652552206) (lf 16712114419) (lf 16712114419))) (node (node (lf 9597722763) (lf 900827139132686376) (lf 9597722763) (lf 9597722763)) (node (lf 9002857884217955877012) (lf 918828887218683948) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1777753) (lf 138001998348358) (lf 1777753) (lf 1777753)) (node (lf 141303956054201) (lf 7305793440084505690132) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1237015) (lf 1117002669690388552) (lf 1237015) (lf 1237015)) (node (lf 4094074925) (lf 9150548936441364922432) (lf 4094074925) (lf 4094074925)) (node (lf 17248821471) (lf 1099009161364930670) (lf 17248821471) (lf 17248821471)) (node (lf 3391773) (lf 972867685371478052) (lf 3391773) (lf 3391773))) (node (node (lf 125906229436549) (lf 98967321215016) (lf 125906229436549) (lf 125906229436549)) (node (lf 98530627489893313900199942) (lf 1062934733606715404) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2040037) (lf 891787498379329544) (lf 2040037) (lf 2040037)) (node (lf 3211601) (lf 1153055656166457382) (lf 3211601) (lf 3211601)))) (node (node (node (lf 4630814725) (lf 1116982328255512604) (lf 1108015258624950352) (lf 4630814725)) (node (lf 105015105872015) (lf 774711500119310376) (lf 105015105872015) (lf 105015105872015)) (node (lf 1728659) (lf 140754334023716) (lf 1728659) (lf 1728659)) (node (lf 69826975260727) (lf 1153011674090078222) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 10537246859) (lf 918841537910636588) (lf 10537246859) (lf 10537246859)) (node (lf 135801968418983) (lf 9371765740242601426990) (lf 135801968418983) (lf 135801968418983)) (node (lf 15101272265) (lf 1130512371275055172) (lf 15101272265) (lf 15101272265)) (node (lf 141304358953199) (lf 1153011674626949142) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 5972877333) (lf 1117015865977405536) (lf 5972877333) (lf 5972877333)) (node (lf 8523358271) (lf 9150593984532266614870) (lf 8523358271) (lf 8523358271)) (node (lf 1925351) (lf 6124985639985762959368) (lf 1925351) (lf 1925351)) (node (lf 3457321) (lf 7969876235535350530084) (lf 3457321) (lf 3457321))) (node (node (lf 127005338443943) (lf 11543363628) (lf 127005338443943) (lf 127005338443943)) (node (lf 48933166964745) (lf 1130512367651176462) (lf 48933166964745) (lf 48933166964745)) (node (lf 9224444023324234301610) (lf 639588118269378572) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3408225) (lf 1062958370958917680) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1543626759) (lf 12886237248) (lf 1543626759) (lf 1543626759)) (node (lf 1466419) (lf 7896107275837910876200) (lf 1466419) (lf 1466419)) (node (lf 14832672917) (lf 1130534359494672422) (lf 14832672917) (lf 14832672917)) (node (lf 135805995245751) (lf 7969885230639977381902) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1216014781350232070) (lf 107214061289518) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 136902151184565) (lf 9371954891426951331886) (lf 136902151184565) (lf 136902151184565)) (node (lf 1826971) (lf 1130522267014070342) (lf 1826971) (lf 1826971)) (node (lf 17248821441) (lf 882806692101259286) (lf 17248821441) (lf 17248821441))) (node (node (lf 1279055281468424212) (lf 7527028272577902870556) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 175926223011888) (lf 882790748243132424) (lf 175926223011888) (lf 175926223011888)) (node (lf 6778560549) (lf 7231862342004387381256) (lf 6778560549) (lf 6778560549)) (node (lf 3391803) (lf 140748494864420) (lf 3391803) (lf 3391803))) (node (node (lf 101716168335525) (lf 105565196386356) (lf 101716168335525) (lf 101716168335525)) (node (lf 972888033719779464) (lf 1130512368053829652) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1957999) (lf 101164465389580) (lf 1957999) (lf 1957999)) (node (lf 3162479) (lf 107764488208452) (lf 3162479) (lf 3162479)))) (node (node (node (lf 7305658333200028598407) (lf 15033720928) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 101716973740181) (lf 7527055302971760164908) (lf 101716973740181) (lf 101716973740181)) (node (lf 103367511432038939215052822) (lf 118757658394672) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 206716307144792) (lf 7305649324896429572116) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 12013707411) (lf 1144014371850010678) (lf 12013707411) (lf 12013707411)) (node (lf 1548443) (lf 9150485880549023481910) (lf 1548443) (lf 1548443)) (node (lf 8523620447) (lf 134150821412944) (lf 8523620447) (lf 8523620447)) (node (lf 3211529) (lf 9076861016248450646038) (lf 3211529) (lf 3211529))) (node (node (lf 1351843) (lf 9371765730346996776988) (lf 1351843) (lf 1351843)) (node (lf 1613893) (lf 698139315498287116) (lf 1613893) (lf 1613893)) (node (lf 7986798631) (lf 972852292208689160) (lf 7986798631) (lf 7986798631)) (node (lf 3293509) (lf 882796791798988838) (lf 3293509) (lf 3293509))) (node (node (lf 11745452171) (lf 109964048269376) (lf 11745452171) (lf 11745452171)) (node (lf 130305886871693) (lf 1130512368188047382) (lf 130305886871693) (lf 130305886871693)) (node (lf 2105583) (lf 8707745985290935238668) (lf 2105583) (lf 2105583)) (node (lf 3187075) (lf 140753864425588) (lf 3187075) (lf 3187075)))))) (node (node (node (node (node (lf 548871) (lf 3441021) (lf 8781541999571487998020) (lf 548871)) (node (lf 59926403964941) (lf 136352327729216) (lf 59926403964941) (lf 59926403964941)) (node (lf 990904631520952460) (lf 1130534358420930582) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7852679251) (lf 1153030365653811212) (lf 7852679251) (lf 7852679251))) (node (node (lf 4899282953) (lf 16643981379) (lf 4899282953) (lf 4899282953)) (node (lf 134702859493557) (lf 7896017206044386557996) (lf 134702859493557) (lf 134702859493557)) (node (lf 135804250415303) (lf 138004682096688) (lf 135804250415303) (lf 135804250415303)) (node (lf 141303956299961) (lf 1153012774004375572) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 1946329107) (lf 963875884313002048) (lf 1946329107) (lf 1946329107)) (node (lf 2056383) (lf 9371909859828724056118) (lf 2056383) (lf 2056383)) (node (lf 17114603743) (lf 1071975468972752984) (lf 17114603743) (lf 17114603743)) (node (lf 3195149) (lf 747687701318516772) (lf 3195149) (lf 3195149))) (node (node (lf 29140078370853) (lf 7896125283639350624284) (lf 29140078370853) (lf 29140078370853)) (node (lf 11953940561512599404548) (lf 747682759690207244) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1892519) (lf 972878683709308936) (lf 1892519) (lf 1892519)) (node (lf 3260743) (lf 7969885243834116915238) (lf 3260743) (lf 3260743)))) (node (node (node (lf 7158066364012550996100) (lf 774708756574732316) (lf 140750776565830) (lf 7158066364012550996100)) (node (lf 1433647) (lf 17046683726) (lf 1433647) (lf 1433647)) (node (lf 53331750412361) (lf 137999715794980) (lf 53331750412361) (lf 53331750412361)) (node (lf 16712114357) (lf 6125057700878335901710) (lf 16712114357) (lf 16712114357))) (node (node (lf 13624500363) (lf 1116999921246863400) (lf 13624500363) (lf 13624500363)) (node (lf 11437512784544503578646) (lf 8265105209906579554348) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 66526963769417) (lf 129754721378412) (lf 66526963769417) (lf 66526963769417)) (node (lf 2056427) (lf 140747421122580) (lf 2056427) (lf 2056427))) (node (node (lf 47832446984211) (lf 1008918477656555596) (lf 47832446984211) (lf 47832446984211)) (node (lf 499741) (lf 1117002666804363336) (lf 499741) (lf 499741)) (node (lf 843877) (lf 140753998102555) (lf 843877) (lf 843877)) (node (lf 3178789) (lf 140748494602276) (lf 3178789) (lf 3178789))) (node (node (lf 8412526040113556504708) (lf 11274928168) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1035945575462789314) (lf 140754333827084) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 2039977) (lf 972852292208951304) (lf 2039977) (lf 2039977)) (node (lf 3359063) (lf 129754720993328) (lf 3359063) (lf 3359063)))) (node (node (node (lf 10000375941) (lf 11544059948) (lf 9076870070726705397868) (lf 10000375941)) (node (lf 1071961176664260774) (lf 783718699374067752) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16443449555) (lf 882796796832153638) (lf 16443449555) (lf 16443449555)) (node (lf 140204444672243) (lf 78070694674446) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 11610988677) (lf 1008913530458210348) (lf 11610988677) (lf 11610988677)) (node (lf 9076653869361651925158) (lf 900815588220796974) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 778315) (lf 1062957274601717828) (lf 778315) (lf 778315)) (node (lf 9445881521099734106302) (lf 7969741119849947774998) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 153937533648916) (lf 95667980976156) (lf 153937533648916) (lf 153937533648916)) (node (lf 12953575599) (lf 1130480481410842632) (lf 12953575599) (lf 12953575599)) (node (lf 1925315) (lf 6051207670890045292552) (lf 1925315) (lf 1925315)) (node (lf 3244337) (lf 7969885242734605287460) (lf 3244337) (lf 3244337))) (node (node (lf 8486322024707362447522) (lf 98967723868206) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 12101460469257547055112) (lf 1130534357884059662) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 7315693613) (lf 1153003977374351372) (lf 7315693613) (lf 7315693613)) (node (lf 3539297) (lf 130849266335792) (lf 3539297) (lf 3539297)))) (node (node (node (lf 4765048839) (lf 13422362691) (lf 4765048839) (lf 4765048839)) (node (lf 12148170899) (lf 9150503887250951602216) (lf 12148170899) (lf 12148170899)) (node (lf 1098997070428668052) (lf 140748629696550) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 9372063017957968363734) (lf 140747018469390) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 95667109314694) (lf 107214463942708) (lf 95667109314694) (lf 95667109314694)) (node (lf 1116994424628740264) (lf 8265060178308352278580) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 1663131) (lf 1098987171132375110) (lf 1663131) (lf 1663131)) (node (lf 3219847) (lf 7305793441184017317910) (lf 3219847) (lf 3219847))) (node (node (lf 14832345229) (lf 7895981168451274506268) (lf 14832345229) (lf 14832345229)) (node (lf 17248559289) (lf 137997836746760) (lf 17248559289) (lf 17248559289)) (node (lf 16443613413) (lf 828753600028393480) (lf 16443613413) (lf 16443613413)) (node (lf 3375425) (lf 1153055656032239652) (lf 3375425) (lf 3375425))) (node (node (lf 11342766217) (lf 123157382692916) (lf 11342766217) (lf 11342766217)) (node (lf 1053954476615417994) (lf 1130534358286712852) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 13503516619794991923246) (lf 1062926485121531916) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3482023) (lf 972886383511928902) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1204357) (lf 3383707) (lf 1071964470836330564) (lf 1204357)) (node (lf 59926403915789) (lf 117661166649416) (lf 59926403915789) (lf 59926403915789)) (node (lf 1062970472097415308) (lf 140754333909014) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16309182643) (lf 8707836057283482812428) (lf 16309182643) (lf 16309182643))) (node (node (lf 11342520453) (lf 17047249022) (lf 11342520453) (lf 11342520453)) (node (lf 103915996881045) (lf 7896071249239915102252) (lf 103915996881045) (lf 103915996881045)) (node (lf 135804116066455) (lf 138005219033136) (lf 135804116066455) (lf 135804116066455)) (node (lf 17249018101) (lf 140747420860436) (lf 17249018101) (lf 17249018101))) (node (node (lf 10537312403) (lf 1144019869408149568) (lf 10537312403) (lf 10537312403)) (node (lf 1400987) (lf 9371846814931498893376) (lf 1400987) (lf 1400987)) (node (lf 53332690018385) (lf 1130534364192292972) (lf 53332690018385) (lf 53332690018385)) (node (lf 3244303) (lf 747687703466000420) (lf 3244303) (lf 3244303))) (node (node (lf 88255274414894044026257412) (lf 1116978477548552220) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 13758931077) (lf 138001058463756) (lf 13758931077) (lf 13758931077)) (node (lf 16577781959) (lf 140749837500424) (lf 16577781959) (lf 16577781959)) (node (lf 3457353) (lf 1071947978161913894) (lf 3457353) (lf 3457353)))) (node (node (node (lf 2483101701) (lf 864780749122306076) (lf 9076861042636729712710) (lf 2483101701)) (node (lf 25841409253391) (lf 136354475212896) (lf 25841409253391) (lf 25841409253391)) (node (lf 1513262256791076940) (lf 1071946881670430756) (lf 1513262256791076940) (lf 1513262256791076940)) (node (lf 69827109511283) (lf 7305649321597894688782) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 42333143932939) (lf 810742501865848876) (lf 42333143932939) (lf 42333143932939)) (node (lf 135802102669491) (lf 9371954890327439704108) (lf 135802102669491) (lf 135802102669491)) (node (lf 12691900407449987498056) (lf 134152767889524) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 208914994790460) (lf 738672805482364950) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 100065692762246) (lf 117658683621454) (lf 100065692762246) (lf 100065692762246)) (node (lf 12685058221) (lf 1117004865827618892) (lf 12685058221) (lf 12685058221)) (node (lf 843811) (lf 630578719991365640) (lf 843811) (lf 843811)) (node (lf 3326245) (lf 972878685588357156) (lf 3326245) (lf 3326245))) (node (node (lf 56628540203047) (lf 139649252048936) (lf 56628540203047) (lf 56628540203047)) (node (lf 1035945575395639430) (lf 85221681004558) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7449976939) (lf 8707836055084459556872) (lf 7449976939) (lf 7449976939)) (node (lf 3277145) (lf 891820483057057840) (lf 3277145) (lf 3277145)))) (node (node (node (lf 13221666949) (lf 11677491246) (lf 13221666949) (lf 13221666949)) (node (lf 26941189365801) (lf 7527082322370501181480) (lf 26941189365801) (lf 26941189365801)) (node (lf 14832836805) (lf 91269867634726) (lf 14832836805) (lf 14832836805)) (node (lf 140204444672215) (lf 140749837549582) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 13758734477) (lf 819750800632234030) (lf 13758734477) (lf 13758734477)) (node (lf 9076653868811560468630) (lf 963865983540903982) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810643) (lf 1107993270875504708) (lf 1810643) (lf 1810643)) (node (lf 17249067257) (lf 882787994900496406) (lf 17249067257) (lf 17249067257))) (node (node (lf 237595) (lf 109961632350236) (lf 237595) (lf 237595)) (node (lf 17114325167) (lf 1130493675550572552) (lf 17114325167) (lf 17114325167)) (node (lf 8929278100447367282850) (lf 7231799291609604079624) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3375413) (lf 9076689887159191650340) (lf 3375413) (lf 3375413))) (node (node (lf 1384489) (lf 112161863598126) (lf 1384489) (lf 1384489)) (node (lf 110514274869385) (lf 1130494775867523092) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906726061) (lf 7231862344203410636812) (lf 15906726061) (lf 15906726061)) (node (lf 3260771) (lf 1108004263508508720) (lf 3260771) (lf 3260771)))) (node (node (node (lf 13355786375) (lf 13691805772) (lf 13355786375) (lf 13355786375)) (node (lf 16308920467) (lf 1144006672785195048) (lf 16308920467) (lf 16308920467)) (node (lf 65426915254343) (lf 16845832240) (lf 65426915254343) (lf 65426915254343)) (node (lf 9372063017957162926262) (lf 9076861011850404134926) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 1155209) (lf 1008913530995081268) (lf 1155209) (lf 1155209)) (node (lf 516147) (lf 9371909858729212428340) (lf 516147) (lf 516147)) (node (lf 15101304989) (lf 140754334302278) (lf 15101304989) (lf 15101304989)) (node (lf 3350935) (lf 891795194960723990) (lf 3350935) (lf 3350935))) (node (node (lf 1843393) (lf 783712102304301084) (lf 1843393) (lf 1843393)) (node (lf 581699) (lf 1130533257969762312) (lf 581699) (lf 581699)) (node (lf 16443547813) (lf 7969741112153366380552) (lf 16443547813) (lf 16443547813)) (node (lf 3506497) (lf 1107976775717486630) (lf 3506497) (lf 3506497))) (node (node (lf 12416524425) (lf 109963377180726) (lf 12416524425) (lf 12416524425)) (node (lf 44535388872717) (lf 747682760361295894) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040911023) (lf 891813890684928012) (lf 16040911023) (lf 16040911023)) (node (lf 3277175) (lf 129754720993360) (lf 3277175) (lf 3277175))))) (node (node (node (node (lf 1204359) (lf 3539327) (lf 8781623064364780814404) (lf 1204359)) (node (lf 130304812884133) (lf 13690847308) (lf 130304812884133) (lf 130304812884133)) (node (lf 61029271347279) (lf 137999715532836) (lf 61029271347279) (lf 61029271347279)) (node (lf 8121131109) (lf 1153002877996924942) (lf 8121131109) (lf 8121131109))) (node (node (lf 1138699) (lf 819747502097350696) (lf 1138699) (lf 1138699)) (node (lf 9002857885867424759972) (lf 900814488709169196) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9076770979996205891734) (lf 107764488822852) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 136905641107641) (lf 972878684514615316) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 12147990677) (lf 109964249645128) (lf 12147990677) (lf 12147990677)) (node (lf 4362575917) (lf 1008911876090347584) (lf 4362575917) (lf 4362575917)) (node (lf 193520556818512) (lf 1130538762238869612) (lf 193520556818512) (lf 193520556818512)) (node (lf 3424537) (lf 882795691481890852) (lf 3424537) (lf 3424537))) (node (node (lf 99517145063557) (lf 9372062967922403770396) (lf 99517145063557) (lf 99517145063557)) (node (lf 56630687948871) (lf 1130512367516958732) (lf 56630687948871) (lf 56630687948871)) (node (lf 1892553) (lf 8707745983091911983112) (lf 1892553) (lf 1892553)) (node (lf 3359055) (lf 1153040263003439142) (lf 3359055) (lf 3359055)))) (node (node (node (lf 4630618117) (lf 963859940924637212) (lf 1062968266563715152) (lf 4630618117)) (node (lf 96218744414351) (lf 6641602578033813061672) (lf 96218744414351) (lf 96218744414351)) (node (lf 12470512451469747699730) (lf 1130538757407031332) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 66528440279127) (lf 8781388847497343172622) (lf 66528440279127) (lf 66528440279127))) (node (node (lf 9887652997285959254020) (lf 900814494413422636) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 101717107859607) (lf 7379517380278345973806) (lf 101717107859607) (lf 101717107859607)) (node (lf 123709622509769) (lf 17181376667) (lf 123709622509769) (lf 123709622509769)) (node (lf 1720444884563509310) (lf 738672807629848598) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 117659959222406) (lf 139651063988302) (lf 117659959222406) (lf 117659959222406)) (node (lf 1564735) (lf 1008923970718318670) (lf 1564735) (lf 1564735)) (node (lf 1990885) (lf 639585919246123016) (lf 1990885) (lf 1990885)) (node (lf 3260711) (lf 140749837729828) (lf 3260711) (lf 3260711))) (node (node (lf 88859811120685952352403462) (lf 105564659515436) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 40136939708425) (lf 882790748645785614) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040943819) (lf 9076861008551869251592) (lf 16040943819) (lf 16040943819)) (node (lf 3539291) (lf 140750642249776) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1543577607) (lf 12214255651) (lf 1543577607) (lf 1543577607)) (node (lf 1369121227842879528) (lf 8265006128515753967656) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 14564237461) (lf 1062940781927301158) (lf 14564237461) (lf 14564237461)) (node (lf 136905775308983) (lf 8707745986390446866446) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 7527046286980775231620) (lf 918829992434565166) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 106115288719529) (lf 8265105211006091182126) (lf 106115288719529) (lf 106115288719529)) (node (lf 1827027) (lf 108862053679174) (lf 1827027) (lf 1827027)) (node (lf 17249067201) (lf 1071939182068629526) (lf 17249067201) (lf 17249067201))) (node (node (lf 1286173) (lf 123155772080156) (lf 1286173) (lf 1286173)) (node (lf 175926223028284) (lf 137997836484616) (lf 175926223028284) (lf 175926223028284)) (node (lf 7315693605) (lf 1153003977105915912) (lf 7315693605) (lf 7315693605)) (node (lf 3408183) (lf 1071946878650286116) (lf 3408183) (lf 3408183))) (node (node (lf 26940786647049) (lf 136351119769646) (lf 26940786647049) (lf 26940786647049)) (node (lf 119310502109321) (lf 138001058529300) (lf 119310502109321) (lf 119310502109321)) (node (lf 15906480301) (lf 9002749775282748817420) (lf 15906480301) (lf 15906480301)) (node (lf 3244397) (lf 140753863868464) (lf 3244397) (lf 3244397)))) (node (node (node (lf 11208417415) (lf 14362632278) (lf 11208417415) (lf 11208417415)) (node (lf 11363464594523139899412) (lf 9150593959243499175976) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 65426780905495) (lf 138001997414448) (lf 65426780905495) (lf 65426780905495)) (node (lf 206716307161204) (lf 1153003977911222292) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 3422724115) (lf 1008906383028650038) (lf 3422724115) (lf 3422724115)) (node (lf 1564861) (lf 8265006136212335362102) (lf 1564861) (lf 1564861)) (node (lf 1826911) (lf 138004547862608) (lf 1826911) (lf 1826911)) (node (lf 3514795) (lf 1062931982679932950) (lf 3514795) (lf 3514795))) (node (node (lf 319523) (lf 8264952078723155656732) (lf 319523) (lf 319523)) (node (lf 1630403) (lf 140747891343368) (lf 1630403) (lf 1630403)) (node (lf 7449927751) (lf 882780298319101960) (lf 7449927751) (lf 7449927751)) (node (lf 3195205) (lf 1107986674543935526) (lf 3195205) (lf 3195205))) (node (node (lf 11745468587) (lf 123157516910646) (lf 11745468587) (lf 11745468587)) (node (lf 12248998395249496195084) (lf 138001058545686) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1144045712696983726) (lf 7305793435686459179020) (lf 1144045712696983726) (lf 1144045712696983726)) (node (lf 3449251) (lf 1108015263054217324) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1335435) (lf 10940022812) (lf 1153056757691367492) (lf 1335435)) (node (lf 1062944631225090188) (lf 139651667968076) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 100949364644900102929465358) (lf 1130511269615927332) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 136905641320629) (lf 7231799294908138962958) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 11476770955) (lf 918841537642201128) (lf 11476770955) (lf 11476770955)) (node (lf 9002857885867424645268) (lf 7896125292435443646508) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 66526963769431) (lf 12349300816) (lf 66526963769431) (lf 66526963769431)) (node (lf 16711884985) (lf 882786896194338836) (lf 16711884985) (lf 16711884985))) (node (node (lf 3691175955) (lf 1144024267454660680) (lf 3691175955) (lf 3691175955)) (node (lf 4094074909) (lf 9371909865326282195008) (lf 4094074909) (lf 4094074909)) (node (lf 15101305049) (lf 1130538762373087342) (lf 15101305049) (lf 15101305049)) (node (lf 3440925) (lf 1062939679261065252) (lf 3440925) (lf 3440925))) (node (node (lf 6641602578041397330052) (lf 100066832859176) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 98531217785703672605851654) (lf 1130533258238197772) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1876169) (lf 7969885227341442498568) (lf 1876169) (lf 1876169)) (node (lf 3244369) (lf 107764488110128) (lf 3244369) (lf 3244369)))) (node (node (node (lf 9463472261) (lf 1116999920441557020) (lf 140753326932048) (lf 9463472261)) (node (lf 131404458746023) (lf 7895981175048344272936) (lf 131404458746023) (lf 131404458746023)) (node (lf 16309215443) (lf 91269867372582) (lf 16309215443) (lf 16309215443)) (node (lf 69826975162455) (lf 747675608838094862) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 11610988683) (lf 94568939372588) (lf 11610988683) (lf 11610988683)) (node (lf 135802505322663) (lf 864786791201767470) (lf 135802505322663) (lf 135802505322663)) (node (lf 16711950553) (lf 107762542051396) (lf 16711950553) (lf 16711950553)) (node (lf 141304358953183) (lf 747680004737122326) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 5972877321) (lf 1144037463741677664) (lf 5972877321) (lf 5972877321)) (node (lf 4228309039) (lf 9372062999808240975958) (lf 4228309039) (lf 4228309039)) (node (lf 1990887) (lf 828743704423596040) (lf 1990887) (lf 1990887)) (node (lf 3506473) (lf 8707745998485074772004) (lf 3506473) (lf 3506473))) (node (node (lf 100616656707719) (lf 117659287601196) (lf 100616656707719) (lf 100616656707719)) (node (lf 48933703852101) (lf 85221681266702) (lf 48933703852101) (lf 48933703852101)) (node (lf 1941613) (lf 6051198665889813790732) (lf 1941613) (lf 1941613)) (node (lf 3440993) (lf 1107994367903711280) (lf 3440993) (lf 3440993)))) (node (node (node (lf 2617368583) (lf 12885450816) (lf 2617368583) (lf 2617368583)) (node (lf 3691421747) (lf 8265042157312772997160) (lf 3691421747) (lf 3691421747)) (node (lf 16443285653) (lf 1130537658029604902) (lf 16443285653) (lf 16443285653)) (node (lf 140204310323415) (lf 1153030365788028942) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 9961593105863866925062) (lf 1116988376039227438) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 136901614280873) (lf 9371765743541136310324) (lf 136901614280873) (lf 136901614280873)) (node (lf 1728715) (lf 1062958374113345606) (lf 1728715) (lf 1728715)) (node (lf 1157564758855778496) (lf 891813891356016662) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 1279055281468424204) (lf 7895963154052764991516) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 12953575609) (lf 1130511267736879112) (lf 12953575609) (lf 12953575609)) (node (lf 1941733) (lf 7305649318299359805448) (lf 1941733) (lf 1941733)) (node (lf 3440955) (lf 8707836070477622345764) (lf 3440955) (lf 3440955))) (node (node (lf 92919941079177) (lf 109963242962996) (lf 92919941079177) (lf 92919941079177)) (node (lf 1663051) (lf 85222083919892) (lf 1663051) (lf 1663051)) (node (lf 69826438324271) (lf 882782497342357516) (lf 69826438324271) (lf 69826438324271)) (node (lf 3244399) (lf 972885284000301124) (lf 3244399) (lf 3244399)))) (node (node (node (lf 1122313) (lf 15033172035) (lf 1122313) (lf 1122313)) (node (lf 99517816152213) (lf 783720898397323308) (lf 99517816152213) (lf 99517816152213)) (node (lf 119311441748167) (lf 138003205521456) (lf 119311441748167) (lf 119311441748167)) (node (lf 141303956300021) (lf 738671708118220820) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 12013723795) (lf 918839888039215168) (lf 12013723795) (lf 12013723795)) (node (lf 2056381) (lf 9371846809433940754486) (lf 2056381) (lf 2056381)) (node (lf 6376054863) (lf 17181139024) (lf 6376054863) (lf 6376054863)) (node (lf 3227913) (lf 1153051257046138902) (lf 3227913) (lf 3227913))) (node (node (lf 1368227) (lf 864776895597117468) (lf 1368227) (lf 1368227)) (node (lf 11953940561512800755778) (lf 1130484879725854732) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 6912794663) (lf 140746615554056) (lf 6912794663) (lf 6912794663)) (node (lf 3342661) (lf 7969876236634862157862) (lf 3342661) (lf 3342661))) (node (node (lf 15772016811) (lf 112163071557696) (lf 15772016811) (lf 15772016811)) (node (lf 130306960629957) (lf 85222218137622) (lf 130306960629957) (lf 130306960629957)) (node (lf 2105581) (lf 1153029266142167052) (lf 2105581) (lf 2105581)) (node (lf 3219847) (lf 140753998643318) (lf 3219847) (lf 3219847)))))))
set_option maxRecDepth 524288 in
private def p33011 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3adc15c8f5b22861e0c3ff8777231e464609f8f52a31f0dbc8bb813b0bca39fa8c1d1831e59463611585e6a3170ae40e541cd839a46262ff8f5ca30b19b41618eb6839b07348b08f53230a3c3c02c91890dfa1ffc3bb90a7079a3cec8c3c36d230d46262c28377184e3094044813f028200a401891451d6e39fc79d83cd0ac60e441d6843908ba0fec24684e8a30f00c41c25185a2c2458e7a9858522c5460e34d8f5ca30307fc189517f879a0eaa87bd0f70eed45f6018914aa2c316141bb83d1075507367aa8f45039a45828bac1770afe06d28b8c5872181073602d917701121c0c3b2878b06de45c478781cd1eb6450c8ba8eb6a2f71a647ae51758b0e430479645e588ae0e1479d41cd80b645dc04487030eca1f948b88f0f0f161a240e682b91e5907362c3817f039a089c7ae85e50aee17f47ab45e586de0e84236866b0d621af47ab85af0bc945c602d917701121c043dc87390e061d943c5836f02ee15fc8b88f5b228606d475b82a122e945de018802d22ed45d62bf836f0e061d943c583a108da04ca8b8c05b22ea3adc8b89179811204ec01891779cfe115c79d51718afe05dc38087b922e23c6a8bac48b1e5a45ce15d8132a2e31ce40d9822b22df3d5c2fe8f5ca2d308a40d9516586de05dc2bf81b507420a84236866ca2c33d4c79691611ea64594787916922d545b611380e6a2d30aec0a09168a2d73d142bf81771ea6016c7ad915f0f121ee439c81b505420a8c0a08eb722d3427c73f51678f1245540d951659ea6161c8b1cf2d2182458609f8eb6a2bf0dbc2bd846f074145763028644a2b70e148acd08f0f05455e3b2878aa2ab1ee439c51538a8a17da8a8c485090213a28a7c41b1ead44e603b8f0f00f23d142bf80711c62000c0009138a29b08ac0d9514b86da15641c2449982c6449224bc49709ae1262851c07b2145452621c8494a28f18242b6854ea28b00bc0158dd2a28715ec23b83a0a2831ee438042cd80d60252165c2cb06020b3289fc5610d2616b289ec5610d2a16b289dc05d0132002289cc177045206cc89bc0db226b1cd4899c7ed0e1d44c624483aca25f003c005812ea25b002c09846838c121a0c33643a786ee0e9a389c7e10e250a7e03a83aa85370a7c17c829aa11b01ec846512b890e0e9a09bc4d3099a0d343644133826e005c09951298ca2116a893c17d0092067a892c0fb0235448e2b881a6a2431134274511f8c1218aa88ec6090ada18aa15ac2b5055e0c4a88dc34b0589446607d8130a22f110c27442818502046a0c5c175006a083c0c55115822e0a62889c5b10bb519be35186de8cd719ac29f866ea22316440e6510f868e426a3b1c2f50ee61d8a886c2a72217204c3acc7f70eb1442621d8610a20f06040fc8026a1e7016c87951058032153a881c57f073f0dbc1cf510186de019c1d047e98fc21fa287fc265062543f60bf858d0a9d43ee3b886faa1db0eec87650f983c6163403681c88e53022439490f78ffe1bf23a3c7ed0e8d43c63fe8742a1db43b48788088a1eb43943cd50f386de0e7c3c0c0890f0243c63fe86faa1df07dc12250ed86de05dc3988781036a18e41d0480386760d52378c8030de243ae3de8514a1d30cec1ab50e786320d5a3fac8070cf21bce37987f48d530c6c354438386da0e0a1cdc36f073543963fe8780a1c713542738406a1c305d40c550df86421aa286ec7090e55436e1f083f6a1b313c41c48406a1af1a8c28486630d91435631986b2a1a70c942e486aca1a31f0c3e2876ea19f0d2436541e982fa010c2b7828b03d20692373c0090dce1b92866c5b707cd432e35186470d92135c30850c98a2e431e35c90c5901a1eea38bc7f70e2d430e1a786cca18305fc15b81e50395116e1a686c68897112c22d84e8a17f09b418950bd89e2102a85dc265058d42e600e81308d9b1a8c36650b786ea05f40288026a16b10e427450b3879a429a858c1f704351f763fe87dca15f2f1c5e284e8a15b15c40288390a1571ee43be50a98ffe1ca2853c58521491cbe07e83128ddf1bbc39740a982aa02a23d7c7e10f5d0ea61bb83a8a14b0ddc1d550a386ee164c1d550a18b22072a84fc0fb025d427608a810f004d426e0fb824aa13313c423143af86ee0eba84bc3770b260eba84ac17f0b260732849c4ed080d42463bc87098fda1c223cbc80f0f2d1f5e3f687d6a11f1ffc3bb508d8b26072a003c007000215542e583830fae1fb43bc47a7901e1e9a3ccc71d0f791bd637a8798a117415c3de47ab8f8a1eaa844c77d0f721cb2843c32b20ed1eb63bb87ff0f591b1e35186c6a10b186419086aaa1071d4c3fb8806a10307dc123507f86b6202283ec0ab0b7e41da83dc80d100141ce18f9072a0f306040c18312a0ef07dc110507587ca13a2839c6190d5541c682e8356a0df1da438ec8050e3941b682e8354a0d70644197821a8ea320143a8506986f20dec2745067820a184c232506586ee162c831c07907554186132905f83ee0cbc189415d829e057282ed0570ed12ade19d8339156d1f2639387718ffa1cc237cc6f90ee11b8e37187c90a611d064078740a0b703ec01350598872119282bc80510052036407880ca0ab02ac110505385f20b1a828c32f04391c8e1ac86f7901a203c3b3435d89f628921adc6f70e450bb61ae82ed06b5413e0a7831902b941362de830f09d1) (ReplayFast.packedGroup 6 0xe4473f84f1088a1cc42b985870b023c3c7ab81771e360754115813b03663adc39a80710fda38c4387841b01be02646e983fb0a551cc67a281cd076e3cec1de8f5304fa006c0058563076211141c884f108ae39fc0298c27184a16b40e78f2d03ca3c6c787857f02763adc0388e31045245a439887fd0e86095c29583fb07f246ec6e9470b8ffe1f5213ecf45039a0ec413e8f2d0d3e1c2a89dc1b722aa0e8a3efc0450efb079c04a427d9e8a07341d88f2d04fa1c2e7a983bd076a358479d81ef0dcb011404a44818ffa1c2a227c7ed0fbd09f61b781cd07623c6c13e81ef22c6025473f8029008a00fc79d8dd3089e15cc2c385810b063c3c7ab8f5b045612043728eb68eef08342aa83f323291b96076912f1c620a8420d914e890305dc1b7806501ea0a8c0db87330ffe1b9489d91a6889f07341d885ad0aa2157c7aa820d07e61ddc3be87b90fb2172c2d7916e84fb07341d88f1b1ac20edc79d856304fa161c78784571cfe04ec75b9151001e14f46138c25026212040068375089e0e3c1f3852aa2a307548a8427d9e3635848bb81cd07620edc79d85630b5a079478781cf00b645440258dd301e200347878f1b225e0a848ba87310ffa1d0c13e80e6a2a315fc1ba805b184e30941c884f1088a14ac1fd83f91ba63d5410691511c6208a48b49189a1e2095a8a8d1890e621ff43a180a501ce089c12b452ba2a214ac27451898afe05dc8ba81b30542089c0979179803a039a8bbc1cd076e3cec22b8e7f02763ada8b1c04101291fc62f3873b0eca1f923bbc5631e76154401d83868eb7203c3ad82f484fb089c8c491bb04ad07360e6827d00ea38c40378d6100f23adc03d8f0f00a6006c8c88f1b07a216140ea91790e021ee439c91690afa44ac7ad45a38b46153a13ec1cd00a63d14796827d00d601b475b8f0f0eee15fc339869f0d161a547a98f5b1eb211c48af860505461fc23bbc06d1e1e01a47188f1b0452014c0358eb70afe05dc0f7836f22c63d4c23883a10f061e243ff87b90eee1ce40db82a105460b9c7ad858323323cec09e8e7f051a3d648a5803701de374a8b1c06d1e1e01a47188f1b0452014c0358eb70afe05dc0f780ef1ba644e473f9163236a06dc15082e906ce3d7289cc0f5006646e213ec1cd1e8a09f4787857f1ac245dc89c8f1aa387181433a8644a3830cbc14e513980e238c402981d522d21cc43fe86fb227202228dfcf570b5e3d528b4c17703aa45a28bbcd611d6e04fc7a9917704fa3d147878053232602242bf836f0e061c043b287b90f161ce41d0812522e946f6304866684fb358403b8eb704fa46422f2c41b2362456a13ec0731c6201dc75b8f2d03ca161c7a28053003245dc34f813b1cfe09f41b782b91eb617948a1427d86de309c61282e705d2071c13e8285068e0c4c11c8f5722b617963c187ff0eee458c2f2515b8aee106c1cf446b86ee456a0e6c1cd1ac211ac8c1c3770b0a456e1e983aaa2af05fc846514f82ee03bc0768dd31c620264114805f036e430689a80de8ddb195c165446ba3061bb2233c467099e11aa376cf45039a358479691571d6e45c478790c107b60f647a98f3b01de374c01b86eca183455c75b91711e1e07bc04a80451e7600a40f7857f00ce05dc89780ed05423c6c7188229036e1cec86087650aa21e2c2d691030b02453a8abc1ef06de01948ab83db07b23d4c79d813d08e239fc0778dd3006e03b478d8e310132456c787857f04520e848de8784a2b701941b78c27184a05fc2c381cb03920ae415882ad044e3d6c8a187830f0a1ffc3f687770e1e452c06f8f5908360a347ab82eb04720d8c189515780ca07bc1b78095002200a40228041007e3cec73f8dd301ea03b478d8e3123723c3c2c381cb0b5a0ae42a88f5b22b6450a376c57f00ce05dc1b780ed1e3638c404c8229237e04bc09980f308da00241d091570dd946fe2bf817705420aec0db8f5b0e76455c8af51bd8fda1c3c06d51bb841a3d528dcc06702ee0dbc04c822922761b943ff91b78e1a036a8dac36f0e661ffc3bb85e508ae00dc79d51b3873e46c606f91afa2661e128d6c4df09b212428d5c309048946a62a781ff0bd6092a8d3c0ed1c6143c68788730a34b0bec122519987b246628d1c2bb026945ae1ba804b22d51fc63c487f10c89458e22b845922c63cea8b9c48b22e5468614682eaa33f0aec174519d850a09f418951958b5e172a898c58506ee0f4489851858a82150c0135155a2aa1e228bfc3770abe012c1e6916b88060e428b2c40107f613a2860c36f0e661ffc3bb83848a57146c26141cd839a460c29591950a56073c2a885870b5a3cb48608eb722ca3cec2aa91891ea945961ea91908a57460c29551638ab23d628a2c6470a9d0afe02d915e857b0af415f83128a5746247aa85551e760dd4295858522fd14ae7aa85551e76154c7ac8f450a56161c2c18f0f08aa45aa295c05b1eaa155479d85531eb211547a991450e061d943c5915f1eb618242955145811204fc0a08029228a3cb475b8e7f02c20a34892452b8a56149c38187010eca1ee43c58739074245942368471230a3c3a0e6d1630399465e3ff87cb0a611fc63dc87f0a31f05fc0e55163a32a463c8cb9162a33716141e691998ac616b28cbd161231f3d140e78f2d231e4656787919383aa3c6a8c7c05b06de05fc2c390c10396)) (q (ReplayFast.packedGroup 6 0x1fc486d8f369d7308a43ff47f1839a1fc475c8e33234e0ee471747f18fe201143bec06d0ef93ae60e687f1226a46448d38eb90ac607bc02e80ef23a2464c04c87a10afa0ee420a8f111ec615fc114847701be46bc1d1457d8ac61e8402e8f471e1a08a42be8f4f237e0a8c0db87350e6e44cc3d980df027a46d473e858108be16b47a6867322b91e862c1868b0b5915f62b9857d0b5a1a2c7a74711885e1c443d05191839a469c8c851d39e560ecc79451d19e3a0ee478c51cf8b061a048de51cd84d6040a8e5c5270705472675a83b31d6500268998008a38f118c8e2c4df080d46fe23884731e9d46ee3cf87788fe3469c3f851b99b8611c46ea51b5883210547a551a780de0ea28c9cdd1077237528c8cf2b07723cba75cceb907723ad28c5cc21184613a289ac06b226a003c098517ba11e0e028bbd12b1c554556713910322aa1e128bac3ef070545c63869133211e1e148b7c3830a4e0e7a8b5c5f91e9145a63498468a2cf38bc1d98e2ca2b71de48aac79f0859038603091510f0a44cc06e80e1013208a46e551479e520fbc6e6513580d607341d48095039e079c0f78f151e1238ac795857f00be08a420a9134a2871d9c1ab513583661cd489980df013203bc6e650ed82de130a829d05306d1436e29186990985435686a84c30d323d4286ac5231ea1430620a8229013215fc3ff504d8afe08a43fec7fd22053c3e2b483909c6f0d2c16340bd817a009a407d1510afe08a43fe4805882a104c71b47ff81be44d40d947fd8f161cec0d947f78b1a07223f8c7f11e8e0ecc79e47f1877e0ee479c47efa18206da3f6c5af0fe11f9e2c983ac8fc315f487647d180d242923e7c5771e1d1f361ea86e48f8b1a9c82647c380b245a23dcc375228d1ede1b79142850303f414047b58a0243523b9c42521b5063e0ba818e831305d40c4418d82ea06320afc14f02bd056e0a7815a86ff0db41bf438186da0e021c3c36d070d06de0bb81b6836305dc0d843a186de0e820d9c17703650e761b7839c87470dbc1d147258ee61c923b0c7c50ec11d963e287c28e331f1438c47118eca1c42381c7650e051d763dc875c8dd71ee437547898f721e223cac7e70f291e3e3f3878e8e7b1f9c39e47538fee1d4a3afc8050ebd1d2e402874a8f2720143c947a3901e1e8a3aac80f0ea91ba63f086e88f671f843f7479f8fda1e7a383c7ff0e0d10de3fe84368dc31ff437045318fa214c23d8c7cf0a611e963e6853089971edc26547a38f62132a3b0c7b509951d7e3d984ca886f1e8c21b475d8f4a10da17ac76105e91d363af82f48e971d7417a42638e9a098a374c74b04c5002637480088dc31b8400446eb8dd600228a8c57f00ce10541cf514f8b160e9a8a6c06122b544ee0339174857f0ef415f429f86ee0a7a891c17d2245442635291088317155c0c5510380ce440a866c3792199433e35190ce8207054c08146118d4a1842100c18104011b1635186c48d931a8c36446cb8d461b2a0e4c17f0391071e0bf81c687cf0de41f3416982a205a20d3c17d034d06960be81a4834305f40d041a382fa068a2dec6a70b790eb61bb83ac84e3060c138419f82fa067a898c3270d550e461ba83909e8b01dc7a24e318b1e38c2895c07722e144861a690d6a12b01ec84a50ad86ea42b2888c06100ce389a87cc30906060b1a864c439092112661488498a14312043ba42258a52179a10fc21f05f60892846c3cf2149418e03790a4a0c3026406f4f5d8b164292160c2c1025d3d6e2b4916a847f0d2c83041cb83c601b40bf90f90b1a08e411f81ca9eb301b40f183aa8e771d9439d46bd8d7a19aa7abc3e50815072e0e582ad855a0c4a75bc5891d6d3d5602283d705993d4e28490c29e8b05fc16190a09e7705fc15c8591038d0eae0bf83aa9e5b163c89547cb86de1f2a22ec45d22413c6e0bb823303650e161b68384836b05dc0da4f0f82ee456c11991669d6f1af43334d6180ee05fc1619110984f058408d470182fe1c023eac4eb0a491f2e23883a08e1f05dc8a64701856e42321d5c591231509f63dc87010111073613e858506ee07341d8870f07563582387c7d5232609f42c28377039a0ec43e5870f0faa0a8c6138f5a9cff1c0412b87b90e91309603c913088931124274470f84fa16141bb81cd07621c3c7a9813f0f97418c75b470f8faa05dc02c8f0f1eb615f40da87330ffe1f2c13e8c2500f23adc09d8e7f08b2115c7ac8f3b0c0a15641b6870e9e1f07341d8827d0b0a38c475b8c27984e4642718c37700f2123c1d64c2784fa16141bb8c2703991f5613e858506ee07341d887d51e1d374e2788464875701bc1d54c27876244aa612c27d039a1f961d890a68fab01ec1d5452b89fa432213ecf4504fa014c29586730faa3584035806d00d23adc7878e3102ee15fc796869f0d161a547a98f5b1eb211c415186050c8a1fbc3f08737036e08a478d47d58a563d140e683bd22f63d4a295c27d00a63d141b7852b1ac201ac03680691d6e3c3c71881770afe1f542c085831eae3d6c119841b08ee0a8c89d47d59e3614ac6b08f2d039a3d140f783b10b5a157c7aa827d00d238c40368f0f00a645bc114857f08361f543f287650e2203823eac41b0e6316bc2f3470f8a623d742fe85ff237d14ae13e80530016006c7a281cd0762309c61283bd076e3d4c79d856308ae) (ReplayFast.packedGroup 6 0x38660f780949c2707446e7cf9922563fda6e4c47107720e826e1c1e71f3136fe2c385651b77463c0e481a5047e068a5d5c57103491ff618182208f9715c40d1477b80de460a38ccf5d208d1c4e03790a68a5f115c80d4453807a0e12207c1f5067e1d2c3ab82a688131024268840e889315fc033822b08261ff20e5c03b070104a612087f681e7114c22440e180ca1f2a004c52f01c200241d881cd1b9238bc38c8e1900ca024c3bd8e3308e236fc7ac8e3b0f6e1e1c38980f3100a03bc6dd914707b238b2079cbab175201b42c681cb231e0a8409e8e1300820a140b1811b01e604a26dfc52f1c551dee1ed80088e3314bc8bb80e08e2318148a586450f661dea297c0e103ce01b407785870392089c00483d907a60f6c1d881cd1c4e10540308dcf1c7a1c643888dd501320fbc01b852e8e2301b40f385870392089c07784150e32018438891b91b862e0c5c2839d0f061e14847913301be04f40018dbf2296375c6e68695051a072c1b182ea8e23018420a8099006e037c388913308e21e141ce471980c21c6478691af073938f66e78e2700c2073420a80e103ce01b407785870392089c00483d907b60ec475984151d6a018471e87830f0a423c899879f01be000c04c914b2372375c6e68695167212ac2184dcf9c4e01840e6841501c2079c03680ef0b0e0724113800907b20f6c1d8912b1e8a373c6ea8f63013215ec8d94dcf882a373c6e68061082a39f26e7c0611b9e3d0c04c91b122bd3ace7b08eb31ba93ad60308f411b9e3ace8a680992361389e070806d01de00241ec83d30762073479c8dd107de389c7598eba9c4f0f641e98f3901de37440e683ef0762389c759cf19212245aa713c1e700da03bc6e881cd07de02642c381c9044e3d2c7138eb500ba4722713c1e701de374401b83ef1e8a3d3c2ba8f19085a1e743cd908f0fba389c1c147199e7a11c47594215842a16d438c47f181321fc28aac34506d1451e01b83ef21a944d628a875f0f794356216879d0f36423c872916e8fe30fbc3f84e278a52389a850c061229a08b48d8506184ca0a52797c26d22113c367598dcf00ba4182785c1ff0a9d3aee84b91b49c7b01848a6839d08e23aea713c22d0bcd3726070806d212d1c6604f820081c3038471381cd00120f4c71783b107b238b438c88050bfa38f238cd1030f0a1e7c21683ef01de36ea070c1cd01c23c3400483b101de0f646e48061082a3c2c01b871881c33c340e68009076210540704f0d80123cbc1e98f0ca123155404c8037041a3d3605c909107053cbe0e680091e5e0f4c8da85fd1ea13cbe0e6800907a60f6479c8f1907623ab40778dd09d5b08a402f8e7d81320fbc8e44e398a1a05c271ac34d06252c2e0359118901f162c1d7473f851a118238cc09907de1c643ba83808e33120406e46bd89d6118a0f1c05f101d048634386bc8013073489a8009024201b43f387191c3238bc03281e3012a00a4022803f008238b46dd83ef0b0e1cfc89f8e2b1c723d642ac8e3b070e45643db41e383c638aa38cc12100da1f9c0049135039a079c2c38095039200a4022803f0082089c3888719082a39f409e90d51e8d1c660e691350012048403687e703ce02540148045007e161c0e482270e22010452d87190e7e38d434f85ad0986157c0b7821f152e09545854e3580ba089c0e68f291b9a451c04c87f181be42841c0473f8b0e079c39f913d08cd1cfe73d813d1e5d1c6602e8f171b961fc404c83ef227e037c791870d0ab2423c1c347119d6a3acc6e1841500c202641f7852fa2e2037a0edc111020504860049135039a469c0908e191c4e38bc714852f100a160438880ef1b76076c715913d1c721c64719869f098646642fc851f1c6a087c207820d15291c662bf806308e20e843c287870f3e1ecc38c8b2b095610ca38cc6730d1638ec151915c8afb0da417c82c48a5f04848d38e2f001207340778dbb22aa076e1f483ef23a238b2090c009226a01fc0e691930afa0dbc20a80611e9a3ab452d80ef1b9202640ed873f0e32037438691330f0a0e7c1ce852f08e20484373803302953d362be81cd082a0024070c0ef01c115f60e691350012464c8d38eb51e1a3c6402e822923a646d42c090d501de374404c8f2b227a3d342be8f39006e452c3ba80db8902036a8e9d1a71e1a3c6411491351d6a01740e6800901de374404c91d52393037c240879b0859464e0e781ef232610547848061209a3c528c9c1ef234e3caa8c8c12513dd459e09283a09e7f026475c47f19e3a04f473c47df845206ca004c1cd00121fc4713806d0fce1f7c8b347f1a26a002470c87f1039a018c8d38e2f22ce15fc2b191d107d2464c8c8869f0f42130c8cc8e3b0a1a160423b8805074643d4217471183de38aa004c7f1226a0734004806d0fce079c2c380950392011401f82272392017486d91d30d3e130c2d6850d0abe3d441d984151b9e3cfc04c83f10e2100263f89135039a469c8c990db01de3af402e90d507661054004869f098605bc17582e90542475c6e78f1701323c2c3f7c57f04521fba8ebc26508aa158c22b87a1053a0bdc16740099e1207343f891a7226a436c0778ebd21aa474c0e6841506de436c22b8f2702ee01741148dcd1cf6026407a80330012037a388c71101bd47561f483ef1e72474602291bf8ac60e428c9c1ef2323))) (q (q (ReplayFast.packedGroup 6 0x16cc1f3424d8c9e14243644249849a0c0c1245245a3ee434a921c6d5247717c491d5241837248fe87c8246a47b15940d344cb8df2132a91dc34f0d9548e62ee81a9068e091a91bc591038d48d671887e7058d48ce28490cea3f704148fd52318fea44c2917c56b034148b632886c8a45706e412351df89fa477a914c6cf0be244a2913c2ef04f148960e0911aa4471bac29852218baa487e2e7854ea4071404901521d867a1ada90dc0c7017e009a90cc19103e1485e26c840aa0db41b4355521586aa4174356521388ca484626f840aa41f0a9c88586b6a1070c8484186aaa41b16340e3520b8be20d3c123920980e6092a903c1c101ca0912902c6f90ff5480e31986b6a4030c9c2df86aca3ff064414b51fd8872124a8fdc613053147e60398026a3ef20243b28510a3eb175c0678220a3e7163c1d351f18bc61ae28f7c10b02b9420e8418278a3db0a748f5c309043947a628191e0a3cf1bcc40951e58ec22052223c44709d1478e32186b6a3c30d048efc6350d6d47762c381c6a3b71bcc40351d9a3a6050a3d5c7ab1029475e2b781a0a3ab0f9c27451d38e3a1c528dcc46508c2013c78751b5809a067a8bcc1b9048945ae2b281a09d8b01e41d440639d8a018c03380651a91018e7628d6b00c63542762c05700b2016c76250cd8aba3c32860c56520b7010c0d1504b87a6469a823c07120b541162bf81b2a07b1ca4786502f81fa09c280dc07122f204e27fbc0710261103e18e825f081d3f4e28386c89f3301d47ae427d84fa1ce2094c07302513d9601683c307093d2e02481a29e7f45648814f3d809a474a77ec55d08a53aae0e4823f231d384e03b82b7231d373e026856f05260692246c48d075d36de05090cc812f025c2fe904a9a2f1d1c12b47198b720802297c02b09070154044447f83ba1c021ebc48308fe13a204bc3d71b6e14bc8178f3d208e14bc8178fd31c26025c7cc84492079025e6e7901b208e14bc817857707ae36dc04b8e131a2e34540398e111eca00bc38c4e1180a236fa6e7d0470a5e40bc2bb83d71b6e384c0188719a1e6104c81e452f87ae36dc297805700b2373c77e452fa182025c81e807507ae36dc2978719006242cc80d452f87ae36dc1e283c10a5e411238ccfd3208e025c81e80751c260f5c6db80890dfa1bec84787710e1e3e6475587191c213aae755804d009e3d948ba901a9d57345c68a90a7079a406c8ba8f651b7f07846df4e6f8ac63d02387c5790e1d1c6607580979fa6384c82383d71b6e39bc02a822d1fee4754755877121ca12048da8f990b0e079479f80df012e026470891b9205e01ec8ab81c90562092c0fb871902c2011c06b83e9207a45ac044842d0f3e1bfa38cce6f1fee0f5c6db90471fa63aac3b891b51f3244ac38c4f3f883240f2755cff723aa0f5c6db80551c261bec04483d71b6e3cfc8178f4b1d56475c80d8457208a0f1481e51d787ae36dc1e0903ca3ab0f5c6db8029005e00b47b28eab23a707ac2b291c9851206928dccf3f229946d62bc87c2a36301e485351af87d2464e2ae8382a2eb15748ba4f4f8aee00ac7a7518387c616f28bbc265059145c61c2916f8efe1c0c044516b87ae36dc1d883c107760f1480d902f208a466c03d84b5075145762c283cd227943067a58eaaa12315e402c8233209302247b1d0fb03653d662bb8f4f882643ca709ce1307ae36dc7e981d503ae3e647fb8f652256013438cc7191df93d362c2869f07a216b27a5c3d71b6e04ec0a08efd184a41127a1c0771b7d3d061e683909c270f5c6db8e131eca075c7e94f3f87ae36dc79ec3bb2079384e1eb8db71fee384c7cc81d51fa5384e0e783d71b6e159489581a51dfa0a2438cc13b1d550f5e0778f3d207a384438c83d71c263cfc1ed80949e7f0f5c7088fd3008a010c80d8f65043e082479f4e139fa6014c037806d00d240bc7cc90c11cdd0f5e7e98e110e323fdc709804507ae0254029806f00da01a48178f991cde10540e880991eca1fbc2b2869f054216b4174858106ce1802709cfd31c22384c77e901b06da00dc1f78f4101da39bc04c805d1e8601bc036902f1f320ecc756c4151d593d0e7098efd1c223f4c8b180951d56010c07a8f6502ea0824370870501713d061ed87189c271c641ed8e110e323cf47aa901b1fa60b340218f65043e384c104903d1e7f0fbc2048a3a9e7b07bc7fb4f3980be3cfa786c0350412438275dc3db008607b41664eb58ade0692759c26506960b2273ec4cd092938f602180949c770cbc83b47198ef61c62713c0cf0811370e03680948e3340bc8228719077240f238ccdc3207a1c647b281ed008615940d28e3b1c4e40bc0be80ef082a01841978fd31c22088404c830903f6428482385810b5a451c80d83750a9e189c8844e3b8e323d94717c04303da38b62b281a29c4f40f48178093011a1c647b280431a2e34546df85651f3206947fb83d920360ec438c8f6503d20a248248eab0ab200ec1c2877521ca45446e1c0ed1cdd1c66076903d1fa638b477e8e131cde389c03583d91b86105420c8719205d370e1ec806b208a3f4c853902f0772078c6e18a5a9c5b03bc71381851fa6384410f82091c5a40f4717806f008a38647fb4e2f823a4114817849708e20ee454c4e2d87b2389e80d803d0aba41147e980ed01de39bc81e8e11077e08241f780991e99) (ReplayFast.packedGroup 6 0xc3c18287db048e092c26a84dd09ce138c3e2926b0022004c17e8221061629f49478b45041a4a0c5ac85870ac644ac1d5854f16962dd4308913d22ba0f545b0849316ca11dc2098aa2a5074a3c5a2830f24d60c143ed824b14fa00a49418b5ca51f0c3c18287db21e303b41254a7d81da2dc2003c30f0fb6089c93582fd0442001c0148a7d21e22d140228043172249a45c18555251d43c610682570e8a1c2c8548777031643c40288045169943c65ae8043183929f627384d517422dc41068045081a29f46654007861e0c143ed8247044e49ac014800724d243c42ab928fa1c22e0668b872a800f0c3c18287db048e092c93582fd0442139c0a984d502aa42dc206804d02aa054c85b82270052001c5c0928f252a083412b87450e161ddc5ec813b17f2325c15b912ea52b2e441db9294a51f05540a990b701121bf437f908f0e8e095c106928b97221554939838297032e84665820d07e628ec0ee8caa800f05540a990b72516015c02d815502a642dc9478007025e2e0415b8c9a9703015c003847f252d001e2d78b81000e2fe294bc5af171a325c003c20d07e6001a947c05700b6338c602847f19554a2e02d83b1252a4a3c9458ce2a52b0ec49458b94a51f083412b87450e161ddc65d928b8b260a7a878d269170630bc12b87450e161ddc60e8aa1809e2f2c54ec153027630645f682b7025d1f6e17e830f04422a84934928b0fb62a745a69285251e43c4608528f95421f6c54e928505fa0c3c110928b24d24a3c949c1e518314a460278bcaa51f055451a822d01ce2ea254ec7db15422a74942c1cf250e49d254eca9d05fa0c3c1108aa1251616bc934855703161cac3eb85cb07e21d1c944815501ce2efa54ec7db05fa0c3c110926b15424a2c934802917062d142ab81d721c21c9c3b88a9d250a2e1c02c870ea50b07945c6527b96fa04ec5c04a9d85fa0c3c110815524f628d23edc2fd061e08849358aa1251649a43ed8b83153a073c0e89284953b155c02285af00524a3c87047db89aa139c9358045081a0bf4187822115424a2c2d792690fb62a742ab818b251f1cac3eb92730b954a261168256953b011460e8a7d87e6023c51d47db808a073c3ed8c1d07e629f41158a9d18211f6e0e7804503a21f6c1f992888fb707442ab81cf008216bc014815112ca172c3ed86ef153a063c0858bcca51749a4945528d87e628ea945cba109ce13542058cf907e226ea93ec0e7215d2a8693582fd061e0884273815302a213540aa90b7008601342068aa119962e845b88be507e608344b2927d032e49fe0858a84a4fb28ec0ea928718b52a8626a84e702aa054c85b840d24d6010c17e830f044216bc93f8aa1168a49f4942d287170d49f60ea927c95430554106928507e629f454e80e724dd2a7653e84dd060a07242c886cd1542178c54e5285841a2d749429289988e4a1e2c381c8a50b08ac0ea8a34a4ff010c0aa8153216e00a40e7927f041a4a0c5ae9285188e43c6115857900b2095c87881b2a50b05540a990b703ba325a941c3f30fb315543bb87d9250342ac1c3527f839e16bc0218b4524fa07845c3527d82aa08ac2bc805903661cd422785e701ce2dec20c8b98a4f708b40738b7aa4d349ec9348b9ca4f708241068c2aa4df49bc116822918b549be27384dd09aa138c5d6822b215d49b60aa80e6a4d70bf4187822109ce13549358c81171249b42058c15041e49e41f88c78a4db2e2464082fd061e0884273815309aa05540be90b724de009c2068c71039e0ddc1f98555006e31d493d89130706024c3bf8b550e0649b293dc3b703da2d52937c15302aa49ea935d26f05fa0c3c11084e702a613540aa926b041608345c1817d216e009c2068b9106ee14e45ca81a324e62e641d985a9122541260aa80e7044e412293dc1a302fa14e4013526b85fa0c3c110926f24d61354273840d24e649e60a98155117622f40135273a4e60fc41f68b90a4e72e641f98cbea4d70bf4187822124d6054c0aa8375216e009c93992770b52224293bc3d924eb49d40e881d716a149d660881d5169949ce0aa815306ea009c29d84e709aa49d2937c2fd061e088493584e702a613540aa8b9d18ae49cc013817d0a7630ac10481d1112249bc66385a924eb102c1c8526f85fa0c3c110817d18562e7410484e709aa0df4206926f117549ce17e830f044249ac62b8b9d02aa0dd41bb8cc719be00dc2bf806724ea30ac104855d03a243849398726a4eb315c1bb8cdf00ce15fc1ba8cc7006e14e40aa81a3039e07b45b683b701121bec939c7710fbe49c60d9916d178549ae273815309aa05540bf802706ea14e4206926b173a49c461581a303ba329a938c375198e082445e926f87de33d2936c05b011149ae26a84e706ea103493584d509ce0dd4206820b117a49b45c883ed173149b61ba926ca4d714e41ba926b041a22f4936c3f307e232fa935cb83034607745c648ad82a6055445688ab004d49a61058b82a4cf0a2c0d05265816a057a931c5ef214949862e685d30a9d497e1bd83770925497683886aca4b706040bf8244a4b313f40a7875ea4af10e42598462a4ab07f4125525386ea0de4202525189fa477c8628514963f13e427e8b1ea49f0f743d4c585075d1bd637a87a8a3bf0d048ef40d381a605a2926c4fd1411492e1d983c11b0549260dc8248a48f)) (q (ReplayFast.packedGroup 6 0x72a94ad28f02aa054c1bb817d004e0134949cbcd027605045f78c2518a54a3e015928f189e311c60890cd22eb42248ba528f8056016404486fd0df642a43b8870f185e4334665528d989e311c60883ef04122a52945cb8718b6312c8ae8baca4db091c9365283805600c45c8528183ae306286ed0dd017149fe0f28b58a4e30b5414c526b805e00ac5c1526983ae43323c0c05b0f020afa92bcf9901e133f667e91a982762fe28c2c5450bb5457604c841b214140f602791249ebb016c1d04e138b6243f2688c15302a21354271873f023533f60a98489026132260cc821a97a3148c1b38170950b054c0aa91849307091c07349118abe13542718469227e1f6e29e85da8fa702248bd86fc8fa3001c349c5ff192507761ea869f0b59065e2c385ac800f49ac003819718e20774028804f1712320460a820f17a20bf4187822109ce1354185840b18f20fc422a8c89053a09d454241dd808a2d5402781dd17a1065e0038b89190249ac17e830f0442139c26a837d0aaa0fcc2068693041e3054021804d16aa2f440cb81dd828231f20cbc04d00862d541be802909aa138c0cb87d107061dd43b881dd034215bc23441dd809a2f440218b5502a6073c09d8bf118da44bc09881dd0542122461f913b18e91f461d883b70fa1065e0218b55009a0bf41858197033a1f6c1db8c750b0a3d343e982988fb7065c0268bd100862d541b6802902a20e0c3ba87db122229644c18081015a45723edc04d17a2010c5aa815302a204ec5f88c6d225e04c416884b702e11f4e1d883c3227e31f2349c4d509ce0df420680071712320417e830f04421a4a3e8d0a718e91a4e1f989ba88ff063c940872c800f49ac17e830f0442139c26a8007173a1f6c2068cc708fe2db402192690d26024466f8cf507de0ecc54a4693800e49ac23f8b6d0d2602447ae4693800e49ac23f8b6d008630ac3ed8cc7173a1a4c0148cfc8d270c3c18281cf03a2315c2c381c907a61f44125447f800e0bf4187822124d61f6c6638b9d00520044009903d18560134663903d185611fc34983b1076e429c66f447f8aca139c1878305039e075462b8ca70b0e072423f854f0b7a04a48d44693998e40f4615856517c6495c37e86fb211e1dc48a58d111c261a4c66f87d318ae07849338ca68fa705542bf87c324e11a4e2b285850fa61a4c1e885ad24e707ac6534e1380b6016402b8cdf18ae300c2c281e11c26329a92bc141027602246818c0300b6309466f503d83ae43343969141207a337c02d83b7011140f60eb8cfda19a1cb485587e522ea33d23edc02900a20114027926918562db45f181d70fb6050468180290276300c6128cdf00b602241dd8cf48fb7075c37e90a921c2156c68884550282340a003d26b0fb6001c27184d50a5f01140208462800f001c29789649797026405c47db85fa0c3c110926b000e14bc3ed89658bfa2dda3edc7db09ce1354022840d179601140208bd9041a49cc4b24bcb89aa139c022840d0082010c10683f312ca2f2c5ef808f012228ec54a81d107662f345ed858d24c607224b2c091008a010453e8581227e05444b2804100860bf418581ef052a49fa3edcb45008a01042c08a7d0fa60f6c89f81ef17191f4e26a84e308c514be003852f0fa62e542c5926b02a613540aa87db216e01348529257075d1f6e297807f24d600a49348b830aae075c3ed8cfc8fa714bc003926b207a16043e9928307762e62941c02900b6022437e908f21524a0c5c1855719f94a0e014815302aa42dc94547d3a4d6004400982fd061e088418281cf03aa075c5c38b830fa607242b28545235140f60148b990776258a67ed26921c22e0a4b1c05b02aa039c1208b8703aa15fc82447db8e561d1c12b822724da03c23ecc38b152914be106800724d600a417e830f0442139c0a884d506161f640c281750aae075c78687270fb6102c297836f00b640f41db83bb197e33f4027829d17be09d44b18a85015e457608386e08a5f01fc014852f076203c47cc85fd19d914be0eb85571e1a1cb48a0872b0e12083481e852f000a02e41f89273177e335c1e68f988fb7075c2ab8f0d0e561c2410680290fb602e4002903d076201fc0788f990bfa33fc1dd8cec917322e466b83c519b522e61dd83bd19e11f6e939804f07e211545ef814119e11f66003820d24d60bf4187822109ce054c26a81550fb222e485b804d032e07ac20687db02a225945428aa182162f5253ec4d509c611a23edc3f3192d1f663ec80070fb622e62fe8c3a8fb749ac17e830f0442139c0a984d509c6055485b804d0aca10343ed926708d11f6e1068c43192e075494647d98fb2078494947d9800e04a4301c07f01e111fe18584e307564a0a003d26b0022004c17e830f0442139c26e830509aa0c2c27187c50fb6091c00381cf14fa075c3e9847f185e180c65547d38616138c5c18b8d0c0715942c383ab251d11fe26a84e724d6137427187c5061e0c143ed8247000e073c53e81d715421034014801100260bf4110860324e6137427187d9183a325c65d856508fe0eac84b8f4d0929180e2bb836f041a16bc2c3915d1832325c2b285550eee0fcc2a787d31172180c371515d8b0e0c2c271912b075645742b2928f8a9e4a0e9338610a2bb13741c984e3093630745f68c3507e611dc54f4aa180a22a8253ec007039e) (q (ReplayFast.packedGroup 6 0x17ec67f4225861e0c140768244800b001400385ff19fd072e5ef813b17fd02ee0ea857f21e5001611288c301761f440e58007117e108c002874907de2e54488895c8e9332ec20985f91995001605d8225118622fc21187d10396001c273830f02a6137418284d509c605541ba90b70bf225744b1918b19c6075c10487d908321d143a48bbb0e0e42a48a080e703120224123800502fe02dc013810b009e2f6a4b1c4e709ba1354271815500b6104c20a8c2f215e075c10480e70112089c73f495d92ba2e52461c15302aa49ac85b9282917f08940e588bf172a0eec3e888c30aee2e844b180f0918743cc0ea81d7170e2e0c5c68f3d225649ea45fc22501761f440e5800707de22fc65d83bb0bf2332c7a781d503ae311c60e8c971e7a44ac7ae48bf844a1f440e58007061e054c17e8155216e086c2fc815502a642dc27384dd09aa138c4c1918b19c6075c10487d9117e1d1445c90a91e1a115446149838bfe05540a990b7077622fc1048c3a917f05540a98375117e2a5c1c58026844b1f9400340bb800e1f440e5815302aa02ec5a28983169a42dc5ae85f904492a761d98037085a451c3ce80050e0e02e2112cb61076600dc0aa8b71082615dc8ae926916921e743cd80e7211e1f7411382250705260e3e880bb168a072c5b08007061e0bf426e84e3030a082410d8983039e49d45ac912b07562d2c24d8b7508ee17e4551841316e1260e05d82fd061e061410d8b450fa208240e58b61060a05543db8b71082628f493f898301e11ede2fc80068177001c3e881cb09ce054c26e84d509c605543db83bb078222e45ca8cbb08ae42dc5ed918b03ae082405d87d9149f17e467147d982aa4a2412b916d177502ee01587450e0e42a405d810b03111ede3e880070396054c0aa87b7172a016c3ec81d7170642dc9418b910bf243544aec41317411f6602d87d102a605543ec8b83216e4a0c5c880890dfa1bfc847879f070649a42938ba121e6244620a896316f51f6602d8007005e022437f879f24d2495a3dbc7d10396001c01587b703ae1c043ec8cbb0bf23d3c66547d992221edc17e830f030a086c4ae87d924f125761ba82fd061e061410d84e702a605541c7802721b222da461c55b19cd1ede48887d10396001c273830f02a60bf426e84d509c605543db821b231625740e79275250205fc89583ab17da126c61a847711862a7c54e80272522438a4aecf4f21f51ede48887d10396139c0a984d502aa42dc20387b712ba28ee0f58c9a92bb05540a9817d02a22b1451d895d113e009c026819917b6042c5274ac583aa45d462547b789ce13540aa8153216e101c488802b0fa2016c3db87830f16423c3838703179602240e781d5142e104c1c08ccb158a2eda3dbc9110fa21edc0034ac58252311a3dbc05b02aa054c85b802b17f634743db8ac522f6440c1cf91cb188d45ee20984150bf2139c18784dd060a13542718155048e49f2562cf3d00b605540a990b7225617e47ae914708262b127aed1a917b11ede79e8bfb00b605540a990b70efe1c0c04481d51eba44ac1d5917b17f21edc6674f5d82a62f3409d814117de314c8b9813118c211b42bd8f5ca2f7016c89590d5082617e4562d2971589347602d815502a642dc0158c971a3a0754621917b0f3a499c3bc870917962ecc0948cab24d3104c216526782aa054c85b8381192d45ee847870707062f2c2938bb3073e04a42098caa9a3b05540a990b70fa6325a5fdc05b039e07840f58c4322a215fc8248bb2922300ac3e880070396157c101820912221bf437d86ff211e43943cf917b0bf234740e781eb17f6326a68ec15502a642dc68e842d0826326c65d92672296339a68ecccb1956452c9338d1ca2f7139c26e84d509c6462c60c805b22f6079489583ab17da1edc61a517b80b649d460891510afe41245d44bfb9e9e00ac0a98155216e17e48bd8cca9223072c488805b00b2015c6258bfb2256326a488c7d1041200ac0e5808903aa24446258c2122eb326c8958f3d21672fec09d8bda92231f440e78209000e054c0aa90b3085a1e6c872839f0aee244485b90fb8bf230ba859c7d103aa073c104815302aa104c20a8911216e3044617928504822ea2488c7d10412072c00384e709aa101c2fc8911158b30bc6558f3d17c92446101813b028224441ee8153096617e40988c04922304142fc89111a0d1c061e0917524d1072e003855f0396137427190b3158a07943808f4d0756125492783a897372e6c66183c119e12e6e1e183c5197d2b1600385ff196d29ee0a881708fcb17fc5bb41cb8fca001c2fc8b9b03962d445a287d1061e054c17e830502aa091c5b8822b158a42dc1e6821b169a082453d4ac596ca2d1427384d5080e2d741f78a450b522b125cdc1cb000e157c3e8815309aa138c0aa81cf24ea2d6485b8f3d1e9a118a0e5c0070abe1f440e581cf03aa49d46218f3d1e9a2f340a08c5283971f4400381cb170e01645cd90fb2506022437d87710e1e495e2fc8ba0a1f72e6c0e58b8700b21f440a98155216e0f3492b926b1742022487d870e9737072c5cc83c1078a2e445cd8457184a49ea0e5c7e503954a5e09d8c04a52b313c1e08c46a51f33e41e08cca83971f4400390b30bf200ac1bb815302aa4a3c0be8027009a4a5402c80890dfa1bec84787710e1e33e46658be507de) (ReplayFast.packedGroup 6 0x139c20281271786001c5ce8a7f16da0f0402a88bf22e12e460a88bd094ff0c3c17e815102aa00fc10e80d6917f073c0d98c2b03a6315c5d08ca68e53157401e83cb8e5243820d9c007173a054c0aa817d009206cc62b8a7f079642dc0138cc706ee337c033857f190222fc0748b6d0062075482448bf800e2e740aa804902a60f2c640817d004e0ddc66f81b318ae0c3c1828bc3048a22fa1e5c3cb18062e4464043cb8796337c53f81b318ae04740938bc3170632025c8c3cb19be29fc0d98c5700e201ac5e18b6d03aa078a5c1c30f060a036420a822900fa09140468ac68797014c53f81b318ae001c5ce804909ce054426a815500de01d45b68bc30796331c202803101ae080c640822903aa39fc04443cb80f2300c03a8bc300de2db453f81b318ae0c3c18292731902091411481d514860f2c09f8d0294ff29fc5b6860387820f145c18cc71a06300c22b860294ff29fc1d88007173a01240378cdf0766331c0f68e2d019e474253fc007173a01240be815302aa42dc0138377198e0ecc66f41b3836601b403b8c0316da329c79e860382762f8a0d9c12703c205540a9817d000e2e74024802706ee337c5e18415194e0eac04b912b06ee337c26e84e30936300c23b8930824f001c0758b9c800f02ac3018bc317222e6453f8b6d000e07546404007836629fc5b68603178602ac003802b00b2022437d90e50ee21bf40bb84e709aa02ac205815100ea01c466f8c03194e0dbc2bf913b074207ac09389a5128602bc37341b38c062f0c05581b31733315c0398004836730ac5e58cc7172229fc5b681d303652e4653f8b6d01562e620d9ca7f16da01642b1802b0c062f0c27384d50156102c04486fb0ee243940d98b91072106ce1e683d519be340c2bf913b1b920e840d982a1180611b4113901a979729fc5b6802b0e0232025a6c1d3011129fe3018bc301562d32301c0ab0c062db453f841519be01bc0034a7f9796315c06c84e709aa02ac205830f05fa0544182822119020914114896f159a02d453f4bcd87de0ecc0468b229797180c5b680ab00da001a301c0d90156180a5d0d12b0b0e1374271807b075642941d783d109292e6627384d508160eec1e08cdf198e158c7a08b918016001a5c1c3bb078a337c6128d028fff08cc2bc84190ffd2d36034800692cb46ec1c1495d80e6039a461c965000a01a4456807100e601d4182830b11860ec44ae88b8918725942fc800500e601a44568071118617fc5a64b7b98f233e43878c4e969b054426e84d502e22d1625e8524958b0c9c3564a9f8bfe2a5a54eca9d03aa313c2098c4a953b31e42098c74952f324c0ea8c66918713741878305048e0c2c2af85ff0f421b2c16789a311862a544e685e314192a5664281d518b529ee4c18a4588321054671498389ce137426a84e3177e42bc2098bba92cb00144b2806d01e1259607884dd09aa259453d85ff0a492596002806b060a0c2c046895d8abe1a7c3d082cf05d1248620a8a4691872b2c5878253187e06ac57f48ad800a002c5aa88ad169201cc17e830f0fca08840298b6d168a08344b28b5116aa0c3c1828b71048e08ac46181cf11b524462fc8b7091b708ac8c4870e91af0a8c55d48c39c5a49d451a48ad81b203c23e8c64f09211ede09e8bcc844b00f42ae90cd21120e0a002c7b7000a0894187830503ce161c87881c88e93104c1f78a9c844b22b43e8800712ba1f444908305061e091446182fd1222086c0028151044a150c4558829041202d461088d7211a438a112c2250fa20c1418782451186244400284e702a613540aa8a85080e260c3a483b1004e139c26e84d509c6236c8538a44950b054c0aa8375008a009a4c1c2250fa22484182830f048a230c17e891104360014273815309ba13542718155080e1d240138983150a0f4c522ca4518952a1627384dd09aa138c853928d148b07448c549838122023c5214921860a0c3c12288c31222089400287d1172a2e1c5bd8b8303a208a41bb815302aa236c5428027214a024c44948db89ce135402284070122023c5238a4308462912461c911044a00143e8830f02a60c140aa88c3115a09144908b8716f62e0c0e884150452291c46d808f004d2486182830f115a091427388c305fa244410d8225000a1f4400384d5152e2a7c203898307de2484562820901222a52562cc1122222ea42bf8415013208a48d9492182a605540139279158a248254fc305061e091454b815302aa0114013895d153d2b16104841517512a7e469809324ee224a54bc15302aa0ecc4c18045004e17e493788ab11b608244024983983a2edc6238209082a08a453f4963861e0c1493648c3915a0c3c00384e709aa0dd420382250fa20c144614911844a00143e8800709ce0c3c0a9830509aa05540be90b70086101c0138749115a230e12288c3122225762fc926e9223236446e83ef082a2eda461cb8716f622fe20a822911b922b607680048e930ddc00287d1172a32ec1f780ed06ee312c1878305048a2eec11488d8844b00140a98155044a335c1bb874902fa010c0134749989e2e6400287d1061e0bf4182821b039a08240e880ed048a2efc1148a35011e22b2112cc4f000a1f440a984d509c60554112874903a2073464f90b70fb33cf40f484688e932e643e880070afe019c0aa80e7177e026475c841b19f2))))) (q (q (q (ReplayFast.packedGroup 6 0x22fc34981b102a2055402980750bf209f43db821903d6035c1f48c9700621f4a13ec7390e6a32fc5bd803104f91ce60a88155185e332c01787290112080c37e80d7211e46ba39ac15102aa29fc10180d707d22a5438787350e721e7c8a0842d011210640188bb6952b3044623802f22de464a53fc8db18221ca46234a4f80fe00142f281b10d26149c0028053000e01fc5ca802b01121bec3b880f100e6312c4c1c70f149d149e293802b005a260c9358b7d1e7a2e324c1c0071186149c017803100061a4c4c181cd01d62a5c20a90a121f5260e00388c30a4e00c434981b102a2055410c8b9901ae100c54e8c4703c603ac5db452797422a5402d83930d26230c0d8800717122e6407580890df6439453f8527130629ec8a68cf88a4f016c0d880890dfa423c003815102aa43cc29385770406035c1f484032326332a5ccc1e10f6d2e260758b89072643cc4c18a7b1732313a5cec01b22092e262bb857f18b52a5602d81b101121bec3b8800500fe001c2fc80f100e601c45bd8f5921ca1dc402d8c5b180a15fc54a4a9f837609124b6c3e9153d230e46186938d26001a461c00b005206c4187830512da2e742c38ba117122efc12581c903ca326c6558bb30aee230a293c6fd0df642a4872839f0a4e15dc8708c2e977f002c5d4c0eb00092e862fc8006973b2e744b68007036217e400580050096311c62583b70052316c4b1857711862eb25cec96d000e06c45c485f9035200a4005896317322eec5df844917892e6602c81a901121bec3b890e50e1e2dec8a88ce29713002c002804b17072e0c1db83c119ad2e0e65d83bb197d25b6005800512da458402c8047009600a4005800703622e6c5c18b8901121bec3b8870f0bf22f925c4c04b1736016401481b1000e022437e86fb211e1dc43878b891eca17e46834b898092001c2ae90fa97072e0c5ec496d97122e645ce896d0757138c005800709ba0eaa5cec00b000a2e240038047173213742718bd50757079489585f90756125484b4b99801645825c4c00b000a011c9494b8783ca3d325c1c14119fa330a5b6c17d0092009a567c05501d62eea54fc20301ad2a762018cbe952f05440aa8bb71752100c10c80d6952b459c89d4a7f9752453461748c3883643ca2f2c07501e113566278229177d06c600381cf14fe1edc00281b1115a1354567807301e1135626a85830bca073c2af8a7f0f6e001400581a500a606c445684dd060a138c2fc868b0f4217fc1d58a9511860ec436582d10cd60e942498a9d03ba2a5c0ea8b8918ea31e48a38c70952f2e1c6278c4b228e311a26ac4d50bcb06c40e78a7f0f6e22b4002807700f201c42fc8087152a00140298a9703aa2e245d782330132179463a4a97a51630fa26ac1cf14fe1edc0d888ad153e161c56784d517222a5a26aca9f0b0e29fc0e7855f0f6e001400581a5036222b4567828b1e7a138c26a8464959f310c0ea8c6c953f29fc0e787b7000a002c716855f034a006c0d888ad060a0c2c56782c9153e0c3c1828073038e17e41254acf82fa157c18584e30516184490f47b780921eda53fc1b10fca29fc2ff8c3a94ff075c34943ab861e0c1479d9209075529f693a8c3f182a074c5aa4a458806035a4b6c14119451ede2b58219034506c60d8806b0ad106c64b687b70362073c52283db08ae458c034806f01de06cc64f8bb31886326c64b83b31705291602081b1039e291404a806900de328c64f8c6d1766310c64d83b917052916046856892db157c0d881cf05fa137418584e304b225b41ed809500d201b403780ef148a115414c81a514fa12d424d8583233129f60048c6d03a2310a522c1b317aa2ecc6218c9b171a44e45fa496d83622fd45ea813d19451ede0368568870b03a400241e98466106c4e841b1839e135427181b10ad201b40358bef17e207445f690c11e7a07a41c2846889cf0f4c1ed8490836306c412cc00b007e00120d8c259023a073c26e83050616138c273856900d201b4037855f0f6e06c41ed869f0f420b3c24d90ed05d106c608e84dd09c6124c68881b103a200223dbc5f90abe01bc03680690c0602343d0456981de0012273c259039e139c1ec809489cf15a408e81cf061e137418284e300d201b4037824507b217e43d0849b0012180c0e8926f189e2eb46258c61148a139a301c4dd023a138c24d8305061e091463c8baf18ea30fc6428c8d148a08cc273c477159d09660e7856b034a068c10c8259000a02342eb8f0e870b0f642eb91d084b30a240f48a7c8367139c26a8407000a01a40378c79175e2e246388c75082a2f320d8c7b718a5001e0038cf4824f0ec41c2412180b600c48b840bb876e0e7a003c0bb000e03bc5ce40bb96da180c6538007173a02ec0258151061e06cc6158c8103ae049c5e18055005e0dd40a6830501121bf437d86ff21521dc43a3812119be22fc62b82450fbe08a429381b104b2095c1e6818d04be0c5c19c820512da1d6c38d815e917f054c0aa817f00f6009a090c1b3185600bc64081d7024e2f0c02a80890df6439420a904d21e645341ce8c570af634342368d151a320ae409040bb824e2f0c0d98c2b000e2e74273830f05fa054426a8155198e101401e88bf19be10541d9821d1902035c53f800b16da075c05d8ca721e6315c2bd8d1503ca0eaa45fc1b31856331c2ae803d09aa) (ReplayFast.packedGroup 6 0x8c435a41d98356076264bc265047e0d2c3538b7c991b17348c14c858322087a2fac5f5218532062eb821e98fb106c4994c798a0647c263acb99102d31c60c18bf098db07dc1a785f10d262f7c2c8908098cf0fcc7ee4c618d5a41fc5ac4c5ba0ae1c745ac86ad015616fc71d4c57899a485a627c6a703f60c4a625c32f0336189414b4bef81aa2fba623c6cf225108c61798231054930fe0a9826720bd30d61938c3502b9034e08980d2986b41fc8984c2f80ee0722086c10d0226009a5e1c4f1178530ae1c4840898430cc488a4c1d867627522d8c5b104393046197830904fe086a602c125028d300e0928ee497ff0c2417d830f17d92fee1348610918f0a5c14c804d0345231646288c70a9d2fe63278f5297e3099c0134b8989e20e245c4846097df13d40b44bad8cc22eb25efc24717be092a5f6d0791e160c4a5f2c33913ed2f8e0248e2c97bf01cc8c74bd984d20c4a5e8c5370a6619b25bdcb7b05392f363eb872a9797066c10f4bc583563dc25e1c38908092efe13d83129777186c3f487b0976f04740a14bb3822e05a25d7c5f50a9d088e13d8222975b196c2a74ba19b7e087a5cdc33920e12e6637c8356972b44c4082861308cd2e4619980d504412e3608e81488fa70cbc0c887d305392e2626f840497070cbc08b80d502d12df62a78b7703860b1a5bdc30904452dde32586550a9d2dd62f585ef0a9d2dc61d991468fdf019c3f74a9789e62a5a3ffc05f0ffd2db618d925c8f030ef43c04b6983c23d0a53fc62714fd09f62ad827c8e0300bc38040bb80b602ea0eec56303b92d9618f91ee8fbf017c3ef475d86e61d7221bc373086d098e0bd82628dd305ec3744b618646499251dc34114752d66193815e96ab00f48c94b5180ce41125a5c3c322f912362c5848c96930ddc7964731883615dc11687308f9701443e547e787b2474203dc07b0fcd2ca60289122959f0c7c25585150f3247ba54ed0ad1eb6086a54bc7b70ad6069454ac11502d129fe132811724e129ee193871d20ae05748fd9130949f06e488d4a3b8a02478a4d1c4050812137c0558469020a056a4c1c507069a1b224b6c4ed0a49258e27e8514924306f42f7908092231b5c86748c389f2145245fc2f7043922e628a90c50d6d22b61a591788fcb434428b47d386120be40c8821c813b091c125809d23f11f3e19791eb052d1f3619782df032247ac8ff473986060bdc39ac5d704411bfe2df86008d270d3c2f886c687ff19348a242ab87f20ffc27442a985560bbc154460387b21c4a2f2c06d03ce1f3226ac5830d1216b2201c12513f10eae25684ab094a2ca21c2c15302aa2db213ec275031906ce00590a4836301c40734055800e01541c2827d16922d940d88419122106c602a8385060a09f418781b1048a2d545a48b51045227420d8c1b300aa0e140d88b6106ee22fc1d58b5883630e1402a8b6504fa2d240d98b6916aa22b40d8800702a613742718155072610541dc81e316a205fc2018b5d06ea012c7ad802700ee2d2c24984710b5229aa201cb6916ca0ee41c9837d07ba49fc52d427d80aa09f41c2c40300d20e12201c305061e06cc2b4806d048a022c03781b10806336c63e8bc118a608a44908cf08807100c2b4806d011601ac03784dd09c606cc2498305061e09141d881b1000e149c7ad85e519ae13545ff84711491179602981b1000e0ee45dd8b95189602642fc87ff19c5149e2938cdb19ae0efc65d45278a4e330c1dc8cbe8a4f0ed41d98cf0880706c42b4808d0116268a0d9c403036601bc2b4440388060f440d9440380aa22b40758055000e06cc5b28c2516962d541bb830f060a0c2c5a485f916e2092c20c822d214e3cb403d8b75059e100c5a844d589aa31e20d9c055000e06cc1ed87e484fb03ac45641cb807a157487041b380aa06c4003830f060a17e40d985870b06166412381cb000a22b4034806b133649bc3018bf0839706cc2c380070bf201540d88f5b04f906ce00385f90bfe01540d881b3000a3d6c2938963039631d463c8c85187e31c45d7806707661f3a0e5c1cb0009149e5bb8005061e0c1407481e7049607220d9c0070bf201540d8830f060a06cc7ad827d00da01cc5aa8b6116ca2dc45ae8b49049629ec1d9822d158d09f60e580ef16a9072e0778b6116ca2dc45ae8b51076611220d9c0070bf201540d888ad00d201b40e581b324de01b4034808b060a0c3c122899a83970064005801b0616138c22a8f0f24c21844344808b2331015602a827d1172001c02a827d076201fc5c18f5b08ae0014078807103960eec859427d80fe09f42f2800484fb03ac00385f900aa0ec48d88377118622fc349926f060a0c3c12280550762001c7ad830b252a2e6c9478f2d059e09f41e08bb717f2333c20c840385462ae213ecc9f172233fa02ac5270d26230c0d88007149e015439a8b99184200bc5d08ce3080609f465d440382fe06c4003815302a205541ba8403004e035c0298073040602245dd86ff045a345a13ecacf04f91cd62938055149e001c39a8a3b0f6d1cd602a85271896016434980070362308401780890df61dc44c1427d805e022437e908f02a20554394896d2325015652780eb06ee230c45f827d00b201545d6427d86ee230c45f869302aa054c39a802702fa293c003917f036217e413e4735949e001c8bf83771186)) (q (ReplayFast.packedGroup 6 0x2af619e833b06722af27b6c4ab09422aa2724c4ab138539067b68e411cd608ac7244f6d9f2a3f347b652e3864a1aaa970c32302bd4b7e17b82c8a5bb27b451d8a08a5b7005400580d6a5b33d040af52d79af6074c7b552d589fa13e451652d39f6235ec1db8fb8a5a3115414c52cfa0fe434a966c71d16b202ac1978221061229ea82aca7b16b20c2482a52cba54e16b2964c04b07214ace9598468a58f137c2688464a52f4a5c40a52c586020bdc14b52c383a2075c6b652bd82fa4af2960c33d0a552ece1988bb283b710f40ed4139887a04e2595c26916554afe53d87bca57b060410e529fa53e3f12705c20b0412382a95dc5610aca0a5a95cc3670dbd22e627e88b8a56f3c747b681d31af9461629b9184a56b0cc46388299052e05f40864d63a56a35bc0e88d62a56b075c0ea8f108513118c23286290721099e1448266a54f05f495352b3a15a0a6a958c9b716c22532957c0c9004d099e85692ae83b7099c0ed505b8ad6416a3edc5330fb54abe1458468a55b18a414b4b2b8c424422228c4ab094212a4595444788a2111a955c89304a22242954c2f70d99319e6338feea54f05fc0f851ed865e47b2952c30105ee0a7294ac99b25294a8e18d8356977f2eb4366428385062efa71ac6a304ca38d2950c30905f60a7294fcde307e63ec294ec5650f414a6e03880731b914a66198815117e341e45f88312a52f1d9428b4f95845a08a47ca4fcd84663f32836c31b20d94a564d089cb049e26da949d05721a537966f2820f1e39266e949899b04a22662949c25304aa26c2948c7650a314a3e255867aa51b3e946ba81411d114a2e19c92898b922db2942c4a109562c728a2c61d22894a0e5b0906f216d4a0619e8a30a4bb0c9c38e905716b21ab4055925ca4ff442c4fb527d8ade18aa93dc56b034d49e62798462a4ef060c011801902620b3a8f3c60d04e1475e0a78956900741744014befa3ce19ea54ac33317dd0346279833301a22a52312c3410c4910368eb922f224e2ca48da840ca4eb195c09851a9868a46a2939c2331ee149c618d86ac8463203411884c923c149be324865324410c760fa831d0e952e462eb8b90a2a714fc8a9526d8a1613a2935c657096a1a820cac195043d34462d08d10a4cf02941f351ef8c9e47ba932c4f109d20fec234525d8b7e087a92bc10508d148b62528c048c17182c315516d863e042c8b68b64a43f06542ec821ea3b304ec6ba460f86921b4c8ec44418c1e11041385217867a47e2904c26d058d43c619e90f08887110c3084ea79b5a3a9c09d8ef8a3ff1a941378312966f14042818b36a3f70c548f546258a021892118c25f046146be0ae9131020a46ba8fccf4116c946a616c836885e70bcc12e91a8a3e31b6c8ec510d824a44328f7c4b5229108c631a8230a3d70cf41ab51e38c1219a28ecc2e106d1326e1a68c9aa3a70d1416b8368a39716142a751b385f20b223a6c7530e9946be3099048a0a70d14369865120a542ce859871e814708ec05151a9858e06a411a481390262d92886c3410c86443451d517d8ad645f28c9c1c10489462e10e91898092460e2b281a4a30309b48bfc61d221145f602181a4a2f7042c67351798aca087a83ec5bf0811204e392880b20e5188e30986a08be7188c30e85f28eb31da46534751864e1c7482b907c854f097c40888130ea21d643798279054e04f433c51758082046a83ecb5920fa1ab28b8c6191ff945be0288baaa2db1c7c3a98276a2cf061c79b51618ac218aa8aec34706d1451e404835b16c94516311854e9a2f0c9c68b8b58a283012475a513986f60dd42304baf8092011c14a45f38be62eba891c299009a0a5a206c4f1081a137c2345115808a10225aac3b116a9442e0928a288a8b151429e866ca20b12cc21c819d87124262089c113033a0a6a87dc5910cd943ce03b8248a1e331d435c50ed830205fc12350e38382489403882489e9714243664ddd9f4e3c541078ddc8d770cc45d981171e95189632186ba8c3f0994312861f16f9430e3539180a16b10e425984f1071211825ecc6a517b11eae12582450b1a463a38cc4f12169028e051871881a713d419880d288f31eac23c50c1888213a285bc31706b142ce38b8146924f249c4948026a15f189c61041af8c4e13cc0d74f4ba1123d2c14a50a190021ab284bc34d2459422614a856f0531413603c8134835f045c82441ad835e06b49114231867e20343aa82310eb5412625a9058a08b19441644f658b4e38b27aed05d22613d4e1f68b549e9f13c42024f4d86921b5c1b44d178e4a345a646c5e919193d0e27084d308c534362c08d0c9e8341bc1ab4f2da3a6052a68acd7f1ee2074c793427b865e09ec68a4ccb865e06646654f0b864e057275cc613052d39fe21f86490c3e2fea62dc32718b5372613282c499c702ac6714d459afe3476747813b1db531861938c609a3304f46a24d1790161aba68ac213062534462cc854e9a1b160c3664d03a0ae44c267ec3090435328e8858ca2970713cc5c14cf98b0619a267ac3432405339e19391d902b909fe13f831299c70d6c5ac4cdf8356359a66bc2650ca20b1a667c06b0269332e01f821a998f483491b86c6998701b48c74bb389e62eca655c3f10d59325e1328c4b047e1a9464b4ca786720d5a651c1250c860aa264fc31b0d55326e33186cc8463) (ReplayFast.packedGroup 6 0x23546e78393264e294c5a381210f6e15646894a539e7a15940f488d509b60c1c351830d09c20f6c75d8a6309aa126c1648a5d14a646443218c08824307a446a8b470f6e04845b753278aca07a446a86a70d4a05f4992c3ed14b2227c990c5970a9d4c7692b8f3d19414c5601b9314a61b17fc68052b98bfe2e9a5a3c1e9168e2e7c01885f91eb22e8a92bc4d309c211a47a1869717ad472634e931ca38b134c27092568b231a943518591057219a28c4c04d239145a627084d308c11cd663481d51929099e1158a4283d30ec40f48267215a1cd471ece3d07760edc6604e3d96ce0ecc5af473583d20ec413390ad262e2d8c65e83c119b1099e39a88d5009a15940d180cf04cd1cd62b283b111aa0bfc26986a3061a138439a85ad0b02099c3db918917fa180471e84650532148c95c4e3d83d24c5c1458455193a33ce6798b6707722daa679c3bb077a33ca5fec8d504ce1edc27284d30809099e46a84e509a6099c3e584068e6b07a498b88d509a6138439a916f22d24c3239ac2ff09a60c34270862708ca1a7c14c426786220bfc39a41e991aa010c8c18e3d00d24c5c035806d00360ec446a86a706221a94183830d02fa09149928cc503d233645de8c4d17fa31dc114856509aa153c1678ceb0b020a8c8e28ce483d338f4036806900360ec435386a509a613840be8e2f0aca153c9908267060e0c44122858103d14c961d8932391aa1f2c856932186220bfc8fa41e9976a31140f48cac9c7b0ec471e4cc5998a4c8466e83b319e54c861df83b519b1331665e8cc10772331271ec8d51c794b4622b92d091ab078446a531f8d4a1a8c2c88666a4fb1a94351868d0b1e121c33346978d4a0a2c34b927c8e071e2c3819312a63b0d9c33748d583d6235298dc6331a514c662458666a3971a9c352837723952dfe015802d16fd235646a8c990b32454246ac1ed16b64c5c64e83b702fa15942cc8c6f188a1a9c18886a5060e153c98c8247195a08ac2d488d4a63317f465c53178d4e1a940be83770aca472a98ac3f307054c4666a83b716f14c369868b6b19ba0edc662530da61a2d7c1de8cbca61b0ed41e18b62a61702643ff52f589123b128e2c4191571454635386a502fa0dd42b8854e92cb0fb42aa896508651f262bf81d10fbe1f240e55141841643826eac20b1ba93d162b690589e6f1b6c16e915c80030ecc1f68555073e00041c146818d02447a786c4f1238a11a2667c33d25e92efe2eb8600969b0d2c5df47f185d60b2223fc55d08fd1f0e01c855b031d1b96145914086ff0dfc8139009077e40b21bfc37f20320ecc81d437f87260ee498641e3819a102209ac68b0d121a147fa837f026a078c6c786031fd60ee47f941e387620ef47f58e31262104d61bf868b0d021a147fe86890f86363c3f386031fd61fc4772806b0dca073c0f681e71e6e3eb47bc855b026a03ec0f18df51e1a1c9c3b890e522764404150846d199d078e3018feb01d23fcc0f18e4e826b13c47fe8e9b1ba6412413e843d026a1c9c150877122751b9603583d90dc91fc6342868b06fe1f0c6c786031fd61a247fa86811ffa0f643f383e9008a11c43f8809500d201b47278f7922021e143cf8ff3082a10b23f8c471039e07b40f38f371f5a3de42ad857f22021e0c3c590a90e763c343ef8df501d2393a3e1c6890d0a1a2c7fa931106fe1a2c34287c31fd60f3471847c38d0a1a2c3f887c31ef11fc62d38f448f871a2c34286891fea1f0c3c58ff3220211b48a88e4f00e2050488c8e9a8f8715fc39d87f11c9e1f0c7d64b4b805e2d323f8c0710e761fc40ea8fac8fe3050489d8e9b0542427a1bfc6850d163eb47f186891fea1a047fe837f1b1e2d2c3bf870300624c2c9898f790fe2016c02b8feb1dca38c42d58f448fe302240e787f0a62701640ea8088a62304fc77247f1827e3d14772446b82823a6a1bfc6850d163eb4985868b0d021a147fe8fe30ab21a247fa85831fe603bc6fa83ef06fe1dd43bc877f21ca1e7c377931126261fc47f5806f08d51fc601b83ef24d23fec8808f791e8a01b40e481291dca089c7278065082a1fc2880c57f22014c4e236904b1fd611c47728f451ef245440768e4ea623073c0f68f0d1e6d4c2e34586851fc61a247fa858307624c2a987cfe5076a3f72986d013076a409a63acc7524394a5e27e929724394c2e1da83c31b1e418c7f5530989d61182268c4df09a21182983c50523f94c1627584611eeb135c2924d899b123cc40e98f74a60736247d381d71e614c062788460a5ff01b40e452fd86524b141b4505989d612c482c4b7b865e06445bd43c9810e0f22111c32f0612088a97dc511211644c283ec7bd0e3a415c5ac8ac5015641f2886c25f22194be627e831b067a4bde9798516a5eb0c6c4b192f397321f1a978c7f5193d4bbe2558518a5230d5c948876ea5db0d3c36352eb830e0732974c585074d4b9e86891eaa5cb0c541ab449f89f2127c28a52d980e64a1a66bc343117131e616a8cd6966f13f459b4a7f868631e2221c33114fd09f601c827c84df09bc221448d80f2123295bc30f00aa16fc17e8220813b43b404e40db80ba036a388c6750e2143561d990d4a46b01c488c47e180ce1f828ffc07924690e2e1c581db004d2ad61a08ab4a18f0c6496c4fcd82a647fa223c44701e647b26b1cd63256d3e5627e90c70a29))) (q (q (ReplayFast.packedGroup 6 0x50c0a58725023a129440589392262497c30984cd227119de1bb837506f6119c2318613099a19dc33e862d094a124449c48a786ea22723cec51d0a4241a2287c3750a1e229c3ce450f86ea0ddc1ee84f70a1e294c92f811d00fe0dd40a4889d0e29294e27d84f912612356193871d20ae32ac5ac479d8a2a1e742d284ab1256109449a48a78f7a227638e9057172a3c2a44cc3ef07da31823f1d07f15891f7e1ba837b09d61f7c23187e18c26041461a47df86ea0dec98447d98d46141c83447b786f20dd492984070b7e1e7e0558c608f3b0de41ba837b09e211847a784070c2616fc0558d168f13128448d473586ee0dd41e283bd2001000e20980028e63137c7a746e58d2a18aa2e5cfcf08ee3b52158c0ef1c1207341048fc2855b0ac4156452d8fbe14b42e5469780da458a1e5c05b005e0f2a2c9d2a7113115be0bf854f173a004c6dd422587de0892240c555262903a610688da80070ecc79f8f528003000c650848111aa00048b7857109a61384074448191aa00048b782ff061a4b4422480031a01113e1939071158910b61e791a68737339468f846f1a1107a663b8c8f08de31fa001c00300020f649918000800700042b888d5085a0e6c8c4844f262e00048a8857303d22f742c08587005a31dc67280031899113e216931716c50e6e5ad842d000245441cd859319390e6e216844f11aa32a43db8c9d000245442b981e90b160e6c6378cad00063112216c00122a2161c21640e9851603a2224c523239110b6000915103d21a5c2248c410b02321c2098c6f22063cf43c28bd30f3e05042168c7f07d21202224c1e90002454434b858100b600048a8857303d2112462e8413073e31143c28f3d0f3e2f3c934814107d23154240c3d521591126227800122a215c446a87cb03d21a9c352817d03aa112468787b70b06120468f802b0fc215bc2eb90ac8d2f0c441838b5716a616041238b73082608ac2cb8ac689032e2c2248ba2873700042b888d500560e6c5bf444f8b7e235400087cb06220bfc11091510b2e033c856412180b2075446d40e9a312119204bc4ab199d000698b8000800708ac04b400181d2000465e8031000607a42408ce10aaa0fb41c187790fae048410191950d2e3392090c001197a000c2408ce107da03a401881e90aaa0e0c3ba856506da235435386a502fa45ac71680130a9e0484674828b193903a60018bfd000207a435383110d4a0bfc0be8565262e32f45b18e2f0902338411083ed0d2e339439880e9089d1a5e2fe8cee8903000498b85ff19dd113e20c8bbc824315cc2c085830b0e33946758c4d0b5e18140bb86e2812f075402c8f632625000e000931719b10006000930d0aca000409086a70d4a134c270817d0006153c2c38c5118f607545b387d91941000e46a80131c5a000418882ff09a613841108ca11e7a113a000c697024207a446a86a70d4a05f404b85650b02153c0098e2d0bf20c4417f85fd0442000c1f68c9500022f24094873501d22de2001c5fd1a3500062aa8061082a10b486a879d0f36000c385908f21ca120400080df0a5a093c2e5452980c210545b84097812e14a468785ff1a4114a604b81210a522dcc64381d5195a317479e912b17ce04ec60345298d2e0fb42df809717fa07a435383110d4a0bfc0be85651c5e1cc420a8bc701d20882227c6e508d1025e5fe80970d2d0e6e8c48b8e812f104c2bb81e911aa1a9c18886a5060e1a8c0be85650fc6153c5ce8917126e248c1f683ef0b4a1e2449a889d0392089c125844f073611b4319931f012d113e3c18785211e113c2f3852907da0fbc5cf81e9230e03a45b7489d99060c441838c59048e08ac46e47e38826161c2b281e90d4e0c44352830702fa165c39883ed07de1e2462c8c83048e08ac563478991aa1edc95c46978d2e33242ff8cd48d2f33045298ccd0826294c66685770d2e15946608bfd03d21a9c352817d0e6222741f887e317261e241cf805b114d294e34b85bf0aca235435383110d4a0bfc0be85810a9e004c0d1822111aa04a4624812118e60754453c0e916bd22762b28bfd03d2235435386a502fa1cc4639889d0ae616042c38ccd189216bc8c6489d8d4e1a945ce85c119aa17f466685770bce089c115928718911cc6591892326411a5e2b28cc103d22ee420a87310f0a1a5c639473180c21a9c35286a322060e7c1ce914d189215cc2bd846d199a43f466889170b4a199a34bc44f0e6233342fe8cd4824304840f488d502fa159434b8cc10d4e1a9444e854f0b0233342098a5a8d2f330435386a50b2e33542a785fd199a104c450456f8b4a165c453854e82432ff40f488d50d4e1a940be856f0aca4c940908105238a3d0c34b8ca08adf15bc9868cf68adf04840828f43024204145fe81e911aa134c270846914a615bc52f8a590982299a52fc8d503d2294c2b78a5f084a299252fca6914c212fc52f4a69898212f453b4a6594da130452d4a53896612c452c8a5f084a296a2b7c1e911aa1a8c2b78a5314ca297425e8a71084a29aa532c6a30c66298c25e8a79084a29ba529ca690c6629923a4ca6f0c6629aa2b7c56f11aa1a9c52987b70bb6080c5a38ba50bf21d2468f4b478d46473a529c6a3239e025a090cbfd03d2235498e812107de296444f86a70d4a05f42b2932082434c7446a92571b9e1384269846117fa) (ReplayFast.packedGroup 6 0x1f24730402180760dac0778021076e36b42fe8dab01d631f469b402181562d64392880b158a16fc8988613007603bc263815706ee004c1bc83750042409c6ce8699127a17f484290250e2a23bc9698f4f21a6035c09081911f0a07943e7436b898e00ec2a385410a720ddc2a5871506d61c944058ac521a616fc1f988c51c020edc10f81ed1a5d0dae38a84c702ae151c2a085390a963c2c5b08105118a2d944778191065e41ac184829505b605c207cc1cf00760ddc1ba85190f7a1c7482b80f91e162d648988ac5006602ac2ac85bf08120e1c3bf86ef031607345b288e5032222f410681ed25a5096e1ba860f20260ddc800825b015603ac5ac8e530e3a1ef428c85fd18fa403a12dc3750c1e32fc660901306ee400480584c7039e151c2a0853906d6006c009854b1bf2096c6c9805b0d3217f42ff900f1f6240342bb85af01d208347be8dbf039a087c0ba85570316231446587270a321b8c3de86151a05096e1ba860f20260ddc80080ed1ca6096c2df85fb158a403c404841b0eca1464499425b86ea183c7d88df92026131c806820d090214643de871d06ea3ec45b283751bf240341068409098e096c4608c8511cd120619386770902204c49e46778a8e150429c854b118a3214477460f8c1e0dd41bb803b2012143c6c885ff0bfa401c38480eb0ced1c261ba8377200a3ebc65d8cbd0036004c6fb840907e2083409088bd17423dea33bc60f06ee0dd4804803b0bfa401c2878cbb197a03c472880ab083219da307c4c7039e00ec1ba83bb0c1e366c07781e701da37fc7c18fb71cb215fc20a8f388c1f00ec1dd83750bfa17fc2878e3d16ba3664209860f015619de5ac871d0f7a24cc214851509ee41a427889228c1f0dd46cb84091a5a0fc4491450f8bfe0dd407784090a1e248c21489328a1f009400d80130042108c2138926898f00ec1d8801b0026025401d837706ea143c263856f8ade36441dc8d928adf0efc1da8d9c898f0ec42a085390ade369c2638dac8adf0ec42a0853906ee15bc1d98d9f098e36922b7c3b10a8214e41ba8d9b098e3652287c03b0762150429c837706ea15bc28787bd0c0e14641e083bb2012131c801460787861cd2287c03b06ea1c7482b850f16b22b1405585bf0812021c44f456f8076021c451450f80760ec42a0853906ea235407c87352026402c263c6990b5912ee3f18f0a89031b3c36d893f242e242a21bd2cf16c10f26195860e84b70dd401d84a90a321ef444e871d16b2415c562820d0b7e44c4785810716ca1f043c78327029e120412d88e5117a0f24642889e84b713ec25485190f8e1be43e0878f0f760f8492287a30c0e10dc3a183c904b643a412b448187620ddc1ba846d072a130c804869d1fb5050e0bc817b0e95048e1948f3681e7148c28d851f19fe3404834403b90d200ec25e87de81670ca4132809b85a229ea01dc8810a1e21a404d80b300760dd483e40b3816603cc3de80f98e3a415c5ac83f3158903ce28788690137146428b84fb013612ac49a409b89ee03ca01dc50f007619dc28b84f7028500ee40d80b30a1e21a41b583750f761ef43cb87a70e3a415c7858b5922622b1401d84810ab203e444e87750ef224ac24e84b30fae1c2430a8925020e13e449181230172026404d9195083d050e1bb837b0a32145c24e84f909fa24943e8892c816702cc2d2886881e70ddc1bd84f909f613f449880f3126d03e6260889c81e712ec3e840b38a1e050c1bc837501e602cc5ac87210e3a1c943ca87bd1016145c56284c70b7e0fdc7a78676816702ac4348379016603e486c892281f3143c0a180f3015602cc07c837706ea4004434836b09f6145c3de87c70e3a415c37c8f0b22622b1484281050066184c2a986150b7e102440d88e5113a12cc4928107072e0e642b788bd015a170c911456f86ea102465f8cc120262dec44f8fdd06ce0ba4480823f05da094c46c40f986ea24ac49a840909f616fc28b908b158902ce055850f028603cc434814f0a72004c05980b5015e15bc49a88cb0b5213ec1f085170f761ef43d1879320ae49741fa9131034a1704303827301f115be287814301e64bbc05780b5016602ac3dd87bd20ae44c456290850c2a0fac2e080f9a0ae2b142df91310aa61c74785850f06ea404c0a180f310d2053c2d487b701f222844608fb1259a38ec1b388dd04a6241207cc37706ea400465f8cc10a8e150429c836b0a9613ec3d180f9114e07342b78f7d02ee019c2bf9222914f03e40ba87c30e4e1b841cc84368f6f14e400981a524ba22c235fc367259919de977892a82870dd48098cc1197e1e72079c0f310d20ddc1ba814281e721a4259850f0cee24e449e83770a960dd480990010d7e03cc72989330836403c75b90110c661edc49f40f386ea32fc660802506f23fdc0798ee91d3e04ec0768d928f6f1afc49c893d0c5a18e447c834d0bfa1b3235fc37706ea400449c802500361afc808847702623ba235fc5410a961afc333467786ea18de29190128a1f21a42878637097a220231bc50f093a18dc46a87bd0ced18de28786370f7a1eda31bc3750e3a2d640559057158a16fc204886e824702b42e186e10dc6048c1cc863708f91ede24e8677896619da38ac92909e21eda33bca530a29143e3ef837506ee16942878143914e1fcc38a83dd00fe24f433b81051e16)) (q (ReplayFast.packedGroup 6 0x161489e846909a613840ee8464844b32e44378d0b044a1614612845703ba303c5f581ef02762de2229c45717d50e0e8478452844b08945bc8875000230f466a855d007a21bc6858c95184a303c02b80890e521bf4105908f1a360e0c1f4886f1a1632e4353855f170e17e42ed8c691a42080c46d422590ea33546808c95000230f4112882290eb335443a8b790782340243ac58510de342c65c84d309c201bc0f79163227e11a2437c86f1a52136c183830d09c2127443a8cd52362303c24a847300f631a416782a315f60f0c8258b7890eb161435386a50ac62e74852486f8b1e21bc8318b7890df38c46078cb924fa04fc68548698d4a0c1c351830d058e0b142c1931888b3000435282ff061a11648b048618d4a1a8c67c4855802605fc35386a5076a33542c385630a9d208e0778ba68f4f0ee46804697992a073c0008c3d03ae07445bc869718d11e2621c84b108c11b0e009834b03ee099411f8c3f02aa4adc5d780272536464a2a5c3491e9514e6361866689df0c2417d8294870b01443e58e3b17550dee00980c1255d02f600980c501790de6009856b1c250dd6009838500090536007912c81e703cc0a68e0907da37ea0a6c3f107e6402a079d0371c1e0fbc80a403b8632329a010c96321a224b2009c013004213bc1ba401390462184009803b09620dec440403b904600ec0b887a7022e220444c8861111e215419e8379062a21bc97b40139046223c43a887b0a0603cc01d8013110205c4285814d094213cc5a0906881e714e444084bd01e621a229cc82310c20dee447849d067a21d428183778636009697985148037303c23b8d288027009400d8131104614e42a5803b02e2142c0a884f30f4e227483481170c560de42d2803b1102004c1bb878919ba0dec6004939883640e249bc33d254524d634c86de92670d0c2f18f949263141c362492d863247aa495c34d0d950dd61ba8880922f0d1448b492985a242ea493c4ab0c0d249672592731fa9248e1a390809237032c10d45118a22477a48bc2d122ed244e1a486c692171b6c3004905841e08247e249018de21ab247cc001039a082c63d48c586222312477c1cd25864b5a473cf091e2a07546ad48e5867a431a437c875084a21ba22cc45905291e3e194878e91bb082c6ec48d9868214aa303c60716c9232e0658168918b000410e48c1864608340af489d89e644e241cc3291071212e1a4865105b20b2417c881b8da646a23ecc3331035144e1a8817086eb0dd4010437b9226246c48b83e108ea44d21bac37b0fb20544351837509e641a21bac87509ee0de41bd86cf113a0dd4437887b084a128418d8513248a1ef4425905701961c2435648a3872a1072444d057193d0dee451837910de228c279887511120dec44e48bd916212ac28a48b186364bca3e7c34f0f9d0dee27d84250a2e1ef482b837506f6327c842861310aa045c23448a7884a145a451c89d11430d4471c489f86520b747a6489d90c2208e0b580218042208a44cc4fb10e91e663cc8b6490873d9c7eb81d11f3920fe2eb8e2690730b741b44835830e097c8b6483185a2120240dc0cb20ed1f8e0c382551e291f7e0a587170ed60d5a3ecc377004a006c1bd86cf22421424327812f09351f46841880b05de2e621bcc37906ea13cc06684068e9b03345d942778e9a09da3e7c5f104951f0618083688f6f13d406681688f4f0dd41bd92788f3b0d3c840478f85a245523bfc0cb17651bbe19486ee8ef309941a690448e6b18d40d58f768e2b41bc0ae4709a0260fcc70646ef84ca0b4414c46e38636329a33bc26505a20d14162460f884a4912303c7990a31172e97389628adf0d0c7ca455599aa0ecc6804541869a31e2288d0c50a2100ee0b6854102de20c4009803a8a83150436a85070fa915062b7833d004220d42818541102e1be495145418aaa169441f833d06ee0dec90e92030c5a150441c456f8042210a2acc1ed034913be0a884ef0fb1155600988688a831414248437f8b963eea1b5c5050925055e7de8f19041e378207cc34721dd004e07c815707620ddc1ba837f00260ee41b5930e8027004c1bf815707620ddc1ba8fdb06d7150429c8554802703e40ab83b10036004c1da83bf06d602522aac1ef0a8f1a6c2d645278aae45021bfc37706ea0dfa287c5050a4903e61ba80f90a1e055c0f78fdf07663fb207cc3770a1e03e40ab450f82ae0ec400d80130129131e1048e0e89030ca47a6415782ae120223fc03d08fd12061bb8375090236546cf83b31b4d12061bb837509020eec1e0900289030ddc1ba900b076e4082010c03b004203ce240837706f20dec26380f30a46146c28f83b319da33bc27444c786ee0dd42878527098d143e1bb83751989131e1bb83750f3a0dfa240c37706f20dd41bd848106fe148428e8cc50a4e13a2240c3750a46146c28f8cd519a641a2158c2090f91008601d837706ea131c010815705620dac1df81ef1fb50dae0ab837703de3f92158c03b02ae0dd41dc83b503de3f7212dc20b11b5055e303837706ea15ba010c4c7039e00ec1bb825b00420f0444c83b302ae36942fe85ff1b4635e46d085550562357c01e820b21c22f348ca42b186ee07ac9254157876607bc1bb850f1fd503e60f78fe68043096c263803b06ee03e40109021076e369c0f681e7039a3e2c7e180ed0562) (q (ReplayFast.packedGroup 6 0x4c35386a503d1116600980010d4e1a9417f830d052e4aec347845903d31c448e5854f0b0e160c2cc81e919391c462a192ca8e071a3c8b045a38002306c658827517ad0e6e000839b182e2e2c1078c828b23006c18883070b4616442c381e7185e03b42fe824a8b23006c2d181b50e221c0c1868307058e1a142c8812b1c62160c03580ef09ca134c07687290bfe102c3f38cc510c91ca6009831109ca02a435386a5004e153c022856122d1000e0018c768e07136c2708703236212440994713804604ba388c06b01de139426984e10d3211642ff840b0fce11a438880fb10d204ba2d1c01b036a03bc27284db060e134c18684e10b461a6486d84590bfe102c3f384690e220b14381871309351c4603681e722c5168e0da801b09b60c1c18684e10b461a143818591058a428c24945a3836a0c1c18682c90b46161c0f38cc28b4703b42d1470f83a231122d1c4db09c212540da870e8b37166c2d1470f860e0c341628bf706220c1c1228cb5176a32946378c4508e608a446b47038d0a218234bc05916951a360008c168aab4a4c3b44453908a21341278846889323e467b439b800211241cd8c2c8893082c1048b9e873708345c241b5802606d42c381e500361a94353817f0a9e158c89e844922d1089601e8710836b006c11285fd0b0a1a6c26984e1089206d48cd913d08c106d6224869b00020c4417f830703de17fc123821d036a114c5b98d0919f615541e288b70735114e000868d08a630a462a8b6b07063412346c001039a31443468cf688a700042298b53169e2dbc346c22b041622ac1cd4453839e00041e2845318b230b4115857900b23d8c5a544538736000445b88d3041608ac60941b583de073c00086a318fe310463d8c17190e2d5c641857900b20f1401785af0aae42445d88075075211b42298e31191e1a340da86970cea18d4645891f0ac2472a34bc91d073506d60bb81b511e62bfc57e87330c5e465a346c1ef16ae01640e786a505420b4c0da91610e6e322c3d991c288a731fc09f8bf2873716848e5438384160482112c01b08920892001cc4118f6320c643800318e509f60008c41182e074c5ab4225803617f400d822504fa07a40f78311060e091c00984e109b6124435386a50d4616642d08cf30a9e246448f891511a6178c1cd41e989c2136c248800106220bfc18385fd0bfe091c10e81e90706314462a8c6318ba0ee4209846f164907a627084db092231fc0f48c7b190e0ee42098b2487070e0c22985550456290c5238395149115560008c310416343a229c00103a2093c61481cd186e11bc1dc8ac8870700041c181d1185230c461b846f04562a021c1ca3d14720e5451f427d80020c4417f83071846313413e85fd0bfe091c672821d19c231dc115820b03a228d213ec0011846073c0f78b6318ee00bc02c85ff19c2155c10590e10e4e1dc438785fd19c9089634d84db09c221842c882bb0892124a00dccb9044a006c34b81cf000230f426984e1192a07446348587227a11a2112c01b039e32e40008c3d044a07742c3827c844b004c1128cef0036073c65c85630f4234a434b8beb000230f435386a509b61384685849108de0e0c48c854f0b0e31a40e98b79008a0b3409e8c0e8707342c00d822519de000461e885504fb31a4133c1d11929006e1128cef1972136c270826700361a2c34f87030922342c39483bd076a2de466a81ef008a0b3200dc267044a33bc00d878304fa32e41128cef04ce15542b184db0d4613843d08d290706303c24d847714e9006e133822519de32e426d84e10036160c43085910576124c13e87a68037099c1128cef09b6138400d8491093609f42aa83839eaa0e0a13ec22519de1a34133401b9a52006c133822519de32e413e8c0f0e52342c41181ef16f24c4409d8452904732e41128cef04ce006c694827d0e52342c183830d14e618d452a82cf0b0e1e9e0ee85548e53303c6948307061a0ef442a8b7918d20b3c0f782a314a909f600d8267044a33bc65c912b18d21ca4539863522761ccc854827d0f071e9c685427d84ce08946778555000209f461e4729844a33bc346ccb903de0e0e5bc83bb1a01006e133822519de32e40008c3d08da006c63485911a5211bc32183831a1644ec0f78733262242a413ec45508ae349413e8bea8b231a9435185830ccd0e0e1128cef04ce0e543198a6c803711b4895931f0035099e1128cef19721a8c2c8846d0e06099c63481e5263e298c98d8a6084cf004c65c822519de164438186a70d4a1a8c1338d210b020e0c2d0854f0d1a247a381c68b0d3e34a42378d0a8d1b11b435286a30cce4c6c48e43838026099c69085810b2211b41128cef000230f435386a50d46226c531854f0aa2158c66a83830e6644ec15086430ce234a2133c68d0bba06a41888307192a091c133468d802617740d486a706221a941838c95048e08ac4698d108b2308946778cb90e521c0c69085770f061e2c39d859118d2019c3878c948b23136c270912b0936124c34685908f0744041d08c6900ca44ac607470380261ca41128cef1972000461e86a70d4a136c27085810e06226c2a785510ac633541c18783220231a4895849b0b3a1642381c0010e0630f2394c22519de32e40008c3d14ba1c0e0f281ef18d22de464a9101005e1c0a112c2250d2e073c65c84d309c2) (ReplayFast.packedGroup 6 0xc4218c6903a230f2421c17f030205f42fe85ff048e210c6188c13186e08ac31a88ce908705fc0e88c6318b218d410588b28007150c29d85ad02fe05f460b827d192a46641e985fd0bfe000a2b4c2d10ad22292412c18302fa0a5c14a86e58c26041408b8c35104915a644b854d0d46150c33488a90c6a0d9c694432d865a1b940c0801903060d8c2b4436582fe05f4421432d8dca237419683290a76153452e862b14c20d9252ec5a70b4a29721b2c3651ff90cb6372832d11b929760088019012923760c08019030615a62b48312865b0d9419648cd82163a62196c6e5065a03bc0be88cd11ba37ac466c17d041e083479348af915e083c1068f22915f375c1058de88dcb1b941b18329254e211446688508dcb22bc196853b02fe06042a6818302fa0c4c1b48a7d14ba211416d86e502fa324c61d8d230416298252ec2e1108922be0c0818306ca0c4c1b3817d02fe29f49538844865b0154196907890573cc47d382091be50cb619683290022006441581cf06c60d944578a6f01da03bc04a83b107b20f4c0118011023605fc53b818714ba3a4470a8e891d061f247494a7782fe05f40e68e2b1e2a3cac7848dcd1d5a3ca2537c32910560d8c1b288af119b0d8c196832902fe05f446688f191ce23b66ba81d31ed123360bf817d11ce008c008811b02fe061c0e881d714ba34f2457c17d02fe22bc0b788ed119a34540e78011003202541ed85a511e212ac7d248cd82fa05fc0c0824f119a091412380ed0bf23622415c845065a0ca429d854d06c60d9441585a70c5520ae4158851107b451c562482b905645c42d3883c94d70064011813094d305fc0c18e368eb349743ac4923867a222a48fcc3510590c7e18f816d103e21060858850863f05b440f816f10a2217418f8a391e16222c38e86d1123e1da441dcca710b120de275850e8d2313ac25f8524879f2994428881f0216008c0088a6502363a6c011801114ca046c491818103060f3c18988370d2220ec51c836110b920ee19b8a3706c2243a348c8370d22210241bc34914d11a468868837066e097c29d8011087212d4347904908ce41646e984cd10760e4427e83cd0922124c316811d241d19fe40586f925c90f3e27086a309b62f5c2d1801b021619fc3488841194a3d0c8868141106e2d6c1e7849094d31b440b84a678a1247ba491c01100460544532811b14ce21440118019124604bc0bf817d188630645fa8bd5054609d46598caf0cfe32da533c023124600440a88a65023620b455088e092470c140bf80190046060c4914a65830605f4313829694c3232430c88ae94bb22bc0858826934f141c91d4923858a49d4163445b90f6116a469c5f10d9921d60dc90ba8f57054c0aa80271752496a2cbc04701ae101422f87cb052d08662cb834706520da40fb8c3f04320c2c95b8baf0bfa02721bcc9a5084a269a10cc597068e0ca483c81f7043241440cd8bd906f230fc02488610139159e7708e950276361210cc379068e07dc1948bd914ba086414d856701d6092e125887504890de62cb823f068e417c0fb832920d6086c0cc837911a6038c3d54379865207dc1a38bd9124603941bc4923a21e01cc4914a5d83ee165c194834714ba304495b831294bb0d1c0fb8597008e30fc04e8347065217f41b4459786520d1c1b4801b0d4e1a9452e85fd21da165c2a74a5f80020c44462821b0bf6027252ec30d00024ab252dc33b04a24a0a0e2c1c50491296632f86590a9d294e25088c28def0cf490186f71259292618d921486f307dc122907706f2086a523c62d0c211c5618c87151259290e38e9057235d28f6232903d08c11b1628486c494730cf451bc31523f128d638e90571e16419c35542178c324bc2109c213042e0c4a49fc5830c1a153a434c53d05aa099429f853310d124f63e5905b0811247e3288982917f07dc45f9080923b01d41d4491988122ca40e64915a0ba1b8a480c505219123e63368e350ccd02862d980a107cd004e009904691e7004c5a6438b80260e2a46bc0132569234e0098c70916f004c5f848ab80264a62086c0130219227600991449137004c937461f8026187a2f9c0130be522660098bec911f004c5ff48818026325a43dc01317590276009809c87ff004c1ff48758026384a437c013244121a60098b7c90c3004c5ba485580262dda411c01324c1205e009909c8f4f004c90d47838026441a2a7c0130a9d009e00980268e6f07ac94e4733a14a14f41f347298a12193c36247118e2239ac20a902a8e23104c20c8e5c8e0701bc8464559808615622cdc4fd12011646075839a88b303ec613444986362e6c64f41e9902e1be465341b58cfe4474231401b836a006c00086a70622139435282ff09a6164422c870303d21a642ff821d0b2631bc2cd8b5b0892168c22b840519421c4439483c119311ca65308a390c32082c68947118002307c61683c107da2962224c00106220bfc10e8a4d146e11241e083bb0e22082c60f919b18451c46664919b19c1164e00992a71a2107a6352801b036a116438181e90e22164a2cdc72916b5164e35286a70b36000418882ff060e17f4399817f21da17fc36d821d18de164c3878729169d164e95585928e67004c35286a70b2a153a394c00103ae306a2cdc013254e166a0f4c01b036a1a9422c870303d21c462b1916883d3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x49743b4835706be248a389c34f06251c3e075821a8dcb0cf422746918666246a33ec03521ba4382338c17f02fa19be47381d103ae359a315c28d05c9168e1a582ce89a705cc28944538e3a1ef45294205a4ba1ef20b9c205103e05cc18c892306ae10143b486130e3a134a162c5032439098e3098452840b139c0b9c81f058a168c28386d509c2221418c814f0a8605fc0b980190a9a060c0be801f1026081440c884d067610141ab90c7089e184c30a87670ed21c7478581050066041c14e862b05ee211c3648207041e02b41d780e70cda1d6c7a891110dd60a841314205863219bc40582050d5519be39288411e1518ae0c1817d2381168e16285978da2141c348459185a621d22b4c2970fc20a52162c569063e150c0bf8019004615340c185910ce20b5453282f702620b122c8c569063e164440f831910ee248c44583570ece203451d88588b2305fc16a85968ad3207c18c81730ad2222c19e8591103a24ec2808a39125a113c20287670aa6203435c921d0b5e18fc31d8bba8b2f29ac165459191160cf42a685430cce0c640bf818302fa1bdc20287150c26186408288eb053a0bdc93b4569903e222c19e892d0ece20342b4920311ea47a44974569927628ec47d42a38a0e0a8a273c4eb0962141c36a852489c3141c921449f8db225b2151c6d512d9085e845849e82cb3b6c1518fd88127024c0b2869502ca14ec2a6862b00062174049816505a6184c18d821706ae22243b444059eba0d5a1e7c4ab24a10eb62558020865b36cc77d813b1d51085e19c885882cb101442385a7110a024c001817f0022060400c801f075a05440b6887d042e19bc36f83cf11560594128832d10990f3e17b834d079e0b9210bc8850956333c44584e1110a05fc1728851069a448410b862d24ed0eb60b8881f09ce16443b586f309d6150c00c80230b2e04c443b84a50dee222c2838525097a0eb42b48edb1f8211dc33d456984a215a22cbc505096214922c8c31706ae0cec4918569934e2132273c3170a42148c273876906ae1b5449144e78e3a415c5b0886b158a3c2c5ac85bf020a02ac90944e5896220da270c331079d134e7858453820a4162202c00310b90f3e0c1817d022e0a721cdc233045a3daa1afc17f03020d3c196c5f1048d09e65b2882882cb06040c1817d108e214430c82ed19161da4189905702ca22bc86f409384f24a9c049886484f3169c001884704f22174953801901da03bc0c08023025e22b40be884d04a237742ff8fac84f34a9c076807f065a21740bf82cb062e2214256827906be0d84128884d0be209221afc17f0596216213cc17d124609e447e83570fbe1dac08286f306be19f40b68613105a0a6c08588e086bf333c47b4279911618d413c432d82fe060c316832d058a0cdc42e8885062e12b4133c26706ad0cb6316885d110a0c5c25682798cf61fec37c883a84cf481433d40038006099c19682f705ba09e40b583ce865b000c1a4888b0a9a000c1a483450a8619a413c8267068e0cb416d8453108a0d7c31a888486bf05fc7b781ab10990cb62a6800306920d142a1866904f205fc196835f06c33eac76682a31ed10d7e00c8712865b05f400182f704ce060c14a82970a9a0d241a285430cd209e41a3817f065a0d841af88c90e6a22421b0c17f02fa237c44986351eee074479a435f849e1b92196c17d00060bdc1338183052a0a5c3098279022e16a4442881f10ca18d4256923084f3099c001834505ee060c0be88b304f2225c16d8297052a04143098117123d09e61a28347119e0bdc0c1817d049e09e416e82970d1e3eb213cc2f7030605f413c835f052d0c762fc8f2084f30d1447d854d0692150c3348347119e093c0e788fd02fe0064011817d06c234547d68fd90c6644f409788f507a60f6c24b426784ce000c1a38345066e211c4288859109a097c0fa832504f21d6c0a7831c84f30c943a7827902160c760b5881e85c3061c1278f2684fb1774492822d0456390a133c27d04ce000c1a3834506920cdc0bf817d108e21444458859109a0c9427e825f03ea0b8440086ad065a1ae4408831d1872082c648432d8bc621c2170c80d0eb61ae4648822b18c909f61b0800284cf081418f887c848b11148b24205910a18644284003865a000c102816b0046004408d824504ce14ec2a6862b09a61384008817d003e30f464a820904162e9c68d8a4508d1099e011801102d6046c29d854d0c560d9c2d18850848b05f4001853b0a9a0cb4102862b14c230cc645817f18be074444885a900350816196824505c209f4102826711210816196827d0006091417082d9040a099e0bf817d18d2099c61e42058d4605f444a88a9112e0c8412f8341168630f464a820504161d6c850427d86ce091619682ff0db60da2001c32d05fe060c0be800305ba0da4347829680070cb417f818302fa000c16d92a706d20a5c14a85ff0c26041408b80ef073630d44134003865a139417f84d302fe060c0be801f048a0da414b82950bfe117c08b88250006165c202870f07362e1445d8c2d07e6307a122c5430a7616b419684db0d4613840bf854d05a219a42b488a5108623244a088fb0c8624ec12284e704f909160bf8181049e237c12282470bf21642452c17f02fa323c61b81d118c5210e19688430d46222a421c54d0d46150c334817f02fa) (ReplayFast.packedGroup 6 0xdb640b88430f221c6c1b6837107ea0fdc2df80ab02da20bc1b983710ec22054410887316c228e453f884910a638ec427484386e60dc4439850302da1e8c417c14f1041088e4178223111920f619d884e844705b441084bf0a0e148c91d8737109e0cec863844f07e20c641f4836d110e213c409833b14b6431c22784051fe6404c4298849015616fc3098223215a115c8e0483b8bda24c2417c49d097e12c423cc88708f221e23f5c37306e214048f28a3a8e6f1cdc28386d510ed1cde439888d0a06209c1b9837102da20840a787ea88f30cf41b9836f0a0218cc23c920289a30e2439b8613171213443cfc5bf0f3e436238ac33d06361c541318404904f05bc42f48238c261ab42df8b88902f140c43947eb899624b23dcc11720b11b4628386d10a491c0e19490fe8b1f163c38146bb9766045c19886bb04220a52024c1f705f209ac10e90770092007a287c4b90a1d1e9e0fb87cf0d9e1a4c075864d0c8e05f41104795865647c20adcf4102b51cde2788c35226204144048ce3238d1c8670588268d870d2c16b92408d33175c84346718abe16b2334c7370d91187e02691828be71b4c48941df83be20f2001c00310b1153e001883a8a9b000c390445b8006116a2a1c00314b114ee0018868896f000c36140bd800602f21bdc00306f5004e001801287ff000c479438b8006472a1b2c00307150436001810c86bf000c44e428b8006226a13cc0030c3d089600185f28347000c3ca4181800621ea0bfc00307fd05f6001886e82e7000c43040e18006215206bc0031509024e001882280a3000c40b403980061e9a013c0030f71008e001854e803f000c01340198426068a008c0510515000e1b2801902e2000c04981cf06ca00e434d82eb066200e4001869b0126073c0c0836505d6004400c81510045006601c83650daa22140b680030072024c0e786d50a8617fc0be818106ca1a6c17590510a7616b400c817310a2007c25b90b5051a1faa011ce350dbd00661b280d68023000c1b28093039e0ba434d8038800700e42fe80e1000605fc049817d0072008c34c8279039e004400c86711f4a3c547b48fab012a0f641e983b11f3e3e8477e806722b2457a070c17f012609240768670804709e40bf809302fa00e40e785430a76006401185ad01c217fc2fe835f14d243b445f8337068e04bc4238671044a09541e983db092e214213cc0390a86153434285fd01c20d7c876834b0cd10386112800384f203841018002844b024c0e7867102fa150c29d85ad07a60f641d880390bfa17fc78a8fa71f463ea47cf8fa10826210a070c22501c11fae5e184df03391dd60eb8d728a9307546b2403980720d964448002844b024c12a827881c3024c468824f04f100e601c80d7812609e412a885c8073024c0e785430a7605fc0c0817d007203847d680d705d60ba41428c93192a345415a919d0b5a0f6c1e982b3092d038601c8093039e150c29d817f03020064011854d02fa0ebc7d680d705d60ba4098828d050a0a846498f271ee234547e083651db623e42bf85ad23323f641d883db1f6e11dc1128fd081af00e404981cf02fe00640be85a522c6345200fc5490a76004400f85db01ae20bc45a88811bcd00e604981cf02fe004400c817d1d1e3c9c7d68d150072038433986950d160d947ec82750ab6181430d87eb215602541d883d922963eda070c09302fe05f468a8fad1ee23c9c0e785430a76006401185ad23320ec41ed83d31f6e3f447e08efd00ce15fc3ba90e501c20e848af8edb08da468c7ec4093908a024c444c20304f1129e25384fb084e47dc8424851921e24344288906910b248c42e48818b9223fa43ec30509ba1b2a33ec0990cf920be45a882f016a23fa43bc4eb168921d610781cc90e30cec30c906c90d70cbc71a4865887212c424a467182fe05f4473867111d9216644e84f3102e4122287c6d90a1d21463199203094a2fba426c0f500ba1b82421c3ed22b63d4a293c52704162e02420c6270d411fd630c87f521090a2e1458eb4907b010c6e1483b82a61e9c95b445388a62d9241bc21f105b45bc20448299d2e04ec6c34827920a378a30fc2d50c3d084e0008212904b0004708481f80022da20c1c183127d2076258890090330cac8ae47fb869e234a3e1c34512511e26275878888b3011c22c477985aa1de2340c5610d011cd613a87c287fb0c0c39a40a187fa02822acc5650ab11f7e17f88c4835b05dc0d642f389e2268a177c2ef05e5187e1a5861e84f7000413d479585aa2202141c00105051dce16c90528e6b0c4444747218a122964364470f84da1842126c3490da60932269c1f717210c7e0678c8084f3211c18f827884fb09f473882291f350c7e195818102fa086c065818102fa0cac10d80ab257a16fc630881e84f3211c13c92bd0666134c0be821f01564af4199882f16b21c94405818120a2033c4289085121a44c430987210f2a49743de88ff063e242400880230236294c48384b508ce0df43b9890284f31c3c42387350b7e06040be8691103e1f7c6308ac50156202410d835b065e09e442847df82fa0604348833b103e1d3e2df844e8e6b16fc423873501563184065882e8e6b16fc423818102fa086c199832f105e20f4471470f8e6a211c0bf818102fa2174195870f01f11cd6423818102fa1a4440f831902fa)) (q (ReplayFast.packedGroup 6 0x272c27bc8b1067624a427b92c10bc613f428b87c70df24b944f181af09fa145c3e386f9125a254a27bc8b11252052c27b42df92c225a44be8979193e064416f8265065e3ae227bc33b143e1c544e28e3902a2032c19981af13d610e425a84f325ca19fc0b4876f0b7e041408787650442087c3e888ab0a2e0c0c30984f708c223142b8865711a11fae3dd880d0fd524a645892f91162052c19d8929146522c60a5924d0a2e1eec4068a090fd729fc50047e58f8e1be4874414b82961fac4e7833b0636249450e86cf142e448427d87e513e11fae0a588b114b21b3c4e8912109f6229c3f589c894b30c6c28489d7124a0ce44e491210bfa326a458c14b111a0cec18d892511620d7428b441f83f207ec1f3414b8a1229648908c9b0cc6052a1c9c0f1019605c20a5c5dd134e145c3df87170f7a415c3dd87970a1214344ff8a0110d20f8420f89b7083a03641c986cf113a281c19784ab02e2032c078807f171a052a52cc9a70a2e1ef44ff8869136e223452c47298e52296682b889d13461dfc4a649a3865e49744d18864948b25345b289dc934f13ec50049a383220ba23f2c7e50dc525064cb8ab1086e2cd249fce671f2208a47e4493b865e2192497caa5086e263a494c31b124b12ac94849238f8e1be448fc33b2545246e18b8ca6921f1d74298471586361c52486c4ab0a2313f4288404983ee0122136c26d0bed219682b88649213010c02084ef1995241e7d68f7903aa363a432d20110c9241632e9208920742b454e821c920317a41384885910a3b9213ec27d1249237646e8fc891ff2bcc303899691fb168401145b18afe0e8a138c3490a9909b60fd85b08093070402483750625064e007819304e1012613681c3009123ee141821a8937157c8bc414b8936133c0b48105029523e62848c9a91ef029492348f580d601bc8fe48f3938e42144eb48ed93d6421451948eb887e23aa249cd61092523ae32e870e91cf225c23241b5836a1192271d18b04411106271844088d7363c2358ff491c746c4248472f82a61cba470cea31b4e04ec77a48df844215ac10d48dd9f2207546d648d3838204b43764441887e1104627802291a3209c8f38c4e919f142491d48cb8c0216540be48c983f632322dec5ff0b2a16f2445c6291115231621c849100f24522446c5a5111922fe19e833913f522ee19c833b15711f8685a87e12209205e2848816916b24dc4f5488d896a10e4284864f14ce1b3c36290650921194e25a8653111922ce0a990c08e271a8c0fb8712915f36147b981d51f4522ae110821f009a1e0a454c071213d22962db9266913b27748428a06913704b4095801e8a7f094c176427184e214fc8c74897899e39f22dec5bd0045176613282ce8ba317642e88022912b199432e8b9c84ff000413f4893867a0d0c55a48919fea3b9409f8d8e892b10fc24a488fa2de3ad4230488d88720d7c413888b871a4c022a5d20d246e152a444c5f117f1221e1d283dc8eeb1dd478940a1814249b22f9c17f0bda17ca442c13b1d3522062558a2a8b47070c2d1487f85a619aa43dc17f25d921e618c831512e909ae135801e833b10f40ce47a5869648aa15ec2bd0c1a43ea2a9c5530f491c8e39191e88f4b1e948ca487389ee4b54437c6d7247521b6375853090d3145c433d08b21a5219638e905490c313ec510485f8a0643c2426c33d06722c1a3f4c5530c37186c3f487b08faf1a9485f47b3867a28b2322c6050c8a1ecc3d847a58fae1e92111c223109906b611181ac8dc3088c37047a584461e92298c2230a611ec611187b08dd7088c37546e784461b9a42ec33b13a5216e2ca8bde90b30cac1b948558bae035462b48538bae035461548518bae30aa2f0c5e10d6615ec20e484f81aa32021fbc0ab06fa0fda424caa9086e2cc2423c4ab1671132e2658f0a908b130c96347f589561fd2421c6db107120f62f88c471601208e41186aa9077099453d46f189561bc2024c17d009115a6197819104ca15a2419c5e321e11bc637890848fab099416892be8f23434c84588a683d30c6c0f491e08da31c6c40088c115890676087819c86e71b6c8d443718156431a111c6d10f221b44111837306e2053c3ea9134905f16748c08022904f194c324802290430b4410c48178cc61fea40ac61308911bd619988ca8447088c37a887e900707ec0fc91d48cff19fc93847298d9e1ca23e8c31b0fa2327a3f5d0d10dc51f5627d88728deb1bd43c8c4a90956221c2d288668e6f16fc3ec46f58dea2082307c4fb0c1d1bd6368816b10be0c6c43984fb0de91c5686982511005085e10b90848deb0dcc1b8802505e244d233cc6330cf11b46111887e89cf06ac15442238446209a265c1050ddd11e61f1802284471cdc111886684c7415c38e8f0b04c644c2210c6f50841088e439837306e21b440b68821029e0c64111888d09c2139c41e887906ae13fc2654223844619cc38a84788da312b4111436f8a0a2192111c887097e13ac368888d044621b43c8816d0e6e0dbc41084bf029e1f5443c86d9147240b43f58853214647cc762885b05aa0b2a3eac4ed0a1d1e4639b84eb10ce128c28788788ec3006c27443a7874e0ea4299800b07210fd61c8878886db1b541d391f31075088e1b685070daa088c3ea436d911a1cdc433884310021c6c1b6842302da0c6c6558b591065) (ReplayFast.packedGroup 6 0x2cc638e894d18b6291257fd0d31c912bce4a98437137914460b5851095bf270c1ae9244959326b40c389c295731c74558cb6516c226ca46ccb6515bd144628880b1049a2ac43ca895b128a13f4434842512a51e561a381f710b21e544ad89531296109446c85dd10b52ac6091824d086e25a44e289b309fa2d9438e87bd114e26f24b4c32b0ea21ef4497c8ff0a2a229c2548ab08a2302c4288886f8a1221ba288c0b1125e12ac4b484ab0a22154427e8a778a2a1ef482b8973a1a62512288c437102626cc19489c50a2226f427e826505a24afc4534969865629dc3de90570ea242144ad894924a20864168894a925f02c44b4894112e624ba53bc5150a3213f453b4a0b92a6204c4f1497389fa109443489c292d30d741958969114e28924b4c7bd0ea225622b5c24f178914464de89c31c9226d421285108aa32644307896885cf0d1432b82e68a571f2c8da846285cf0b648d9837284c342144b94235959e2542102c32902d60b44132814b94f62542058c56b139e052c2b5852b05ce14ac10281f5064a052c2b58a1709f6287c284834902d61b5c488828f154a1b242ee85510c5a28744a889f10956053c19f851524621eec3de86150e821d6c38e905704c24b8435680ad0162170c10681ad0469181e25485718b4a282a102c56b139e052c2b5852b040a0b9e1268a1e840b14ac0a5856b040a181c50f4205943e285c4dd8aa10a1205ac36b8911051e13ec28a895122420b9c0cd82048a5715ac2b885a50686285c50585e3084e14aa2b8c343142e28742f18570931f05ac4a9456b931e15ac21289d0931f052c2b5898f0ad610942148ab18b4a2832552c6d72241263e4c78a77884a10a451386071419263e0b5898f084a249a4c7c4fd084a14543de88d509fa14543de90570f7620344c791df210a252c552894894cb434c4e24a5d8a2e23fe27d84fd144d15ae2b5814b11fe2974532824d13b129965328a5d0a321ef482b89d911e6434c284816b12220a3c4d889470336497252eca5d0b4a299252ec4fd0a2e1ef457f8ac915e60ca4168826502d629ec4a348ff8ad616940a5856b11fe29743038a5f895628ca52ec3430a56178c493c4ab144923fe0a5816b029615ac55888ff1572297247fca770a321ef482b88ff14be249c5354a7782d614643de8b3110620ca4168826514ed2cc61a28a6b11fe435a558c5190f7620340a58a7f156205ac28c87bb101a29fc3de871d154a23b2591c3671f45181e28489110b3e0a3a2b5c14b0ad6181c59187bd16021462591caff160312a44e64aff82d61c744a38b6114de26c457ec329156b0b744324607829615ac303824d156a2b1e2548a14956b0d0c29585e3153b12a450648ed93c62d944a946078a321ef40a5856b049a1b6c303832910720b74180816b11da29de53d895a91db14643dd880d14ee1ef2303c16b049a181c535456b954215ac0a585190f7a1c7454e88ed159205ac4a38af316c22d644ec89b1015614248678afb051d23b654e85190f7e1bcc3de90570ad6052c55a88ed06522b1c2848349219e3d34364828f05b618b479d893f15f6434c94789c295f717545e5493f81d624fa563c5190f7a415c4fd8a3321a62714563816b12b52b1e82b871d158a3c2c5ac913124ba041c2e085c500660fcc0578615215a06440d691dd1f0523b655a85190f7a415c4768509219e05ac493c28f05ce434c49342e786563d342d082e691db14643de905711d92a762b5814b0f1e2b243c791210a321ef482b87bb101a23b453f8a9c8ad72a842b5814b0dae2b1c4ec8af3939214444eb4ac98a321ef482b88f2958f052c0b5814b0ad62ad447f8ab9865214643de871d0dae256c533836710c923fe28c87bd20ae1b5c47f908513d52ad628c87bb101a29fc558c9f30a2228922b5c56b154312ac2548a128ad7052c0b5856a953b278c8428a248ad715ac28c87bd0e3a1eec406814b0dae2a8419482d1153a2a96168832914ed2a8628c87bd20ae1b5c47686078a321eec4068a7f0c0d29e61938a788c0f278c3038952924f25144d9892713852a76533886512b529de38e8a7f14ee21944a9456b829605ac0a583670a321ef482b814b128e23cc194883a873715ac1cd8e47045638fa2ddc5bb07cd2a162c68c2e94fb44c43558a798642252253bc9bd16c2254a537c9470c0e271a535c95b0c0e27aa534c119003d124e249849094cf27145b0895a94cb12ac4eb4a5fa082297c7e44a61a5b603c252fc22b045a3e4473385a925b12976259903a8b7716ec1894a5b89f6229a480d0391f8608b4730456b9f8e3e3c1148e648327002c0c940198ad60062147c6d7120109fe147827e8be714f42f946bb86121aea381c3450e0514e62c485388b230d2c2c8453b869614ea521c32714850c1e1838a5e880b0c6420247ab860a1eaa25bc32f096d29661dd8f58875b28744a883ad143d258619d89ce92530cec4eb464586760cf44ec414b9252285c494814b0c8a109c5054929829610a43228425141919164948a17125219142d284fb143a273c19d88bc925316940a58645084a2744512833b0e2a0c6c4de8b6d06ae0fc43b490c720ae254c84280cb1766278a468c317116312ac01248ab863200923e8c35711aa1da2322c14b13fe1094500457189563e5227bc5c10b8a19120a5c14b09ee15c497c89d88ae3))) (q (q (ReplayFast.packedGroup 6 0x26c213fc6e70e1909864aa8b6513c9068e8698aa2816702c405982610aa205ac58f8795094214543dd87bd101a415c0b5827f169a05ac51d81a313d909fe0b5827e8f2b05ac5014551816602c40b58b1f1412280c25085150fd6272a130c0b1016609840b58b1f250a1454501855101624a14303c5150f7a415c5ad45518f76203413fc0d125b909860588261163e4a1428a87bb101a282450189cb19ea281a130c16b016702c413080b304fe2534058879525aa208425085150f761ef440690570942181c2a848218f2a219213fc82104fe212452987bd0e3a4ac2424c437151d09fe5018a530f7a09fc598482192d2048c49786d195721ef214bc42511d902ce13080b1016625344ad92d5052e25542508a76852f2554250895924a2252c4108217129102ce130850d02e20a5c52980b30f7a415c3688a648167294c3de871d16c21eec4068a3b0da226d40598ab081370ca404d46d186561d4214bc0b1145a02c496a8297109212ac28a87bd0e3a14ea14bc297145612ac92889f4852f0cac96a8821052e229c5058b38852f1d443de42618162098414b86d090cb26544c6896709fa1e42368c94d25aa255425085150f761ef4406905712b6181e51d894b21a621644a242978162098496a8297145a294c3de871d20ae2d945328a0915fa27aa14bc29714a61eec3de880d0e3a28ec5b28b6104fe276c4da8afd13d909fe38e8b610c0e26dc13f8a448c0f1b6c42c878f15610a5e50182970952169450742978a2a1ef438e8b6516c226fc1958ab513c909fe16a893a84c302c4130827f25aa256425585150f7620344ad925112d633d44bd427f8162098414b866b02664b5413f8a3309562b3c28a87bd145a27ec4f58a09024a18e4197886506ce3c1213fc27f0956494428a87bb101a27d467a89c884ff28ac52987bb101a28ec4fc42618162098414b827e8ae310dc5554297a5aa0a5c4a084ab0a2a1ef438e8a66852f0a5c25585150f761ef4406871d16c214ec67a89b08a772d844df42979092294c3de871d16c2270a130c0b104c209fe4ad8955128e09e64ac84a50c66335a130c0b125aa09845198a5f14122b3c28a832b13d609e43de426184c21454529888084c31eec3de880d0e3a415c5b2827f052e33d44e5826111e50a5e501826113c909fe503826113d109e6168886484c30b4449d422593ae178c51242058ece1b4485b40b18ae2098405882050c9e2fe4284843909e612d411284650922118408a8e6e840b06bc1028279143e06bc102857109fa0c6c303835684f30cf450f41138cae0d2c0a8833105aa14ec1328e7f1682234c8618023025609e48448113003e0a5c0fe827e8c0f1dbc3b286070a291d760fe82fb09e605a45a280e500a115c60d782050ae202c446f8a1f0a1224343fd862d06361d7450e490d867227c23aec4ab04cd15c610281af0162205c18d8a1f0b9206bc50e4205840a06bc4ff45318a621d7492c43ad875a27fa130ce39040b05ac1028261035e285c2138570840b06bc10280b110de287a102c1af040a237e50e83cf13e1081627e88df040a14542558a1c91bf13f411a426182d6098405881af024621bc50f84fd0a2e23463de871d116b22d44a8426182d606bc058886f143e098450e890d13e1098627e85170f7a415c38e8261040b08143de4261916a09844c448b596ca278211ac9e1046a2872444c4350f451cde452892107cd1ca63de8a5a8b9313f419e88b08a2304545a98b4484d7270c84289b2835f2d0c058826b035e14442e4850911121fec32c865f168e1ca421289f3251626f2394c5190a2e12ac1ae45c9917e29742128a2712c612ac51285c90e6e2db2348c33303ee032c46f45ab83ee1a42288c1af04d62d0c05885110f8e1be42d584250dc627ca2d5c88911fe1f1c37c85ab0dc621a44da45ab8f7a415c5a545118f8e1be43de90570a2214243fd86590cbe2d1c57f86e30a5726d430789f28a23144421289f3144a289c49392508a231ef482b851111fe22fc57f85ab11a22b7a288c7c70df222fc97280cb176622d20d7c1af0a5614440588889166906be2958511168602c43de905721a626dc19980cb20ee16fc3568321035e2772295c0b10a2209ac2958a070956269c28a452b93da281c3dd880d23be28243de90570be21ca45ad426b968602c4135852b16ba205c0688a5d084a289c19e85c9937a17240d7867f13c52d7613580b1102e2d742128a27124e258a5aec5190a2e13f452f45ab9c92333c4e2452b96be09ac5a18511016203445ae89b7093a12a44fe85ab087213cc0d789a10a5628044ee842525d52d7e1358511140e12ac5aec0b1102e493428a426b84d61f1c37c87bd20ae2d0c058881701a224dc5324a97867a28ca109c8bd138503461a58151066607dc065869120ee092c068821284d72d0c288826b016124860ff824684d71ef482b826b03470d2c0a890d3136e0ccc0fb87d903461a443eb817d12422a5a135c7bd20ae09ac5add0d3136d2d5e08a8b53821e2d3e07180e5003d09ae1a5815103ee1f64348821304ca2272068c0d101c603941354049800201225a6d0d315252d2e3ec85bf24e1092e1a58151066607dc06587d90fae237c1254b4782fa1f625a2c34b049249540e080509687144471c4b4185aa3aca598c7bd0f8e2cc437c88bf25452cd692688a71401) (ReplayFast.packedGroup 6 0x51e09b8109016602c40a3876f0eca296c52988610a2a12a42d28b24828f0614367891f13a613e425085150f761e5c4e883e1084a1b8c4e491290b4a177445189cc826f02c409b814709f212844338514829303ac3ae414790c2051c255860f1441051e3c88b38826f04dc154810901623db44df84f90a2a1ef43c9905704d6084c4de833105e2327c1f084250c261d7c08b8146826f04dc08482a9016602c425084f90a2a1ef482b833302a21a8c14b81490efe23ca09bc2a9021202cc058886103261dbc3b281368327218419981510d460de41e4814983ee0d3c2d5869101a2052438985f12416091c3e78193034a182c15e81bd01c6007c1378b468793217445e8ad886f30cec29f92e507920de42e443c98676218445e437994e613bc57642df8bda008a154c8a102110a5e27c84a10333248c28a41858d9e17c42d38c4718d904260c2810901620a5c5014185833204240c2816b016602c436b84a1106204cc57984251df204942954185821202c40b58861030a229c3de871d0a762552130c3b1090506661308109033205ac14bc4f90942181a130c19902d602c45014199821202c40cc84f9094214543de90570da225ca0d6c7730ca2311c2c685e9105d06660cc8a5b030906663688954830b2a8c21b898c826f296c4238514821304243bf8136828f10d40c24137826e04240a38e3882931a8c1a78c3f03ee0cbc3e7920b01c6153c01c8c89116d051e0b580b3016206b40a384a109f214543df871701660d2419786d71e9a0b6c6638149024a06620a4c0b10266128476d8ecb029207541bc8ef8833327240588133094213e428a87bd20ae0cbc4a589f3133e1094562925d127e16fc0cd819903b6088438487830722023446e4147816602c40d680b301620d2419786d71e9a0b6c66389f513a628844d4842503563e42084c137016204240a38a03019613e425085150f7e1c5c19984f302d2041460289ec828f13dc0a34109821202cc05881ad83ee0cac1a486a30be21b5c3ce887d0d8e1e9c15e8712821305ac09b80b10166098425084f90a2a1ef438e88ed094213e428a87bf0e2e109453786d70f7a415c38e87bb0eaa0d2453c8a7d0d5a16fc2e085c5021214c41e48cc7127e10a410f4109842e18544ed8949024a18e4916810916b20aa408380af035909860b5886104c2229c5104137826e1dfc71c8137106202ca0a3c2df0e3a1ca458a4137816602c414b816b14060ccc06583f70ca213e425085150f7e1c5c3dd8797188e1b3c2ee813702d204140a38a0107c2109420e847708ea349c3d143f789f2128428a87bd20ae227214bc0b301620a5a18bc6cf212d0a5e1fb84f7062e0a5a27bc4f9094214543de871d14890a5e27c84a10a2a1ef438e829709f2128428a87bd0e3a14c419584f90a2a1ef436b91d320ae1c7453c86ad042e252427b815e8a6325645b289e889ef49740558429a2de1c221fbc26110c214544538847162a0c5e195881a84c31ef438e826085bf26045b28ae2830b13cc0b483f708d102ce0c28429016602c418b82df145a13e425085150f8e1be44e2891b13f50b7e3bf88bf05be13e42508025062a27aa16fcaef25aa0b7a18bc185085202cc05884f70a62155455592d5062e1ecc4588443167d14c605880b30852061427b85310aab13e425085150f7a415c532453189ee2aac57787b30aaa4b9227bc4f709f2128428a87c70df214c427780d113b214fc4d7453181a213dc27c84a10a2a1f1c37c89eb0a33191497244f781964b543d982df17662bba277c0cb05a6064483584ef03f2043404581bf24310b7e972876f0eca229c59d4185885202cc058818505be13e425085150f7a1c742148a6685bf15c44ca418585be13dc0c284f90942256c18c85150f7a0cbc0128751157907663f28514830b13dc1978995109a2c1c18c8ca7218e1da405590570d5a06142df907715b5061618c8ca70ed21c7482781050ede1d943b6873d20ae112446a86ad0c26249428c85bf167e05043e691ed14ea061412981d889ef13dc27c84a10a2a1ef438e8531067223644be44f7909a13da16fc6e9145a256c27c84a10a2a1ef416f832f0ea2276216fc2a10a2a1f1c37c853f06761ef482b8273040622ac16f88bd132d1ba637484f9094214543de86ff084a23544c846ff894229aa374caef132a2d9438e87bd14b62cea298c5150f8e1be497290e712f113de5778a37132910a605984f70851145e37487b0885310a405980b109fa24dc3b4876f20ae1d9445381a2885310a405980b109ee13f449b87690ede1d944b185170efe025c29884a911aa20822e4c6e3160a169c52a453191aa264a214c0b3016210a427bc4a1199d10a627b84250b922ba427b84290a6213f418a91fb21e21da42ee90570dfe434c2d28a988dff0cf406583150cfe32ac2df83ed0c02087c34d85a722de37b22e4c33d09fa0d4428686df0b9222f457645c9867a13f418a90f10bba1bfc33f44f7867a13f494b8517258215d43de87c720ae1be48fd88e9063622f437186ad09ee1aaa298c8790b921fac2988429109221e4298833d0fa225d2424c33d146e20862d289848fd72bb451c89928a6321e427e92970a2e4b043de87c70aea1c7482b86f923f625d4474904f02be2b14898810707d617042e286050a61164631685908f2b0fc4698455190d2)) (q (ReplayFast.packedGroup 6 0x15c6912801e8ad70414950455181ca2ea2054c1fd01c60f9406080a888a313e443041bb811606ec03e42f5a246235a13cc4cf242108064428d8e838b4aec46341b78bde071207bc111003d034e89b81b6818707dc1978c88816315c408480b10186034c36d878e81a700942b881090162030c16e84a1065211b409980d30db615ac1008279129626d407b89fa84f3294c3b287bd067e09ac09289c512b6302c0fa832514f6097417a42018db60b7419487c1215d034e44f80c3804a0ca42a8826505a2030c5c1845101a5030e2a882d104ca0094194846d1062030c069ca530f7a29ec13c895a818720c41688265065205445d9811701a63084061906100021c0c100853d237a245c40f87c288a31b5c2d580cf177e114457d85ed0b5915462368025094214342e08a530f7a1efc3798553129615444ac45c993f209ac51945518c7219ea221c44302e106963bf8170816302c42b881a50aa24b540b58025035e15ae2e488428aa305ac44f8861035d11460678850835f25542288024834b04242b880b10b82255401289bf065206bc96a845105ba1b6c31383690602448c0d244518a1a11442a990ea835f0d2436b85ab106226a4663856b13e9050e6638f70816302c41f481ae816315c40a186db01620b741948839060217242ce86270b4e231a277c6010997165404941438ae20424058816b09de050c51989590fc22a84112856e828713bc0b584ab016223fc28a87bb0f7a203426585510686335c2b78a7f0c6218bc2ef814312a515464e2895b0bae1afc2a844cb91fe14543de90570e3a1eec406832525c61ab430985f724a229fc4a984cb13e517de0588a2712b642d44608a15084e2c8c7e444ef81620d2436b8aa50a1216ac66384ef219e1b24147862d0ba6167c55085650ac6102405580ef0bee28944d68a13084e23ba2fbc67b0fe61fe438e87650a2a13ec4c792e1137916ae19485aa8927425424944ef865e47d40678afb09dd172618182f723e911a62ce8022834718f430d4109938e11a42b88025065204244ec84fd02d6251c27881a30b8b294c2e2851482131b6c16e824d0212274c4e481331805068e3de81a31486274c13589c88b8b2c043f089d28b831d3401244698ae2275c0b58469128e12ac19489d909fa0f3c28a87d5139111a60b589470dae12ac012850d13a213ec28a84f10f7a1c7482b85531e1644c49198439020a184c234828e8b570b6c7a64571804a1d3471c4469871a11a22a9c4f10e3a415c7858b59226215c45624323895224ca0d2cf652589057682b84c0828713f428a87bd20ae3e540a783270b361aac0a1855281ef0d0c0fa8323029e230c7ca8cd70b361eec3de87c70bbe190c2e3875b0e3a050c0d280f702b916362d3853a8ae302ac08286130b7e102c61588448aab064418f4551865e2efc8fa81fb0a81114624e84d108a115362548b268a8316042fb44c18982208a29fc64b2301084e27c8339042514ee06785d7106d14c6330865b0a57024c23c427784be0cfc13b4517839a48bc48c4479881242f41c68478883b01c485c81b087ef013c1c8419393820fdc4f34091801a064a046c091011a007a1d5c41d07562cf227bc5810b5913be18181fb0a9909fe005811a81bb09fc06e448381c6495223ac8b306f5116e0998ee4885309541288a4a87c30dec1f0442596521022153c2a70d6d107625184a516590fde0c389aa87c31024205838f07ca007a167c31304720b3a0bdd1ab059d05e60bc817b0eb50f262f886930c9a2f7a1d6c1331db50e663ed8670872f13ac23243798072087a178c32714690af628386d5069a260c365865b0cc217a424d8022856f0d344c186cb0cb619842f488fc852f06044c1426f84ca0a720c9c00b01cd052e7f18df507de3fca0a3c619080902ce0a38b64804b064c012814b0166294c3e386f913fe1b8c4f8402584de009444f809a84df02c4059814b1432294c3df86f313e2287431c928e804b09bc0a580b1016628644f0816b13fe243401241d9824a27c2012c4a109f20c5401241bd8a660af20a5c2f1037a052c0a8809b066238d405980b1021228644ff8a1d06360a5c2f88bb301d6092492481c10d7602f415b81da837b026c05980b105e2286425084f9037a1944367869313c2273c4ff832103b10bc60b5814a837b06f44f042bd8bda116a154c397073221b20a5c14b1c710a5e27c89ff12c222c20a5c0b10166286413782d104ca0ca4529814b0f7909be05880b314322344529426b89420d0432188b8846b156410f409b8166287c04d833d09fa02cc0588a19042712841bb409b813602cc0b589fe837b085c50e409b813602cc058831b037a261c4c584f909420cf401241bd9432287c2508020834b0d0c66b87630c7618fc28b409b832602cc04d8a5312a21eec3de880d0e3a22d44ff8a1f0652068c51d89f083470b5441d409b832602cc1d6809b11be287a04dc0b301624b5411a89510f1e099452987bd0a1a026c36f4193816202cc50c4185a25215045428778828f042c859410d821a05a209bc12513d904263288c470bd217b441740b3816202cc0848137028e06143b4876f20ae1d9452d8a53034506160c284f90942294c3de90570d9e0c6c37190d30a5626f432884250d2643a42a8418590c21b8c0c2883d0be2109462388691515061618d885d06ad) (q (ReplayFast.packedGroup 6 0x1c9440687bd101629fc28a81ad09822a720aec19d0286025c4a98959064616944a74097833a02c40b5815d13ba025c4f485a50333277c19189e282bb0094066816b033a0d0c27e8321028605740cc867f095243c42df85e3185628320aeca01140e29fc191881102ba27f20cec0b1004a000c4f588ff033a256c2298b65145a1c743f087bd158e14520cec00311fe02c44f5802502d6282428c8199145a2b1c046c0cd0119050e27e86f0800703dc00141378d9e1332001c003004a00840a185df026e27944f489e3102e12ac27d89db06720dda0a1c021000627940a1888d13d1050e0018109026e0cec45e84fb13c504de001814313b9000e10b8025049a067409b85df00061694228885d06ee12a4507424d833a009412680038c9e14240a886a308721c6425a849107c60f94462800300a2162c95487b6849b050c09b8a028347459484c408da1b20f94046419d833a068c12682e1067224a440b89f885c3009419083570ed2415c355835d0c260ddc85a8aa0849b050c50341a3833a0084515419d8956421440487650a2a13ec30c8143140218bc224833b03462742046d10509660e240ce808d110e014210bc1431c7106b61ae8b390a2a1f842a6414382d6102c12680f70dae0d240128021035a177c2c685a7081a331c0a1821712e2259c170895e842f26a410b8a81106a2aea205c0f70dae102c46784df0042279226fc6d7119e008426f440b89f2050e36b8025037a00841a489b313ca4484205814289f3008427c84df89be255227cc6d7004a06f41a491210a12102c2a586c9018e178431687f489bf204c51544cd8b4e0612165c5870595128626684d722de187c231440ba466168414743ff914a13a218bc8990abe1802135c0ed0011085e4d489bf030e093c78381ab13e9084e17c92de837b0cac31d91f5019e175c18f873903f6315c1b486690c61024e0498c56804304dc07b81bd02d6277401281bd09ea033409b84a109f214543de9057004203dc1098c9f24e2276c30985bf069a078c62b840b071a137c1f185310e1e0b7c36641bd826e008407b8025037a085c36785df0b1a27744d98349035a169c0a141bd826e128427c85150f7a1c7401080f7004a11b428682131292276c5ac80ab037a154a010c13701ee00840b589dd094203dc18d85cb13d5008609b80f7042e00844f58137094213e428a87bd20ae1c7407b802504d627744a48a7913b61b6c5ac9131158a216430985bf13660bcc460820f16523c9a010c4a101ee27ac0108948842f04dc25084f90a2a1ef407b802508da14342a98948826f128401284f908da09cc190856f0b8e03340b585150f7a1f1c82b86f90d5a16fc62b82170d9e177c2c685a7062e0b8c09983ff026e3b921ffc99b05d9085e01285c709ea033419084a109f214543de90570d5a16fc20583e318ae078c10b856f02d6281c25084f90a2a1f1c37c821704264b944fc8929071a17c41ff45c78ade0c8413984a1004a13e422982170a2a1ef482b86ad0b7e38e436b86010be225642d3858d018e17dc4a2456f864209cc250802509f2085c28a87bd0f8e415c37c86ad0b7e15bc066816b0c7e28cc28c84d30c962a4c26085c70c79192e26982ed138a0954321c5a7135d146625084f90a2a1f1c37c8519141118fe25084f90a2a1f1c37c856f06421ef482b86ad0b7e00940b580cd042e09cc8fd8a071402163426089b713fa109c31ec721123115be19084a109f214543de90570d56184c35685bf042e114c31e89590db618042ce895b0bba128427c85150f76203413586b30ade252c31689471e5e05ca31ec45312b6128427c85150f8e1be422991fb129906f63678c47062e19440de85e918ae0d7c7978092867f224c561833f15f118ee2d4853a8c6315045df462fa5ca186e82e908487c313c41f0460f869648fa2dec59d0b7906ee07281ba8a7b00fc88a40c78a761032061c0c7018506f629e81bc8be714cc2f9460b82122aca058c273016116f62fe85bc860f0bfc18346078e4207320a1c99d13b604240d5824f028517de4a4894705c2250a2f0cac9135a275c2f089f8898f131c6f2820d1ba9131e7af84c71f9517860d58f128bbf1b3c2f886930c8e13ba2e4c88905e1171e5878427163117062f886cf0ae2157c43d4517830e145a2bac5bf00aa0aaa2b8c5f10d9e18021e7c445055506be03890f281ef143413980b101ee00940d2832f03ee0d1c10c80cf256e23ea07bc0250e9a03da0d1c4fb08a2205c4f940f79c7205ac13980b1024603dc25084ab154225643f08a2a81ef09cc05883290246068c132883105a202a41e788730a2a06bc3dd87bd101a415c53d8959128a256c97187b50c261774377912321c603da1e7c273016202a4168883104ca0ca447f85150f7a415c53d894525c6184c37791230222226c2b841a384e602c4091850d034617c436b886f08a24bb428a862d0f7a1efc2a986f3251e25620d1c2730162048c28681a310e614543de81af0aa617244a583cf12b5068e13980b1024623fc28a87bb0f7a20343cb90570b8227e451989c3110625641a092e3158a3e5445c85c70b8615d40d145c1a0ae1c7447f85c112b6271456291310c2617da2e0d0570e3a11b48ef894b136a215c4f987e11e162d64562913113de041c05585bf0b8e170c30a8427217a0f7c92c85e1121d) (ReplayFast.packedGroup 6 0x3e400085fd249203b40f885930b4219740a681a6820317f491540f9865603e407580e3033a421a050c1cf040645aa016c16f000213f401682d90a8e0282063c6531a2a07442a440a182de05ac28b402d82de05ac28b816f005a1b6c2a3816f000213f2016c16f005a1b0c000881922d612ac27e9167085d00b6000834b02d617f440c816f06d20be416381b9048210bc01684ab0142459c08c40a982863772050c375033d00b6054834b0bfa0da417c82c70482070c0dc82c905fe0bf40b7881904720fd400085eb0be2031c278882f07fa1034078845906f6068c88281010712028498184b31ab60734794802d1cf512ce25981d7041636340f186330add10360dc823907ea03bc20685f918550ff61a5800104720fd42fe836905f20b1c0dc81c3048217ac41785f101520b2417f82fd02de0ff40d180f1081b02542fc853c83471164064837b1136040428584c303450ff61a5800104720fd42fe836905f20b1c0dc80c705920e242fc83e1185603ec07793031aea3e7c7448fa3005b00b430f43f58696481a1bad127008603c211cc23921f1046626f840d086e1332000c78f0bfa00043e181c30232245a000c001058619dc2fe878e80031e3c168834b1b9217f413282d1000204642c4866521c64462000c3750b060ca4132837505a20a64304908900020d2c44c83fd0ce215448c9437586520b4483080010f86245c0e081c306ea1c0c11c811984ca0b44871832906960fd413282d121c60d2c24191190232226a33bc26505a2438c194834b090619dc0e1867103b629a2338c26506960fd60009061053242241ba8621113105ee1a5817a809f013c1fa46698af23c6a027c789009e4162170cfe71dbe04fc6c14217842e0c541a182e0842f0cf419d82168ca71dd47b8464f9dc2361409f8fec83030604163426f865e09ba326c29d04ca0ba2325c2e910d60baa321c14d059918fe7f08fef07de37ca0ecc1d9143118f65a4914f126118ee187880282fb24b43b4905702f90aa61548fc125ea469c6a245c9829e1d9c2e487688c6318cc317c33d18e9188e1f5875e8967129c0c384b2861b129433c42959a9a3b8c0a08e7280030c3400082948b7b145c27e8547902613ea207c60103d615942a343cb85f233f20e9c003149106361fe85bc805f0ef401781d30d2e156c3c083cb0dfa1bec8548771031a2d44207913a8c3f0f0430f4003800630721d5c003075510a600184288c3f000c4b245f78006442a2fac00324fd178600192808bbf000c8eb45cb80062f922e3c003160517160018a828b37000c4ea442b800610aa219c003086510c60018430895f000c257458d80062bda2c5c003161115be0018aa68a9b000c514454b80062c6a28cc0031421145e00189568a2b000c50d450d800627da27ec00313cd13ee0018a2e89f3000c58944df80062a22266c00315cd13060018aea8967000c57844ab80062702254c0031521129e0018aac88a7000c538445180062942224c003148110be00189aa884f000c52b440d800625da205c003085d0dde0018b1686bb000c56b432380062b4218ac00315810bce0018a2285c3000c590424d800628c210ec0031665085e0018adc83c7000c55741ad902628e451941958baa06520cec5bf0baa015402441998cbe17d20c9c6a50d4e008a0bec1350c46327a0aec2f70ff9050e415820b041a373207bcf6922ae3e82058c0030325025e2fc84e2811b140c419402580062812010d2270d6d000e07b8097004a05f404d808d00060c9c0a184fd00421f844f189b313be12a421385150b364bec3de85bf0c261c7417980b116b10086010800313c9050e001815c81632ca443a408d800602344a4409b819e1a62001c08d012e026c24e8025016213c4268800309522d940858a390e4a30d44058613158a16fc0a1843908ca118451e804f023627f455080170db6180485385eb0ca6125a0a1c021141d000e01280b1013612742688003158d02c604d808d095202c44a741098d361f8a058c09b0b4a023425589588137042427e809b0212066405881ad068206740a141ad811a252a0cecf950bba0c842cd85bf1215066608484fd01360424058814305b213f404683210a2a1ef482b86ab0c26008436d926b12a9050e046814312b102c6084808d016105f60468e38816302c44a641098212000c5b2871d0f7a145427d8a2682130234001895a81371e6428a408d81ee023404d8109199e023407b815d800627aa084c16b011a03dc4ee409b895612a44f485a513bd02360ae83150006026c066802111fe023419e91fb0ece1da44069057243a18b41bb8b6d093a12a42df8823217a315c50791ad118a429a046c0970006026c01080cd09a603dc4e28a2d011a289c50a84a7084e28cc084864282bb05ac0ae84a902fa16944fe415d812e000c04d84d3064205740a180f70b3616fc066802103c62ca45038a03136e12d4263417d8006026c25584a9250a0234586415d82d6000c504404983ee0d2c3eb817303ee0d2c3eb9081038601240be821c8213073c28b40b1862a172a04bc003004a025c08489d909fa02c44a38b650e3a1ef42e240b18006025c4ec84fd004a05ac4e586450042274c0468b0106ed025e0588025033a025c0ae8949004227943f0819882bb02c404b8a79033a0094010815d028613f45b2871b0e3a))))) (q (q (q (ReplayFast.packedGroup 6 0x16c0e683230826133c790432386460e7a215c3a11ab202ec78e83bd23623c621d0c42b07b211ba1cec3a1073a1e1a237c4cd1e2d0f1e23783c6899b13340e6842b01da03bc7148dcb07de0c743bd8f18873b1ebc1e3431d80c2105418e839c899b11b4135446f8f5a0e020eec0bb1e3a11bc23881dd1e4910ae05d8f1d08563c641dc81cc8863141438c442b839a02ec78e83bf0c063c5a1eac2a506d50c8e87a843083bb0aec75740bb817635640ee84b104d5077605d8d5907b6133478c81dd1e2e0ecc0e641dd839a3c5405d8d590bca3c1c02283db099a3c640f781dd012a16040348f21049238a44028233064502ee05d81cc863b43d421540bb899a3c641dd83d51e2e131405d8f1f0aee0c7205dc3bb098a3c7c2fc8f21082610c487a80ba899b1dec0e68c251d5e0f4426644cf8bfa3c9a266cd59078204ec78b84571cf1119e159919c845b098c4a2421b8356021c6a4417982f2086c11682291d91086e70d822b1c4505e675f8ed70466387200cc265065e4adc0fb80c31c760d2c00c821a82b70c640ad414586561b6c16e812310b220e4181816f02d605142d38517085e119c8ee815d0b4a03bc0bc4467a3ea169448180870c4e119c3508105051617d467344c9877e361a14cc3bf1b5d05e6286859b085e021c66f4145893a1b6c195883902de05ac18082dd10b2169431384b502f20a642fa81050a2e3c2c38f8717028a021c21744afa0460ed480644ad8a2a12ac38a859a87630cbc110408987620222215c3b1085510ce1d8843288630ec4218438187620e021e3c3b1095d0e861d883a0873f0ec41cf439d87620e72056c3c70159021604280ac87870f0c0564423884602b2251c4ad01590f061e080ac8107020c05643c5878a02b21e4c4a301590ef61de80ac87770eec05643b9877202b21dbc3b701590ed61da80ac87670ecc05643178d9e0f22188c6d3062d06f6188863a83030d340c0409b813606f20bcc2db02f1040625a8100898b00c430f44b380be19a219fcabd067d06662848198859f0d2c16743c9869e0f2224ac0a50e6d11f636a893084bf3a9412f8dc084ff158c1fb4017802e09fa23dc39522e911260a69124877f0efc056444789fa28dc28b417b825a03940e0817a885310a42e28253089110968a4843911c5107e32484948347080c21280a8828f051c26486ab034620021bfc37f08e211bc76c440d8416155c11482570e8a1d0c38587710a591016768837f08e63efa1fec5bb09d104ae09581da875f023c045801e872b003c00b8094852b0a54414813d027e34fa1b8c8e106e204f40a08d52803b007400b80e686eb107c22e43719d4639d409f8d4286c70fc463343598bea3b4a192c39501590c5e00091290ee62a1442542bd9b063b7c09d8e9282af055c15e8dd10416381215ec209041a3d22154cb6502163cb2043c08701590a9e1558f0e842b18fc6f683ed1be1084623e84c508f50436198810c840302a4255417d888a1cc20a3c341054d02b6056814713f905e60c892fc828f05bc28c40ad82fa0dd419282010636284c0a3836306b21da482b871d0ece146428384eb0daa05b42728525129e053c5ac8f0b158a44c40bc81050066185c30a89b9141e02b42e1810705522832100c14704220804192421182fa285428c83170422141c06785d70a76057457d8d0d0b59084636a8c930a0e13ac29286a306a23eb417582e90c960af420f82150422111a1b1c33b06c5051e1d78317028e27321b1c3171399080618b851904020adc55b414786c60cec1288253028d0b5e2e785e90c010ade36a8507056d051e4dc8a130a3205b44a7814706360d441008a4d05ae27bc653876905d224ea100c51902da253c10089ef05af0dc415e42018a3205b44a7831b0daa0c5c1508ca7089e431c3b485bf01561c7492e8c851e1607ac2ac82d7020a03c480d820086c7284c18b817d0a322b2c19d825104a60c6c54d8a6302da253c0a3836315c90ebe0be8375942a165c28c4363859206443ac89ee864b05f450a431782fa2854270851885af098c28c42c985a615a20bec17d06360cf41ab87690a3205b4131894e82fb14640b6894f05921b644318a0f147214044ef819f13de0b5425f817c8593284c50781e9863609020cfc33d063628dc227840503d218bc0cf90f082cb05947b842af85f20bdc3f842a5899e3dd212fc3f307e23a7a120c5010c6108e619e928884633d141c841f38ada009c22583e30721070e0758bb2834f0bcc2cd8a7f0499068e31a834104be20343aa82310eb61ad4152859b03e648e20cdc5d5033618a48f6419f8c0a16bc32087e8833b01d4407411986360c9425441018872192430e88e6814f029c18940f99ad6247469a40a19a96082c6a3402d824a27ca000c16f000100860c988988003008401686570caa0dcc17d83f5075e0b6442c80f9000212ac21780b105e615340508f2b072a169428c4021800213f4010908509f50086190816b020200b43168801100e20343a9824d09f6145c17986190216140c01041018dae040440c802d0ca203e4000868122d610bc25584fd030e3ccc30c84fa82030d1c36b802d0cc2196c35182af0be20d8c43e831681f303e416b81b900020d1c1b4881905f20bec52788ad245603b40f88565034e0534482817281f30b5c1a3802d02020c2452781ff0372) (ReplayFast.packedGroup 6 0x415c3b38741087214243518171069a23e440b866302a213cc2ee85e90bda17ec27480c51766166c08b8479022a0f9c45282eb002a391463582ef03921d6c1178f68822f08e4475411588f2008c0ca851521a60afa05ec3510382093405e85fd02cd03160668db6817b070412685090a2602f43fd80c5019a032c25640c586a207041268513017a3d2c17b84f302ce2ecc0b482e5022a17fc0ae923d040102f61a881c1049a059c360865f0cb210e428486a302a213cc05e8117205e05840b1852b07f902f61a8843909e606d474482e505d20a0c3a680c5017a16a414440bd8916121c05e41b586a2070412684f302ce10e40e18bb305063ea47d181b5090e3e8420982f283870d440e0824d09e610e429d81c308ca08e6309906c8387122c24380bd1d9a03bc8ec40bd85ca0ba40e181db01de02f40f2807c82cf10e428486a31f5a4484649828302e203bc0b08167019a35fc74784e9028234746db8fd122e61b12119c59b04a212aa0f1d07b034d07061a886b106361b7c19e810d06ae1da482b84fb0466177430085bf089e1aa428b8619038613f20d4c253085d043618d810d05e6166c2f18232821b02340b8831b021a1774119410d849612ac1a5831b0bc249241248483085e070412a8569019a13d4078893d021a02c400f40f79f9235fc1dd92e91f81023601281a901ee05c40f1808d085d078e12a825309561f642cd408d82e20bcc12681a90636078c25587d9011a166a0f1c31b03c615b428a41e382e206a4066874d0346169c17241a98b7e143418d89150d5903de17980f70b4e1544012831b049a143439184fa81ef00940f191570aa20c6c17980f705d20d543b3880d047206a47e4869d0d0e44ac24b835884733f0434e86872256125c2fa8ed08353104c20886b9049903de0d48fa301ee104c20a8fa9025239120f1c1e31f46009418d855106a61d9c40682f3049a143411981a70a0618bc51d85dd082618b42a682491f420d84076848911524a320f1c17105c61dfc1718171004a04642a883530ed2415c3a6851503c608e4255421d8bea0eb20f1c1e321a608722dacdb9207e0eec818439f87660eec7f18d8f08aa115c1cf44f986ee108c27c4135826a21022d8d15308f103562eb884f01aa20b219dc3b31aa10ce62f0833b0672166c914850c8b2f0f141df8d5d03a235a22c9c4c701e626ea165c5ad09aa0b2a2c6c3c507720efc6c84381891e0e02239cef308e640d22c5c4ed07b20f6c29280ef09b2424a2c4c1e7032d15e625580b50a29114612784508adb434c2b6858d0472162a2b6c80b0df2329c012456984aa0d543b490570aaf434c28a428382e22ecc1724219865607dc10c8347050642c2070c1fb01c243e22a8c5e1004915263a786008a8f005c3448294862f0c5c2da85c08a7b0b5c16fc2df119514ee00188170b95101627584bd08ae111422a92b287fb029c1fe437f86fe101229ac4ed1ead12be3bd847588ea12bc1df83b9200911d681b9015076640a2200c40108e914b61f98519841e26ea285cfdd1fda0f0c6c243818702404a115c5af045615e42f3406780ce16c21dbc3b72016364c1de9000876f142c1e183b72041142e6ce83b51b4d13c6055810502b5137e7db85231f6511767a885231e8d109e1df83c11b72148c6d743f787ee11742998427002a4292267c64d05d508b682b90d3045913360ba820f128a02bc08386e088b70b9422d44a9895236ba259cef11dea0eec6aa44a9877640a2253c3b71ddd123e24783b30776366a247cda507824022237c34b00f647fc88d4467a29e47cc36640a7814e13a222cc3c1078a4052215c3350e5d10a62ab855d20190d8e7f88d8d07763fa210ac63f06c60852213c535071a0f9a1e3cda70f2a36ba1d0d03b20320f041d98db30ef640b21cfc1ed0535016602c8fb31f860f046be439d800205c2190c80d034d0c5621483150952093c21341478c6a18641908146870336b41db9026830f093c0c3432385ee46920c3c187003d0afe25384df10e2171214bc6d7122508ce126885f05e507762bb8413064504e60ae90808177158c964409fa0b204e41cb4089852e17a449540798e9229b202cc059078a0efc6bb40599af60f0c7d8405780ae35ec1de8fb880af0ee41e28d78808f10642bc84b304661fb200fc0bb1e3a0e846ac801f078a073200fc0470ce60e846ac80bb1e3a050409f8e791d5e3c5400f8f1900ae3c9433a82bf1e4e3c8c3c5912b06ce0a3439d8f070c560bac15081cf2275015e02380bb1e3a0e846ac813f1d5e3c5415d86731e4e0d9c2d482e8803f02ec78e83a11ab204fc75781411cf203ec78a801f1e4a123c15d904c803f0e846ac8c150d1a02ec78e8057028239e409f8eaf1e2a01e400f8dcb0056011c33986751e4e3c8c1e68367051a3c5c0e682eb07de073c1c090f70111015e1d08d5900ae01647578f0722563c52023c3a11ab2011c75780bb027e3c72023cf15013e011c78c846d03ba04ca04fc0471e3244ac783857f0742356402d80bb1e3a0e7c78b839d0785011e05d8f1d074235641cf8f170d1a305403c81cd028239e478a801f1b960fbc1e3401f81f6011c22c801f013e119c09743c78742356405d8f1d073e3c5c1e18079249e0e846ac80bb1e3a0e7c78b83c3006211b41e3439f88560f3478c8f1522563c1c2bf83a11ab2)) (q (ReplayFast.packedGroup 6 0xc16a8909000204dc1328c4b065e026c00f80bd00060254036806900de03848fa804d004102c604d800305aa242405e80d5012a0b3403686ec813702cc001801f0136110c046409b816602f400f8001062a000c367888d030a087200fc0bd0006007c04d86db069220e42f982d7065616741af817f0046432c14b8309012d026e05e8003003e0c440b58517064e1b6c1a488390bbe0004286859b09fa12ac058810b03ea09da00fc0030db602f406280030b4a038c043801f02d6145c8bd84fc803f000c36d80cd000202f4068811d05ce477407186010b4a14342cd81ab003e02cc04d88cb051610fc25a861d112e46e200fc0010b36000c0a282dd003e12aa071c0bd085d034605e842f01c60344001859d00061b6c05e850d10b21e3c0d084ab030e13f2071c0010b350346000859b0006033400080bd0542477409985f70b4a03441e4842f03563b0434f8ec681a3000c2ce85a5000202f4229835d01a217d409991dd0b8e086c076817881a300041ae80bd08a6000c36d88590f1e06842b781870981033600080bd0bba0334068842f0b3609342a6850d0356328c31240d18006033436d8001017a0d1442c837305b21e3c0b5851701a2038c2be814d0892460c25585a50d12190c94680bd0202042c0588e7a8203000405e84510c15038e1a2837305b2034432a816b0db61e3c3fb92ff0586151a068c2f904262a1416340cd800202f400180cd068a0dcc16c865705f2084c163812d0fed03362fc80030db602f42ce8595019a02cc19584e306120c0c2dc844106d2209c01186950c2102ce05e916b0165033600186db017a03160a282dd065220e41808627038902ce00080bd085e12ac27e81870b3500862a5837709f20c947f24001800600842b880010166048c046811302e102ce001859d0b4a000401085710166023432b817b214e031429f8172818b000c2ca859d004215c404686570c02043449a88eb235a0632059c4fd0042000c36d85a5017a05ac28b842f010e18042ce81730bd6000441382a922f6127408e8101092e005c9314001800600842b880bd000202342fa812302d613f42d2851722f602cc04383c908a500060018021019a15c400080d105aa0994062804d01c603941ce833105e9034600080250006000419c810901a2111a084c003004215c408c824d017a45ac59b90f10bba180421784ab021213f2066c021021a17ac0668002821b000c347860081ab169400140cd8bde0d7a010c0d5019a000c05e8317011a0d1c2df80550bf2216c18482fb0b3a1654345917f0041035600180cd017a0c5c04686db068e457417d85f910b5033600185bf018a0ce45b640c58002009205ec5a70005014629f8002809b0434126401f849e3da2001c04d003e014400183490dae031428b85ab090202f406685f10bd217b490680d50a1210e43f082710d9214dc2e9838d11162d2423c80ef0701035628685f50266166c76581ab085d033636b8297122248cc3008bd10f4213643cf40bd803e000c36b834909020ca406285170d46014405e82972466180443e854517a2060c2df85830bb60c4c25d868304f615aa05ec0c50a2e014428680bd0a2a10dc25540bd80a2007c0628517000603342f880bd0b3503362f685e90dae30d4082819b051e008c2fa81330c423c0a05ec003003e16ac2f88051241a17a424086d7018a145c28a80bd05e617dc21782710356167c2118f90817b0d2427d842f017a06ac31686390cea3b2c364854d090a3e5a00fc24d00a2023427d850d05e60d048f488110e3a051c27e80d50a2e177c5ac80ab003e4adc10c8051011a14341a082f309f647a44089057028e13f406a85170bbe007c56285bf06521c745ac80ab044207ec49d83670199007e38e8b590956007c2bc40d580a205ac046401f864e0ca438e905716b22b1405585bf081223041078207003e1d2c3e5825d05b629ea066c5410c0102f616d8367085e06ac2738f9111aa1d5a028c003019a05ac28b82d1065202f4132800114f60142066c4fd018a145c05e8003000213ec0f19072818b05ac00140bd800605ac41885bc80a320440d3404d800605ac2de4003804a07041268003069e17c4026851300a202f428a84ab21a6202c37c82ed04aa10bc3d28149249102f618d85cb06ae1da482b80c480a313cc84d8b570de901361a88171000601441a881c1049a03343a684d3017a0354298813305ca043c5e88dc5223e12ac0d182091d6249ec594804d1e1903560e0824d0006033434987fb0bfe315a05ec74d019a17c408e85f50a6214443ae87b70f4a0aba001c05106360d440e0824d00060d5c3b480bd0aa6145c066874d01aa08cc087811509b2315c86c84c3075617fc7e841158a620d3436685fd0d91043e2fa813305ca3b3206ac74d019a2e444298a950bae213c06a88c9243e21540ae830903f2130c1d58467021e0ebc078841d12ba3cf425981810be902f61a8831b00060d5c3b4905709f612b484281a509f9014618d81c1049a142429d843906ae1da482b80bd0a2613cc08a80510a2a434c93885bf0956032c19981bd044101460e0824d0a120544351843909e613a41f280cd0e9a0f8c11986f501aa20fc90f805108ae150c46241158a1206643fd8659168e0314066852a818b155c25540bd817a0d440e0824d02ce0c6c29d83570ed2) (q (ReplayFast.packedGroup 6 0xcc05890ad070a315c96c81151f1617f4074903881630eec7e18e09206e083410f8998812317fc81d402ba04200ac25485ff205900ae7dd85bf01d6380c0158033016217f407180cb18ae42b48df8f470122021c113852681633eec0758e03041a16fc0158cdb0066158c8158601024203447c380c900e6161c0d380e7104a16b41138195039e149a053cda71afa36bc6d88d9f0b5e15dc209840b0f361f7411585e71ade089c4ae408580ae02140e680a7077a36ac6b6825b1b51029e8118d9d204a0e0c7c24085878a0ee407c8da31abe096c6d040598aba082407d40338292016401980c90741020e041811f01a5020e0bb86e7236d019e20a806104521fbc06f812522661e140334059806607e40c480ef01d6044c0f181150b0a17fc2fe81c12146390402c81cf0105016601981f901d6062408981150bfa03bc0f185ff214639040e08059107e2f8c0e18085037500ce0a48033039e02340f180ef09460f2409783bf076a380405380db0b2a02c489e8116814f078c07781f90bfe0344053847507e62cba097c1e301de07e41e484a30066073c026808d035207d41dc812f01a2029c512412f8226078c1ca8171030e1244035812f057602c20d4c3c90946073c0f181ab02e2036c071852f022e189c0c180170129036e0b881cf022e060c8d080b08067013401983bf0772036c0fc814909460f240fa81a902e206ae0688a2a8353078c0d48ee7027a02c474e81ef22c6005c071873e83532c2c0c140338066036e07780da831303bc97481e2806705240d480331c020ed46fc4033835603c4019806d03be079c0e69287012a00d410482270082095c3a287072152072c0c48e531d3e026408580b6835703b406dc14903c500ce07881ab1efa394c02f8033006a3a7c0e68f3d0ef602c202fc2290132017c06d81cd0412149c46d900d0bf2403a06dc2291c5e07b40218203059a095c77480db0e8506ae1da81ab039a38bc0f680430ef6080c1668f851cb63bbc04c822901b61d0c12b41ab806e0824866855d0e561cb43a390ab04ae0e1c1cd83f30bf212ba041c059010a06ac0f88f7f1b2a405c041804701d239540758dfa8357073420781aa83e30f046b78db1008e0a7c69c4085810a149a0e0d015033240da042c085007a36520ddc1cd1c663d8478880471ebd05262c280e3009a4ba408981370292048c0e080e10ac216b4851877b214e10940dd801723c60b4c0f841bb8382048c1498016835f06bc0dd4201824a25520e9ceed07663be20c5c137075103ee1f7867c81e73fdc1b840c98042013406481e3215a46fc13f85ff0052012c263821f13760f1c041808701e638240e68ea3206e062c266872681e712a41dd83f11c05032606480ed01de00843f385fd0e2217fc0e980f303be09247208acc819303b407780211f8640847048e6100c202643f385fd2016240481c841b01be1c3438587770bfe11d2053c0ed0bfa029c81089391cc1029e3f3804d01de02f4064801b03f6038410081c1024623d4096818d0872010489280fb05020a448f182c11136001405342018b0604b20fdc4a3145506d61e4871107920c9481041a9836a06a20fcc0b30812101c2ff84d9019507d609b80c903c6044c65d8cbd038204b4091818d087223d402080fb09320a0416083fc83c70edc2c683b703c636541d98d9e83c70edc1dd83c12005074e10f85928393088c77441c5886646ec5aa41c380b223bc2cb8d6282ab02cc0aa9074838310e40c14161831a163c0b041ab8a1606ac1e084c8835736041e28fde816306ac0e083b9016107067ee83b51fc906d60da83b9077e3eba0dacfb9076a3ec20d5cfe71fda0ecc7ef41a99f763f0c1d98fb28003162c00041a78a6a00020d2c4df000106861168000833710140004199884e00020cac45d000106369838000830f0f540004089811200020c2c36b0001060e35e8000830310c4000409f813e00020bfc397000105ee23e800082f30adc0004171854a00020b7c2310001013e027800082db1ee4000416b8c7a00020b4c6370001059e1b6800082c7098c000416186de00020a8c877000105262878000828f3f4c000414589c200020a0c2a3000104de2728000825b207400041238f12000208cd0590001045e9828000822b25b400041138a0a0002087c4b10001043625f8000821312f4000410189720002071c4eb0001038636a800081ab141c00040d18db20002066c6dd0001032e29280008193148400040c58a3e000205ec51d000102ce276800081630efc7ed409b8a36000204bc001019213b41bd87ab222d024e000850509ca1a14212408d82de0002034c00109d6223a028c0010126127a026c16d0001009619680251a32355a012c141027e39da010c5230001007e77284711fd5000e33788f080030084075801f02e2026c00080bd00060244012804d0c8e1dfc30e80512211009600f8001042e009418d914300020c82010c0210136007c1c94051a3060f2a010c001003e000c04d8051009a085c0108069088e0092034c09b019601a42df8025017a00042cd81a903a501a601082350135014602880210136007c05e8003011a1b3c16b859d02fe01348bf82f906020c2404b86c6809b1b3c2ce853c8043026c00f80030042023436782d70b3a05fc59582de804303540104025803e0092010c0b10136) (ReplayFast.packedGroup 6 0x3be47338e0d013200dc041402b81de03b4046917d05d600ac1358df11c9a3f747f282b11ee501460a68ea6808b01bc0c540118212115c08791bf029a01142b383a70021013e04d8021071a1114086810901c616b42c086010b7e0fe402a87608023115c22a810d021e0424856804d0176158c8df8029029a011415e83bb1a9a34fc6c58d5b1a560b2c027806508ee156c13a8011002a0762027c563233613541b1404b85fa0a72023cfbd07663ed2019c3ed038900ae1758fa2800f011c01583bb077a40dc0038032808f001c0159023078a12a4019c0210b6900ae0038da11b520ee425480211b7100560ba8107016a02bc375872d031d001e0038015004200ac6d483c3206d00ae1be8459053100560038199207d001e01990a3002a012c01580070b0a4ba48d8829f021e06041fd8047026e466c2fe81cf009e0f1409f8ef6809f3e4c7349043206e4c2c70740478202044c20f83e308d100ce974802b201a043c22c4015809600ac003800d25d2429c00a900d08b200cc1f385b7008d00361d3811307ee05bc006800b214a1ccc299844b009d012e66485630715011e806845900421802019c007018a0f5a015cd970ac6161401581b3072100ae059858516de001c97490a3053e044c6b88d3b021e06041fd8da90196024c69985fd233602646da81cf0ffd009e74583b31d19004e2c085f908f10046100897a801f0bac2ec82e88007000c00780330fce02cc2fc85fd0026032a007c003006601143be80ed0492003c8258011079206d472089d08023000c01980450efa03b41248011001e009c72089d2804f0924025809104f9004601980030fce03442778011009a169c23d8b2b0d1604d2008c03300061f9c00884d71ba6009c01580d10c3a13ba015c00301da02340088027008e003c06a904b00a201340154051800600cc022877d017a09f2025c3c909462b62023c033000601143be80ed0491009e008803300061f9c2fc801381de315a008c03300061f9c08a80ef002217fc13c40118066000c3f38dd3008a03b43be81150d1e17f4124808d009a003c8258046801f000c01981130fce23d421c80d7003606040088425258e0f8c0074011822623d4022815502c2226c84f40038022000c97480d10025000e00892e90006004a00ec04d011a281c4ee88131299004e03a903b1b660eec816400380224ba4019800301e2012c8df8563017a17f400d801d06f6004c0d781970491004e019800301e2012c8df80bd003600741bd85fd00224ba42b1804d011a004c0138047812239040a0802b80562b640da8ad28057274c0da896f15aa1bdc55f40278b0e06fc2d640138066000c078804b237e02f400d801d06f617f400892e901c63d6c099807d0b0e071c0f28141014a19ac0998013020a0a52009c0f1003a0fec00987c5089a3a5a00ec153087a4592009c56301e2012c026837b00fa161c011843b1656459408d8be0802300cc00180f101c63d6c02580ab009a02340898439026e006c2b191bf084a024c2fe916507f6160c0a0830502a60c3c02a87c50802009c2d6809d112a04640e78493020a00445e08cf11a0e011c6294011867e128c503815b12b1000e02d8002801f160c0134003806600ac009800f0022175c00885bf00aa000c00e804d01d600ac0098033001e01cc0538051071e015c352843b16560aac08d80bd0049015e019802b0026003c02b801100c6000c019856300460f242518599099629cc554824f15b1018e008802b002600cc2e6800e8023000c00e80eb0056004c019800f00e6029c028838f01b2069c1f0895d00a600440318057010a23bc1e283b901f207446af4063805638b40f580a48023000c019802b0026003c075801d07c209e40268073014e01441c7821f00c632140088f3d01490046071846500220a52031c01700d207ac14a4003811a0134075802b002600cc0078073014e01441c7856301b203945a781db0192117c07e910901a6018c06d85a30162000c09c8b28800702140e782e3000502c605380eb0056004c019800f00e601441c78b4f01ca032407e845f221200cc015800f099602c206dc0eb006600ac009800f071e2d3c03980a700a2039406480fd08be4424295402f9d7a3bcc7658d57181600bc78140d38b0e08dc11e819308f2174421540c9887a040c8e683010612091c2c3918f03ca0a52028c0e30066158c0388133223204c420e843d08ca03242c381b90b5a14fc02840c98c1e1a54058c3c903f5029e07180eb006600ac009800f00e6160c053807102664464098841d06960b0c21e824708ca07fc01340a78056004c1e484a3014a1a2c51540a58c9e0ee4170409f8f421a2c43f409189460f240d5407580ea0f141de902680eb36941dc8dac801f158c1c8827f001e053407983c50772350409e8d50802700cc2b180eb0226038c096818d0872160c0388193000a13a405281b10026003c1c7912f05820b0c24a40138226038c21c84e9014a01c444d81f30026027a015c05b00ea03240158db280eb016c01580eb00e601d42ff8db280eb0fa40d380a680e717f42fc8c57022900ae015805b80ea429a015c03300560eec7e1805b19e2075c0ea81cd1f1601cc412405b80560eec0758e09012202c402d81e51fd9016e1dd8fc3206e016c7c580e9207217f481d40b1877640dc7048fc300b6)))) (q (q (ReplayFast.packedGroup 6 0x16840448047026e059c00ac133006e00b4008804108ae07ac00a402d805a2882020c1eb1a9900d60268953008200d40a28037002e04dc0078179000a22ec2a440418066005c013c137004d00d64bf803516322c4401b849d006619cc00b8137001e2c54409843715c22a340bc8af5134618e43f9867a806b005c09b808d0d6200d201bc017026e02340018047006b009c019c05f1449005e0688a2501c2033400b8027944228040f48a26802f009c01080170005009e0668a00802f011c513833d06360d5c3b480cd0b4a058c0208952800b005c007802703de00cc2c0800f0b42064c04d810901c60012019c017001e17f401381ef02120e0400b810925d1009e00b810925d200cc2c08017001e16840c9809b021217f407185f9004e00d4002d1bf01761114005800507fe03c2013c7e70ab2079c07780ed0012087c0118037004e404c0298fc8806700cc00b800f0bf2066c0ed8051011607b4077837900c500de303820b006d014600b819b001e04242fe804d006a01ec7cc83a924322982019c5f90bfa005c084800f184a16840a6839107023aec07780ed0012087c01180271c1a14b4809402780a237fc1d98e06804740fc81883b32039005e2fe808d01c6017c2c0800302e2032c2d4859f09b6137400b803305d20994013919f05662cac01185b906264674143817e804f005c02f85fd011a000c2d4803305d2099407180cb09ba136c2cf804702e201342c08065004a46241468285022e0f340338bfb059e008c01385b9055a01a406389a5147e10dc4af406984ca0b3c013808d252a0dfa033c2b90cce0ad48a9823b03fa01f41b2406581c60f6439f8462806700cc00185fd1fe622447fa83d907a603bc076801f02963fac18e8e4e8067005c2fe80e30196136c00185a9008e013402f8133091a00cc91a8b0b223203c403b92db096e454c29c8ff31ffe393c4838feb082a01e2019c00302e200ca00bc0030b5217f40b8808d009a017c1758017089200ce0c183d908d5005e2fe808d000616a402f82eb02e2005c0c183d90529005e2fe808d00be000c2d482eb01c6032c250804d0bf2005c3d48033022e0f6444840338006117c1ee80ed00123fe47f980331fc5018e054806280bf04342d2800280bb04247ad405b8826106c726405781c2035404491850fb6444c336817a809f100c515404781c203540a8404387d61722020ca01144a0cf418d83570ed2415c8428c9f13c6184c0b6402b9dc23b7c1d98edc8023004477484a71aa5004600883bb07823b9a014c1d31de5009e2c0826c802b159c1dd82bc80230cec6a7400f801e013c01380ed0212043c321800f0022102400a8021011a043424e855f0bf220fc2d684d50b0e092494a8fc902ca016c7e04027802a008401a4015802200840878109123a01140784011821e042497480ef004204241c0804f001f04240108015002203bc8e8800f076637fc084810d002a0044087864301da03bc8e88047008609ac00783b3004e3b3c70f8209082a015c761857f03a23ce2013c10900420054008810f01da03bc82591d1008e00a4020804304d6003c1d98e5902120ecc0ba810d082a026401580270412019c74280578b0e16b424d89bc8057026420a806501ea0372007c10f0022011c021826b02ea010401481090042474482580ef01da190c03f8015021a1274015800f1dce02b47288df71d3a01743c6809901ea415c37087050e4e02e405b873507e20564357400f82120434010801101de043c82580470086023400a8643005609ac02f800f00d211fc13982ea8057080c0ab855f0055003e086808d021e005408480110c8603bc010904b00be01a417591d1008e096400583ed07de015c5cb800f0abe161c755802a80d30044023804302124744087904b01de190c08682cb0936157c0ab8063842a26ea02fc2e91dbe37bc1f781d8808f0044084809500da00848e8810f209603bc0768015011a043424e8047093616b42c081b700be0ecc02d82a105d23f8a02fc06300be397a031c27d2012381c1f78acc80bf1064819405b876639640d28dff1f06105404c87ee808f042408680210056004404a806d021e00542af91d1209603bc0768643009a38b41358037008e015c10589bb084626f202bcdfd07663812023c20900a226ec4a283ef015e3e04775900500ce395a01bc037008e01461f88518806f377c1d98de0805713dc1cc860080230084046809b021a0424071802b08aa111422b90ad002202ec2b182eb05d2133c078826f05fa0bfc27488a50c0216cc2ed402b802a0084084848f0212043c97440158212043c9748021002a00ac01ac109070100ae00a8021021e042422b8051237d005608491d10212043c010904b01de03b43218395009a00d404a91630052010c135817500560de430384291376251412f810b031e1c9c7068015006e396c0328e20806f02bc0e483f3015e088c77b402b821a0424015855f032d00ae0848035012a043c8258643011a0434015800f821a04242af84d50b5a1f6c66589090606003a01ac021021a043c084806d006e412c07780ed0c0216042d68565093609ac30389bb253e014c6fc8e531efa00d40e8805e80a7014c2968e011b7a1f246ed4053a046398c3e48f8c806f0434084810f0c8603b4077802100a601b42af85f90b5a0e6c2b98f9102d2) (ReplayFast.packedGroup 6 0x240358ebb039a15747f98e19225600fc7c88e0d03a2082433e800d81da399a000c0ab06fa00041ed800900160ecc75d912b1f823e247a881d101da00aa000c0ed000240b42948e6c8003000c000817106fa003400a8182803f409c70383ef2011005609b8b0a801b061c50c800d08e2129400f80150d162872005cfeb07663f8a004c009008a002a004c029001604dc01380ed039e07b40778009002600ae80490271f82397c02c8e06805304dc0058025002f004c00b4025826e10b200bc02b03de3faa005c00b006a006c6d2400b8006002c00b84571d4d006e09b80128017002c00bc0350701002e1dd800d0006115c00583e90ac6043400d8885010e04ec5f48ea123362e1c04d81eb1d0e35140188e811f3217e470b840d000d002e8df800b026e04ec1d48ea0801b3be400b8eed001a0f3477980290fce042477d85a90022104c20a802511223c04712845f1e7a04a4017400d8052005c7768c0d181e1f9c0068d5707763bca014c0171dda00a401b8ef30776355c01581ef1dc900de0148035826e4ba2018c3cf0c0100a600b83891dd9005e00b802900060f4c00b80ef1b8e03b471285291de500a600b837d07b61dec01440179aae0f0401884c51dfe005c1e880371de602040ee8034806f0f447798a59006b17e478040179db6355c01883c1004a224479e8ebd0e0215740eb8dc701d6389413086fd211e005a019c8f701e1004e0268011064a02340098a02805b017c0098981163a2b8c30c88cc8027004c4aa401d80be000c007809b011e022c00e844508aa115c06b85a10b321f9c0f781ed0326499414d831f054e01340088325005a00cc4a28813155100ce14d81a2805b068c543401d805a03b400e402d8042000a00ec00301de003c0f7802d003a0042016c5f90812001200ec05b1ff5004e00980e10032003c2cc805f01aa0c641a8849d003a00cc0bd892b0d961684316866d066e00b422d8267009d00b619b8303005a017c02b862120d6064427892a4806717e4016c0e1000a180200ec01301c20064023800f0b32017c0a280d50b4201440448133003a28ac42e89f5102600ec22789e50ed215540ed871d137e0ebc46080f6803b004c06a80e10032011c00785a1011204cc02f816b002205141928fc11de6049402789c9102609444ed85551369004e02f8013146628ac2808019001e2a5c5198883035a067c4f489f90592270c102880d0d7248742c8822480270064009802106321b942df86010bba217c00840138632006424e805f013600840d689eb02a2003c00e87690ed61c7482b86f302be44c456280ab0c2616fc3008005002619ec0be8269148d0076371835713f6191413282d308de3fcc1cf8fea80330234019803513fe01344a68019086e26da00cc033011a00645018003008e2824016834113da0d0c4e581f707ea153c02f8137003a030c11f812b060d00660468033006a27fc0018047141200b41a089ed0686272c01b803913ba01344a685a9086e26dc197859f003100e630c908523b60c3201ac08d0066000c02684d1129900b6001808d006601344a684d1011a00cc01a8a03007220241ad808d006627fc026894d00be04dc00e92b116b202ac2ff84390226038c0164039811a00cc4ff80351406044c026894d0006011c504803700be41cc8988ac521a6277430985bf136e038c21c8119024604441788811007a03bc01c83a5118a061431685a900ee1ad435b89a1233e004420b88ae807b1f7c95b8375076100d604680330006011c50480370a02480c408871d20ae01344a6814f064e2b145ac80e305e2208c21a862313fd00ce026831b00820cf401b800301c6010c12083570ed200cc26890c70dca058c50c83eb007a1722019c037067a0c6c1ab876b0e2e1da482b8767101a09040018955022600cc0248053009600d4462405388720444095817f102a252a025c37b007206844a840498872038c64f80f10c2601fc2328461020a2edc0b04043806e0104026804306360cf430d83568087252449686f70ed2058c4f240418006011c020804d12b501060018047006e017c0d689eb09a2287c21b89c5065e01043b488d50ea249744ec8191135e058c1298a2d094a3f0a020c003008e017c0d689eb09a2287c21b89c50b3e0cbc18d8ca706ae27ec32282c9003300640fb80bf07ea153c024403780be01344ac8003008e02345038a971466134450e8037007b140c008403781c60c6c1ab88e500861b9201ac62d058a0042019c5a5009a0c6c19e803312b20d5c0b187688067013418d80eb02260cf41ab876920ae038c21c8163193e184c30c90b5129225440d092710b7e00b60de83b080570f64013c00f0005005e093803d0062359200ac473205900460468033002e009c01a804701aa005c01b8137001e059c2d0808900220c7c0f68014802300cc339801701aa00d401b800f0b42022400882e5026e04cc02381670d4626f4016802b17ea3b342228b2922ca0aac0a14011802e04dc01a80d5006e003c2d08089026616640238167006619cc35181db0aaa014c02089bd005a004422b804b08aa4a9433681468097004422b843b16561824306806300960912031c01108ae0a7417e82ab000e181c0ab83bb0141014606a86a301820142029c00f01aa1a8c07783af00a314ac21d81548083005c06a8037001e)) (q (ReplayFast.packedGroup 4 0x7b418f400580060084046800d0006043c00980010c02001c00280eb033a3f041068e06800b1804001800f021e001404d85630b32064c00080f1088a4594001810f002600d4676400d800600842b18003021e026c006808902660022006c003021e1804002838f013601340008563001e16640c98445001a0cd400a8173002e028c5a782431f99005e078916507f6025c182830f153d0056001810f0c0200142b1800d013601344a28001001e16640c98013088a115c00a80f122ca00d45ed810b13650036001810f0c02001422a809b0002158c00785990326111422b800d002a03c48b2830b05fa0a740f592d0802b03ac2d8400d8bba158c001800f0b32064c0878013088a026c071810d093a05cc0088b2b04d218b404f866b25a2293c0dc82fd0646047427480d907be26fc27f800b88420842000c01907b600240008027001a002c00a40018012009c00a837d001a0ecc01f8e07003e0002005c00906fa01ac70c800a802b00240138015026e005a00ac009004e003400a80ed20123964030841508161e6c872801d08da122c1d1857b203d0056004802707d21f9c00d9008801b00340129012801b00240138fc9021a005475d81cd01de3834006902706fa08241f987c900463e442af8588804f01ac0c54025804a006c81340159f92) (q (ReplayFast.packedGroup 2 0x16640c984450136038c00285bf00ba17fc2ba8055000200cc2744005811a158c001800f0b32064c087801308aa111404d80e308ae1274002804d0fa6001c00680f1256e087c0ae802101b213a485681eb03c22efc1ef80090bba004408e8071026604c407f802d058e13fc316800a801b033c96440078fce) (ReplayFast.packedGroup 1 0x2042400c400180064ba4000400380060084000848900110006001802100020e042b18003001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33011 : (runProg 6 (evenMask 217) (s33011,get4 s33011 0) p33011).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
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
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [14] [16, 32] 1 0 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5926 := (m.poolC false [43] [12, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [63] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6289 := (m.poolC false [10, 63] [12] 0 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 63] [12] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 63] [12] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [58, 63] [12] 0 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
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
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h15 h28 h46 h62 h64 h72 h76 h79 h80 h88 h103 h104 h106 h116 h120
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u52 := (R u116 Z2628 116)
  have u56 := (R u120 Z2840 120)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u126 := (R u62 Z3158 62)
  have good : Claims4 f s33011 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3873,(R Z7733 u104 104),(R u1 Z3 1)⟩,⟨Z1091,(R (R (R Z5260 u15 15) u79 79) u103 103),Z1091,Z1091⟩,⟨Z1968,Z6268,Z1968,Z1968⟩,⟨(R u120 (R (R Z2890 u88 88) u104 104) 120),(R Z7001 u104 104),(R u120 (R (R Z2890 u88 88) u104 104) 120),(R u120 (R (R Z2890 u88 88) u104 104) 120)⟩⟩,⟨⟨(R u12 Z149 12),(R (R Z4236 u15 15) u79 79),(R u12 Z149 12),(R u12 Z149 12)⟩,⟨Z1343,Z5425,Z1343,Z1343⟩,⟨Z2219,(R Z6474 u88 88),Z2219,Z2219⟩,⟨(R u116 Z3080 116),(R Z7214 u64 64),(R u116 Z3080 116),(R u116 Z3080 116)⟩⟩,⟨⟨(R u65 Z447 65),Z4520,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1489 93),(R Z5681 u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2394 45),(R (R Z6628 u64 64) u104 104),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3357,(R Z7394 u64 64),Z3357,Z3357⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5142,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1734 u42 42),Z6038,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u116 (R u113 Z2602 113) 116),(R Z6829 u28 28),(R u116 (R u113 Z2602 113) 116),(R u116 (R u113 Z2602 113) 116)⟩,⟨Z3642,Z7592,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4123 u15 15) u79 79),(R Z7769 u104 104),(R u65 Z30 65)⟩,⟨(R Z1145 u88 88),(R (R (R Z5286 u15 15) u79 79) u103 103),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2003,Z6366,Z2003,Z2003⟩,⟨(R u106 Z2982 106),(R Z7060 u104 104),(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4284 u103 103),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1360,Z5480,Z1360,Z1360⟩,⟨(R u12 Z2249 12),(R (R Z6504 u28 28) u104 104),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3101,(R Z7264 u64 64),Z3101,Z3101⟩⟩,⟨⟨(R u12 Z516 12),(R Z4590 u103 103),(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5746,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u80 Z2477 80),(R Z6700 u64 64),(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3455,(R Z7508 u88 88),Z3455,Z3455⟩⟩,⟨⟨Z931,(R (R Z5197 u15 15) u79 79),Z931,Z931⟩,⟨Z1789,Z6086,Z1789,Z1789⟩,⟨(R u120 (R u116 Z2667 116) 120),Z6851,(R u120 (R u116 Z2667 116) 120),(R u120 (R u116 Z2667 116) 120)⟩,⟨Z3696,(R (R Z7634 u28 28) u88 88),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4186,(R (R Z7814 u64 64) u104 104),(R u65 Z63 65)⟩,⟨Z1193,Z5322,Z1193,Z1193⟩,⟨(R u109 Z2122 109),(R Z6404 u88 88),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3017,Z7100,Z3017,Z3017⟩⟩,⟨⟨(R u72 Z277 72),(R Z4340 u103 103),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1405,Z5537,Z1405,Z1405⟩,⟨(R u106 Z2282 106),(R Z6540 u104 104),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3244,(R Z7321 u28 28),Z3244,Z3244⟩⟩,⟨⟨(R u12 Z580 12),Z4726,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u29 Z1566 29),Z5926,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2513 113),Z6755,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3536,Z7527,Z3536,Z3536⟩⟩,⟨⟨Z979,(R (R Z5217 u15 15) u79 79),Z979,Z979⟩,⟨Z1831,Z6142,Z1831,Z1831⟩,⟨(R u62 Z2742 62),(R Z6909 u104 104),(R u62 Z2742 62),(R u62 Z2742 62)⟩,⟨Z3761,(R (R Z7659 u64 64) u88 88),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4212 u15 15) u79 79),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u29 Z1266 29),Z5379,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u106 Z2183 106),Z6442,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨Z3043,(R Z7145 u104 104),Z3043,Z3043⟩⟩,⟨⟨(R (R Z325 u8 8) u15 15),Z4422,(R (R Z325 u8 8) u15 15),(R (R Z325 u8 8) u15 15)⟩,⟨Z1457,(R Z5600 u103 103),Z1457,Z1457⟩,⟨(R u109 Z2323 109),Z6584,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3317,(R (R Z7345 u28 28) u104 104),Z3317,Z3317⟩⟩,⟨⟨(R u80 Z708 80),Z5087,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u80 Z1642 80),Z5994,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u116 (R u113 Z2550 113) 116),(R Z6798 u104 104),(R u116 (R u113 Z2550 113) 116),(R u116 (R u113 Z2550 113) 116)⟩,⟨Z3595,Z7548,Z3595,Z3595⟩⟩,⟨⟨(R u116 Z1019 116),(R (R Z5238 u15 15) u79 79),(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u45 Z1873 45),Z6206,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2804,(R Z6973 u88 88),Z2804,Z2804⟩,⟨Z3823,(R Z7692 u28 28),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3878,(R Z7740 u64 64),(R u1 Z18 1)⟩,⟨Z1107,(R (R Z5267 u15 15) u79 79),Z1107,Z1107⟩,⟨(R Z1973 u104 104),Z6288,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u113 Z2921 113),(R Z7009 u104 104),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z164 u8 8),(R (R Z4244 u15 15) u79 79),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1347,Z5438,Z1347,Z1347⟩,⟨Z2224,(R Z6482 u88 88),Z2224,Z2224⟩,⟨(R u116 Z3086 116),(R (R Z7227 u28 28) u88 88),(R u116 Z3086 116),(R u116 Z3086 116)⟩⟩,⟨⟨(R u12 Z470 12),Z4534,(R u12 Z470 12),(R u12 Z470 12)⟩,⟨(R u93 Z1493 93),Z5701,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2420 109),Z6640,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3375,(R Z7490 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z904,Z5162,Z904,Z904⟩,⟨(R u106 Z1749 106),(R Z6054 u88 88),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u113 Z2612 113),(R Z6834 u28 28),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3649,(R Z7604 u64 64),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z35,Z4134,Z7777,Z35⟩,⟨Z1154,(R (R Z5298 u15 15) u79 79),Z1154,Z1154⟩,⟨Z2041,Z6376,Z2041,Z2041⟩,⟨(R u106 Z2992 106),(R Z7083 u88 88),(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨Z244,Z4310,Z244,Z244⟩,⟨(R Z1384 u28 28),Z5496,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u12 Z2260 12),(R Z6516 u28 28),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),(R Z7277 u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z538 u15 15),Z4604,(R Z538 u15 15),(R Z538 u15 15)⟩,⟨(R u93 Z1527 93),Z5774,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2491 49),(R Z6712 u64 64),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3489,(R Z7512 u28 28),Z3489,Z3489⟩⟩,⟨⟨Z936,(R (R Z5202 u15 15) u79 79),Z936,Z936⟩,⟨(R Z1813 u103 103),Z6114,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u120 (R u116 Z2673 116) 120),(R Z6858 u104 104),(R u120 (R u116 Z2673 116) 120),(R u120 (R u116 Z2673 116) 120)⟩,⟨Z3721,(R (R Z7639 u28 28) u88 88),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4195 u15 15) u79 79),Z7846,(R u65 Z67 65)⟩,⟨(R Z1197 u88 88),Z5334,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u106 Z2166 106),Z6412,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z3028,(R Z7111 u88 88),Z3028,Z3028⟩⟩,⟨⟨(R u72 Z286 72),Z4358,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1409,Z5545,Z1409,Z1409⟩,⟨(R u45 Z2305 45),Z6552,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3260,Z7328,Z3260,Z3260⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),(R (R Z5060 u15 15) u79 79),(R (R (R u12 Z590 12) u16 16) u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨(R u93 Z1583 93),Z5958,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2517 113),Z6766,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3550,Z7534,Z3550,Z3550⟩⟩,⟨⟨Z985,(R (R Z5223 u15 15) u79 79),Z985,Z985⟩,⟨(R Z1844 u52 52),(R Z6168 u64 64),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u62 Z2754 62),Z6946,(R u62 Z2754 62),(R u62 Z2754 62)⟩,⟨Z3765,(R (R (R Z7666 u64 64) u88 88) u104 104),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4216 u15 15) u79 79),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u93 Z1287 93),Z5389,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u106 Z2187 106),(R Z6448 u64 64),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨Z3047,Z7153,Z3047,Z3047⟩⟩,⟨⟨(R u72 Z380 72),Z4445,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R Z1464 u76 76),(R Z5626 u103 103),(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨(R u109 Z2328 109),Z6592,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3321,(R Z7354 u104 104),Z3321,Z3321⟩⟩,⟨⟨Z722,Z5101,Z722,Z722⟩,⟨(R Z1654 u88 88),Z6002,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2554 113),Z6808,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3615,(R (R Z7567 u28 28) u88 88),Z3615,Z3615⟩⟩,⟨⟨Z1029,(R (R Z5244 u15 15) u79 79),Z1029,Z1029⟩,⟨Z1924,(R Z6230 u64 64),Z1924,Z1924⟩,⟨(R u120 Z2815 120),(R Z6979 u88 88),(R u120 Z2815 120),(R u120 Z2815 120)⟩,⟨Z3847,(R Z7703 u28 28),Z3847,Z3847⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3882,(R Z7746 u104 104),(R u65 Z22 65)⟩,⟨Z1127,(R (R Z5272 u15 15) u79 79),Z1127,Z1127⟩,⟨Z1982,Z6350,Z1982,Z1982⟩,⟨Z2942,Z7029,Z2942,Z2942⟩⟩,⟨⟨(R u72 Z180 72),Z4254,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1352,Z5459,Z1352,Z1352⟩,⟨Z2236,(R (R Z6489 u64 64) u88 88),Z2236,Z2236⟩,⟨Z3090,(R Z7238 u28 28),Z3090,Z3090⟩⟩,⟨⟨(R u106 Z495 106),Z4553,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u93 Z1497 93),(R Z5717 u103 103),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R Z2456 u46 46) u64 64),Z6678,(R (R Z2456 u46 46) u64 64),(R (R Z2456 u46 46) u64 64)⟩,⟨Z3390,Z7494,Z3390,Z3390⟩⟩,⟨⟨Z920,(R Z5171 u103 103),Z920,Z920⟩,⟨Z1761,Z6062,Z1761,Z1761⟩,⟨(R u113 Z2616 113),Z6839,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3671,(R (R Z7611 u64 64) u104 104),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4148,(R Z7790 u64 64),(R u1 Z39 1)⟩,⟨Z1161,(R (R Z5306 u15 15) u79 79),Z1161,Z1161⟩,⟨(R (R Z2055 u8 8) u56 56),Z6388,(R (R Z2055 u8 8) u56 56),(R (R Z2055 u8 8) u56 56)⟩,⟨Z3004,(R Z7087 u104 104),Z3004,Z3004⟩⟩,⟨⟨Z264,Z4320,Z264,Z264⟩,⟨Z1391,Z5507,Z1391,Z1391⟩,⟨(R u106 Z2269 106),(R Z6524 u28 28),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3211,(R Z7309 u28 28),Z3211,Z3211⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),(R Z4628 u103 103),(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,⟨(R u93 Z1532 93),Z5804,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2505 49),Z6724,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3498,(R Z7517 u28 28),Z3498,Z3498⟩⟩,⟨⟨Z957,(R (R Z5208 u15 15) u79 79),Z957,Z957⟩,⟨Z1818,(R Z6124 u88 88),Z1818,Z1818⟩,⟨(R u113 Z2708 113),Z6865,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3733,(R (R Z7644 u88 88) u104 104),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4202 u15 15) u79 79),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1203,Z5347,Z1203,Z1203⟩,⟨(R u106 Z2174 106),(R Z6420 u104 104),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨Z3032,Z7128,Z3032,Z3032⟩⟩,⟨⟨Z290,Z4378,Z290,Z290⟩,⟨Z1440,(R Z5561 u103 103),Z1440,Z1440⟩,⟨(R u109 Z2315 109),Z6564,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3296,(R Z7334 u88 88),Z3296,Z3296⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z5064 u15 15) u79 79),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1606,Z5978,Z1606,Z1606⟩,⟨Z2522,Z6770,Z2522,Z2522⟩,⟨Z3564,(R Z7538 u64 64),Z3564,Z3564⟩⟩,⟨⟨Z990,(R (R (R Z5227 u15 15) u79 79) u103 103),Z990,Z990⟩,⟨(R u116 Z1852 116),(R Z6186 u88 88),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨Z2770,Z6950,Z2770,Z2770⟩,⟨Z3773,(R (R Z7672 u64 64) u88 88),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R (R Z4222 u15 15) u79 79) u103 103),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1304,Z5403,Z1304,Z1304⟩,⟨Z2198,(R Z6454 u88 88),Z2198,Z2198⟩,⟨Z3051,(R Z7169 u64 64),Z3051,Z3051⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),Z4458,(R (R (R u72 Z402 72) u88 88) u104 104),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨(R u29 Z1475 29),Z5644,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 (R u106 Z2360 106) 109),(R Z6602 u104 104),(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,⟨Z3331,Z7363,Z3331,Z3331⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u79 79) 80),Z5109,(R u80 (R (R Z826 u76 76) u79 79) 80),(R u80 (R (R Z826 u76 76) u79 79) 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6014,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2558 113),Z6813,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3619,(R (R Z7577 u64 64) u88 88),Z3619,Z3619⟩⟩,⟨⟨(R Z1036 u88 88),(R (R Z5249 u15 15) u79 79),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1940,(R Z6246 u88 88),Z1940,Z1940⟩,⟨(R u120 Z2822 120),(R (R Z6984 u28 28) u104 104),(R u120 Z2822 120),(R u120 Z2822 120)⟩,⟨Z3856,(R (R Z7710 u28 28) u104 104),Z3856,Z3856⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z3907 u15 15) u79 79),(R Z7753 u64 64),(R u65 Z26 65)⟩,⟨Z1140,(R (R Z5279 u15 15) u79 79),Z1140,Z1140⟩,⟨Z1987,(R Z6358 u28 28),Z1987,Z1987⟩,⟨(R u62 Z2959 62),Z7054,(R u62 Z2959 62),(R u62 Z2959 62)⟩⟩,⟨⟨(R u1 Z195 1),Z4270,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1356,Z5467,Z1356,Z1356⟩,⟨Z2240,(R Z6496 u28 28),Z2240,Z2240⟩,⟨(R u116 Z3095 116),(R Z7245 u28 28),(R u116 Z3095 116),(R u116 Z3095 116)⟩⟩,⟨⟨(R u106 Z505 106),Z4566,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u29 Z1503 29),(R Z5731 u103 103),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R (R (R Z2461 u16 16) u46 46) u64 64),(R Z6686 u64 64),(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R (R Z2461 u16 16) u46 46) u64 64)⟩,⟨Z3437,(R Z7503 u88 88),Z3437,Z3437⟩⟩,⟨⟨Z926,(R (R Z5193 u15 15) u79 79),Z926,Z926⟩,⟨Z1783,(R Z6070 u104 104),Z1783,Z1783⟩,⟨(R u120 (R u116 Z2661 116) 120),Z6844,(R u120 (R u116 Z2661 116) 120),(R u120 (R u116 Z2661 116) 120)⟩,⟨Z3684,Z7625,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4168,(R Z7799 u104 104),(R u1 Z43 1)⟩,⟨Z1187,Z5317,Z1187,Z1187⟩,⟨(R u109 (R u106 Z2110 106) 109),(R Z6397 u64 64),(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨Z3009,Z7092,Z3009,Z3009⟩⟩,⟨⟨(R Z270 u8 8),Z4333,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1395,(R Z5524 u103 103),Z1395,Z1395⟩,⟨Z2274,(R (R Z6532 u28 28) u64 64),Z2274,Z2274⟩,⟨(R (R Z3235 u61 61) u64 64),Z7313,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R Z564 u79 79),Z4676,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u29 Z1554 29),(R Z5825 u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2509 113),Z6741,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3505,Z7522,Z3505,Z3505⟩⟩,⟨⟨Z967,(R (R Z5212 u15 15) u79 79),Z967,Z967⟩,⟨Z1823,Z6132,Z1823,Z1823⟩,⟨(R u113 Z2720 113),(R Z6877 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3756,(R (R Z7652 u88 88) u104 104),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4206 u15 15) u79 79),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1226 u8 8) u56 56),Z5373,(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R u106 Z2178 106),Z6432,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨Z3037,(R Z7136 u64 64),Z3037,Z3037⟩⟩,⟨⟨Z300,Z4388,Z300,Z300⟩,⟨Z1446,Z5574,Z1446,Z1446⟩,⟨(R u109 Z2319 109),(R Z6572 u104 104),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u120 Z3307 120),(R Z7341 u88 88),(R u120 Z3307 120),(R u120 Z3307 120)⟩⟩,⟨⟨Z688,(R (R Z5070 u15 15) u79 79),Z688,Z688⟩,⟨(R (R Z1630 u16 16) u64 64),(R Z5986 u28 28),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u49 Z2530 49),(R Z6794 u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3575,(R Z7543 u104 104),Z3575,Z3575⟩⟩,⟨⟨(R Z1010 u28 28),(R (R Z5234 u15 15) u79 79),(R Z1010 u28 28),(R Z1010 u28 28)⟩,⟨(R u116 Z1860 116),Z6194,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2779,(R Z6958 u64 64),Z2779,Z2779⟩,⟨Z3816,(R (R Z7687 u64 64) u88 88),Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4231 u15 15) u79 79),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1330 u28 28),Z5411,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2210,(R (R Z6462 u88 88) u104 104),Z2210,Z2210⟩,⟨(R (R Z3075 u28 28) u64 64),(R Z7203 u88 88),(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨(R u1 Z415 1),Z4496,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u93 Z1485 93),Z5662,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2383 45),(R Z6614 u104 104),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3339,(R (R Z7376 u64 64) u104 104),Z3339,Z3339⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5126,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6028 u64 64),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2588 49),(R Z6820 u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3635,(R (R Z7587 u28 28) u64 64),Z3635,Z3635⟩⟩,⟨⟨(R u93 Z1076 93),(R (R Z5255 u15 15) u79 79),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1956,Z6254,Z1956,Z1956⟩,⟨(R u120 (R u116 Z2867 116) 120),(R Z6993 u104 104),(R u120 (R u116 Z2867 116) 120),(R u120 (R u116 Z2867 116) 120)⟩,⟨Z3863,(R (R Z7726 u28 28) u64 64),Z3863,Z3863⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3874,Z7734,(R u1 Z4 1)⟩,⟨Z1095,(R (R Z5262 u15 15) u79 79),Z1095,Z1095⟩,⟨Z1969,Z6274,Z1969,Z1969⟩,⟨Z2893,Z7002,Z2893,Z2893⟩⟩,⟨⟨(R u12 Z150 12),(R (R Z4241 u15 15) u79 79),(R u12 Z150 12),(R u12 Z150 12)⟩,⟨Z1344,Z5426,Z1344,Z1344⟩,⟨Z2220,(R Z6476 u88 88),Z2220,Z2220⟩,⟨Z3082,(R Z7216 u28 28),Z3082,Z3082⟩⟩,⟨⟨Z455,(R Z4522 u103 103),Z455,Z455⟩,⟨(R u93 Z1490 93),Z5693,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2396 45),Z6634,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3359,(R Z7396 u64 64),Z3359,Z3359⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5148,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1735,Z6046,Z1735,Z1735⟩,⟨(R u116 (R u113 Z2603 113) 116),(R Z6830 u28 28),(R u116 (R u113 Z2603 113) 116),(R u116 (R u113 Z2603 113) 116)⟩,⟨Z3644,(R Z7596 u64 64),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4124 u15 15) u79 79),(R Z7771 u104 104),(R u65 Z31 65)⟩,⟨Z1146,(R (R (R Z5287 u15 15) u79 79) u103 103),Z1146,Z1146⟩,⟨Z2031,Z6368,Z2031,Z2031⟩,⟨(R u106 Z2986 106),Z7064,(R u106 Z2986 106),(R u106 Z2986 106)⟩⟩,⟨⟨(R u65 Z232 65),Z4296,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1380,(R Z5482 u103 103),Z1380,Z1380⟩,⟨(R u12 Z2251 12),(R Z6506 u28 28),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7265 u104 104),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u12 Z521 12),(R Z4592 u103 103),(R u12 Z521 12),(R u12 Z521 12)⟩,⟨(R u29 Z1508 29),(R Z5753 u103 103),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u80 Z2480 80),(R Z6706 u64 64),(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨Z3456,(R Z7509 u88 88),Z3456,Z3456⟩⟩,⟨⟨Z932,(R (R Z5198 u15 15) u79 79),Z932,Z932⟩,⟨Z1791,Z6088,Z1791,Z1791⟩,⟨(R u116 Z2669 116),Z6852,(R u116 Z2669 116),(R u116 Z2669 116)⟩,⟨Z3697,(R (R (R Z7635 u28 28) u88 88) u104 104),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4188,Z7823,(R u65 Z64 65)⟩,⟨Z1194,Z5330,Z1194,Z1194⟩,⟨(R u109 Z2128 109),(R Z6406 u28 28),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z3018,(R Z7106 u64 64),Z3018,Z3018⟩⟩,⟨⟨Z282,Z4348,Z282,Z282⟩,⟨Z1406,Z5541,Z1406,Z1406⟩,⟨(R Z2293 u76 76),Z6542,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3254,Z7322,Z3254,Z3254⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),(R (R Z5057 u15 15) u79 79),(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R u29 Z1568 29),(R Z5950 u64 64),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2514 113),(R Z6756 u104 104),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3545,Z7529,Z3545,Z3545⟩⟩,⟨⟨Z980,(R (R Z5219 u15 15) u79 79),Z980,Z980⟩,⟨Z1833,Z6150,Z1833,Z1833⟩,⟨(R u62 Z2743 62),Z6918,(R u62 Z2743 62),(R u62 Z2743 62)⟩,⟨Z3762,(R (R Z7660 u88 88) u104 104),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4213 u15 15) u79 79),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1278,Z5381,Z1278,Z1278⟩,⟨(R u106 Z2184 106),Z6444,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨Z3044,(R Z7147 u104 104),Z3044,Z3044⟩⟩,⟨⟨(R u72 Z329 72),Z4426,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R Z1460 u76 76),Z5602,(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R u109 Z2324 109),Z6586,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3318,(R Z7346 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u80 Z709 80),Z5089,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u80 Z1644 80),Z5996,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u116 (R u113 Z2551 113) 116),Z6799,(R u116 (R u113 Z2551 113) 116),(R u116 (R u113 Z2551 113) 116)⟩,⟨Z3596,Z7550,Z3596,Z3596⟩⟩,⟨⟨Z1023,(R (R (R Z5239 u15 15) u79 79) u103 103),Z1023,Z1023⟩,⟨(R u109 Z1905 109),Z6214,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2807,(R (R Z6974 u88 88) u104 104),Z2807,Z2807⟩,⟨Z3824,(R (R Z7696 u28 28) u64 64),Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3879,(R Z7741 u104 104),(R u65 Z19 65)⟩,⟨Z1108,(R (R Z5268 u15 15) u79 79),Z1108,Z1108⟩,⟨(R Z1974 u104 104),(R Z6289 u64 64),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u113 Z2928 113),(R Z7011 u104 104),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u72 Z173 72),(R (R Z4250 u15 15) u79 79),(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1348,Z5448,Z1348,Z1348⟩,⟨Z2225,(R Z6484 u88 88),Z2225,Z2225⟩,⟨(R u116 Z3087 116),(R Z7228 u88 88),(R u116 Z3087 116),(R u116 Z3087 116)⟩⟩,⟨⟨(R u12 Z471 12),Z4536,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u93 Z1494 93),(R Z5709 u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R Z2433 u79 79) u103 103),(R Z6652 u64 64),(R (R Z2433 u79 79) u103 103),(R (R Z2433 u79 79) u103 103)⟩,⟨Z3382,Z7491,Z3382,Z3382⟩⟩,⟨⟨Z906,Z5164,Z906,Z906⟩,⟨(R u106 Z1753 106),(R Z6056 u88 88),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 Z2613 113),(R Z6836 u28 28),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3651,(R Z7605 u104 104),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4138,Z7778,(R u1 Z36 1)⟩,⟨Z1155,(R (R Z5300 u15 15) u79 79),Z1155,Z1155⟩,⟨(R Z2052 u8 8),Z6382,(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨(R Z2994 u126 126),(R Z7084 u28 28),(R Z2994 u126 126),(R Z2994 u126 126)⟩⟩,⟨⟨Z247,Z4314,Z247,Z247⟩,⟨(R Z1385 u28 28),Z5498,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u12 Z2261 12),(R Z6518 u28 28),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),Z7285,(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z554,Z4612,Z554,Z554⟩,⟨(R u93 Z1528 93),Z5776,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2493 49),(R Z6720 u28 28),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3491,(R Z7513 u28 28),Z3491,Z3491⟩⟩,⟨⟨Z941,(R (R Z5203 u15 15) u79 79),Z941,Z941⟩,⟨(R Z1814 u103 103),Z6116,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u116 Z2674 116),(R Z6859 u104 104),(R u116 Z2674 116),(R u116 Z2674 116)⟩,⟨Z3722,(R (R Z7641 u28 28) u88 88),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4196 u15 15) u79 79),(R Z7848 u64 64),(R u65 Z68 65)⟩,⟨(R Z1198 u88 88),Z5335,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u106 Z2170 106),Z6414,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z3029,(R (R Z7117 u64 64) u88 88),Z3029,Z3029⟩⟩,⟨⟨(R u72 Z287 72),Z4360,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1410,Z5550,Z1410,Z1410⟩,⟨(R (R (R u45 Z2312 45) u46 46) u61 61),Z6554,(R (R (R u45 Z2312 45) u46 46) u61 61),(R (R (R u45 Z2312 45) u46 46) u61 61)⟩,⟨Z3261,(R Z7331 u64 64),Z3261,Z3261⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),(R (R Z5061 u15 15) u79 79),(R (R (R u12 Z591 12) u16 16) u28 28),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨(R u93 Z1590 93),Z5966,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2518 113),(R Z6767 u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3559,Z7535,Z3559,Z3559⟩⟩,⟨⟨Z986,(R (R Z5224 u15 15) u79 79),Z986,Z986⟩,⟨Z1846,Z6178,Z1846,Z1846⟩,⟨(R Z2757 u56 56),(R Z6947 u88 88),(R Z2757 u56 56),(R Z2757 u56 56)⟩,⟨Z3767,(R Z7668 u88 88),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4218 u15 15) u79 79),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u93 Z1292 93),(R Z5391 u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u106 Z2188 106),(R (R Z6449 u28 28) u88 88),(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨Z3048,Z7154,Z3048,Z3048⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z4446,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R Z1465 u76 76),Z5638,(R Z1465 u76 76),(R Z1465 u76 76)⟩,⟨(R u109 (R u106 Z2356 106) 109),Z6596,(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨Z3325,Z7357,Z3325,Z3325⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z5103,(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨Z1659,Z6004,Z1659,Z1659⟩,⟨(R u113 Z2555 113),Z6809,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3616,(R (R Z7570 u88 88) u104 104),Z3616,Z3616⟩⟩,⟨⟨(R u116 Z1030 116),(R (R Z5246 u15 15) u79 79),(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1934,(R Z6232 u64 64),Z1934,Z1934⟩,⟨(R u120 Z2817 120),(R (R Z6981 u64 64) u88 88),(R u120 Z2817 120),(R u120 Z2817 120)⟩,⟨Z3848,(R (R Z7704 u28 28) u64 64),Z3848,Z3848⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3883,(R (R Z7747 u64 64) u104 104),(R u65 Z23 65)⟩,⟨Z1128,(R (R Z5274 u15 15) u79 79),Z1128,Z1128⟩,⟨Z1983,Z6352,Z1983,Z1983⟩,⟨Z2946,Z7039,Z2946,Z2946⟩⟩,⟨⟨(R u72 Z186 72),Z4258,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1353,Z5463,Z1353,Z1353⟩,⟨Z2237,(R (R Z6490 u64 64) u88 88),Z2237,Z2237⟩,⟨(R u116 Z3092 116),(R Z7239 u28 28),(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨Z502,Z4556,Z502,Z502⟩,⟨(R u93 Z1499 93),Z5720,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R (R Z2457 u16 16) u46 46),Z6680,(R (R Z2457 u16 16) u46 46),(R (R Z2457 u16 16) u46 46)⟩,⟨Z3427,(R Z7500 u64 64),Z3427,Z3427⟩⟩,⟨⟨Z921,Z5180,Z921,Z921⟩,⟨Z1765,Z6064,Z1765,Z1765⟩,⟨(R u113 Z2617 113),(R Z6840 u104 104),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3672,Z7613,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4159 u103 103),(R Z7793 u64 64),(R u1 Z40 1)⟩,⟨Z1167,(R (R Z5311 u15 15) u79 79),Z1167,Z1167⟩,⟨(R (R Z2056 u8 8) u56 56),Z6392,(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨Z3005,Z7088,Z3005,Z3005⟩⟩,⟨⟨Z265,Z4322,Z265,Z265⟩,⟨Z1392,Z5516,Z1392,Z1392⟩,⟨(R u106 Z2270 106),(R Z6526 u28 28),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R (R Z3232 u61 61) u64 64),Z7310,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z561 u76 76) u79 79),(R Z4632 u103 103),(R (R Z561 u76 76) u79 79),(R (R Z561 u76 76) u79 79)⟩,⟨(R u93 Z1534 93),Z5810,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2506 113),Z6726,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3500,(R Z7519 u28 28),Z3500,Z3500⟩⟩,⟨⟨Z959,(R (R Z5209 u15 15) u79 79),Z959,Z959⟩,⟨Z1819,(R Z6126 u28 28),Z1819,Z1819⟩,⟨(R u113 Z2713 113),(R Z6868 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3735,(R Z7645 u88 88),Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4203 u15 15) u79 79),Z88,Z88⟩,⟨Z1206,Z5353,Z1206,Z1206⟩,⟨(R u106 Z2175 106),Z6422,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨Z3033,(R Z7129 u104 104),Z3033,Z3033⟩⟩,⟨⟨Z291,Z4382,Z291,Z291⟩,⟨Z1441,(R Z5563 u103 103),Z1441,Z1441⟩,⟨(R u109 Z2316 109),(R Z6566 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3297,(R (R Z7335 u88 88) u104 104),Z3297,Z3297⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R (R Z5065 u15 15) u79 79) u103 103),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R Z1627 u16 16) u28 28),Z5980,(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨(R u49 Z2527 49),(R Z6771 u104 104),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3566,(R Z7539 u104 104),Z3566,Z3566⟩⟩,⟨⟨Z992,(R (R Z5229 u15 15) u79 79),Z992,Z992⟩,⟨(R u116 Z1854 116),(R Z6188 u88 88),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u120 Z2772 120),(R Z6951 u104 104),(R u120 Z2772 120),(R u120 Z2772 120)⟩,⟨Z3810,(R Z7680 u88 88),Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z4223 u15 15) u79 79) u103 103),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1307,Z5405,Z1307,Z1307⟩,⟨Z2199,(R Z6456 u88 88),Z2199,Z2199⟩,⟨Z3052,(R Z7177 u28 28),Z3052,Z3052⟩⟩,⟨⟨Z406,Z4475,Z406,Z406⟩,⟨(R u29 Z1477 29),Z5651,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 (R u106 Z2362 106) 109),(R Z6604 u104 104),(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,⟨Z3333,(R Z7369 u64 64),Z3333,Z3333⟩⟩,⟨⟨Z830,Z5118,Z830,Z830⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6016,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2575,(R Z6817 u64 64),Z2575,Z2575⟩,⟨Z3620,(R (R Z7580 u28 28) u104 104),Z3620,Z3620⟩⟩,⟨⟨Z1042,(R (R (R Z5250 u15 15) u79 79) u103 103),Z1042,Z1042⟩,⟨Z1943,(R Z6248 u88 88),Z1943,Z1943⟩,⟨Z2828,(R Z6987 u28 28),Z2828,Z2828⟩,⟨Z3859,(R (R (R Z7711 u28 28) u64 64) u104 104),Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3938,Z7761,(R u65 Z27 65)⟩,⟨(R Z1142 u88 88),(R (R Z5280 u15 15) u79 79),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1996,(R Z6360 u28 28),Z1996,Z1996⟩,⟨(R Z2970 u42 42),Z7055,(R Z2970 u42 42),(R Z2970 u42 42)⟩⟩,⟨⟨(R u1 Z201 1),Z4274,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1357,Z5472,Z1357,Z1357⟩,⟨Z2241,(R Z6498 u28 28),Z2241,Z2241⟩,⟨(R u116 Z3096 116),(R (R Z7247 u28 28) u64 64),(R u116 Z3096 116),(R u116 Z3096 116)⟩⟩,⟨⟨(R Z506 u76 76),Z4568,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5738,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u80 Z2468 80),(R Z6688 u64 64),(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3451,(R (R Z7504 u88 88) u104 104),Z3451,Z3451⟩⟩,⟨⟨Z927,(R (R Z5194 u15 15) u79 79),Z927,Z927⟩,⟨Z1786,Z6074,Z1786,Z1786⟩,⟨(R u116 Z2663 116),(R Z6847 u64 64),(R u116 Z2663 116),(R u116 Z2663 116)⟩,⟨Z3689,(R Z7629 u64 64),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4170,(R (R Z7802 u64 64) u104 104),(R u1 Z44 1)⟩,⟨Z1190,Z5318,Z1190,Z1190⟩,⟨(R u109 (R u106 Z2115 106) 109),(R Z6398 u64 64),(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨Z3011,Z7093,Z3011,Z3011⟩⟩,⟨⟨(R Z273 u8 8),Z4334,(R Z273 u8 8),(R Z273 u8 8)⟩,⟨Z1396,Z5526,Z1396,Z1396⟩,⟨Z2276,Z6534,Z2276,Z2276⟩,⟨(R Z3237 u61 61),Z7316,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R u12 Z567 12),Z4682,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u29 Z1555 29),(R Z5827 u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2510 113),Z6743,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3506,(R Z7523 u104 104),Z3506,Z3506⟩⟩,⟨⟨Z968,(R (R Z5213 u15 15) u79 79),Z968,Z968⟩,⟨Z1825,Z6134,Z1825,Z1825⟩,⟨(R u113 Z2726 113),Z6887,(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3758,(R Z7653 u88 88),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4207 u15 15) u79 79),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1227 u8 8) u56 56),(R Z5374 u103 103),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u106 Z2179 106),Z6434,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z3038,(R Z7137 u104 104),Z3038,Z3038⟩⟩,⟨⟨(R (R Z321 u8 8) u15 15),(R Z4390 u103 103),(R (R Z321 u8 8) u15 15),(R (R Z321 u8 8) u15 15)⟩,⟨Z1450,Z5576,Z1450,Z1450⟩,⟨(R u109 Z2320 109),Z6574,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u120 Z3308 120),(R (R Z7342 u64 64) u88 88),(R u120 Z3308 120),(R u120 Z3308 120)⟩⟩,⟨⟨(R Z692 u16 16),(R (R Z5072 u15 15) u79 79),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R Z5988 u28 28),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2531 49),(R Z6795 u28 28),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3589,(R Z7544 u104 104),Z3589,Z3589⟩⟩,⟨⟨(R (R Z1013 u28 28) u52 52),(R (R Z5235 u15 15) u79 79),(R (R Z1013 u28 28) u52 52),(R (R Z1013 u28 28) u52 52)⟩,⟨(R u116 Z1864 116),Z6198,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R Z2785 u126 126),(R Z6963 u104 104),(R Z2785 u126 126),(R Z2785 u126 126)⟩,⟨Z3817,(R Z7688 u28 28),Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4232 u15 15) u79 79),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1335,Z5421,Z1335,Z1335⟩,⟨Z2213,(R (R Z6464 u88 88) u104 104),Z2213,Z2213⟩,⟨(R (R (R Z3077 u28 28) u52 52) u64 64),(R Z7204 u28 28),(R (R (R Z3077 u28 28) u52 52) u64 64),(R (R (R Z3077 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z434 65),Z4502,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1486 93),Z5666,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2384 45),(R Z6616 u104 104),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3351,(R Z7382 u64 64),Z3351,Z3351⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5132,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6030,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2589 49),(R (R Z6821 u88 88) u104 104),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3637,Z7588,Z3637,Z3637⟩⟩,⟨⟨(R u93 Z1077 93),(R (R Z5257 u15 15) u79 79),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1957,Z6258,Z1957,Z1957⟩,⟨(R u120 Z2868 120),Z6994,(R u120 Z2868 120),(R u120 Z2868 120)⟩,⟨Z3864,(R (R Z7729 u28 28) u64 64),Z3864,Z3864⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3875,Z7736,(R u1 Z8 1)⟩,⟨Z1096,(R (R Z5263 u15 15) u79 79),Z1096,Z1096⟩,⟨(R Z1971 u104 104),Z6278,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u49 Z2895 49),Z7004,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u12 Z156 12),(R (R Z4242 u15 15) u79 79),(R u12 Z156 12),(R u12 Z156 12)⟩,⟨Z1345,Z5434,Z1345,Z1345⟩,⟨Z2222,(R Z6478 u88 88),Z2222,Z2222⟩,⟨(R u116 Z3083 116),Z7217,(R u116 Z3083 116),(R u116 Z3083 116)⟩⟩,⟨⟨Z459,(R Z4524 u103 103),Z459,Z459⟩,⟨(R u93 Z1491 93),Z5695,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2409 109),Z6636,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3372,(R Z7397 u64 64),Z3372,Z3372⟩⟩,⟨⟨Z883,Z5151,Z883,Z883⟩,⟨(R Z1736 u42 42),Z6048,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u116 (R u113 Z2604 113) 116),(R (R Z6831 u28 28) u104 104),(R u116 (R u113 Z2604 113) 116),(R u116 (R u113 Z2604 113) 116)⟩,⟨Z3645,(R Z7597 u104 104),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4126,(R Z7772 u104 104),(R u65 Z32 65)⟩,⟨(R Z1147 u88 88),(R (R (R Z5289 u15 15) u79 79) u103 103),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2032,(R Z6370 u104 104),Z2032,Z2032⟩,⟨Z2987,(R Z7067 u64 64),Z2987,Z2987⟩⟩,⟨⟨(R u65 Z233 65),Z4302,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1382 u28 28),(R Z5485 u103 103),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u12 Z2252 12),(R Z6508 u28 28),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7267 u104 104),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u12 Z522 12),Z4600,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u62 (R u29 Z1509 29) 62),(R Z5762 u103 103),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R Z2482 u104 104),(R Z6708 u64 64),(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3458,(R Z7510 u88 88),Z3458,Z3458⟩⟩,⟨⟨Z933,(R (R Z5199 u15 15) u79 79),Z933,Z933⟩,⟨Z1800,Z6096,Z1800,Z1800⟩,⟨(R u120 (R u116 Z2671 116) 120),(R Z6855 u64 64),(R u120 (R u116 Z2671 116) 120),(R u120 (R u116 Z2671 116) 120)⟩,⟨Z3704,(R (R Z7636 u28 28) u88 88),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4190 u15 15) u79 79),Z7825,(R u65 Z65 65)⟩,⟨(R Z1195 u88 88),Z5331,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u106 Z2164 106),(R Z6408 u28 28),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z3023,(R (R Z7107 u28 28) u88 88),Z3023,Z3023⟩⟩,⟨⟨(R u72 Z284 72),Z4350,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨Z1407,Z5542,Z1407,Z1407⟩,⟨(R u45 Z2302 45),Z6544,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3258,Z7323,Z3258,Z3258⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R (R Z5058 u15 15) u79 79),(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u93 Z1580 93),Z5954,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2515 113),(R Z6763 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3546,(R Z7531 u104 104),Z3546,Z3546⟩⟩,⟨⟨Z981,(R (R Z5221 u15 15) u79 79),Z981,Z981⟩,⟨Z1836,Z6154,Z1836,Z1836⟩,⟨(R u62 Z2751 62),(R Z6921 u28 28),(R u62 Z2751 62),(R u62 Z2751 62)⟩,⟨Z3763,(R (R Z7662 u88 88) u104 104),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4214 u15 15) u79 79),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 Z1281 93),Z5384,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u106 Z2185 106),(R Z6445 u64 64),(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨Z3045,(R Z7148 u104 104),Z3045,Z3045⟩⟩,⟨⟨(R u72 Z332 72),Z4436,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R Z1462 u76 76),Z5616,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u109 Z2325 109),Z6588,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3319,(R (R Z7352 u28 28) u64 64),Z3319,Z3319⟩⟩,⟨⟨(R u80 Z711 80),Z5093,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u80 Z1648 80),(R Z5998 u104 104),(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u116 (R u113 Z2552 113) 116),(R Z6805 u64 64),(R u116 (R u113 Z2552 113) 116),(R u116 (R u113 Z2552 113) 116)⟩,⟨Z3613,Z7559,Z3613,Z3613⟩⟩,⟨⟨(R u116 Z1024 116),(R (R Z5241 u15 15) u79 79),(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨(R u109 Z1906 109),Z6218,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2809 u56 56),(R Z6975 u88 88),(R Z2809 u56 56),(R Z2809 u56 56)⟩,⟨Z3825,(R (R Z7697 u28 28) u104 104),Z3825,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3880,(R Z7743 u104 104),(R u65 Z20 65)⟩,⟨Z1111,(R (R (R Z5269 u15 15) u79 79) u103 103),Z1111,Z1111⟩,⟨Z1975,(R Z6290 u64 64),Z1975,Z1975⟩,⟨(R u113 Z2934 113),(R (R Z7015 u64 64) u104 104),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u72 Z174 72),(R (R Z4251 u15 15) u79 79),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1349,(R Z5456 u103 103),Z1349,Z1349⟩,⟨Z2233,(R Z6486 u88 88),Z2233,Z2233⟩,⟨Z3088,(R Z7229 u88 88),Z3088,Z3088⟩⟩,⟨⟨Z491,Z4542,Z491,Z491⟩,⟨(R u93 Z1495 93),Z5714,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2435,Z6674,Z2435,Z2435⟩,⟨Z3384,Z7492,Z3384,Z3384⟩⟩,⟨⟨Z907,(R Z5166 u103 103),Z907,Z907⟩,⟨(R u106 Z1755 106),(R Z6058 u28 28),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u113 Z2614 113),(R Z6837 u28 28),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3653,(R Z7607 u104 104),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4142,(R Z7781 u64 64),(R u1 Z37 1)⟩,⟨Z1158,(R (R Z5302 u15 15) u79 79),Z1158,Z1158⟩,⟨(R (R Z2053 u8 8) u56 56),Z6384,(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨Z2999,Z7085,Z2999,Z2999⟩⟩,⟨⟨Z255,Z4316,Z255,Z255⟩,⟨Z1388,Z5500,Z1388,Z1388⟩,⟨(R u12 Z2262 12),(R Z6520 u28 28),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),Z7307,(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z558,Z4620,Z558,Z558⟩,⟨(R u93 Z1529 93),Z5780,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2495 49),Z6721,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3495,(R (R Z7514 u28 28) u104 104),Z3495,Z3495⟩⟩,⟨⟨Z953,(R (R Z5205 u15 15) u79 79),Z953,Z953⟩,⟨Z1815,Z6118,Z1815,Z1815⟩,⟨(R u116 Z2678 116),(R (R Z6862 u64 64) u104 104),(R u116 Z2678 116),(R u116 Z2678 116)⟩,⟨Z3726,(R (R (R Z7642 u28 28) u64 64) u88 88),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4198 u15 15) u79 79),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1199 u88 88),Z5342,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u106 Z2171 106),Z6416,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3030,(R (R Z7120 u28 28) u104 104),Z3030,Z3030⟩⟩,⟨⟨(R u72 Z288 72),Z4370,(R u72 Z288 72),(R u72 Z288 72)⟩,⟨Z1411,(R Z5551 u103 103),Z1411,Z1411⟩,⟨(R u109 Z2313 109),Z6556,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3263,(R (R Z7332 u28 28) u88 88),Z3263,Z3263⟩⟩,⟨⟨Z618,(R (R Z5062 u15 15) u79 79),Z618,Z618⟩,⟨(R u93 Z1592 93),Z5974,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2519 113),(R Z6768 u28 28),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3560,Z7536,Z3560,Z3560⟩⟩,⟨⟨Z988,(R (R Z5225 u15 15) u79 79),Z988,Z988⟩,⟨(R u116 Z1847 116),Z6182,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u120 Z2763 120),(R Z6948 u28 28),(R u120 Z2763 120),(R u120 Z2763 120)⟩,⟨Z3769,(R Z7669 u88 88),Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4219 u15 15) u79 79),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u93 Z1293 93),(R Z5394 u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2189,(R (R Z6450 u28 28) u88 88),Z2189,Z2189⟩,⟨Z3049,(R Z7157 u64 64),Z3049,Z3049⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z4450,(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u29 Z1468 29),Z5640,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2357 109),(R Z6598 u64 64),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3327,(R Z7361 u64 64),Z3327,Z3327⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),Z5105,(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6010,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2556 113),(R Z6810 u104 104),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3617,(R Z7571 u88 88),Z3617,Z3617⟩⟩,⟨⟨(R u116 Z1031 116),(R (R Z5247 u15 15) u79 79),(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1936,Z6238,Z1936,Z1936⟩,⟨(R u120 Z2818 120),(R Z6982 u28 28),(R u120 Z2818 120),(R u120 Z2818 120)⟩,⟨Z3854,(R (R Z7705 u28 28) u104 104),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3885,Z7749,(R u65 Z24 65)⟩,⟨Z1131,(R (R Z5276 u15 15) u79 79),Z1131,Z1131⟩,⟨Z1984,(R Z6354 u88 88),Z1984,Z1984⟩,⟨(R u62 Z2947 62),(R Z7042 u28 28),(R u62 Z2947 62),(R u62 Z2947 62)⟩⟩,⟨⟨(R Z191 u76 76),Z4262,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1354,Z5464,Z1354,Z1354⟩,⟨Z2238,(R (R Z6492 u64 64) u88 88),Z2238,Z2238⟩,⟨(R u116 Z3093 116),(R (R Z7240 u28 28) u104 104),(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨(R u106 Z503 106),(R Z4558 u103 103),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u29 Z1501 29),(R Z5726 u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R (R Z2458 u16 16) u46 46) u64 64),Z6682,(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩,⟨Z3433,(R (R Z7501 u28 28) u88 88),Z3433,Z3433⟩⟩,⟨⟨Z922,Z5182,Z922,Z922⟩,⟨Z1770,Z6066,Z1770,Z1770⟩,⟨(R u120 (R u116 Z2659 116) 120),Z6841,(R u120 (R u116 Z2659 116) 120),(R u120 (R u116 Z2659 116) 120)⟩,⟨Z3675,Z7614,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4160 u103 103),(R Z7796 u64 64),(R u1 Z41 1)⟩,⟨Z1170,Z5313,Z1170,Z1170⟩,⟨Z2083,Z6394,Z2083,Z2083⟩,⟨Z3006,Z7090,Z3006,Z3006⟩⟩,⟨⟨Z267,Z4326,Z267,Z267⟩,⟨Z1393,Z5521,Z1393,Z1393⟩,⟨(R u106 Z2271 106),(R Z6528 u28 28),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7311,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4640 u103 103),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R Z1552 u126 126),Z5815,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u113 Z2507 113),Z6735,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3501,(R Z7520 u28 28),Z3501,Z3501⟩⟩,⟨⟨Z960,(R (R Z5210 u15 15) u79 79),Z960,Z960⟩,⟨Z1820,(R Z6128 u28 28),Z1820,Z1820⟩,⟨(R u113 Z2714 113),Z6874,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3739,(R Z7647 u88 88),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4204 u15 15) u79 79),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1212,Z5357,Z1212,Z1212⟩,⟨(R u106 Z2176 106),Z6424,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨Z3034,Z7130,Z3034,Z3034⟩⟩,⟨⟨Z293,Z4384,Z293,Z293⟩,⟨Z1443,(R Z5565 u103 103),Z1443,Z1443⟩,⟨(R u109 Z2317 109),(R Z6568 u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u120 Z3298 120),(R Z7336 u88 88),(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5067 u15 15) u79 79),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z5982 u88 88),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u49 Z2528 49),Z6772,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3572,(R Z7541 u104 104),Z3572,Z3572⟩⟩,⟨⟨Z995,(R (R Z5230 u15 15) u79 79),Z995,Z995⟩,⟨(R u116 Z1858 116),(R Z6190 u28 28),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u120 Z2773 120),Z6952,(R u120 Z2773 120),(R u120 Z2773 120)⟩,⟨Z3811,(R (R Z7684 u64 64) u88 88),Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z4224 u15 15) u79 79) u103 103),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1327,Z5407,Z1327,Z1327⟩,⟨Z2204,(R Z6458 u88 88),Z2204,Z2204⟩,⟨Z3055,(R Z7180 u104 104),Z3055,Z3055⟩⟩,⟨⟨(R u1 Z408 1),Z4490,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z5655 u103 103),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2364 109),(R Z6610 u104 104),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3335,(R Z7370 u104 104),Z3335,Z3335⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5121,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6022,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2586 49),(R (R Z6818 u28 28) u88 88),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3632,(R Z7583 u28 28),Z3632,Z3632⟩⟩,⟨⟨(R u29 Z1044 29),(R (R Z5252 u15 15) u79 79),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1945 u46 46),(R Z6250 u28 28),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2831,(R (R Z6991 u28 28) u64 64),Z2831,Z2831⟩,⟨Z3860,(R (R Z7717 u28 28) u64 64),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3963,(R Z7762 u64 64),(R u65 Z28 65)⟩,⟨(R Z1143 u88 88),(R (R Z5282 u15 15) u79 79),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1998,Z6362,Z1998,Z1998⟩,⟨(R u106 Z2975 106),(R Z7056 u88 88),(R u106 Z2975 106),(R u106 Z2975 106)⟩⟩,⟨⟨(R u65 Z221 65),Z4276,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1358,(R Z5473 u103 103),Z1358,Z1358⟩,⟨Z2242,(R Z6500 u28 28),Z2242,Z2242⟩,⟨Z3097,Z7248,Z3097,Z3097⟩⟩,⟨⟨Z512,Z4578,Z512,Z512⟩,⟨(R u29 Z1505 29),Z5740,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u80 Z2471 80),Z6690,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3452,(R Z7505 u88 88),Z3452,Z3452⟩⟩,⟨⟨Z929,(R (R Z5195 u15 15) u79 79),Z929,Z929⟩,⟨Z1787,Z6082,Z1787,Z1787⟩,⟨(R u120 (R u116 Z2665 116) 120),(R Z6848 u104 104),(R u120 (R u116 Z2665 116) 120),(R u120 (R u116 Z2665 116) 120)⟩,⟨Z3690,(R Z7631 u64 64),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4178,(R Z7810 u104 104),(R u1 Z45 1)⟩,⟨Z1191,(R Z5319 u103 103),Z1191,Z1191⟩,⟨(R u109 (R u106 Z2116 106) 109),(R Z6400 u64 64),(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨Z3012,(R Z7094 u64 64),Z3012,Z3012⟩⟩,⟨⟨(R u72 Z275 72),Z4336,(R u72 Z275 72),(R u72 Z275 72)⟩,⟨Z1401,Z5531,Z1401,Z1401⟩,⟨(R u106 Z2279 106),Z6536,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3242,(R Z7319 u64 64),Z3242,Z3242⟩⟩,⟨⟨(R u12 Z569 12),Z4700,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u29 Z1557 29),Z5854,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2511 113),Z6751,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3512,Z7524,Z3512,Z3512⟩⟩,⟨⟨Z969,(R (R (R Z5214 u15 15) u79 79) u103 103),Z969,Z969⟩,⟨Z1827,Z6136,Z1827,Z1827⟩,⟨Z2731,(R Z6893 u104 104),Z2731,Z2731⟩,⟨Z3759,(R Z7655 u88 88),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4210 u15 15) u79 79),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1254,Z5376,Z1254,Z1254⟩,⟨(R u106 Z2180 106),Z6436,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z3041,Z7138,Z3041,Z3041⟩⟩,⟨⟨(R (R Z322 u8 8) u15 15),(R Z4392 u103 103),(R (R Z322 u8 8) u15 15),(R (R Z322 u8 8) u15 15)⟩,⟨Z1452,Z5580,Z1452,Z1452⟩,⟨(R u109 Z2321 109),Z6576,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u120 Z3310 120),(R Z7343 u28 28),(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨(R (R Z694 u16 16) u46 46),Z5079,(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),Z5990,(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2532 49),Z6796,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3591,(R (R Z7545 u64 64) u104 104),Z3591,Z3591⟩⟩,⟨⟨Z1017,(R (R Z5236 u15 15) u79 79),Z1017,Z1017⟩,⟨(R Z1866 u104 104),Z6200,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2787,(R (R Z6971 u28 28) u88 88),Z2787,Z2787⟩,⟨Z3818,(R (R Z7689 u28 28) u104 104),Z3818,Z3818⟩⟩⟩,⟨⟨⟨Z139,(R (R Z4234 u15 15) u79 79),Z139,Z139⟩,⟨Z1336,Z5422,Z1336,Z1336⟩,⟨Z2214,(R Z6466 u88 88),Z2214,Z2214⟩,⟨(R (R (R Z3078 u28 28) u52 52) u64 64),Z7206,(R (R (R Z3078 u28 28) u52 52) u64 64),(R (R (R Z3078 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z440 65),Z4510,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1487 93),Z5669,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2385 45),(R Z6618 u104 104),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3352,Z7390,Z3352,Z3352⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5137,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1712,Z6034,Z1712,Z1712⟩,⟨(R u49 Z2590 49),(R Z6822 u88 88),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3639,(R Z7589 u104 104),Z3639,Z3639⟩⟩,⟨⟨(R u93 Z1082 93),(R (R Z5258 u15 15) u79 79),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1960,Z6260,Z1960,Z1960⟩,⟨(R u120 (R u116 Z2871 116) 120),Z6996,(R u120 (R u116 Z2871 116) 120),(R u120 (R u116 Z2871 116) 120)⟩,⟨Z3866,(R (R Z7731 u28 28) u64 64),Z3866,Z3866⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3876,Z7737,(R u1 Z11 1)⟩,⟨Z1105,(R (R Z5265 u15 15) u79 79),Z1105,Z1105⟩,⟨(R Z1972 u104 104),Z6280,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u49 Z2901 49),(R Z7008 u64 64),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R u12 Z161 12),(R (R Z4243 u15 15) u79 79),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1346,Z5437,Z1346,Z1346⟩,⟨Z2223,(R Z6480 u88 88),Z2223,Z2223⟩,⟨Z3085,(R Z7226 u64 64),Z3085,Z3085⟩⟩,⟨⟨(R u12 Z460 12),Z4530,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R u93 Z1492 93),Z5697,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2411 109),Z6638,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3373,(R Z7489 u88 88),Z3373,Z3373⟩⟩,⟨⟨Z894,Z5159,Z894,Z894⟩,⟨(R Z1737 u42 42),Z6050,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u116 (R u113 Z2605 113) 116),(R Z6832 u28 28),(R u116 (R u113 Z2605 113) 116),(R u116 (R u113 Z2605 113) 116)⟩,⟨Z3647,Z7598,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4130,(R (R Z7775 u64 64) u104 104),(R u65 Z34 65)⟩,⟨Z1148,(R (R (R Z5291 u15 15) u79 79) u103 103),Z1148,Z1148⟩,⟨Z2035,(R Z6372 u104 104),Z2035,Z2035⟩,⟨(R u106 Z2988 106),Z7082,(R u106 Z2988 106),(R u106 Z2988 106)⟩⟩,⟨⟨(R u65 Z239 65),Z4304,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1383 u28 28),Z5494,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2259,(R Z6514 u28 28),Z2259,Z2259⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7271 u64 64) u104 104),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z528,Z4602,Z528,Z528⟩,⟨(R u62 (R u29 Z1510 29) 62),(R Z5765 u103 103),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u49 Z2490 49),(R Z6709 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3488,(R (R Z7511 u64 64) u88 88),Z3488,Z3488⟩⟩,⟨⟨Z934,(R (R (R Z5200 u15 15) u79 79) u103 103),Z934,Z934⟩,⟨(R Z1812 u103 103),(R Z6100 u64 64),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u120 (R u116 Z2672 116) 120),(R Z6856 u104 104),(R u120 (R u116 Z2672 116) 120),(R u120 (R u116 Z2672 116) 120)⟩,⟨Z3716,(R (R Z7638 u28 28) u88 88),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4194 u15 15) u79 79),Z7844,(R u65 Z66 65)⟩,⟨(R Z1196 u88 88),(R Z5332 u103 103),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u106 Z2165 106),Z6410,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨Z3026,(R (R Z7110 u88 88) u104 104),Z3026,Z3026⟩⟩,⟨⟨(R u72 Z285 72),Z4352,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1408,(R Z5543 u103 103),Z1408,Z1408⟩,⟨(R u45 Z2303 45),Z6550,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3259,Z7325,Z3259,Z3259⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),(R (R Z5059 u15 15) u79 79),(R (R (R u12 Z588 12) u16 16) u28 28),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨(R u93 Z1581 93),Z5956,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2516 113),Z6765,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3547,Z7532,Z3547,Z3547⟩⟩,⟨⟨Z984,(R (R Z5222 u15 15) u79 79),Z984,Z984⟩,⟨(R Z1842 u52 52),Z6156,(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u62 Z2752 62),(R Z6931 u64 64),(R u62 Z2752 62),(R u62 Z2752 62)⟩,⟨Z3764,(R (R Z7663 u88 88) u104 104),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4215 u15 15) u79 79),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1286 93),Z5387,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u106 Z2186 106),(R Z6446 u64 64),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨Z3046,(R (R Z7151 u64 64) u104 104),Z3046,Z3046⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R Z4440 u103 103),(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨(R Z1463 u76 76),Z5620,(R Z1463 u76 76),(R Z1463 u76 76)⟩,⟨(R u109 Z2326 109),Z6590,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3320,Z7353,Z3320,Z3320⟩⟩,⟨⟨(R u80 Z712 80),Z5096,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u80 Z1651 80),(R Z6000 u104 104),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u113 Z2553 113),(R Z6807 u28 28),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3614,(R Z7565 u64 64),Z3614,Z3614⟩⟩,⟨⟨(R u116 Z1025 116),(R (R Z5242 u15 15) u79 79),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R Z1920 u103 103),Z6220,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R Z2810 u56 56),(R Z6977 u88 88),(R Z2810 u56 56),(R Z2810 u56 56)⟩,⟨Z3830,(R Z7698 u28 28),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3881,(R Z7744 u104 104),(R u65 Z21 65)⟩,⟨Z1114,(R (R Z5271 u15 15) u79 79),Z1114,Z1114⟩,⟨(R Z1976 u104 104),(R Z6292 u64 64),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u113 Z2939 113),Z7017,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u72 Z179 72),(R (R Z4252 u15 15) u79 79),(R u72 Z179 72),(R u72 Z179 72)⟩,⟨Z1350,Z5458,Z1350,Z1350⟩,⟨Z2235,(R Z6488 u88 88),Z2235,Z2235⟩,⟨(R u116 Z3089 116),(R (R Z7237 u64 64) u88 88),(R u116 Z3089 116),(R u116 Z3089 116)⟩⟩,⟨⟨(R u106 Z492 106),Z4550,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u93 Z1496 93),Z5716,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2440,Z6676,Z2440,Z2440⟩,⟨Z3385,(R Z7493 u104 104),Z3385,Z3385⟩⟩,⟨⟨Z908,(R Z5169 u103 103),Z908,Z908⟩,⟨(R u106 Z1756 106),(R Z6060 u28 28),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u113 Z2615 113),(R (R Z6838 u28 28) u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3656,(R Z7608 u104 104),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4146,Z7789,(R u1 Z38 1)⟩,⟨Z1160,(R (R Z5304 u15 15) u79 79),Z1160,Z1160⟩,⟨(R (R Z2054 u8 8) u56 56),Z6386,(R (R Z2054 u8 8) u56 56),(R (R Z2054 u8 8) u56 56)⟩,⟨Z3000,Z7086,Z3000,Z3000⟩⟩,⟨⟨Z256,Z4318,Z256,Z256⟩,⟨Z1390,Z5502,Z1390,Z1390⟩,⟨(R Z2263 u42 42),(R Z6522 u28 28),(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨(R u62 (R (R Z3183 u46 46) u61 61) 62),(R Z7308 u88 88),(R u62 (R (R Z3183 u46 46) u61 61) 62),(R u62 (R (R Z3183 u46 46) u61 61) 62)⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),(R Z4626 u103 103),(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,⟨(R u93 Z1531 93),(R Z5793 u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2498 49),(R Z6723 u104 104),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3496,(R Z7515 u28 28),Z3496,Z3496⟩⟩,⟨⟨Z954,(R (R Z5207 u15 15) u79 79),Z954,Z954⟩,⟨(R Z1817 u103 103),(R Z6122 u88 88),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2682 49),Z6864,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3729,(R Z7643 u88 88),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4199 u15 15) u79 79),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1202,Z5343,Z1202,Z1202⟩,⟨(R u106 Z2173 106),(R Z6418 u104 104),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨Z3031,(R (R Z7127 u28 28) u64 64),Z3031,Z3031⟩⟩,⟨⟨(R u72 Z289 72),Z4374,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1412,(R Z5560 u103 103),Z1412,Z1412⟩,⟨(R u109 Z2314 109),Z6562,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u120 Z3295 120),(R Z7333 u88 88),(R u120 Z3295 120),(R u120 Z3295 120)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z5063 u15 15) u79 79),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1594 93),Z5976,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2521 113),Z6769,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3563,Z7537,Z3563,Z3563⟩⟩,⟨⟨Z989,(R (R Z5226 u15 15) u79 79),Z989,Z989⟩,⟨Z1848,Z6184,Z1848,Z1848⟩,⟨(R u120 Z2764 120),Z6949,(R u120 Z2764 120),(R u120 Z2764 120)⟩,⟨Z3771,(R Z7671 u88 88),Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4220 u15 15) u79 79),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u93 Z1299 93),(R Z5396 u103 103),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2197,(R (R Z6452 u28 28) u88 88),Z2197,Z2197⟩,⟨Z3050,Z7165,Z3050,Z3050⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z4452,(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u29 Z1473 29),Z5642,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2359 109),(R Z6600 u64 64),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3328,(R Z7362 u104 104),Z3328,Z3328⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),(R Z5107 u103 103),(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6012,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2557 113),Z6811,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3618,(R Z7576 u88 88),Z3618,Z3618⟩⟩,⟨⟨(R u116 Z1035 116),(R (R Z5248 u15 15) u79 79),(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1937,Z6242,Z1937,Z1937⟩,⟨(R u120 Z2820 120),(R Z6983 u28 28),(R u120 Z2820 120),(R u120 Z2820 120)⟩,⟨Z3855,(R (R Z7707 u28 28) u104 104),Z3855,Z3855⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3886,Z7750,(R u65 Z25 65)⟩,⟨Z1139,(R (R (R Z5277 u15 15) u79 79) u103 103),Z1139,Z1139⟩,⟨Z1985,(R Z6356 u88 88),Z1985,Z1985⟩,⟨(R u62 Z2957 62),(R Z7052 u64 64),(R u62 Z2957 62),(R u62 Z2957 62)⟩⟩,⟨⟨Z194,Z4266,Z194,Z194⟩,⟨Z1355,(R Z5465 u103 103),Z1355,Z1355⟩,⟨Z2239,(R Z6494 u28 28),Z2239,Z2239⟩,⟨Z3094,(R Z7241 u28 28),Z3094,Z3094⟩⟩,⟨⟨(R u106 Z504 106),(R Z4560 u103 103),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R u29 Z1502 29),(R Z5727 u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),Z6684,(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,⟨Z3434,(R Z7502 u88 88),Z3434,Z3434⟩⟩,⟨⟨Z923,Z5191,Z923,Z923⟩,⟨Z1782,Z6068,Z1782,Z1782⟩,⟨(R u120 (R u116 Z2660 116) 120),Z6843,(R u120 (R u116 Z2660 116) 120),(R u120 (R u116 Z2660 116) 120)⟩,⟨Z3680,(R Z7617 u64 64),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4166,(R Z7798 u104 104),(R u1 Z42 1)⟩,⟨Z1186,Z5314,Z1186,Z1186⟩,⟨(R Z2107 u42 42),Z6396,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3007,Z7091,Z3007,Z3007⟩⟩,⟨⟨(R Z268 u8 8),Z4330,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1394,Z5522,Z1394,Z1394⟩,⟨Z2273,(R (R Z6530 u28 28) u64 64),Z2273,Z2273⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7312 u104 104),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z563 u76 76) u79 79),(R Z4648 u103 103),(R (R Z563 u76 76) u79 79),(R (R Z563 u76 76) u79 79)⟩,⟨Z1553,(R Z5823 u103 103),Z1553,Z1553⟩,⟨(R u113 Z2508 113),(R Z6740 u104 104),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3503,(R (R Z7521 u28 28) u64 64),Z3503,Z3503⟩⟩,⟨⟨Z962,(R (R Z5211 u15 15) u79 79),Z962,Z962⟩,⟨Z1822,Z6130,Z1822,Z1822⟩,⟨(R u113 Z2719 113),Z6876,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3741,(R (R Z7651 u64 64) u88 88),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4205 u15 15) u79 79),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R Z1224 u8 8) u56 56),Z5368,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u106 Z2177 106),Z6430,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z3035,Z7132,Z3035,Z3035⟩⟩,⟨⟨Z298,Z4386,Z298,Z298⟩,⟨Z1444,Z5572,Z1444,Z1444⟩,⟨(R u109 Z2318 109),(R Z6570 u104 104),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u120 Z3299 120),(R Z7339 u88 88),(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩,⟨⟨Z671,(R (R Z5068 u15 15) u79 79),Z671,Z671⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R Z5984 u88 88),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2529 49),(R Z6778 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3574,(R Z7542 u104 104),Z3574,Z3574⟩⟩,⟨⟨Z1001,(R (R Z5232 u15 15) u79 79),Z1001,Z1001⟩,⟨Z1859,(R Z6192 u28 28),Z1859,Z1859⟩,⟨(R u120 Z2776 120),Z6956,(R u120 Z2776 120),(R u120 Z2776 120)⟩,⟨Z3813,(R (R Z7686 u64 64) u88 88),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4230 u15 15) u79 79),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1328 u28 28),Z5409,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z2209,(R Z6460 u88 88),Z2209,Z2209⟩,⟨(R (R (R Z3074 u28 28) u52 52) u64 64),(R Z7187 u64 64),(R (R (R Z3074 u28 28) u52 52) u64 64),(R (R (R Z3074 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u1 Z414 1),Z4494,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u93 Z1484 93),Z5658,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2382,(R Z6612 u104 104),Z2382,Z2382⟩,⟨Z3337,(R Z7372 u104 104),Z3337,Z3337⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5122,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6026 u64 64),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2587 49),(R Z6819 u88 88),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3633,(R Z7586 u28 28),Z3633,Z3633⟩⟩,⟨⟨(R u93 Z1070 93),(R (R Z5253 u15 15) u79 79),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1946 u46 46),(R Z6252 u28 28),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R Z2839 u103 103),Z6992,(R Z2839 u103 103),(R Z2839 u103 103)⟩,⟨Z3861,(R Z7725 u28 28),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4122 u15 15) u79 79),(R Z7768 u64 64),(R u65 Z29 65)⟩,⟨(R Z1144 u88 88),(R (R Z5284 u15 15) u79 79),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2001,Z6364,Z2001,Z2001⟩,⟨Z2976,Z7058,Z2976,Z2976⟩⟩,⟨⟨(R u65 Z226 65),Z4280,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1359,Z5475,Z1359,Z1359⟩,⟨Z2248,(R (R Z6502 u28 28) u104 104),Z2248,Z2248⟩,⟨(R u116 Z3098 116),(R Z7249 u104 104),(R u116 Z3098 116),(R u116 Z3098 116)⟩⟩,⟨⟨(R u12 Z515 12),Z4586,(R u12 Z515 12),(R u12 Z515 12)⟩,⟨(R u29 Z1506 29),Z5742,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u80 Z2474 80),Z6696,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3454,(R Z7507 u88 88),Z3454,Z3454⟩⟩,⟨⟨Z930,(R (R Z5196 u15 15) u79 79),Z930,Z930⟩,⟨Z1788,Z6084,Z1788,Z1788⟩,⟨(R u120 (R u116 Z2666 116) 120),Z6849,(R u120 (R u116 Z2666 116) 120),(R u120 (R u116 Z2666 116) 120)⟩,⟨Z3691,(R (R Z7633 u28 28) u88 88),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4180,(R (R Z7811 u64 64) u104 104),(R u65 Z62 65)⟩,⟨Z1192,Z5321,Z1192,Z1192⟩,⟨(R u109 Z2121 109),(R Z6402 u88 88),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3016,(R Z7099 u104 104),Z3016,Z3016⟩⟩,⟨⟨(R u72 Z276 72),(R Z4338 u103 103),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1404,(R Z5534 u103 103),Z1404,Z1404⟩,⟨(R u106 Z2280 106),(R Z6538 u104 104),(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3243,(R Z7320 u88 88),Z3243,Z3243⟩⟩,⟨⟨(R u12 Z574 12),Z4708,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u29 Z1564 29),Z5861,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2512 113),(R Z6753 u28 28),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3514,Z7526,Z3514,Z3514⟩⟩,⟨⟨Z970,(R (R Z5216 u15 15) u79 79),Z970,Z970⟩,⟨Z1829,(R Z6138 u104 104),Z1829,Z1829⟩,⟨Z2734,Z6903,Z2734,Z2734⟩,⟨Z3760,(R Z7658 u88 88),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4211 u15 15) u79 79),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u29 Z1255 29),Z5377,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u106 Z2182 106),Z6440,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3042,(R Z7144 u64 64),Z3042,Z3042⟩⟩,⟨⟨(R Z323 u8 8),Z4410,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1454,Z5597,Z1454,Z1454⟩,⟨(R u109 Z2322 109),Z6582,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3313 u126 126),(R Z7344 u28 28),(R Z3313 u126 126),(R Z3313 u126 126)⟩⟩,⟨⟨(R (R Z695 u16 16) u46 46),Z5082,(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨(R u80 Z1638 80),Z5992,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u116 (R u113 Z2549 113) 116),Z6797,(R u116 (R u113 Z2549 113) 116),(R u116 (R u113 Z2549 113) 116)⟩,⟨Z3593,Z7547,Z3593,Z3593⟩⟩,⟨⟨Z1018,(R (R Z5237 u15 15) u79 79),Z1018,Z1018⟩,⟨Z1871,(R Z6202 u104 104),Z1871,Z1871⟩,⟨Z2802,(R Z6972 u88 88),Z2802,Z2802⟩,⟨Z3821,(R Z7690 u28 28),Z3821,Z3821⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4235 u15 15) u79 79),Z141,Z141⟩,⟨Z1341,(R Z5423 u103 103),Z1341,Z1341⟩,⟨Z2217,(R Z6468 u88 88),Z2217,Z2217⟩,⟨Z3079,(R Z7207 u104 104),Z3079,Z3079⟩⟩,⟨⟨(R u65 Z446 65),Z4518,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1488 93),Z5671,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2393 45),(R (R Z6626 u64 64) u104 104),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3353,(R Z7391 u64 64),Z3353,Z3353⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5140 u103 103),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1733 u42 42),Z6036,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u49 Z2591 49),(R (R Z6828 u64 64) u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3641,Z7590,Z3641,Z3641⟩⟩,⟨⟨(R u93 Z1083 93),(R (R Z5259 u15 15) u79 79),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1967,(R Z6262 u104 104),Z1967,Z1967⟩,⟨(R u120 (R u116 Z2877 116) 120),(R Z7000 u64 64),(R u120 (R u116 Z2877 116) 120),(R u120 (R u116 Z2877 116) 120)⟩,⟨Z3868,(R (R Z7732 u28 28) u64 64),Z3868,Z3868⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33011 ok33011)
