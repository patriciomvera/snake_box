import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1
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
private def s26415 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277173) (lf 57349) (lf 57349)) (node (lf 11068532865973856059428) (lf 7527172396562072010796) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 15772246155) (lf 17181925464) (lf 15772246155) (lf 15772246155)) (node (lf 909419) (lf 1153030369411907652) (lf 909419) (lf 909419))) (node (node (lf 13490004103) (lf 1008900880973979692) (lf 13490004103) (lf 13490004103)) (node (lf 6936804533563976614036) (lf 9298023803242437673012) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 48933972369477) (lf 936823495189987336) (lf 48933972369477) (lf 48933972369477)) (lf 16577781943)) (node (node (lf 10268876933) (lf 963882476215304259) (lf 10268876933) (lf 10268876933)) (node (lf 1564843) (lf 9298113886230101524552) (lf 1564843) (lf 1564843)) (node (lf 1827037) (lf 9003074038853966594068) (lf 1827037) (lf 1827037)) (lf 3260675)) (node (node (lf 120958896734348) (lf 9371756720948718764056) (lf 120958896734348) (lf 120958896734348)) (node (lf 125908377215173) (lf 1130531059885998102) (lf 125908377215173) (lf 125908377215173)) (node (lf 7315693637) (lf 1153035864822644772) (lf 7315693637) (lf 7315693637)) (lf 3408193))) (node (node (node (lf 1335431) (lf 3506557) (lf 1335431) (lf 1335431)) (node (lf 11142112669538808283150) (lf 9371909854331165917228) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 114912724082885) (lf 6051162634893771505672) (lf 114912724082885) (lf 114912724082885)) (node (lf 7315726417) (lf 8560226107782356140102) (lf 7315726417) (lf 7315726417))) (node (node (lf 9887797121270128132100) (lf 878307492533633076) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 135802102669491) (lf 9298167918430513791028) (lf 135802102669491) (lf 135802102669491)) (node (lf 134704470204565) (lf 1153052355618258952) (lf 134704470204565) (lf 134704470204565)) (lf 140753999134904)) (node (node (lf 84023517546404981246148614) (lf 1135023662652096579) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12685058221) (lf 9298122900026426048596) (lf 12685058221) (lf 12685058221)) (node (lf 8389369941) (lf 8560117995003019984918) (lf 8389369941) (lf 8389369941)) (lf 3260685)) (node (node (lf 1351717) (lf 7822320290746845429784) (lf 1351717) (lf 1351717)) (node (lf 127008023044231) (lf 1130517866820010022) (lf 127008023044231) (lf 127008023044231)) (node (lf 7449944167) (lf 7674674288259443916838) (lf 7449944167) (lf 7449944167)) (lf 3391821))) (node (node (node (lf 10000343173) (lf 819738699561877528) (lf 10000343173) (lf 10000343173)) (node (lf 1433773) (lf 7527136368864564609070) (lf 1433773) (lf 1433773)) (node (lf 7449665551) (lf 7305649318299359805448) (lf 7449665551) (lf 7449665551)) (node (lf 68727329169461) (lf 8781713142954398154832) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 11745222791) (lf 1008906378532118582) (lf 11745222791) (lf 11745222791)) (node (lf 3825655861) (lf 9298113876334496874550) (lf 3825655861) (lf 3825655861)) (node (lf 12617969311018801217558) (lf 1062926485121859596) (lf 12617969311018801217558) (lf 12617969311018801217558)) (lf 141304224653501)) (node (node (lf 48929945346069) (lf 1144037463741677664) (lf 48929945346069) (lf 48929945346069)) (node (lf 12953575607) (lf 1130517864806744072) (lf 12953575607) (lf 12953575607)) (node (lf 6510288977) (lf 7305658340891777351716) (lf 6510288977) (lf 6510288977)) (lf 3309861)) (node (node (lf 819750800901554310) (lf 9298167903037351002136) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 57729259986953) (lf 1130537659237564472) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577781959) (lf 9076861025044543668262) (lf 16577781959) (lf 16577781959)) (lf 3424599))) (node (node (node (lf 2617434119) (lf 1134996726496591896) (lf 2617434119) (lf 2617434119)) (node (lf 31339638464533) (lf 9298113871936450363438) (lf 31339638464533) (lf 31339638464533)) (node (lf 6510223433) (lf 7674674271766769500168) (lf 6510223433) (lf 6510223433)) (node (lf 2023543) (lf 9076870070726705397868) (lf 2023543) (lf 2023543))) (node (node (lf 10134659219) (lf 1008913531800387648) (lf 10134659219) (lf 10134659219)) (node (lf 12953526453) (lf 8265096213702441074752) (lf 12953526453) (lf 12953526453)) (node (lf 48934106603545) (lf 9076536752677232869390) (lf 48934106603545) (lf 48934106603545)) (lf 9445881521099734106302)) (node (node (lf 84122774184073) (lf 7084333434206809341976) (lf 84122774184073) (lf 84122774184073)) (node (lf 614467) (lf 137998239465486) (lf 614467) (lf 614467)) (node (lf 1876163) (lf 882795692824231972) (lf 1876163) (lf 1876163)) (lf 3506479)) (node (node (lf 1400875) (lf 7822230229749414133804) (lf 1400875) (lf 1400875)) (node (lf 114912455614601) (lf 1130537660177088582) (lf 114912455614601) (lf 114912455614601)) (node (lf 8389501005) (lf 1153035866164822072) (lf 8389501005) (lf 8389501005)) (lf 3440993)))) (node (node (node (node (lf 548871) (lf 3252619) (lf 548871) (lf 548871)) (node (lf 11611234469) (lf 9298059827641410191404) (lf 11611234469) (lf 11611234469)) (node (lf 42336231399437) (lf 1130538761970434152) (lf 42336231399437) (lf 42336231399437)) (node (lf 909359) (lf 9002947964452679057476) (lf 909359) (lf 909359))) (node (node (lf 110511187370117) (lf 1135014320024813612) (lf 110511187370117) (lf 110511187370117)) (node (lf 9002857884217955877012) (lf 7896107282434980642868) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 64327403610181) (lf 1044909887320686600) (lf 64327403610181) (lf 64327403610181)) (lf 9372058511608756486326)) (node (node (lf 117108257235077) (lf 1008918479804039244) (lf 117108257235077) (lf 117108257235077)) (node (lf 2056363) (lf 9371909869724328706120) (lf 2056363) (lf 2056363)) (node (lf 1827027) (lf 7305649325995941199894) (lf 1827027) (lf 1827027)) (lf 3350935)) (node (node (lf 794649) (lf 7896026202248525037592) (lf 794649) (lf 794649)) (node (lf 8412670172896167502018) (lf 1130504672546062372) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15906709733) (lf 1107975676206186532) (lf 15906709733) (lf 15906709733)) (lf 3178821))) (node (node (node (lf 1597579) (lf 3408255) (lf 1597579) (lf 1597579)) (node (lf 11142328850567594819598) (lf 7084360467899201519662) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 130305886822541) (lf 6051198663690790535176) (lf 130305886822541) (lf 130305886822541)) (node (lf 202317522337872) (lf 140750776631366) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 13758472331) (lf 954862082686738484) (lf 13758472331) (lf 13758472331)) (node (lf 135802102669479) (lf 7527136373262611120182) (lf 135802102669479) (lf 135802102669479)) (node (lf 1098995421161226388) (lf 7305649320498383061004) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 1024123)) (node (node (lf 118207768879239) (lf 1144030866671910996) (lf 118207768879239) (lf 118207768879239)) (node (lf 16980091053) (lf 9372081013107238862932) (lf 16980091053) (lf 16980091053)) (node (lf 16980386013) (lf 891795195497594902) (lf 16980386013) (lf 16980386013)) (lf 3326229)) (node (node (lf 810742502000967812) (lf 9371846792941266337816) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 8486466154191170060422) (lf 1130534359494672422) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449927751) (lf 1153022670817132582) (lf 7449927751) (lf 7449927751)) (lf 3539277))) (node (node (node (lf 11074117765) (lf 900809545872900120) (lf 11074117765) (lf 11074117765)) (node (lf 1466419) (lf 9298023799943902789678) (lf 1466419) (lf 1466419)) (node (lf 1504262754050555918) (lf 8707601867903835865096) (lf 1504262754050555918) (lf 1504262754050555918)) (node (lf 16980549875) (lf 1153055658985029712) (lf 16980549875) (lf 16980549875))) (node (node (lf 1171593) (lf 900825483422752832) (lf 1171593) (lf 1171593)) (node (lf 3825655833) (lf 7527172407557188288576) (lf 3825655833) (lf 3825655833)) (node (lf 135804116164807) (lf 6051207674188580175886) (lf 135804116164807) (lf 135804116164807)) (lf 9445872513899808129212)) (node (node (lf 48929945346057) (lf 6420241640352802766872) (lf 48929945346057) (lf 48929945346057)) (node (lf 17114325175) (lf 1130533257969762312) (lf 17114325175) (lf 17114325175)) (node (lf 1153045214564942032) (lf 8707610890496253411364) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3457321)) (node (node (lf 8486322024707295297670) (lf 6715398563727063498796) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57730333745221) (lf 1130512371275055172) (lf 57730333745221) (lf 57730333745221)) (node (lf 860233) (lf 7305793459875714990136) (lf 860233) (lf 860233)) (lf 3211609))) (node (node (node (lf 10134560903) (lf 810742501865848876) (lf 10134560903) (lf 10134560903)) (node (lf 93089501971846011145191444) (lf 9371909855430677545006) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 15101206729) (lf 1153022668803866632) (lf 15101206729) (lf 15101206729)) (node (lf 13798732086116386390102) (lf 1153056760375722092) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 945853788350218387) (lf 1144019869408149568) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 499763) (lf 9298122889031309770816) (lf 499763) (lf 499763)) (node (lf 53332287332425) (lf 8781713106670514438158) (lf 53332287332425) (lf 53332287332425)) (lf 17249067261)) (node (node (lf 828746454143238280) (lf 7895990173451506008088) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1663171) (lf 140754333843470) (lf 1663171) (lf 1663171)) (node (lf 1892547) (lf 891802892078989348) (lf 1892547) (lf 1892547)) (lf 3424565)) (node (node (lf 7181033515) (lf 7084369473998944649260) (lf 7181033515) (lf 7181033515)) (node (lf 128106595131529) (lf 1130533262801600592) (lf 128106595131529) (lf 128106595131529)) (node (lf 139104127639757) (lf 140749837107256) (lf 139104127639757) (lf 139104127639757)) (lf 3162467)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3449251) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11611185293) (lf 8265060173910305767468) (lf 11611185293) (lf 11611185293)) (node (lf 59928820162573) (lf 1130538762238869612) (lf 59928820162573) (lf 59928820162573)) (node (lf 139654017663206) (lf 140750642413636) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 1006739467) (lf 864786790463569966) (lf 1006739467) (lf 1006739467)) (node (lf 65424767508519) (lf 7822338320538517733428) (lf 65424767508519) (lf 65424767508519)) (node (lf 102762974726248130400632900) (lf 1107960283043397640) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 17249001657)) (node (node (lf 14295670933) (lf 1144026466477916236) (lf 14295670933) (lf 14295670933)) (node (lf 4362575917) (lf 8265096220299510841420) (lf 4362575917) (lf 4362575917)) (node (lf 2056403) (lf 8781388851895389683734) (lf 2056403) (lf 2056403)) (lf 3547567)) (node (node (lf 303139) (lf 7379562404179991855128) (lf 303139) (lf 303139)) (node (lf 8412670172895966150788) (lf 137999715860516) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16443613413) (lf 1153049058962374692) (lf 16443613413) (lf 16443613413)) (lf 3293509))) (node (node (node (lf 1089541) (lf 3539327) (lf 1089541) (lf 1089541)) (node (lf 11745419407) (lf 8264952088618760306734) (lf 11745419407) (lf 11745419407)) (node (lf 8707854109071898132620) (lf 8559955857719852957704) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7986896979) (lf 1153055658313941062) (lf 7986896979) (lf 7986896979))) (node (node (lf 1679501) (lf 1135006073083625524) (lf 1679501) (lf 1679501)) (node (lf 7010591510958326464662) (lf 7527172402059630149686) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 48934106587207) (lf 1153011673955860492) (lf 48934106587207) (lf 48934106587207)) (lf 2056435)) (node (node (lf 963853893275631750) (lf 1135024766928781398) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 532543) (lf 1130480481410842632) (lf 532543) (lf 532543)) (node (lf 1810645) (lf 1044917583902081046) (lf 1810645) (lf 1810645)) (lf 3359007)) (node (node (lf 8412526040113556504708) (lf 9298077831044803428376) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 48933166964805) (lf 882806690289319992) (lf 48933166964805) (lf 48933166964805)) (node (lf 6912794663) (lf 8560226090190170095654) (lf 6912794663) (lf 6912794663)) (lf 3457359))) (node (node (node (lf 13221798021) (lf 918817891968114712) (lf 13221798021) (lf 13221798021)) (node (lf 16308936883) (lf 9298059828740921819182) (lf 16308936883) (lf 16308936883)) (node (lf 6510223437) (lf 7305658325498614562824) (lf 6510223437) (lf 6510223437)) (node (lf 16980549861) (lf 1108015258624950360) (lf 16980549861) (lf 16980549861))) (node (node (lf 14026907785) (lf 918841539252813888) (lf 14026907785) (lf 14026907785)) (node (lf 4362543129) (lf 9298059838636526469184) (lf 4362543129) (lf 4362543129)) (node (lf 135804116066455) (lf 6789140487533087719438) (lf 135804116066455) (lf 135804116066455)) (lf 1720444884832141374)) (node (node (lf 5972893717) (lf 7527046284777389129752) (lf 5972893717) (lf 5972893717)) (node (lf 17248559295) (lf 140754333794312) (lf 17248559295) (lf 17248559295)) (node (lf 140752589668560) (lf 7674674287159932289060) (lf 140752589668560) (lf 140752589668560)) (lf 3440941)) (node (node (lf 3825524745) (lf 7822203208151649861676) (lf 3825524745) (lf 3825524745)) (node (lf 48933703852041) (lf 1130533261996294212) (lf 48933703852041) (lf 48933703852041)) (node (lf 7449976939) (lf 9002893914660080746552) (lf 7449976939) (lf 7449976939)) (lf 3359067))) (node (node (node (lf 13355835527) (lf 864785690951942188) (lf 13355835527) (lf 13355835527)) (node (lf 93091568025198314593222676) (lf 7822239241346715402292) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 7718232147) (lf 8560172030501967134728) (lf 7718232147) (lf 7718232147)) (lf 13798732086115580952630)) (node (node (lf 10182981044251920580612) (lf 963880277192015939) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 417835) (lf 9372081002112122585152) (lf 417835) (lf 417835)) (node (lf 12691792317210438565960) (lf 1153052356020912142) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 17249067201)) (node (node (lf 101165338640520) (lf 6715425574329711493144) (lf 101165338640520) (lf 101165338640520)) (node (lf 55531042086981) (lf 137998642118676) (lf 55531042086981) (lf 55531042086981)) (node (lf 1925283) (lf 9076689887159191650340) (lf 1925283) (lf 1925283)) (lf 3424567)) (node (node (lf 15772000427) (lf 9297978762848117375020) (lf 15772000427) (lf 15772000427)) (node (lf 1044949476249747592) (lf 140754334384208) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 139104127393965) (lf 9076861034940148318264) (lf 139104127393965) (lf 139104127393965)) (lf 3285391)))) (node (node (node (node (lf 1335429) (lf 3391869) (lf 1335429) (lf 1335429)) (node (lf 130303739076749) (lf 9298113870836938735660) (lf 130303739076749) (lf 130303739076749)) (node (lf 100344827885064449117683724) (lf 140754334629998) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 139654017630382) (lf 9076861041537218084932) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 1155085) (lf 1135002771931029550) (lf 1155085) (lf 1155085)) (node (lf 93696104730989123407855654) (lf 7896161325630509187124) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 102762974726246480931749908) (lf 8781713103371979554824) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 16443580601)) (node (node (lf 3691192343) (lf 963886881576763476) (lf 3691192343) (lf 3691192343)) (node (lf 8389107757) (lf 9298167931624653324364) (lf 8389107757) (lf 8389107757)) (node (lf 6510321749) (lf 8707610882799672016918) (lf 6510321749) (lf 6510321749)) (lf 3260681)) (node (node (lf 1351843) (lf 8265006119719660945432) (lf 1351843) (lf 1351843)) (node (lf 6912925767) (lf 140754334023716) (lf 6912925767) (lf 6912925767)) (node (lf 16443547813) (lf 1153051257985663012) (lf 16443547813) (lf 16443547813)) (lf 3260743))) (node (node (node (lf 4630618117) (lf 774702703288090648) (lf 4630618117) (lf 4630618117)) (node (lf 131403384971431) (lf 7379517380278345973806) (lf 131403384971431) (lf 131403384971431)) (node (lf 7449747527) (lf 8707538817509052563464) (lf 7449747527) (lf 7449747527)) (node (lf 16577880243) (lf 1098992666073038928) (lf 16577880243) (lf 16577880243))) (node (node (lf 1171471) (lf 864791188510081078) (lf 1171471) (lf 1171471)) (node (lf 9076653869361651826838) (lf 9371846809433940754486) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 48934106488855) (lf 1153022669072302092) (lf 48934106488855) (lf 48934106488855)) (lf 14020088513050675347516)) (node (node (lf 963870385950048390) (lf 1135030259721961539) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 8523341879) (lf 1130494775062216712) (lf 8523341879) (lf 8523341879)) (node (lf 15101321431) (lf 9076861016248450646038) (lf 15101321431) (lf 15101321431)) (lf 3522847)) (node (node (lf 6912598055) (lf 9371900836136794882072) (lf 6912598055) (lf 6912598055)) (node (lf 57729796874311) (lf 138001058037816) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638257831) (lf 8707908129171172032550) (lf 15638257831) (lf 15638257831)) (lf 3424597))) (node (node (node (lf 2617319431) (lf 1008889885857439768) (lf 2617319431) (lf 2617319431)) (node (lf 1482805) (lf 9298077843139431333934) (lf 1482805) (lf 1482805)) (node (lf 794705) (lf 8707610875103090622472) (lf 794705) (lf 794705)) (node (lf 16443547829) (lf 8781713156148537688168) (lf 16443547829) (lf 16443547829))) (node (node (lf 1204243) (lf 963877535526600768) (lf 1204243) (lf 1204243)) (node (lf 106115288719513) (lf 8265060184905422045248) (lf 106115288719513) (lf 106115288719513)) (node (lf 1108003719927611542) (lf 738668410120208398) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 141304358953151)) (node (node (lf 3825410057) (lf 9297933715856727310360) (lf 3825410057) (lf 3825410057)) (node (lf 1153027620231151800) (lf 140754333827084) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 106994141370981130044981282) (lf 8781478931584518651940) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3359023)) (node (node (lf 7046897701) (lf 9371729710346070769708) (lf 7046897701) (lf 7046897701)) (node (lf 114912455614661) (lf 138001997561926) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040943819) (lf 1153030368606601272) (lf 16040943819) (lf 16040943819)) (lf 3490139))) (node (node (node (lf 1122313) (lf 918841537910636588) (lf 1122313) (lf 1122313)) (node (lf 101716973625493) (lf 7527136372163099492404) (lf 101716973625493) (lf 101716973625493)) (node (lf 14295916691) (lf 891787498916200456) (lf 14295916691) (lf 14295916691)) (lf 17114783975)) (node (node (lf 117108257235091) (lf 1008916280780783688) (lf 117108257235091) (lf 117108257235091)) (node (lf 1548467) (lf 9298077857433082495048) (lf 1548467) (lf 1548467)) (node (lf 761939) (lf 8707601874500905631764) (lf 761939) (lf 761939)) (lf 17248821441)) (node (node (lf 12617678988) (lf 7822230218754297856024) (lf 12617678988) (lf 12617678988)) (node (lf 97926681115941660810297348) (lf 1130537656821645332) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876069) (lf 8707800041680603316260) (lf 1876069) (lf 1876069)) (lf 3473723)) (node (node (lf 8633859947400709554314) (lf 7896071249239915102252) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7181279307) (lf 138004682096728) (lf 7181279307) (lf 7181279307)) (node (lf 1135037413930401964) (lf 7674737355146901635140) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 3482023))))) (node (node (node (node (node (lf 155653) (lf 3309941) (lf 155653) (lf 155653)) (node (lf 11068532857727317475340) (lf 7822320301741961707564) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1053954476615417994) (lf 1130533264412213352) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 909415) (lf 936856480538820676) (lf 909415) (lf 909415))) (node (node (lf 110511187370119) (lf 1008913530458210348) (lf 110511187370119) (lf 110511187370119)) (node (lf 9002857885867424759972) (lf 9371810779537410097204) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 64327403610195) (lf 8560226073697495678984) (lf 64327403610195) (lf 64327403610195)) (lf 16577650871)) (node (node (lf 12147957909) (lf 963882483530252364) (lf 12147957909) (lf 12147957909)) (node (lf 2056383) (lf 9371900862525073948744) (lf 2056383) (lf 2056383)) (node (lf 1810643) (lf 9076861015148939018260) (lf 1810643) (lf 1810643)) (lf 3285391)) (node (node (lf 188431) (lf 7084369463003828371480) (lf 188431) (lf 188431)) (node (lf 117111478853765) (lf 1130533258909286422) (lf 117111478853765) (lf 117111478853765)) (node (lf 7852564549) (lf 1044925280483475492) (lf 7852564549) (lf 7852564549)) (lf 3473729))) (node (node (node (lf 1597575) (lf 3539325) (lf 1597575) (lf 1597575)) (node (lf 11142328850567594852390) (lf 9298167914032467279916) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 130306155323589) (lf 630578720528236552) (lf 130306155323589) (lf 130306155323589)) (node (lf 1657385143260479568) (lf 8707800060372300988486) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 1155211) (lf 900818892459933748) (lf 1155211) (lf 1155211)) (node (lf 105015777091751) (lf 9371954894725486215220) (lf 105015777091751) (lf 105015777091751)) (node (lf 1098999269653364932) (lf 1153055654153191432) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 135256306679992)) (node (node (lf 100615582834835) (lf 1135023667417153620) (lf 100615582834835) (lf 100615582834835)) (node (lf 1548469) (lf 9371909876321398472788) (lf 1548469) (lf 1548469)) (node (lf 8389369933) (lf 8707691947592964833302) (lf 8389369933) (lf 8389369933)) (lf 3391763)) (node (node (lf 3557138469) (lf 7896107267041817853976) (lf 3557138469) (lf 3557138469)) (node (lf 1035945575462789314) (lf 137999850078246) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7047274567) (lf 828753596807315494) (lf 7047274567) (lf 7047274567)) (lf 3440973))) (node (node (node (lf 11074084997) (lf 864780748853870616) (lf 11074084997) (lf 11074084997)) (node (lf 1581231) (lf 7822284274044454305838) (lf 1581231) (lf 1581231)) (node (lf 1504262754050588742) (lf 7674584199774221926408) (lf 1504262754050588742) (lf 1504262754050588742)) (node (lf 13724936101522781667380) (lf 9003074071839315427408) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 95667109314694) (lf 1008913531129298998) (lf 95667109314694) (lf 95667109314694)) (node (lf 31339772813337) (lf 8265105215404137693238) (lf 31339772813337) (lf 31339772813337)) (node (lf 12618104419557713788950) (lf 9076861010750892507148) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 9445872513900345131228)) (node (node (lf 1677910025) (lf 1144052854756982908) (lf 1677910025) (lf 1677910025)) (node (lf 12953575599) (lf 74775045799944) (lf 12953575599) (lf 12953575599)) (node (lf 1585320401323098192) (lf 7674593222366639472676) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3326245)) (node (node (lf 1035927981531652258) (lf 9371954879332323426328) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 48933703852101) (lf 1130538758749208632) (lf 48933703852101) (lf 48933703852101)) (node (lf 16577781927) (lf 1153051258119880742) (lf 16577781927) (lf 16577781927)) (lf 3473751))) (node (node (node (lf 4764917767) (lf 1134990677303123992) (lf 4764917767) (lf 4764917767)) (node (lf 64325255864357) (lf 9371900848231422787630) (lf 64325255864357) (lf 64325255864357)) (node (lf 123709085556937) (lf 828737104132898824) (lf 123709085556937) (lf 123709085556937)) (node (lf 65428660084791) (lf 1153052362329145452) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 12013707411) (lf 1135012670153392192) (lf 12013707411) (lf 12013707411)) (node (lf 12416622745) (lf 9298113881832055013440) (lf 12416622745) (lf 12416622745)) (node (lf 53332287348809) (lf 1153011674090078222) (lf 53332287348809) (lf 53332287348809)) (lf 9445881521099733975230)) (node (node (lf 101715094462613) (lf 7379481339386699038744) (lf 101715094462613) (lf 101715094462613)) (node (lf 680003) (lf 1130531059349127182) (lf 680003) (lf 680003)) (node (lf 1876131) (lf 8781532974780047196196) (lf 1876131) (lf 1876131)) (lf 3522863)) (node (node (lf 3154485291) (lf 8264952087519248678956) (lf 3154485291) (lf 3154485291)) (node (lf 128106595147913) (lf 140754334302278) (lf 128106595147913) (lf 128106595147913)) (node (lf 8389500973) (lf 1062950674377670712) (lf 8389500973) (lf 8389500973)) (lf 3473761)))) (node (node (node (node (lf 155659) (lf 3277175) (lf 155659) (lf 155659)) (node (lf 15906218155) (lf 9371846803936382615596) (lf 15906218155) (lf 15906218155)) (node (lf 59928551710733) (lf 140754334580840) (lf 59928551710733) (lf 59928551710733)) (node (lf 8523735087) (lf 1153035866970128452) (lf 8523735087) (lf 8523735087))) (node (node (lf 13490135177) (lf 1144008871808360492) (lf 13490135177) (lf 13490135177)) (node (lf 9002857885867424645268) (lf 8265042163909842763828) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 48933972254741) (lf 1062924286098604040) (lf 48933972254741) (lf 48933972254741)) (lf 16577896681)) (node (node (lf 117110136316053) (lf 1135019267223158860) (lf 117110136316053) (lf 117110136316053)) (node (lf 1126004373065187498) (lf 9298167929425630068808) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 1827019) (lf 7674584207470803320854) (lf 1827019) (lf 1827019)) (lf 3416479)) (node (node (lf 794689) (lf 8264961083723387158552) (lf 794689) (lf 794689)) (node (lf 7822338331541218279556) (lf 1130511269615927332) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16443580645) (lf 140748494929956) (lf 16443580645) (lf 16443580645)) (lf 3195205))) (node (node (node (lf 1335443) (lf 3441023) (lf 1335443) (lf 1335443)) (node (lf 11745452199) (lf 7379508373079091216430) (lf 11745452199) (lf 11745452199)) (node (lf 8707854109071898132676) (lf 6124985639985762959368) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 202317388120144) (lf 8781713137456840015942) (lf 202317388120144) (lf 202317388120144))) (node (node (lf 1155205) (lf 1008905283517022260) (lf 1155205) (lf 1155205)) (node (lf 135802102669463) (lf 7822284278442500816950) (lf 135802102669463) (lf 135802102669463)) (node (lf 9003002017000365523092) (lf 7674584201973245181964) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 1040507)) (node (node (lf 118209782161559) (lf 1008923970718318659) (lf 118209782161559) (lf 118209782161559)) (node (lf 2072765) (lf 9298167937122211463254) (lf 2072765) (lf 2072765)) (node (lf 1843421) (lf 1153030366324899862) (lf 1843421) (lf 1843421)) (lf 3162391)) (node (node (lf 1026919682631049378) (lf 7822338305145354944536) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1035945575395639430) (lf 1130537658029604902) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7449927719) (lf 7674728331454972461094) (lf 7449927719) (lf 7449927719)) (lf 3359055))) (node (node (node (lf 13221601413) (lf 900803493190197272) (lf 13221601413) (lf 13221601413)) (node (lf 3691421747) (lf 9371810776238875213870) (lf 3691421747) (lf 3691421747)) (node (lf 1504262753647902734) (lf 1153011673687425032) (lf 1504262753647902734) (lf 1504262753647902734)) (node (lf 16443662549) (lf 1062977062656868440) (lf 16443662549) (lf 16443662549))) (node (node (lf 14026924169) (lf 900827140743299136) (lf 14026924169) (lf 14026924169)) (node (lf 4362543157) (lf 7822320312737077985344) (lf 4362543157) (lf 4362543157)) (node (lf 118211661586583) (lf 6789077437138304417806) (lf 118211661586583) (lf 118211661586583)) (lf 9335178535360133824700)) (node (node (lf 48932092846103) (lf 6641602569237720039448) (lf 48932092846103) (lf 48932092846103)) (node (lf 17114325167) (lf 1130534357481406472) (lf 17114325167) (lf 17114325167)) (node (lf 123709958095056) (lf 8781397866791225835556) (lf 123709958095056) (lf 123709958095056)) (lf 3244331)) (node (node (lf 3825524773) (lf 7084333445201925619756) (lf 3825524773) (lf 3825524773)) (node (lf 48933166948361) (lf 1130517868833275972) (lf 48933166948361) (lf 48933166948361)) (node (lf 15638257865) (lf 7674728341350577111096) (lf 15638257865) (lf 15638257865)) (lf 3277145))) (node (node (node (lf 11208302727) (lf 819749694678155308) (lf 11208302727) (lf 11208302727)) (node (lf 93091568025198314593337380) (lf 9298167915131978907694) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 123159329734856) (lf 7305793433487435923464) (lf 123159329734856) (lf 123159329734856)) (node (lf 13798732086116386390070) (lf 1153055660998295662) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 1220629) (lf 1144019866924638272) (lf 1220629) (lf 1220629)) (node (lf 499755) (lf 9371909865326282195008) (lf 499755) (lf 499755)) (node (lf 53332287332377) (lf 9076861011850404134926) (lf 53332287332377) (lf 53332287332377)) (lf 141304359002337)) (node (node (lf 84122707067016) (lf 8264925054926368129048) (lf 84122707067016) (lf 84122707067016)) (node (lf 1728707) (lf 1130493676355878932) (lf 1728707) (lf 1728707)) (node (lf 1892515) (lf 8560181053094384680996) (lf 1892515) (lf 1892515)) (lf 3506485)) (node (node (lf 90068884478223274941366282) (lf 7379517379178834346028) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1044949476249747652) (lf 1130534362313244752) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 139104127639725) (lf 8707908139066776682552) (lf 139104127639725) (lf 139104127639725)) (lf 3195235)))) (node (node (node (node (lf 1106053) (lf 3187075) (lf 1106053) (lf 1106053)) (node (lf 15906218149) (lf 9298077842039919706156) (lf 15906218149) (lf 15906218149)) (node (lf 59928551661581) (lf 140754334613612) (lf 59928551661581) (lf 59928551661581)) (node (lf 1144045712696983726) (lf 8707908145663846449220) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 11476770955) (lf 1008901984982138926) (lf 11476770955) (lf 11476770955)) (node (lf 65424767508503) (lf 8265060178308352278580) (lf 65424767508503) (lf 65424767508503)) (node (lf 102762089264516544363790356) (lf 140746615881736) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 16577798329)) (node (node (lf 117110136283269) (lf 1144026463994478659) (lf 117110136283269) (lf 117110136283269)) (node (lf 8389140541) (lf 9298113888429124780108) (lf 8389140541) (lf 8389140541)) (node (lf 2056395) (lf 9076536757075279380502) (lf 2056395) (lf 2056395)) (lf 3383707)) (node (node (lf 319523) (lf 7527136356769936703512) (lf 319523) (lf 319523)) (node (lf 1630279) (lf 1130531060825522212) (lf 1630279) (lf 1630279)) (node (lf 15906676933) (lf 8781713118765142343716) (lf 15906676933) (lf 15906676933)) (lf 3342661))) (node (node (node (lf 872488965) (lf 117660831105059) (lf 872488965) (lf 872488965)) (node (lf 16040452263) (lf 9297969756748374245422) (lf 16040452263) (lf 16040452263)) (node (lf 8707854107422429315212) (lf 8707529810309797806088) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16577896691) (lf 1044949469739286608) (lf 16577896691) (lf 16577896691))) (node (node (lf 13758734477) (lf 1135006070465912884) (lf 13758734477) (lf 13758734477)) (node (lf 9076653869361651925158) (lf 7896107283534492270646) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 65426915254355) (lf 7674593209172499939340) (lf 65426915254355) (lf 65426915254355)) (lf 2056427)) (node (node (lf 963870386017198226) (lf 1144031961552699459) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 8523358271) (lf 1130484879457419272) (lf 8523358271) (lf 8523358271)) (node (lf 16980353229) (lf 1062931982679998486) (lf 16980353229) (lf 16980353229)) (lf 3408159)) (node (node (lf 1368103) (lf 9371864807339775852568) (lf 1368103) (lf 1368103)) (node (lf 57729259987013) (lf 1130511270958104632) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040927463) (lf 1153035864956862502) (lf 16040927463) (lf 16040927463)) (lf 3539279))) (node (node (node (lf 1105927) (lf 954852741401444376) (lf 1105927) (lf 1105927)) (node (lf 12282388627) (lf 9371846805035894243374) (lf 12282388627) (lf 12282388627)) (node (lf 663629) (lf 7674593206973476683784) (lf 663629) (lf 663629)) (node (lf 16980549845) (lf 140753326932056) (lf 16980549845) (lf 16980549845))) (node (node (lf 1712269) (lf 954868679756505152) (lf 1712269) (lf 1712269)) (node (lf 106115288719541) (lf 9371846814931498893376) (lf 106115288719541) (lf 106115288719541)) (node (lf 1108007568553951430) (lf 7231862345302922264590) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 1720444884832075838)) (node (node (lf 31337759285257) (lf 7822194189957278826520) (lf 31337759285257) (lf 31337759285257)) (node (lf 12953559225) (lf 1130517865075179532) (lf 12953559225) (lf 12953559225)) (node (lf 140752589652176) (lf 828752497295687716) (lf 140752589652176) (lf 140752589652176)) (lf 3457325)) (node (node (lf 7046897703) (lf 7895990184446622285868) (lf 7046897703) (lf 7046897703)) (node (lf 57729796874249) (lf 1130534361507938372) (lf 57729796874249) (lf 57729796874249)) (node (lf 7315742795) (lf 1153029269094957112) (lf 7315742795) (lf 7315742795)) (lf 3391835))) (node (node (node (lf 11208417415) (lf 878307491996762156) (lf 11208417415) (lf 11208417415)) (node (lf 101716973740197) (lf 8264961099116549947444) (lf 101716973740197) (lf 101716973740197)) (node (lf 5839151123) (lf 8707745983091911983112) (lf 5839151123) (lf 5839151123)) (lf 17114783987)) (node (node (lf 83418980840614172431630340) (lf 963880284506996808) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1007659) (lf 7822338331533634011208) (lf 1007659) (lf 1007659)) (node (lf 12691760790363645214744) (lf 675621313871790100) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 141304358772929)) (node (node (lf 101165338624136) (lf 7084360455804573614104) (lf 101165338624136) (lf 101165338624136)) (node (lf 46734412128261) (lf 1130531059751780372) (lf 46734412128261) (lf 46734412128261)) (node (lf 1990851) (lf 1153030367264423972) (lf 1990851) (lf 1990851)) (lf 3359035)) (node (node (lf 11745452171) (lf 7379562415175108132908) (lf 11745452171) (lf 11745452171)) (node (lf 1044949476249731208) (lf 138004279394392) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1135037413930598604) (lf 1153051259327840312) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3375473)))) (node (node (node (node (lf 1597573) (lf 3416479) (lf 1597573) (lf 1597573)) (node (lf 8707709974640019669132) (lf 9371900847131911159852) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100344827939109294114947084) (lf 1130538762775740532) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7449976937) (lf 1153051260133146692) (lf 7449976937) (lf 7449976937))) (node (node (lf 42334217674763) (lf 1144009971319988270) (lf 42334217674763) (lf 42334217674763)) (node (lf 93696104730989123407855638) (lf 8265096207105371308084) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 102762974726248130400518164) (lf 9003074032256896827400) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 17248886969)) (node (node (lf 5838675991) (lf 1008922875703066708) (lf 5838675991) (lf 5838675991)) (node (lf 12953559221) (lf 9371954907919625748556) (lf 12953559221) (lf 12953559221)) (node (lf 6510321741) (lf 8781397859094644441110) (lf 6510321741) (lf 6510321741)) (lf 3326217)) (node (node (lf 1368227) (lf 9298023787849274884120) (lf 1368227) (lf 1368227)) (node (lf 5839052807) (lf 1130504672680280102) (lf 5839052807) (lf 5839052807)) (node (lf 15369543845) (lf 9076870031144286797860) (lf 15369543845) (lf 15369543845)) (lf 3293511))) (node (node (node (lf 4630683653) (lf 783715955561054232) (lf 4630683653) (lf 4630683653)) (node (lf 131403384938639) (lf 8264961095818015064110) (lf 131403384938639) (lf 131403384938639)) (node (lf 5436399631) (lf 6125057697579801018376) (lf 5436399631) (lf 5436399631)) (node (lf 9224480056519836713138) (lf 140751447720016) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 122887) (lf 878307492667850806) (lf 122887) (lf 122887)) (node (lf 9076653868811560468630) (lf 8265060179407863906358) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 65426915254295) (lf 882782498684698636) (lf 65426915254295) (lf 65426915254295)) (lf 14020088513050675216444)) (node (node (lf 1253401) (lf 1135030264486920288) (lf 1253401) (lf 1253401)) (node (lf 516143) (lf 1130504670667014152) (lf 516143) (lf 516143)) (node (lf 17114603743) (lf 1153051257046138902) (lf 17114603743) (lf 17114603743)) (lf 3211553)) (node (node (lf 88859811120685952352403462) (lf 8265105198911463276568) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535120453641) (lf 1130531062167699512) (lf 44535120453641) (lf 44535120453641)) (node (lf 16577847527) (lf 1153049059096592422) (lf 16577847527) (lf 16577847527)) (lf 3473749))) (node (node (node (lf 4764803079) (lf 1008895936929988632) (lf 4764803079) (lf 4764803079)) (node (lf 31339638579237) (lf 9371864819434403758126) (lf 31339638579237) (lf 31339638579237)) (node (lf 53331750395977) (lf 1153012773199069192) (lf 53331750395977) (lf 53331750395977)) (node (lf 16443416757) (lf 9076861061328427384936) (lf 16443416757) (lf 16443416757))) (node (node (lf 1543675923) (lf 1008911876090232867) (lf 1543675923) (lf 1543675923)) (node (lf 12953526455) (lf 9298077853035035983936) (lf 12953526455) (lf 12953526455)) (node (lf 1108007568553853078) (lf 8560027918612425900046) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 141304358887615)) (node (node (lf 5972893705) (lf 9371720692151699734552) (lf 5972893705) (lf 5972893705)) (node (lf 1597507) (lf 882783600545136654) (lf 1597507) (lf 1597507)) (node (lf 1892581) (lf 1153022670682914852) (lf 1892581) (lf 1892581)) (lf 3408175)) (node (node (lf 7046733833) (lf 7084360466799689891884) (lf 7046733833) (lf 7046733833)) (node (lf 128106595147973) (lf 1130531063107223622) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040943787) (lf 936849883469054008) (lf 16040943787) (lf 16040943787)) (lf 3318163))) (node (node (node (lf 4899151881) (lf 954857684640227372) (lf 4899151881) (lf 4899151881)) (node (lf 134702591025317) (lf 7822284277342989189172) (lf 134702591025317) (lf 134702591025317)) (node (lf 16309215443) (lf 8560181037701221892104) (lf 16309215443) (lf 16309215443)) (lf 17114783959)) (node (node (lf 12147925139) (lf 1144024264971190339) (lf 12147925139) (lf 12147925139)) (node (lf 1548459) (lf 9371864833728054919240) (lf 1548459) (lf 1548459)) (node (lf 761931) (lf 8781388850795878055956) (lf 761931) (lf 761931)) (lf 1157564759124213952)) (node (node (lf 14765162636) (lf 7896017195049270280216) (lf 14765162636) (lf 14765162636)) (node (lf 97926681115943859833552900) (lf 140754333892628) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852597349) (lf 8781587017975575740452) (lf 7852597349) (lf 7852597349)) (lf 3522875)) (node (node (lf 1417261) (lf 8265006130714777223212) (lf 1417261) (lf 1417261)) (node (lf 5167996939) (lf 138005084799064) (lf 5167996939) (lf 5167996939)) (node (lf 9298226494919463764140) (lf 891820484265033796) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3178869))))) (node (node (node (node (node (lf 548869) (lf 3342709) (lf 548869) (lf 548869)) (node (lf 11068532865973856059404) (lf 7896107278036934131756) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1679437) (lf 1130534363923857512) (lf 1679437) (lf 1679437)) (node (lf 1040495) (lf 8560226106682844512324) (lf 1040495) (lf 1040495))) (node (node (lf 10268778629) (lf 1135001675037114412) (lf 10268778629) (lf 10268778629)) (node (lf 9002857885867424759956) (lf 7527172400960118521908) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 64327135158341) (lf 8707800026287440527368) (lf 64327135158341) (lf 64327135158341)) (lf 140204310323415)) (node (node (lf 14295441557) (lf 1008918477656555596) (lf 14295441557) (lf 14295441557)) (node (lf 1466539) (lf 8265105225299742343240) (lf 1466539) (lf 1466539)) (node (lf 1810635) (lf 1153051256911921172) (lf 1810635) (lf 1810635)) (lf 3293443)) (node (node (lf 157234323701774) (lf 7379517368183718068248) (lf 157234323701774) (lf 157234323701774)) (node (lf 125908377247941) (lf 140754333909014) (lf 125908377247941) (lf 125908377247941)) (node (lf 7852564517) (lf 1062939679261392932) (lf 7852564517) (lf 7852564517)) (lf 3522881))) (node (node (node (lf 1204363) (lf 3359103) (lf 1204363) (lf 1204363)) (node (lf 11142328842320922066958) (lf 9371954890327439704108) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 114912724033677) (lf 1152998479547695112) (lf 114912724033677) (lf 114912724033677)) (node (lf 202317522370664) (lf 1044943972181147718) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 11610988683) (lf 918833285130903604) (lf 11610988683) (lf 11610988683)) (node (lf 135802505339063) (lf 9372080995515052818484) (lf 135802505339063) (lf 135802505339063)) (node (lf 990909030104334484) (lf 6051171644292049518604) (lf 990909030104334484) (lf 990909030104334484)) (lf 140753999036600)) (node (node (lf 118207768879251) (lf 1144030864524427348) (lf 118207768879251) (lf 118207768879251)) (node (lf 16980091061) (lf 9298167936022699835476) (lf 16980091061) (lf 16980091061)) (node (lf 15101305045) (lf 8781478923887937257494) (lf 15101305045) (lf 15101305045)) (lf 3195157)) (node (node (lf 88255274414894044026257412) (lf 8265042148516679974936) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 963880284776317062) (lf 1130531060959739942) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7047274535) (lf 8560118003799113007142) (lf 7047274535) (lf 7047274535)) (lf 3457357))) (node (node (node (lf 13221568645) (lf 864774695835664408) (lf 13221568645) (lf 13221568645)) (node (lf 1581229) (lf 7896071250339426730030) (lf 1581229) (lf 1581229)) (node (lf 1504246260973486094) (lf 738665111585325064) (lf 1504246260973486094) (lf 1504246260973486094)) (node (lf 13724904574675183108148) (lf 9076861048134287851600) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 9597722761) (lf 1135007169977540662) (lf 9597722761) (lf 9597722761)) (node (lf 4362543159) (lf 9298167919530025418806) (lf 4362543159) (lf 4362543159)) (node (lf 12618104419557713690646) (lf 1153051256375050252) (lf 12618104419557713690646) (lf 12618104419557713690646)) (lf 9445872513900345131196)) (node (node (lf 5972893719) (lf 1144052852273938499) (lf 5972893719) (lf 5972893719)) (node (lf 17114341567) (lf 137997836812296) (lf 17114341567) (lf 17114341567)) (node (lf 141302345490641) (lf 747687704002871332) (lf 141302345490641) (lf 141302345490641)) (lf 3162407)) (node (node (lf 1035923583015338118) (lf 9372080980121890029592) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 57729796874309) (lf 140754334187576) (lf 57729796874309) (lf 57729796874309)) (node (lf 15503777959) (lf 1153052357631524902) (lf 15503777959) (lf 15503777959)) (lf 3490135))) (node (node (node (lf 4765048839) (lf 1144003925751349272) (lf 4765048839) (lf 4765048839)) (node (lf 64325255864341) (lf 8265105211006091182126) (lf 64325255864341) (lf 64325255864341)) (node (lf 14027432137) (lf 8560117987306438590472) (lf 14027432137) (lf 14027432137)) (node (lf 69826975031351) (lf 9076897092324469669996) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 14161191059) (lf 1135012667535679552) (lf 14161191059) (lf 14161191059)) (node (lf 12953526425) (lf 9371900858127027437632) (lf 12953526425) (lf 12953526425)) (node (lf 53332287348761) (lf 1153029266276384782) (lf 53332287348761) (lf 53332287348761)) (lf 9445881521099197104318)) (node (node (lf 101715094462601) (lf 7527055291976643887128) (lf 101715094462601) (lf 101715094462601)) (node (lf 1614019) (lf 1130533258372415502) (lf 1614019) (lf 1614019)) (node (lf 1925351) (lf 1153029267752779812) (lf 1925351) (lf 1925351)) (lf 3375413)) (node (node (lf 3020251147) (lf 9297969755648862617644) (lf 3020251147) (lf 3020251147)) (node (lf 128107132035269) (lf 138002668650576) (lf 128107132035269) (lf 128107132035269)) (node (lf 7315497005) (lf 1071957873766629432) (lf 7315497005) (lf 7315497005)) (lf 3490145)))) (node (node (node (node (lf 548875) (lf 3309943) (lf 548875) (lf 548875)) (node (lf 130303739125901) (lf 7822338316140471222316) (lf 130303739125901) (lf 130303739125901)) (node (lf 59928820162629) (lf 1130534364192292972) (lf 59928820162629) (lf 59928820162629)) (node (lf 140203773485231) (lf 1044942872669519940) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 900803497552822404) (lf 1144021519279570988) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1499191) (lf 9298059832039456702516) (lf 1499191) (lf 1499191)) (node (lf 64327403610133) (lf 1071931485487562760) (lf 64327403610133) (lf 64327403610133)) (lf 16577896633)) (node (node (lf 12147925125) (lf 1135019264605519939) (lf 12147925125) (lf 12147925125)) (node (lf 1548349) (lf 9371954905720602493000) (lf 1548349) (lf 1548349)) (node (lf 2056415) (lf 738672808166719510) (lf 2056415) (lf 2056415)) (lf 3449251)) (node (node (lf 6510092313) (lf 9297978751853001097240) (lf 6510092313) (lf 6510092313)) (node (lf 8412634141899923931268) (lf 1130512369127571492) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638241477) (lf 8707908128071660404772) (lf 15638241477) (lf 15638241477)) (lf 3227973))) (node (node (node (lf 1597587) (lf 3473791) (lf 1597587) (lf 1597587)) (node (lf 16040452267) (lf 7527082325669036064814) (lf 16040452267) (lf 16040452267)) (node (lf 8117504253868195217548) (lf 6789068426640514777096) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7986913395) (lf 9076861042636729712710) (lf 7986913395) (lf 7986913395))) (node (node (lf 11610988677) (lf 1008905279020490804) (lf 11610988677) (lf 11610988677)) (node (lf 100617327796375) (lf 8265006136212335362102) (lf 100617327796375) (lf 100617327796375)) (node (lf 1098999269653250196) (lf 8560027917512914272268) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 2072827)) (node (node (lf 118209782145171) (lf 1008923977362178134) (lf 118209782145171) (lf 118209782145171)) (node (lf 4362592311) (lf 9372081014206750490710) (lf 4362592311) (lf 4362592311)) (node (lf 14832804045) (lf 936831191771381782) (lf 14832804045) (lf 14832804045)) (lf 3277079)) (node (node (lf 1026915284114751620) (lf 7896125281440327368728) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1646665) (lf 1130538757541249062) (lf 1646665) (lf 1646665)) (node (lf 7986798663) (lf 1153029267886997542) (lf 7986798663) (lf 7986798663)) (lf 3408207))) (node (node (node (lf 11074183301) (lf 900827138058944536) (lf 11074183301) (lf 11074183301)) (node (lf 12282405043) (lf 7527172397661583638574) (lf 12282405043) (lf 12282405043)) (node (lf 1712209) (lf 6789149491433807593480) (lf 1712209) (lf 1712209)) (node (lf 16443662517) (lf 1071986461069115480) (lf 16443662517) (lf 16443662517))) (node (node (lf 1712271) (lf 918839888039215168) (lf 1712271) (lf 1712271)) (node (lf 35737953542169) (lf 7896107289032050409536) (lf 35737953542169) (lf 35737953542169)) (node (lf 135804653068487) (lf 8781325797102559870990) (lf 135804653068487) (lf 135804653068487)) (lf 2089087)) (node (node (lf 1677893641) (lf 7084324427007554584600) (lf 1677893641) (lf 1677893641)) (node (lf 1581121) (lf 1130537656016338952) (lf 1581121) (lf 1581121)) (node (lf 140752589668572) (lf 1153012775078117412) (lf 140752589668572) (lf 140752589668572)) (lf 3375405)) (node (node (lf 2617548809) (lf 7379481350381815316524) (lf 2617548809) (lf 2617548809)) (node (lf 57729259970569) (lf 138001863344196) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638241481) (lf 882806687940509752) (lf 15638241481) (lf 15638241481)) (lf 3293529))) (node (node (node (lf 13355786375) (lf 864785690750451747) (lf 13355786375) (lf 13355786375)) (node (lf 93091568025198314593337364) (lf 9371954891426951331886) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1728595) (lf 7674728314962298044424) (lf 1728595) (lf 1728595)) (lf 13798732086116386258998)) (node (node (lf 46732801155093) (lf 1144021520621748288) (lf 46732801155093) (lf 46732801155093)) (node (lf 516147) (lf 9298167925027583557696) (lf 516147) (lf 516147)) (node (lf 48933972287513) (lf 1153051256509267982) (lf 48933972287513) (lf 48933972287513)) (lf 141304359002305)) (node (node (lf 101165338640532) (lf 9297942723055982067736) (lf 101165338640532) (lf 101165338640532)) (node (lf 1613893) (lf 1130504671472320532) (lf 1613893) (lf 1613893)) (node (lf 1990891) (lf 8781541981979301953572) (lf 1990891) (lf 1990891)) (lf 3359031)) (node (node (lf 11745468587) (lf 7527091331768779194412) (lf 11745468587) (lf 11745468587)) (node (lf 936859236700815496) (lf 1130537660848177232) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 139104127590605) (lf 1153049060304551992) (lf 139104127590605) (lf 139104127590605)) (lf 3228003)))) (node (node (node (node (lf 1138821) (lf 3219847) (lf 1138821) (lf 1138821)) (node (lf 15906349229) (lf 9371864818334892130348) (lf 15906349229) (lf 15906349229)) (node (lf 100344827939109294114947140) (lf 1130537662861443182) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 131407344877742) (lf 8781713136357328388164) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 13624254603) (lf 1008901980485607470) (lf 13624254603) (lf 13624254603)) (node (lf 65424633159703) (lf 9298077846437966217268) (lf 65424633159703) (lf 65424633159703)) (node (lf 102762974726248130400632852) (lf 8707908112678497615880) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 17248985321)) (node (node (lf 7822230218758660702340) (lf 1144026468625399884) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 4094074925) (lf 9371900864724097204300) (lf 4094074925) (lf 4094074925)) (node (lf 1126021967398977738) (lf 1153011674626949142) (lf 1126021967398977738) (lf 1126021967398977738)) (lf 3178761)) (node (node (lf 352291) (lf 7822284261949826400280) (lf 352291) (lf 352291)) (node (lf 5839069255) (lf 1130533259848810532) (lf 5839069255) (lf 5839069255)) (node (lf 15906676901) (lf 9003074047650059616292) (lf 15906676901) (lf 15906676901)) (lf 3162439))) (node (node (node (lf 4630585349) (lf 139651063988259) (lf 4630585349) (lf 4630585349)) (node (lf 16040583343) (lf 9371756733043346669614) (lf 16040583343) (lf 16040583343)) (node (lf 8707854109071898083468) (lf 6789077433839769534472) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16443662515) (lf 1062963868517204048) (lf 16443662515) (lf 16443662515))) (node (node (lf 13758472325) (lf 1144013272338382900) (lf 13758472325) (lf 13758472325)) (node (lf 9076653869361651925142) (lf 8265042165009354391606) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 48934106587159) (lf 7674674273965792755724) (lf 48934106587159) (lf 48934106587159)) (lf 2072701)) (node (node (lf 7896026202252887867526) (lf 1144031966183538774) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 4228309039) (lf 1130485978969063432) (lf 4228309039) (lf 4228309039)) (node (lf 1810637) (lf 1071939182068957206) (lf 1810637) (lf 1810637)) (lf 3473695)) (node (node (lf 3691372583) (lf 8265096191712208519192) (lf 3691372583) (lf 3691372583)) (node (lf 40136939708425) (lf 1130512370469748792) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577798375) (lf 1044926379995103270) (lf 16577798375) (lf 16577798375)) (lf 3375445))) (node (node (node (lf 1006706695) (lf 954846689523949592) (lf 1006706695) (lf 1006706695)) (node (lf 16308953267) (lf 7822338317239982850094) (lf 16308953267) (lf 16308953267)) (node (lf 6510223433) (lf 747672310840082440) (lf 6510223433) (lf 6510223433)) (node (lf 16980549813) (lf 140753461166168) (lf 16980549813) (lf 16980549813))) (node (node (lf 1712265) (lf 954870336271843392) (lf 1712265) (lf 1712265)) (node (lf 101717107974297) (lf 7822338327135587500096) (lf 101717107974297) (lf 101717107974297)) (node (lf 999917328870719638) (lf 7305649321597894688782) (lf 999917328870719638) (lf 999917328870719638)) (lf 14093884496544902529086)) (node (node (lf 48929945329673) (lf 7895981166252251250712) (lf 48929945329673) (lf 48929945329673)) (node (lf 17248559293) (lf 1130531059214909452) (lf 17248559293) (lf 17248559293)) (node (lf 942181) (lf 8560118002699601379364) (lf 942181) (lf 942181)) (lf 3506477)) (node (node (lf 7046750217) (lf 8264925065921484406828) (lf 7046750217) (lf 7046750217)) (node (lf 57730333745161) (lf 140754334285892) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040960235) (lf 891813887195267128) (lf 16040960235) (lf 16040960235)) (lf 3440987))) (node (node (node (lf 13355901063) (lf 918828892922937388) (lf 13355901063) (lf 13355901063)) (node (lf 134702322573461) (lf 9371765743541136310324) (lf 134702322573461) (lf 134702322573461)) (node (lf 14430150867) (lf 1153029265873731592) (lf 14430150867) (lf 14430150867)) (lf 16577880279)) (node (node (lf 10268876947) (lf 1008916278633300040) (lf 10268876947) (lf 10268876947)) (node (lf 11585104751533025017898) (lf 7896125307828606435400) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 12691792317210438467608) (lf 7305649324896429572116) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 17249050849)) (node (node (lf 12684796045) (lf 7379508360984463310872) (lf 12684796045) (lf 12684796045)) (node (lf 97926090784102505085681668) (lf 1130533258775068692) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1990819) (lf 936838888352776228) (lf 1990819) (lf 1990819)) (lf 3391803)) (node (node (lf 15772016811) (lf 7527136367765052981292) (lf 15772016811) (lf 15772016811)) (node (lf 1663051) (lf 129750627352664) (lf 1663051) (lf 1663051)) (node (lf 1135037413930598572) (lf 1153052358839484472) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3408241)))) (node (node (node (node (lf 1138823) (lf 3441021) (lf 1138823) (lf 1138823)) (node (lf 1433647) (lf 8265105209906579554348) (lf 1433647) (lf 1433647)) (node (lf 100344827939107644646129676) (lf 140754334679156) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7449976913) (lf 1153052359644790852) (lf 7449976913) (lf 7449976913))) (node (node (lf 42334217674757) (lf 864790095440904244) (lf 42334217674757) (lf 42334217674757)) (node (lf 101717107957927) (lf 9298113875234985246772) (lf 101717107957927) (lf 101717107957927)) (node (lf 117112149942421) (lf 9076861008551869251592) (lf 117112149942421) (lf 117112149942421)) (lf 140753999134952)) (node (node (lf 47832447000599) (lf 1008922871206674499) (lf 47832447000599) (lf 47832447000599)) (node (lf 1581245) (lf 9372081008709192351820) (lf 1581245) (lf 1581245)) (node (lf 8389402717) (lf 7305739397988488773654) (lf 8389402717) (lf 8389402717)) (lf 3195149)) (node (node (lf 1400995) (lf 9371810764144247308312) (lf 1400995) (lf 1400995)) (node (lf 98531217821732469624815622) (lf 1130511269750145062) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9003074085041038983332) (lf 1153052357497307172) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3408201))) (node (node (node (lf 4630814725) (lf 810737553325326360) (lf 4630814725) (lf 4630814725)) (node (lf 8781505959233624260750) (lf 9297978763947629002798) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 7449747471) (lf 6789140484234552836104) (lf 7449747471) (lf 7449747471)) (node (lf 2007157) (lf 8707908152260916215888) (lf 2007157) (lf 2007157))) (node (node (lf 385039) (lf 918834384642531382) (lf 385039) (lf 385039)) (node (lf 1515577) (lf 9298077847537477845046) (lf 1515577) (lf 1515577)) (node (lf 65426780905495) (lf 936825694213242892) (lf 65426780905495) (lf 65426780905495)) (lf 14020088513050138345532)) (node (node (lf 1677910037) (lf 1144037461594194016) (lf 1677910037) (lf 1677910037)) (node (lf 8523341871) (lf 1130511267736879112) (lf 8523341871) (lf 8523341871)) (node (lf 17114587351) (lf 1153052356557783062) (lf 17114587351) (lf 17114587351)) (lf 3178789)) (node (node (lf 100617059360903) (lf 9298122867041077215256) (lf 100617059360903) (lf 100617059360903)) (node (lf 57730333745223) (lf 1130533261190987832) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040911047) (lf 8781713119864653971494) (lf 16040911047) (lf 16040911047)) (lf 3359063))) (node (node (node (lf 2617368583) (lf 1008889885857701912) (lf 2617368583) (lf 2617368583)) (node (lf 64325255864371) (lf 7896161322331974303790) (lf 64325255864371) (lf 64325255864371)) (node (lf 5436448841) (lf 7231952413996934955016) (lf 5436448841) (lf 5436448841)) (node (lf 139104664461493) (lf 1153051262549065832) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 5570224147) (lf 1008911880586788928) (lf 5570224147) (lf 5570224147)) (node (lf 12416639129) (lf 9371864829330008408128) (lf 12416639129) (lf 12416639129)) (node (lf 53332287348821) (lf 8781388847497343172622) (lf 53332287348821) (lf 53332287348821)) (lf 140204310388927)) (node (node (lf 5973155865) (lf 6641611576436974796824) (lf 5973155865) (lf 5973155865)) (node (lf 565315) (lf 1130511268139532302) (lf 565315) (lf 565315)) (node (lf 1925349) (lf 7305793448880598712356) (lf 1925349) (lf 1925349)) (lf 3440943)) (node (node (lf 7046897673) (lf 7379508371979579588652) (lf 7046897673) (lf 7046897673)) (node (lf 110514274869385) (lf 1130533262130511942) (lf 110514274869385) (lf 110514274869385)) (node (lf 1941613) (lf 8560226100085774745656) (lf 1941613) (lf 1941613)) (lf 3375457))) (node (node (node (lf 9740205143286557491204) (lf 1008900880973791267) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 134702591025301) (lf 7896071253637961613364) (lf 134702591025301) (lf 134702591025301)) (node (lf 14430134419) (lf 8707754990291166740488) (lf 14430134419) (lf 14430134419)) (lf 17114783927)) (node (node (lf 14295408787) (lf 954875276826345539) (lf 14295408787) (lf 14295408787)) (node (lf 2056381) (lf 7896161336625625464904) (lf 2056381) (lf 2056381)) (node (lf 680011) (lf 828743701202665492) (lf 680011) (lf 680011)) (lf 3162371)) (node (node (lf 14765490324) (lf 8264952076524132401176) (lf 14765490324) (lf 14765490324)) (node (lf 117111747322053) (lf 882787998591647766) (lf 117111747322053) (lf 117111747322053)) (node (lf 7047258181) (lf 9002947946860493013028) (lf 7047258181) (lf 7047258181)) (lf 3350935)) (node (node (lf 24741897609229) (lf 9298023798844391161900) (lf 24741897609229) (lf 24741897609229)) (node (lf 15772262603) (lf 138005219033176) (lf 15772262603) (lf 15772262603)) (node (lf 1135037413527748780) (lf 8560181070686570725444) (lf 1135037413527748780) (lf 1135037413527748780)) (lf 3195253))))) (node (node (node (node (node (lf 155655) (lf 3211639) (lf 155655) (lf 155655)) (node (lf 11068532865973856010252) (lf 8265042159511796252716) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 59928551710789) (lf 1130537662458789992) (lf 59928551710789) (lf 59928551710789)) (node (lf 8523735087) (lf 8707800059272789360708) (lf 8523735087) (lf 8523735087))) (node (node (lf 13490004101) (lf 1135001672419401772) (lf 13490004101) (lf 13490004101)) (node (lf 9002839869819446395028) (lf 7822320306140008218676) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 46734814781461) (lf 1153035862943596552) (lf 46734814781461) (lf 46734814781461)) (lf 140204310192311)) (node (node (lf 99516071190661) (lf 1008918473160097859) (lf 99516071190661) (lf 99516071190661)) (node (lf 2056371) (lf 9298122893429356281928) (lf 2056371) (lf 2056371)) (node (lf 2056413) (lf 6789140491931134230550) (lf 2056413) (lf 2056413)) (lf 3318163)) (node (node (lf 532505) (lf 7527091320773662916632) (lf 532505) (lf 532505)) (node (lf 117111747289221) (lf 1130494776941264932) (lf 117111747289221) (lf 117111747289221)) (node (lf 6778560549) (lf 1071946878650351652) (lf 6778560549) (lf 6778560549)) (lf 3547567))) (node (node (node (lf 1335435) (lf 3383707) (lf 1335435) (lf 1335435)) (node (lf 11142328850567594852366) (lf 9372080991117006307372) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 130306155323533) (lf 5534689829625983565832) (lf 130306155323533) (lf 130306155323533)) (node (lf 202317522370640) (lf 1062958370959065158) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 11610988683) (lf 954862087988478004) (lf 11610988683) (lf 11610988683)) (node (lf 101717107859607) (lf 7379562420672666271798) (lf 101717107859607) (lf 101717107859607)) (node (lf 1098999269653364884) (lf 6125057699778824273932) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 140753864818872)) (node (node (lf 100615582834823) (lf 1144030862041055299) (lf 100615582834823) (lf 100615582834823)) (node (lf 1548461) (lf 9371954912317672259668) (lf 1548461) (lf 1548461)) (node (lf 15101305037) (lf 1153029266813255702) (lf 15101305037) (lf 15101305037)) (lf 3277077)) (node (node (lf 125906229502117) (lf 9298059816646293913624) (lf 125906229502117) (lf 125906229502117)) (node (lf 1035937878814244998) (lf 1130533259983028262) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7986864231) (lf 8707691956389057855526) (lf 7986864231) (lf 7986864231)) (lf 3490125))) (node (node (node (lf 10000375941) (lf 878307490654584856) (lf 10000375941) (lf 10000375941)) (node (lf 12886327468) (lf 8265006131814288850990) (lf 12886327468) (lf 12886327468)) (node (lf 1504262754050588686) (lf 8560027915313891016712) (lf 1504262754050588686) (lf 1504262754050588686)) (node (lf 13724936101521842143284) (lf 1153051260938453072) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 1171597) (lf 900825489529700416) (lf 1171597) (lf 1171597)) (node (lf 35737953558553) (lf 9371954895824997842998) (lf 35737953558553) (lf 35737953558553)) (node (lf 12618104419007622332438) (lf 6051198666989325418510) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 9445872513900345000124)) (node (node (lf 31337759301641) (lf 1144052856904466556) (lf 31337759301641) (lf 31337759301641)) (node (lf 12819292335) (lf 1130531058946473992) (lf 12819292335) (lf 12819292335)) (node (lf 141302345474257) (lf 8560036937906308562980) (lf 141302345474257) (lf 141302345474257)) (lf 3309863)) (node (node (lf 1035927981061849222) (lf 6641611587432091074604) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 44535120437257) (lf 891820486613844036) (lf 44535120437257) (lf 44535120437257)) (node (lf 1908841) (lf 1153055656166457382) (lf 1908841) (lf 1908841)) (lf 3178841))) (node (node (node (lf 9597689991) (lf 1143997876692082712) (lf 9597689991) (lf 9597689991)) (node (lf 64324987297813) (lf 9298122879135705120814) (lf 64324987297813) (lf 64324987297813)) (node (lf 15101206733) (lf 8707691939896383438856) (lf 15101206733) (lf 15101206733)) (node (lf 65427854778423) (lf 1153055660864077932) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 14161207443) (lf 1135014321366990912) (lf 14161207443) (lf 14161207443)) (node (lf 864792845495992472) (lf 8265105220901695832128) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 48934106505241) (lf 8781587005880947834894) (lf 48934106505241) (lf 48934106505241)) (lf 9408965512754617893054)) (node (node (lf 101715094446217) (lf 7822203197156533583896) (lf 101715094446217) (lf 101715094446217)) (node (lf 1630403) (lf 1130534357884059662) (lf 1630403) (lf 1630403)) (node (lf 1990887) (lf 7674737337554715590692) (lf 1990887) (lf 1990887)) (lf 3391797)) (node (node (lf 3154468875) (lf 9371756731943835041836) (lf 3154468875) (lf 3154468875)) (node (lf 114912455598217) (lf 1130531063778312272) (lf 114912455598217) (lf 114912455598217)) (node (lf 68726792233005) (lf 1098979471933505592) (lf 68726792233005) (lf 68726792233005)) (lf 3514795)))) (node (node (node (node (lf 548883) (lf 3342711) (lf 548883) (lf 548883)) (node (lf 12684992677) (lf 7896125292435443646508) (lf 12684992677) (lf 12684992677)) (node (lf 44535388872717) (lf 1130537662727225452) (lf 44535388872717) (lf 44535388872717)) (node (lf 140203773452463) (lf 1062957271447437380) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1138699) (lf 864786796906020910) (lf 1138699) (lf 1138699)) (node (lf 31339772698647) (lf 9371846808334429126708) (lf 31339772698647) (lf 31339772698647)) (node (lf 64327135043605) (lf 1098953083654438920) (lf 64327135043605) (lf 64327135043605)) (lf 17249001705)) (node (node (lf 14295408773) (lf 1135019269370642508) (lf 14295408773) (lf 14295408773)) (node (lf 4362575925) (lf 9372081006510169096264) (lf 4362575925) (lf 4362575925)) (node (lf 1728715) (lf 8707601875600417259542) (lf 1728715) (lf 1728715)) (lf 3482023)) (node (node (lf 158336117375000) (lf 9371765728147973521432) (lf 158336117375000) (lf 158336117375000)) (node (lf 8412670170696942895236) (lf 1130517866685792292) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638241445) (lf 8781695104366632828964) (lf 15638241445) (lf 15638241445)) (lf 3260741))) (node (node (node (lf 7158066364012550996100) (lf 3506559) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12819226791) (lf 7822230230848925761582) (lf 12819226791) (lf 12819226791)) (node (lf 8707800064226900869260) (lf 666607517547266056) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7852679251) (lf 1153051260267364422) (lf 7852679251) (lf 7852679251))) (node (node (lf 1417357) (lf 1008913530995081268) (lf 1417357) (lf 1417357)) (node (lf 135801968320663) (lf 9298023804341949300790) (lf 135801968320663) (lf 135801968320663)) (node (lf 1761367) (lf 8781388846397831544844) (lf 1761367) (lf 1761367)) (lf 2089211)) (node (node (lf 819738705199775878) (lf 1135024762163740739) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 4362592303) (lf 9372081019704308629600) (lf 4362592303) (lf 4362592303)) (node (lf 16980353237) (lf 1153035863883120662) (lf 16980353237) (lf 16980353237)) (lf 3326231)) (node (node (lf 1026919682161262724) (lf 8265060162915189489688) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 44535120453701) (lf 140754334040102) (lf 44535120453701) (lf 44535120453701)) (node (lf 7986798631) (lf 1153030367398641702) (lf 7986798631) (lf 7986798631)) (lf 3440975))) (node (node (node (lf 13221666949) (lf 918823944382414872) (lf 13221666949) (lf 13221666949)) (node (lf 12148170899) (lf 8265042160611307880494) (lf 12148170899) (lf 12148170899)) (node (lf 5436448841) (lf 7231871349203642138632) (lf 5436448841) (lf 5436448841)) (node (lf 139104664576181) (lf 1099008059235991640) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1155209) (lf 918839882200670272) (lf 1155209) (lf 1155209)) (node (lf 3825639449) (lf 8265042170506912530496) (lf 3825639449) (lf 3825639449)) (node (lf 122609976533143) (lf 6125057700878335901710) (lf 122609976533143) (lf 122609976533143)) (lf 1720444884832141422)) (node (node (lf 3825410069) (lf 7379472332187444281368) (lf 3825410069) (lf 3825410069)) (node (lf 1441187619047702584) (lf 1130538755527983112) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1153045214564942032) (lf 7305739405685070168100) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3391789)) (node (node (lf 7046750245) (lf 7527055302971760164908) (lf 7046750245) (lf 7046750245)) (node (lf 57730333810761) (lf 1130531062973005892) (lf 57730333810761) (lf 57730333810761)) (node (lf 128108541542600) (lf 8707746009480191049784) (lf 128108541542600) (lf 128108541542600)) (lf 3342681))) (node (node (node (lf 11208351879) (lf 864785697394393132) (lf 11208351879) (lf 11208351879)) (node (lf 93091568025196665124454420) (lf 9372080992216517935150) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 5839167571) (lf 882780299661443080) (lf 5839167571) (lf 5839167571)) (lf 13798700558169410289718)) (node (node (lf 10182836929063844724740) (lf 963880282359513160) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 516139) (lf 9371954901322555981888) (lf 516139) (lf 516139)) (node (lf 53332287234073) (lf 9003083042754686468110) (lf 53332287234073) (lf 53332287234073)) (lf 17249067233)) (node (node (lf 828746454143238280) (lf 9371729699350954491928) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 46734412161093) (lf 1130517865612050452) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925315) (lf 9002902910864219226148) (lf 1925315) (lf 1925315)) (lf 3408183)) (node (node (lf 11611234443) (lf 8264961094718503436332) (lf 11611234443) (lf 11611234443)) (node (lf 1044945627757707400) (lf 1130538760359821392) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 139104127590573) (lf 9003074058645175894072) (lf 139104127590573) (lf 139104127590573)) (lf 3309923)))) (node (node (node (node (lf 1204357) (lf 3375485) (lf 1204357) (lf 1204357)) (node (lf 103915460010125) (lf 8265096202707324796972) (lf 103915460010125) (lf 103915460010125)) (node (lf 100344237589254090412032012) (lf 1130538762373087342) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 139654017663150) (lf 9003074065242245660740) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 909820592747806859) (lf 1008913530592428078) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 93694038668630720082395158) (lf 9371864822732938641460) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 102762974708232082422267924) (lf 1153049057083326472) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 17248985273)) (node (node (lf 1237015) (lf 963886874261880899) (lf 1237015) (lf 1237015)) (node (lf 8389107765) (lf 9298122895628379537484) (lf 8389107765) (lf 8389107765)) (node (lf 1810525) (lf 6789149499130388987926) (lf 1810525) (lf 1810525)) (lf 3211529)) (node (node (lf 417827) (lf 7896071238244798824472) (lf 417827) (lf 417827)) (node (lf 6912811079) (lf 1130537657895387172) (lf 6912811079) (lf 6912811079)) (node (lf 16443547845) (lf 9076861023945032040484) (lf 16443547845) (lf 16443547845)) (lf 3211591))) (node (node (node (lf 1409392645) (lf 774708756306296856) (lf 1409392645) (lf 1409392645)) (node (lf 16040452239) (lf 7084369475098456277038) (lf 16040452239) (lf 16040452239)) (node (lf 5436432399) (lf 675614716802023432) (lf 5436432399) (lf 5436432399)) (node (lf 16577880275) (lf 1071971067906162768) (lf 16577880275) (lf 16577880275))) (node (node (lf 13758734477) (lf 1144013269854871604) (lf 13758734477) (lf 13758734477)) (node (lf 9076626847213796245654) (lf 9298059833138968330294) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 65426915254343) (lf 8707691942095406694412) (lf 65426915254343) (lf 65426915254343)) (lf 14020088513050675347548)) (node (node (lf 963870386017198214) (lf 1135030262339436640) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 516151) (lf 1130493675550572552) (lf 516151) (lf 516151)) (node (lf 2072797) (lf 8707908120375079010326) (lf 2072797) (lf 2072797)) (lf 3490079)) (node (node (lf 3154436103) (lf 9298113859841822457880) (lf 3154436103) (lf 3154436103)) (node (lf 48933703852103) (lf 1130517868027969592) (lf 48933703852103) (lf 48933703852103)) (node (lf 15638257863) (lf 140748629147686) (lf 15638257863) (lf 15638257863)) (lf 3391829))) (node (node (node (lf 1543577607) (lf 963853888912908312) (lf 1543577607) (lf 1543577607)) (node (lf 8929043885775664726162) (lf 8265060175009817395246) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 663625) (lf 8560036922513145774088) (lf 663625) (lf 663625)) (node (lf 16443547861) (lf 140753863868504) (lf 16443547861) (lf 16443547861))) (node (node (lf 114358739894408) (lf 963875879145463872) (lf 114358739894408) (lf 114358739894408)) (node (lf 12416639157) (lf 7896125303430559924288) (lf 12416639157) (lf 12416639157)) (node (lf 1108007568553951382) (lf 7674584203072756809742) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 141304358953199)) (node (node (lf 48932092846101) (lf 8264916047727113371672) (lf 48932092846101) (lf 48932092846101)) (node (lf 17248559289) (lf 1130534357749841932) (lf 17248559289) (lf 17248559289)) (node (lf 942183) (lf 8707691955289546227748) (lf 942183) (lf 942183)) (lf 3522861)) (node (node (lf 3825508361) (lf 9297942734051098345516) (lf 3825508361) (lf 3825508361)) (node (lf 99135164195684672269221896) (lf 1130517868967493702) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15906726059) (lf 9002902921859335503928) (lf 15906726059) (lf 15906726059)) (lf 3473755))) (node (node (node (lf 13356032135) (lf 918828887084392492) (lf 13356032135) (lf 13356032135)) (node (lf 103916265447589) (lf 7379562419573154644020) (lf 103916265447589) (lf 103916265447589)) (node (lf 16309199059) (lf 7674737322161552801800) (lf 16309199059) (lf 16309199059)) (lf 16577880247)) (node (node (lf 99516071190675) (lf 1008916274136809539) (lf 99516071190675) (lf 99516071190675)) (node (lf 1564861) (lf 8265060189303468556360) (lf 1564861) (lf 1564861)) (node (lf 12691792317210304249880) (lf 7674584206371291693076) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 17249050817)) (node (node (lf 14832279693) (lf 7527082313574408159256) (lf 14832279693) (lf 14832279693)) (node (lf 97926681079912863791333380) (lf 1130534358286712852) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8929278100447367282850) (lf 8560226089090658467876) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3440955)) (node (node (lf 15771984011) (lf 7822284272944942678060) (lf 15771984011) (lf 15771984011)) (node (lf 630859) (lf 138004547862616) (lf 630859) (lf 630859)) (node (lf 1067481769849749676) (lf 1153055657374416952) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 3457393)))) (node (node (node (node (lf 1204359) (lf 3473789) (lf 1204359) (lf 1204359)) (node (lf 61026049777679) (lf 9298122878036193493036) (lf 61026049777679) (lf 61026049777679)) (node (lf 100344827939109294114897932) (lf 140754334695542) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7449944145) (lf 936857580050448454) (lf 7449944145) (lf 7449944145))) (node (node (lf 1207006482449645572) (lf 864790088998453300) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 101717107957911) (lf 9371900851529957670964) (lf 101717107957911) (lf 101717107957911)) (node (lf 121510330671253) (lf 1153051256106614792) (lf 121510330671253) (lf 121510330671253)) (lf 1153056760913526968)) (node (node (lf 5838921751) (lf 1008922877850550356) (lf 5838921751) (lf 5838921751)) (node (lf 16980123837) (lf 8265105231896812109908) (lf 16980123837) (lf 16980123837)) (node (lf 6241820749) (lf 7674674279463350894614) (lf 6241820749) (lf 6241820749)) (lf 3244301)) (node (node (lf 1466531) (lf 7527172385566955733016) (lf 1466531) (lf 1466531)) (node (lf 118210990497927) (lf 1130512369261789222) (lf 118210990497927) (lf 118210990497927)) (node (lf 1892455) (lf 1153055656032239652) (lf 1892455) (lf 1892455)) (lf 3375437))) (node (node (node (lf 9463472261) (lf 810731500307120152) (lf 9463472261) (lf 9463472261)) (node (lf 12953444525) (lf 7379562416274619760686) (lf 12953444525) (lf 12953444525)) (node (lf 5033746447) (lf 7231862342004387381256) (lf 5033746447) (lf 5033746447)) (node (lf 68727329415253) (lf 8781695128555888640080) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 11745222795) (lf 954863182198366262) (lf 11745222795) (lf 11745222795)) (node (lf 35737953558581) (lf 8265096208204882935862) (lf 35737953558581) (lf 35737953558581)) (node (lf 12618104419557713788998) (lf 1153035863212032012) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 114852565098911132447113276)) (node (node (lf 13745439023113) (lf 1144037459110920259) (lf 13745439023113) (lf 13745439023113)) (node (lf 1040447) (lf 1130512367248523272) (lf 1040447) (lf 1040447)) (node (lf 1843297) (lf 6789149506826970382372) (lf 1843297) (lf 1843297)) (lf 3260709)) (node (node (lf 127005875364007) (lf 9371909843336049639448) (lf 127005875364007) (lf 127005875364007)) (node (lf 48933166964745) (lf 1130534360702631992) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040911015) (lf 9003074048749571244070) (lf 16040911015) (lf 16040911015)) (lf 3408215))) (node (node (node (lf 4764852231) (lf 1008913529116033048) (lf 4764852231) (lf 4764852231)) (node (lf 64324987412517) (lf 8265096203806836424750) (lf 64324987412517) (lf 64324987412517)) (node (lf 6510223437) (lf 7305739390291907379208) (lf 6510223437) (lf 6510223437)) (node (lf 9298262528114529304756) (lf 9003083094431732973676) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 10109185075051545919507) (lf 1008911876090257472) (lf 10109185075051545919507) (lf 10109185075051545919507)) (node (lf 106115288703129) (lf 7896161332227578953792) (lf 106115288703129) (lf 106115288703129)) (node (lf 48934106603593) (lf 9002749776382260445198) (lf 48934106603593) (lf 48934106603593)) (lf 9445881521099734106334)) (node (node (lf 48932092846089) (lf 6715398552731947221016) (lf 48932092846089) (lf 48932092846089)) (node (lf 581699) (lf 1130517865209397262) (lf 581699) (lf 581699)) (node (lf 1990885) (lf 7674728330355460833316) (lf 1990885) (lf 1990885)) (lf 3457327)) (node (node (lf 1333122668064718884) (lf 7527082324569524437036) (lf 1333122668064718884) (lf 1333122668064718884)) (node (lf 128107132035271) (lf 1130534361642156102) (lf 128107132035271) (lf 128107132035271)) (node (lf 8389501035) (lf 8707800052675719594040) (lf 8389501035) (lf 8389501035)) (lf 3408225))) (node (node (node (lf 10268778631) (lf 1008900885470511148) (lf 10268778631) (lf 10268778631)) (node (lf 134702322458773) (lf 8265006135112823734324) (lf 134702322458773) (lf 134702322458773)) (node (lf 1744981) (lf 1153030365385375752) (lf 1744981) (lf 1744981)) (lf 16577781975)) (node (node (lf 117110136283283) (lf 954875284275494988) (lf 117110136283283) (lf 117110136283283)) (node (lf 1564851) (lf 8265096218100487585864) (lf 1564851) (lf 1564851)) (node (lf 1558312547454173258) (lf 1062930883168370708) (lf 1558312547454173258) (lf 1558312547454173258)) (lf 3187075)) (node (node (lf 14765490316) (lf 9297969744653746339864) (lf 14765490316) (lf 14765490316)) (node (lf 112713432342661) (lf 1130517865746268182) (lf 112713432342661) (lf 112713432342661)) (node (lf 7852630117) (lf 9076734923155465437220) (lf 7852630117) (lf 7852630117)) (lf 3375425)) (node (node (lf 59926403915789) (lf 9371810775139363586092) (lf 59926403915789) (lf 59926403915789)) (node (lf 13758980235) (lf 17180876888) (lf 13758980235) (lf 13758980235)) (node (lf 1957999) (lf 8707755023276515573828) (lf 1957999) (lf 1957999)) (lf 3228021))))))
set_option maxRecDepth 524288 in
private def p26415 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xeaa395c8150fd61562383c19b038d0dde1bb8f8e8ce31c1c3c843779f1a1cac6bf85b706ce35e40cd81c7038a0a341a38d751006354477a829d1a1612ec1bb8670900716dc0cd81c502be08c466b80551f22200c6af4f91806a01f438b88150f16136c7c2472b8b6e0d9c3498d5103a2350c0cd81c70d060eaa1bbc14900ae2e3c1ae803500fa1c5c38a881510261e2c395837706f20484209848b01b232ac67b8047005e024c0ba830a8cdb136c336807c9f1b359c7c685b91f1f350c0e88f7c9f1b3df47c5c1d11a863db60cd8f6d03893e2602d835f09720e743ca879910261fc438a872d1f0f01f400181209f0b35f434a8d809f0717542fb4f818552071a7bfc5d50c293a9e0b18ea69efb35447bdc69b1b013c8e0fa830a8ce3357c1ed83a68cdb3c8c3c545578ce2155c3364f79806a136a7b6cf6d04623dde6bd8f758882335a7b9c5b91de93dbe7b78d7e9ee30d7c2d684b707393dbe3478d809edb08cc7784f6b846607127b4cd0b1ecf060c66b4f6584fa04527b1c06719ae01a40c18d0a9ec3142c2154f5f888235ea7aec2ab1afd3d6e0c985a50ab1136e1ae858309120de226cc4d90a12136a7acc0771dad3d5e23a84d69eab122c1bc461986ca186215cc1490972268a15bc2b705fe0ae27a9c01302610e8e1b383a29ea31fc4396428b80e20e9a143c28b05f20a1a7a7c5390a953ad603b8eb49e9b041429884a69e97118c2fe46698ab219a43f58815100d3d267a38a810632276a7a3c313061e0c444f241378a0e14041a486e2826704dc00f81329de719f47794f45833201240d445fd8a4a152a2fcc5fd0aba17e27a1c81f0ea71fe43a94f4182f6038474547578f0e1d5a79fc1e3044d20662cd81b0893b127428a42a59032206c3ad42a1854a0a8418542b1868e0ac279ec0e102613ce62ad855d0c253a1611386ab1d091d3e79c874e9e77038408a4f39903620a20e4c5c303913cde37c85508aa70d942928527072115462a985010aa13cd6418877b85ea1e1c3bd4f3390561dc6408877088ef11dc31d47fd8f2e20543fe4f31833a07bc0174f2f804215da796c5bf0c293cae119861490030d7c032839c8e7f1cfc3f888009e5309341854f27833616fc2bb4f258b7e01ac0e24f23902a1c5a5bccbc104c22de2790c4911e3f20743dcc8110f713a063548e808c6f15dc35886370a293ab60c88ead03493c76197834e9e37147435b4f1986ba0dda78bc8130f291ae635486b88d6f1aa435b4f158d520c5c35c4f1386ba15f41e283769e230fdc28d84169e1f14b41be842c9e0f1abc29e86870dc51b2618c85e70d7913ee35783450a761bcc37185bb063e14a436485d50c65107e29d8f068833106427d841e9e1b146427485429e171ab429786530d953c2629185e11d013c1e35786f31e0b0d143724f038a661b22319c6ad0d8e1b2431985910aed002e00580031e03103c04f4eff8332010c2cc827b035d3bf6027838a9df717642014ee180ea3bea004ce790fb9000600480011dc13bee1b384d10b820eaa77cc34b0dcd3bde2c785ce9deb066c15381c68d4b0b743524ef386921b82778c19b0b720712777c65b0d453bb61b383df0b6e0ea23e5c24d05651c0e38187cb09e53a9e07081348dcf1abc373480387b63b8a003c00700023a9a392c8150e491c1e38388029dd72d9c28a4ee98b3601441c64ee78fb61e42753c0f31d4e13ca772c3df1dc716dc76d474389162682394c0e306151c26384874281e31f3c07887090e5108be117822b06153b862798ea906f13b7e3f887ca9dbb145417e8180874b0d9c1d24edb86ce0e9a76bc3671dad3a2638787348f633a243d84ed98baa184276bc5c5074d3b562e181c69da7066c0e44ed181c204ba767c4630a953b361938e6c8f571eac41387dc9d97043c07e802e821303e4084802e9cdb14c47364ec98a5a1292763c36707553b161b385c507553b0e0cd85c503913b0637786f10dd22bb275fc78d0e3f202438f4ebd8afa16043154ebb904e1eaa393c7f10e4d3a9e75387249d731ab43644eb7902a1e2a75ac5c5038d1ef641387bc8e1f1c3c3d84eb390361d3a3e2c7e70f891c3638687c09d6314d4757c31d02fd3ab63c887db0e813aae2798ea98f163a9e40a87c89ce314d47384e758ab239d43c44ea58a6e3a92370c6af0dc13a96195817e9d4717542fa4825904a189a750c7691022207274fc5670ada184274ec55b0aba1842385c8190bc61c2c3fa862a9d3718143678629104b209441387f28fef1c3c3fb4e999cf2205a367c6ab0c0a1b3a74bc19d033e0c2a3a2c74510261e222f8c6ad065217c436547e9865a1fa274ace77069d3a4e189831114111d9e40d8766898711bc2614e7f9cfe18aa748c075074d3a3e2f1820483db09340f68321061539de73e87808e271aa418c85e30c4e1fcc3fa87130e161eac40c8e769d1b0c8c081817c9d1705fc0bd832302291fa6125829a8f0b042c0b946198b2e0e3a30bc6170aca1862388c7110f091d8e38887628da71aac36946ff8dfe1fa42ac4e859d0a1b4a744c7f910593a1e09381709d0b20b43afc7f90ebd3a0e2f18a0a8eb3209c3ac4e818c4e1af473fc7f51cfb206c40c4731904e1cc273dc82f0e6f1f9c39b4e79904e209273bc6bd09f6111a73ac8130fd139ce41288270efd39c605b8e6f864e05fa736c10502f9) (q (ReplayFast.packedGroup 6 0x35ec10f8f5b9eba335a331c28d0cc63db46a146639eaa198c67b828d00063a440348ed08cc73a447708d7f075a000c6ba83dd1abe014c2be835d06ce01a424587950f221e2c3ed88150fde1f2427984af0cc60eac7ad85bd0c0235ea7aec0c900053d560298e910006059415c4f4180d6066c11881c49dab136c75484f686f30de426d847f1eca35f2685c5c11db51fae3f584f28f2b00ec7aa44f18b7a3b6a090c1211aea3e7c7b38d0b01c2000c020806900a6359c6ba83bd1daa048409d85a306be171c0e9808d1aa20fac7ba80cf1eba35ec1ce879510261f1c7a0847f031213c27a0c36501c2045416b8f41026a140c280853509a619ec74e83909ecf35d40a281209007164c40141ed868e07b276acd4302423d9c67b8f87000601ac09d8f9b1daa342a7c3c1211f033e646a84f698b7e18427b3cf9d0241133603584cc8e2b185c6bd41218006048438a81611f4d3d8e0648cd68e2b1c54748cd0b1f4a000a38ac71500a6359c6ba83bd0006048402085a306be01a40708f5d073a1e5440987c709e611fc08a82d71da11c5638a80031a8601ac0908e911f4e3b561538ed09d23000c0908fa7000601ac02080530b8e0384046805707d61a8c06783650b2e12841c885351d15310e14e830a8243359c6ba812119ee310c6bf86911b01310e02983bd096e3dc43ca88130f8e13cc2468e908e5b14f477c471580a60ae60e98d508243359c6ba8d5100a60484157c1d31a85048602983bd19ee168c1af8003033601ac0908d7f0b860abc68584b9073a1e643f8872d1f22036a157ccf7024235fc001806b00ad048602983bd000612dc7b887970f2a2054409871d0f8e13cc23f848d091635f46af859706ca01141c884050006033c0648cab19ae00dc048809e80af066c1578ed48007014c62181dd1aa2000c02d80571acd000e0298c4303aa350c0cd81dd1aa2000c40780770b8a342c7c081c48007014c6b38c4303aa350c0cd81dd1aa2000c7b18d0a8007310c0a18053188607546a18f6700a6359c2d1835f18860f0415c84af073a1e643f8872d03aa350c0cd87150006048238acc4300a6359c2d1835f07820ae4257839d0f2a204c38a807c8573014c6218d6703aa350c0cd81dd1aa23d8c0298c4303aa350c68582b91ecf01bc7b34f5f83360aa42e181c28573342c0298c431ace0f040ea8d43033607746a885c71aea0fc415c82dd038208c47b441c78336071c0e2829d045d0486090828d1ebd13360cd84cc8f6f206c3db4f5586ba15f47aa4f8184623d9a6bbc35f1aed127e03b8ec4893b127c24e4f77891e3dbe1ae83789ec70a9c0398f5f9ebe07020e4c07303360abc0e44f5f846208cc7bb480f8336203a748cd7d0d2e36026bbc4b90739015e02c80570336350a3e0c4ff0f8220443ea405780b2015c6a18d0b101f0a9c75a472f80e23b1a2d7c7df0a8513362e18f8080a73d7c02983ad1aee16dc1b38e911ec635dc34c8d7d0d2635fc3168f870b5e35d47af8053075a018425d82950cde203c3be872f01b633dc2668c4300da12b2266cd771aea3d7c2db8053075a0f2c7b740db81b6050409044ad82ce12b2264c4cd09913a467488d0a89a30d9c03a84d107513e1e6bb8f5f0b6e0d9c02983ad1f0e350a7d1c5b7074f0d9c1d34f639ebe35dc2db8053075a0d9c7b183a780da0e9a7b1cfa31ec6350a7d1cd771ebe16dc1b38053075a3e1e03b83a69ef716cc2e74f6f8ee6357a7afcd6700a60eb46bb8d75077e0ec46218d5f0b1a032466b85cf0b663d7a3b9c58d0b9d1c662c1848f0c8912b6020808c86ef209c3b982f480a735dc1bb8053095a01dc03a806d1a86342c6218f6f0d261a646ba8d7f1afa052414a85af097618b4337880b101e1fc43be87190e5e3e1a7b7c0771a8601b47b1cc4303a23542256cd7706ee3dec7b18d5118863e8c6a880731a16359c6ba8c43095a3dba7d1c1d11a853e262b68614895b0a4c7c4437786ee310c6bb84ad1f0b0d9c2db83e3074d3db60cd8eb491e71a0c15b479b82c20232256c377188635dc7bd8d670f36172c7b68d431aea3e146a844a98952140c25647cd891600ec27987c90f9a20543ed878b101a0de42aa866e8f37359c7d388f31aa235d47d48d43011a010467b81571f461a2c3cd8d7e9f5335d46b3819b0b72071c04682af008a01046bf8d5f19ee12dc24581571342268c23a84a50a02134a479cd511aea23cc6a18f859ede1e6e2d88065096e0a443cd8f7091e735d41af819b0b72071c0e2828d055e048c0958d7f0b5a12dc3cd839d00be335c04588f3010a02fc017479b8f361f6c406866f0c5a3e123e7c0db09160484279872f0efa1f3a7d3cd0b1f4b03247b34fa399ee35446be828704ca25d27d0c68309b13e7e0a88cf69f3b05446ba4f9b828a35d27aec4af096e3d7409a438f86ca0e3a7ccc15d1ae93dd60648f749f2f14c40bd4f958aba1852401c3650096200a7c5c78b091620543e484f69ceb174473a4f7d84623bc2401c42907191326264851486ef35dc1bb88031efa35e2401c57f1afa1a646ba8d5103a2350c2dc88031f16359a7c9c12b02e13e4614681c68ce719cc2bb4f8f80b63dc21bbc3771aed3e361ed85ce86ef0ddc7becf8d1ef93e260a485ad1f113e362c481d11a86066c2dc81c50462173c66b80551aea057c7c58d6707b63e446af47eb895e) (ReplayFast.packedGroup 6 0x3c467082ab9ee212dc6bc40f185563a9c09a868d198e036466f8037091a03c237ec141000635ac0a08d130dfa000c21d8cab00d2033c79e843b195202445c78cf502a200dc6c7805d032602f4098813301b20a34382874703751e1e17d817e8dfb022c3934141800601b40a08d4b199d050603680030282336c30f8d8119b9050603680031ab2050421e8ec70b7a361a0a0c06d0006335c0a086fd087a3b1c2de81831a211bf60368f3d00da033c1ae805d032610f46b18ec70b7a33ec657803b0f0e0244005c7890f1a1bf438f800a9b1315040a88d8882831c9c03683ad000605940b3805d087a3b1c2e085bd19f634446cd8295097605026c7c7f110b903c607884f699af1c9c1ee806d19ae000a6c4cf8b0f0d36062de8ec69ab301b4001843d1ac63b1c2de81d31ab10a4e0a58293097626226a5c43d1d8e16f46a54d63887a3b1c2de8d8e99af10f476385bd1ac51fa601c87e8960b10ec001481b8b063dba405c11b02322aca393ccd70e4e33244058b05103633546c48d81199136260a28cd89b03268c25c8cd89aff0bdc15d4d7d808a16341c64d6b88763502689c5a50b6235aa67bc31d02f92c1640d8cd719aa1c9c6648cd9097233dc40580030a822c142a887db0fdd33de40d880b02761c9c0018cd71992336c67b8cd8897b12f46c44d0d9a1a12dc6894d7b873a35e63cc8edf09e935d634c84a69adb14d40bd4d678a16152a6afc06b0fcd354621d8d689a8712e425d8d7099ef335403184b90b460e743cc8edf0a8213d266bc81b0e4e000c21d8cab830634225c7c5411ad1209e21e843b1ad918662508618903701b41d2481980da1f3a40ac3ff012d204e2c485ce8e4f1c9c00b806902620214393c069074a1c9c001808d02ca334421d8d4e8fd3103c78947db8b66173c3778e9c8e4f01a41d2808d02c21c9c00180cf0fb61fc43f448119d3a3dea3f4c7e90fde10ec7bd8cd9198e16342c5854119a612a42458afe8fd333546b48cf5087a15046b68f7b1f2e162c57f848d1add1f6e1d280030fb61f9c3f447db80061f6c21d8ccf03a6336a3edcd4103a635aa393c0030fb61c9c2c68f7b0fd12036051802e9017115c00148098a560c8c0bf47f98dde15423f8c52b02f51fa63f487ef887610e466e47ed8fb6000a3f4ccd5087a35b23edc7db1ad20ee46c147e784661f962df81c48e4f1c9c6b483af1ac11c9e1e183b71ab9004639380108fb70f3c1db8d6a875317141d447cf8b6e0ea20a0c1410f9d1f663548f088faf0c6474742ad86ca0ab2364c6a90d9113ee27d841e8fab114478846bf8d521afa0d2c19103490dd61ae837486f70d741bd4795857e1fa20ddc19303750e761af839c8dab1aac36a46d18d561b4235dc6a90d751af635486bc8f0f0f243ca47398f0e1ce23bac7e70ee91e9e3f387e48efb1f9c3d3471b8efa1c6a382c7db0e091e963fc87a48e931fe43a4476990221da23a5c81b0e951c0640d870081bf206c06f47a190361e823bbc8270eed1db6413876c8fa71fc440541eb901207aa38ec8150e391bf640986fc8ab31fbc2ac47d18fda156227fc7d509fd1de63eb84fe8eef1f4427f47758fb213fa3a5c7d309fd0bd63bb82f48e471de417a47018eea0bd20f5c74b03d5037e39180de80231c0400846fd8dfa0042382c70500211fae2de83a28f9b0efc7c7428b86ce0a2a3c8c19910311e2e0cd8f2488ef1ac423b471586d23bea372c6ad1e051b8e1b28efc8dbf1abc78246cb80e63bd231dc6b10c7507e60ce81f88d8f1abc36f46c58d5e1b8a361c6af0dc907160cd81c48387066c0e1440386d2100a0d8c199036106be0cc81ae835706640d541ad833206b20e0c19b03810e2e1b2838a87230d941c846c18d5a1b1a331c6ad0d8917c635686c287530d9c1d44257833e095a0d4c1990351155e35686ca871b0d941c6438986ca0e2202bc07300ad13462e084d0899f01cc7b9442580de3df21d5c3491e0d0de603b8ec286030d9477442b98a6617c2157c05f00ca333a156c4250719048618283010565000e0018d670242017c7ad4053805e15a40e2400380a63a44001880f1f01000e0018f631d22350c00182ad07ba357c6ba83ad00a604ec034805d02a233dc1bc828d1da10ab602980031d2201a46ba815d1aa212b47cf4053855a000c74880691dae0ab46ba805305723542029c2af00a50ae60018e9102ca01a4029808d095a011401f8cf71abe122c1e48f9713410ab600182b91a8617142ab8e9100d20d9c020819b01c200bc77083ab099e1c545c786631d6a07146bd82ad03e63be40678243045e025c282854b00a6186c6c08d790d821bea38acf410005198e0cd80031d2201a47b54557800635d415c8d430b8a014c1ee8d5f075a0d9c748806919ee122c3ca878b102a1f243f542b980a6198c00183dd1abe15f46ba83ad1d223d543e6804101c20de47ae84af000211fc24481151afa09f415c437980063a447708d7f1eaa014c2d2819303a6354406480cf19ae32ac01c8f5d095e0de43c887db0e8e20340dd8557043a087c366871486f33a4407080030082014c2be835d06f13d760018e9100d23cf23e6c0530b4a064c331800307ba357c6ba83ad19ee1e543c887db0e8e1f340dd805d1eb51f361b380031d2201a43318d7507ba357c1d6835d1dc235fc02985a519ee1f3425783ab0b7a))) (q (q (ReplayFast.packedGroup 6 0x5fa689c04d035134362c781aa9a1314ac7574d03835606a42ad8013038933ee295817e99eb01d41d24ceb86820b641ac4ce1868e310c11e4cdf82c23cf266ac157091600ec7558f6e993b163c02181ac90330f8c40c40e581ca00ba40dc0e304ad08ee247881a80df01bc11d456786ee1d3410241418ace3e22018c0311b82050464e8cd503a237c266ec0490359336e2cc81aa99af16347c64cd599ba335472d47178b361c5a66ac0311b8205040ea8c9c842f013410b46358c6a095a661c04d0b3209fc0d74c118f7e12fa337c04b0715083e2cd80510721025604a8714806300c411985bf1f2a00c411985bf038a004c0e18141193a30441078e5b03ba076c6f88d9705460a74337420f828232740188c1119ba37c40eb8d97035a06bc1078209049a0c2c1a486168f9f09ec0d7471780a20e3a210c4210a290f7e0278618855b012c156428b88de09de20d87a50ef109ce2c68ce0842f163c0f6c279035d071e03a8ee2828f16dc10b4059849a0ad2018ce61028e071c72d8273038e396c0188013028232740f68dc1039a07446cb8df100a2013470c8d0303da37040a08c9d00b239440aa807d0e2e3adc26d86991cc9085e1ef828a83db109467584410f9e38b20e3c0310026050464e81db1b2e01440268e191a06071c66b8e2c838f15f40a08c9d079a076c6cb81dd1be207546e08c1119b6203c2e28ceb1a72071c02a813f041e09dc03e81ab0e2e166475b8f771cc9051e7308141193a304410b8cc3028e07b46cb82731cb607540ee83c11b8237c46848e2c84e707b46cb858f1ca20eb40a08c9d077e38b4117c5b70b9d07b60a08c9d075a076c0e68e5b1b8207b471680771dc507b60a08c9d077e39420a3c141193a337c1178e5b028e365c0e681d71b8237c426781431a71051e0a08c9d1822163c0d781471a7207b46e081d104e637c20f6c07303d909ce0a08c9d04f2340c0aa8e50828f050464e8147027e37c413c8d02845f050464e8c1103aa07740ed8dc11be2365c66a8cfb038e156c0d781ad04e60824117830b0546070266fc141193a00cc6088cd71c5a337c675805500fa1c5c38e8cf51cb607540ee81db1b8237c46cb8d0980ee17140e38cfb841e09dc0d44cf5828232740488cf51b2e07346e080770f9f10f43e74cf58b6e050464e80330b1e06b40fd80a1080a338470c840f1c8a0f7c2e74ce187b60e3266fc141193a336c72d84251b8207446f88cdd8d3639a266dc071028232740ea8dc1046233662e281c499af10e47228441019a33aa337c1af035a09dc104830a842f050464e82171b2e07346e081db1cb6109467581d71be2133c33742178282327466c8df1042e37040ea8cd699b3050464e81dd19af396c10887ee842f304410b4cd580ee01bc716844119d5085e10b8211035a3d142ad855d04e6071c117801d038607e4151830a842f09dc10b4cd380d60232668c7b909fd333e12683470569332628084d6998f156c76d4caf816610ba655c12501d132a6034816501191fbe2c781ac8fcb14242a547cf9dca3912390c48b1edd175e32d84a8842f085c0d441ed8b72163c38381c5035e07b40d644f58b3606ba1eec59b0359050606a80c919d639143f280c919d619bc0648ceb0fde035472280cf1ca2175c68181510a8210ec716806907ba05043908edf195205946f881d309ea396c25787ce99531fc44d241418bae340c0678cc3006e0324675809101aa39140a0809f1c3210141808d7d1b2e073c72d4ca5842206b21bac37509721c0e3818798971f010c0d447ef8fde035472247ef875a39441e783b71cb63e8c71645d7819233ac02087ef1a7205842eb8e2d01aa10ec72245d780d2035404683dd9c8a032467583ad07ba0f8c72d85d70fc91fbe064818319d51fa60368f848fcb37046af843d1cc11f4e081876f864614d40be45d79c8a38642eb8e508cdf060c69c45d7839e074c6cb8df1008636246818279019e03240d48cc319d607ec01c8091081e1fa475f80a0886b1dbc14d442f885e141421a423b84761f9225ecd0d097212f21bac0631aed0abe3248576841b18b426d866f0fa61e3a005c375055e335400580031abe1fba049c20d0bae024a582c74b0fbd209e2e181c483eb07d42bb47c98cb619641c844a189420e423e3c5650be5024e04981f88e8f350c68443758006002c03587e7104e0abe005806b1d890a4e32d84a281e316cc7bf400b8e4e03c41f1800b199e335415785b10e4e0f8c66a8cd9075a000c1ba8cc909720a4c655839c86eb000c3938cd90a820fa466983e319aa0eb403487c7019e329401c840f171e01a41ba848b0e8d0dd627b8ea906e91f1e09d8161198e00ec24584f70f921f1c75b8f1709b63dc466f868b19c1002e39380f107c6002c5828d4080172c1400542938a82051427a414180760244780400b80ba064c39380f107d20f8c1d680031ad235740458081019e32a40488039081e050479e800b195e136c14986991add002e01c835d00150a4e6a78d091ae20adc1494caf89b61a2c6b74141995200e467a848b013e3afc1ba40f181e2050466c46fd86920c2a0a0c0f10282354400140f182821bf46678cdb19aa344c1578727075a000c2a080f11992051425c8d7a99573b7c3cc40f180d2000c2a08727075a074c6688165019e32940788b8f82a21d1e79e8cc681e3) (ReplayFast.packedGroup 6 0x3aac2f1831915613aae5858af91d2317947554e7b8b2a06b24f5c24313d639ea558cfaf0d7927ae19d831d1f5205fc0be8ceb02063a4455a8ab913d62ac43b88eaa9d2305f4075817f1f1a282c4ee82c11d213e3604c8771086a0cec5458a8f150a3aae22f8e8e9cf7273418e817f02fa33ac04c877101d6040c51c84351455354619d81e30c120fdc05e8d4f844e353c2234d3d9a121be406985509a3f148c35e456783c6159a4d1ca0b1f52179457d46398c72206a4b1ce7b0309088620382210dee1be437889630312281c5858b0d0632178c19f8243149e078c30386d3105220b4759875f1f5926161bb874d0401258e4a789a7134a26a4405c3190a3a0d0e2f182f5867e3aaa110c40706860624110831d1b8227ac50383370232342412180b1139a258c50042218686062418e8dc1080e0bd40bf8221156a090c0588d5914722ac4405833b12c702f430483f708a63542110c31d02fe1dc40be80eb013237041648119086a088412180b1149e28ac5268d5905c204cc22980d31a3d1d76170835884430cdc0f181b50eba08823b8c5dd0bc6179475c80b115f1088605e82208ebb1d6c3ae8eb30ee23e9c174829685eb062418e8dc10a6a14dc2958af70bf22ad458585e504860b2408c86a90632293c0f181b505ea092c54582e11a46369c27dc07303810d0e18e8dc1080e253c4c283370686269427d85350a6e267c2fc85e5109b117c2358e4689f70c7412189631b8226140bf817d1f7a026405880eb133e117c21a897505c20d641a28e8f135110d618a84fa86870c746e08985066e14ac6848d5902fa026409989a301d6047c4a78fbd1ab2268c6e08985086a269c18c84fb12ea0b841ac8343068a258c4d486070c2e34f227dc24b0582068c1348f8d040d10d6426884909f61b044d4863d0caa19944ba824b05820c547b284349f7b17742f18eb9134d3eee2ca81aa9cff19f43624723836a0bd619b82f50e461dc43af8e7e9f7314946ac4fb783460804178826a9f6b0c7407581789f670ce47714fb1863a0d627d7c1e3102e207c3ac87531f5b1fdc1118201039e18927d5c5990b2a155a7d4c0b11d613e9e0f182049f4b179c29186be9f471bd47cfc32b1d713e762f18ec49f3714ec7ccc6ef0a993e5629186c89f230cac7364f8f86223d943c0834f05de0bb4102826d1f1b1da43a84f659d661d9c7b24f8b86220b2c0d18641069e0bb41354f898f4e3e1e22c85429f0b03ac2494f8387ee106a7b3c4530c553d9610282f104d935de37a8d769e0f16447c14ec586663d52755c6bd1cb73d9c40b4d398f721252158c1bd056132ee228854288170c5c32086ba880f396c1228ec51e0e264446388cb064e39c47668ac915963b5c5678ebf1d6a2b4453b8eab1a7202bc2828179020203d43718f310c820c5c354851f02e23e1456684dd08de12543da87b90eee207435f8407081632ea798c327015e05e407a81011a72141403f802f1e623d927c2c3171196231c08b8129025600bc7988aa7012e0cdc12580b9030a1ccc3b38e7d04de1afc0d085dd04353e0640b8f7d9cf23dda7bdc4950f6a3dd61fb87769dd301d40b840ad88ce149c2a540a5815a0292716c6a90d7a205c40f8e790f4a3ddc569853b1c5a149c2928ac91596114c1fb8777090a1052716c6bd103e1e9440b86a91c5a152c7ba8ee89eef0cfc7714f758c7a114c1fb8777082a0db424284a315953dce41887111edf0c3c165834e9ed70d3c3bf8f679cf23b8a052c0a5005d3d9606480969ec710c47aec42d1eb7164c1c74f098eea2082783ce5b1dae0c9c0c58331015e26940bf8ea502f23b3428b8b0b02062bfc545864105960c4c74a86ba9d8b396c15e8ec51e12062c76b80af134a0c9c766817f1d4a05e457f8517161603ac0818a8b04963c1a73bc34f1cee1af27aac60510493cce2f086b89e133b1415e82451cb63c244c84f258d7a3c4e6a184149deb047c14dc66505363ccc3684e2d8d52142477a854b102e119c71686bc9e130b8c53b824b1e113c461fb84149e1329dc75f8ecd15a22b2c2908eab1e0f19046c44f058216129a75ac3211d693c0e29d86eb0a993c062f084149d5703ac1938eaa9b130c5c6c486ba9dfb165c1c64efb8b7e070a76bc3271dad3b161938ec49deb11b428487770a960fdc774c46715913b161228e5b1dae3b12772c53b0a9511e623c80e89dc718143694ed78a5634e2762cec51322062c4d24ec59d8a0b7455a4ec583160b745534ec39196062c47c4e7f852e060c11046b79cfe1ada75fc0af1d493ad60818eaa853306d414c4eab815e05e2754c5291ab13a461258e909d4f0fdc2234ea19ace10c2748c33f0c0e06d4369882b105a1dc43af8297030608a2747c60710493a2635c86bb0bc214845794e69904239963d385429cb7061c0c482451cb5398605e81849cb739142958ace9ca301d47684825904a1b4a722c3271a7138b62f08ac89c333d0c1004df1849606d4391875f044537061a082db06b1366e2e083a28f631ec42214d9787ee361a6c7ceb90bba106a6a8cd51088d3626750826c9b0f1b4c3d884469b0311d42514d7b822205f26bcc77d105d35de32a86c09ae31dd44174d6f8f7212426b5c6530d81358e33286d09ab314e42a64d519d1206126a7c7630f65352e3e2882e9a871df44104d41903e1e9420d4d39815e)) (q (ReplayFast.packedGroup 6 0x208c3a98711040e0d3c0d082bd0502093c017807f02e5120e5038af70bca18f447a8619161614dc3b880eb01ea00bc03f84831f1d18662f283111f4a207c3a986188903281c31e83111d4a3d8c5858aff0bc61ae440e88230ed21c4455c8f8b15150ffe1fa818b140e0cc4761848107fe3a9458583110bc63d8c57f85210d7a208c388881d0ed23e2a240ca07062223d404c80b1014602ac57b85e509022c2c29b87710eca03d4545802f00fe120c1a787811d6618660d1820689070af415f8e871569120650380b115ee179404c83110a461af440f88230ea61c44103834f03420af424081a3151512060818286884331246c681d51a910ffe55c8a8a87eb3b0c4f98acf1f9a120c5648535016205ec7528f63020203d40818ad11d060ffc56780b10a6a05ec7528ad11d061474354810314ee05fc17e82f71ec62b2c08080eb1f9a178c35e8817103a207c4108e790ed21ee43a987f70f4e10847ad83f5089a150c26e8f77159a2b4c29e867b0dce17fc3118a8f0b8e1a8a1fac42d07ea11643bb854309023822210cad1159e14743548e670df618641b68499093611b42378541159a390c29e84208c3310bc2198e17089a0fd47e5854287ff2b4428e8acb118e27cc30c85e30d7e205c4108e790f4e3f442178433089a143c28583ff0a8600bc26e8f77159a2b4c0948eaa9fa316442fa856d0cbd120e4f98fcd0bca120a7e7c59903613f3618c831515a229dc7c6c5370ec9120e4f98f8d09062b427e4c2f104dd120e4638ec31d4a028c05585370ee203d4017832b1cda2b2c3b28a7701320fdc567845f00fe146c20d879f0f521d5c241877705e60812241c46f159a04a42414fc586963e8e33d853d0d89120e3d087df0f521d5c3d1876908be146c2a18483151e05c27c6cacf0a3627cc35483f708be1b244ee8817103e1ddc3d284150836120404c8acb1ec704147cb4eab8cf6135a741c103020a2b2c3208a7695730c8c7c64a8f857a3eda4eec51b1cd21b2238ec8171cf2027e2a5853b1eee2b4a01fc09f0442101c2958fb113ba2a3c568871d007e2ae26c7c7751042102a57dc6a908ce2b247d283f71e112ae65688a77159619044f983150d761c9e40b8e791eee3e6c569403f9f6229dc4f9852b020a05cc0bd8fc9007e03147a781a903461c9a38ec5210a462b2c38e8ac8951f14ac1958ea51cda02c45658ac91572147c04c89f3089a17941fb841b0f3e1bd47cd8d5915a62b343558a0b88de1dda4eec407013e282c4ee8fb10a563e6c2a58551151e142c37a8d8f0bf23a0c57d84530596377a505c9dd06623ec429584071f362a3c165852b1f36119c57d8a0b0bca0c447498eab161d3a4e0698ea49d133c2435e49dd813e101c4ee4a85820a12924eec9dd0a56152c2858d8f06623b8c74c8a849b1f14ac0588f630fe12a162a886f50a56152c2848fb11b1e28045428af90bc63c5431e86411e9a2bca6c7c6051d26114c54487d9141127764ee852b0d560cc42338fc9020a363c5018a0108de3b8c28f83f71ae1363e233844d15112bd6295832b1d4a1bd404c8d8e951314ac7ce8ec50bba17947d18af893bb14ac4ee8ea50dea02c42a88d5915ea113476249dd8a560cc47d889dd1512281458385e31dc63e74414844d1cfa152c78a85090c7a19047a68afc93bb3a4c29583311f623d3c22684671f9204147e289dd140628243208e5b1d113f167ce8fc515f13f2e24087769f9305cc068817a9f8f04a40b84fc58bca3b127b1c101020a3d8a7e1c5e51f83114c7624fbf8a761bbc7dec34b0d85027e171809e9f6314ac746476582061dc204fc221080e1d9404f4af5940a179457a4fad81623a923b2c76515731bd42a84aa78a5214ec375854e8f2b0cc47b54771865605f23b2c44d154e14a437a876513ba0cac7528f9b0ee23b145474765889a14a415e82dd1f3635641958eb90d82177431e8fad1572047c3b280eb02f91d96125830f04da1d943b687950cca282c752809908692ae67628ab89f5b3b145844ef586563eb47524aa78a520af453b82dd1f361bd45538ad31ab20cdc1258ef515993eb621386e4813f0b741108407013e3d1c29582bd1f363eb41988f6b1d073a0c5874fad9e8e0cc47d68f6b161d3eb62958eab869e1dfc3c08e791cfa3b8c35e85210a462c0c57d871d820a0796058817a813f14ac15e813b13e629dc5688aa706321aa42f1833704963e6c56981a3130a079429f818f0e763ddc302871d10522094759876708a6081c1348037013d3a162e181c29a731bdc1ac4ceb85ca3ec2586c31f1d712ac60d1826894a70cfc74249cd8a561bcc4e64a4d86360b7c1ac422783c602f41134a399a722072515c60713d70cfc36949cd8a7615324d1c4670aa121361a286ed06b109861308d94844308842038d3d109a1bdc37889a31f52090c5278a5314a2293428e89cd1f021b224d1c84d0de21bdc18e8e6d1f5227ac0f18a2b161a2c3c4d18afb0a3a0c64364881f0ea608141008099034605e40818a8e94570cec5588eab0a3a148457f49eb940e282c504851d15612136172884d068a3ec2426c2e5048627ac42689cd149e0c747d4853719d629342fc8a390bca117c6f98e470582034c5158f8d820605e2426c9eb0a2e3ea429b85f91562268c586884d15f52ac619d86071562281c5048a010bc2117c4124ab18c0e) (ReplayFast.packedGroup 6 0xa1c0248178840b0c641028f430d7d315e141830b034207841004c4d850616547f04c3b8a5a10aa33acc4d1876076462b44958a22141c252447b8f6e125213ec27d09050ac609382b084a311ec33a864d04a1406640b90179cf2358a097c069025d400e8018c5aa02b2f1460581d91731404e075816ea02336a462d81d71a99403e126867d056540362f08ad8a0173bec74286e0a01301ac38350078912374a802ce8506f2070403984d8a007312c0e78c96a0030b44162898a9ff33fe45624fff8d0e1b9a7fec65b02160a1a344c5bb0d113fee3078ef89ff306d45354ff782520e7c26c4ff586de10627f9c19f1fb53fc635981f10615069e19081a70cb20a0a7ecc5e303c6080205bc0b71fb13fbe23a8f4c9fdb173432c86a29fd701cc0e24fe981f604340174fcf8a5a3f3a7f3c11f13753f9618282fb05053f8e07b802e9587262c08d8ac284a3094431d46718ce208ea7f0c283050a01340d64fdf90fe220c2bb4fdd8bc62842396c67b0e593f6e127802e9fb314d40c04fd783e608f20face9703ea0c2a7eac0490fdd3f4e02583909fa301ac0e04fcf86fa10aa7e6c3131a3d3e963078576994b01246524d7b864635ea68fc5e11a3d3e7e08584a89f170df425446818aee1a040df82b28d0319dc34085769ef7106c3be87549ef30c8c0be4f5b867a3a3a3a1c3cb0e85081e2cb82069d5714c4755472188ea2a121ffc45107fd00ee01d872083d706540f54d638672358a72dc3251cb5102e290840a909b0c7c4264f2f87963de211dc03b0475337e0348cde9e2b0c647d24d7b8a6235ea781c5291e05128618e8e6c84eb09d425041618b2e05821eec05107b923d629b88f49afb0fa46be43a980ee0ea23c8c0510f213c1622c8f549d8714ec1a486c4840f0e2429a82069d570444744c65b094d3a1e0588f62812319f415a4037864639b2008c091006e0042261c4dd09853a0e1998e8e9cf71404284865b1e09396e32a86629c5b14d40bf46738cf219ca250c0e30c69058602784a0826b01a407081610269385e2ea8e098b7a184266cc0231e5d25d61f289748e8705543a14cd787e600fa57fc3d90847108c1804ab585ae0b8c09942198092086238cc051156919c6338871895f7172401f42198b2a08640d64af78312061c4704af5877a00fa569c043156908be2c4822e959b16ec30a4acb876200fa55ac2131cf51f3e2cc87ce954f0f3401f4a8f876a00fa545c7cf035e09e425340f380ee3362008c01101e51b262c9804507ce1b22544c5b9102529de32486c0947f192431d49f38b6e335a13fc04d04fd26a600d8576934316cc308499186ca0d9c1f749758b261b22381c5650bed1b26211838c8cbb024405040538336014a327c67b09a5176625b87031ee1175e35985d90a29044e08985d6808f3a94023848284ff09fc7e7440786ca0da421543ff8a363e0a1fac64f0cba15da1efc3f307da16dc76342218e1e1f0a103c59707be0e3c05a81808407081c1758202813f14c44c8403f880e088401f83ff07ea14ac04f8331030e253c18886c91f3626a47718829106239f4388834f12ea269c4c8c6f50ca623d24bac94f1f2a267c0588cfb06460b2c4ba46c9807e088436483ff07ea1fc40588991007e027c0c382210d92120c4d383ff07ea1fc4058899f080e253c18889a10a5605f419189750c8228fc7d246c9813e061c01f89a104420ffc1fa86c913e6267c0588ea519f6269c191852112ea102c51fc8171cf2027c0c38331044200fc1ff83f50dde3b8c4d449f38d9227cc01f8407013e061c2f2894e93e7088401f83ff07ea027c0c384531d8a1bbc4d446c9807e08841ff83f50d92264604f8187007e08841ff83f50a56101c4a78551089a2a247cd89a88e3b1aa474446c98a56119c058854f0a161c7204fc221007e0ffc1fa86c91592119c04f85508e3b10c4216804f1eb5027e110803f13220ffc1fa852b0d922b24233840713e61c747a78acd023602c467d832314ee1fc407582fb061a0bdc7528ad11196231c3778ad3067e178c5458acb01fa043c04f854b105e14242858737094610c40c28385017202f42fa809701ae28fc2ea802f00d608f2545c5210c821afc78f87708d930884203803f07fe0fd4295871d0d9223d44f98ad10bce148c18c84050bf238b473346c984422a2c01f840713e60ffc1fa86f515a60cfc56885231cb61b22545c221007e0ffc1fa86ef044200fc1ff83f5134b14ec4b1c52b0a9923d619586c08e4f3df43cf471d844200fc38e832307fe0fd42958cfb01622b2431e840713e6195456883190e4e3e9238ec63d044200fc4c8840713e60ffc1fa852b14ee0c5438e84671592269456588f5159a35647cd86f512c5269631e86531f36258e5688ad31f023e9247ac46715920fdc226831501da11bc270851f092a2bec3dd8ad10f4a2bd238ec63d044200fc4c883ff07ea14ac7a78acd0e3a2b4475284830ca62a9c05880eb15962b4c564846f09c21aac28f8f7a8e3b088401f83ff07ea14ac20389f314ee18f42f1871d1e291dc623784e109291d962918d411f49120619f896287ff06240c5899087eb2b3c0c389a4807f0884203803f1d860fd4198818b09020ffa30cc5371f3d120e29b8770890318f4503831111ea120404c80b1014602ac57b85e509062a2c191810302fa14dc5858fa5103e)))) (q (q (ReplayFast.packedGroup 6 0x281a6e3c03d039639ac6e3874109123b9c1bd4e6b834a072c1318dc69b5f425c6d781cb1bb129362e6803e940f1014122909d149a090c5028a07142e278c4ea86410c2a18247354a07848600fc2308c5b01aa3922502c52d0946143c61d80d30865253e2f18245213a3ab4503894f09ca13ac502909914053ab6756895709c613a44aa909912a53ab627784ed09ce285c84c8a1c99df00f424482631d59316e62d83cb133f35940eb8dd2845342ac2c685890b1e17342ae86930d1616d4347899f0bc2178c1148fdd19dd316e63a8c4b18d20ec40e58c7f01e6316a7eed09b048a283450084ed12a133be2f185e119de091450084ef12a133be1228fdc8453178c2f0866319de08a2724c0031c163924858803d09123ab6756837aa163000c72482631bc108a62f185e1149a091412190551402277c4e784e3141e1a0c33d89ed04522852677cf37213629341228243019a185450689df139e182432080bd19dd267e34786930b1e17342c4858d2156267c34786930b1e16248578c9f00fe090c4138cc59be636640e58dc2933f42bc64f80d5019e391c6628df31c36103c1e1815d133d42be6cc81d71be53b562448ed4a15b37a4854d0a91b1542ae347858f0d2637a46c581cb1b6e429c854c1d71925429e0358243104d42966c581d71bd1428e274803ea143394c2448e1aa13f0c6c8408358949b4204526509b8a4a426a84ec4671ec3149c7b08548a137128c284854ca13314b46c050979ae60ec46b24663863e198a84ac6f511e90476125811c961b1bdc58650838caa420a82fc6f720bd424e1a586e0a123068c001503b8b6e0e8a79ac6ab03c63cd45154a398816190451c500f867e06127dbc2d7201d2a162988a848bdf0ca42f74f65866e40ea38ec3130e390e0e18a8f6485270c547db41138d06134a072c65b0c8e044c14980e5095103fe32d838301fe129a847cad109de266a83bcc6f078a32227d0c18b20ed2c860958fa0960f2c8458384dd16012c8627184e916413ff61718ffc849f138c274891881ef03dc127508d8b8a15da845ca6109ba299a844cae309ba2ba2632c04b071910a62148c64a10f015c26950858d7a39f41998781069d3f4e6da8c6f1fa63222841c3250aad420617f82f7050541fe08181729fe714dc2ab4fe9879a380a6dacdb51c1a0ed47124fe39b6a31bc7e9c3b318f136d61e083cd1bf5369628d851915a932ae28d851914a9093e23e824e87130c041c486e30b2e0a1a1c5ccab0715355628e851915c5351e6a3899509ca2b7a6a3c4eb09ba265a4dbcd47136e13945904d4789d613744de4cab864604340258178850b0c8c7f98285050606647f4424f849e32aa07fc0ff005d34fe70f8e3307823202632c5931fa5311e0208fe301191bf6357824d0df919d66238d3f18ca073c0ed86749a7f311c0ee81d30ce9319661e81d51a7d311e6238c650396075c33a4c659b4a07346324c479aaa351c0e88c469b07360c6da81cf03b631526dacc4503aa35126c1cd83191207346da507d86220c4c442507b8a3a146c56d507986463f6e74b8fdb061538b60588e2ca0ef06244215075941213bc4ac43359cfa3e5214cc335053141ce28e851b0a322c4a3b2c5e706321d92838c5311c8940ee08f81848c97192c81d474f9f4e1d3c5155029a05220b2783c8f51e0e1862837c5910bed37c619c83150d5637c2836ca2b1d32347a835ce990d7941a609381bd056d3f9e7a28d1302f11a7e2c485910d3d2b0e7f38ac28e4314c439050678a6205fa806d00d15d93f9e08c8fe6935314c425247cf8f9e16644d4425784ae0c2a2f7c5ef0ca2198a7e8c1c11fa201cc0b450658a5e128a831c1a3146102d629a8101016908a616081b504523bec6d4429b823e0a6a05bc327016d37d618a81fd04c6096c6fa4fbb99b63eec331506181323a926f8c60703c637c282fc31f1ad54176187826c816b02d40bd505b94620afc51d50598efe39e481c505786261af231bc5c10c6d1c06241804702291ae673e86b91d661c0412f8200a0ab3f7458c85e514453f762f08fdc94ef0ca453b50538b2a17ca828c67b1ead413e33e86e6a09b1bc46e0504b81d609a2135c24b04d5410e2b585710c213626320852101da36227ffc3171a3d35ae2978d6a84930bc412490428dcb18143048a6c823b047414d45ed84a60ad22f4c3491ffd0abe29986e50d8217a42f682aea09316dc2bb504785f20ad2822ce791455410e15982238366088a14dc339053537d63bd88230d710bbe2c781ae8453181c6fa422584520bbc11250418d0604ac47980f309b140fe32b864b1f4913d602884f4a07b40f453982cb155940f616082c514fd40ee32b85769a73142c216464786d60d94251427d864a09f41ac4643864a0b8469c45558c8e1554321503986663b8a81bc31104013e963068fa4a06b313433150338646040c1408ab8a003400455682c913313f5e2b485bb1fae00ba818c1d318b540be0af8c9ea05b07cc05488148b17163c2c582869d930df4764502b8b2217d2814c7f70c49409e7a186b8a04b14f437346818b2a17d2326c24d0cb219343404f238d663c8a811c4750a5a0df425150218aca17d280fce7913d509f613e88f4a03b195437488f4a03711f428a4cdd920a24240174281a03633741404e7f869239fa80dc2810b320a1235fc323021a) (q (ReplayFast.packedGroup 6 0x281e3488c0a940b2d3c3478b50934f1acc35883672091185e11b8616933f1c545a548018c362efa3cdc4131e311a0635986ad0d011d1635987418d5e382239ec3bd16891c5635986ad0c362d24340c2130d011c1e1e58bf28d070f545ec467f878200fa2efcbf307822d122d8c5b1168a2f641da8bcc8b6316c459e83bf179116c61d883cb167d16ae2d58bcd078a2f922d5c3c9079e2f2a2d4c67f09a515562aa83b3077a2f322aacbd907922f222a4cba100ca2f5a1f0c3e1007d13ce35986b103320d942cd857689a32fdc3648be489731c5428a437b863a05e2147c4890b06191210fc3250a5235da034c06900821e6a0ddc1bb043e31fa0a3c3ad007b00f40a34229a02207440e58c4a843f38041e58e28837706ec64983b51c2106ee1d883bf18e9069e10883dc8293052425c84f2834b08447ea41478b6a173a030c5b1100100f6526858d0b1e173434985b50d1e08a401e899f215a0f2c1d88fdd18961a0c0e5901118fe01dc383403d8d1e1a2c2c4858d034e0184708835d0452163c2bc85b51b16395c7298191039600f413185e10bbe178c6db81a51abe402439e87411caa1a0c773881906f638a431f85a90dfd0186114858d0b1e16d434780611aca072c6d684251abe40246728e1d0d0620642208e0080c3069c2a485e30bc208a4526858d0b1e17342bc86930d1616d434783c3076239242aa8683201236bc6e38d4d09a201b4068814709e231046588ce31a2a01846ce8039051e087c2d5837b0e8a06ea2aac3b10af220645468cef1c611526526858d0b12163c34985b50d1e386c66283b100d61c1c7178683103108a6526858d0d261a3c6f48dd3079631a4526868f0d2637a42c68dd3076217342da8a50834f30f452682290b1a163c2e686930d1e069c2aa8549140e1344634807b02e2266a2a4c555034e30f452682290b1a163c2e686930d161a3c2a490a88cc70e5463c45498cc6266c84784ed0a91198e33189a68aab16342c4855501aa033c2174555987a069c1148adb01aa293422e8c3d034e1554114858d0b12163c2e685b50d1e38ec00181cb156e2812560c2c1155d2ade12080cf0aa22bb48478e4700fe071465984131b5528164fe85e51c8d155652682290b1a162434980d5019e15542178ada8aab11746ef8dcb0826033c65a454995c6426c57641a7961630f4526858d0b12163c2e685790d261a2c3478a05184a30fc2aa81a7158211742a48caf163115267b08549156e2c4a560ccbd1b960f2c63041a785960b1462d8549156e2a740d38ac08aab313c2aa4c3f984a1a3c34586930b9a163c2c4858d149a30f45858a050af232bc0678c510aa230fc16582c518a6316e55081a71589314e2308e3b197e382c2098e48987f30fc58c845d1b96104c65a4c3f88c23782612c68f0d161a4c2c7858d184a035455bcab71882075c61f4c258d1e1a2c349858f0b1a2934585857901aa1552503cc25140e37341da8c62940f42645034c259baa37241e58c5e8e7f00f40d24555933e42b41e58c4b18d2328c01e82cb0aaa1cfc0d24a05984a03546298a19140a426c2354c5398a6288c27490a5187d314e84e8a1306de267a612cc251432313c2a88a22989f11842748e3a984b152451184611c7642c483a8ffd13c92c2e61e8a4d0b1a16242c786930d161a3c5858c4f18ba17940ff8c5b18a6118465c81d7184a03540678cbe984b321c0698c24997337840698cb898bb31446f981d7193d316e84e909b1625314e5928a051631314606a80cf0aa210bc6f28e46989f362c6b283c30796000c06a8c4a961716342c7868b0d1e2c2c620cd651b3e12246c54b0b987a29342c685890b1e1a4c345868f156e075c7338c3f03f603540678551085e2c2c82a4c3f933e328c2448c92987b162434786189847034c7034b0b88c213a47338e3b1b1642940ff80d301aa308a55bcab71bd1069e12681a695f3149c7cd4ab7a00e37da546c58d0b1e362c6b29097079620646254a51874e3762331d0a1213108a634785b50d161a4c2ae85cd0b1e16242c682290cc5269e0b884d100ae30fc0e589a69413072c6294a0798ba0ec462f49a798a20ec462746638cc609146208a091bb6316c1218a51213e2a340d18c3d134e281c2f28af9213a28145858b070d0619ec55b8df1161d30f6167815b1879316e3318c5a9bb7198c6ed8c5b81aa154458580d50cc6091450480cf085e427c57c8a8d08be4242620cc4118b53796230845d1631316e62d8ddb848a198c84f82430c2a362c6ed86091bca075c6464ddb93ae068c5194cbd800632040eb8dda98b7091433180d50aa2427c067842f214e11840018e351c06376c71c8cbd04c6104c0ff89de9883316c06a8551048a198c84f80cf085e429c23080031c8e310485889e4a14f288c5508b19034611740014c5b8486316a620c5e503462a5484e8a05154213a454e4c3f987e0ec462050a189a205c24cfc99f18e942661e583bf1b92075c6ae4fdd9fba312c0e58c689fbb404463a83a9076231fa756c31d20cd39ae28785050945152629284a30a121522721ce351c8612247034e67a142399a503c17100ae253e4a78c4918ce072c62c494f929e075c0e88d48929f355c0e68da684531a3c349858f0b1208a48578c9f214e3312114c68f0d26163c2c485b50d1615e42e6858d215608a42ae894f0bc6) (ReplayFast.packedGroup 6 0x1acc35881990b3215dc2de814a808707740e98b411abe2e82008c0430432015c06c810b00222d4c02481ad0d5e031c5af844100df3a745f5401180860864037805700222f9c03e80d902162fa435986af02de344c13c8bb703a62e8430d8f6917d505be2098bed0a0e1ab42888b6f0956123c50685e31625042e021805700222f9c5f4810b0297186c5f5410b80ae010c085821116a5042e02b804317d207ec037801117ce15f400686b30d5e00e4209810b0f1a3da438f8ba103aa2d04064865d16bd01f635986af01b22fa430d8beb1ed22e840ea81d316823bfc5db4011808608642c780110b1e015c03780430726003435986b103322fa403e85770b6a16e45f78549029606945a9414b8b02042c3c48f171ee22f9203ec05700862fa403e8beb00de163c10c86af194a2d4c2098605122901f635985b31499015e35986af00fa268403e80570d5e185c0a5405780fa16ac021821901b218845d381d51692032402b414b88762d8a03ec439008601bc10c814b180a163c06c8c0d081a16040068ca516ae00e4085878d0f261c7c38d816f1696016c03e843b16ce10945d481d1177e085c0a68b7682df163c6528b570a2614342838511193a07ec064865d1dd5052e21c8043043203643108c0c80df010c10c86b30d5a01bc5e7858f029601bc5e7804317961acc357861d13422f4a037c043179610e421d8bd316ba01bc5ce81d501922cf20a5c5f317a105268298be8821700e43cd40d98d661ab482940cb8872303202bc43b16c9010e02180d90726003435886ad01aa0fbc0658bcf168e016c0858599198612545b9865f0e860554245827b02de17645dd8c0903a2015c5d2410b81b2032c5e780d5168e010c0068c0709123cbc3c4878f1e2e3b7c3e6814918122e0402b8ba503a2281c5dd40cb81aa042c59e81d5173a16ac065410b8216035435886ad02960ab41bac599198609ec24a865e855b1a0402185110a0e128c06c839301aa0fbc00686af055a303c5a4848903aa2c0c5d385ab0c0a3032156c0430a22141c25180d901aa0e4c1f7810b02960dd41e082ad16990f0600685130a0e1ab42448b010bc61784501868315e50dd62d5899f0c3616ac60c86910781052e59d868103aa0f345cd861b0b562efa085c5a301b2010c1c980d507de0034289850703ba074c59e8b3909b61a0408585991986329424a8b3308662cc4245841315e5042e59e82bd169a12240728b3500ae1a8a003c157096e001c2ec4001896e00042ec40e582960dd2021c043021603945dc8bfd03ba074c5a28ba30b86357c7a08bf908822d82345c5c3035f07445d2410b80862ff43488c008087010c08540e581b22fca021c0e501b20e4c00686af17e62f345fc83ef00861a2c77f8bfb0c5a3a740f681af16e20964338468b8d661abc5dc81d31ed22e8a341c211086516ae35986af1ed1136e3408b4883db01340f643cd977a07745a442ad83aa2eaa072c0d917e6186c3408bf681b31acc35885070332163c06c810b08ca00442e5857719b200a400d82ef01ca0f3435786b30c222fe40cc86b1055a15da268c54307ee2c121e6c1990d621acc2c7857700523364283801b05de03943578611079a134426d82ad8c0a0ab226dc6ad17a6303424488ff0bc2248a268c4d10d1e1a2c60e44d198361a5460f43cd8726143435785110cc212dc26983c10c0a24d21e0c00d17a62fe46068c17006a16043e687971d6e136c01d8c1519862dda180c629203e1fca156c6ad0d5e24544a389290bc22f445fb848b09122dd46618c0e8217003401f40d98d0203545a48b3d0b0203645028b4d167a163c1c9800d0d661ac428685070a22066433084a3168a134c24484b715fa24642e5857681b32cf40068cc316662d1434c868b16762d3c25b8cd480231acc35685f2801b036418084f30b6a16e427a83ad0e2e0044006850d06060c1c28882ad042e042c15984d307820f345a783bf17f90f361e68b4516762ce425b815d052226221e6c3bf177207445d143c1967e2e7c0e88bb48603004400685b08433144c283842d043210aa156c5070a223a2206cc0d9002200345a38bdb077e177a06cc00d0022036439e8b3e81b30f04341405d81420c02019cbd917e60ee42684011801a0eb4289850715a603540678431060200440198bd9075e2f92019c3c307622f5a008cbc917960edc5e6400d875a144c2838011001a01740198ad301aa033c21883010b5500ce5468bcf06020354050400d80222a341d6819901b22f3c2cd84f5060229445d287190142300c006857f0066301a050c5130a0e1c640d38430801b03645468011179e13cc2de8c050a1a0d9c0cc85070d66144c2cd8637181229445d2859f07ba07ec1d68717060213d457f82ad18062d542e88033001a301a019c27b03a22eea006c033032611fc20282590c5a19143fd87ff0dfe1c7c00680a081b300441ea80d909e616f45fc861b0e322fda06cc74501972f4c30d868117a101760088b3d09e616f45a58a8d0e2a2d1a008c011079a0f241e28b4501aa2f92008ca8d075a1c1c5a3806d198e2a343838b47075a01b40218367033229440d78ba500222f9c1e18bf28023064c12c808d02760d741848513019603445b18b55012e01740178c4701b22dcc008848b17e52a360cc858f134d294635986b106ce4232526c6af0c21))) (q (q (ReplayFast.packedGroup 6 0x31e464785830296064c48c848502920e5c36680a1125a14644198135089a0d941b38fe319122d0c1ad81bb028e3c3437886e919221f743ef88d9126218b433487771cfa0c4c2e986bc829324d42b785690291064e2b4816f06ce323c63c815f0ade0dac0c98c9109a614f43088c8d0c5a16b42c1835b0c0a20d43008668832705bc1b283671fc6051c644414b8ac205bc1b283671fc632242b7836b01b2128c280852f0be6322c0a5814709a505be2b08569075a0d9c0af83b10792173c63d415f86ca0d9c1d685690ac231ac63783bd0b9e31c20abc24f125a137c48f41538d2a06ea0a5c9030bc224c2072c53d01c903fe1e48c7a8143052c050836506ce16c407f414b86ca0d9c2d8813501ff03fc0dd41498c221814646413586ce0d9409a8c6f18f20ebc640413586ce0d9409a83bb078e37ea09ac36706ca380c1da8e1e82270d9c1b58112818b0d941b383eb07da00b400d808b018a3a2c34a8646825b149c20340ff86d20dac2a285470a290286050836706ca03fc63583b718d903fe1e183b118ed02861e580a081cb0d9c1b5864e81b314b432340cb8f4a1052050c36706ca0f441df8df880fb0a8c621406f8ab61c0a02ec5b90ee5015667f81531bc5014621481610301004618c85e30a3a1af2006c0bd1125001e0088055000e11fc050400780aa01740288bb717ca0044279859f09ea0964006850d06060c1c288806f17ce2a342da85b917ae2fbc26982b30a9203942ec800716fe057c5b78135168101be02a805d00a22edc5f2801109e600340378cc316de055c03e8beb0b7a16fc2dd8bd70a9217645f7407d80ba015403e801080df015402e8be5002213cc27a8259001a2fb42bd806f17d601f630d871917d1014602a805080df16f42df85bb17ae152403e8bee80ab032c00884f500aa196c03740cb80aa004427a865b0e2d015600880550b3607b42838511094e032a02ac01100aa032e38b806f88ca083a02ac01109e613d412c800d08fe01541f383e507b201bc59d8bbb17722f045da857b00b601f45e185c303aa2e6a037c01100aa0f941f384f300de170c06581dd03a62ce2065c01109e6170c0d78b4680df004402a83e501b1015600884f509e6108c06a805500de032c77780d503ba004427985bb133d032e06a806f177a3bbc2dd880080ab004421180d508fe13cc2cf800d151a16cc2da85b900aa2cec5da8bbd17722efc5e18b9b06be17443e681930f2e2f042bf862d0e55015618383030b6a16e415980550a1a14442698b39169e2cfc5a28291096e2aca02ac5b90b6a01540e8805b17462eb40af85d880df2eec5a3868b1ddd0176008805d09e616ec2e0806f0e32032c5ee405d81fe04b402e85c701b20042096c44d00220286050820e8217152c37d407d8c5a3dc43fe864480bb01f4037801100ba0fa4085405d889a0174008410b8e32300a03ec07d01ff1134028c01101420144107407d80fa01bc008871917ba2d245de8a8d03ba300a03ec06f089a0044279839300ba1c6406585b307e101be037844d002213cc02e807d07d22a342d98b3f08722d2a03ec011089a028410781a700ba13d41b283090a26141c288819900fa0fc40648081012e03fa06cceef09e901f6008844d0142083c27a859b06ca1acc289850d0a0e066431b807c80df01e4226801109e60174050820f00a2187406c83f10b7a01ba06cc5b30b722efc0e88ba880fb3bbc028c0110b3601442838511151501be310861d1809010e5ed8439180900d630d8bde8023010c0088a8d006a113410c86b30d5e03645ee861d00f9010e01a801100862f6c096862117b9010e021806f021604b43598741181904b601a844d04320362085c61f006901be0218035089a086406c8c0280870d9c01a844d04321acc35885070a220664021806f179e301420685bd0aee16646038bf3094612245f9844d0a1a141c2a58541162101be31080348087187401ac011008601bc01a812d17b6042c5a3412d951a05ba01ac06f002200d45ed812d0d362f8a096c011025a172c0088bb503321ac4359858f0aee006c3f7802d0052336400881d1173e0904029412d9dee01565da85b903a22e7a01ac06f151a2f3c0968bbb03a22e945f98a8d01e608c45b18055033229442cc8c07177600d4006815f0cd904b6546806f179e00340968c0717e63cbc244878f1dbe302c35686af06ae1bec29f815b09ed01be008806f02922f243a28bd2829301bc0218149029600440b7c0d5167d052e085874516950526037801102922f7c00885ab03aa2e7a0a4c03500de003435686af029204b43a28c1518320d5c5fc86fb02b614fc76a414980de1d140ee8bbe80df010c30d806e825b1ac43568374821700341f0406f802201bc3408bdc80fb26845ef406f951a01bc3408c0280df1acc3578e090d022f4460685a10d0203545a48035001a1acc3588199079a07545d385c51eda1b2c3e7828d05522e0c607803117ee12ec1064057825a135a021c6b30d5a08640a4801117ae2a345f3814b00ae2edc0088bd7151a010c5f3405780222f5c5468be700ae2e8403b861b0fce2faa02bc01117ae015c5f68bcb00fa2a345f386af0c3601ba03eca8d17ce16940c9857d06ba0d9c00686b30a261ac42868507033218dc0f6857717de2dbc2de862d047639d45f5405780222f5c5468be706ce) (ReplayFast.packedGroup 6 0x2cc22c805486eb001c5c88b8b09122e5a1b5c52108de03b451c43698192002a0c0c5370ca604540c0435986320a8e83589ea82a7054c44485e5121d095e242874a822715bc2b481130c2107b637b8dc0822702cc02a80e50226057e0c4818b108d044e37880e5068a3e8c01680230262044c357856f005a15cc014831d04860d6412282e102ab07e412b41138de215bc2b4867d1de60b6c79582b681cb028401f808b02be03940c5811281cb03942b78569005a008c172824302e21854151411382be028401f836506ce022c1f6846501ca15bc2b0811311b205540f68e4511aa0da42f9815309ba394a0afc0a1007e0d941b3808b07da119422686f10dd20dac1b481550316057c1ba41ed8ade158437481ec86eb146c0c5854313ba23543ef88731cfa3ad420588a086d7062c46843698316239a1adc3450de233aa151cef3027108463d287e283270e5422140d98f56150a02ac19311c2015440b8e7901b21bc412189411456225a06cc0230ad2064c470831d01b101560c988e100aa24ec37b82a280ab006c01680290046064c470831d1c5a3374108819311c20154250891f1d6a102c457413588a60fdc6a040558326238418e85690046015406ccdc10486230c76982a3032623841218897063a15bc2b485610c2a182471685f301b206d46de405586b6064c47086f706d224ec457819311c20c7402a856f0ac20d9409a84a902fa247c29a86410be6036468043698326238437b835b063a15842b986950cbe028429888f902fe033c4c8435b86b6064c47082ad05c20c742b785690ac20d9c011801b06ca38b412182450be603640e281ad129e023406a8cc50d2a0faa1adc19311c20d6c3788941055a35ec48f831d0ade15a42b083651c5a090c2f980d9112e184c3038e5f1c2a1224726435b8326238417085610036427c12281ac855b195437b88f484f3196c7cf423b9c5a07b675f823a832709e449d8193115e0d347c681ec84f30d9c1b282ad06b609e404583ee86b7061c42f42ad832622bc016801b055a0d6c6bd853501623a2a1adc1930fa622ba156c6b501b2006c0168029004633742e3852306261af440f87f71ecd07b657b885e83270d6c49d825900aa15bc2b0802d0046006c2b9802906d2247c32f864103da045415681e50bf633740c98d0083db0d6c49d8369123e190412c85610ae6197c2b7836706ca028447c81ed01160fbc2f980d91cce0b2c34d8dee86d3061c42f8155820a05521adc01b005a00a40118ea50162337475f888301320cac29b80550ade15842fb85e50aae18f41658f8e855b00b400d8327015e41c408a8178854718642b785611f520a4675f85f684f70264127c4531f0507b62b7856106d20d9429a80b1086639142fa405580aa093c07581ed10be247c07688af0646033c0bc4279814223e2127c0eb02a908ee2fb861880ab07b442f80eb06ce0d9405088f907da0fbc2328155123e03b44578055090615bc2b083650be60364639848b191505561b2836b135101560f6885f02aa028447c846501d60dac755891f00aa120c2b7856106ca17cc06c8e4f091e383a02ac1ed10be0554075856f0ac21a6432a85f301b2015210cc32b0301079629a81e4842f347c2f0881f0f4a1062048c24d06920242108cf95110507b607580a111f207b405088f906d60d94542891f01d60d9c47084831276022c354852106260fb422684651212036468f83f7103e20843ba87a5041b121c20a41ed85ca069a0d7c3171d2a102a0d3c08b02e5064e49d85e7110505de22889dc82df0d247db415785c604b6045907e801300242a14113822614dc4734113816623841b2836b0a6a04b40ab80b30a02238429a812d11a217842b785610d6a17cc1b3836506d6039426981130df623b433088bb1c360ce436888291cfa3c6c244853111a9057e05988e106ca0dac072815791b2137427288d5150a211a096c12d0166238435a86a90a2e15bc2b0836511a217cc2f08e0f1ca61bec07288d90a861f743ef8e7d1e3614c446a846f091e1ddc67f840902ee3302096c0b308b22382062c0bd19e102ce05986f5018a1542059c0b3018a1fe2059c0b3018b0284234803e816715bc2b0836906ca031429380b2818b03144a386050ade15a430885610be6243c2298e410bca3b5c44440c5829615442b785690c22055c2b0852b0a9614e434780c5025a17cc76b836702a600c40c9860502de057c40b41939c8238ac21d8ce882df24547ca888c82bf1aa473c8f77122a24d429183f708a61ddc2598e34825b15bc2b0812d1ce217d2059c12d085a02cc2fa415786ce0d940a5846907d5054e2f085e310f1052e01f80a1814203540af83ad0296054c0ab415f82960f0c1e483b101420eb41b3815301aa38820abc36706ca055c6fe83cf1bf1055e1de83b71c09052e050836706ca055c0a58dfb1c4a03541e28e1e829703540a54157875a054e2b485610b9d052e0a58e03076638ca0a5c3b9075e3832050c3ad0ad215841b383650142173c0a44135805a006c1b2836b026a04520a4cdb5077e0f541e58dfc828f0ec41de8c70826b14c425140a186ce0d94050816f1fc6054c64440d99212178449d40a182be02842b7856106ce04d425781470762138c0ab80d9029224242f9893b0bc231f20a4c36506d641920a3c3670cc604d60af836702de)) (q (ReplayFast.packedGroup 6 0x10c01d805b0076010c01a8f590b8e2f642ef80330c3616ac5fc403587aa0ef41e78f59167e2f5c3648bdd0b5600d202dcf590aa9010e01d805b000e018c0218b8880c7001c0ec81d3170d01861e4803e808707640e78b9a8077016c01d850d0a22010c03186950d1e080c030806909ae2064117823f007e098c1db80d500c9098e5dc826317f508fe5f08263176908be0038b91171a00fc1db80d50005080e021803b00c6144c28382031afa08bc06a8308845f1434283858d008a1acc35686af0bea25d42a582450df5080e18380430076018c347830300b61a5410182b3000e0bf414186b30a1a141c35686af0a22128c1448a87153e29c419c82670bba162411785f509a608fc54c8a7b0cca0b145e1423f8df22a6c2308e8f047e28ba133c5110a0e128c003830705fa0a0c28986ad04ce0992144c37505120a3c2448bc103962eaa147cbb903962e8a144cbb303962e72133ca9d0bc22a4406a842a84cb001c5de8b9503962e9a101c3070a26143418185070a2216e40679009056a01a476e410b8216178c2f089de82172a542f289e480c7010c01d805b000e0bf428386ad060e14440318b3b166e2d1401e8695169e0a0c5a68263021616e454485cf169216342518b3d09120a3c54e410b800e2cdc59d81cb1671018e021805b000e018c5c8803f07960efc5c589f31719018e031858d0b9e16e40eb81cd1735018e0eb8063007d01b61e5803e80cb2edc1318bec80c72ee45d983cb16750186003806117122e5c1328b6a80c32de4131826716d9010e0038b9300b62eec02181d7168d010e02d8043000e2e4c5dd81cb1749010e6af80d51eb2010a02dc06500da018401d805b01aa2d1a02dc00717261ab435783570df62fcc348853f1812056c02d8bdb00c607345d240638a1a1444031405b80b60efc15540db877e00fa036c06500da073c01d80650d22018401f850d0a22036c5d180d50bbe018c5ec40db8a1a14441de83d501b603540318b3e81b7035459c406d800e2e4401f800707aa035459b406580ca00ea033c3350f01019628685070d5a1abc0324063901e018a032c3570215018e26b83a88087010c5f340618d3600ea02ec6090c0a29a201dc0071732019c0368be30512302c02e8b7b00c62f542c38c01076200ec3c48f1704062ebc1b2806080c700040368be30512302c033858d0d26307c2d6805d16f6001c5cc86b30d6214342888c0109a612dc1b3806311de1e642bb8f510b722ebc0e6806516a201146548b85052a036a1b3cc010512302c2c6805d00da2f8c03385070a220efc5a880451aea0e3a1b2c693183e12dc600406380c20e745d78063099e2e12144c06d17c61434357851118020ef41448c1906ca307c26984b70c0a2c221b2c067000e2e640e781db175e13345a8428980ce001c5cc8289175e0d9426681db16a10d9600086b10d6601b45f18c0105122ebc79385bf03360ef42e3850d0a22307c26984b70d3a192c2cb8afd17aa122c02e8b7a8513001c0e78b9880db001c5cc806d1816073c1b2406d80ba2dec0368c1f00ce001c5cc82fd0a0e1ab418385110b6e1a6460e828904ce0d9c5ea84ab091e2a7445389a70b12304c600828f8c5a161414788050e12178c39f436780022dec0038b99183a099c18382fd05121acc35885070a2216342bb8c01094e1234453406d807e0d9c6058c010b82342c35986b100da33645a8858d07962f521b3c5c106ce0e9c5a84367800e076c5cc43659eb22eba033c00717322f1403381d716a1080e7ac8c0117c600fc000819b0d661ac41de83b118162f542dc858d0aed019e06a8007202a019c5e280071732080c0e58bae8407033c544820280cf2fc40338bd507863002033cbf100ce144c2838d7d18020edc5f1822f0613033c218406798160f3c600405d800e2e640338bc5202a075c0e58b51175e2a24067805d01aa080c6008bd507862fc2033c001000e2e6435986b10a1a141c288806716a2076c0e68c0b175e066c26785b9170a15dc34c858d183a2f5460084a3007a12241e58c1f09ae12ec57e4067895a01b406a806717c62fc421d8b688407304c5f8800717320c2428982fd0a0e10c45ac821b082207fc50041ad868a40920a9c1a30405044e00080ab101902ce6a380b281cb005c7a940b395c22b9c270899880ab0b546674001816600040c5805481433e24417400182a6000405980550142039447640a180020cfc36680a102a6022c1b3836507da0fbc089844d08ca171c77188d1105a1fdc0d686228143000405088ca87673e1424142d38f721e8a004c461001228aa0d6c0010bc217944738ebf10e5057e29d86c682a70004059815f00a9044e000860511d90006122800080530d04014405985a61f2a029c6ed0dbd00b637b8e5a80530b4c02c4023a00607340ed8dba80370cf479a400182261bdc0898357004600b400d80290486014c00080d50ac206b42b785690bea19d44a785cf08ca054a089c00101a60334752856f0ac217d408983671f52054c6768e63088238ba1cbc3450dc1052e734801080033ea40a5836506ce0fac2b785610bee0e5c1d6836706ca0fb464e80030782054c1d98e231c0e38d434d86950d1e161c6ef8e430062057400043c18ade15842fb86f70c310ece2b785610bee0eca1dac5e51eb50ece0a98e46875f321c0e68db2872f) (ReplayFast.packedGroup 6 0x1854266883a83033e8442d414f8b3615d40c08333095a15bc41b8291029e3c142f283f51f5a213a148c4ad106e0a4404683f5064638b426d456f8302166c81c88310e22410c2ba8605095a0ccc2b88563003200ac0c6814f0522023429585f520fa35ec1918e8b069e38b40678159037632620c0c5750b3618147bb8829105a39f43fb859f11ba116431385dd0ade21bc2f185e511c6233419585370aae02c40c0459f8522023447184ad064621bc7168f95119915d62ba859f0b4623722cfc59b0aea0cfc78284ad10de178c2f288e31f5a23322bac5a30316053e256859b208615c42b585630aea3f7c302814f1f5a3f0c482414f8ae2158c2fa86fb029e398a2cdc8e90b3e168c2cd44ad895a15ba2d1cfb10119167e474818710c9166e0c5893c86730b8c19c45998ac615c42fa819b0332166211dc32b047515be0ce8199015e15ba2ccc19f129d08a61148da91ab60734634419f833e22142c085e110de3ea443a419f833e178c2c38fa911c5165e0cd81991b8636640e68c9e8b0f062c49b45858316224a033c33103160d3c4828067126d16060c5887e8aff066c0cc8dc51b3a0734650457d86323e542f38e188047008c8018d4d03aa36422bdc5071d2d15de28e8e69081515ce14a808c8adf0c9c10d43dd87ba0134254456d9eda421a2b4c56d0bed15862318c3a8aaf0cac7f9429d854e0a7407444258a7a19ec374834b0d890a2616b8288828f0efc0a3411d85860472184c2dd0849000600b800080b30d0402c409185ae0242176c6ef061107fe0ff8df484930bb412445558b863f5a144c3470511154e18c8fd8871735ec1c5406384aa18ea029c6ed00c6014a2a4c6e91ad5151e329832b020a3c2c297cf8b0952200c10c4515868a1bc47d142799ffa0f7413c43678dd60d9a130d07d1f1a0982288c43b1d350a6e125829a8a1b1bdc18f823b8ae2158c11d44f7857e092c82e44f385ae0a0a0c0d0830301136e4328fc1109d133605e860908a6339a25ec88f11ba02f4304845919cd12de16e9040895b15c42b18ebf1ce217ca255d02913d512562338448891b092c6c44261861e0c4443442198a6e08620c0c019005606020ddc19f110a178443a419f8bc61794485414f926e178c43f408d833e09842b18575052206ec32f808d003200ac08a814f107a214c4308641091a149c67b448d90c215c42b1819b033217cc42785e11b7e36540e68c9a811b0064010848b0119053e0cf8261037600640158115091615ac2b1819b003200840cc85cf011a360c0cd819902a2056c6148c31039e30aa0a1c14302a2056c0ae8c2c8287050c631814f185d050e0ac814d19f904f6246813d02860534679413d891a30bc09e8c36891b05440ad8145184d06ee01082610df23ee42b58ec70aa2067c2b180190916119c01f808d071a06ea245c4691e6d098613081870a560a442b88563033222744718ed710de17d42f18f9b11d2410c30281a31b2509860cf884309161bbc4328333033e0a44430883d0ae2158c00c802b0aea06642958ed7106e17d41fa848d0cbe04544298641035e0984680448d9f3a113422b84530a962124427850b1f9d122e0cf829110c23b5c41b89630a7621942a8844d1f3911de0d18d988893149c750419f8522112423b856b0ac60064010819f05ca123424584690aa21a6c1f883f30aa63d3c763448b8522112423b819f05ca15ac2b185cf118e17241d8848a891b15ac2b1808b0b9e231c2e4848b0dde03542a8448b8ae2158c474848b08ce410c46685f30c0a178472c448b8916231a0cfc56b0ac6067c04585cf01aa154479b86ef118e1724245c8e92086181422b8e3e833f15ac2b1819b004200ac0cf819902e219d408b85cf08d2154479b86ef0d1e23a42958f4f02723ddc19f82b3105e0d1c39b8e61111d11de2b585630336066447182e51e6e11a406a85cf0ce91126224829111620c3c19882cb0a563e6c7b58942889311dc1d8856b004214ac76b82cb116a1124434882d0bc618147ce87f7089a115c3128f4f1146171c763808b07e111de19883b106260d3c3c08e7d0efe39e422481af207224947438d1f1221112681c88b4887314e405644278a4a3e6a148c6f50a520cac30c855102fe109c37a86190ae2158c1484433872a00fa215c4bd0e8e35a2212c12b11e5108e1fb8276882720bc771440d8dea3aa2204c53d20a1101e356832b1d2d0fd62f1886087d7114c75343e98d0e14f423b82671df10f9e0a38c6a87cb1aa4290874a87c3105c27e8492879b0e5422443c5872611b426943c1892603ac7bc43b18dde269201ac0350815018e03186c48003009400f8000875314ec37983450d890e762ee8f0a871f0dbc20a43758a6e186447a833520dd0d9e29d85290d8a018c361436588d21542044c4530fb1020e0448083005d0ce6192865520690cd61948a770bde3ae42f5805a80c716ec75c85d500c50c2633e8ec2860f17542de805a860719f435242af8a7211d42d44285809610a41c885970aad00060008284855700047ed4295800241e2147c001055d0a26000864c84cf00047d24263800240fa0fac00103e908fe000867282130004084422f80020fd2101c0011d95029600080a480cb00047984063800218ca02dc0010aed00be000802e808714f433d86c6807711bc2908a38806b411440b4033807e))))) (q (q (q (ReplayFast.packedGroup 6 0x57c46b858506ca232426f837481db14ac2c2815f01d603b47bc889e8b0b16140af849b11d6109c469422186c60d7c1b08443044212fa2aac36306be15522c2c49b0b0a161c4e689268b0f1be4250836506be0d844d2855110ce23ec22684e706ea1f0c3878445017a090c44d4585893610e42b9c9cd1265126e24d815f06ca15cc464449b8df21544226849a8b03148c289449b86be0d8424d457f8e1e20b47bb457b8d56144a2bac51f082e0b4c249457386be0d8422b849a89b7057c78188e50d520d94464835d06c60d847cd85170a4e233c22e84da8ae323f42508850887314e4295854d0df214e4295854b089a153421c815f119e3b5c43885e50ade1bd4472456f86ba0d842918f131f2915ae22b803e8a270d8c1af8512870f042401783870949057e0af83650ae214ac7cd856b007e15bc015c0b5005515be2b789128ae3061c0af885108ce149c1b2884b1dca115c28688668adf115c286456b82be113423389130a1b0d7c1b0850c8ac70d741b1840b0c823c822aac2ef182114be6688492897b0d8c1b084bc82bf0cc424b84530a5e057c1d889448a9f177431e855682bf0cac2a7845306ca0d741af86f5013e42543248619040e18f42c885dd1c0208fc2aa815f0086366a2aac52b124e15546ac89328aab0d741b183610a3e137c20a82d30921153e1b2803e8a5f0d741b0852e892f0d7c1b08453092e3b8a2a2c6ab06c60d846b88d6284070d2c10145338626114c30487d88a5f0c4c29185e11e49144e17787bf0981101e40f87a508390d961b286f5080d143624b9038895b0d7c1b0845309373ddc24bc6050f61118e4228f9111a5112e1b1836109c20f94225440786ca101c23186f9030e2392231c6f9080e1bbc0c388eb0a5611a476b854b10e2142c231836306c239f41f28f9511a612b4467446390523dda225c7bf06e910c6295854a880f101c218849b08c63cdc20384310936112c29d840506c60d8442288eb067e3b8c41483e5092e234a24dc6a906c60d8423487f90916233c24d88ea89f31aa41ae836306c2148c3bb879f0bc2107224dc5230935136e3bb84cd8f3e3c02218c43106c912f629185e10e39112e2938ece887b022c0b544318dde101c1b1836108623b5c44585e30e3a148c290843c8863101c1b18361089610c428585451dae40e441c88290bc60f947e0885510a212b60588f0e88970cc4203831306c60d7c1b08605207220a441688311cfa0f9438787111a3e112c234808b0172035c1a782bd02e602c408288fc887b219c489843d124d101e43184070a76251419f8f7710621c4404584ad017a22641208243110e239414882cb057a41fc45944ad9eee20b4387835f06c2181422544138d560d8c1b0849a880f0d8c1b0840708d2154425688e506621bbc4a286ab0825101e28b8406895b0d8c1b086f3128a1aac24dc33f08271dd42094497887a1284467443d820a3d2c2848ec8886314ac203c4690a950fd6743891287d33eb446743af9ade13fa1bac36306be046c2604367889a15421aac31b1e510d4624b84f909350aa615482330dcd0cd66f68c9703a236ea183c6530a5e155a177c36106c61d2a155c1130f0e025a14ac0f502250a46188834e801b0d1418f853300190a3e1a4902501c907ce0f9809685130a2463181cd1aa50a260e581d11889099e6a281d71b4509960178115014e419a131c04d05dd014e75f8fad00de1862006c00d00a5098600683e881070034041423f801a0c1a11dc00d066908be0068374840700341b34113801a044a0ddc00d051d067e0068554833b0034144419b801a099a0ccc00d04c5053e006823e8213003408440c5801a08ba052c00d0405023600680a480cb0034032405b801a016a017c00d005d00ae293854b0a163a1c0588f5d0929009e2958f4e80471084010c0211b72073464a402183b6073c62c4019864638b2006c5710ad6158c0cd8199001a090c12286150042009c00c80230afe17d42e785970376187423283af0005009e01085710ad600341218615048a158c06a80c90a1a17d40138e471cc610f4676402781aa009c010800d048a14340dd80cf0ac615c42fa84310a16153c0cf4027801a091428681bb0a4e067a010c00d048a0d5c1aa83510a1a15ec01380d5019e3a5c2b185710bea066c289802104c9009e2b185710a1a17d40cd8199129e3ea40dd4021886206ea00cc50d001b0234006814f0ae215ac01080270032185444780c30dde00aa00cc14f069602343578019033a00840138572811b00340a786af033600640ce80210332009c46e8459095a21bc11d834b080e0a5474b88e3033e2274186808d0346031211dc00d095a21bc46e84590ae215ac01080270c2a223c06180bd0c1212f438980d31d4a238a0c0c5e3011903162ff8003019a08f2033c32b0a9100ae30480c4801b00ac2d1814f001a1ba411d400d8056053c35785710ac600640ce8021004e12b413085f5033e16042c3800d06960a540c085ff011a22ac19882cb035e019c743891a83030d2c2c0819f0ac615c42fa82610336067411e80c9019a031c2cb8599057a1a4437385010a1610c4033400d8ae215ac01080270c2a1614061860919d20034046c4590a3a3a02015c187029e060435785710ad600640ce80210056009c295808d1af60c8c1558e8b1c5a0d2c06980c7109e) (q (ReplayFast.packedGroup 6 0x107c46b835b0312215a20fc5150a3a1aa41b183610eee1f7440b85430022117c4388e71119d101e497851511c90fd61fa8055031624e21fac05503160fd425e890687eb01541b383c1830e21721b3c0551d0e0d9a065c35f06c2110a028c029001a2514065891300aa24fc28e86a906ba0d8c1b0805111d61de427f87a50f720f04757837b0a6203ac24989268783015449f851d06ba0d8404c80af083a179c44540cb8052015449f800d128a101406583f51f52219c0c688ea819714d402a893f0a3a0d741b18927080e190445b80cb103a1ee41e04407924e015449f851d06ba0d8c24887b9103a032e02a893f002239c4445400d801a1ba427c805180aa062c49f400d80a200347d68912801b0154006849b11ea18641958d6b083e10a4752400d865635ac02880550896032c28c82851256003446f40cb865635ac22588f50c7a01541ae836309221ed475d80cb008614542ff840711bd112e47e891711a6003629e800c8197235c7d4890080a30cac29b805506ba0d8c1b0840509b613e430c88f51ad6177431e8051050a112c20f892b0196245a27cc6f70dd223aa26dc05509b61ba449f893308be0ecc49384750ca63d3420bc18d10cd0ece28d835d06c20ecc830841687670d741b187a30f720eca26dc405065614dc02a861911ea35ac2ee863d00a2112c20f849b831624aa225c405050a01541ae836306c224fc49380cb8922117c06587ba883f19242c8835d06be010c11f8dfa880f0d7c1b0845908850ebe3748bfe86cb0d741b0840720ad01e63d085ae80530ebc03c8055005212847c88ecd1ec60d941c1890d0a3624e21c1c0550a3a148c4834365813201541ae836306c20d9449c890711021aa42f387770f3e10721b2c09906c60d841d486a903161ddc3cf841e85b3048c0938112850b015421c891d0a3e241a038c05506ba0d8c55c8179115a0c9c320888109223c7c78a402980f20ebc1ae836306be00a41c18365050a01c4486844b06f6026416c84c10f7e1e843ea42d986f6045c08f88c505b2033c0b4444b81d60364355835b128901c61c1843906ba0d8c752848301da03ac14a849300e21ed2142c365075e01e41c18439005204ec1ae8361124215c4752848301da026414a80710f3e0a12038c36306be0d843de877700e213021b2c3af00f20e0c1b284398a32146c47e436580f20ebc1c1802902760d943da83a906ba0d8c24180eb0926062c2314365870600a41b1835f06c21ef43bb84c108720d940c588ce88733a941d4436586ca120c1d44365813203ac14a807101da11441b2892080e30d741af8070870700a402a835d06c60d7c1b08939123a241c752848301da147c14a80eb09261ed43de8777098201c65e3818300e22d6a014c05506ba0d8c1b086a907063a3455c8eb50a2e02643bb85550a261e7c40b8661022e047c014841f031622041108906883f0d741b088710442233a014c029117a3e5443543838d6a1aa41ae836306c2107c83983830eee0c743da88170872124c1a880eb114a05e404c84f8887304ec4548fff0ae1107e02a83d6875f01e402a85351d0e3ea40588e8d1d4a0ebc49c83d7923a0d4445643af87060ea60c588e48707062c4698351113d0d9e48e83510fa622b21a8c6a906ba0d8c1b085210c820eba06cc35d06c60d8428c852e80f3015403c885d01b2146c28e88511f5a218a06cc05510ba0d7c1b180d90cc212fc38687e106a2150a06cc0d910c60e0c43386e906cd0e0e02a885d0d560e0c37b82d310890e0e195835d06c60d8447a8d6b0c7a0ebc42a436780aa21741b3834506eb062c42243678c321774195853706ba0d7c1b086e10bfe0d4422187ad0f4205fc20a80b110a10d4602a845910b9036606c88410d520d8c1af8351023e130206cc0d910ce015442e818b108a0c74826435186c60d843e040d980aa21741af83610c0a116406c844285a711642864079831201e2142c45f082d08862f3841c80f301e402a891d044224fc0c3811b06ea237c3df853119ee03ac7578099063a01546bd88ad20e238b44408907050a24e4376884d11ea3ae415e863d0bba0e0a142c6a90b0102960528f9684431aac2988055030e046c1ba851311be1c34757882b0162241c291893900aa417c81c88de82bf0b4c20e40ed865614dc1428219009e05841c885930aad01e60c3837508961efc3db807900aa0d740c4893f11be24e424186ed01d623d431e835080f3112c08d80550af6062428f89391f5a241a02ac22101da126c03c80550b0a057c2958d0919ee0c7404c80eb06ca38b4489436586ba0d8c1b0857482bf03b403c815f00a903b624d80ed0b0a0d9411084df134a23ea110c43900aa126c2b9415f883e08841d440ed8df2015203cc0550df20d9a02ac15f01da21141eb80550872235c26d88eb0d5616141b288c909be0d741b1835f06c215442b1874b0af6161c3ce80788ac716140af851f0a42233c77a88e487af057c1b28457119101560af84db11d610e446b86ab01da21142c283651192137c1b183610dea239429083e50ac615ec2aa85451052227c08b8661117228ac02a889080f3045c08f87b507ae22e4249807905ba404a110c5ff0cc208822c3c36306c21aac3bb40ed8b0a10e40af88d706ca232426f835d06c603b42c387bf0f6e124c28f852107d30fa447245878872) (ReplayFast.packedGroup 6 0x32e0068055001e247401489390a42104a028c055001a003c48e802912721484354836306c206346c788ac80533eb402a800d001e2474002835d06c60d7c1b08907050a03b4028892b09c22174065893f203a1ba41ad88ad11ea186401488df0c9219443bb8bc7047e3bcc460811f057e2df45d881630905032e02a800d001e247400280511256138442e828506c60d843558775105e27ac3678d630c0e1984460889505ba3a942419069052901460068055120e014437484ad127d01460078285001a0154483891d00523aec2c3893f1f46010c1a585ff112a02f41f540298c32177447a863d06ba0d8c1b0879f0f6a107424c809901d60862007c00d00aa003c49c8051120e00a42988cf7097a237a028c1e50053003402a800f127200a404c86a900aa00341ae836306c202c4057890707060882014c055001a14c40148eaf11bd00a60068055020a0f02007c055001a0cac82f854911be24fc199844b00aa003482f88df0656152449f83330ca60c1c2a382b90222217444088ad059e4164148400d801e1aac014800d00a2248428c82ef0f5a032c4868fa90751032e2288605019501460078029000a014406c82d311a613ac42240d99d7e3a9404c848301d60cac29b8b0d055a1bdc2ee8dc101b213ac45488bf086a21ea06cc83f108210d441c40518052001402884831d4a036407782950dee0b9403f8ee902bd036602885371d1a3a94241813b005200141ae835f1d7e3eb414a80ed00fe04a40b882e51a26118c44f887109d2068c464839f1ab90146169800f805200340028051001e249c27584e909ba219c47d893301b2057c0c584f881b30e7c24182951d49003e002800d0052014406c800f031f1ba402186190b7a063a007c18b001e03ba0c7c32b0dd2010c0dd85d5045d0366374815e801f003c06c415f8c320d741af8ea508523802038c1131d4901464a2892109ba062c2034029801a00140148051128a01c443184a1075101c62728187080d0146195854920be23ac7c88416805311fc006800500a2417c01482d308c500a627284ef06563c2c329905f0a623a940af8029204601c20afc8031b0223c2054c37d08ca39ac2164071895a0b4c467405180e2128416988e4801b001400680510151036606c84eb09ca249c28a891681b3219c42a851509ba215a054c0a9063a0d741af85410312219c28a86f110ae3704271803f108204cc08f8d271a560f6469740a983120dd2028c00d0a3a1aa4002836306c23c2406c851d00a212847368105061a1aec31e8fef0316233c46b8f8b09c62322028c0d90316003c028851d0d520d8c1b0851511a6233c73887d310e2227c3bb83190c82205c35d4051801e244c47589270a6a02d475884e919ee02a447d80f501060b947e3802e801f03bc1ad893309ba249a006c005001a057c0c7835109ba139428e854100a20b4c007405180a215c2007c8d3119e3b34007887086a3139428e88510a8201420c7c15f09ba13947d480b10316234c7b1884482bf03644808fa90316235a06cc54101b103be46b84dd11a50036006851d0d520d8c1b080ef1cda3fbc186863d1e121aea077c00d000a057c077418d820603dc55c8113025201fc0b5415f89d214742a0803f0116057c0c6810301ee2ae40b581290225063628e86a906c60d843bb88170816062c44f415f8d520d8c1b08fa902be1ddc1ae83610f3e205c2058f011149057e16f907e81df1474354800506ba0d8c1b085410316234c3bb879f1f523c0447e400d83120032007c5e70add0036007800d10a2036628e80518d520d741b084cd06c60d843bb400f801a1144428400d9f520dd2002c00d000a003c0c4805103ca1474355836306c2062c3bb881701b20c34193831d0d7a21c42f388ce81b314741b083630d561ddc3ee8543102e07940bc80af08a2004443b40518d5603ac06c815f00a203ba0afc10506e903be0c588d281b303ac28e86ab06c60d847d4877700a21f7465d857080530b4c46b400f801e0034002802901de1aac24180eb0312036482f885481df003c00280718312218a014c0050752003c006800500523eb4355836306c203bc038851b160a150a077c45100e306344284029800a00a4467851b06560d741b0845f0766150c46987df0f420e7420a4029880a0fa2007c00f001a0014038810501d61aac1ae836306c2036449088d31f523a9421c88fd013200a2038c6ab06ba0d8c1b0848311ca33dc1bd85170a6a026448680298eee1e7c3ea400f831600160068055083e217400288df00aa003c49c8367120e0e0c077802900e23d8c48e402980aa0264057802906c903be02a8103020a0f5a007cf9102bd001602a800d083e2174355800f000a0d34250891d031e3ea439d83f50e4a03ac077848306a224e220fc055083e24e40c388df09222204355805506ba0d8c1b08fa9120e0e0c2f387770f3e107404c8eaf06f614c407583f4892301540c388df0d5639c483880af1f6a0fd220fc055083e237c1998fad0897125c483441f890603ac3558fa920be0fd602a835d06c60d8448e82850a5d057e02a891d0a6e0d741b183611c8a22042418ea51f5a03ac04c8907050a124c2f2815e84431ddc440879f044101461b183610a4233441ae83630a42124a014c5e7110100360148055001a01441fa8407083e24ac28a88de883f))) (q (q (ReplayFast.packedGroup 6 0x25ac4cc8957062226bc2f280930a5e270a049c95712d626644d785e5012613fc40f87f706a9024e357896b062240741958ea5008e120c374861911ea25f404c835101d6024c31e8fa70e521d441a4876909ee262a297d06d0e9e41844e044a78a4a129a145c34b0656120c0238053045e0d440718f2284071bd4294832b013e080c4ca8ea51ab2267428f8099132e0fdc22986ab05150f2e7028e330796320a1f3cfd302920f9a185c33d061513fe4e08fcd13310e6e2f180111e86054a1ccc39907360a02214c6050c4d0c2e3038fae84fb0d1413e830a884b3bcc0b7852f01210b6e1a2867d1b820b6c823402d89fe00b2204c04d0e5200ba02ccacd0c2a16fc02c43c58a360e0622c85e500f10a7614e811286170c741a286af0dda18642418ea5048621340298f7f01260e5c18582a10c710dce09b8e4486e30c3c0d1903705e209a214fcf3b0bda0452139c31f03d9037e06f837084c3405c3ee4219862a0b3c0d18153040202641788218812b02542c081890316264a0ccc67b0e5a14f423a85310812066425384d30852128c08784f104e60e04351829f04c1095e188830f13bd025604a8257084a025412b853d0316062428d858706e6266c35483f70e5a19ec2ff8241129a004440b8ebb0eee0f1422145878a2a095e0c5818904ae16044ce8ebf1d4a25342f283ff81320ffa12bc18b031216044ce899b0b0a266c838825713291616405894c8b03090c04a457b9f02347a2bac77d0ed508668258218895b02fc060802e812b025428a84ac8ae71e9c3b045718c1204422b4c45f0ab21d547d344ad895a15c42b4818912c915c62568189136515a60c484ad0ad23afc4a881e30adf181c05e8a528ad306242568095136228ac4148e7d002215861228950895b12b42b0818912dd158625681890ac23a9475f80991292158e2f283ff9eee35e41ff4561895a06244b68561101625222b0c189095a25b4838896704af178422f86ab0a360fdc7bb88290f4239f412b44ad831202dc22f84ad1d7e35444ad44ad831202dc22f89c50ac212b44ad4561831202dc4e290711372178422f851b017a13e43d6870f0f4239f43f18f111e3612242a145598a363992256c609095915562f08f5a876b117c1da41ef83de030a2a4c45b0a85151e2de805a8a8b0264756452f8b7e3faa289c5e10bca2562286c5e10bca27c227fc2ff189907260e484d289f30fac302860912dd12de188831314250d5622984b6815314b405442a986960aa20a7c6e9029d0d061a0835489b70df42b0436b89c20daa007c677001d03be18d80ee83ff1aa40ff445588a21154564409588b202521b9c4511325095e78882571e350dc61b98371050113565578f9513d113363748042896f182425b44bd9e36105424283e4896f1794313409583160252256c3190fb1025604a818920f625844cd80bd13260fdc2f0860907d61eb438787a11cfa1f8c20a8f951e36150c4a6848920e2265204ac0950312126a04ac6ad0dd214f402185371d4a120c023809520360d4224dc99312c202dc4ce410d864604340bc44998bc2289a0d8c2510cb2016a024c1b1009a012410c448d896e4012046cff104a6023219ac53d0bd107260e484d48513000c1448c61039a3682144c1d71411099e246828904cd095619a825518d207546d444978006125c0ec81cb1b61125e6ee81cf1b41071e0e384d28927156c3e344918a3a146c4d8448d85123152046c1f1005e100404644638d1e0fba225c50307ea3944269408d805e023404b40a783de029a21cc3d5079231b2216c4e9161d10a623a84d300ea3d5a20fc4d709a604a42784045808a013c0b5441d8cbe1a8a20bc5e120ad104e2ad8390880f13a42bb43e987d21c821fac50319910fa677e8fee84ab095419a42c7858e263c15f8980859b172c2e6805a858f0b1c1668a74824b04a409243dd95b62b542058a7887b31a3447a43d785be190c32a802d042642020d6cefb1d0a06b21e0c4590aed0ece35485e108160ea62bb839f902e207c3d2839d87ee3f2c20a4383805e3fdc348808286ff116c7864125824a00ba05bc33b017a02da1bac12501ea05b2041c02f01063f1a0c7c67b031e13621b3c31720d9029e05380970a0a39ba1b2c2c3091901e603c83fe84eb09d440d85570abe15a200fc01f002604521b1c9bf09d62c8a0f5c1eb06ed0d863d08418829f17bc0a7435f829e424a1aec253057508ee37485ef047629dc0cd867921250d46195901d0a920452183c6091e7d0bbe30483ea85a71a8401e86a682c305841f942b99e861f5a142ce9908150a060b181ba84ab077481842278bc2178c50742218a42415a074c0e9005d001600287d0837700142ac4181800a1caa0b1c0050e09057e33786e30fe1044618c818081df0d14378875c81b340b401740cb8bce3e546a183fe816f182c2288d9680ab06a466d83dc80a30dfc1ef402981163b6a007c255147d0036304833b044d001602a800d000a0d8c1b0800f123a00a449c86a90a42014449584df09c223dc42e8777102e02dc49f85450816230445682dd049a0c8c0818ab902da05cc1408123014e020a05bc055001a003c48e800500a224ac270885d06b6237c1b08363005224e429086a90eee205c2059057115a17842f18103120e02dc440405180aa0034028885d019624fc28a818711bd) (ReplayFast.packedGroup 6 0x1c481e9059052203c41a74071890603d4038807f1d4a019616e806481e30c3c4f1406585b205c2000c09300ca00040788aed02560904523412b91b6037605e80398c12114c1fb85e10a461aa419d83eb1a9e1eb43d982eb03ce07a43d08e7d0e961ce43b1824f1e223ccc0c282250072160c31780dd036e06e414040f1812601940008aef065203c455683f708a61ba42f78337029e291c30480bd088e1ecc39c8f65030a2b9c08b84cd0cf6050411f40f1848203c2000caef13f6063c0958aad15da0fdc229820d14fe0b8c55c80990eca18f4000420d88a60fdc19b85230d521794125820d08461d94236863d0c823d34570420d8632148c35485e501323d8c57086411e66205c40e881f0eee0ddc3b487a503fa0834137412b95da0b744fd8319073229fc0958ae104473d8c08282d902d904ae33e83f70a461aa43208f33102e1ddc505846d15ce14f409584d6831f2bbc117818e801f1ba4007418f93f6024604e8a4680cb024c0c7809100ca088c2f08b2e844709042f08a6b065e0a4c2f08a6b0bba0cbc72283271d6a02bc2808aa102f20c3c7b782cb01d61dfc3c087590ece0d2433e82dd051a17fc12482690342086c0f08223024101960328241165e14cc53641618d3e17ca032c24106620a5c18985231cee019475a903c80cb0af4189867d1a3e207c3fb8e45064e0194057850102f20a342ff87d90c4a113422e85c7007e05843514297866229ac20b829385262b147fc83550efe1db47228eb51542092c14c82970cc2045c08f83f51655105e19883550f061fdc7228501051a17fc229862686ab3dbc75a8aa0851b0d248274091831e024c82a8091165e0c4c2918d1f10461c4418983311cee3dbc15e82c515460e64563418181a6000a048c091031e4154511852320ae208c388881f0f4a0cc4049824f1ede026455c89e281230cc4049818f20aa0c440488181051a1e0414882930a46415c40f87a5049e0264162835485270b14562428d8f4239f468f8aa115723a341fb84530132145c20d40019572000483f86bf0146065603f802e83030c4412c903d05221e0475987670f4239f468f829302a60dc404c80eb1f2e05ec5928517091e114c788409186220cc4049818f20aa17e4146867d00620244354852320ae205c40f88230f4a1fdc388829107ee114c78887770fb218ac75e86310b4218040ec866b0afa201c0ca818087330934819409185ba41542fc809106b309640d182cb1aae344c5c7817286ab2ae4539409195422ae416c80908607278c04e8a30831f3afc0c7430185c6022c3c2414f86961ba40a7423f89b20fd411f8eb881e31ba4194867d1de604dc75c80f106050bbe05e82ee831f024c0c78301045e2892180c18f08a60fdc2f2822f0a6e3a947468f9101322a8c593851f083609b63d4875702a508be1a5822e831f114c1fb818f14da289418885e51d4a3e4404c8b271f4e147c7bd418f88a60fdc13689d51f220cc430480bd142e0bbc6a7851f0f661c3c17987390ef206142378117031e2872136c3110bca1ba404e85371d4a120c7468f91060223d404c80eb1462297c51d905b0c7a147c125826d0aea093a117c53709063a3419580f50dd2003c02988f5045e18d4791435188ba3fd2180c0530c3208ee7bf8ef2829f08ec2808fbd0d8a18340a7400f9cfe19f477982dd0a121404307860d001e016c328869f0be1065e0ca819706ed0b1e08f85f91a75027e4b780bd09f1024e163809f0126122c01f860508ae1724180433d8c0a0d62163c09f048a027c04982c7139a26ca163c9cd12b6090c2298d5112dd038e80c8f94813f024c76b809f0d6a17e404980e3132625442f1852b067a11347ce89b30dde0bb46ac898702660b1c4d6433d8d6a12dc4a885e30a560cc477289b32072181441882a30e2214844d58d7b1ede25da13ec6070545038e049809f01c625342958f95102e39e47bb8f9b1339038e04f8523082e205c73c8093207214ac35a85130662038c7cd895a81c7148c20b88230e22207c3fb87a50522038c101c44d08d206ee57d862a81c714ac772824f013205fc19182cb1301027e04981bb0406264c4a8896513621ab41958ea50906026407586f5043e027c84a861900a625dc380863d0ca219242ee80e31f1e07d415f8347130d080e049827d0406266c2898fc08407024c0dd833d129a25842f28202867b14a413e86ab067a0cac75280990dea027c6ac8eb912a625542ee851f08de0fdc2298276867b3f0c13ec1bb04fa17e44e2896d0a261bbc1768fc5026626344de82c7823e34ea13ec27d1e06267213ec27d1e06256a13ec5e50d5a0cac7528483013203ac781896f0dea087c04f909500a62604380863d0ca219240718f8f03ea0d1c16341bb837625444d881e31e0615bc4d941bb8376058e19e860707ee114c0b141bb837602744ad41bb9e0625642958ee5089a35420c9c3f7089e064a049c093048a02ea0b1c0bd1b0d02ee05d8243012502ee4d7896b12ae02762298d5081371bb413e409381360904049409b933225ac04989af1d7e14cc4e04093933226bc4ab85e506a2024c4cc8957062226bc2f2885907ee114c14589c109fe148c38e87d9102e207c2ff86010c063aec3d287f70e5a093c20a89bb013a026c75e847308e20e640dd84450176058a145c6e905150d467e089c28127)) (q (ReplayFast.packedGroup 6 0x89409d8041019e01bc04382410bf241547a280a703da0b9c06386af045608cc0de82a919c214240ba829c814f082c2104087815e091a021c04308720f2a021c3c3079e0f44638404180820004021806f02c204542f080870482343410582251aae1a6c0a28fc5011b032406a800a810f000408a806f02c21784020813b0086021c000813b044a091c65b832720e205e4131801f1de2253c06a8d7d03de377a043c6930d36091c1b982e6808300040468225048204ec021806f00820c9c8388179003e058408a85e11bd632dc2e4803f014e07b4043882703820d2414f40a7800208946f58da7014e073c06a8d571bbe13d40f7c40f1b9d04560c38ad8814f0894027cdeb18ce07546d34041811a000409d82e7069219f4020832720e239140bc8501003e1f9c373404180820334046800102760b9c33e834900861abc19390711c8a029c0bc85030a0204dc00f86e70d2e013c1048408809f007c10d830503e20aec31d8f3b1e7a013c269859d0a8d01362f08aa080830234000813b05ce090402680410f160a342808e6e80830134046800102760b9c33e8349064e41c40bc8041022a3cec1ae404d811a000409d82e70692090402186af01ae0c9c8388179003e07bc10d8729009a099210ccc831a7e0ef463b4215a0ee3202109c4ed09ce2c7a09ec04f07190236000806f20aa010c046813d044a2e3c0ccc20b1aad04f6037905500860234000822503d90236000813b00de415402182e70cfa023422680d5041605140d48d131fce04f4147817b061a17fc28b8e8102c3061c57641459892056c6c2408d8002091c021808d075a05145c780c902c21cb430783a704161fb20b0cb8f0416002a0a2c06f20aa0582046c247000204ec173804300de415401f808d171e0324043820b001636140a281511a1e33e40cc8f3a841702ec0c381a313f50236123808d04161cb2046c3f30f220fc40008043093e061c4fd8ad914fe068c046420b846e035a0f6cc6702b6378a0e6cec114fe2ab41b28ae0826301d409841c5992a056c725416188ae321471e83d51c69023600184210822329c65681d51841010e037804303da0904000849302760b9c0468f7f051902060438081005d02360f682150a0205fa021c06f03da090410a82130002124c09d822502c2204c2c485f30baa0234779804303862b0c0998d171a4a341c0e68c3501920f8c105408d8002090409d808d1de201ac0a19071003d0236838868f0002089409d81c501920f8c043808102f23cec722808d07ea2b0c692820b9996110468e41c5800208940a182670276007c722815b028a140461a828d1da102361a482b7051e02320b0c06f03da090424981c502c208ec0e14161838a07b4000806f044a084c09d820b042a1abc33a907101aa125c72281790a02007c0208e7f04ca3cec39482190dba17540b04219808608620e2c06f03da124c00090710389089616782d114fd0716120813b042a08940e2801f02f1089609d821304160854357867501aa125c05d81791cde0b3c00f80410a0614041328f3b0e520d2436d86d909ae08665618d250c3e34820f6c06f0bf106de05e89d480df3afc03740f984a603e423c41b5971e0da205dc18714fd01be0378243017601bc10c80bb00de0b9403780bb01870c7c82f86f703da3eec7d684831d4a03b447a8053052a034c0678651038619d42e78ee907d902ee05d806f005b0b8418f86430caa00b205dc06f1f5201bc12181b7017601bc06189d5144a120c023860704e627bc08c81b520be1bdc79d801f1e0e070468d40c3836e1b9411780bb00de120c75280470092028c82f86f71e76007c7838225018604646888ccd017a418a117c27300dd089651d809d157506de04d806e829f0f7c03a83ec818b0b747c9406f80de04ec7d6800081230b740b8406f836e27ec1958ea51c5a026456c85e5044a2bbc03780911af62b8428f8727049d02464cc8aad15de0cac7168ad90bca3a9404c853714fe047457380910ca611d425184531eee0db41b088288123266453f8ea501322b642f283150586120c0758ae10a3e093c3d187a90ed21d5c0a7406f865638b429b8091068e08bc12690831e4601bc2fb80c50b2a13ca117c1b714fe089457789fb065638b456c85e51d4a02640a98f7d0e9908961958e2d051602460db89fb065638b40488ad884331bdc32182ff06710836045846501ad07a622b83cc83cf0d3c78e833314d906e62b2860f06bd053e10c81a3029d06de0c3832b069a38b4000414f8a9e09c20a0c45d071d012619585371f560122000c0930002050458c814f036e3ad454941b795b20cc47668b11059606ba0c7c2d50731053e56c833120aa053c55d8b191422063c54983131d1a145c1628e76831f0c4c15f81af069e2c443c08f631d6602640a9414f95b241542fc82dd073228441ac8a928283000456c80930662120c75f8f8d01d62844549825700e22aec15f824b069e03c63c087671561000600080f102822bb4049857b062e0c6453f8eb513f5050600080f10282090482a8fc0828300040788093048e0ccc7228eb50a2e050418985e120da39dc1658a3082830ccc5358aa11ee628aa095c5e105e903c6000809301e20504120812a828327ec2f28071155a3a942418f8d013203ac21a8a7e8257058c52340f18002024c75f83331f1a) (ReplayFast.packedGroup 6 0x58405f80190176062c56b80c315d241ec22f8eb5157200dc2f089f901322b7c0f1831913ba085c2448204817719547c6901d0aae062406189bf0bba02ec4d641618032063404a41559e1a00fa0a5c5e3063209f2061c189132d02fe09f818b1452091409f80bf031628a41ad8a351f5228b42508cab138e1794061833d1465030e17280c2827f02fc0a58245027d02966b18665023e029209fc279029603bc0b081750a3a0b8c3e98103031a0e640d3803f033204fc271851d08c205542a18261139104fe52d845f027d06664e98a5d032313a40aa417582c2052c07782e314de1f4c2508eb5031a0e6452c908b14ce28f422f8d630ab220ba0b0c14b07ae00b20a5c2e302c2052c0c58a4b1d6a1f4c0c683991396290452280e3146d05860b0818b006e3ad43e9818d1486272c520808d148905860c5901d1491055628e801108c239a20a5c18b1f1a292205fc0bf0312257205fc14b03123ea404a896508be0ab46bd896d017e27741228948829706240c58960827f2764537813f14c505161148d0d04a904fe26e814a826f28842b88b2c822b1f743ef8e791cfa358c26a8aa881d30ed44a640c780222532060c4e509ba26e205fc0bf09ca13ac52e40bf92ce13744b440bb88be3a0a053c4b30eed02966a584c2811b13740bb40878676398202bc52d070d008618e8fe6802b02140b380e8800300047d48014801b205c3ac800c802b00547388000802b005453f806f15da00044fd85e3010e068c0588057017e03040378aed062e079405280eb15c2102c320881d00421da47e44057800200544fd80b100de2bb42f1805715de0cfc046844d1ea9023600a8a7f13f6068c03780570df62bbc57685e301ae2e3c0018ce31b32181421d8d9d1c2e35ca02bc01514fe27ec0d1806f15da178c18b800100ae11342328acf0b9218ac3fa8eb30ece39f4100840b05e22b8474381e5133203ac112826880af000404380b1002a000453f89fb00de068c04680d70a7a19ec7e2872d171e08b4001881508ae2b3c106808100f6266423e80570399021e00a8a47067627ec0378aed14fe178c0f18087062e1aa435c408d836a035a043c75b015101ee1be80a71e1d00560008e7100f600540378aa1062600044f185e3010e2a8c112897d1d0e2a6c29082f4810f005403d82bd000202ec1a5903d044a19f44be808720d202d4091808c8177000400a806f1542278c2f18331062628c405d81e512fa041454d85210d7a0a94054407b802a000403d8e7113c501ee00a833100de2a8418980010bc639dc2908a9b1d0e02ec4be401585960004738830f00de005403d806f002a288c198830f069e1dfc3ac80c714d6068c3c08767022a05844e041158696000403780b51c5a079417c80eb01ea09a41258ac50cfa0b7483482b3005e08c481640c780de288c054c0bd060d029e1fe842f205602a2026c1e30bc61aa4026825b03fe159a00ac0011ce20cc41658014811b00bc03ec0bf2059005600081af002a000429a830f069e1e043b38eb30bc601f2043c2dd056a0be47164015942e061c00a407d816205ec0758370809b1aa44c2825d0043409c10040159d0e255a000c01500de008400082450486288c4f18a1113aa0d9c5124001802a01bc000822500fa2a845498a7f15460c4c291804d210901f6000822500420054037807d048241545118a11144a27ec18b80a680fb091c00a807d000208940378161022a0c5c29186bd102e208c73c871103ce291c5158aee80fb0004112806f201a0c3c0f387811cfa01f420585e120e22c4203ec001044a01bc03dc795165d008600a806f03f617e482a8087048601ec0108aa1152628c4551831906163e52010c24300de07ec82a85f9034636640638357059e024c01086951b2a097418a808d00fa295c00d8b1a811b2cbc00d8a6a80fb15f432081e30942297a010c07d00421234046407b83563ce4372807a818f36641ab8d56810f01bc0fd90550bf2000437d813b044a37cc17380871b32068c5508a9314fe2a8c7a480a78a464212043cd131a1a2e3c6828e5d193e04fc0ea8d3b054e370a03dcd0d171e340c72c8c9903aa36f2020c043042900e617c8d7e802f005c0098138802b01bc0208245048600545c780c901aa00e403d407d80fa07640e58db880fb36340e98d48802b0104122807d1a1a005403785f920aa090c4a785b903863fac37882da80fb0104378807c809f013c04381d303ba3162043cdb903a23252010c021010e075c0ec8c94810f319c0ed8dea80fb00540378041048a41542fc8243007200840d58d130ab6157430a86df0a0233da010cd571b1a0774624401580de010412290550bf2090c01c80151a1a008406480d500f71454005402185ca0514049401580de0104122824306ae00e41a990550bf200545c780c901aa002c1d581ad004100e60c8807b0346288c50889d5036e00e203dc30315250086172851502662b0c0058d19039e34da00ac3450d5e008403d8023035606a42ad855d002a18540fc82a1072d01ee3578f5f00fa0e5c2ed8f2c80431abc8058021084206ac0d4855f0aba005400b81548083000402080cf00de089405381a5010e09042fc9055033241542fc813b05ce1a6c34c86931cfe3bcc1d581370a1216cc3068063059a016c01f858d00f6128c1098c8a810f021c02040a78002)))) (q (q (ReplayFast.packedGroup 6 0x1fd475987a104020bcc1ce40378316003c05a802d03222b8c014845f0bca17e428d80090a8601243ef84fd0f42105424284871c9e33fc13f808c805b003c05a85f90052062c0048037020a39b47cb830d01323d140168ae9073629f2016c5e50132117c04684e3007e022c0d3816b00d6085c1b684a9005a1a5c34c8dc3193e075472e406b80d62a02046c1771b0a068c5404071826a3e5201bc18b0052003c2f280b50a3601c456f8ae9006e1aa4046845f073d01c60c58029001e179405a85f90a3601c457186a91f2a117c0bb8817103e138c3d2803f07ee3c443bb836d096a12cc25880d91a7600c47708e2e81b30fdc3bb84b300621a44045818d02e101e67bb8ae480e3137423780498052003c2f280b50bf2146c22f85430fba2fd47ba400f9d4a026424180eb008e3e4400480490052062c051829500fe003c0928171032a00fc22d81b914f601ae0d18180801f3a9404c80b51f220024014818b0ac601ac00786e908b218642ee8071013a2912038c51b013a093c52187a109ba16ba035c51b15ca2bac2f2845f09ba01e2014c009031602d403880ed01b22aa41848b21018a01ac24681bf005103660c88a7915b62b541ee8641103a1da418a81a301b103b60c580b500e22b6c0048a7915ae03b4554812305ba2b540d6803b0aee03ac0d3845481db062c05a807115b6002453c80ed020a3e5c04c839a81db2b5c08f8a79066e2b6c354907b15aa0f740d6846f102e20842bb87750e6210dc0c2407189063a9414a807f014603ac05a818b1f222b540768da5008e00240248a79062a01c4554824b03a604940b882bd032a068c01f826909d21dac6b08c450f4e0f1c2a141d3816a062c56a8da515ae06b4237818b016a002408f80a515ba003c3748a4111ea021c31e847b0e6507460ca80828373146c22d836f09d216bc3d087b707c1065624180f5008e3fdc1c183d8832304143908f970096028c1f481250879003e29b86e906561b0432886490d5e003c1a581b903ea09d4241415585960dc20a3c5e31639048e16e822281b30b0413540b5816a079407a80b11c5a0bec743818b01b227dc7d689fd0012276c20588210f4e05540e8819481b3074406c818b1c5a0bec0f280f5016a3eb40588e87041a065401f844d0322048c20381471485048e6aa8ae3149213a405440d9831638b417d82f703ca03d405a8fad01623a1c256820d032a00fc2268191024611342568ae302aa068c2e487e30e921fdc31485ff047a06cc06c8ac103bd074605a81e501ea12b41234155889a11940aa4195902a065406b41cf84960b0439141238b9206a207cc12301f102a619d8f870ae602a20c8c00914f62a040c889da839b04142988f4d094a195c632418d9dc2118a0a3c57113ed045618a856881bf037c53140e3962e299c1da8a1e81bf286c2b88b288077137401d40cb89ba15da05dc1b71f0d002600485190a3602ec00c81891af626aa05dc0090a2e3a3202fc4ef09c6265a01bc01115d100b640784cf07dd001e0038c56801306240c5802d001200dc4a6899b003235ec04a80bb132500de004818b003235ec01b805f13ee2b547ca818d02ae208456f803f0f4e138c2a4405f806e017c0ab8191007d02360bb8ad680bf00dc55c80991af6002400c818b04b221b44fa818f031a27a44fc81b7023e11bc354845f0bc2150c2ac82770fba1f7c41083fb07f21cc43de87a11a3e3c6c7b284c309820d4420c82e90c7e19c4333805f01bd00de55c809900120064016818b13fa2b6c171818d006e0e02004c0ef005a062c0c48009003235ec046894d1326266c04a80bb9a8e05da046cd7b00120064016818b011a063c0c680bb13ee2b545718aab01c62b7a05dc02d001202340c6818f1572026400c818b017604fc065811509ba02942a184511551032e0658ad6827f27a405289f881772abc0528ae8811b35ec00c818b15e227fc56e8ae5031a0234575400984b2051c01682e11af6096408187d306f6090c0d3813f017600fc1c584e3001202640e68b29025a286a0e6c0990bf207340968b1d08c217941b78c22839b06f450a837f04220d42016d01d0059051e121809e805b062c0c4802d00323e346bd899d012a26540a380c3014a260a0e5cae9023e2aba0e0c227143d06f624c8a14836f27dc26e89f8836b10fc26041af85c6094433d872d0c1e18340cd81b10b161a8a0d6cad709ba2b520d5c2510cf61cb47f6819a818303041b14149867e0cdc4c741478caa155c192824d05ae0a0c2ca82d7049a19541928fe081ff0cc419b898281b308c40de80d8800f001c14140e99fa60f9c0a4814701fd02861dd8e24813f02ec05f80e901de062425782ad1af63ea404f854109ba26dc06085551355027e07482ad031203bc050809f1f5212447c3409f8fba39e451587dd1d7603bc04f40a19f5212444d980a1145503a60c484af0a7e00646bd80e90922062c4c980b3132a11bc0c5899b0d52117c26840e98032407475f818b01d1044e4d980c102ee256a074c99301d2267205dc113017602fc122818903562ae416f80cf20fd06ae4aa8fa9013a26b2089c0bb03560b7c0894169885a2ca2089c0f702062ae405180ab0226049403f8168835702ec7d4809483531c2c0084199810a0652096c1e30572004201bc037025a2c1a0bac189135905861bc81c88177) (q (ReplayFast.packedGroup 6 0x25ca010c18b004219ec29e8009001e0124716802d1ce20bdc03d86e70bfe062400781111299008600480b1001e0124010806700f639c4029803f08b2017c28e85430fbe39f40c480c6804300240078049005a0794075807b0312008401d899680f706244cd405388ca01ea024cfa9001100de7a28d1302f500d627e8442806307347b1402d9f5a0022010c18b13290026018800f012a062401689bd00921784004803501de1bc44bd8245004217e423b8954805b00b41218008805b002401a8031001e02540c4802d006e25dc4bf85e1063a1bc46e0824502660b1c4b84037801200d40188189001e0c7401b896513621aa418b86f11b8209144c3895103c6073a01bc009001e00c401a831d005a02540c486f11b82091401081330bf200dc22f85e11c8e34ec066818319d900de4ac851308ed00d60188009001e02540c48035009226fc4de8243005a25a41b3897a806b0024121800f031200c401a802d006e25dc4c080bf067e117c5158e91105e252c3d390710a8613744bc4037801e06240188035001200dc4b289b31362052c2b04037806200240c4800f013e00dc4e2896f12b6044c2a2812c806f003c0c48031067e00dc18b800920da06244a481770736117c04c8ead011900de4b68e9112b100c6004809b0012090c004800f012a062401880530dee417c04f80371366261c05289aa806f029c0168ea50c3202642ee80371302256c0608114814f25bc4af80a512cd027e122800880a7003c0c48031029202544b48049137e3afc7488954806309cc004c0a9001e02540c4818b1326014c28d809f048200244a68973062a179405a899b0bf21aa40bb8d1f1a8e205c40f87a5006203fc0998983023e092c1bb824f013207f47cb8d131a1d00c64cd86a90cfa00c41fb80a6816b003c75280990312062c4c9809f048225342f2851b049e003c0c4818b1326027c120894d0bca00241368972813f003c0c4818b1326014c016896112e6027c04e894c813f003c75f809f133502a60c4800f0316264c4ce851b015202d44cd85e1048200244a68973062a0bd205ac00f1d4a062c0c489931d7e25342f283ff133902a600781890316126a04fc00f015e0c9c8388179132a03ac01d408d812a26dc18b8189011a13748368966811b06244d580cb136101ae0b6817100fe042202ec6d7083d003e007824500ba062c0078ebf015e3ad41208ecd1c8a145c1938179011a03ac2808503013e02a40078ecd00d6117c28b816305de2bc43d9870f0e721f8c0438543022e422433d83f48153117c52483b31485027e1ee8adb14822b5440b803b0e6239e456b8a2b15ba19ec26b8117010d023653c8a8114f602fc2f0845f07ee0bbc3d687a11cfa12f2035cfff102e3aec177405d9ce2003a029c0950185013628f8140804b00740124049812a05d2023ceb5031d00d62488092805b096404f402b8a02112a012c02505550046233802a801f003c2508010805303a401f4011802200a400489e1001e00b450c83171f5228341ad8243143641b44e840298022011c014800f048600b47d480350a32012418b812a809302dc4eb4035942600d44e74047802200b40078fa900520d6c28c8a27142a06f4354840b08be0ea2014c009001e0d6c4f38fa90486277c05b80be80371fa426c4011801e0d6c0088fa9005a41cc1218047062a012406f40118052137400782e50022069c08080f501163ea401685f920e6090c1ad8009009a0c54029833f00ba020c06280a31d5e140c280816100420d0c18a806b00363a441258abc80d729642f2894e80bb00a4016800f1f5241cc00884dd06b6090c0268053062a038c113805d0545014e00782e5034e040407a808b1f5217e4121835b0012014c2f1806b010603140518eaf0a0614040b08021129d01ae007824306b604dc5344053963a0274537404d8012042c05f804d0a823d6a026c0bf0ae22a92008c00f06b600a47d4831d05ca090c01690a30bf241cc0238315007e0044024c33f06862c4c7488a608023118418a8169162a298c35485e30022078c19d88230ef606a4026857d04be0f246f782071b9d011e004810b15222a7c05f803788be3d6a014c0290bca003c01b8047080a17e4004802103463612023c00f06b600240148037001e090c05f833b02ee3a44552403780523a9404c83c4805300b4004800f00523ea4839803716260d6c58a82430296295201bc00f1f52090c1e080a914b100a67d49073152a3ea41ad8029152d00b60078273001e120c752829500fe002417286f70486014c0e181448053052c12180be801f062c00780b5005a06444fb89f5005227f400489db0816207c3d288170d52146c2f0845f073a15da016c00f031600a44fe80b513ea146c00489db0bc2117c7ff881f10421e943d38543036e041413d8f968053003c0c580b513ea146c7c88483008e3a944fb80eb01ea02640518295037201fc01f806507ee07444fb89f9036e02ec09f846f0fba27fc1d78776801f02d40168191031600a4004800f006e29ec7ca881f0ea6205c73c831908be068c2a987d9148617fc3968078806f17940bb8f95103e1e9440b86a908be146c1ce400f801e02d4016819103162b8c0048a81005200dc274803f011603145578337062a117c2f2851b034601247828af0809314f433d809d14923be42ff86270fe6) (ReplayFast.packedGroup 6 0x400d82e300aa00aa027cfcd02260884063402b864638b428a806b014a00ac035806f0a2a0d2c027402b80d601bc28a80a700360b5c171853d0cf61b9c2ff807d0056391402c407d864601bc0538179015e016607980888037006c02c805480cf043404d401b80d601bc29e85150cf6029c00d81ab0e5a01c401f81410bfe01ec0798457017e178c2908e80803701ac28a801b00de1dbc02740598a2a006c0d781368037040c035801b0a2a02a40d5805901da015405a80d9023202f404387350ebe0c1c038807a80ab0c8c71680aa803704fc3968233027e01ac038853d00aa1cb430681b104a2066c33d851502de00fc07c80f7020e1a8c2c7801b00ce01f422b846b051103e60378111003200fc22b846b01fd03b607680f882833bbc034cf5708ea071a00dc069003504fe28a813780e2091a09ac46901c6022c0138f4d02020e440a7412f82ae000203bc5c500ee14e4763412d82e6050c049412b8a1e132426582ba8083010466b41278dea3ddc1428002824b01cc15940a187e20282090c36f007d047e285854c8143028401f40fb88de3ddc092882910560f9438681b481e70c4c18c807a81530c8c12683490dfa1a1c19a8121056a16fc08f8fea801301fc00440a1815203cc05080fb18f104962408f76823f08e4090410d830e029a07fc5f90226377a07dc0f307723222079c0a901420f3c1db8c7a81430f4c1e880a081db061c01d40a9843234fc1ea83bf1c4101c676b8001064201bc0388241048a38b40498187009f02a4053804f0075038e28187e48177117401f40ab830e024a038ced71d6a000202cc331067600ea027c0dd014901262828d668087149c69c80ac80633ec400c8092805b01bc0484015848600041708001048a03fc03780ed0bc600642fc80ab01f20c6c0388179021a03ec00a80e305920464691812f09f6013a00ac001063601c40bc80fb01d605fc28385010a06091407f806f01da178c00c85f9015603e402485231af602ec1a081e11f2a15f440b881d034239e43dc8fe50c7a00543b8802d008603cc04081f700b23ddc19a803081e7253c07981c880e3000412280ff00de03b42f180190092148c04c80708157091455c82df0206063c06780ab1fa2013e4a787ef009d045e29082a2822b156c8104057837a17940a3401588ba178402b400982ca0052000c009000101be004806e81270024049411380124152088c00920010426004887c81ff00244ea40f9801225aa076c00914d503a60048b1881c7002451d40df80122aea06cc0091559032e0048ac4818f002458840c3801226d2060c009157d02fe0048ae08177002452f40b980122c9205bc009164d02d600489988153002446d40a780122bb2052c00915b1027e00489c2813700244e04095801227ba048c009144502360048a1080f700244fd404d8012285a024c00914ad010e0048a6480770024523403580122bba018c00914d900b60048a4e8043061c001c00900062b440268ae915da008402485251f362bc4302833f005a12ec36a882d0e1e060c0f4402d80122bb40268ae900060084024852515a2139c4cd8f9b15e2181401a85091cf62a0401689eb105e1cdc0438a4900fa010c01d402d80922b44273803113350086004800315a2115c0268ae9072a2bb4010899b023601ec23380831dae17e40168e26810733d41d184930b7a16dc6998d350c3634c203dce1f19ea34b201ac009009a2ba40018ad115da02b456d857f03250086004804d15d2000c568839515da0084578853b015a2b6c03d808303261ebc38680350989020e0048aed0bfe18247df8a4880f70024576802115e214ec330807b0bfe182477c8a4880f70024576802115e20134574807b08de109c571407b801201345748aed00422bc429d80ad15b6000c56881930f5e1c341ca84c1006b0bb40e540218012000c5688457009a2ba41ca8aed0c0a0cfc01a86610cca2abc16e857f032607a456d80bd08ce29240108e1e806b1b54415882d0e1a1c3c01a84be809b00245768539015a2b6c0018ad10a563b5c2a589fd089a17942fc83f700f62bc43028f77105220b43d0870f0fee0134221862315c60e4c1de8475055e39342eb861080f70024576806b8a7214ac7cc40558d0a3fea001c00915da14ac0048aed08d23d3c574854b0a762bc430289eb105e00243e287370d9a1aac576846900062b8c23780551336138408d84c1201e3b5c302843f08761dd471b851f1d3a2b6c75180b108910156004800315c611bc57684690f8a1cdc0458055201e02e406b8065155e1994263839307e2171c2884055895e01aa001c737095e000c045805500d7045c04881ca80ab00240458aed08d217f42858087201e292405c80d7048202647bb830113fa20a45408eb302a6177426d802c8007002457684690e6e12bc4cd811b201e02e46bd8ed7150227f402a81a30006002c22980d701622b6a02bc5c90d6d010e16e846701f217f40358509024e015a020c041008601ec1e583c71c1901ee1e98fe880cf0494017808309b205c41d083a680bf3ffc1ee403b80762aba024cad109be2b8a016c9fd0bca2b6a010d0690749003e2f185e113e900260c580490312003c0048e7100421614016403b85820a6a010c02103122672016c049005a003c03d40218042006400440218316003c01080490312))) (q (q (ReplayFast.packedGroup 6 0x11a401f8d3319ea10cc713401382761544010815d02a2056c6338c33002630e2010c13b1a66322c0ac814d1bc633fc009c69b01fa004a00fc0010a5612bc00280c9019e03543f8804901fa337c0128d33010200fa00dc0010bba003c05884948023000403885f9022a119c05880530021005e038800d000a00ec01080171e9229ec290800509c2003403889db0bc60004295811b0d7a207c3fb82031dca03ec5414017800214ac0388037001a001401d8021023612bc09d801b13ee005c0d1802308ce268c71681e51dca007c5728f3d023a341c55586910072127c2154023801a01c44fb85e3000217e402f8d99102e1bbc73c807880370dac0024017859e29ea00ac1870009004e09880a08023204c1d180a08017109c000400980e2014a002c0090002001457c801500220ccc23380b1089201c401880430f223eb408a85dd086214e4716830d03ca40e47628605106215ac255871100a6171c1a7801f1d8e028406481d9001500460008005001a119c7d685510162112400485dd15f20054018807112e60cfc3028127104a006c4ca40098002001429384671e9e0034004808b002604dc0f280b101ea12b4106400980220002002c0930012005c000800d00e214ac0918023004e171c0148ea519f61fc402682f905ee0c3417d810105ba04dc2fc82b1043a12b401783b1018a035c047802508d23bb428780870802057c3ed803d008e1a5411e8063001e042c02b81b3037e016c16583310d5615e4035834f0efe1e0c73c81970e921b4c36881df0ba218b42d3825f034607ac002402980460192013c0230002048c014846900820284032802701ae1fc43978101082500a6000852b001a057c020802901a603347ac8cfb026e0be417b82fb05fa08f427887eb003a14e409584b88047000406480cf01aa021403f8cfb009a012401782fb012d005e0188000801300d400080930062005c23480d3019a00043f88cfb05f60c3417b80711d4a17e47b186e301d6002429582bd001a04dc1d880230d36356481d804700ba003c085805704960cb414d8061069d008e03885f9009e00a402e800f00ae3d64196823d0bfe0d3c73989ea802f024c0008035001200c429582bd00e23d3c2a880e30a9614ec01b80170dea1a6c34b85f9008202847a6839100ee156c763807502d603ac011805d001e042c02b832d05363d1c1a7824b00c303c40e04055801a04da022c04515ea19fc645404598fa01547134017802e011434d804080bb143455e85e313d9013e0278c8b18e6018464a404f809e383c02a8e12809f2a9c0368e4a808f1b8c0238c7d19162b2c6394047808e383c06d8dfe808f01b45478e26806b024c02380010a72003409b8963004e0dd423480d501a603340b8812d19f604a408082f705f600bc03e850f080215b401a823c808f024c0008071008e034c067855102e204b42958031006e0a5403a807301421a5402785cd0269013e06780d30ad60a22023c0930002003409b80470192035402481f30332013607a87f0808f024c01d800d000204dc0b8812d002e038409c84ad00e6035c23480470dde00c40828cfb05ee0bec11e88111d3a3a7c344841c808f00040498171002e003409b812d01c212b406b846900e204b4169827f02e2038409c8073045100ee00086f51d26154201ac23500ba107c0cf8610805b15741c284028057061c007c00d00e2003c001401b80a615aa00ac09f002a3b5c4ad4015802a267400d89c5066200544ce8093013e02c40188d6d130203ac2f18f6f0f023acc3b3815480373eb404940158126027c23385510df2027a006cd3d0001001e22984288003001c006801b000201bc0c380470135003600680070112013423f806f00e2044c027812f103e1fdc051400d800e02240554007811201c4003810900f600b404680dd0029001e044806f000e03a4001809d0029001e038808900de044c026852106321af440f87530002006c126800d002a00ec1a383231e460b5c0ce8006801b01c4044806f02260034026401b811201bc0388113012a0244026802b0006029429083190d7a207c3fb801b022204bc05d81ba803701bc026809100e2022408985f90056000c290809506321af440b8e7901b2029423f809901260464033801b1f6600d2033c0b3026634ca015c09100e202240378095009a000401580e90196019c1628099811201bc03885f90226013423f800105c604bc1c481211b9d00ae188847f00de00ac08882c501be2ae40ab80990176048410b409581220224026847f00de01c403d802d012a0b14015409180e201bc0448091002a029c08480dd0119029e00a804d00e201bc04481130122003629083190019024600a8091013a03a2006c00d0d79028e2b581ba81130064000404d800201bc038804d0112019c13c80b881130134051800100de01c40448279017e030416287d30055022602680891af60002026c00101de005400080710099028e00080710146090c00a80a7009b35ec03780b9009a02dc18c906d1f52031a053c6f10849028e0008d7b008e02260618187017d021e282811e80fb12b40f9400982ce14ac0be82f90fe2034405180e3001101ae6f38dd11596375a01fc4e7007d01661dd803e80ab0f5401f404388ce010a028c21f00dd004e0098050803701ac00d402b81e60cc474a804e8037) (ReplayFast.packedGroup 4 0xc7ca85e315ae028c0588008800300140c38001007614ac7cd8011001e003456f800f001a0044575860500e227e4001801b0632045a008c0010a5600140c380010a72152c0698cfb061a05ec4048469006603542268071002202b42fc8013000a003400d8003002e171c022804f02be04f424e855b005a007476d40178c5607143fa868f1cfa01a468f83dc8027000429c896280231034000400f8022000400780cf1011003e038801100a2004c2fc8005023612bc0068001002e11a400c818702b6003c61c813b01ca2ad400f807502623cf4073802100821f2414384a7041d00861ed83de803f04ec099824d156a039402885f907da02842c687ef072204dc32d8347050e3cf403982b30d1e40bc6f940198002005c0088013000a046c257880900e201442fc80050032007c0158d32803f04ec55a80751e7a050a00cc00108d20fb4050858d009635ec1c8401780260044002811b095e04ec000803f0032007c050801702662ad41268021034a15440a186950d1e3cf48408124804300444048000803f004400080d3101100660288082802f34a46968059186d004e00c801180aa001401d8187023612bc00b801b0026002c002813b00e217e408a80111c5a02c40f280531db2032417b82fb021e334c11e4013800212bc002801f0026)) (q (ReplayFast.packedGroup 1 0x4400680010006002c5754003801e01c4008800d13f23ddc41687f700062b5c2f2800680073eb4007800d002201c44fc8f77105a1fdc4148e7d0002) (ReplayFast.packedGroup 0 0x15001e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26415 : (runProg 6 (evenMask 217) (s26415,get4 s26415 0) p26415).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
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
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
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
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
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
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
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
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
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
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6131 := (m.poolC false [6, 33] [60] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6255 := (m.poolC false [10, 33] [60] 0 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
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
  have Z6495 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6635 := (m.poolC false [43, 53] [60] 0 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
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
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h15 h16 h20 h39 h56 h64 h72 h78 h79 h80 h84 h88 h103 h108 h120 h124
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u14 := (R u78 Z671 78)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u45 (R u39 (R u15 Z2397 15) 39) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s26415 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3847,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1117 u24 24),Z5464,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u109 Z1917 109),(R (R Z6652 u64 64) u108 108),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u56 (R u39 Z2790 39) 56),(R Z7740 u64 64),(R u56 (R u39 Z2790 39) 56),(R u56 (R u39 Z2790 39) 56)⟩⟩,⟨⟨(R u72 Z174 72),Z4351,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1354,Z5606,Z1354,Z1354⟩,⟨Z2138,(R Z6856 u108 108),Z2138,Z2138⟩,(R u124 Z3034 124)⟩,⟨⟨(R u78 Z496 78),Z4599,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R u93 Z1490 93),Z5772,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2313 109),Z7284,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3323⟩,⟨⟨(R u78 (R Z722 u77 77) 78),Z4990,(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,⟨Z1752,Z6272,Z1752,Z1752⟩,⟨(R u49 Z2528 49),(R Z7545 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3878,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1169 u24 24),Z5498,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1951,Z6717,Z1951,Z1951⟩,⟨(R u56 Z2852 56),Z7770,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R Z270 u8 8),Z4428,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1390,Z5645,Z1390,Z1390⟩,⟨Z2182,(R Z6880 u64 64),Z2182,Z2182⟩,(R u124 (R Z3101 u108 108) 124)⟩,⟨⟨Z536,Z4667,Z536,Z536⟩,⟨(R u93 Z1531 93),Z5841,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2335 45),Z7347,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3376⟩,⟨⟨Z883,Z5014,Z883,Z883⟩,⟨Z1811,Z6420,Z1811,Z1811⟩,⟨(R u49 Z2576 49),Z7580,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4075,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u88 (R u72 Z1230 72) 88),Z5533,(R u88 (R u72 Z1230 72) 88),(R u88 (R u72 Z1230 72) 88)⟩,⟨(R u39 Z1996 39),Z6797,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨Z2965,Z7808,Z2965,Z2965⟩⟩,⟨⟨(R u72 Z332 72),Z4495,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u20 Z1415 20),Z5691,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R Z2211 u47 47),(R Z7017 u108 108),(R Z2211 u47 47),(R Z2211 u47 47)⟩,Z3199⟩,⟨⟨Z569,Z4708,Z569,Z569⟩,⟨(R u93 Z1580 93),Z6000,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u16 Z2453 16),Z7492,(R u16 Z2453 16),(R u16 Z2453 16)⟩,Z3495⟩,⟨⟨(R Z983 u84 84),Z5049,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1828,Z6524,Z1828,Z1828⟩,⟨(R u113 Z2615 113),Z7625,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4114,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1321,Z5570,Z1321,Z1321⟩,⟨(R u56 Z2047 56),Z6831,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z2999,Z7844,Z2999,Z2999⟩⟩,⟨⟨(R u65 Z434 65),Z4536,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u124 Z1452 124),Z5733,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨Z2246,Z7093,Z2246,Z2246⟩,Z3259⟩,⟨⟨Z593,Z4968,Z593,Z593⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6144 u108 108),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2509 113),(R Z7524 u108 108),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3542⟩,⟨⟨Z1042,Z5436,Z1042,Z1042⟩,⟨Z1851,Z6592,Z1851,Z1851⟩,⟨(R u56 Z2748 56),(R Z7711 u64 64),(R u56 Z2748 56),(R u56 Z2748 56)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3854,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u88 Z1122 88),Z5471,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1931,Z6668,Z1931,Z1931⟩,⟨(R u56 (R u39 Z2797 39) 56),Z7745,(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩⟩,⟨⟨Z182,Z4364,Z182,Z182⟩,⟨Z1358,Z5611,Z1358,Z1358⟩,⟨Z2150,(R Z6863 u108 108),Z2150,Z2150⟩,Z3051⟩,⟨⟨Z500,Z4604,Z500,Z500⟩,⟨(R u93 Z1497 93),Z5778,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2318 109),Z7311,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3328⟩,⟨⟨(R u16 (R u15 Z784 15) 16),Z4996,(R u16 (R u15 Z784 15) 16),(R u16 (R u15 Z784 15) 16)⟩,⟨Z1759,Z6360,Z1759,Z1759⟩,⟨(R u113 Z2549 113),(R Z7550 u108 108),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3882,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1173 u24 24),Z5510,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1969,Z6750,Z1969,Z1969⟩,⟨(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R Z7781 u64 64) u108 108),(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R u56 (R Z2865 u24 24) 56) u64 64)⟩⟩,⟨⟨(R u78 Z282 78),Z4443,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1395,Z5654,Z1395,Z1395⟩,⟨(R Z2186 u108 108),Z6950,(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z547,Z4672,Z547,Z547⟩,⟨(R u93 Z1535 93),Z5852,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2358 109),(R Z7363 u108 108),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3420⟩,⟨⟨(R Z930 u84 84),Z5020,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1815,Z6436,Z1815,Z1815⟩,⟨(R u49 Z2587 49),(R Z7587 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3679⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4082,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1254,Z5540,Z1254,Z1254⟩,⟨(R (R u39 Z2002 39) u47 47),Z6801,(R (R u39 Z2002 39) u47 47),(R (R u39 Z2002 39) u47 47)⟩,⟨(R u124 Z2973 124),(R Z7816 u64 64),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R u88 (R u72 Z385 72) 88),Z4515,(R u88 (R u72 Z385 72) 88),(R u88 (R u72 Z385 72) 88)⟩,⟨(R u20 Z1421 20),Z5708,(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨Z2229,Z7054,Z2229,Z2229⟩,Z3208⟩,⟨⟨Z574,Z4952,Z574,Z574⟩,⟨(R u93 Z1592 93),Z6012,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R Z2482 u108 108),Z7496,(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3512⟩,⟨⟨Z988,Z5419,Z988,Z988⟩,⟨Z1832,Z6536,Z1832,Z1832⟩,⟨(R u56 (R u20 Z2647 20) 56),Z7688,(R u56 (R u20 Z2647 20) 56),(R u56 (R u20 Z2647 20) 56)⟩,Z3726⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4318,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1328,Z5576,Z1328,Z1328⟩,⟨(R u72 Z2074 72),(R Z6838 u64 64),(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨(R Z3020 u60 60),(R Z7848 u64 64),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R Z455 u77 77),Z4550,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u29 Z1469 29),Z5741,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2253,Z7163,Z2253,Z2253⟩,(R u124 Z3291 124)⟩,⟨⟨(R Z612 u80 80),Z4973,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6168 u64 64),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2513 113),(R Z7532 u108 108),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3566⟩,⟨⟨(R u29 Z1057 29),Z5443,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1860,Z6612,Z1860,Z1860⟩,⟨Z2768,(R (R Z7717 u64 64) u108 108),Z2768,Z2768⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3861,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u88 Z1133 88),Z5476,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1940,Z6684,Z1940,Z1940⟩,⟨(R (R Z2834 u103 103) u120 120),(R (R Z7753 u64 64) u108 108),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨(R u1 Z195 1),Z4379,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1369,Z5618,Z1369,Z1369⟩,⟨Z2157,(R Z6867 u108 108),Z2157,Z2157⟩,(R u124 Z3085 124)⟩,⟨⟨(R u78 Z504 78),Z4618,(R u78 Z504 78),(R u78 Z504 78)⟩,⟨(R u29 Z1502 29),Z5797,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2323 109),Z7316,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3339⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5002,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1763,(R Z6376 u108 108),Z1763,Z1763⟩,⟨(R u113 Z2553 113),(R Z7556 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3639⟩⟩,⟨⟨⟨Z35,Z3886,Z35,Z35⟩,⟨(R u88 Z1180 88),Z5516,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1974,Z6758,Z1974,Z1974⟩,⟨(R u49 Z2907 49),(R Z7795 u64 64),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u78 (R u72 Z288 72) 78),Z4462,(R u78 (R u72 Z288 72) 78),(R u78 (R u72 Z288 72) 78)⟩,⟨Z1407,Z5663,Z1407,Z1407⟩,⟨Z2191,(R Z6958 u64 64),Z2191,Z2191⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R Z560 u79 79),Z4688,(R Z560 u79 79),(R Z560 u79 79)⟩,⟨(R u29 (R u15 Z1556 15) 29),Z5956,(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z7377 u108 108),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,Z3460⟩,⟨⟨Z934,Z5027,Z934,Z934⟩,⟨Z1820,Z6495,Z1820,Z1820⟩,⟨(R u49 Z2591 49),Z7606,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4087,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1287 93),Z5549,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u39 Z2032 39),Z6809,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u124 Z2983 124),(R Z7825 u108 108),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R u72 Z392 72),Z4520,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R u20 Z1430 20),Z5715,(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨Z2235,Z7084,Z2235,Z2235⟩,(R (R Z3234 u47 47) u64 64)⟩,⟨⟨(R u16 Z578 16),Z4957,(R u16 Z578 16),(R u16 Z578 16)⟩,⟨(R u88 Z1641 88),(R Z6028 u64 64),(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R (R Z2486 u80 80) u108 108),Z7514,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,Z3530⟩,⟨⟨(R u20 Z997 20),Z5424,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1836,Z6552,Z1836,Z1836⟩,⟨(R u49 Z2682 49),Z7694,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4327,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1333,Z5591,Z1333,Z1333⟩,⟨(R u45 Z2095 45),Z6842,(R u45 Z2095 45),(R u45 Z2095 45)⟩,(R Z3024 u60 60)⟩,⟨⟨(R Z481 u14 14),Z4567,(R Z481 u14 14),(R Z481 u14 14)⟩,⟨(R u29 Z1477 29),Z5752,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R Z2263 u60 60),(R Z7169 u64 64),(R Z2263 u60 60),(R Z2263 u60 60)⟩,(R u124 Z3297 124)⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4979,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨Z1729,(R Z6208 u108 108),Z1729,Z1729⟩,⟨(R u113 Z2517 113),Z7537,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3575⟩,⟨⟨(R u93 Z1077 93),Z5452,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1869 u108 108),(R Z6628 u64 64),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2780,Z7725,Z2780,Z2780⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3874,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1140,Z5492,Z1140,Z1140⟩,⟨Z1947,(R Z6700 u64 64),Z1947,Z1947⟩,⟨(R (R Z2838 u103 103) u120 120),Z7761,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨Z247,Z4415,Z247,Z247⟩,⟨Z1382,Z5632,Z1382,Z1382⟩,⟨Z2161,Z6874,Z2161,Z2161⟩,(R u124 Z3093 124)⟩,⟨⟨(R u15 Z518 15),Z4652,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u29 Z1509 29),Z5809,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2330 45),Z7327,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3355⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5007,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u39 Z1782 39),(R Z6400 u64 64),(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R u113 Z2557 113),(R Z7560 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4063,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1187,Z5522,Z1187,Z1187⟩,⟨(R u39 Z1983 39),Z6774,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u113 Z2934 113),(R Z7800 u108 108),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z300,Z4471,Z300,Z300⟩,⟨Z1411,Z5671,Z1411,Z1411⟩,⟨Z2198,(R Z6991 u64 64),Z2198,Z2198⟩,(R Z3180 u64 64)⟩,⟨⟨(R Z564 u79 79),Z4703,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u29 Z1566 29),Z5980,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2409 109),Z7390,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3467⟩,⟨⟨(R u20 Z943 20),Z5041,(R u20 Z943 20),(R u20 Z943 20)⟩,⟨Z1824,(R Z6508 u108 108),Z1824,Z1824⟩,⟨(R u113 Z2605 113),Z7618,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4101,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1307,Z5557,Z1307,Z1307⟩,⟨(R u56 (R u39 Z2038 39) 56),Z6813,(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,⟨(R u124 Z2987 124),Z7833,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z406,Z4532,Z406,Z406⟩,⟨Z1445,Z5720,Z1445,Z1445⟩,⟨(R Z2239 u108 108),(R Z7088 u108 108),(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3244⟩,⟨⟨(R u16 Z582 16),Z4964,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R Z1655 u80 80),(R Z6100 u64 64),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2505 49),Z7518,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3536⟩,⟨⟨(R u20 Z1004 20),Z5430,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1845,(R Z6576 u108 108),Z1845,Z1845⟩,⟨(R u113 Z2719 113),(R Z7704 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3739⟩⟩,⟨⟨⟨Z141,Z4336,Z141,Z141⟩,⟨Z1347,Z5599,Z1347,Z1347⟩,⟨(R u109 Z2116 109),(R Z6849 u108 108),(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u124 Z3030 124)⟩,⟨⟨Z489,Z4572,Z489,Z489⟩,⟨(R u93 Z1485 93),Z5759,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2298 45),Z7210,(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R u124 Z3309 124)⟩,⟨⟨(R (R u78 (R Z718 u77 77) 78) u80 80),Z4984,(R (R u78 (R Z718 u77 77) 78) u80 80),(R (R u78 (R Z718 u77 77) 78) u80 80)⟩,⟨Z1736,Z6224,Z1736,Z1736⟩,⟨Z2522,Z7541,Z2522,Z2522⟩,Z3594⟩,⟨⟨Z1091,Z5458,Z1091,Z1091⟩,⟨(R u45 Z1879 45),(R Z6640 u108 108),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R Z2784 u120 120),Z7733,(R Z2784 u120 120),(R Z2784 u120 120)⟩,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3848,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1118 u24 24),Z5466,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R Z1920 u103 103),Z6656,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u56 (R u39 Z2793 39) 56),(R Z7741 u108 108),(R u56 (R u39 Z2793 39) 56),(R u56 (R u39 Z2793 39) 56)⟩⟩,⟨⟨Z176,Z4352,Z176,Z176⟩,⟨Z1355,Z5607,Z1355,Z1355⟩,⟨Z2139,Z6857,Z2139,Z2139⟩,(R u124 Z3035 124)⟩,⟨⟨(R u78 Z497 78),Z4600,(R u78 Z497 78),(R u78 Z497 78)⟩,⟨(R u93 Z1492 93),Z5773,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2314 109),Z7285,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3324⟩,⟨⟨(R u16 (R u15 Z729 15) 16),Z4991,(R u16 (R u15 Z729 15) 16),(R u16 (R u15 Z729 15) 16)⟩,⟨Z1753,Z6276,Z1753,Z1753⟩,⟨(R u49 Z2530 49),(R Z7546 u108 108),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3879,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1170 u24 24),Z5501,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1962,(R Z6724 u108 108),Z1962,Z1962⟩,⟨(R (R u56 Z2861 56) u64 64),Z7771,(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨(R u78 (R u72 Z275 72) 78),Z4430,(R u78 (R u72 Z275 72) 78),(R u78 (R u72 Z275 72) 78)⟩,⟨Z1391,Z5646,Z1391,Z1391⟩,⟨(R Z2183 u108 108),(R Z6882 u64 64),(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R u124 (R Z3102 u108 108) 124)⟩,⟨⟨Z541,Z4668,Z541,Z541⟩,⟨(R u93 (R u78 Z1532 78) 93),Z5842,(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u45 Z2337 45),Z7348,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3403⟩,⟨⟨(R u20 Z894 20),Z5015,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R Z1812 u103 103),(R Z6424 u108 108),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2578 49),(R Z7581 u108 108),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3674⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4078,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u88 (R u72 Z1235 72) 88),Z5535,(R u88 (R u72 Z1235 72) 88),(R u88 (R u72 Z1235 72) 88)⟩,⟨(R (R u39 Z1998 39) u47 47),Z6798,(R (R u39 Z1998 39) u47 47),(R (R u39 Z1998 39) u47 47)⟩,⟨(R Z2969 u60 60),Z7809,(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4496,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨Z1416,Z5693,Z1416,Z1416⟩,⟨(R Z2212 u47 47),Z7029,(R Z2212 u47 47),(R Z2212 u47 47)⟩,Z3205⟩,⟨⟨(R u16 Z570 16),Z4730,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u93 Z1581 93),(R Z6003 u108 108),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R Z2456 u47 47) u64 64),Z7493,(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩,Z3496⟩,⟨⟨(R Z984 u84 84),Z5050,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1829,Z6528,Z1829,Z1829⟩,⟨(R u113 Z2616 113),(R Z7626 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3721⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4115,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1322,Z5571,Z1322,Z1322⟩,⟨Z2067,(R Z6832 u108 108),Z2067,Z2067⟩,⟨Z3015,(R Z7845 u64 64),Z3015,Z3015⟩⟩,⟨⟨(R u65 Z440 65),Z4546,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u124 Z1455 124),Z5736,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨Z2247,(R Z7094 u64 64),Z2247,Z2247⟩,Z3260⟩,⟨⟨Z594,Z4969,Z594,Z594⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6148,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2510 113),Z7527,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3543⟩,⟨⟨(R u29 Z1044 29),Z5438,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1854,(R Z6600 u64 64),Z1854,Z1854⟩,⟨(R u56 Z2749 56),(R Z7713 u108 108),(R u56 Z2749 56),(R u56 Z2749 56)⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3855,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u88 Z1125 88),Z5472,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1934,(R Z6672 u64 64),Z1934,Z1934⟩,⟨(R u39 Z2807 39),(R Z7747 u64 64),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R u72 Z185 72),Z4367,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1359,Z5612,Z1359,Z1359⟩,⟨Z2151,(R Z6864 u108 108),Z2151,Z2151⟩,(R u124 Z3080 124)⟩,⟨⟨Z501,Z4614,Z501,Z501⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5781,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u109 Z2319 109),Z7312,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3331⟩,⟨⟨(R u16 (R u15 Z787 15) 16),Z4997,(R u16 (R u15 Z787 15) 16),(R u16 (R u15 Z787 15) 16)⟩,⟨Z1760,Z6364,Z1760,Z1760⟩,⟨(R u113 Z2550 113),(R (R Z7551 u64 64) u108 108),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3883,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u88 Z1175 88),Z5511,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1971,Z6751,Z1971,Z1971⟩,⟨(R (R u56 (R Z2866 u24 24) 56) u64 64),Z7787,(R (R u56 (R Z2866 u24 24) 56) u64 64),(R (R u56 (R Z2866 u24 24) 56) u64 64)⟩⟩,⟨⟨(R u78 (R u72 Z284 72) 78),Z4450,(R u78 (R u72 Z284 72) 78),(R u78 (R u72 Z284 72) 78)⟩,⟨Z1396,Z5656,Z1396,Z1396⟩,⟨Z2187,Z6951,Z2187,Z2187⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z548,Z4675,Z548,Z548⟩,⟨(R u93 (R u78 Z1536 78) 93),Z5855,(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z7369 u64 64),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,Z3422⟩,⟨⟨(R Z931 u84 84),Z5022,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R Z1817 u103 103),Z6440,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2588 49),Z7589,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4083,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u29 Z1255 29),Z5541,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R u39 Z2003 39) u47 47),(R Z6805 u64 64),(R (R u39 Z2003 39) u47 47),(R (R u39 Z2003 39) u47 47)⟩,⟨(R u124 Z2975 124),(R Z7818 u108 108),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u72 Z386 72),Z4516,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R u20 Z1424 20),Z5710,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨Z2230,Z7057,Z2230,Z2230⟩,Z3209⟩,⟨⟨Z575,Z4953,Z575,Z575⟩,⟨(R u93 Z1594 93),Z6016,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R (R Z2483 u80 80) u108 108),Z7497,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,Z3521⟩,⟨⟨(R u20 Z991 20),Z5420,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1833,Z6540,Z1833,Z1833⟩,⟨(R u124 Z2662 124),Z7689,(R u124 Z2662 124),(R u124 Z2662 124)⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4323,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1329,Z5579,Z1329,Z1329⟩,⟨(R (R Z2077 u103 103) u120 120),Z6839,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R Z3021 u60 60),(R Z7850 u64 64),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨Z459,Z4551,Z459,Z459⟩,⟨(R u29 Z1470 29),Z5742,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2255,Z7165,Z2255,Z2255⟩,Z3293⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4974,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6180,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2514 113),Z7533,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3569⟩,⟨⟨Z1065,Z5444,Z1065,Z1065⟩,⟨(R Z1865 u108 108),Z6616,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2769,Z7718,Z2769,Z2769⟩,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3866,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u88 Z1134 88),Z5479,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1943,(R Z6688 u64 64),Z1943,Z1943⟩,⟨(R Z2835 u120 120),Z7754,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u65 Z226 65),Z4402,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1370,Z5620,Z1370,Z1370⟩,⟨Z2158,(R (R Z6868 u64 64) u108 108),Z2158,Z2158⟩,(R u124 Z3087 124)⟩,⟨⟨Z505,Z4619,Z505,Z505⟩,⟨(R u29 Z1504 29),Z5800,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2325 109),Z7318,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3341⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5003,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1765,Z6380,Z1765,Z1765⟩,⟨(R u113 Z2554 113),Z7557,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3950,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u88 Z1181 88),Z5519,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1975,Z6759,Z1975,Z1975⟩,⟨(R u113 Z2921 113),(R Z7797 u108 108),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u72 Z289 72),Z4463,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1408,Z5666,Z1408,Z1408⟩,⟨Z2192,Z6963,Z2192,Z2192⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R Z561 u79 79),Z4691,(R Z561 u79 79),(R Z561 u79 79)⟩,⟨(R u29 Z1557 29),Z5964,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2363 109),(R Z7378 u108 108),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3462⟩,⟨⟨Z936,Z5028,Z936,Z936⟩,⟨Z1821,Z6496,Z1821,Z1821⟩,⟨(R u113 Z2602 113),(R Z7611 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3688⟩⟩,⟨⟨⟨Z88,Z4094,Z88,Z88⟩,⟨(R u93 Z1292 93),Z5550,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u56 (R u39 Z2033 39) 56),Z6810,(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,⟨(R u124 Z2984 124),(R (R Z7826 u64 64) u108 108),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R u88 (R u72 Z395 72) 88),Z4527,(R u88 (R u72 Z395 72) 88),(R u88 (R u72 Z395 72) 88)⟩,⟨Z1440,Z5716,Z1440,Z1440⟩,⟨(R Z2236 u108 108),Z7085,(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R (R Z3235 u47 47) u64 64)⟩,⟨⟨Z579,Z4959,Z579,Z579⟩,⟨(R u88 Z1643 88),Z6072,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R (R Z2487 u80 80) u108 108),(R Z7515 u108 108),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,Z3531⟩,⟨⟨(R u20 Z998 20),Z5425,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1837,Z6556,Z1837,Z1837⟩,⟨(R u49 Z2687 49),(R Z7696 u64 64),(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4328,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1335,Z5593,Z1335,Z1335⟩,⟨(R u45 Z2096 45),Z6843,(R u45 Z2096 45),(R u45 Z2096 45)⟩,(R u124 Z3026 124)⟩,⟨⟨Z483,Z4568,Z483,Z483⟩,⟨(R u29 Z1481 29),Z5754,(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R Z2266 u60 60),(R Z7181 u108 108),(R Z2266 u60 60),(R Z2266 u60 60)⟩,Z3300⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4980,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨Z1730,Z6212,Z1730,Z1730⟩,⟨(R u113 Z2518 113),(R Z7538 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3589⟩,⟨⟨(R u93 Z1082 93),Z5454,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1870 u108 108),(R Z6632 u108 108),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R Z2781 u120 120),(R Z7726 u64 64),(R Z2781 u120 120),(R Z2781 u120 120)⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3875,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1146,Z5493,Z1146,Z1146⟩,⟨Z1948,Z6704,Z1948,Z1948⟩,⟨(R u56 Z2841 56),(R Z7762 u64 64),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z257,Z4419,Z257,Z257⟩,⟨Z1383,Z5633,Z1383,Z1383⟩,⟨Z2162,Z6875,Z2162,Z2162⟩,(R u124 Z3096 124)⟩,⟨⟨(R u15 Z519 15),Z4654,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u93 Z1527 93),Z5810,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2331 45),Z7328,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3359⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5010,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u39 Z1783 39),Z6408,(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u113 Z2558 113),Z7562,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4066,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1193,Z5527,Z1193,Z1193⟩,⟨(R u39 Z1984 39),Z6793,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨Z2942,(R (R Z7802 u64 64) u108 108),Z2942,Z2942⟩⟩,⟨⟨(R u39 (R u15 Z318 15) 39),Z4472,(R u39 (R u15 Z318 15) 39),(R u39 (R u15 Z318 15) 39)⟩,⟨Z1412,Z5675,Z1412,Z1412⟩,⟨Z2199,(R Z6994 u108 108),Z2199,Z2199⟩,(R Z3181 u64 64)⟩,⟨⟨Z565,Z4704,Z565,Z565⟩,⟨(R u29 (R u15 Z1567 15) 29),Z5988,(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u109 Z2411 109),(R Z7391 u64 64),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3470⟩,⟨⟨Z962,Z5042,Z962,Z962⟩,⟨Z1825,Z6512,Z1825,Z1825⟩,⟨(R u113 Z2612 113),(R Z7622 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3712⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4102,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1309,Z5558,Z1309,Z1309⟩,⟨Z2041,(R Z6817 u64 64),Z2041,Z2041⟩,⟨(R u124 Z2988 124),Z7835,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u1 Z408 1),Z4533,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u124 Z1446 124),Z5723,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R Z2240 u108 108),Z7089,(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3246⟩,⟨⟨(R u16 Z583 16),Z4965,(R u16 Z583 16),(R u16 Z583 16)⟩,⟨Z1659,Z6131,Z1659,Z1659⟩,⟨(R u113 Z2506 113),(R Z7521 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3538⟩,⟨⟨(R u20 Z1005 20),Z5432,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1847,Z6580,Z1847,Z1847⟩,⟨(R u113 Z2720 113),(R Z7705 u108 108),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3756⟩⟩,⟨⟨⟨(R u20 Z161 20),Z4343,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1348,Z5601,Z1348,Z1348⟩,⟨(R u109 Z2121 109),Z6850,(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u124 Z3031 124)⟩,⟨⟨(R u78 Z491 78),Z4587,(R u78 Z491 78),(R u78 Z491 78)⟩,⟨(R u93 Z1486 93),Z5760,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2299 45),Z7211,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R Z3314 u120 120)⟩,⟨⟨(R (R u78 (R Z719 u77 77) 78) u80 80),Z4985,(R (R u78 (R Z719 u77 77) 78) u80 80),(R (R u78 (R Z719 u77 77) 78) u80 80)⟩,⟨Z1737,(R Z6232 u64 64),Z1737,Z1737⟩,⟨(R u49 Z2524 49),Z7542,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3596⟩,⟨⟨Z1095,Z5459,Z1095,Z1095⟩,⟨(R u45 Z1880 45),(R Z6644 u108 108),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2785,(R Z7734 u108 108),Z2785,Z2785⟩,Z3842⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3849,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1119 u24 24),Z5467,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1924,Z6660,Z1924,Z1924⟩,⟨(R u56 (R u39 Z2795 39) 56),Z7742,(R u56 (R u39 Z2795 39) 56),(R u56 (R u39 Z2795 39) 56)⟩⟩,⟨⟨(R u72 Z178 72),Z4362,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1356,Z5608,Z1356,Z1356⟩,⟨Z2144,Z6858,Z2144,Z2144⟩,Z3042⟩,⟨⟨(R u78 Z498 78),Z4602,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R u93 Z1493 93),Z5774,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2315 109),(R Z7286 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3325⟩,⟨⟨(R (R u15 (R Z750 u13 13) 15) u47 47),Z4992,(R (R u15 (R Z750 u13 13) 15) u47 47),(R (R u15 (R Z750 u13 13) 15) u47 47)⟩,⟨Z1755,(R Z6292 u64 64),Z1755,Z1755⟩,⟨(R u49 Z2531 49),(R Z7547 u108 108),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3880,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1171 u24 24),Z5502,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1963,(R Z6730 u64 64),Z1963,Z1963⟩,⟨(R (R u56 (R Z2862 u24 24) 56) u64 64),(R Z7776 u108 108),(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R u56 (R Z2862 u24 24) 56) u64 64)⟩⟩,⟨⟨(R u72 Z276 72),Z4435,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1393,Z5652,Z1393,Z1393⟩,⟨(R Z2184 u108 108),Z6887,(R Z2184 u108 108),(R Z2184 u108 108)⟩,(R u124 (R Z3103 u108 108) 124)⟩,⟨⟨Z542,Z4670,Z542,Z542⟩,⟨(R u93 Z1533 93),Z5845,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2356 109),Z7349,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3413⟩,⟨⟨Z908,Z5016,Z908,Z908⟩,⟨(R Z1813 u103 103),Z6428,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2579 49),Z7582,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4079,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u88 (R u72 Z1241 72) 88),Z5536,(R u88 (R u72 Z1241 72) 88),(R u88 (R u72 Z1241 72) 88)⟩,⟨(R (R u39 Z1999 39) u47 47),(R Z6799 u108 108),(R (R u39 Z1999 39) u47 47),(R (R u39 Z1999 39) u47 47)⟩,⟨(R Z2970 u60 60),Z7810,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u72 Z380 72),Z4507,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u20 Z1418 20),Z5700,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R Z2214 u47 47),(R Z7030 u64 64),(R Z2214 u47 47),(R Z2214 u47 47)⟩,Z3206⟩,⟨⟨(R u16 Z572 16),Z4731,(R u16 Z572 16),(R u16 Z572 16)⟩,⟨(R u93 Z1583 93),(R Z6004 u108 108),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2469,(R Z7494 u108 108),Z2469,Z2469⟩,Z3498⟩,⟨⟨(R Z985 u84 84),Z5056,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1830,(R Z6532 u64 64),Z1830,Z1830⟩,⟨(R u113 Z2617 113),(R Z7629 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4118,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1323,Z5572,Z1323,Z1323⟩,⟨(R u72 Z2069 72),Z6833,(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨Z3018,Z7846,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z441 65),Z4547,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u124 Z1458 124),Z5737,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨Z2249,(R Z7136 u64 64),Z2249,Z2249⟩,Z3261⟩,⟨⟨Z599,Z4970,Z599,Z599⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6152,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2511 113),(R Z7530 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3563⟩,⟨⟨(R u29 Z1050 29),Z5441,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1856,(R Z6604 u108 108),Z1856,Z1856⟩,⟨(R u56 Z2750 56),(R Z7714 u108 108),(R u56 Z2750 56),(R u56 Z2750 56)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3856,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1131,Z5474,Z1131,Z1131⟩,⟨Z1936,Z6676,Z1936,Z1936⟩,⟨Z2828,(R Z7748 u108 108),Z2828,Z2828⟩⟩,⟨⟨(R Z191 u84 84),Z4368,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1360,Z5615,Z1360,Z1360⟩,⟨Z2152,(R Z6865 u108 108),Z2152,Z2152⟩,(R u124 Z3082 124)⟩,⟨⟨(R u78 Z502 78),Z4615,(R u78 Z502 78),(R u78 Z502 78)⟩,⟨Z1500,Z5782,Z1500,Z1500⟩,⟨(R u109 Z2320 109),(R Z7313 u108 108),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3333⟩,⟨⟨(R u16 Z796 16),Z5000,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1761,Z6368,Z1761,Z1761⟩,⟨(R u113 Z2551 113),Z7552,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3884,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u88 Z1178 88),Z5512,(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z1972,Z6753,Z1972,Z1972⟩,⟨(R u49 Z2895 49),Z7789,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u72 Z285 72),Z4451,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1400,Z5658,Z1400,Z1400⟩,⟨(R Z2188 u108 108),Z6953,(R Z2188 u108 108),(R Z2188 u108 108)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z554,Z4676,Z554,Z554⟩,⟨(R u29 Z1554 29),Z5862,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2360 109),(R Z7370 u108 108),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3427⟩,⟨⟨(R Z932 u84 84),Z5023,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1818,Z6444,Z1818,Z1818⟩,⟨(R u49 Z2589 49),(R Z7596 u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3682⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4084,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1281 93),Z5542,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2030,Z6807,Z2030,Z2030⟩,⟨(R u124 Z2976 124),(R Z7823 u108 108),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u88 (R u72 Z389 72) 88),Z4518,(R u88 (R u72 Z389 72) 88),(R u88 (R u72 Z389 72) 88)⟩,⟨Z1425,Z5711,Z1425,Z1425⟩,⟨Z2232,Z7064,Z2232,Z2232⟩,Z3211⟩,⟨⟨(R u16 Z576 16),Z4955,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1606,Z6020,Z1606,Z1606⟩,⟨(R (R Z2484 u80 80) u108 108),(R Z7500 u64 64),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,Z3527⟩,⟨⟨(R u20 Z992 20),Z5421,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1834,(R Z6544 u108 108),Z1834,Z1834⟩,⟨(R u124 Z2668 124),(R Z7690 u108 108),(R u124 Z2668 124),(R u124 Z2668 124)⟩,Z3730⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4325,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1330,Z5580,Z1330,Z1330⟩,⟨Z2083,Z6840,Z2083,Z2083⟩,(R Z3022 u60 60)⟩,⟨⟨Z475,Z4552,Z475,Z475⟩,⟨(R u29 Z1473 29),Z5745,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2257,(R Z7166 u64 64),Z2257,Z2257⟩,Z3294⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4977,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨Z1712,Z6192,Z1712,Z1712⟩,⟨(R u113 Z2515 113),Z7535,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3572⟩,⟨⟨(R u93 Z1070 93),Z5445,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1866 u108 108),Z6620,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2777,(R Z7722 u64 64),Z2777,Z2777⟩,Z3769⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3868,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u88 Z1136 88),Z5480,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z1945,Z6692,Z1945,Z1945⟩,⟨(R (R Z2836 u103 103) u120 120),Z7759,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u65 Z227 65),Z4403,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1380,Z5623,Z1380,Z1380⟩,⟨Z2159,Z6869,Z2159,Z2159⟩,(R u124 Z3089 124)⟩,⟨⟨Z509,Z4620,Z509,Z509⟩,⟨(R u29 Z1505 29),Z5801,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 (R Z2328 u77 77) 109),(R Z7319 u64 64),(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,Z3351⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5005,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u39 Z1770 39),Z6384,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2555 113),Z7558,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3970,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u88 Z1183 88),Z5520,(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z1976,Z6768,Z1976,Z1976⟩,⟨(R u113 Z2928 113),(R Z7798 u108 108),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u78 Z291 78),Z4466,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1409,Z5667,Z1409,Z1409⟩,⟨Z2193,Z6984,Z2193,Z2193⟩,Z3158⟩,⟨⟨Z562,Z4692,Z562,Z562⟩,⟨(R u29 Z1564 29),Z5968,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z7379 u108 108),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,Z3464⟩,⟨⟨(R u20 Z941 20),Z5037,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1822,Z6500,Z1822,Z1822⟩,⟨(R u113 Z2603 113),(R Z7612 u108 108),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3707⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4095,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u93 Z1293 93),Z5552,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u39 Z2035 39),(R Z6811 u108 108),(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u124 Z2985 124),(R (R Z7829 u64 64) u108 108),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R u88 (R u72 Z398 72) 88),Z4528,(R u88 (R u72 Z398 72) 88),(R u88 (R u72 Z398 72) 88)⟩,⟨Z1442,Z5718,Z1442,Z1442⟩,⟨(R Z2237 u108 108),Z7086,(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R Z3237 u47 47)⟩,⟨⟨Z580,Z4960,Z580,Z580⟩,⟨(R u88 Z1647 88),Z6080,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u49 Z2492 49),Z7516,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3533⟩,⟨⟨(R u20 Z999 20),Z5426,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1838,(R Z6568 u64 64),Z1838,Z1838⟩,⟨(R u113 Z2708 113),(R Z7698 u108 108),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4334,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1343,Z5597,Z1343,Z1343⟩,⟨(R u109 Z2110 109),(R Z6847 u64 64),(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u124 Z3028 124)⟩,⟨⟨(R u78 Z486 78),Z4570,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5755,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R Z2267 u60 60),Z7206,(R Z2267 u60 60),(R Z2267 u60 60)⟩,(R u124 Z3302 124)⟩,⟨⟨(R u78 Z714 78),Z4981,(R u78 Z714 78),(R u78 Z714 78)⟩,⟨Z1734,Z6216,Z1734,Z1734⟩,⟨(R u113 Z2519 113),(R Z7539 u108 108),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3591⟩,⟨⟨(R u93 Z1083 93),Z5455,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1871,(R Z6635 u108 108),Z1871,Z1871⟩,⟨(R Z2782 u120 120),(R Z7729 u64 64),(R Z2782 u120 120),(R Z2782 u120 120)⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3876,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1148,Z5494,Z1148,Z1148⟩,⟨Z1949,(R Z6708 u64 64),Z1949,Z1949⟩,⟨(R u56 Z2843 56),(R Z7765 u64 64),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z266,Z4426,Z266,Z266⟩,⟨Z1388,Z5636,Z1388,Z1388⟩,⟨Z2171,Z6876,Z2171,Z2171⟩,(R u124 (R Z3099 u108 108) 124)⟩,⟨⟨Z522,Z4655,Z522,Z522⟩,⟨(R u93 (R u78 Z1529 78) 93),Z5816,(R u93 (R u78 Z1529 78) 93),(R u93 (R u78 Z1529 78) 93)⟩,⟨(R u45 Z2332 45),Z7344,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3373⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5011,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1789,Z6412,Z1789,Z1789⟩,⟨Z2574,(R Z7563 u64 64),Z2574,Z2574⟩,Z3653⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4070,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1200,Z5530,Z1200,Z1200⟩,⟨(R u39 Z1987 39),Z6795,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨Z2946,Z7803,Z2946,Z2946⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),Z4479,(R u39 (R u15 Z320 15) 39),(R u39 (R u15 Z320 15) 39)⟩,⟨Z1413,Z5678,Z1413,Z1413⟩,⟨Z2209,(R Z7009 u108 108),Z2209,Z2209⟩,(R Z3182 u64 64)⟩,⟨⟨(R u16 Z566 16),Z4706,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u29 Z1568 29),Z5992,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2420 109),(R Z7394 u64 64),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3488⟩,⟨⟨Z979,Z5045,Z979,Z979⟩,⟨Z1826,Z6516,Z1826,Z1826⟩,⟨(R u113 Z2613 113),Z7623,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4103,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1311,Z5566,Z1311,Z1311⟩,⟨(R u56 Z2042 56),Z6829,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z2990,(R Z7836 u64 64),Z2990,Z2990⟩⟩,⟨⟨(R u1 Z421 1),Z4534,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u124 Z1449 124),Z5724,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨Z2243,Z7091,Z2243,Z2243⟩,Z3255⟩,⟨⟨(R u16 Z584 16),Z4966,(R u16 Z584 16),(R u16 Z584 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6132,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2507 113),Z7522,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3539⟩,⟨⟨(R u20 Z1009 20),Z5433,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1848,Z6584,Z1848,Z1848⟩,⟨Z2734,Z7706,Z2734,Z2734⟩,Z3758⟩⟩,⟨⟨⟨(R Z163 u8 8),Z4349,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1349,Z5602,Z1349,Z1349⟩,⟨(R u109 Z2122 109),Z6851,(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u124 Z3032 124)⟩,⟨⟨(R u78 Z492 78),Z4595,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u93 Z1488 93),Z5768,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2306 45),(R Z7241 u108 108),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3317⟩,⟨⟨(R (R u78 (R Z720 u77 77) 78) u80 80),Z4986,(R (R u78 (R Z720 u77 77) 78) u80 80),(R (R u78 (R Z720 u77 77) 78) u80 80)⟩,⟨Z1749,Z6255,Z1749,Z1749⟩,⟨(R u49 Z2525 49),Z7543,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3613⟩,⟨⟨Z1101,Z5462,Z1101,Z1101⟩,⟨(R u109 Z1905 109),(R Z6648 u108 108),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2786 u120 120),Z7735,(R Z2786 u120 120),(R Z2786 u120 120)⟩,Z3843⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3852,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1121 u24 24),Z5468,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1930,Z6664,Z1930,Z1930⟩,⟨(R u56 Z2796 56),Z7743,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R u72 Z180 72),Z4363,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1357,Z5610,Z1357,Z1357⟩,⟨Z2145,(R Z6862 u64 64),Z2145,Z2145⟩,Z3044⟩,⟨⟨Z499,Z4603,Z499,Z499⟩,⟨(R u93 Z1495 93),Z5777,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2316 109),Z7309,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3326⟩,⟨⟨(R u16 (R u15 Z783 15) 16),Z4993,(R u16 (R u15 Z783 15) 16),(R u16 (R u15 Z783 15) 16)⟩,⟨Z1756,Z6352,Z1756,Z1756⟩,⟨(R u49 Z2532 49),(R Z7548 u108 108),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3881,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1172 u24 24),Z5508,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1966,Z6748,Z1966,Z1966⟩,⟨(R (R u56 (R Z2864 u24 24) 56) u64 64),(R Z7777 u108 108),(R (R u56 (R Z2864 u24 24) 56) u64 64),(R (R u56 (R Z2864 u24 24) 56) u64 64)⟩⟩,⟨⟨(R u78 Z281 78),Z4442,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1394,Z5653,Z1394,Z1394⟩,⟨(R Z2185 u108 108),Z6946,(R Z2185 u108 108),(R Z2185 u108 108)⟩,(R u124 (R Z3104 u108 108) 124)⟩,⟨⟨Z546,Z4671,Z546,Z546⟩,⟨(R u93 (R u78 Z1534 78) 93),Z5846,(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u109 Z2357 109),(R Z7361 u64 64),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3417⟩,⟨⟨Z927,Z5019,Z927,Z927⟩,⟨(R Z1814 u103 103),Z6432,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2586 49),Z7583,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4080,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R u88 (R Z1249 u84 84) 88) u120 120),Z5537,(R (R u88 (R Z1249 u84 84) 88) u120 120),(R (R u88 (R Z1249 u84 84) 88) u120 120)⟩,⟨(R (R u39 Z2001 39) u47 47),Z6800,(R (R u39 Z2001 39) u47 47),(R (R u39 Z2001 39) u47 47)⟩,⟨(R Z2972 u60 60),(R Z7811 u64 64),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R u88 (R u72 Z382 72) 88),Z4514,(R u88 (R u72 Z382 72) 88),(R u88 (R u72 Z382 72) 88)⟩,⟨Z1419,Z5701,Z1419,Z1419⟩,⟨(R Z2215 u47 47),Z7039,(R Z2215 u47 47),(R Z2215 u47 47)⟩,Z3207⟩,⟨⟨Z573,Z4732,Z573,Z573⟩,⟨(R u93 Z1590 93),Z6008,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2475,Z7495,Z2475,Z2475⟩,Z3505⟩,⟨⟨(R Z986 u84 84),Z5418,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1831,Z6535,Z1831,Z1831⟩,⟨Z2628,(R Z7631 u64 64),Z2628,Z2628⟩,Z3725⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4119,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1327,Z5575,Z1327,Z1327⟩,⟨(R u72 Z2071 72),Z6834,(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨Z3019,(R Z7847 u64 64),Z3019,Z3019⟩⟩,⟨⟨(R u65 Z447 65),Z4548,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1460 u84 84),Z5738,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨Z2251,Z7148,Z2251,Z2251⟩,Z3263⟩,⟨⟨Z605,Z4972,Z605,Z605⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6156,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2512 113),Z7531,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3564⟩,⟨⟨(R u29 Z1056 29),Z5442,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1857,Z6608,Z1857,Z1857⟩,⟨Z2754,(R Z7715 u108 108),Z2754,Z2754⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3857,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u88 Z1132 88),Z5475,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1937,Z6680,Z1937,Z1937⟩,⟨Z2831,(R Z7749 u108 108),Z2831,Z2831⟩⟩,⟨⟨Z194,Z4378,Z194,Z194⟩,⟨Z1368,Z5616,Z1368,Z1368⟩,⟨Z2156,(R Z6866 u108 108),Z2156,Z2156⟩,(R u124 Z3083 124)⟩,⟨⟨(R u78 Z503 78),Z4616,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u29 Z1501 29),Z5788,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2322 109),Z7315,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3335⟩,⟨⟨(R u16 (R (R Z803 u8 8) u14 14) 16),Z5001,(R u16 (R (R Z803 u8 8) u14 14) 16),(R u16 (R (R Z803 u8 8) u14 14) 16)⟩,⟨Z1762,Z6372,Z1762,Z1762⟩,⟨(R u113 Z2552 113),Z7553,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3885,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u88 Z1179 88),Z5514,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1973,(R Z6757 u108 108),Z1973,Z1973⟩,⟨(R u49 Z2901 49),(R Z7790 u64 64),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R u78 (R u72 Z287 72) 78),Z4452,(R u78 (R u72 Z287 72) 78),(R u78 (R u72 Z287 72) 78)⟩,⟨Z1406,Z5661,Z1406,Z1406⟩,⟨Z2189,Z6955,Z2189,Z2189⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R Z559 u79 79),Z4687,(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R u29 Z1555 29),Z5868,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2361 109),(R Z7376 u64 64),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3430⟩,⟨⟨(R Z933 u84 84),Z5024,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1819,(R Z6448 u64 64),Z1819,Z1819⟩,⟨(R u49 Z2590 49),(R Z7604 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3683⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4086,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1286 93),Z5546,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u39 Z2031 39),Z6808,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨Z2979,(R Z7824 u108 108),Z2979,Z2979⟩⟩,⟨⟨(R u88 (R u72 Z391 72) 88),Z4519,(R u88 (R u72 Z391 72) 88),(R u88 (R u72 Z391 72) 88)⟩,⟨(R u20 Z1427 20),Z5712,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨Z2233,Z7082,Z2233,Z2233⟩,(R (R Z3232 u47 47) u64 64)⟩,⟨⟨(R u16 Z577 16),Z4956,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R (R Z1628 u24 24) u64 64),Z6024,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R Z2485 u80 80),Z7513,(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3528⟩,⟨⟨(R u20 Z993 20),Z5422,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1835,Z6548,Z1835,Z1835⟩,⟨(R (R Z2677 u84 84) u120 120),Z7692,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩,Z3732⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4326,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1332,Z5586,Z1332,Z1332⟩,⟨(R u45 Z2084 45),(R Z6841 u108 108),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R Z3023 u60 60)⟩,⟨⟨(R Z480 u14 14),Z4566,(R Z480 u14 14),(R Z480 u14 14)⟩,⟨(R u29 Z1474 29),Z5746,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2260,Z7167,Z2260,Z2260⟩,(R u124 Z3296 124)⟩,⟨⟨(R Z615 u108 108),Z4978,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1723,Z6204,Z1723,Z1723⟩,⟨(R u113 Z2516 113),Z7536,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3574⟩,⟨⟨(R u93 Z1076 93),Z5449,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1868 u108 108),Z6624,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2778,Z7724,Z2778,Z2778⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3873,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1138,Z5489,Z1138,Z1138⟩,⟨Z1946,Z6696,Z1946,Z1946⟩,⟨(R (R Z2837 u103 103) u120 120),Z7760,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨(R Z244 u77 77),Z4404,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1381,Z5624,Z1381,Z1381⟩,⟨Z2160,(R Z6873 u64 64),Z2160,Z2160⟩,(R u124 Z3091 124)⟩,⟨⟨Z512,Z4651,Z512,Z512⟩,⟨(R u29 Z1507 29),Z5805,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2329,Z7321,Z2329,Z2329⟩,Z3352⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5006,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u39 Z1771 39),Z6392,(R u39 Z1771 39),(R u39 Z1771 39)⟩,⟨(R u113 Z2556 113),Z7559,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4062,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u88 Z1184 88),Z5521,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R u39 Z1981 39),(R Z6772 u108 108),(R u39 Z1981 39),(R u39 Z1981 39)⟩,⟨(R u113 Z2933 113),(R Z7799 u108 108),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u78 Z293 78),Z4467,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1410,Z5670,Z1410,Z1410⟩,⟨Z2197,Z6987,Z2197,Z2197⟩,(R Z3179 u64 64)⟩,⟨⟨(R Z563 u79 79),Z4702,(R Z563 u79 79),(R Z563 u79 79)⟩,⟨(R u29 (R u15 Z1565 15) 29),Z5976,(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u109 (R u78 Z2365 78) 109),Z7383,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,Z3465⟩,⟨⟨(R u20 Z942 20),Z5040,(R u20 Z942 20),(R u20 Z942 20)⟩,⟨Z1823,Z6504,Z1823,Z1823⟩,⟨(R u113 Z2604 113),(R (R Z7617 u64 64) u108 108),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4099,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1304,Z5554,Z1304,Z1304⟩,⟨(R u56 (R u39 Z2036 39) 56),Z6812,(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,⟨(R u124 Z2986 124),(R (R Z7831 u64 64) u108 108),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z4531,(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨(R u124 Z1443 124),Z5719,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R Z2238 u108 108),Z7087,(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3242⟩,⟨⟨Z581,Z4961,Z581,Z581⟩,⟨(R u88 Z1650 88),Z6088,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2496 49),Z7517,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3534⟩,⟨⟨(R u20 Z1003 20),Z5429,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1840,Z6572,Z1840,Z1840⟩,⟨(R u113 Z2714 113),Z7702,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4335,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1344,Z5598,Z1344,Z1344⟩,⟨(R u109 Z2115 109),Z6848,(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R u124 Z3029 124)⟩,⟨⟨Z488,Z4571,Z488,Z488⟩,⟨(R u93 Z1484 93),Z5756,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2268 u60 60),Z7207,(R Z2268 u60 60),(R Z2268 u60 60)⟩,(R u124 Z3303 124)⟩,⟨⟨(R u78 Z715 78),Z4982,(R u78 Z715 78),(R u78 Z715 78)⟩,⟨Z1735,Z6220,Z1735,Z1735⟩,⟨(R u113 Z2521 113),Z7540,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3593⟩,⟨⟨(R u93 Z1088 93),Z5457,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u45 (R u39 Z1873 39) 45),(R Z6636 u108 108),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R Z2783 u120 120),(R Z7731 u64 64),(R Z2783 u120 120),(R Z2783 u120 120)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3877,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1167,Z5497,Z1167,Z1167⟩,⟨Z1950,(R Z6712 u64 64),Z1950,Z1950⟩,⟨(R u56 Z2846 56),(R Z7769 u108 108),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),Z4427,(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨Z1389,Z5637,Z1389,Z1389⟩,⟨Z2180,(R Z6877 u64 64),Z2180,Z2180⟩,(R u124 Z3100 124)⟩,⟨⟨(R u15 Z531 15),Z4656,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u93 Z1530 93),Z5838,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2334 45),Z7345,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3375⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5012,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1800,Z6416,Z1800,Z1800⟩,⟨Z2575,(R Z7565 u64 64),Z2575,Z2575⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4071,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u88 Z1229 88),Z5532,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R u39 Z1990 39),Z6796,(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨Z2952,Z7804,Z2952,Z2952⟩⟩,⟨⟨(R u72 Z329 72),Z4487,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1414,Z5688,Z1414,Z1414⟩,⟨(R Z2210 u47 47),(R Z7015 u64 64),(R Z2210 u47 47),(R Z2210 u47 47)⟩,Z3183⟩,⟨⟨Z567,Z4707,Z567,Z567⟩,⟨(R u29 (R u15 Z1569 15) 29),Z5996,(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨Z2435,Z7490,Z2435,Z2435⟩,Z3493⟩,⟨⟨Z980,Z5046,Z980,Z980⟩,⟨Z1827,Z6520,Z1827,Z1827⟩,⟨(R u113 Z2614 113),Z7624,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3718⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4104,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1316,Z5567,Z1316,Z1316⟩,⟨(R u56 Z2044 56),Z6830,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z2997,Z7843,Z2997,Z2997⟩⟩,⟨⟨(R Z429 u13 13),Z4535,(R Z429 u13 13),(R Z429 u13 13)⟩,⟨Z1451,Z5732,Z1451,Z1451⟩,⟨Z2244,Z7092,Z2244,Z2244⟩,Z3258⟩,⟨⟨Z585,Z4967,Z585,Z585⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6140,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2508 113),Z7523,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3540⟩,⟨⟨(R (R u20 Z1011 20) u24 24),Z5434,(R (R u20 Z1011 20) u24 24),(R (R u20 Z1011 20) u24 24)⟩,⟨Z1850,Z6588,Z1850,Z1850⟩,⟨(R u56 Z2736 56),Z7707,(R u56 Z2736 56),(R u56 Z2736 56)⟩,Z3759⟩⟩,⟨⟨⟨(R u72 Z172 72),Z4350,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1353,Z5603,Z1353,Z1353⟩,⟨Z2136,(R Z6855 u64 64),Z2136,Z2136⟩,(R u124 Z3033 124)⟩,⟨⟨Z495,Z4596,Z495,Z495⟩,⟨(R u93 Z1489 93),Z5769,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u47 47),(R Z7273 u108 108),(R (R u45 (R Z2312 u13 13) 45) u47 47),(R (R u45 (R Z2312 u13 13) 45) u47 47)⟩,Z3318⟩,⟨⟨(R (R u78 (R Z721 u77 77) 78) u80 80),Z4989,(R (R u78 (R Z721 u77 77) 78) u80 80),(R (R u78 (R Z721 u77 77) 78) u80 80)⟩,⟨Z1751,Z6264,Z1751,Z1751⟩,⟨(R u49 Z2527 49),Z7544,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3614⟩,⟨⟨Z1114,Z5463,Z1114,Z1114⟩,⟨(R u109 Z1906 109),(R (R Z6651 u64 64) u108 108),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2787,Z7736,Z2787,Z2787⟩,Z3845⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26415 ok26415)
