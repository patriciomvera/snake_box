import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s27064 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13087801408) (lf 57349) (lf 57349)) (node (lf 1417261) (lf 98967723868206) (lf 1417261) (lf 1417261)) (node (lf 22280749124) (lf 138004548599878) (lf 22280749124) (lf 22280749124)) (node (lf 13798732086115580952630) (lf 140751448358950) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 110511187370117) (lf 1144021520621748288) (lf 110511187370117) (lf 110511187370117)) (node (lf 12886352046) (lf 864786790262161454) (lf 12886352046) (lf 12886352046)) (node (lf 135804116164759) (lf 1153030365385375752) (lf 135804116164759) (lf 135804116164759)) (node (lf 3424531) (lf 1153056760107286632) (lf 3424531) (lf 3424531))) (node (node (lf 99516339626131) (lf 9371756720948718764056) (lf 99516339626131) (lf 99516339626131)) (node (lf 1548443) (lf 747682759421771784) (lf 1548443) (lf 1548443)) (node (lf 193520556818520) (lf 13959856148) (lf 193520556818520) (lf 193520556818520)) (lf 3490125)) (node (node (lf 253979) (lf 8265006121918684200988) (lf 253979) (lf 253979)) (node (lf 1153027620096901296) (lf 13153894427) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 15638257831) (lf 108863462883376) (lf 15638257831) (lf 15638257831)) (lf 878297595049787416))) (node (node (node (lf 7158066364012550996100) (lf 1008900885470511148) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 6936768500368374268044) (lf 17046683702) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14966907023) (lf 135247849783323) (lf 14966907023) (lf 14966907023)) (node (lf 140753999134952) (lf 114361021169712) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 3020005381) (lf 85772107743256) (lf 3020005381) (lf 3020005381)) (node (lf 93091568025198314593337364) (lf 8265105211006091182126) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 48933972287513) (lf 96766418878476) (lf 48933972287513) (lf 48933972287513)) (lf 3195173)) (node (node (lf 7822230218758660702340) (lf 6346391615862070296604) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 4362575901) (lf 140747891343368) (lf 4362575901) (lf 4362575901)) (node (lf 843843) (lf 8560117993903508357140) (lf 843843) (lf 843843)) (lf 3539291)) (node (node (lf 8117414155484147122316) (lf 123155906297886) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1026937276696404162) (lf 16846274670) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 9224444023324234301610) (lf 135252279214136) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 878288799225069596))) (node (node (node (lf 11074117765) (lf 864790088998453300) (lf 11074117765) (lf 11074117765)) (node (lf 97318524510375) (lf 783720896786710572) (lf 97318524510375) (lf 97318524510375)) (node (lf 8929188018558074372242) (lf 7305586267904576503816) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1720444884026638398) (lf 1044949475913433156) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 96217938911371) (lf 7895918115857467949080) (lf 96217938911371) (lf 96217938911371)) (node (lf 31339772698647) (lf 900825483422728246) (lf 31339772698647) (lf 31339772698647)) (node (lf 1827027) (lf 140753327194124) (lf 1827027) (lf 1827027)) (lf 3424565)) (node (node (lf 118208171548823) (lf 123155772080156) (lf 118208171548823) (lf 118208171548823)) (node (lf 4362592303) (lf 1071941932995690510) (lf 4362592303) (lf 4362592303)) (node (lf 1597603) (lf 17181098006) (lf 1597603) (lf 1597603)) (lf 3285391)) (node (node (lf 1351843) (lf 8264925058224903012382) (lf 1351843) (lf 1351843)) (node (lf 1646665) (lf 1130537657895387172) (lf 1646665) (lf 1646665)) (node (lf 140203773452463) (lf 1704024) (lf 140203773452463) (lf 140203773452463)) (lf 1008913529384468508))) (node (node (node (lf 9597689991) (lf 117653516083254) (lf 9597689991) (lf 9597689991)) (node (lf 8781505959233624260750) (lf 7896071249239915102252) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 990909030104334484) (lf 1062939681140015112) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3293443) (lf 1153049061244076102) (lf 3293443) (lf 3293443))) (node (node (lf 1543675923) (lf 7895981166252251250712) (lf 1543675923) (lf 1543675923)) (node (lf 106115288703129) (lf 8265096213702441074752) (lf 106115288703129) (lf 106115288703129)) (node (lf 8523620447) (lf 936856484162600974) (lf 8523620447) (lf 8523620447)) (lf 3547567)) (node (node (lf 48932092846103) (lf 8264925057125391384604) (lf 48932092846103) (lf 48932092846103)) (node (lf 1581121) (lf 16845553686) (lf 1581121) (lf 1581121)) (node (lf 16443547845) (lf 11006574628) (lf 16443547845) (lf 16443547845)) (lf 3416479)) (node (node (lf 10847144912192639614982) (lf 7896071241543333707806) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 114912455614601) (lf 138002669436984) (lf 114912455614601) (lf 114912455614601)) (node (lf 2007157) (lf 16510713974) (lf 2007157) (lf 2007157)) (lf 963857187447791646)))) (node (node (node (node (lf 1204357) (lf 14362894422) (lf 1204357) (lf 1204357)) (node (lf 11068316686594672508964) (lf 117659421818926) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 22280699916) (lf 1130538759688732742) (lf 22280699916) (lf 22280699916)) (node (lf 17114783959) (lf 9076626843361478115376) (lf 17114783959) (lf 17114783959))) (node (node (lf 900803497552822404) (lf 963886874261880899) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 12148170899) (lf 1008901980485500974) (lf 12148170899) (lf 12148170899)) (node (lf 1108007568553951382) (lf 140751448113160) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3391773)) (node (node (lf 99516339658901) (lf 1143997876691976216) (lf 99516339658901) (lf 99516339658901)) (node (lf 1564827) (lf 1130511267736879112) (lf 1564827) (lf 1564827)) (node (lf 23623114840) (lf 134150351650836) (lf 23623114840) (lf 23623114840)) (lf 3424597)) (node (node (lf 1269907) (lf 7896161312436369653788) (lf 1269907) (lf 1269907)) (node (lf 680003) (lf 13288824902) (lf 680003) (lf 680003)) (node (lf 16577781927) (lf 15839133744) (lf 16577781927) (lf 16577781927)) (lf 864774695835664408))) (node (node (node (lf 2483101701) (lf 810743601377476654) (lf 2483101701) (lf 2483101701)) (node (lf 8707709974640019669132) (lf 123158187999296) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1071971074081079438) (lf 140753058881640) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 140753864818872) (lf 129754183958576) (lf 140753864818872) (lf 140753864818872))) (node (node (lf 368653) (lf 702645108377616408) (lf 368653) (lf 368653)) (node (lf 134702322573461) (lf 1008905279020384308) (lf 134702322573461) (lf 134702322573461)) (node (lf 12691792317210438467608) (lf 15838838796) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3162407)) (node (node (lf 30238650343447) (lf 7084261378811794538524) (lf 30238650343447) (lf 30238650343447)) (node (lf 499765) (lf 747682759690207244) (lf 499765) (lf 499765)) (node (lf 1990885) (lf 140747421188116) (lf 1990885) (lf 1990885)) (lf 3440993)) (node (node (lf 10551960982613777399830) (lf 774706000950558750) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1026937276495052932) (lf 2097179) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 130307833233580) (lf 13154058308) (lf 130307833233580) (lf 130307833233580)) (lf 878296495806578716))) (node (node (node (lf 13221798021) (lf 963869282075697204) (lf 13221798021) (lf 13221798021)) (node (lf 131403519221927) (lf 9371729710346070769708) (lf 131403519221927) (lf 131403519221927)) (node (lf 64327403610133) (lf 90169080578056) (lf 64327403610133) (lf 64327403610133)) (node (lf 9445881521099734106334) (lf 1107993268392230980) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 10671480967) (lf 98966247473176) (lf 10671480967) (lf 10671480967)) (node (lf 65424633258023) (lf 1144019866924613686) (lf 65424633258023) (lf 65424633258023)) (node (lf 1728715) (lf 96766553096206) (lf 1728715) (lf 1728715)) (lf 3211577)) (node (node (lf 711652314142883974) (lf 7084324429206577840156) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 4228309023) (lf 1130493676355878932) (lf 4228309023) (lf 4228309023)) (node (lf 7047258181) (lf 7305739397988488773654) (lf 7047258181) (lf 7047258181)) (lf 3482023)) (node (node (lf 1351717) (lf 7379508364282998194206) (lf 1351717) (lf 1351717)) (node (lf 57730333745223) (lf 1130512369261789222) (lf 57730333745223) (lf 57730333745223)) (node (lf 7449944113) (lf 16376266868) (lf 7449944113) (lf 7449944113)) (lf 13087522846))) (node (node (node (lf 10134610055) (lf 123158389325878) (lf 10134610055) (lf 10134610055)) (node (lf 3288719405) (lf 8265096202707324796972) (lf 3288719405) (lf 3288719405)) (node (lf 1761367) (lf 936845488643506184) (lf 1761367) (lf 1761367)) (node (lf 3482023) (lf 17181573208) (lf 3482023) (lf 3482023))) (node (node (lf 12013723795) (lf 783709901670432792) (lf 12013723795) (lf 12013723795)) (node (lf 105565532881048) (lf 9371954901322555981888) (lf 105565532881048) (lf 105565532881048)) (node (lf 8523603999) (lf 114358739468302) (lf 8523603999) (lf 8523603999)) (lf 3342661)) (node (node (lf 48932092846089) (lf 7379508363183486566428) (lf 48932092846089) (lf 48932092846089)) (node (lf 1441187619047702576) (lf 137998776336406) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7449944167) (lf 96768163708966) (lf 7449944167) (lf 7449944167)) (lf 3539325)) (node (node (lf 126455515504802) (lf 9371846796239801221150) (lf 126455515504802) (lf 126455515504802)) (node (lf 128106595131529) (lf 1130538758749208632) (lf 128106595131529) (lf 128106595131529)) (node (lf 13724904574675183108148) (lf 135256305746036) (lf 13724904574675183108148) (lf 13724904574675183108148)) (lf 1144003926154002462)))) (node (node (node (node (lf 1204359) (lf 17047249022) (lf 1204359) (lf 1204359)) (node (lf 11068316686594672459788) (lf 105565196386356) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 14966988999) (lf 16846258384) (lf 14966988999) (lf 14966988999)) (node (lf 16577896633) (lf 8560172052492199690288) (lf 16577896633) (lf 16577896633))) (node (node (lf 9597722763) (lf 1144030862041055299) (lf 9597722763) (lf 9597722763)) (node (lf 31339638579237) (lf 7896071250339426730030) (lf 31339638579237) (lf 31339638579237)) (node (lf 53332287348821) (lf 1062977064535916552) (lf 53332287348821) (lf 53332287348821)) (lf 3522845)) (node (node (lf 117110136316053) (lf 8265006119719660945432) (lf 117110136316053) (lf 117110136316053)) (node (lf 2056371) (lf 138002669043720) (lf 2056371) (lf 2056371)) (node (lf 123709958095056) (lf 738671708655091732) (lf 123709958095056) (lf 123709958095056)) (lf 3211609)) (node (node (lf 1279055281468424212) (lf 9371954881531346681884) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 1728707) (lf 2056400) (lf 1728707) (lf 1728707)) (node (lf 1621353597059760200) (lf 17181311024) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 963853888912908312))) (node (node (node (lf 2483200005) (lf 864786790463569966) (lf 2483200005) (lf 2483200005)) (node (lf 26941189316623) (lf 123158724870216) (lf 26941189316623) (lf 26941189316623)) (node (lf 15101206729) (lf 76974940848136) (lf 15101206729) (lf 15101206729)) (node (lf 3113076) (lf 891813887195267128) (lf 3113076) (lf 3113076))) (node (node (lf 774704907278172292) (lf 9371648634557661675544) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 134702591025317) (lf 7896071253637961613364) (lf 134702591025317) (lf 134702591025317)) (node (lf 778267) (lf 8560081960708442816524) (lf 778267) (lf 778267)) (lf 3326247)) (node (node (lf 47830836371475) (lf 8264852999531353325596) (lf 47830836371475) (lf 47830836371475)) (node (lf 12953559221) (lf 1130538755796418572) (lf 12953559221) (lf 12953559221)) (node (lf 1990887) (lf 101165136543766) (lf 1990887) (lf 1990887)) (lf 3539297)) (node (node (lf 999886538786652302) (lf 8264916051025648255006) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12027736542807803314182) (lf 792723704772952100) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7449960495) (lf 135253084520516) (lf 7449960495) (lf 7449960495)) (lf 107212853133340))) (node (node (node (lf 2617319431) (lf 1008913530995081268) (lf 2617319431) (lf 2617319431)) (node (lf 131404458746023) (lf 9371756731943835041836) (lf 131404458746023) (lf 131404458746023)) (node (lf 12544308436063486623764) (lf 108860778528776) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 17249067233) (lf 1153056757691367492) (lf 17249067233) (lf 17249067233))) (node (node (lf 1006739465) (lf 116558433779736) (lf 1006739465) (lf 1006739465)) (node (lf 93696104703966975552176150) (lf 1008923970718318646) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1663131) (lf 15838855182) (lf 1663131) (lf 1663131)) (lf 3473723)) (node (node (lf 963857191877664902) (lf 8264916049926136627228) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 8523341855) (lf 1130511268542185492) (lf 8523341855) (lf 8523341855)) (node (lf 6778560549) (lf 1153030366324899862) (lf 6778560549) (lf 6778560549)) (lf 3211639)) (node (node (lf 88255274414894044026257412) (lf 9371756724247253647390) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 48933166948361) (lf 140748628738075) (lf 48933166948361) (lf 48933166948361)) (node (lf 7986913395) (lf 1933400) (lf 7986913395) (lf 7986913395)) (lf 810737553727979550))) (node (node (node (lf 13355901063) (lf 900825483422752832) (lf 13355901063) (lf 13355901063)) (node (lf 4362477613) (lf 9371954890327439704108) (lf 4362477613) (lf 4362477613)) (node (lf 65426780905495) (lf 7305739390291907379208) (lf 65426780905495) (lf 65426780905495)) (node (lf 3211529) (lf 140753058463832) (lf 3211529) (lf 3211529))) (node (node (lf 29139004497941) (lf 7895990173451506008088) (lf 29139004497941) (lf 29139004497941)) (node (lf 499739) (lf 9371954913417183887446) (lf 499739) (lf 499739)) (node (lf 15101321375) (lf 1062977064938569742) (lf 15101321375) (lf 15101321375)) (lf 3293511)) (node (node (lf 101715094446217) (lf 864776894657511452) (lf 101715094446217) (lf 101715094446217)) (node (lf 141300197744817) (lf 11007123492) (lf 141300197744817) (lf 141300197744817)) (node (lf 7449927751) (lf 13960003622) (lf 7449927751) (lf 7449927751)) (lf 3441023)) (node (node (lf 1400875) (lf 9371909846634584522782) (lf 1400875) (lf 1400875)) (node (lf 1044945627757707400) (lf 138002669535300) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16443547829) (lf 129753378652196) (lf 16443547829) (lf 16443547829)) (lf 13087637548)))) (node (node (node (node (lf 1335435) (lf 94568939175980) (lf 1335435) (lf 1335435)) (node (lf 97318390243469) (lf 139650057355316) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040730767) (lf 15838412827) (lf 16040730767) (lf 16040730767)) (node (lf 17248985321) (lf 936857585955946544) (lf 17248985321) (lf 17248985321))) (node (node (lf 13624270987) (lf 1144031961552699459) (lf 13624270987) (lf 13624270987)) (node (lf 31339638464533) (lf 8265042160611307880494) (lf 31339638464533) (lf 31339638464533)) (node (lf 53332287348761) (lf 1153056753664835592) (lf 53332287348761) (lf 53332287348761)) (lf 3473695)) (node (node (lf 117110136283269) (lf 8265105198911463276568) (lf 117110136283269) (lf 117110136283269)) (node (lf 9224227824150015983770) (lf 1071941932593037320) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 843877) (lf 7231952420594004721684) (lf 843877) (lf 843877)) (lf 3391835)) (node (node (lf 846763051944411276) (lf 105563719991326) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 5704818693) (lf 15570526312) (lf 5704818693) (lf 5704818693)) (node (lf 16040960235) (lf 12348751928) (lf 16040960235) (lf 16040960235)) (lf 1144003925751349272))) (node (node (node (lf 10000343173) (lf 1008901984982138926) (lf 10000343173) (lf 10000343173)) (node (lf 61026049777679) (lf 123159664394326) (lf 61026049777679) (lf 61026049777679)) (node (lf 7718232147) (lf 81372987424776) (lf 7718232147) (lf 7718232147)) (node (lf 25502318652) (lf 936857587298123844) (lf 25502318652) (lf 25502318652))) (node (node (lf 94568470126724) (lf 6641539518842936737816) (lf 94568470126724) (lf 94568470126724)) (node (lf 9002857885867424759956) (lf 7896107282434980642868) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1810643) (lf 129756331868172) (lf 1810643) (lf 1810643)) (lf 3522861)) (node (node (lf 84023517546404981246148614) (lf 98966515908636) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12685058205) (lf 891797947900542990) (lf 12685058205) (lf 12685058205)) (node (lf 1925315) (lf 10067050518) (lf 1925315) (lf 1925315)) (lf 3178857)) (node (node (lf 303139) (lf 7084333437505344225310) (lf 303139) (lf 303139)) (node (lf 118210990497927) (lf 1130512369127571492) (lf 118210990497927) (lf 118210990497927)) (node (lf 17114718443) (lf 127556637229126) (lf 17114718443) (lf 17114718443)) (lf 900827138327379996))) (node (node (node (lf 4764852231) (lf 105557613084726) (lf 4764852231) (lf 4764852231)) (node (lf 8781505959783715651750) (lf 1008900880973873196) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 134705007206597) (lf 15838806024) (lf 134705007206597) (lf 134705007206597)) (node (lf 141304291655872) (lf 129755660353606) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 149534520999944) (lf 6420241640352802766872) (lf 149534520999944) (lf 149534520999944)) (node (lf 31339772813337) (lf 7896107289032050409536) (lf 31339772813337) (lf 31339772813337)) (node (lf 14832803997) (lf 936845489046159374) (lf 14832803997) (lf 14832803997)) (lf 3408193)) (node (node (lf 31337759301653) (lf 7084333436405832597532) (lf 31337759301653) (lf 31337759301653)) (node (lf 12819226783) (lf 138004548190228) (lf 12819226783) (lf 12819226783)) (node (lf 15638241445) (lf 1153049058022850582) (lf 15638241445) (lf 15638241445)) (lf 3187075)) (node (node (lf 1026915284114751620) (lf 1008893184392478750) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 114912455614661) (lf 1044931880975925296) (lf 114912455614661) (lf 114912455614661)) (node (lf 16577880275) (lf 15839592552) (lf 16577880275) (lf 16577880275)) (lf 107212987351070))) (node (node (node (lf 1677795335) (lf 963877535526600768) (lf 1677795335) (lf 1677795335)) (node (lf 106114751783085) (lf 7822230230848925761582) (lf 106114751783085) (lf 106114751783085)) (node (lf 103367511405016791359471638) (lf 1153029265873731592) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3375377) (lf 140753998102616) (lf 3375377) (lf 3375377))) (node (node (lf 83418980840614172431630340) (lf 7084360455804573614104) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 11584834534455200006170) (lf 1130485978969063432) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 2089183) (lf 96766955749396) (lf 2089183) (lf 2089183)) (lf 3375437)) (node (node (lf 828746454143238280) (lf 1144000075715231772) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 9445602264933595545776) (lf 11811553307) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 6912794663) (lf 135251071254566) (lf 6912794663) (lf 6912794663)) (lf 711652308504789016)) (node (node (lf 15772000427) (lf 105564659515436) (lf 15772000427) (lf 15772000427)) (node (lf 614411) (lf 1130537660042870852) (lf 614411) (lf 614411)) (node (lf 69826975031351) (lf 9002803832771928522790) (lf 69826975031351) (lf 69826975031351)) (lf 1335350))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 13422362691) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 24741897609229) (lf 105564793733166) (lf 24741897609229) (lf 24741897609229)) (node (lf 182523896823820) (lf 1071965573368102982) (lf 182523896823820) (lf 182523896823820)) (node (lf 17114783987) (lf 129753512869926) (lf 17114783987) (lf 17114783987))) (node (node (lf 83572078723204) (lf 954873077803057219) (lf 83572078723204) (lf 83572078723204)) (node (lf 12886352044) (lf 900815587817996334) (lf 12886352044) (lf 12886352044)) (node (lf 135804116066455) (lf 114358336815112) (lf 135804116066455) (lf 135804116066455)) (lf 3277077)) (node (node (lf 117108525670547) (lf 864774695634255896) (lf 117108525670547) (lf 117108525670547)) (node (lf 2056381) (lf 1130494775062216712) (lf 2056381) (lf 2056381)) (node (lf 193520556818520) (lf 9932832788) (lf 193520556818520) (lf 193520556818520)) (lf 3539277)) (node (node (lf 221203) (lf 9371810766343270563868) (lf 221203) (lf 221203)) (node (lf 565315) (lf 13154607172) (lf 565315) (lf 565315)) (node (lf 16040911047) (lf 13960085552) (lf 16040911047) (lf 16040911047)) (lf 810737553325326360))) (node (node (node (lf 1089541) (lf 1008900880973979692) (lf 1089541) (lf 1089541)) (node (lf 8707709976289488486564) (lf 109964048269376) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 16040648847) (lf 138005219033176) (lf 16040648847) (lf 16040648847)) (node (lf 140753999134904) (lf 1044949474571255856) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 106501) (lf 6346382606463792283672) (lf 106501) (lf 106501)) (node (lf 101716973740197) (lf 9371909855430677545006) (lf 101716973740197) (lf 101716973740197)) (node (lf 53332287234073) (lf 108861046964236) (lf 53332287234073) (lf 53332287234073)) (lf 3260709)) (node (node (lf 7822230220957683957892) (lf 6420178592157042720796) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 532541) (lf 698136016963354636) (lf 532541) (lf 532541)) (node (lf 106994141370981130044981282) (lf 891794095985967124) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3318163)) (node (node (lf 1302559) (lf 139648580960286) (lf 1302559) (lf 1302559)) (node (lf 954873085387358340) (lf 16846323828) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 15906717924) (lf 17181376568) (lf 15906717924) (lf 15906717924)) (lf 10940022812))) (node (node (node (lf 13221601413) (lf 878307492533633076) (lf 13221601413) (lf 13221601413)) (node (lf 97318524510351) (lf 7084333445201925619756) (lf 97318524510351) (lf 97318524510351)) (node (lf 1744981) (lf 675614716802023432) (lf 1744981) (lf 1744981)) (node (lf 14093884494345342271550) (lf 129756332326980) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 10671480971) (lf 8264852997332330070040) (lf 10671480971) (lf 10671480971)) (node (lf 65424767508519) (lf 954868679756480566) (lf 65424767508519) (lf 65424767508519)) (node (lf 1827019) (lf 81373390077966) (lf 1827019) (lf 1827019)) (lf 3359031)) (node (node (lf 118207768879239) (lf 139648446742556) (lf 118207768879239) (lf 118207768879239)) (node (lf 4362592287) (lf 1130534357884059662) (lf 4362592287) (lf 4362592287)) (node (lf 8929278100447367282850) (lf 6494001593950499291158) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3375473)) (node (node (lf 1368227) (lf 9371729702649489375262) (lf 1368227) (lf 1368227)) (node (lf 48933166964805) (lf 1130538757407031332) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040911023) (lf 15570960488) (lf 16040911023) (lf 16040911023)) (lf 1144000075715338268))) (node (node (node (lf 10134560903) (lf 117660831105078) (lf 10134560903) (lf 10134560903)) (node (lf 1450033) (lf 8265006130714777223212) (lf 1450033) (lf 1450033)) (node (lf 1098999269653364884) (lf 1153011673687425032) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3350935) (lf 1153056757825585222) (lf 3350935) (lf 3350935))) (node (node (lf 82814444134824463330082835) (lf 8264916047727113371672) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 12953526453) (lf 9371900858127027437632) (lf 12953526453) (lf 12953526453)) (node (lf 6510338079) (lf 882783598196326414) (lf 6510338079) (lf 6510338079)) (lf 3195205)) (node (node (lf 31337759285257) (lf 9371729701549977747484) (lf 31337759285257) (lf 31337759285257)) (node (lf 11806208975238779568176) (lf 1130493676490096662) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16443547813) (lf 127554355527716) (lf 16443547813) (lf 16443547813)) (lf 3441021)) (node (node (lf 88859811120685952352403462) (lf 8265006123018195828766) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 128106595147913) (lf 138001058037816) (lf 128106595147913) (lf 128106595147913)) (node (lf 7852679253) (lf 2097388) (lf 7852679253) (lf 7852679253)) (lf 963877533244899358)))) (node (node (node (node (lf 1335429) (lf 15033172035) (lf 1335429) (lf 1335429)) (node (lf 11068262641749675245580) (lf 123156980039726) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14027415751) (lf 140750776483867) (lf 14027415751) (lf 14027415751)) (node (lf 16577781975) (lf 7305793455477668479024) (lf 16577781975) (lf 16577781975))) (node (node (lf 109961364447366) (lf 963886881576763476) (lf 109961364447366) (lf 109961364447366)) (node (lf 16308936883) (lf 1144009971319881774) (lf 16308936883) (lf 16308936883)) (node (lf 1108003719927611542) (lf 129751499603976) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3440925)) (node (node (lf 117108525703317) (lf 7379562404179991855128) (lf 117108525703317) (lf 117108525703317)) (node (lf 2056383) (lf 891797947497889800) (lf 2056383) (lf 2056383)) (node (lf 141302345490641) (lf 135249863294996) (lf 141302345490641) (lf 141302345490641)) (lf 3359063)) (node (node (lf 1269899) (lf 9371900838335818137628) (lf 1269899) (lf 1269899)) (node (lf 1614019) (lf 16845946950) (lf 1614019) (lf 1614019)) (node (lf 15503777959) (lf 130853695766576) (lf 15503777959) (lf 15503777959)) (lf 878307490654584856))) (node (node (node (lf 4630585349) (lf 878300895061114926) (lf 4630585349) (lf 4630585349)) (node (lf 8707709976289488437388) (lf 139650862661696) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1071978771065159822) (lf 138005085782132) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 2089211) (lf 140749300236336) (lf 2089211) (lf 2089211))) (node (node (lf 3020136461) (lf 7084252369413516525592) (lf 3020136461) (lf 3020136461)) (node (lf 103916265447589) (lf 1144013269854765108) (lf 103916265447589) (lf 103916265447589)) (node (lf 12691792317210304249880) (lf 135249326424076) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 3211559)) (node (node (lf 47830836387863) (lf 7379409283991684235292) (lf 47830836387863) (lf 47830836387863)) (node (lf 4094009373) (lf 1130512367516958732) (lf 4094009373) (lf 4094009373)) (node (lf 1876163) (lf 1062977065341222932) (lf 1876163) (lf 1876163)) (lf 3473761)) (node (node (lf 10551960982613777399822) (lf 7084324430306089467934) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1630279) (lf 2097307) (lf 1630279) (lf 1630279)) (node (lf 15906668716) (lf 127556503011396) (lf 15906668716) (lf 15906668716)) (lf 783712101566103580))) (node (node (node (lf 1105927) (lf 963877534721294388) (lf 1105927) (lf 1105927)) (node (lf 131404458762415) (lf 7084360466799689891884) (lf 131404458762415) (lf 131404458762415)) (node (lf 64327135043605) (lf 96766150443016) (lf 64327135043605) (lf 64327135043605)) (node (lf 9445881521099733975230) (lf 140750642413636) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 11745222791) (lf 10200989720) (lf 11745222791) (lf 11745222791)) (node (lf 65424633159703) (lf 1144024264971190326) (lf 65424633159703) (lf 65424633159703)) (node (lf 2056403) (lf 108861181181966) (lf 2056403) (lf 2056403)) (lf 3277113)) (node (node (lf 7895918115861830975622) (lf 7379472334386467536924) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8523341879) (lf 1130494775867523092) (lf 8523341879) (lf 8523341879)) (node (lf 7047258149) (lf 882787996242837526) (lf 7047258149) (lf 7047258149)) (lf 3506545)) (node (node (lf 10773348927599370608674) (lf 7822230222052832739358) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 48933166964745) (lf 137999850078246) (lf 48933166964745) (lf 48933166964745)) (node (lf 24696963120) (lf 16510484598) (lf 24696963120) (lf 24696963120)) (lf 774708756708950046))) (node (node (node (lf 11208351879) (lf 139648916504630) (lf 11208351879) (lf 11208351879)) (node (lf 4362477615) (lf 9371900847131911159852) (lf 4362477615) (lf 4362477615)) (node (lf 65426915254343) (lf 792708307113869320) (lf 65426915254343) (lf 65426915254343)) (node (lf 3514795) (lf 129757943038056) (lf 3514795) (lf 3514795))) (node (node (lf 14161207443) (lf 7084333434206809341976) (lf 14161207443) (lf 14161207443)) (node (lf 516157) (lf 9371954905720602493000) (lf 516157) (lf 516157)) (node (lf 15101321431) (lf 1044949472289554446) (lf 15101321431) (lf 15101321431)) (lf 3162439)) (node (node (lf 84122774184073) (lf 7896017197248293535772) (lf 84122774184073) (lf 84122774184073)) (node (lf 1441187619047669808) (lf 1130538756467507222) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 7986815079) (lf 101166210285606) (lf 7986815079) (lf 7986815079)) (lf 3359103)) (node (node (lf 1035923583015338118) (lf 8265096195010743402526) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 128107132035209) (lf 891820488761327684) (lf 128107132035209) (lf 128107132035209)) (node (lf 16443662549) (lf 17181868148) (lf 16443662549) (lf 16443662549)) (lf 1144001175226966046)))) (node (node (node (node (lf 1335431) (lf 783720896249823267) (lf 1335431) (lf 1335431)) (node (lf 97318390292645) (lf 109963242962996) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040730823) (lf 130855843618926) (lf 16040730823) (lf 16040730823)) (node (lf 17249001705) (lf 1062957276010676272) (lf 17249001705) (lf 17249001705))) (node (node (lf 11476770955) (lf 1144030866671910996) (lf 11476770955) (lf 11476770955)) (node (lf 64325255864371) (lf 8265006131814288850990) (lf 64325255864371) (lf 64325255864371)) (node (lf 48934106603593) (lf 1153049057083326472) (lf 48934106603593) (lf 48934106603593)) (lf 3359007)) (node (node (lf 99516339626117) (lf 9371810764144247308312) (lf 99516339626117) (lf 99516339626117)) (node (lf 1400987) (lf 85221278679048) (lf 1400987) (lf 1400987)) (node (lf 140752589668572) (lf 8560027921910960783380) (lf 140752589668572) (lf 140752589668572)) (lf 3277145)) (node (node (lf 1279055281468424204) (lf 94568603549726) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 1613893) (lf 720923) (lf 1613893) (lf 1613893)) (node (lf 15638257865) (lf 107764488110136) (lf 15638257865) (lf 15638257865)) (lf 963877532842246168))) (node (node (node (lf 4630683653) (lf 954858789453594670) (lf 4630683653) (lf 4630683653)) (node (lf 61026184060967) (lf 139651399532616) (lf 61026184060967) (lf 61026184060967)) (node (lf 15034097864) (lf 936825697433911304) (lf 15034097864) (lf 15034097864)) (node (lf 25502318652) (lf 8560181064089500958776) (lf 25502318652) (lf 25502318652))) (node (node (lf 85771370446980) (lf 86871619387416) (lf 85771370446980) (lf 85771370446980)) (node (lf 134702322458773) (lf 8265006135112823734324) (lf 134702322458773) (lf 134702322458773)) (node (lf 680011) (lf 1062946278478315532) (lf 680011) (lf 680011)) (lf 3375405)) (node (node (lf 47830836371463) (lf 9371657643955939688476) (lf 47830836371463) (lf 47830836371463)) (node (lf 12953559213) (lf 10403037198) (lf 12953559213) (lf 12953559213)) (node (lf 1892547) (lf 107762206408726) (lf 1892547) (lf 1892547)) (lf 3195235)) (node (node (lf 999903581552459926) (lf 9371720695450234617886) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 98531217821732469624815622) (lf 1130504672546062372) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8523735143) (lf 17181474884) (lf 8523735143) (lf 8523735143)) (lf 864776894858919964))) (node (node (node (lf 4764803079) (lf 1144013272338382900) (lf 4764803079) (lf 4764803079)) (node (lf 131403384938639) (lf 864785690750533676) (lf 131403384938639) (lf 131403384938639)) (node (lf 12544308434414017740820) (lf 13959757832) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 17249067201) (lf 114362497564742) (lf 17249067201) (lf 17249067201))) (node (node (lf 3288457229) (lf 117657945423896) (lf 3288457229) (lf 3288457229)) (node (lf 93696104730989123407757334) (lf 1144031961552699446) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9224371956932425629850) (lf 130851414065166) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3522875)) (node (node (lf 963857191810515078) (lf 9371720694350722990108) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12953575599) (lf 1130512368053829652) (lf 12953575599) (lf 12953575599)) (node (lf 15906709733) (lf 140751448227862) (lf 15906709733) (lf 15906709733)) (lf 3277175)) (node (node (lf 99517413499013) (lf 864777994169139230) (lf 99517413499013) (lf 99517413499013)) (node (lf 57729259970569) (lf 882802294390292528) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577896691) (lf 16375513176) (lf 16577896691) (lf 16577896691)) (lf 810734798842003486))) (node (node (node (lf 13356032135) (lf 954868679756505152) (lf 13356032135) (lf 13356032135)) (node (lf 4362477613) (lf 810743594062610478) (lf 4362477613) (lf 4362477613)) (node (lf 103367511432038939215151174) (lf 936856483759947784) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3293449) (lf 130857722298456) (lf 3293449) (lf 3293449))) (node (node (lf 46731190542357) (lf 8264925054926368129048) (lf 46731190542357) (lf 46731190542357)) (node (lf 516147) (lf 698134917183275016) (lf 516147) (lf 516147)) (node (lf 1827031) (lf 1153052356020912142) (lf 1827031) (lf 1827031)) (lf 3342663)) (node (node (lf 828746454143238280) (lf 954848888547098652) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 141300197728433) (lf 16845668388) (lf 141300197728433) (lf 141300197728433)) (node (lf 7449927719) (lf 11140792358) (lf 7449927719) (lf 7449927719)) (lf 3506559)) (node (node (lf 3154485291) (lf 9371954882630858309662) (lf 3154485291) (lf 3154485291)) (node (lf 1044949476249747592) (lf 138001863344196) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16443416757) (lf 1062977066414964772) (lf 16443416757) (lf 16443416757)) (lf 11678277678)))) (node (node (node (node (lf 1597579) (lf 864785690951942188) (lf 1597579) (lf 1597579)) (node (lf 130304007577765) (lf 12885426230) (lf 130304007577765) (lf 130304007577765)) (node (lf 16040681671) (lf 16846258264) (lf 16040681671) (lf 16040681671)) (node (lf 17248985273) (lf 891809489148756016) (lf 17248985273) (lf 17248985273))) (node (node (lf 7453250302387237781643) (lf 1144037461594194016) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 64325255864357) (lf 7896161322331974303790) (lf 64325255864357) (lf 64325255864357)) (node (lf 48934106505241) (lf 78074720927756) (lf 48934106505241) (lf 48934106505241)) (lf 3490079)) (node (node (lf 6641530511650192507012) (lf 9371909843336049639448) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1548349) (lf 1130537656016338952) (lf 1548349) (lf 1548349)) (node (lf 942181) (lf 7305739396888977145876) (lf 942181) (lf 942181)) (lf 3440987)) (node (node (lf 990878240020267148) (lf 109961766567966) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 97926681115941660810297348) (lf 16846225512) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906726091) (lf 127555697705016) (lf 15906726091) (lf 15906726091)) (lf 1143997876692082712))) (node (node (node (lf 11074084997) (lf 1144009973803499566) (lf 11074084997) (lf 11074084997)) (node (lf 91276186993368266130636814) (lf 139652339056726) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 14430150867) (lf 1062930885046861832) (lf 14430150867) (lf 14430150867)) (node (lf 2089087) (lf 891820484265033796) (lf 2089087) (lf 2089087))) (node (node (lf 1171471) (lf 711652307632373784) (lf 1171471) (lf 1171471)) (node (lf 9002839869819446395028) (lf 9371846808334429126708) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1810635) (lf 129751768039436) (lf 1810635) (lf 1810635)) (lf 3359023)) (node (node (lf 87421443301523) (lf 105563585773596) (lf 87421443301523) (lf 87421443301523)) (node (lf 12684992669) (lf 1130512367651176462) (lf 12684992669) (lf 12684992669)) (node (lf 1925283) (lf 127553416003606) (lf 1925283) (lf 1925283)) (lf 3211625)) (node (node (lf 319523) (lf 7379481342685233922078) (lf 319523) (lf 319523)) (node (lf 15503909063) (lf 137999715860516) (lf 15503909063) (lf 15503909063)) (node (lf 140203773485231) (lf 15839313990) (lf 140203773485231) (lf 140203773485231)) (lf 954848888547205148))) (node (node (node (lf 2617434119) (lf 107215269134390) (lf 2617434119) (lf 2617434119)) (node (lf 8781442908838841073806) (lf 1144008871808253996) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 121510330671253) (lf 134149546344456) (lf 121510330671253) (lf 121510330671253)) (node (lf 3187075) (lf 1098987168514900038) (lf 3187075) (lf 3187075))) (node (node (lf 149536802717708) (lf 6641602569237720039448) (lf 149536802717708) (lf 149536802717708)) (node (lf 35737953558553) (lf 8265042170506912530496) (lf 35737953558553) (lf 35737953558553)) (node (lf 123160135106716) (lf 8560081961807954444302) (lf 123160135106716) (lf 123160135106716)) (lf 3473729)) (node (node (lf 48929945346069) (lf 7379481341585722294300) (lf 48929945346069) (lf 48929945346069)) (node (lf 17114325167) (lf 1130537656821645332) (lf 17114325167) (lf 17114325167)) (node (lf 16443613413) (lf 107763145932836) (lf 16443613413) (lf 16443613413)) (lf 3219847)) (node (node (lf 1026919682161262724) (lf 1144001175226859550) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 128106595147973) (lf 140749299908635) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577880243) (lf 135255500439656) (lf 16577880243) (lf 16577880243)) (lf 864777994370547742))) (node (node (node (lf 4899151881) (lf 1008911876090257472) (lf 4899151881) (lf 4899151881)) (node (lf 105564995961004) (lf 7896017207143898185774) (lf 105564995961004) (lf 105564995961004)) (node (lf 103367511432038939215052822) (lf 936857583271591944) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3408145) (lf 1071986469256413288) (lf 3408145) (lf 3408145))) (node (node (lf 86321931657363) (lf 7379508360984463310872) (lf 86321931657363) (lf 86321931657363)) (node (lf 1564861) (lf 10402988040) (lf 1564861) (lf 1564861)) (node (lf 1826975) (lf 101165002326036) (lf 1826975) (lf 1826975)) (lf 3391821)) (node (node (lf 101165338640520) (lf 7379562406379015110684) (lf 101165338640520) (lf 101165338640520)) (node (lf 1153027620231151800) (lf 11812429872) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16040927463) (lf 17181229094) (lf 16040927463) (lf 16040927463)) (lf 774708756306296856)) (node (node (lf 11745452171) (lf 116559775957036) (lf 11745452171) (lf 11745452171)) (node (lf 1925323) (lf 1130538759554515012) (lf 1925323) (lf 1925323)) (node (lf 13798732086116386390102) (lf 9076590809066900946982) (lf 13798732086116386390102) (lf 13798732086116386390102)) (lf 548918))))) (node (node (node (node (node (lf 1106053) (lf 14228676692) (lf 1106053) (lf 1106053)) (node (lf 26941055082509) (lf 109962840309806) (lf 26941055082509) (lf 26941055082509)) (node (lf 22280749068) (lf 1130534361642156102) (lf 22280749068) (lf 22280749068)) (node (lf 16577880279) (lf 1062977066549182502) (lf 16577880279) (lf 16577880279))) (node (node (lf 900803497552822404) (lf 1008916280780783688) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1466419) (lf 954858784151748654) (lf 1466419) (lf 1466419)) (node (lf 1108007568553951430) (lf 1044949471886901256) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3277079)) (node (node (lf 117110136283283) (lf 954846689523843096) (lf 117110136283283) (lf 117110136283283)) (node (lf 1564851) (lf 1130504670667014152) (lf 1564851) (lf 1564851)) (node (lf 193520556818520) (lf 127553281785876) (lf 193520556818520) (lf 193520556818520)) (lf 3375445)) (node (node (lf 1286299) (lf 7822320292945868685340) (lf 1286299) (lf 1286299)) (node (lf 581699) (lf 16845930564) (lf 581699) (lf 581699)) (node (lf 16040911015) (lf 11811881008) (lf 16040911015) (lf 16040911015)) (lf 83567380447256))) (node (node (node (lf 872488965) (lf 1144008874291871788) (lf 872488965) (lf 872488965)) (node (lf 8707655931444491223180) (lf 116561118134336) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1071978771065159878) (lf 17181139032) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 135256306679992) (lf 129756332163120) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 3020136461) (lf 6420169582758764707864) (lf 3020136461) (lf 3020136461)) (node (lf 99517816152213) (lf 9371954891426951331886) (lf 99517816152213) (lf 99517816152213)) (node (lf 12691792317210438565912) (lf 13959790604) (lf 12691792317210438565912) (lf 12691792317210438565912)) (lf 3309861)) (node (node (lf 7822230220957885309060) (lf 6641539521041959993372) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 4094074925) (lf 10403020812) (lf 4094074925) (lf 4094074925)) (node (lf 1892581) (lf 1098992668220751892) (lf 1892581) (lf 1892581)) (lf 3375457)) (node (node (lf 10551816850382935736334) (lf 6420241643651337650206) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1026930679425286276) (lf 16510050422) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 130307833233580) (lf 108864805060676) (lf 130307833233580) (lf 130307833233580)) (lf 13087506460))) (node (node (node (lf 11074183301) (lf 900818886352986164) (lf 11074183301) (lf 11074183301)) (node (lf 105015240155303) (lf 7822203208151649861676) (lf 105015240155303) (lf 105015240155303)) (node (lf 64327403610181) (lf 1062931984558505992) (lf 64327403610181) (lf 64327403610181)) (node (lf 141304358953199) (lf 140751448604740) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 11745222795) (lf 9371657641756916432920) (lf 11745222795) (lf 11745222795)) (node (lf 65424767508503) (lf 963875879145439286) (lf 65424767508503) (lf 65424767508503)) (node (lf 2056415) (lf 82472901722126) (lf 2056415) (lf 2056415)) (lf 3424567)) (node (node (lf 118208171532435) (lf 6420241642551826022428) (lf 118208171532435) (lf 118208171532435)) (node (lf 8523358271) (lf 10403086356) (lf 8523358271) (lf 8523358271)) (node (lf 1876069) (lf 6789194535126662774806) (lf 1876069) (lf 1876069)) (lf 3408241)) (node (node (lf 1400995) (lf 810734797969588254) (lf 1400995) (lf 1400995)) (node (lf 57729259987013) (lf 1130511269750145062) (lf 57729259987013) (lf 57729259987013)) (node (lf 17114718383) (lf 1933520) (lf 17114718383) (lf 17114718383)) (lf 1144021518205829148))) (node (node (node (lf 11208302727) (lf 123156241842230) (lf 11208302727) (lf 11208302727)) (node (lf 35737416622125) (lf 9371810775139363586092) (lf 35737416622125) (lf 35737416622125)) (node (lf 1098995421161226388) (lf 7231916385199915925512) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3416479) (lf 127557308317784) (lf 3416479) (lf 3416479))) (node (node (lf 10134659219) (lf 9371720692151699734552) (lf 10134659219) (lf 10134659219)) (node (lf 12416622745) (lf 8265105220901695832128) (lf 12416622745) (lf 12416622745)) (node (lf 8523604055) (lf 936857583674245134) (lf 8523604055) (lf 8523604055)) (lf 3260741)) (node (node (lf 48929945329673) (lf 810733698457960476) (lf 48929945329673) (lf 48929945329673)) (node (lf 11806208975238779568176) (lf 1130511268676403222) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15369543845) (lf 135250937036836) (lf 15369543845) (lf 15369543845)) (lf 3473789)) (node (node (lf 127005338427527) (lf 9371810767442782191646) (lf 127005338427527) (lf 127005338427527)) (node (lf 128107132035269) (lf 138004548485176) (lf 128107132035269) (lf 128107132035269)) (node (lf 7852564565) (lf 135255903092846) (lf 7852564565) (lf 7852564565)) (lf 1008895937332641822)))) (node (node (node (node (lf 1597573) (lf 15033983072) (lf 1597573) (lf 1597573)) (node (lf 11068316686594672508940) (lf 139649654702126) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 16040730827) (lf 13959913560) (lf 16040730827) (lf 16040730827)) (node (lf 1144050111280365782) (lf 936856486444302384) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 109961364447364) (lf 1008922871206674499) (lf 109961364447364) (lf 109961364447364)) (node (lf 1089970077883973778) (lf 7379562416274619760686) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 1108007568553853078) (lf 1107960283043397640) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3473693)) (node (node (lf 99516071190661) (lf 7822284261949826400280) (lf 99516071190661) (lf 99516071190661)) (node (lf 1466539) (lf 1130512367248523272) (lf 1466539) (lf 1466539)) (node (lf 141302345474257) (lf 17181081620) (lf 141302345474257) (lf 141302345474257)) (lf 3408215)) (node (node (lf 1286173) (lf 8265105201110486532124) (lf 1286173) (lf 1286173)) (node (lf 1630403) (lf 1703963) (lf 1630403) (lf 1630403)) (node (lf 9076870068535266164902) (lf 134152230699056) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 900803493190197272))) (node (node (node (lf 1409392645) (lf 95668450803758) (lf 1409392645) (lf 1409392645)) (node (lf 1433647) (lf 116561655005256) (lf 1433647) (lf 1433647)) (node (lf 1071978771065127054) (lf 1130538762373087342) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 2056435) (lf 1062977067220271152) (lf 2056435) (lf 2056435))) (node (node (lf 95118293049483) (lf 7379400274593406222360) (lf 95118293049483) (lf 95118293049483)) (node (lf 103916265447573) (lf 7379562419573154644020) (lf 103916265447573) (lf 103916265447573)) (node (lf 778323) (lf 17181016076) (lf 778323) (lf 778323)) (lf 3260711)) (node (node (lf 47832447000599) (lf 7822131141761518780444) (lf 47832447000599) (lf 47832447000599)) (node (lf 499757) (lf 114359612309516) (lf 499757) (lf 499757)) (node (lf 1876131) (lf 1153049057888632852) (lf 1876131) (lf 1876131)) (lf 3490145)) (node (node (lf 86441664369572064459407374) (lf 7822194193255813709854) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12027736550504451858498) (lf 2097403) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1957999) (lf 15839297604) (lf 1957999) (lf 1957999)) (lf 878300893853155356))) (node (node (node (lf 1006706695) (lf 1008905283517022260) (lf 1006706695) (lf 1006706695)) (node (lf 131403519221903) (lf 7896017206044386557996) (lf 131403519221903) (lf 131403519221903)) (node (lf 12544308436063486623812) (lf 101164197019656) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 9445881521099197104318) (lf 1153049061109858372) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 11745353871) (lf 105563317338136) (lf 11745353871) (lf 11745353871)) (node (lf 93694038668630720082395158) (lf 1008922871206674486) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1728667) (lf 13959806990) (lf 1728667) (lf 1728667)) (lf 3359035)) (node (node (lf 963857191877664914) (lf 7822194192156302082076) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 4228243487) (lf 792714901499109396) (lf 4228243487) (lf 4228243487)) (node (lf 7852564549) (lf 1153029266813255702) (lf 7852564549) (lf 7852564549)) (lf 3539313)) (node (node (lf 10773348923200854310916) (lf 7896017198347805163550) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 57729259986953) (lf 1130537658029604902) (lf 57729259986953) (lf 57729259986953)) (node (lf 202317522337840) (lf 2097360) (lf 202317522337840) (lf 202317522337840)) (lf 783715955963707422))) (node (node (node (lf 13355835527) (lf 139646432993334) (lf 13355835527) (lf 13355835527)) (node (lf 4362477615) (lf 8265105209906579554348) (lf 4362477615) (lf 4362477615)) (node (lf 48934106488855) (lf 8560081958509419560968) (lf 48934106488855) (lf 48934106488855)) (node (lf 3547567) (lf 140753059315816) (lf 3547567) (lf 3547567))) (node (node (lf 7748434236364146507923) (lf 7379481339386699038744) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 499763) (lf 9371909876321398472788) (lf 499763) (lf 499763)) (node (lf 1843423) (lf 129751902257166) (lf 1843423) (lf 1843423)) (lf 3211591)) (node (node (lf 101715094462613) (lf 8264952078723155656732) (lf 101715094462613) (lf 101715094462613)) (node (lf 1441187618913452080) (lf 140747891458070) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 7047274567) (lf 107763280150566) (lf 7047274567) (lf 7047274567)) (lf 3383707)) (node (node (lf 126455045701766) (lf 9371900839435329765406) (lf 126455045701766) (lf 126455045701766)) (node (lf 1044949476249747652) (lf 1130512371275055172) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16443662517) (lf 17181884534) (lf 16443662517) (lf 16443662517)) (lf 1144021518340046878)))) (node (node (node (node (lf 1597575) (lf 783720904101576748) (lf 1597575) (lf 1597575)) (node (lf 97318390292621) (lf 116560312827956) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027382927) (lf 138005219770486) (lf 14027382927) (lf 14027382927)) (node (lf 17249001657) (lf 9002893910262034235440) (lf 17249001657) (lf 17249001657))) (node (node (lf 13624254603) (lf 1008923970718318659) (lf 13624254603) (lf 13624254603)) (node (lf 29140480991253) (lf 9371810776238875213870) (lf 29140480991253) (lf 29140480991253)) (node (lf 48934106603545) (lf 1099008060578234376) (lf 48934106603545) (lf 48934106603545)) (lf 3408159)) (node (node (lf 117108525670533) (lf 7822320290746845429784) (lf 117108525670533) (lf 117108525670533)) (node (lf 2056363) (lf 137997836812296) (lf 2056363) (lf 2056363)) (node (lf 140752589668560) (lf 7305658332095684329492) (lf 140752589668560) (lf 140752589668560)) (lf 3293529)) (node (node (lf 103914386137229) (lf 95668115193886) (lf 103914386137229) (lf 103914386137229)) (node (lf 5704851525) (lf 1269848) (lf 5704851525) (lf 5704851525)) (node (lf 15638241481) (lf 108863999754296) (lf 15638241481) (lf 15638241481)) (lf 1008889885857701912))) (node (node (node (lf 4630814725) (lf 963865988708352046) (lf 4630814725) (lf 4630814725)) (node (lf 61026184060943) (lf 123159530176596) (lf 61026184060943) (lf 61026184060943)) (node (lf 5839167571) (lf 78074452492296) (lf 5839167571) (lf 5839167571)) (node (lf 25502318652) (lf 129756332228664) (lf 25502318652) (lf 25502318652))) (node (node (lf 94567463469188) (lf 6346391613663047041048) (lf 94567463469188) (lf 94567463469188)) (node (lf 6936804533563976614036) (lf 9371810779537410097204) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1558297153620230170) (lf 7305793435686459179020) (lf 1558297153620230170) (lf 1558297153620230170)) (lf 3391789)) (node (node (lf 47832447049751) (lf 94568469331996) (lf 47832447049751) (lf 47832447049751)) (node (lf 12953559197) (lf 1130493675953225742) (lf 12953559197) (lf 12953559197)) (node (lf 1892515) (lf 108861718052886) (lf 1892515) (lf 1892515)) (lf 3260771)) (node (node (lf 999903581552459918) (lf 6641611579735509680158) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 14430052551) (lf 1130511269615927332) (lf 14430052551) (lf 14430052551)) (node (lf 7449927727) (lf 13960265798) (lf 7449927727) (lf 7449927727)) (lf 878307490923020316))) (node (node (node (lf 1543626759) (lf 1144013269854871604) (lf 1543626759) (lf 1543626759)) (node (lf 131404458745999) (lf 954857684640120876) (lf 131404458745999) (lf 131404458745999)) (node (lf 134704470319301) (lf 9127526408) (lf 134704470319301) (lf 134704470319301)) (node (lf 141304358772929) (lf 1044949476047650886) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 3288457225) (lf 123155503644696) (lf 3288457225) (lf 3288457225)) (node (lf 1515577) (lf 1144037459110920246) (lf 1515577) (lf 1515577)) (node (lf 15101305045) (lf 135249460641806) (lf 15101305045) (lf 15101305045)) (lf 3350935)) (node (node (lf 1253401) (lf 6641611578635998052380) (lf 1253401) (lf 1253401)) (node (lf 12953575583) (lf 114359612375060) (lf 12953575583) (lf 12953575583)) (node (lf 16443580645) (lf 140747555405846) (lf 16443580645) (lf 16443580645)) (lf 3342711)) (node (node (lf 125906229502117) (lf 954849988058726430) (lf 125906229502117) (lf 125906229502117)) (node (lf 57730333745161) (lf 891809493645049904) (lf 57730333745161) (lf 57730333745161)) (node (lf 16443662547) (lf 16509747288) (lf 16443662547) (lf 16443662547)) (lf 89620801306654))) (node (node (node (lf 7305658333200028598407) (lf 954870336271843392) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 401453) (lf 7084360467899201519662) (lf 401453) (lf 401453)) (node (lf 103366625961301253300994070) (lf 882780299661443080) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 3326217) (lf 134156257230936) (lf 3326217) (lf 3326217))) (node (node (lf 46732801155093) (lf 9371729699350954491928) (lf 46732801155093) (lf 46732801155093)) (node (lf 516139) (lf 698136016694919176) (lf 516139) (lf 516139)) (node (lf 17114587351) (lf 82473304375316) (lf 17114587351) (lf 17114587351)) (lf 3375433)) (node (node (lf 84122707067016) (lf 963856087936057372) (lf 84122707067016) (lf 84122707067016)) (node (lf 141300197695665) (lf 11141341222) (lf 141300197695665) (lf 141300197695665)) (node (lf 7986798663) (lf 15839051814) (lf 7986798663) (lf 7986798663)) (lf 3539327)) (node (node (lf 11745468587) (lf 95669054717996) (lf 11745468587) (lf 11745468587)) (node (lf 1044949476249731208) (lf 138004548583492) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1103514964915290292) (lf 1153049058962374692) (lf 1103514964915290292) (lf 1103514964915290292)) (lf 12080930868)))) (node (node (node (node (lf 1335443) (lf 954857684640038947) (lf 1335443) (lf 1335443)) (node (lf 103915728511117) (lf 13422362678) (lf 103915728511117) (lf 103915728511117)) (node (lf 13624729743) (lf 138004682096728) (lf 13624729743) (lf 13624729743)) (node (lf 16443580601) (lf 8560181059691454447664) (lf 16443580601) (lf 16443580601))) (node (node (lf 1155085) (lf 1144037459110920259) (lf 1155085) (lf 1155085)) (node (lf 64325255864341) (lf 8265096203806836424750) (lf 64325255864341) (lf 64325255864341)) (node (lf 53332287332425) (lf 936826797213990924) (lf 53332287332425) (lf 53332287332425)) (lf 3522847)) (node (node (lf 7822122132367603810436) (lf 9371954879332323426328) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 4362575925) (lf 1107970729612066824) (lf 4362575925) (lf 4362575925)) (node (lf 827459) (lf 936849887495389204) (lf 827459) (lf 827459)) (lf 3473755)) (node (node (lf 990895282651873428) (lf 116558836432926) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 117111478853765) (lf 1933467) (lf 117111478853765) (lf 117111478853765)) (node (lf 16040943819) (lf 15839199288) (lf 16040943819) (lf 16040943819)) (lf 1144021517937393688))) (node (node (node (lf 13221568645) (lf 98966985687092) (lf 13221568645) (lf 13221568645)) (node (lf 91277957943850287122169894) (lf 139653010145376) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 16309215443) (lf 1153002877594271752) (lf 16309215443) (lf 16309215443)) (node (lf 1720444884563640382) (lf 1153030369411907652) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 3154370575) (lf 7084261376612771282968) (lf 3154370575) (lf 3154370575)) (node (lf 9002857884217955877012) (lf 8265105214304626065460) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 2056413) (lf 140746884317196) (lf 2056413) (lf 2056413)) (lf 3408175)) (node (node (lf 118207768879251) (lf 109961632350236) (lf 118207768879251) (lf 118207768879251)) (node (lf 1564735) (lf 114359612325902) (lf 1564735) (lf 1564735)) (node (lf 1990851) (lf 15838920726) (lf 1990851) (lf 1990851)) (lf 3309929)) (node (node (lf 352291) (lf 7822203200455068467230) (lf 352291) (lf 352291)) (node (lf 14430036103) (lf 138004548321316) (lf 14430036103) (lf 14430036103)) (node (lf 16040943791) (lf 135253218738246) (lf 16040943791) (lf 16040943791)) (lf 963856087936163868))) (node (node (node (lf 4764917767) (lf 109955995164726) (lf 4764917767) (lf 4764917767)) (node (lf 8781505959783715651726) (lf 7379562415175108132908) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 134704470204565) (lf 135249057988616) (lf 134704470204565) (lf 134704470204565)) (node (lf 3260675) (lf 140750776631366) (lf 3260675) (lf 3260675))) (node (node (lf 149536802717704) (lf 774702702415675416) (lf 149536802717704) (lf 149536802717704)) (node (lf 35737953542169) (lf 9371846814931498893376) (lf 35737953542169) (lf 35737953542169)) (node (lf 1826911) (lf 1062946278612533262) (lf 1826911) (lf 1826911)) (lf 3506497)) (node (node (lf 31337759301641) (lf 7822203199355556839452) (lf 31337759301641) (lf 31337759301641)) (node (lf 17114325151) (lf 1130538756333289492) (lf 17114325151) (lf 17114325151)) (node (lf 15906676933) (lf 108862657576996) (lf 15906676933) (lf 15906676933)) (lf 3375485)) (node (node (lf 1368103) (lf 7379562407478526738462) (lf 1368103) (lf 1368103)) (node (lf 110514274869385) (lf 1130511270958104632) (lf 110514274869385) (lf 110514274869385)) (node (lf 16309182643) (lf 17181769832) (lf 16309182643) (lf 16309182643)) (lf 900806791725080606))) (node (node (node (lf 9740205143286557491204) (lf 1008913531800387648) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11879694508) (lf 8264952088618760306734) (lf 11879694508) (lf 11879694508)) (node (lf 103367511432038389123694614) (lf 891787498916200456) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3457297) (lf 1099008067020685416) (lf 3457297) (lf 3457297))) (node (node (lf 99516071190675) (lf 7896017195049270280216) (lf 99516071190675) (lf 99516071190675)) (node (lf 1548467) (lf 16845438984) (lf 1548467) (lf 1548467)) (node (lf 17114587295) (lf 107762072190996) (lf 17114587295) (lf 17114587295)) (lf 3440973)) (node (node (lf 101165338624136) (lf 7822284264148849655836) (lf 101165338624136) (lf 101165338624136)) (node (lf 1153027620231151792) (lf 16845766704) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 16577798375) (lf 101166881374256) (lf 16577798375) (lf 16577798375)) (lf 774702703288090648)) (node (node (lf 15772016811) (lf 117659287601196) (lf 15772016811) (lf 15772016811)) (node (lf 1663115) (lf 138002669551686) (lf 1663115) (lf 1663115)) (node (lf 13798732086116386258998) (lf 891803991590617126) (lf 13798732086116386258998) (lf 13798732086116386258998)) (lf 1597494))))) (node (node (node (node (node (lf 1138821) (lf 14362001475) (lf 1138821) (lf 1138821)) (node (lf 90671650296583557193433100) (lf 116559910174766) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 182523896823820) (lf 1130537660177088582) (lf 182523896823820) (lf 182523896823820)) (node (lf 17114783975) (lf 936849889374437424) (lf 17114783975) (lf 17114783975))) (node (node (lf 109960357789828) (lf 1144024264971190339) (lf 109960357789828) (lf 109960357789828)) (node (lf 3691421747) (lf 963865983540707374) (lf 3691421747) (lf 3691421747)) (node (lf 999917328870719638) (lf 129756331835400) (lf 999917328870719638) (lf 999917328870719638)) (lf 3375389)) (node (node (lf 86321931657349) (lf 1008889885857595416) (lf 86321931657349) (lf 86321931657349)) (node (lf 1564843) (lf 882790748243132424) (lf 1564843) (lf 1564843)) (node (lf 23623114846) (lf 15838904340) (lf 23623114846) (lf 23623114846)) (lf 3391829)) (node (node (lf 1302683) (lf 9371846795140289593372) (lf 1302683) (lf 1302683)) (node (lf 614467) (lf 13288128539) (lf 614467) (lf 614467)) (node (lf 16577781959) (lf 127555160834096) (lf 16577781959) (lf 16577781959)) (lf 864774695634100248))) (node (node (node (lf 1409359877) (lf 1144008871808360492) (lf 1409359877) (lf 1409359877)) (node (lf 8707709976289488486540) (lf 117660629778496) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 999913480043151502) (lf 138004548878440) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 140753999036600) (lf 1044931877553242160) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 237581) (lf 6641530511643681980440) (lf 237581) (lf 237581)) (node (lf 134702322573477) (lf 864790088797044788) (lf 134702322573477) (lf 134702322573477)) (node (lf 12691760790363645214744) (lf 9395961868) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3326245)) (node (node (lf 1237015) (lf 711654506655629340) (lf 1237015) (lf 1237015)) (node (lf 4094074909) (lf 738675560435449868) (lf 4094074909) (lf 4094074909)) (node (lf 1925349) (lf 129752304910356) (lf 1925349) (lf 1925349)) (lf 3408225)) (node (node (lf 10551960965571011592206) (lf 6641602572536254922782) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 8412670170696942895236) (lf 16846340214) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906717868) (lf 13960249412) (lf 15906717868) (lf 15906717868)) (lf 774708756574732316))) (node (node (node (lf 13221666949) (lf 954870335466537012) (lf 13221666949) (lf 13221666949)) (node (lf 97318524477583) (lf 8264925065921484406828) (lf 97318524477583) (lf 97318524477583)) (node (lf 48933972254741) (lf 1153003977105915912) (lf 48933972254741) (lf 48933972254741)) (node (lf 141304358887615) (lf 129755526135876) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 96217938911367) (lf 95667712540696) (lf 96217938911367) (lf 96217938911367)) (node (lf 30239992635415) (lf 1008911876090232886) (lf 30239992635415) (lf 30239992635415)) (node (lf 1826971) (lf 91268994875406) (lf 1826971) (lf 1826971)) (lf 3178809)) (node (node (lf 118208171532423) (lf 774704901438930972) (lf 118208171532423) (lf 118208171532423)) (node (lf 4228309039) (lf 16845537300) (lf 4228309039) (lf 4228309039)) (node (lf 7852597349) (lf 9076590800270807924758) (lf 7852597349) (lf 7852597349)) (lf 3457393)) (node (node (lf 1466531) (lf 7084360459103108497438) (lf 1466531) (lf 1466531)) (node (lf 40136939708425) (lf 891803996086911014) (lf 40136939708425) (lf 40136939708425)) (node (lf 1144045712696983726) (lf 15973613678) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 10940039198))) (node (node (node (lf 13355786375) (lf 123151745310774) (lf 13355786375) (lf 13355786375)) (node (lf 3288719405) (lf 7896161321232462676012) (lf 3288719405) (lf 3288719405)) (node (lf 1098999269653250196) (lf 7305703361494888349704) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3449251) (lf 15839395928) (lf 3449251) (lf 3449251))) (node (node (lf 12013707411) (lf 6641611576436974796824) (lf 12013707411) (lf 12013707411)) (node (lf 12953526425) (lf 9371909865326282195008) (lf 12953526425) (lf 12953526425)) (node (lf 6376054815) (lf 891790797451083790) (lf 6376054815) (lf 6376054815)) (lf 3293509)) (node (node (lf 48932092846101) (lf 7084360458003596869660) (lf 48932092846101) (lf 48932092846101)) (node (lf 1441187619047702584) (lf 1130512368188047382) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 9003074085041038983332) (lf 17181212708) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3506557)) (node (node (lf 95668720124038) (lf 8265042151815214858270) (lf 95668720124038) (lf 95668720124038)) (node (lf 114912455598217) (lf 1130537659237564472) (lf 114912455598217) (lf 114912455598217)) (node (lf 7852433461) (lf 17181818990) (lf 7852433461) (lf 7852433461)) (lf 1008893184392585246)))) (node (node (node (node (lf 1138823) (lf 17046986878) (lf 1138823) (lf 1138823)) (node (lf 11068316684945203691532) (lf 12080037940) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 14027415695) (lf 16846028888) (lf 14027415695) (lf 14027415695)) (node (lf 17249001717) (lf 882802289893998640) (lf 17249001717) (lf 17249001717))) (node (node (lf 1006739467) (lf 1008922877850550356) (lf 1006739467) (lf 1006739467)) (node (lf 1482805) (lf 7822284274044454305838) (lf 1482805) (lf 1482805)) (node (lf 9076798001593970114710) (lf 140746615881736) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3490077)) (node (node (lf 117108257235077) (lf 7896071238244798824472) (lf 117108257235077) (lf 117108257235077)) (node (lf 1466523) (lf 114359612276744) (lf 1466523) (lf 1466523)) (node (lf 1153045214564942032) (lf 7231862348601457147924) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3424599)) (node (node (lf 10478020865789331144716) (lf 9371909845535072895004) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1663171) (lf 1704091) (lf 1663171) (lf 1663171)) (node (lf 1908841) (lf 135251742343216) (lf 1908841) (lf 1908841)) (lf 954846689523949592))) (node (node (node (lf 2483134469) (lf 107214061092910) (lf 2483134469) (lf 2483134469)) (node (lf 61026184060971) (lf 117661166649416) (lf 61026184060971) (lf 61026184060971)) (node (lf 1071978770662473870) (lf 1130538762775740532) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 2056427) (lf 1071986465498316848) (lf 2056427) (lf 2056427))) (node (node (lf 95118293049477) (lf 7822122132363240767512) (lf 95118293049477) (lf 95118293049477)) (node (lf 101716973625493) (lf 7822284277342989189172) (lf 101716973625493) (lf 101716973625493)) (node (lf 778315) (lf 936845488911941644) (lf 778315) (lf 778315)) (lf 3309863)) (node (node (lf 30238650327059) (lf 7895918118056491204636) (lf 30238650327059) (lf 30238650327059)) (node (lf 499741) (lf 1071941932861472780) (lf 499741) (lf 499741)) (node (lf 1925351) (lf 96767089967126) (lf 1925351) (lf 1925351)) (lf 3514795)) (node (node (lf 855771350710796430) (lf 7895981169550786134046) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12027664485213765386246) (lf 1130494776941264932) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 8523735147) (lf 134153572876356) (lf 8523735147) (lf 8523735147)) (lf 85766403702812))) (node (node (node (lf 1543577607) (lf 1008905279020490804) (lf 1543577607) (lf 1543577607)) (node (lf 131403384971407) (lf 8264952087519248678956) (lf 131403384971407) (lf 131403384971407)) (node (lf 12544182333624451366932) (lf 107761266884616) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 9408965512754617893054) (lf 140753327652932) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 783713206178758790) (lf 109961363914776) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 93696104730989123407855638) (lf 1144030862041055286) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 2056395) (lf 9530179598) (lf 2056395) (lf 2056395)) (lf 3391803)) (node (node (lf 963853893275631750) (lf 7895981168451274506268) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 8523341871) (lf 1130504671472320532) (lf 8523341871) (lf 8523341871)) (node (lf 7852564517) (lf 891795195497594902) (lf 7852564517) (lf 7852564517)) (lf 3277173)) (node (node (lf 10773348927598900822020) (lf 8264952079822667284510) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 57730333745221) (lf 1130538757541249062) (lf 57730333745221) (lf 57730333745221)) (node (lf 24696913968) (lf 15570108504) (lf 24696913968) (lf 24696913968)) (lf 878297595452440606))) (node (node (node (lf 11208417415) (lf 139651063988278) (lf 11208417415) (lf 11208417415)) (node (lf 401455) (lf 9371909854331165917228) (lf 401455) (lf 401455)) (node (lf 65426915254295) (lf 9002803816279254106120) (lf 65426915254295) (lf 65426915254295)) (node (lf 3178761) (lf 129757942186072) (lf 3178761) (lf 3178761))) (node (node (lf 1220629) (lf 7822203197156533583896) (lf 1220629) (lf 1220629)) (node (lf 499755) (lf 9371954912317672259668) (lf 499755) (lf 499755)) (node (lf 17114603743) (lf 140747018534926) (lf 17114603743) (lf 17114603743)) (lf 3260743)) (node (node (lf 101715094462601) (lf 9371756723147742019612) (lf 101715094462601) (lf 101715094462601)) (node (lf 141300197744825) (lf 140754333909014) (lf 141300197744825) (lf 141300197744825)) (node (lf 7047274535) (lf 108862791794726) (lf 7047274535) (lf 7047274535)) (lf 3408255)) (node (node (lf 1035923583015338118) (lf 8265105202209998159902) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 936859236700815496) (lf 114362363895876) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16443547861) (lf 7305658340891777351716) (lf 16443547861) (lf 16443547861)) (lf 11544059948)))) (node (node (node (node (lf 1204363) (lf 810742501865848876) (lf 1204363) (lf 1204363)) (node (lf 103915728511141) (lf 123157382692916) (lf 103915728511141) (lf 103915728511141)) (node (lf 16040845521) (lf 138004279394392) (lf 16040845521) (lf 16040845521)) (node (lf 16577798329) (lf 1153029268558086192) (lf 16577798329) (lf 16577798329))) (node (node (lf 11476787339) (lf 1008923977362178134) (lf 11476787339) (lf 11476787339)) (node (lf 64324987412517) (lf 7822320302841473335342) (lf 64324987412517) (lf 64324987412517)) (node (lf 53332287348809) (lf 1153055654153191432) (lf 53332287348809) (lf 53332287348809)) (lf 3440927)) (node (node (lf 117110136348821) (lf 9371900836136794882072) (lf 117110136348821) (lf 117110136348821)) (node (lf 2056347) (lf 138004548091912) (lf 2056347) (lf 2056347)) (node (lf 140752589652176) (lf 936845489448812564) (lf 140752589652176) (lf 140752589652176)) (lf 3359067)) (node (node (lf 121506572181645) (lf 98966650126366) (lf 121506572181645) (lf 121506572181645)) (node (lf 6778691653) (lf 2056280) (lf 6778691653) (lf 6778691653)) (node (lf 128108541542600) (lf 13960151096) (lf 128108541542600) (lf 128108541542600)) (lf 1008913529116033048))) (node (node (node (lf 9463472261) (lf 963877534318641198) (lf 9463472261) (lf 9463472261)) (node (lf 25841409253391) (lf 139652204838996) (lf 25841409253391) (lf 25841409253391)) (node (lf 5704933395) (lf 936826796945555464) (lf 5704933395) (lf 5704933395)) (node (lf 3113020) (lf 129754720829496) (lf 3113020) (lf 3113020))) (node (node (lf 94568470126730) (lf 6420178589958019465240) (lf 94568470126730) (lf 94568470126730)) (node (lf 9002857885867424759972) (lf 7822320306140008218676) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1827037) (lf 891789697939456012) (lf 1827037) (lf 1827037)) (lf 3457325)) (node (node (lf 84023517438318590189256710) (lf 95667980976156) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12685058221) (lf 747682759824424974) (lf 12685058221) (lf 12685058221)) (node (lf 1990891) (lf 13959872534) (lf 1990891) (lf 1990891)) (lf 3309923)) (node (node (lf 8191210140077751713934) (lf 783713200205316126) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 13490512007) (lf 891802896575283236) (lf 13490512007) (lf 13490512007)) (node (lf 8523735087) (lf 13288276038) (lf 8523735087) (lf 8523735087)) (lf 900805692213452828))) (node (node (node (lf 2617368583) (lf 1144021519816441908) (lf 2617368583) (lf 2617368583)) (node (lf 7010555477762724118670) (lf 963864884029079596) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 117112149942421) (lf 127552476479496) (lf 117112149942421) (lf 117112149942421)) (node (lf 17248821441) (lf 140751448621126) (lf 17248821441) (lf 17248821441))) (node (node (lf 3288440841) (lf 139648178307096) (lf 3288440841) (lf 3288440841)) (node (lf 35737953558581) (lf 7822320312737077985344) (lf 35737953558581) (lf 35737953558581)) (node (lf 15101304989) (lf 17181032462) (lf 15101304989) (lf 15101304989)) (lf 3375425)) (node (node (lf 13745439023113) (lf 783712100693688348) (lf 13745439023113) (lf 13745439023113)) (node (lf 17114341567) (lf 137998642118676) (lf 17114341567) (lf 17114341567)) (node (lf 15638241477) (lf 1062977065475440662) (lf 15638241477) (lf 15638241477)) (lf 3449251)) (node (node (lf 810742502000967812) (lf 963857187447685150) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 12101460469257547055112) (lf 114361021718576) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 16443662515) (lf 2097240) (lf 16443662515) (lf 16443662515)) (lf 86865915330590))) (node (node (node (lf 1122313) (lf 963875879145463872) (lf 1122313) (lf 1122313)) (node (lf 532529) (lf 7379508373079091216430) (lf 532529) (lf 532529)) (node (lf 103367511432038939215151126) (lf 1062957273326321672) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3326223) (lf 17181802584) (lf 3326223) (lf 3326223))) (node (node (lf 46732801187861) (lf 810731499434704920) (lf 46732801187861) (lf 46732801187861)) (node (lf 516123) (lf 698139315229851656) (lf 516123) (lf 516123)) (node (lf 14967038111) (lf 1153003977911222292) (lf 14967038111) (lf 14967038111)) (lf 3457353)) (node (node (lf 101165338640532) (lf 1008892084880850972) (lf 101165338640532) (lf 101165338640532)) (node (lf 869299194305118384) (lf 16845684774) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7986798631) (lf 130853024677926) (lf 7986798631) (lf 7986798631)) (lf 702645109250031640)) (node (node (lf 11611234443) (lf 98967589650476) (lf 11611234443) (lf 11611234443)) (node (lf 1663051) (lf 1071964473856475204) (lf 1663051) (lf 1663051)) (node (lf 2023543) (lf 6789194543922755797030) (lf 2023543) (lf 2023543)) (lf 13087703092)))) (node (node (node (node (lf 1597587) (lf 963864884029186092) (lf 1597587) (lf 1597587)) (node (lf 130304007577741) (lf 15033172022) (lf 130304007577741) (lf 130304007577741)) (node (lf 16040681615) (lf 138005084799064) (lf 16040681615) (lf 16040681615)) (node (lf 17248886969) (lf 9002902917461288992816) (lf 17248886969) (lf 17248886969))) (node (node (lf 106507) (lf 5829873772398985314328) (lf 106507) (lf 106507)) (node (lf 64324987297813) (lf 9371900848231422787630) (lf 64324987297813) (lf 64324987297813)) (node (lf 53332287332377) (lf 81373255860236) (lf 53332287332377) (lf 53332287332377)) (lf 3178789)) (node (node (lf 7822230220957885309074) (lf 86871887822876) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 4362575917) (lf 1130538755527983112) (lf 4362575917) (lf 4362575917)) (node (lf 942183) (lf 828743701202665492) (lf 942183) (lf 942183)) (lf 3490139)) (node (node (lf 990895282651873420) (lf 117658348077086) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 125907571875973) (lf 2056428) (lf 125907571875973) (lf 125907571875973)) (node (lf 16040943787) (lf 130854232637496) (lf 16040943787) (lf 16040943787)) (lf 711654507528044572))) (node (node (node (lf 10000375941) (lf 864790088797028387) (lf 10000375941) (lf 10000375941)) (node (lf 91277957943850287122169870) (lf 6641611587432091074604) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14430134419) (lf 82472499068936) (lf 14430134419) (lf 14430134419)) (node (lf 1720444884563509310) (lf 114362363347012) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 9961448981879698046982) (lf 7822131139562495524888) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 9002857885867424645268) (lf 9371954894725486215220) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1810587) (lf 1062977064804352012) (lf 1810587) (lf 1810587)) (lf 3457327)) (node (node (lf 87421443301511) (lf 116558702215196) (lf 87421443301511) (lf 87421443301511)) (node (lf 4362592311) (lf 137998239465486) (lf 4362592311) (lf 4362592311)) (node (lf 1990819) (lf 135249997512726) (lf 1990819) (lf 1990819)) (lf 3342697)) (node (node (lf 417827) (lf 7895990176750040891422) (lf 417827) (lf 417827)) (node (lf 8486466154191170060422) (lf 1071946881670430756) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 17114718439) (lf 17181491270) (lf 17114718439) (lf 17114718439)) (lf 1008892084880957468))) (node (node (node (lf 4765048839) (lf 116559171977270) (lf 4765048839) (lf 4765048839)) (node (lf 8781505959783715618958) (lf 7822284272944942678060) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1098999269653364932) (lf 17180983304) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3285391) (lf 1062977068696666182) (lf 3285391) (lf 3285391))) (node (node (lf 149536802701320) (lf 7084324427007554584600) (lf 149536802701320) (lf 149536802701320)) (node (lf 1405154423445291032) (lf 7896161332227578953792) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 6510338135) (lf 7305793436785970806798) (lf 6510338135) (lf 6510338135)) (lf 3522881)) (node (node (lf 48929945346057) (lf 7895990175650529263644) (lf 48929945346057) (lf 48929945346057)) (node (lf 1144019871287591070) (lf 10066550806) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 15906676901) (lf 13959987236) (lf 15906676901) (lf 15906676901)) (lf 3391869)) (node (node (lf 10847144907794593103878) (lf 7822284265248361283614) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 128107132035271) (lf 1130512370469748792) (lf 128107132035271) (lf 128107132035271)) (node (lf 9224480056519836713138) (lf 16376496244) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 954849988058832926))) (node (node (node (lf 110511187370119) (lf 1144019866924638272) (lf 110511187370119) (lf 110511187370119)) (node (lf 105564995961004) (lf 9371756733043346669614) (lf 105564995961004) (lf 105564995961004)) (node (lf 118211661586583) (lf 1062958372837965832) (lf 118211661586583) (lf 118211661586583)) (node (lf 3522833) (lf 1153055660595642472) (lf 3522833) (lf 3522833))) (node (node (lf 117108257235091) (lf 8264952076524132401176) (lf 117108257235091) (lf 117108257235091)) (node (lf 1548459) (lf 1130493675550572552) (lf 1548459) (lf 1548459)) (node (lf 1843297) (lf 108861583835156) (lf 1843297) (lf 1843297)) (lf 3457357)) (node (node (lf 237595) (lf 7896071240443822080028) (lf 237595) (lf 237595)) (node (lf 1153027620231119024) (lf 16845832248) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15638257863) (lf 107763951239216) (lf 15638257863) (lf 15638257863)) (lf 783715955561054232)) (node (node (lf 8633859947400709554314) (lf 123156845821996) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5033730061) (lf 138001997561926) (lf 5033730061) (lf 5033730061)) (node (lf 13798700558169410289718) (lf 8560181054193896308774) (lf 13798700558169410289718) (lf 13798700558169410289718)) (lf 12886237248))))))
set_option maxRecDepth 524288 in
private def p27064 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xac2464ff3837615dc16581e09fe306ec2bc81e09fdf16047944fed8462077a7f5c6751fd31b543798f829fcf0e142ba846b07653f261ae84fd1e811d6639e85908d531aa47e4421d8eb219bc03e4215843a085418c4fe59dda1bb27f1c7230d5d3f862c88fdf9ebe1ce27eec23303bd12361c1854d088a0e6a245c48b098212327edc43b09113f662e985610a853f5e223839a9d5f0e2c7574fd585963f227e9cfb300a63f4639e8fcf80fa19ce39186729f9b161c03383be9f9700dc7cf4f5583723d527e4c1bb1f853f1e004800502913f16002814a9ef706ec0ef8f7b00f93f0e2b7805b03c11a1635682fd8e821a1215fc60902990aee15f82fd05753f0627983b509093efe26a8fbd89d61442775c0731dd53eee0a084f709113bc608584d908c533ee1ad8ef098b70c8c1968a4a82a3054467d81651b3105460b181691a0505360a880110299312661c8c5b053e31222d5c0e50235169e26a85108a4f16ac29385a69f7302a47a5820d1f6f1d9435bc7490d6d3ed621684250132033a35cc6e10d713ece2b685909f63115c26941b586020bec27881b49f5f030c0104fad8a4a149c2e34fab8cae14527d4c6d50e7d3e9e2b7805f0b22196e32d87389f4b03940904fa38122033a7d0c4f309a53e7e04880b49ed30be47b4875c83df070c2c481ee9e7f0d4c79f4517896e145a7cec4ed0a22145e25d8424836713ec0d945158a2e12dc28a4f9b8eea1b4e17c86e10da53e6616787710d8b1d5c36243a9871615841d484d908ba0db27cbc223045607dc0594ef386b23bca0cfc185033d191e3238f9586a6171a7c9c4f10a213e4604880b29f1f062c0c280b29f1b07140fb80209f170b0c0f04f8986a60dda7c3c66f0cb7196c37583b09f0b004c2a14f838af20ec61c283b08497092c32385c69f030e1402f83b29eff1a8c3a7c7410e9d3df6023811c9ef73aac3374f7989da109a7bbc75b0ce13dd675587389ee71bac3ac866e9ee307d412b4f6f97ce0a645ad4f6d889a1d8c384c7570e113dae2e280cf084d3da63b686cc8ebf0d041b246658ebe19947b3c7270a093d9619186329ec70e141d64f618d3e3d7e3ac86ea9ebb0b0c50e41cd837207327adc06301093d6619486328bab18b42ea4f5789da14422eac5d509a53d5614c854b0062073a363c549079e1642354c2df0d521d643634f5383ea025c0674f51994a034c66640b989fa0d7432640b7816e001c05c4f459e8a14127a7c181069204a40d44f4d86821c4a7a5c32d0c6d3d2619184df1e8f141c7a2c3691e871cb439786dc9e83061c0d9438189de0e0279fc1f504f209721c0c62b0caa04961ab864c823f047c004812486ff070401d85630562076a046c38105f60dfa045c08d000a022a79ec06301153cee02383a29e73025405a4f378a0e3cd63208f339d261c92768c2791da13cc61ad864e9e5f155c1d04f2d8ab2165a795c54b03993ca60e181ec9e4f115422c84d283d7070c2c081ea9e4b0e341ef857f077d1c4e19183688d931a84364465f8cbe1c4c2534f23840209fa790c0e5029d193e315864e8d971d043654d6f9e42035c0288053009a012c6658d811ade091c0f3c1c303cd3c86028804d1e4235c420a8cc69e43012c0e18eea9e3f0e2c1d44f1d8716070402480209e3715741d04f179e2e164278cc40b082211fc2694b4396862d042694f178d421cea78ac56500920e92373c7230dcd3c4e38886a18eb61a82788c2d711911a9e22389148cc7039c18c42458cc61a9a04dc18b01350906122824106311c3e3a087128d271c3c3494f0f882a104c12e466d8d3a141c33687309dfb3bf43494f0d8b5a0972785c7250a0d3c2631581ef0b0a16243274f078b1207b2782c1c303dd3c0e07481489e0303940a44e8f89ae3a3a77fc33b03393bf63b687249df704540818020821f03fc08780209df303340fa825c833b13640ce4ef78832108c6da4ef59dca141a779c4fb030e03340da4ef18c5613e42e2864c9ddf070c2c581ee9dc7061477146838e821a0a776c75b0dc53bae2c581ec9dd31c94385c76d0e153b9e34487268d6b1d8435a4ee59d361c9a387c76d0eb9199e333870e9dc70cd40cf4ee18dce1c8c3524edf894e1b8c3ad87109dbb1b8c3ad873a9db716642d2476b8ed6172a360c6c10eae1d8a76cc1f504b13b5e33587668ed71dac3b687428e8f3b543b285cb0cd319a43a34ed5865618da769ce930eb93b4619983769d230b847484ecf861a0982766c1c5038e0c62765c0bb04c13ac619f8eb09d933adc1b34ec78cd219f406d4ec58db21a263b086889d873adc1b24ec1818e06d275fc38f0722134a75ec43508ed3a7674e85ce9d7709dc1b44eb983ea0cdc18c419182fe064275bce9b0db13ad619c810906d93ace0cf819b06720482758c287059d3abe2b083a69d5b1a7c755c7590d513aa63ba83650dbf19b436f46bf8e921afa753c23f0e861aee3b686ba9d4b03940104ea3830e06d2750c43b08c53a7e2e586371d3b1d1474dc7610ebd3a6636b8e978eda1a4a74ac7730d371cbc34d4e938eda1daa748c33106ed3a3e19d819e8d1f0d04190817f04ca0da405286dd032619ae335868e9d1b05fc05281931d17036c744c6890ec219ea0cec185021606721b6c18503390dae1b682eb06d53a1e0bf832103213a160c084e3068606a2741c3fb0849) (q (ReplayFast.packedGroup 6 0x3b285fc0651fdd42f62ac81d8a1771a8439d8fb29f4310ec7d050b98982144285bc0350aa242d414c82458dd209140e750b5888e0e6a859c063010542c60b58082a15f018c04350ad8aa20734770839aa15715940ed50a986660ddc853c307044d42961f58596a14700f41f38086a14315940ec465fa03e11b432f86eea13f018c0b78082a13b3d542a58f16a13713cc24250998d42073a84bc4fb1e81425634186a2a12700f41f48086a1230f84043508f80c2020a835c56f20d540c601a839b039e110c818508d8af2017c1198fd89f73094c7dc5079a0f23d8a80fc05d203d422e28286810e4d42262a9901288bb117478f50878a5e168a842c35506f9420e2f9845ea1031304230507f845a09f283ec28f05d141ee1ba8280a0f31c3c377500980b6402283bc21f0a4d12ae25586e082730b2c2378138a0eb1354230507389fe1962838cf5f1f0541be2b683b10a923f82836c4fd1d4541ae2a48590a0d315240f0473f8a9a0e6a33bc6770e7d419e01e905ca0cb0cd41b6506386aa06ba7f4c2c11fd1418614480eca0bf00dc043505d8aae0e9282dc4c30a2141661d283a30ac2118a82bc4f10361415622e8eaea0a7019c784505189fa06da5dbcbb71772134a827c4fb036141362a98596a097018c0a750498012053a80ec0572039411e2b781de8b07160c1df45d38c52174c313503780b240da7eccfd91f0541162ae83a4a08713042648426a083195c04650379f0615e41188fd8a05713c475150198ca214527fcc4d703353fb626084629fb31bcc35881de8d0b3d5c27686849fa709247dcc5851e093dee27d835d1d45000e34180029e6f13ec7514f2b8b160efa784c57f077d3b0675f902a9d670e2c7fc4eb180a23dea746c3cd1fa51db60c28eb28ec30cac74647118ade1c42375c05f0dd51d5e1968fb88ea7070c7844749865a08323a0c3c920311cde2bd85968e6b0b0c79b472f80a23fb2396c38b1fb11c8e0dc8f2a834b06040d241ab830206aa0e5c1b9039507460dc81d0839f06e40e7419382fe064a0c7c17f031d1c8616b8eb0835b06040d641a9830206a20d3c181034d078e0dd81e287670e141d941df8376077a38fc3591d811b861e790368d3b1b8434e46918dc21a4233fc6e10cfd1b3e39786ce8e031cbc39646d58e5e1c0233bc6d50ced19d636a86748cc31c8c33047158e461c52378c7230de11bfe3a486fe8def1d2437b467d8e9219f2071c75701c51a063b086808cbb1d8432e46fb8ec21bea368c76d0da11b0e3b686c28e3b1d043a945238e6e148a38dc7350a4512d639084b48e331c6c25a47178e3a12d2368c71709691b3e38f84b48d031c6425a42f98da20be232ec6cf05f1038e34080e28007197400146618cc2000a7fbc1851fed400602c90009f27135c7c94fcd871a3f327fec3cb1ff93e0e02f8f829e770e2c79d4ed186a63b42092c62b02493c6e1c58f1a9e5f0e2c797503f80de3ca2747c1851d1d03b60c480ec8bbf18b42ef41ff838a07fa324c62b0c91192e315864a8c9b18ac3264199830a06620cdc185033506860c281a083b707040ed41d9838207621d1c38b0745168631785a0877f0e341df428d838e0a32220c3910881075e0e081d68363061c0d841b7830e06da0d7c187035d40f61978634874b0e2c1d243a187160e82783c06f1e0d404627c9010a01b161c806503b80de3fba123c06b048d02e631580b89ddf01cc7774f1587163c521d6c56d070a3f841d65039887612127e1c13b00411b1e1e786c6811305bc0444f3d82de3cf20f0c56f03763dd40f0422b87fa134a112c22505fe08aa342c4bb085504e602d81bb02721a147e14fd7879e3f5a81bc0331fad40d625b84bb084d40ce2ae900483db01940e1858503d940c614781209e63019478346b18daa1ac276ec4f51e61196e2b6865a8d8f00cc3638edd1fad1c463888f759eea1642817c4c9091d07a60e1858903d13c1e0e18f068e0f1d843834fd7870615247eb502d88d628ba7d4c0510b223ea4811501f870a407a815c5d509a603ac2204fb189f2134a22dc45b1f6140a60dd823903bd0e6e1c1839aa04f06ec0f05009837615bc8044f878ada3e1a0f7c06f03dd40962b683b0a047009c0b2807ca0430314010501f88da0eca7eec1bb1fb940762b78feca037025426950198a8e3eca80bc59b09a540562ad90138b32168a7d4cfa90ce940462e28f30827303840ad8138a01f05c480544218842134a806c38d00e2120c1df4ff9808e0e9279bc0511ff110b62708f36885310a4261842c8d9b1db436682f89fdb06ec7f646eb88da1baa7f8c5531db50ebe1c283ae8dd70e142bc86eb05823fc27f4c05f1fd23fc2775c1c31dd53fe62bb87110ba217fc7fc86b088cf05ac044446588ca12e4233500380be400a7f4cfe90d61402e01c8088874f0e2c1d346eb8dd60eca7fbc4d903351d6e26484c309091b8e371875b00be3fda804c2c103c1401e2648484a00b0e2c02183a4a0073f9c37587109fd7014c7c5cfeb00f91c460dd8f8a89571b8c223875b0e2212aa0d9c1b31f45091e12381ea9fc714cc29a80208dd73f8c378421d843a1baa800c57107613ffe30185429ffb014c7f34ffb87b6165a7fcc6d50ea91cce3ad87330a453fde3768f829f1715dc7c54f7782da3c82300c6890d2917f67bb86e28a3f180428f85fc9feb) (ReplayFast.packedGroup 6 0x3c5287ecef50c6d3b967728636965b011459650db8b02413284ac3ed010d3fee30884889faf018c0a44f1d80762cb2599c55321992cb610d91788bfb17f48114b298ac6436a593c54f053e4252592c313060206140c580b3016e01041114b23878e0ec258ec4e903552c6674c836696271adc36d4003800603e2585c7250a052c1e304848495ef057c23690fc8b5302ac5bd8b2501a6035c599806115f502ae5ce85a9171e02ac102c55d007a0f9c1d240ab971e2dec189830106122bdc0e081c304421fbc0558205160e475420c8258960f070c5948309239e2c8c11887f2815706143d181c101562c9a57bc5a9160e00e40118af716f6475c5928b83168a438435286e71fae2e52583c18b03120084580cb9d0a7214ac2d14af797322e3c2d48b9d09a20c4c26383090aa60fac2cb857b0b0215fc12c91d5085d2bd61f1859695e730341e88bee953715fc7fd45a9965a2e648f28b7b06260c048f4822123d62bcc2d483130612034c57a91d51e5209622d4cb190316062478e8313061216042bf857d0b522c0412c804504662bdc58e8b0b160e131c25f84cd16261214230844708d62a6a8f7c3c123db154c8438596a3d72dec06b8b24a3d3149c5ce51e5973a16648f291e90aa616928f4cb2d1731479e23491e0a3cb2e742cc8301062608848f1c55f0b452fae20991e307a60f345f551e396160f145834b0f961e0f4c5f74bf78b922fda601c5c918052cbe2e48b7a965b2dec57d85c923ca2cbc59691e2a3cb2dec06b8afaa3c7035406b8b2297d7104c5f551e180a60eca8efc56b0b2147760298fe2a3b711ac4454fe382d201f22d4c18903163f8a297c52f0b5147661618a0e965b106459651d780762dc2609c415182547560c58187019d474e1a18366a3a315742ad845e8b3b18bc2ce84d2a39f07140e182568133136404c809109a60c0c0cf51cd828a051c01051cb89be138457351c989ee05040d851c789ee05047a051c5a372470e7738506a383036c33fc67f0e6146fe26484c30911084677e850484170844177820aa37b3a4c74b8351230606ac2d691bb817610ba817c4f3205e10ba8dcc32b014a064a8dbc4e109c62792228c435092a11428dac2691c5f16dc71751b382120aea29bc5370be946c627983bd085d46be1ad825f8c1213d4325425b84be0c1c12d51ad89e604f424451ab82163fda8bdc33922f546a63049010a34f19947a55151a2a218da8d2c10b08c1468e0a1817aa343135c75a519f8ee218fa8cec3570caa46228cdc09d033146660f982670ead465e21f80eca32b0d4c13e51938072021a8c8c6572225463e1a98335231b0b9c8c6516985ce45a28c6c65706f5462e1319040a3130cc4170837aa30f01ac0f351859dd610a28add15b0ec5460e1a884e90c8146062778512a2ff16b474f517d87fa026a8bdc109033145e62af81d8a1e307cc878517780de3c02786c0bb1e1945d636686b3041145ce171837aa2e313e4092516f815210128b6c4d5222545ae3298cfaa2d30cd41bd516783e609a4106516589de19442895163850e45862f382a0a2bf0d9436c915d9d363d2a8adc70908a145662f0903ca2af0d1431f504185ce41028aac329224f179c31a47458ed6172c25791270e89454e2db8640a2a31b3c3b3514f86ca453675b8636a2971b54200514989ae3a3c1b6803f015a03ec01042a186520a8431a514785ce0dda8a2d13f044144b626b912ca2870d5c329833322830b9c1bd513f8abe076a89ec32f0c6d44ee08482b8a27319a42e6511d866609e488e51378876121a89ac2e7011944ce08882b8a26316dc3b5512f89ae195c896c4ed0a2544ae1ab865306f944a60388f008ed71dac32051278df61012892c3510c7e3a540d546c181e20642150c6c10541448e1868222a24312bc202511f822e0db288ec35306f9446e26b9064a23317e431f51178cae444288ac2870d99444e27585128e2f1c5c200418f81ee063a888c4d50a25443e0c7910d8dfe1a3236ac6d50ecd442e3b286ff08094426110910783f2168a882c46308be440e0239044a203135c77150ff89ae067a87ec051079615e403e8f73076543262a890c8a1f7059c22380331dbe0e6a87cc55900760762829c3e320a53b86867829b0d91123601a90cf1dc21232759c5571d653a960348ea481cf039c14646bf9ade01f217cc23f0d7e0be287bc027204617f47eb473f88961cfa7dcc06b1f7143d6339873d21e715bc2c850f18d9a1acc10650ef804e0f4485a50ed80820762875c6cd0eba18ca874c37106313fee2ab8ffaa1b3159486c50d3808a434a818c5512061439e27b8ea28baf175c14642b3808a158c15981daa1cb1c3423950e380860e8a870c54b2191167e2b280491e3d07fe2cf81fea1bf00ac03e50dd81ca0abc09050db8562076a86cc049074d425684a81ce8eb319cc3ac50d78472411a86ac5512169432e2ab83e52009415602390548e2f1bfc38b44218aae432a20ec41d08413f762b98fdca1a71564868c2af03b5433e14d854f039d43362bf8596a15b073c364c6c905bd425684a80f88557111c85642a38ae6077a120c2c11439075e0eb8f290a4a076c151824103cd075e10b82ab03ad432e1ed83a4a19300bc10281cca18f00cc14c81cea18b016c1609026a17700d41e290bb039d426684c873aa18712dc24450c1827a))) (q (q (ReplayFast.packedGroup 6 0x2f41a69204a4db3b5c81e526ba37225da934c1d31f21499e7d180051f3d499626d84d2a4c704040898020a4c30d0c8dc925f9d8a0da274cce9906d149768508464a4b73a640d5521d8256487292cc3410686270292bd1cd1e811d4e3a9806b20d9481e903924ea4ab0c8c31b87690dbe3d348fe8a46a49f0c8c13b922f23f549260f88318a47309dc9005207a49e28f49039213249209dc67d90110c1e184c77992590506181c76e835b24ae48fc929925500fe0edc91c5259a49233ec30782830c0e0d6c0ec5257857e35f46c28d2f02c2241c461c919026a230a92ac30d05fe0ada060c0c10041494e296852b061a0bfc0fd82b9056e011407e802083b348fc18682ff03b149464838ad102562762927c5c51479177e14585de83b30adc15c804503b1493691e924aa49317141919247247a4922925c323249318dc3b486df1d75491e1ad921703ea033486392459e0e098276ec6091db916861fd85a0858f0a24010423b84760b1c0d2524384e227fa920c4c9084948fe12c923704b948d61b69235033d48f61a1833f13b148ee1358271148d42f602090bca45f0d049175239a1420fc291bc06b1e5148d601f80b4a467067c1b6803f1f3d48c613891fc9ea33d446c1522f867e2a22916c0bd035548ae09a81a4a45347bc15e522786323b340fc8542a44b2dd44a052239d320d8a910c017029d487e1358a0aa43b125469c5213a42628a290dc27f1b2148668a6836aa42f13f41ae864ea42b045c0d0521385aa484613b836b0db2483e74d91e8a41b17042a1520b84d63d32823c4d9208d48268a68f4ca40f2acc13b83230c6e1da436f8369067e2aa2902c4e70355480e3448b74a4030a046c851ffa3e626428fec3231e961d5c3b482f50dbe0da28fdd14d06d1447e19c911ea3f304d48fbc4e703513a7674e8636a3eb044423251f39daa3b5c8dc51f19d3618da8f7c30d045147ae1528228a3d30c8c31b51e5844a08a40fa8280a3bb178431a51d7815208328eac33906d946b6279842aa2ef0ed424542d3878a0b4a07cc03101f113461e884d08133061404c4fe380a23f8a8a9c3cb23b943de1e790f6a177154485d44ab879e12aa834c3cf20d141be1e2906ea27715841d05125869e454a7b0c4d91ec12fae26f8bea961f153c5874b2380a62c8a86bc43f235942d627491248d830ce489d46bf864e1b02012c0250d7d060e02890d6806700cc85a40e38306038a812c4e920493f661a58fd895b713e456d4b4180ce2d027fac3d11fe91cfe019873ea29305b48bb5123865a18e288fc4d9223d44661aa902a8e3f061c38f50d5866a0672863c4fb1f1d11762b0845ca1430124850506787d2419a795c0731e5542261a88e971d264222846c355238d42262749025035217dc0938488a0a33c548198220a08f0db40cf80911df540c608a81a0a04b0d4431f502381e63ffe19781909fb3139488c4fcf89d23a5c74981a9058a18fa7c7c359019a06da7c2c4e10a093d8608b85f308c5304e19d91488593137c282402d9d26190431e84b105921b32001c08f005a000a606c4e7025606a23b0c2750ec1300e2718507085a1c942d68e971e7e02ec0d54bf78a0a2fbe799863e97d7124475e4bd789fa0d743254bc7866e448c15b4adb8b7e181c3244ad986ae2f1c56d865115b20d5c5e3918115b52b661ab8bc715b613bc1ad8a8d06ba277405e833d0972135c4bd80a7065e064c3438e9703560694273812715b218242444bd58d221da431b4bd38ca213bc304864896e32dc42154bc786ba0d5c4ee833d06b62a345dfc0bd1763138c5ccc66d03552e262dc854296f70cbc0c94b75814e064a5b8cfa300da10925aac6071ffd0bce1ae905085a700ac2a48e8d0ada15247d9802b0e761ce47768f5f073612548f042d185a60bcc1684b458052152c74640f988920a7c07c4b4380a2411a5a0c3e120bd2cf677686a120611176023845c96730f8c8334b37806a15441cd4b2f80c603940b5814e961f0a7c0e745a985820782129c2530b522bea579cb83172a0f0c5c445a98b522bcc7c742458aa200d41224af3800a00dc05546a780be1a9a122c73f053e0912263c0350aa207321d8c5530b45094e1298f8f0b510c4e00a8f8484a7094c5bd42ab897e058c7e786a484a7061400280ab008600fc5ce825306260ec405b82010082008c5ca8b4516e20aac5c143b18b020f04826431387622e741299089000a0c4c06a8b3687630ec45ce825323de422426346a78af23f62263c1dd000a0c4c06a8b39211a2d02189c313061209648ea43b1800a02ac1298b9d098e0ec401f804317de2d540218af300a2010401186a70ce23bb46af90d518191a9e8118c0c89a3059435344c79dd62dd225fc551218d0ec62bf83df2099094e03b8b9d0b52094c1e0903317a62e641e98b0f17d62fda129cb9904a62dec25f80d5076112fe211841317ae035459e43b1965e134426384bf099a304c5a142538b520ec412980231f1d094e0c2818b01662ec402080050402094c350872316e1094e12986ed204a2e22129c18b030e014c028804d178e2ce412980ce9763061405b43b18b522efc5ea80531f1e008c2b6818500822ec405b820107612efe0c28c0300a615b42e48f8f016e008c0208201177e0ec63918f610761473e2ae85a297b30f648224bd397b20f4c5e9517987b2) (ReplayFast.packedGroup 6 0x32ba92ac4fb1d7e4a7a91dc31f06d10296052923b04de49b4063826f14c648261919208a477031c5238275014a495454940a5814a194c91d423b865a18dc3b286ff0cfa1d7474b827501521d5c202852701be0bd42578d9d02ba06a2052c0a5247608ec32c835506724cd41bb52c79f3e0662942c769250a1b7c9978ac6a50b1d743b48e930dbe3f649978ae4822f17cc26c8116a1db4cf487682b48477031c99192cb258e07cc9908267065a4a144f9823b25b94a1619681f304ce16dc94292dca5972a944e080c726460cb405292cb09e64d0499f9343a3e21a529a0ceb50c6e12e4844875ca67f270455288f325622a227dbcf4b1f6e4cca99ec2b50ac60ae299dc5271b11123e2fb848ea54313ec95053398672044c15d804103314cde038814e8c7308347db8638a477031c99b921b0d1b48ec3468a92822f045c7505337811a4cd6063827ca6474c8c52353338152082a998c4a1072a11342598400a65b07cc916468d84d6099c53140a58d1a02944c08961018e25448fec26723f94a161a786bb25091a36198932d0d194cbe1a28368a50301a40a44105820a0ae2052d281014a031c4ff5281818e4a02996c35725a102960f9826701494cae1ab93298ca64622346c0c725021a341aa8331263d4c9e32c8d90a64b0d54751522d865a448c7db91d68e930d1c1a78ad484773a5c11d922d15a91a36063932304de25dc3468e9513211a360f980a5814a46e434686b70e914c8e5388e9513611c7e38f8a58a6430d341a789f2a63f09f41bb51bb8df619f420280db07ee46ea98ecec506cd4c6e2198dcc8e8b09bc1a785b70e893a2674480dea6333e8c0028f90a62f09dc51453159dd610ba989c13f209d4c4605d80daa61f45f42e1802103ca098296ac1c925a94c3610c82b4a61701840328256a613170c7948256854f0c341538222a43f487c51453079e3e167c0218220a5fb0d541bd52c38b0a171a5c4cb892561031e96180c706a64bf2982c4c3260702b404d52c5865e2dd2063c0c725864b141ab8a28a6033ebc82752c5818e4b1451445df887a18142f685dea58b4b0c1aa92c4a5ff043404352c3a5864bf60638a28a5f702e430a9216a51f0d44274928f23054be64d08a1f147217e485a52c385c64b0a97bc42309154b0e76880c7258628a297ac3951c7d4bce0ad8c3ca5e313ec977cf4100d23a8a961c2e325854bb619b8113015e0662975c08325ca00e40cc52e98eba4b9e7498fd89b1735a466482391b154b9601b8082a5c73ebc0d752e1896e12ec21752df865e4b763ae8636a5b73d4c7d18226a5af0ed42798424a587031c96192d6a5b300dc04252d7866e0ddc514524189e64902961d2c305c60a0296ac0ef05694b4e00380cea5870a0496192d2a58f4b1c54450b39f8e42ca969c337258a4b46329837aa59f110426952cd8892000a5c4c69b0ee6409256dc4f915b62e2432652cb95122a8455289c12593139c1a88fd9026a4a3a963c9d915aa3a561a68e94a58b282c50f89a1147a0d1c74a52c394160a0419b837b2586287a912c32f031a2f5491252c3868e098c3298a3d254b16dc3b5c76b1d3e172c26e82ef0e863a8c35d92a4a583074c15d529989f63d0494c8ea2a57f0cbc8f852bd806e088295dc35706f54ae618c80691ea507b612e81ed04ad4ade0328f289d2b16dc9168e952305031e1b080c6a56b139489240c7818e4aac9084ebd892a3af2959c129059d485626c9214a56313a47a752afa086121a0f4c1e91dde079c037848aa55b0cfc16d8366a5534aa40a752ab91aa0b6c50f4f7f9efe17a2954c28901ca0ad2953c289056d4a9605d823ea547022c62f52a1860a0a2494fcfaf1d454a760a08176a53717cc08882baa3df0cdc8f782b4a53304ec7d741fd83fa1682920d241090d0fbe1da83eea4bf497c5ba5279a02248fc2c48258a4ef03bc0c8526b8bc249c23a9c35d09fa1d4a930c307045108ee05e823aa4a70c845ba40c785ca031a927c4b9090d0766030806902e9031e13b832325160764063924f050628f41ad8cfb0b8a404430786070d820c3491f4977936247cc49841d9818e09dc927832303b218ec1a2865906d21b5c36c8e930d1249ac7ec927910d2368c7e7927683b328f492780c7050633ec2e290110c1e0764930471fa3e625da0ecc4fd06b6485c38f860703b2494c91f529786d21b6474d8634a52b3bac245529382860ee42455291872a1022947ce95035149e693c898ca4c3490c19189ff128249844d042c7838e0b1a91ec2772519031e13b928d018d3c368c18f0d163921a60a090c6818f28f413b924f24fa0cfc191923d10ca21a48bf80c6a48f1714923528d86464a2e1a291faa51318bc0fc8318a50f0cdc0ea85f1056d08ee0c08e970d7608ec366522d89d248b2942c02d04793f0e09f8fc2a50701840435281948e47cc4b0527f83e6082293ec32323f549ee92f8190a0db0d7405d906c9d8f07542f882ba8d333b1c34c5279a37229b293bc9b1237224c2935d26b14b13ebe0648faea15f05f485781769de310ec7785207a40e28a293ac34d035549ce5318275152649b60f98756a043032c8104eb983120a2475c5245865e49b40c841b78b2a17c431240c7830e0d743158eb9051207d427e80b9242e183c93880c1248a06da060c0c7018149c60e9810d057549be0e482b4a40b)) (q (ReplayFast.packedGroup 6 0x4b4430091f88bd700440028122846f0d340c08236852717ac921420984120a4c8ba4537865243e2149c6b705261d947ac42cd821e05f204bc09725650afe87c9124846f3a5c36186cd034a08dc166423d8b6e13a40c08287069609a49b781f30ede1a5435e864303520b2c11e40e9814a03a214ac5370b4503a614a82bf262e03a41ad920081d30afc98b80e9052a28a44d08a17063a0d0c50f82d706c61b5c74b91f904be28e215fc29506ae13e4325922505ce0a54074825f057e3504461c8c324a14dae1948e9e855700ac15552bb89b2067a912c295244a0cd495d5335a6d64e1c2a152d380c24b4c0425281a7124a02461d335118503a691280e925664c5c6c84cc9943e285c16b8a2885f31364230424d83e60be2074ccc904c60a5405c85ad06ba13f491281850c564e341268f7b1e820cec0748ecd271e3ebc9c8c0af020e06629c7d37910f94e3614a835d09fa4894315938d25de3d04074835d04be053a074c33b030a03a4072821503314e36664824d0529332614a9225066a4bf4171809797ae0cd497e835d09fa3d049778f7b01720614315930d0632025c10a819904be3dda650cca118960344664538b8076020a9c4c0170022033a9c3c3130036033a9c2c42308320fb29c1c5610be94d8e27c841302490936126827ea61b03a42edc5db0519063e193818e9d533aa47ec530986460b5c8aa8eb70ebd4a16084930d22f544ce2f99132a4af04d47cc51fb828601840bd519589ee495a0eec12903b90a5651e80a5142e0a5498b91fb232a4c5c4f1935b06520d44274875d1d2e3a4c0d480c7204a460c09380bb0bee16b49428ac7205e0b2c77583b508663802952c1270bee02ec2d691bf163947ee1a2831d23f540c626c833b015e40c2906c2e91b45465698b8d911de60a02744c0a71d122dd28a0c35522810a564a8911d241a4d8c1aa8a0b052a4a9284bc355212d43ae1a59308864b46541bd4203864a080c14d829121d54e0605d8b1ca6ff13cc844537d863a0c7c527537b94fa0b5c544537986463a7a9bbc5f5087b181421e8484a6eb31ac63683c918cd4dce26c8fa0a6273ebc989802088a303d4228537186920d4456a536f83e60c9432e52b3866a42128d6c28705b24aca58ec4f3163a46b214bce9b0c661ad432e829704114db616b9222a6d7006400980cea6d318247ed42cf85b20b3a88ac34722292f561978bd48bbb177421f828ca69709e41a9934aa6cf0f840424f0d9d2e3a4c78642a18bce03d415053658866109a9b1c9a11d2a282a9b0c26f01b54c262729308a4bf0c8492f535f876a0fca9aed03d0bee4c529adc3290c6d3b5e9688ed722a91afe16e931d0d7d451e1aa9146a44b48944a05359806e02ca9abc5250b8d4d560968f989d630f2c2bc8eb0a6a700fc091424d817209347bd47498afe150a14ac74915120d2c5524207852a081a12bd14d2415093e329864a83bb0d243618e97059a06940ee80bb04ad025e12780969f330d2c2fc8f991fb14d461a18368a69f08842af934d8076076a9a5c1f5257e1dbc34a8f0ca69306a4237863ea68f156411253158bc2188a97fc4f31fb548de2c09236a5f317bc31452d1864e03dc0c8516181ee4582955c33f06cd3c361a88f0ca4ef00e408d4bd597aa4b128fcc34923f142ae02490aa86f30d4c13c8378a48717bc2a1521387c2121a906c26f1415481e1c8838b08bd47fe18f8208a3ab16ec90650498eae412405a4b1d885e0ed4219420d863e083208ec0050239263615c8045056d1d5e00780050169090e2748351035107fe1a88fce818f0d4458e40a5814a3bcc0ff9213018d07fe17180c7848607fc31d80c7051e481c29384331b891c7e20486d51e95090e05281ff06b60cc496841ff83fe1c7c063924304760a0c6be423ba55628a20ffc9a10e3e031c4ff81ff0476241a0ffca3d0692031c4ff832d09d207fc0939343035107fe19880a506a64b24063871f06ee27fc19681ff23ba16b44c681130486071c0808113014a031c3ab902104761e5a3abc30d0eae067c25b84bb12ed1d5e1868f3912ee13cc51c4243818e27fc052818504c61d5c12180c5063212f491a4757830a47540cf84b7097625dc0f88756a3ab02d40fd8095063213144bb498d818e02940cc91d5097212dc25d90ed061a25dc05d898d25f147768c190f9a3e21dba4c6c0bb216a17dc2444977a62a09820ffc0c7016e07fc2938ca892a3149c6f1471f8e3e45ec75a84bb096e12e408480c7147a26840bb812706a213a40d486950d363a6c3b99025230617dc4a889771fb23d2c52c49779e9629b24a8c5ad090a05f45a08fcb23591c7e06389770e3e47fc1a484e9131a049c0d486951d2e1a6c3448e9b0ee640942fb8951018e0cbc93b91dd057605f487c8624931b031c9a390251fb217dc4c6848b02f605dc1da806725fd26364c691f314d94d1e063876f1d261a240bb927712a34cf44a85277865e49da9a2c33f06c54d062ac855505754cfe1da92aea3ff47fc538533d8eba3d2a957c4f3255d490e9218a28a66b04b409489eea30b461412d532387f63e8231cc32d04ea18e2990c4f50c9d4c262fc8642a5bb16f42e18542a59716b48c1529f819a431c66c806f04ad49b604e917c99b34c2412e40a599b2484c05241ff8152029c4a84097812e07fa66cc2e3014932be6348cd901a2) (ReplayFast.packedGroup 6 0x12148ed8de095e72f543d247b98a7214ac3dc85a31b891ee62188af317aa2c043dc84d7071e0e44a1a84ed09a550d629c852b0b462e7a579c38d071650d4a218af32881510e1c68b8b078a50fc5cd5441a882510c1c6943f08b1510e1c783910a1614342695441a86a0e346df83c31bad3766a1f85390a56168c6ec543f878214cc2958596905f1c9c28447cf905e1f3c32991f904be20da5dfc34d177d2c1e1c68391160d50f61c6839111162c1c4495435a87a50d41c5850b0a1a2e145c18ebea87b0e2c6d3468b8d161c24227437d86620df2a1dc0a510a150e695f8726a86f1a443b4913ca86b0e2c6d9543381ea03c449f48c9942a24e407988c8a01f01948074e379a4e058c71b431386263ca2a18c4f10a254d5e6c28c5501aa333a6d7c335208d116622c8dc09a6b36bc69a846f1b7936be236846b1a7d34266d78cfd088a34226d7c449088e36ba22ccdc3079236d222ac55b0742116422a90170a1610ca2ccc59926ae168a1cdc035073550be85585f321b13b260b48b96985b0cbc764913c980b3014616846b1839478e8f18b9ea85b2f7c2be858118123d745e450b180c642c2787c31506163c3c777465f82c2197aa15c469165d50a61758636a84f15b4591542580a6009c0b1807c8dc71b8c39f4a2d945a179c509471180be1c42961c62f0c56092496151e38c5e478a868c04521a1508e13b8800a84328cc2db8a04a83f0f2c5cb41e38d62078a2c5c62f0c5a0e342c5541d8c5a18ac2c4860ca1bb011486e465b8cb61d023a4c62f0c5a0e343a4541b808208647cf50df87a6437a60bcc17079a2c52a0cd419162a2ffc1e38bf2a833506458483cb17d950661e183d116192fc660783cf17e1505e3058484a82b50541e283c917e550565ff83cf17d9504e1028c2aa8233e0c6044bfd980208145fe4be197ca08145f0540f98360814607539780ca4e5aa06c56127d1502e2a483c51f650a9619a819881cf0a94073423f868209b41b482ef047d50262db842ca80f0d0c2718f46a80b0cb487e540389c643f2994c35d2651093e1ab824ea80313c41aa8f4083a300c42a781d088cf018c01c8466a7ff4fbc2be8596a7fb018404250bd843242f27c0c5791f014fee30986171b45347614f8d1ca7f312441644c6598ca0f0c6334f3389c6141c7999024a7ef0cd495d53f5a5fa0234199827ca7e717ac8c953f189c22fba9f7c6130aa6378a08ec01102394eee19893bb06f5130626a845f0982144a8cac35523294fb6094834904214fae26b81a0a7d3135475051d1800e001404082cca02f47442d1862f202d4d561439354a7cf10c47ab523b84e648ea9f2c2d50c494f8e1918273229a48ea9f0c5cb0cd21caa1b2c2d706c93e6e0f98f9b22494f7e8aa85e722b5469626c91a4a2a700a48a9522b869248aa9eec33525f92c3e0188b0e83fb16f40fe4c0386a2300a016c34b005945461919150a37b13a48de490ba7ba2b5c24f890aa7bb128c24e890ca7b72b8c24f8912a63b0c8498e53d9868a0d3c5014f3589c23cd428253d79456286c9648998a7ab0d141a0833f1515234646884a3093e28b2468c8d1093a233a9e9d0550569497608885f324ba4a6a9e8c4e109c6268a9e7c9d31fb22792772cee50a094a6e172929aa63b4c740c9452f81fa14ba9e6c4e109c6137c4f853cb8ac23c7a9e4c343181949d605e9274986732bc06a80d318654f1e2798486a44b130491251c380e20efa77ecefd0a0d162e2c585429943138c8e14c9b8e4e141a592cca1164a30d406b8c9aa78b3c1c242539da73a3332914d22907454f0e2708f46a78314941df538da71a1dca5f7cbef0a0d4efe135827114914ef656e849d15c54eee18282fb056d401e803842ea773005c00480b4838b07040e25269866e088c93482269f1311ac1d6411986623e22082c337020a0adc15d81c702324a82082c3370192030c0e081d31f5e0b1c0825215867248529dbc351141938fe1e98e3ea76b498c1b653b389c2141a153c33703a649c415382b4a7630c840c941c5838a088a9d7c04301654eb68068624a65f0c8c997506f80a641ba297c43f0a5d4eae9d5894904d625129d5c27104ce25629d4cf1507423cec2b082baa74f4e9c486849915bd4e9e24f8491121d4a5e1a29296a453012491442a7866e0a9a9d2c7ef04e21ffa9d1c49f146d2fde2708bf6a7430ce4089804303314e3e9c78d82a59f0a24188828b259d4e7e08482e502f9474e19c82c705720adc0e09262a1830c8c8e9466d89c619b40d3452f85124302157c5250a5d08d61578234a73302cc9cc539d9b060354629539b800e0014067522789f2485c1ae900d1e81394e19b92269863394c73283cd19052c9606a80d3186102ae59280aaa733333465280d118a54e5e01d80869dfb3bf40d4421189c608440d4525b8686496a9cac03b250516a602d85a8a727043407e8faea4530cdc021804724514e3e65280d718a535de0a0848693eb10ec7d0840b090d0ac64fa9388846b3c541588464846308d41188d76a71b1c0428353899406099c4fc529786464a5a9c3c34d06922a0298bc99904d62652959c27104d626925ccc4e306862e62928d1991355490e25c80eca44b132421752218e0214224fac27104d627d2900c4a300f60f5a8bac4df08e543e61968a429eb3003c91046bd91be190e8cc88ea8c03)))) (q (q (q (ReplayFast.packedGroup 6 0x52e3d48f84816b1e7424f8892803f0c7416e8366803713bc3244015817602d2006c00d0f720be43e787a1082e14e4299852b071a0e3c29e801b266a10a458e84330a0e0f0439287271d263a6c9ad854105c60364006801f002a052c29c852b0036168c299838d002a3c146dd8d3d1aea3fa46ce45418f7220ac17c401b8036105c29980151e5208c2006c355030e150429c852b003e00342d18de3173e2c0492a4e7589c2141c216872705d647c2727c26f10af0d3c898484784f20882415c82b10ae1fc62709124884b0d3ca04423186a609e476c40cf9af2379411c8cd4816b08c46c5401b884a1ee417c83ff003609f477987f080370cd47278847066a036400f8015001a006c05a82a502420b8c08c837706aa033a423c4d9066a006c91a44258f9e1ee417c884709c210923f8c7f127a25012192c325011910965ea84249c9f105c1c6801b25c248d2665c34f1f3502d6006801b01691fb618a87ec96170d2c2164b0786820da2431d3e10a111fb68f1822283c7078c37947a189c2138c3f6479384f23dc220bc5390f42061429585a31b8a378c5cf84170f251e863e787b905f214e429985c71de616b442384e1085a141c17583510e4e480c3d0483789b2481a3f1c33506ed1f3e3dc83ff05f11f261a183211d750ffe1ff835d09fa3d0406c8b07003e00540a747a9a41e1c9a3c9cb011d7d1e0619190fc884b50143d443ff81b21f2421283ff06ae194c8b8825f08321e4c1ff865319f60d5c12f87c909c603643e78781106e3a5c24c8b0a8f27138c05e834d03563a5c3928015003e05241c68ccb198a140c23687930fc6218a1ffce4f09f218aca20818507fe3afa727c7c91c6f0c8ca014ddf8642501a6ecc323280d1f3e1ab8cfb0f9d225e19187d8911f19948f44885872a36b2428c35710a1109627c838d002a0e3c00d8f6b08492146329916890133d0c1b347c186ba097a3cbc5f323e90be6074943b051e2f543e0818505f214e4295838d003e0054006838f0b46341c5cf80d9024213647d08897286a3744307814f1a690e461ca8da68717342468142f9802a036417c800d01050be606c879701de0e341c58dd9110a0fc440487c105f2223c07a88511bbe14e4295838b0b4631dc2238c8a85f30e2c1c882f89bbf03643cb816510121f041c88f61111e377c29c852b0716168c73a844b1c8d377e06c879702ca03bc29c852b0c3a168c71b480981b21e5c077838b101203c423285f310a135de1ae91c6881318dc3b286ff0811349e1e38c5698330ca4761915495e73adc8aa488b89ee35da43ec3232559212e1aa9172901b3b9c2844809911e03cc3cb47a5869e3cd206cc52b0a7a0e2c1c880d90f4a0a3c404880d17aa1ed48d288750bea179c6f5480d81b21ee440483ff17aa1ed40c2838f072219643158fb090131ee4406880906ae194c8b48af2908f2f543e2480990221e94402c32909c243f23d6cdd71b66111c68647a581b22f543d68af317aa1e94295853d07160e448d288050bea211c29c852b0716168c6d68ddf1ba120161738eb5160245a489a830506a64a1413e47ad87fe210c75a87b48f4b0cd419887ac81b3036419187b9100a21443d287d91095201657987b10f4a0e2c1c891a5101220143fec4df0fef3bd48aa40d995e60b943d2801f002a04240bb81530f4a0b941c88f610ffa1fdc2f086c1273e01dc084830506720e2c8bd836d013a12dc75180bb01b2141c26f888b1a12142206cc72b0cfa03623fec28f0f7250ea3fbc7a51eca1d9c380880927f220123ecc4df21f91e963fe8b070f621e9440847b18f7220323d2c7a50f620b5c3fb47b189c20c8c43e47a589c22c1c191836117aa1ee417287b11eca17843d292ab0dae3a4c8ab85f70cb2188a3d2cbd5067e0b9427087a502124a743e48fcf1e151ec6583875d0ed21b7c60c87b110220cfc749838d072213847e791570bee12147dd84b71d6a1e823d8ce931d2e0e3458382e50f6221bc08484e122ae4a742fb87d90916049c7424c19a5560d9c1a2886e90fb4aac36b8e9322ae17dc8ed485b89c2455a1ffc7b910fa0e2c1c883ff10b621e4248849910ea1e2c8d2944090b71ee425b887d07fe14e429585a3071a0e2c1c88b07090a196444085f710b6393c270834b0c7e1dbc74d8631227a11143da84d910e90ffe3dc887d0a7214ac1c585a31c8e306473b8659160e21e426f85010e4a1c9c74d8631227a1ed426c8875086a112c3688d2707fe065c65d544f88321452a26c0a91951512e2fa8628a89334d469c50e786aa439aa20cbd50f6950fe17081189ee30d4c7b84dd9a88250fc1e48dd8a87f0e2ca1f838d1b4950fea2083c3079e0e34a1f8db8a88f135c2895445896e0db2a21c6591bad510629583c10a66165c1c58da928820f146e75441871a36daa1ece0f078e386aa1ac01f001a0e2c1c8943502411f8e094812d0fc550d622f84d90235476e1c6839121352c1e27a8b069dfb138c1a48efc960314e42958af30b461ee48ed84d9096e14ac29e85f50c1e0a3ca1d8dd107220e34242838b1602127c2488793021236b42238d0696030e345808dbaa3b714e42958af30b46476a6efc4451bbd476e6e884d9096e1ee41c6838b1b5a36ec6ef8445111e2c042fb91db09be1384a1e51db8a0e43f439282eb06463a4c31f88750ca6224a580c38d0722) (ReplayFast.packedGroup 6 0x15ac5c546a58e76477c3078c088ad742dc246854b0ada42ec7d9828f0e761ce47768f5f0736407c221856b0a822d822b5c62d16b617d42ad8b588a8303940b5803916791156775802c840b00b41d882051dd65052102c3b1005a070c10284550b16157460d44558b1e2ffca078c16840b0f541e48eeb17fa2c320e5c55b183500b61d88089175a0c5c01681cb0f9e15042b582050d4a2c5458d83cf1612115458b46a5862e0f541e98c1f17e6115460d456b97c60f54582454196060f545e54205a3c60c4418185e1056e081457f8b1505360f243528b0d201a2be41608a0e840b478c18883030bc20adc1ea83cd17762ffc01487b5219e1cd434f900d1d5640245b441df89c23bd20e5c3b10112478c0168bad16fe072c5dd8bcb0a823d740ef41cba3c62bf45bb8b7302d22d147ae854b17162e9c80687c4805b0ec40448bad005a072c2338b970c1e08145e78b4b0ad61b1c5e2803d0f7108165bf81cb08ce1e745cb8b470ade3d540b382990d8e1a8c36582df0586183c60a8bfb03c308146f041df8c1e308a0e5cb9716ee2dfc5b082c100b641a45c2803d20aa1ee2016c3b10112478c0168bb317762ebc0e5878b08ce2d8c160805b20d22ed46af82051779072e8f18bb3175e2eec0e58b6302c20b0435441cba3c62f045dd831106060adc2c784cf098a12f4265846708c62d242248ab7079218948068bb6805b02241d8858f0d5a200c233878b03961894806802d179a11245a541cb897a132c188846708c61e2c8f18303056e163c55b93ad100100b61d8856f01121ab440891e306220c0c15b862b100243cc55d873b0e721a8475581cf039600bc196800103be07848b381f30b6e00b4359480190025052401c58f0f6a18948068bff21762fcc400c03d1eb605ac3dc46ad81120ec45bf86ad10221f165bb85a916c11ab63e28b97079e1ab45f08bdc8d5b2ddc5b0856f02c20b0486286ad0d960b7c400829b28251f165f8803d17e2411460843b181122eb45cd861907621b9e373879c8f6b2f8c14d8c1e8dcf1ed45bf43b197360ec4833831117362eb41d886130112186485f91e306060adc25e84cb08be285418891e306060adc3738735088a2f9c5e691d9185d1cd65f18bcb23b2308a373cbdd178a47645fd43b197362eb404491e306060c441d88b0515fe4ffc30c82b716360a6c35290db162d1a9658f8b0523b22c0a1d8cb9b175a02241d84541a3c60c44181853d856e2f8c29e8c1e8763478c5b993ff00520ec42ab8a9b0e6e165c2a0941f171515062c084cb098a12143158a33285a28bc50e85f9180a308c5f48bcf0a8205a475843b18c5e0ec42658619097a117c8f1831106060adc9ff87c5174600a414d90cf145a285435294190dce306c7fa849317f61cd47758bc490032f7414d8bf88f8b132c25e845f17ce28b45f18bdd07a22c123dac29b17451e2e8f1878b17662f0414e8b488f173dbc14d829f169d0c568f18bc305322d7209cd19302ed022641b813901122e4418a83d51056104c2e48c1c862b2eb430a87b5027202245c883150826210a18ac263062a0c2c12c826f1409022609c8b910f16022420987c481132e440448803282a081460083c9281e5052044c1390f6a2eb430d86151022200439c8f5f011250445e740898996131424288750996131424291e310021cec39c86a11d5621e45dc8bc921c240747ea8b2b16762d9c01b8061011121e68169071179521d6586902d1629210e8f18b73174e2e2c5cb854b1ffa3f7c8ef47b582722eb45c887b50c2a098c7878afd105613142658485145e2e5c5c582d308d611b45fd8b6b01ae40fc59885252009200e4018b0c90570f541e68bfe90070f2458a47b58c2a403c3da8ba7172e2d1c5c2856b0d8d04e609c8b7c8f6b01948514139975a2e443ce884306ea18543da880310ea20ac045816f02e22e9c5cb8b6102722d1a43ac3d5079a00a45ff8413183a21d40c18415167d21d635586a1039a08042938c1a905718bc58a83cf1612473c58b48038ade164439d87390d423aac4018ba715fa3f54045816f16c1200e0148b430e4608b479147b5975a18ac5c886150c361e740dc88430f161ed45bb8ba717464b0c2e88ba10ad6477c4018a3310561cea3dac87517961ed460b8eeb17fd21d61e483cf07aa21d43da8eeb16191ed6032808b02de428c3da941490eb2f245e28b0310df019c01e80869087186c40848378f162e6a415c5af0e6520468f1854b0a8e2f02400d0f30b2215ac5e747cf96220f5460747c5974217245cd47b9897a132c82c47b5898a132c79884891e551ec610085268f4314b42d1479da3c62dca3c5c61f17591506116862b284114f614d8a1283270c8465081928a7310ec22f453384ee3d1a295c3572641105e9f7859687ff50cc464438da74e0e321c7c0091f890e365708ae5092a244217cca6b093e239206cc7090df9003606c800c816b11c46db400d8f622f5417c80b507fe1f14191800c816b0e3441b80b48297163c9f2400d89c20be41a2800d071d02d617c814b07fe02d41a284e1001a0c8c1c7d4231e8d0e362f082f907fe0e343ce8277252d0e361ff82f91eca1d9c3b487010dbe21f428384e110dd0be60a58bd5001a1e2c3da8499093e0ffc43c88751102045c41b84e1108617841948ef50c69052e0a5800d1001052e0a583ff1021)) (q (ReplayFast.packedGroup 6 0x52408492450f4508f611e85a5112635122d2c2cb119237da11ece091192351a117c64704a60d4c1ab8355067a1fe411e8825102e1f2c40a8329050e060427486350b4a1d7474986cd045e190211ec25306ae203c12983530fe61fe412983550f8e08f43fa45a584a60d4c1ab853b0a6a171c29d852d0b4a38ba323c7e504a60d4c1ab833d0c8e1f340c084e30ef6214c412886b10760ca40f982870cba1a5489a8f4f0f311dfe27192748ef71f3432382530ef644d41a9882d06aa004c00e81490efe04a46a0477b8fca1f3427191250f9a191c3b9869b0ef620f489a92b10f051dee3b78e9b0ef63d2c40c477b8ee61a6c3b7818104a60cf4143936f226a4ac43bd47cd8c8e1f94129835306ae0d5419e81c30f961f443f487d50f9a0cb4270828703e64cf474986cd0c822f6c1198bd08c8f094c1a9835706aa14ec29a852d0c8e169441087cb0fd246d43e6482184a61f941a9835709c620844128817102a0ca415f48218a7614b42d2853504a6191c3f2835306ae208442991b51051208619684e303021784129835306ae0cf42f38835104220cc42f8287199520d6196886b10760a1c7a581f31ed1208629d852d0b4a14d4129864706a620848da882c9043138c0c0825306de0d4c19e85350a5a2e2c7a5875d1d2618fc7ec85f7106a10ec7e085970c491f965b3825306a60d5c1aa882111361f944328839047a21325c5c2870652332a129c2530a7614b42d28b9e970b3b9c5bd425384a63b343f7833523e61e8a5bec4311f552dde276911696e7135c9f34b6b8db21a249294b6796ce2da65ea87a296cf1fd419484d722ca203c89686570ffe09dc94541c58b4607125b2cf19200d2d8e26a916496c3135421d8ffb1d412d76143916096b70cfc6164b5987ba12125abc4f526d11b2614c8f5502ce1b225aac0d118bd2d4e92d836a96a330fc0b08c548f4f02a405387a6859f0a1c1674b4f995e30cc61b80d719392d2e05480a712a52d267868724968f003c00280b296332c640d44b3f8f2e3c5494d4b3ba22e17d257ec34304d63a6493a46498ca213bc304864922ca145425c8afc966b04ac24c821096630d6455d4b2b89ae459258fd2af0852049c2d6928e8ebf09943af4b09866a135c87f8b0906d92c6e75192ef08a92c5621f814509112c4600b80110f392c3624c82c89613500443a9118960b1384332c66522a92c0e1da93c6960307d405680c522f92bfe172817695fb104c2424af989de19541ab864a95b73a5c742464989ea192235fc31d0d7d2aee278902b001a3d0255cc4310a2928b61a28bf6942b135c8c04a138b7e16e410248c9858a0b046fd48939a8e0b0c6a14881810201fc01048798a92014487a90de90eb024401f800c90873a8c17d819e906f07d476c82fb044517562ea8f270be920ae5d882eb21f9000e7ff800316f52046188830323c60ad42fa480389d640e2400cfed222100360068ea48f9f00346d747c5801a46523dcc00d23a11ed600693b48f3b00348e9478b801a394a163c00d058d041600681048eb300349c942cd801a0b3239ac00d24c50a4e00682928e5b003498946b3801a3f0a356c00d26011aa600692dc8d4b00348ea45fd801a4c3a2c5c00d15b5162600692e28ad7003494c4543801a4a8229ec00d204112360068fae818300340604455801a411a1d9c00d16a90ec60068c12873700348e6410f801a043a18ac00d1df50b4e0068f8c840b00342a14021801a008203ec56f00a2152c0148205204e0b4c03e82d9213243ca169c54b0eb108162b7854b1ee9072e2fe90ee81131384772402d807a0e8a000c089039600b40e180010b1615848f1831106060adc1028a130386162c2b086e6809700a4027807c8003003416981cb040a00b40e183b10b1e02248f1862f099e18b426284bd099600045db856d062a0e6c14784550b12150c39685450f163ecc02387391ebe407c8f083b316c62bfc025805903de03940b58b3501823c0222ac4cb099e478c26284bd176e0c545d9862d0c4a158482a85f51692110c0b39079094d0e6e01682d30002132c26791e3098a12f45db831501120ec40e582050b1e0c0c188839b0bee121455c93d30c490e6e006802d05a6000426584cf23c6131425e8bb7062a0ec410281c30c5e18b45e185890a8615141d64315a3c611a4235941d1785000604481cb040a478c18183110002415415a8a13001a0ec42a58089005a0814316862f0386072c00085610a8641542c482d3062a3e245ef829916a50c5618a8be8800300341d88089005a072c0e1858f0c5e18b4000855d0a861624312400181120ec42a5802d040a163c5f28c01185615b47d9829b0e761ce43508f5f0c4a073c00083b308d25072169c1cb040a0ec404491e306060c445dd8be30a960b4c5ff8fb30e761a847aa8b5720aa14f2169d1e3177602240e58205005a070c18183110b16158429e41cb840a00b41d8808905a62fcc77591e31776152c3168bff21763ecc14787b50e763bb41cd8443039617d2169c205076202245d684550f3a152c1698bdd17da15b47d9873b0e721cf43508f5f0ce63d5480f915316a22d942338b0885a72dfc2a5848d0ad61aa41698c070d4a00d42a5862d1dda1a841cd81cf08860a3c2fa855b18011aa62a5862d161a2c6c85d8fb3051e1cec776839b088617d42ad8b168ad7) (ReplayFast.packedGroup 6 0x35946e590bf18ba009c6d8806b1a16035466a84151b7a0f1c02982ab048a09246d043dba17e31741ed8d8f01aa48dc66a43dba17e317412390bd07b633522b2c3d11ba9108685f8c5d00d6342c0ab903b1a7d01ae0358dca80e707346d0406b80d601cc1ef84211ba9115e0138db10c3a37547fa8de8849318746f4406b80d6073630f8dec80d701ac039c581209a3782035c06b1b7a01cc7f7407d8c3237b2035d0bf18ba014c1e08da1004e36c46ea83af0dda1bcc77686751fea454c6f482b31ac9009e0138c5d00d6419c6ed406b804e3174588806a80970f048794027804e012c6ed8557008e0e941f28dca8097009c03583c1039a35e403e8dbd0ada11746f48dd5009635945a2874102d2057c39c8da11a7e3d7c03791e71eed012e013806b1baa07346bc807d1b7a15b41e08565009643442cf806f1b42110c32f8d3e83af01dc1f941cd80a201ac1e080271b960f646ea8dbd08ba196c6f441c39fc63752025c04b1b1e01f40e180270aca43446d0889b1b7a15b403583c1039a34fc6ea865f0886167a0e6c02710ea2c52025c04b1fa63792025c07d1b7a15b40e1806b0782009c0238ba51baa07346d081d71aca092465584571a7e057c80f8f730095115e0e18027008e03948a481e70182034466a42499baa01ac1e0802708ba37a43a08b450e7220ec7af900119a907360138169168a35945968de080fb1a7c035c06b05aa163c01390550c4901ae0138da100fa01ac6b2407d9b4207346bc807d18ba15bc01380471baa092469f8eeb229240fc03785251eee0e9c27b8457282d15be0aa8b450add073603e8c5d0052009c82a8de90a8e01440e681551baa0f547e890f2839b07346c7807d18ba00a401390551bd2151c2c78dd507aa43cc39d86210d420dd483e81ce84930f540af88ce80fb009c0b8808a80d71594868402795ee363c0358ddb1a1637544258c5d07aa009c6de807d1b42092459c8d6500922ca47758de91af2151c7d44b3980d6376c57b8d8f004e36f41248dd5109631741ea8d0b0a962ce47d48d789673009c2b7ceeb1b7909262b7824880fb009c6de806b1bb637544258c5d07aa2bdc6c78d0b1672359403e909d049335e42b48de504923bba59cc0271b7a45e46e540279a1637544258c5d00d6376c1ea8053004e36847c39424804f01ac6ed8d0b1baa212c62e8165004e2ce46b28049165237a42a38e8c967305945a2484b9baa212c6b2884d1b7a01ac6ed856d1672152c685909d1b423f840358ddb0ada00f480f909f1a7d2ce601e806b1bb60f041e48dbd00ce021a425caf71096363a593cf831af12bde57b8cd500d6376c0f0cdcb0b92078257bcaf701aa3174588c3e71b952bde57b8c5d1bc240cc44d4af7807a41146f0469f87b2372a210d03b1a6901ae035906718b901ae0358cd51b96432c1edc0d1195501ae68583db00d20184036806b1a7e31746de8d79004e2bda1edcdd507b63594210869f1b79108602484208d3f0f6c6b2869f18ba3fbc6bc8d0b02ca009c02883cb1f151a7e02483e925050f6e68583db1af2091c6c78dcb21960f9465580d718ba00f494143db8d3e36f41ed886b9666378234fc69f18ba00c4588886b1fd52c460b28dd495ef2bdc6ea489381c22c9a34fc061212507360e68dbd1622317434f8db116722dd46ed484d807a213234fcdcb0d3e33540e684151b791a7e0e68dbd16223174033869f195600dc8488dca8d3f015c0e68dbd21921a7c7558fdd112523264648cd496eb07346de8b678b92224e4498de496232c4458ac0d519a92c460e68a2f9b7a232620a8dca9127104c6e5485f882637920e6c1cd10be3174435c3cb1ba9217e0e6885f1b620f0c6ea485fa0ce224a0f0c4191bc907360e68c5d1b96217c0f08db090bf224c0e68c5d1b960fac1d5885f10d63cf46d041cd9b96073444dc0d7195507360148893219636c42a890710d3e07343d8c7b11bc1224e6ed889307923752449c54b1f4d21ae2a08d0b10cb42dc6ea45418a821bb4a158f8090bf3754429c48b1a6a28ba426c06707ba021a425cf1d1bc120f62b6940b0d8e1ce46858f5f1052407c69f483b82ca057c68588751a7d20e69f792f8809f013c0af8fd123bd20d60048005029d09ce19682732431204690786948c5b18b440848338662212a416c2d926a91fbe13487ee845f13541174829807242c2412c4f716290de6199837890430024588453989aa14e240cc16d21b9074614f81d0902f15649a647ed86061fb22fec5350bf920567ac9048854f043415348099e3648a23dac3390f690c3e18792ce8feb0d6494f47ef865a49fa0ebd1e303ad1fa617291328a870d248d641c7838e150a3f2c6d7003d097e1ab865304bd1f5640485048fa30d0c9c347cd84ee1ffc3f78263038b0ccc0e242578646095a3e5c5c924f9171e2e38de28f4714ec29a83571f29071629d852d038908ce1439256802b00546c58cd30466331a3d0c34326da47e23ccc31d0a651e0e1a293c2864f0c9c5ba477b9eae05048e484150915197611c8dc68c8f124410845c78a761e822d2d2f7242d0a8614382a08a1f323c6aa81571a51094e0938474845f13ac28741c1893e141200ec4e32809004e009825306a61fbc13487f28027094c1aa822f05f6071c0e082e3056e0ad400987f9038608f4307808c802703bc2f08013003a))) (q (q (ReplayFast.packedGroup 6 0x194438c874916e61eca3a4c18107120e1c36886810d0e1a547ff8f4f0e92090c436474987060e140ad81571b5236dc1ee8c548e771c3437147398c123f02375c26b24bd147628e86ea8e6b0e0c1c483870e5b1b4438bc6f9080d1bae21893e70a2a135c37584e90e5a148619783830a411bae0c086e587060e241c387168a3b147455c4521814e102228ec6e503020f0427f87350ca212a438a873d0dd64f9c25c83c10a4214741c283b51f82184c2c88db88e6b4f9c26b84ed0862169c0c08389070e139c36886870eba3d9439a865111221f0c2248ffe8e6b0e1c0c0838909ce1a0434a876f06864d22372c6e508621cd439c8fab10ed1ce61da83851b6d1cd61c287350e711bae44c84e90dd51ce60c08389070e375c328889909d2454239ac3b51b6d1cbe1da87bc8e5b1ecc32a87c28e330604375c389070e4542374c3b5163d1b96273818107120e141c387190cce11d409a87fa8dc70e241c2812b08e91b1e27b91368d33029c93a80bd04de1a62359d3b30d5b3b9c19346a5838613640c283b50d491aa60e184f309b2061421d84851f821a961de80011f420fec1fe800a8d3f0e1c1c486808d070cbc87e44ad893e45549ef8767095a1c040e046739b320b1469c467180be0f0c7f38fe5166d19be27084e313d9197e811849f1019046e010811b024202b495d465b8676067a2f4c1f504c1171e1828ece8037194400d41e380be078c7c140f18b8e03c445680f7122903c607880f51309171e4b488fb01e62ada2d4c03700c23e4412492d88b3715f49f790a48b170a7c7bf81ce8b13156c2cd820480fb151c2f4400b801601f22b7c00b10e915b600588808ad7002c509456580162cc22acc00b157515360058b1a8a93002c584400d801600322a0c00b0f9d14fe00587c48a7b002c3dc453b80161d2229ac00b0f6914b60058758859b002c166451980161cd2149c00b0525131e005872c891f002c359448d80161ab222bc00b0d51115600586a48843002c2c543db801616221d9c00b0ad50ec6005853c8737002c24640c1801603021bfc00b08a90c5600583b28557002c1cd410f8016043a151c00b0629092600583b0840b002c102402180160082123c05b1fe509160cc819b05f6090625b8f40838b112401888928027182490b400b80161ffc009833f0ff1004e00587ff00264e9493e401384021f3493e400b8016071400941e1863a1e820e6c4e1280902c62718afc8033049c247400b96d2002c3ff800b0502006419d81850b8e002c13180b10cb218ac1ad8ecc81631944946880e80330a0c005c1cd0666002c00c833501620dcc3d38cac839b073429d852d0b462e7c5ce8ecc839b14fc296853b06aa14d41a9933506ae1e8c1b8880f0f8e1fcc05e85b719e501f6149807c8397335c5aa8cac838710ec27983bb282d033e51489991dfa286a03ec4d9062a3a82035ceeb278901460e982c68057151c2d44027804e36c40158ddb00a20f3c6ea40519b9601f462e80271b6200ac6ed854900a219bc3398f5f0e7a509c035405180fa3174028802b1bb6009c6d880cf082a0ed41db8dd519aa013487b90df1a1605540af8f211a7d033e0138db100fa317401580cf1bb503e6a228f4080fb00ac6ed80271b6201446e583e11baa20f46de40519b9637840e18cab00a2317407c8dbd20ee01f20e1c05118ba03e46de80d1119103e60138db100a23174015906f1bb5033e8378dbc80d716440358dbc80fb105458a8d8e80d700ac6ed856910bd01466ea802b1bb601446de856d004e36c442984670d8e342a028c0511dd635e2028c0511aca378478e8d8f00d636f403e903719a901f66f0802b1bb601446b28f1d03c2363a035c0511aca378478e8d8f00562d9c6ed40518056376c035873b00a101ae0138db1006a00ac6ed86a10f621c8a028c02720d636c2015c02b18ba033c685805102e2022c0158c5d07d6372a028c0cf1a1601f46b28051005631740358d79004e36c46d08dd501f20f8c6de86eb0a8234fa07cc06b1af236840678d0b00a200ac62e8467048234fa067c07d1aca01440138db1039a21946d0407d9baa00ac62e807300fa342c86980cf1052122a03ec07d00a2009c6d880f91b4237a42a690fb08d2070a07cc02b18ba01cc6de805100d635e40138db106fe03e20e1c02b18ba01ac6bc80731b7a01440138db1019e342c03e80f98dc637a2067cda100d635e40158c5d00e636f42bc8051004e36c41598de9088a197c5978d3e80e715642bf8af480a3009c6d88dd5078636f41e0886a805701cc0358d79004e36c401580cf00a21abc33981c2819f03e46b280271b620f041e38dbd0afe3cb2028c06b1af2009c6d8802b00a2091c374405180d635e402880271b6209140678cd501f235946ea8ff51bd20acc68581cb0a321cbc6f08d8f04363fc2122ca2f00d635e40138db10056091437982478cea070a122c06b164d03e60358d7900a2009c6d8802b01f20914338866f0d423d7c26390cf1b96091c20a8f831b79091e6f4855504023aac03580cf1db63782067cd791bca033c151424580d635e40138db101f200ac0e140f9804e15946d8406b804e36c40358d0b217e31741ed8d65048a363c1238cd5009a03e46d08565055503e61ed8d65084242fc62e806b1a1640ec22b861d1a7e1b946ea8de901c21a0c07c424587b6) (ReplayFast.packedGroup 6 0x63c1c18387054a0274226840301b21be47498851113a3f64433444d831e0a9404e8383070e137c20186fb1ecd063e084810b01b211340c7888c88fb0cec0cc447586aa0eca0d7c359018206ba079c0f301b21e5426f8389070a11d42fb91750cce1ca406c85050f2911d606c8795070a0e2423a91750e1a137c1c38c210d0111d625a80d90f2a137c23a847d024e3f243cd447581b21e5426f8389070a11d433387290a0112d62fc878488fb1de423cc389070e0604845436786460d9a079c0f3089b137c1ebc389070e2e4c845436787120e1c3ea82f7211505fe27e817281e703cc06c87bf111a05fc44e83670fce060427387f286cf036427e835d0a9a0cec411911f109e05cc43d82f185ba09ca151c2a31fed094e32c80e882ff036488f884f105a219a0b9c33506aa1532079c0f302e605fa0c7c7f9109d05fe06c838307122e4c05286e5109e1c1407a844e82e703cc5c986e50e4a0b220acc833012d03ce39d80f301b2227426f8389070a0b24392870b08ea04b443640f381b20e241c280f30fce137c16487250e1611d409687d681e703cc5eb85f70ff205641c4838522ea3ba416440f38ca61fe41c1838901e6113c38387270592056606c80f781ee213a079c7f901b20e241c2838701e62104427832309be141484587250e620bdc38586df107903ce07b84df01e6141207bc0d9014903ce1c48385070e1c94398870b0da21b7c23a82f705e204b40ac836710b103660b980f301ee1d6425a817f0f86135c8809065013a03bc1c18389070e03620bfc75902e621c41c2851526c636da0b9c0f301ee21c425a851d02e6124c4438a150f6d03ce07981738f4e201a079c0f701e605cc0c784e702fe04d4436417f82fe1a2a0c7c4e702fe1d643fd8af882e71d6425a851d09261254443878d233a2114300885c81e703dc43887590a3a03cc44387dd0702513c88c40f3896a03dc3ac838307120e141c3849302e603cc3f58af90bee100422686f90bce1c2c3e98479233a04b43bc40f381ee21c43ac84b506aa094c079918910aa029c432910d031d094e3ac91190a3a0e044258419070a36d20b9c4b501ee1d64221851d07060e143eb911910da0e0442584191c72029c78d90e3197103ce25a80f30f3503de3ac84b501ee1394129817f02e60f5c249886b0fbe049c2fc94010fad0f5e272869f0e1a1d6428e87dd2802049c23e885c82e703dc272825302fe1a7c34a851d02e647e442e417384a60d4407b84e5096a05fc34f8695181a1b9438286f50eb20e0c1c4838509260f5c435844f00ee049c09a80ef0f0a0b9c0b9425381ee13943ac84b50a3a0e0c1c486cf03021cd437c86fd0e161c2412984d70a9241943ee80ef0926113a129c759096a14741c483850f6e1e7c249825328011cd61c1838708011b3e42980f78eb21e9c07b87bd0d9e1e9c3ac85490fc20604880809d0e6903de42f87a7065e12d4438875909d21f844198849014e03dc887886490e3195c3ac47fb8bee1f7a3acc4b50f4e1ec428e8389070a21c443b84930eb221fc272885908e70d2c2fc84730cce467a372c389070e139436844b58dca1ec425a887f16c621ca372cb770dc91fce095868a8fbf0e241c287f28dcb12d4448912f0f760e040bf87a711123eac37284e70fbe106488c46e38caa285225ac4b50f621b8c43987fb0f65214e27286e48ff71ec488f88410ff6214c3c447fb8f4e1ec443b882d10b11b8e32b912d096a2ddc3dd46cf8f4e139427487bd0a921f8225ac7a7096a1b3c26e84e5222e2222367c7fb096a1b8c1738b770fbe0d4432b817f07120e1c34086cf0ede1d9c9ae863e8ff712d427887a7222e2224272885e8dc712d40bf87a70a3a2ddc44488830f1e1fec27286e30fbe5004093868a8dc713941a886e3181912d60bf87a70f6221dc2728387071212d434892c490d7139434540d988060364227486587060e1c05384028f4f148443287b110d61f6c3d387b290d721ac0c084e90dc921ae3d8886510fe21943acc7b122ca135c3ac48538a42214c3d98eff1035219627588650cae511a432c3830a3a219432b8dd71b6645b479783a31bba00f41ea8c5e90cb147429087b690bf0e0c1c4838702fe029c396404f87aa013a429c383070e452c7a547a78f623bcc41884d70f4e4664429831b1036210487f836d25da02b408082ab0919214e19487a68d170e241c2868a90973dec2119226907b11d40ac8366907711bc812480f8002134a406c35d07651ffe1d285388ff71fec250849b11111fee3c784930f21159619d8e8f015a0db405785648ff30e0c1c491550bce3db23f9c69f21c91f3e1d183a1000a4f02226c38307120e1c249840101b211323e6c0fb098d1f1e13b925e8f8b483c3b7451d886214723dccf4109ae0cec74787b58ade0db228ec5210a391ec619187a787060e1c8a586368a3b2dcc80c87c3247a14723d1c4b9278d1e8625c8b028d171a7c3868474880f1d9437f840681e70e0c1c480f30d16408a28ec4311f5614743ed84311f261d6629087b28e77139c0c08389070e1254340873a88fb0e241c285f908f91d260c08389070e12d434e81a88a3b147455c46e98dd202ec0d590b50d3617dc3b992cb08620ed438cc75b25ad1b8e34b86670dc5147632b851d0ca21c642748b730f8621fc1a18c2d05b621b238cc6570a3a)) (q (ReplayFast.packedGroup 6 0x113224bc9e104ae26fa226c3230a6510865df8a9081630c8c05840d38326377c0698b988233046451c41258ca603a208cc49722d604642718497024a246ca028c0311c1049624b811906a604940fa8279096a2d249d94125823212d427194050899046624b8119084224bc09282790a3904964d78275024910868f989af0ca6447208cd3cd13e204642104497933e125c2718bbf0a0e1c9474b8f4f150d147619a912a824b194c09244f986ae194c8b944dd937e10944f844b589c6246c28387251d2e3d3c5694497977e23c223ccbbf1545049621089af09ba0cb48bf8124823309e49d987271d3618dc19481191399113627085070e4a3a5c9588a56884350144d741598ca605621d4d18703ce01bc8314389a5da45ec048848e84834bb475a917b021212e4056848f04820c1407684c6870f13e4325860308410e161728ec6870748843b3437f86b23be21b3c65119f50bde1328f4c85e745743b742f184f20466171811884db0c8c1368e9e847b1d4c11e40978a42025a0d8c5570ad5065630586050409063e21d937e81b30d04375409781b2025c40540f3832a04540d8856f06fe01b43634097812e063c3de84df05e21e7c28387250e561cc4749867d0cd21b7c07987c31fb21eba079c09701e61eac0ebc0cd1ef503ce04b80f3092e1edc13781d70172194c90587b283af16b42e6858f1ef602ec20c842303ae03720c7c09705e21e7c0c78869211a05043d587b3068250243e186090b4a0bca178c4e303021a7c2718c9a831f025c07987770946127c24c87b70f761ef421d818f0e721f0a0c7c0970eee1384079849f0f7612643de843b09461edc3d7834b1f8217dc5f7417f877a4f1a04cc19d05f6471a04bc0f3031e0d9c04b809902fe127c24c889104be22220bfc79b0f1e097c24887908133025c04c87b10f11026624f8384812f447c04c8097094612640bf82f10fd60604271869f0d2a3d3c43642f184be194c3f08ba909c61a7c43086951e9d025e3cd825f0ca61e445d4809709be1a7c3bc87850d2a47e20bfc17f075102661c4838707060bc43cd878909fa0d7404c854d0f220cec26f877d27c60bdc8a842f1a23e128c24c83a909fa0d742a6833b013221dc42482f1103d026627e80990c1210ec203c84b09090ea6443809911310e0e88f8389070e0e0c3f5879b10fe21540c084e306861b443f24383a23e0e0c1c48387080e060427186d10d3e1b5c34a83a90f2247e43c244078ef212643f043a9893221dc42482dd21810e0e30486a882971c9c39587311d3619a436f8f650b9a0dac2f0814a86cf063c1b3844d0bc20ea41c183871dfe43548d5809d080e3d94891881a889b0ea486a819d1de20c6c3d887d910ed0ea64488851070b1ec4439436781e6063c22187b106ce0e141d4847910fe2154846832928061faa1d4c443021234242cf82e505750e16079818f08861ec41b3838307120e1c22684b5067245ec239809d0a3a14ac1d48b81070a1b421d4c043075114ae1c183870e2d14761c18389070e1fac0c084e30e5912d623c887f211a0b9c3f5817709c6049c43683490e9111e66bb885110821f6c227c329280511362f0838307120e1c077810908ba114c5c087050e121b443b184e322aa1f4c6bb885487b3158478f93a10be90e16271825f0fb50d9e1b3885111321244448436790ee1244439430b86460d14270853283b302440ba81d9006e0082181c56d02f9066e39293b2813313dc88f843b09b2061404c8ea106da11840cd85ef05f60c0c1ce85d51e820254155409989ee10ec081811503620264155802107721b1a0d8c4f7087613640c281b11d46210c155830b2035063e27080d907060e241c2838727661c943688b81170e2e341ec843281e703cc1b3818e87af0ca487e436789c20f5a0c7c0d9101503de976839a81e703dc07980d9089a1ec40c7889504be21ea0c7c36710ee194c0c781590fc10d9e12f8389070e113c1b387da889f182490b85ad04be4044418826f10c5113607980f71132036444e8383070e113404e84030df620ba226c44d01de0664152833b10fe48c4413444d87060e241c384010dfa1bfc3848765089e224422691e910fd11ce0a0810915fd113622687eb09ee05ca226c0d9031e22721b3c18109c6422a11fc43f028a040483040f7847e1ecc06c87bf01ee138407987bd07060e241c283872116141417b81810e4a1cac79a8bf70f3e3a4c37b85ad0bee42343bb92010f6e0d9c89287aa86cf1ef40c0879f09ee1cbc0669006847f03643df80f709c211e43cf80f30f7a0e241c38a2d21160d9c11f877705b61eba11fc14116be0b143d740f78f8603dc3cf80d90f7e063e271847881ef03dc3d9835d01e61ef427a80d90f7e142439287310d761b7c7bd80bb019a1eac11f85ad0c12193a07bc0f30f7a439c7e480f30f7a0e1477b852b090636da079c38501e6063c3d984730f3e03dc3e18fc91ef6049c22686531816108c05c40f781e603da239c0f30302113409a87ae889b03cc06c87bf09be1a2a0c7c0f301b212d43df40f788e61eba079c0f3031e113407b84df07060e1c25a8501234e1c9c40d86fb0676466c20144b589be0e241c3832321160bdc29940f7889a036443d80f7104602a425a40f781b23bfc44680d90ff203da25ac383070e101c8f4447389ca0e241c28472889b) (ReplayFast.packedGroup 6 0x138427b83551e8205148738173211a109447488ef069645543ae86651d26127431f88ed073617dc7e080af09723b8a079c33b09b2196c079836c85430b641504535815a14d2290c23f25da12341cd814705560b4c2d244dd8b4a0aaa07bc23f01ed125e10d8388891f086c8e48141091620947dd806d09720084048865a8713471c18291c90282030c26387cd232d0de6656821f1b210c4e33086ae840f1ad418e834103e6081c9b742f5815e008205fc0bf0b6619dc2c841e5863e02a417a8507095e101438186df0d72079217ac31f0e4e1cc435a86df03cb475c17a923a835f1764075844081f316c42e540a18276014413180a1208203e209dc051027609d44fe413b947203e405081e500a209bc50440f980a209dc51340c186b207d419d821b01f206bc060848f260a3a8a07cc13b01f603e2126c56b0a9904fe31193ff0c5101465ea8051027e09341a980a105ce195c1bc9169016e0e242938cc0849b0144050813f049a0c4c897895f131e3a54497431389e215241aa895f0cae463488b9189066626244b584dd129d09361c086e3233a257c4b58329062624bc0c0834d017a1b8c8ce896b070216b41ab918d12ea0ccc143824d129d0c4e88c84191f5504fe028813f06ce289c77986d0839f135c10d833b04920db400787cc827f073c300813e839f014409f865109de125a09fc5ef0626014405086bb2342148426b865b013a073c36d867d027e192c2ac413f89ae196c04e8249027e4c4482b452195222ac457385b726d50c4e595805186260d84028431386260144290924a86273bcc02883130caa492a189c3130d7709fc99d431380a2180402880a105162f54904895e85170d741d9821b86764e4208cc2e71da103b605684b9098e123c07640518232086c028425d84f250fa10dca391de6028410d80a103ca3bcc8b593cd0a0e1c9c34492c50d75086e0f282e721aa21449e685070e4e1cac74d867d04363d2c53391551499086e084917b013a037c03b817c83cb0b9c1a9833304f20de48a387e30ca64f34341892f1806263a028cae5023202845ea897f1de6278427194030a0e501441583290e4e1cac53080bb15623a6c33481f505ca042431885cb16023b1c2f085ad0d8246cc182828b00a20974130821b03ca07f418946e585ce194c9fa42178426085c18c451d896e48ca26ec5e726590e2605480a7129d04660508119071111e61aa842107650466050811905ce147423c84dd09d23a54550850721fa1c941948e9714f6090c09386d317aa257a369c10902ed137626e89ee88f32bc423c89f08a3b214432980e917aa257c5df892e82330464293827d1b11046608c80a08843041c05782a482330ccc17392fd0ca6046451c438995ca2a44210919917aa14744f08a6112fe18ac1ae818709fa0cec77f8ea31e822b7c56280bb07120d1c1778ab10b5a0ca48aa8287242e43f43b4930d09624924369468b8cae4472325c343249515963a7868a814302842b2801f0c960d9c368d24b068a0d0c4f84521868614822b2cef30c95025e26b85648007025c00146cf812e4b32291c0970a451b1e04b87328d17025c38d4661812e1982325c0a10c96007a32ac343068226fa325c4ed064609dc325914d039d192e328849784ee0c8c74f927d0b5a0cf432640a191a602843258bd5003e125c49786bb0d1619544c746bb929e149c05b944c8d173a544af835304f207d4786875d0c6e0ca4178896a8cab125c49783810caa33ec2d6895f017a0bba24bd11901761a2c4c784970d3f16dc177468ba23202ec1c086550b5a0bbc67d895e85df09bc74f85cb05de0bac753468180f6037a325c0a10bdf2f544bf45699d162dea050c0a1144e007c2f785688c07057c6a045ef803e195c88e89508b9b195c95145698dc6440404e85590dc6195c0a68d4102522a1c74a8ad28ab327c43a289be841b438c79d8ff8824b02f406d86790cf63a5c37d912124e90286779801f0a922a442a480a123322982050c54909ae0cec32d836d013a02b405785590e8a0d74573401f824a007c48c8ae5014a2af416e9210803f049400f80a1121e09dc946891b04ae23c4923923111c1073e905932f154502862e685ef04e24f8c13993791e960bd416e87650ece1adc3348701041a47fc2e785090142152c0e7856909463c5a2f7c5cd003e17bc3018277251a28ea301c323248e295c13b8e9d067e1f2c74f460184ee4a3493e8341154517be13b927d06820cfc54345d5a80a3d2c25787650dfe45ba2e6c125144d16961fe93028a9b183c90b452b89c21a0a28ecae7084a2a4225ac32304d61e0a24bcef312bd049624b8125092e2bc425a8497003e0d54550834f0b6e09bc3b54497892e12d6779801e892f007c08c81590ca602e424b8bd5096907260e48566896b16b44af896b04de4daa24bc6531065046651d84251411007e08c849712322b944f780a506862af412984b51542007c36b86c3202217dc2a18ad0896b24640528abd05ba0c8c4f7834304d6453a24bc119092e147429584e3096a046424b851d0a56138c48785070e4a3a5c7a78ac48a57278446085c5202233ec4eb86150c260b6c19f8d9f0f96366a290c33f13ad147608c93cd0a3a12d408c851d279a2b9c48785070e4a3a5c9588ac48a3b4f344f089f106460d142994497892e138c21084b58686))))) (q (q (q (q (ReplayFast.packedGroup 6 0xed46da814309e610f41e087390c1216e42df856b0992009c2c98f050a8a06c46e18d7102de1c446cb405b9a6e11a402d802681e313fc2198dcd09fe00cc079865909fe10cc234863b0c1246a401380f11a6e016e245805b1dde35c202dc05b0aee0b2c28f87550d62409a0e0c2811b0503c627f84db1aee10cc6e0800101e2127409b81c108b21ddc6da41c1971e13cc23f8eef09a610746b8841b0cba333209bcbd512b903c609384ff09b6000427980f10eb6109c05d93190cda3294053892a81e32e3c279847f1dde134c20e8d71083633343278dc704722b6453b8a9712b62a0c16b8b5c81d73bb4350873f03a236cc2cf8d66806703cc27f80f1076a03ac32c8dbf023e34346eb83c108d200cc6a080e102b601741d786ef05fa04dc27187031c6e1132019c0f309fe136c07883b501d619646df8bab175a375c279843d078211a40e58033029210fc24284d307f606542c98545075a3772019c0f309fe136c07883b501d619646df8bab175a047c68683c109e611a477981c1094637b40f784811af6134c7c183fb07fa1bb40ca82ab1dda15141cf80331b65128e2ba8f630dda1bbc776871d094617ea0e5cb4700d2018c0e5451b96aa335a0e0c0eb1de6070424b44a38a3617440198deb270636ca078c0eb01e6047c27f86591bae343448580f1093a128c4578917029709dc197878281d71e541da80f309e618248d491771f8210f4075814b0e0b4a0490b839b083216e42b5839f0b260fb20a5c60922ee3f040758127076a13cc21e875b2352047c27f8f7b163a05242d685b90ad62d1c0318593164a1e6c38282630b3e15840a587ab0f5e31243cf8cce8297138c3368efd0a0e02f40a58a808f5f1eac6248165117a09b445b47ab936a09b44e3479581e61e523d3c28116491e6e3cd8cc28f3f0344653479b9872034464f479589fe18248d4811f08663404078878b1b821e4624e84a3117e2efc477478b9ef6485c4258ef708b237043bbcf2f0786369a3acc4b5160506c61da92d707de06c41f941a186760bd41698107034113460348f0088fb10cc734410389fe10cc6e040f381e60cec23e84d920622d5c081810b096a02b40d0410396ae182427a843b090a01c426c811720620cec26881030235134619d836c88fb03cc30484d121ae11f4245876b077a1dda23ec0f30c12134486b814305ea11f43ac8fc088fb03cc30484d121ae050c17a91a909fe11f40b584330f130a049c7447d81e6182426890d702860bd423e45ef8bde277a268c0f30c1213d427f878b0f121e44219879500e21e6c05790e3010a34046e08c5309a2369a3cdc0f30f161e243c8847c8f2b0cec2428199087e410c03482f48f2313fc3c8807110963c023c8c60909ea12143ac856f0866410a3c4c60906760ed47e084b9087e1e2432d86f905ea018c3da84f5076a10f4304875b235213fc58e85b90ad6164c2f886210c4a41ec9ab878d093e1e3e4638bbf11651e365038bbf13391e2630484f50f111e2e079860909ea122c3b58489077a10fc3bb47898e521d6424247498e921e2a3c2ca070efb03d4500477984de172a29ac4ff28850ee6245876b077214d432d477785ea196a3b5c4b921851d6625c865a8e9f10ec9e34749861a47aa39dd13b10111ca605687288e6b39a4644815f1aa51cce1cd843f083a4f1a2c9c5930b2a0812256c3bb0c16122a07ac0f5095919fe284867f01bd1cbe1dc83ed0e5b184c2454729815e0aaa38dc4cb09091c5e25d809a8e1b10f410247058eb60fc49b241c1868a13843cc81c08def0ef495746af89fe3a5c74980c70486409495291828d4b10ec35293c6896b050c35742f5815a0bd20efc4f3151e4ecc24e8725096a2a320cdc143090e019c0ba40f381e6066c0ef864b0ded1c0e48087f7122d1bde27189130a0e1c9474b8f4f1591077e07981df0ded1be619d84b9087e196c1b680af02411bde07986f709c6141c0c787248def03cc9d987251d2e3a4c12190250bee1be2226d3b30e4a3a4c8c185ad204a17dc74b8243024e031c05d872b0dee1c9c74d935b08991be6093819b09fe122ca2183b5121513760339366889b2abc47c902f076a0eac55683952401066e079819b0b220cec0ce84e30a0e1c9c74d8a1922aa28da0cdc0f30336077e1a884e30899066e07984ff2886164419d819d0336090c09381de896b0ed484484c92379077e9d987250e4e3a4c74d90250bee122c9ad8aaf093a0ed4556419b9d2e066a079c1df01e612d413b86f9118a13744f6911f13a21bf618e82dd24311be618584b489bb127c28487310dbe21f44ed44b583be03cc8db84b5223e0f5c4e344b583be03cc45e84ff13be127ca2140f389fe03cc32c8ef32472125e27f86591bae4f6c27f8659084a3bcc4758a8f093e375a0e0c497038212d453c41c189c21ea40e04497896a239a11fc3230f0503de27b823f01ee123426e830725de0b4a0efc49703be279492586f5867e276a0efc4970616164419d819d03be271a375c7f71339077e4ef81df22a91b461de848a8bdf13fc4ee84330bdd1ae601092930c2a1802357c13d004119de05682208ccb04f407d81768b234bb42c8465585a60c62300c0210ada468a2f7c49d25e9176630b83f08b230424297917b015a00840a18afe8ab308841128553220d153687380f7211a153421288e68a9b) (ReplayFast.packedGroup 6 0xf9467d8a80806713dc02d8033027a10ec23481d11b9a0f041da84851b7e016437786f10e1e1cf46eb83c1088617cc253823f07d64fec0b48c5e827b04f402d8ef3235e02c48db85070e4a1c9c344805b01e63bcc8d780b103961abc155413d81e602c409e805b03d60eb40e58dd71d2a077a0f5c03301e602c402d813d092e0b9429781eb076a222c0f78599244a030c296830283df0ed4058803301e614bc172814111160a0415383db07360cf491285ad085a260c54a826f065e3a7a0f5c12305fa07ba09ec05b01e600cc0e88609027a0b940f541ef83de2b7202dc05b20e50f9612183e480b746a402d42fd893a0bf49de44a395860e54560405b89fe016c32c447d8b5a4e021c8c3ed007a0fca02dc0b101e6016c6bb81cb09c6141c3928e970efe08e65ea895883972f54494405b80b600cc079813d8e7210fc3049177076a177c11c870502922d1c03187a680b703cc304863b016200cc27f8433027a35dc59f805b0e76049c2f78efd09c625c434c8a80827b182427a80b1006603cc27f8103121604f45ab80eb039509b60a091c90a5a2bfa0f5c3b51b7e0f046d18dd7004e189c94981eb200635ea11fcdeb1bae07fe3a08ddc827b04f432c41e3876a4902075c43b090a01c47ed40b189fe03cc11f80b1235219640e880eb01a611643e340eb88fa0e449d940b1847e03cc07580b1029607fa075c4ff01e608fc075843b04da034c39c843303c5072e2198b3f039509b613b8dd904ae248a11fcef301e600cc07584ff027a19640ff832127aa17cc21d827724f60da40e880ef0db22c0c2328689028a051c1ce93b105a600841cd926c83ff09dc11f847c827b13dc21d8609090a0ed409e40eb84da03ac0ff80d306422dac8d48ebb08b30d1437a426d81d607fc069832104ee09b42268369088b0cfc4db426d96d607fa0eac33f11d103ae77981d527aa07fc190827706d207fc36c86891d0e3a6c0ea820108d213fc32c81d107820ed46df80590dda03ac7b241d583fe00cc0ea826d0e4d07563a98609242e3dec01985df0ad608e4211841903aa17c44048db51abe37242848da7004e35c4222867084db1a249d88e87013a03bc30492171ef61f042ef856b047210641c28ec7011641ec9c741ff894603cc0ff826d072348f41c8864b12650e4639886df0e4a3a5c30491a922ee049c742920b124509b607984a308b207fc07980330bbe08e477987310dbe1c9474984ff0cb2147c270885b0bee45dc0a08dd7093e44944524239876a18247bd835d235245dc41291c70e0907fe27f80f304da128c39886df0e4a07440ff865909fe03cc21987310dbe00cc8d4827706d60b549d4920b072107fe74b892d0efe09dc4ae836b235208e40ff897284db128c39886df0e4a3a4c01980f304da116228fd20b12c509b613b836b05aa4ea427f843304da147c27091251de60e461c8895a8a3f0e444c3426d886618248d492170b5a1e2c136895a894703cc9d9847d864609dc9258e9f067e0d042d689791dba255a22cc97308af0cfc925444d84d62c1a213cae3156a4b444c1441ba1b20892203c5310a4a182c2fa862087cb3bf456443ad93ca2efc54a40b18162034c06c89c28163258c058893285fb14ac4be42aba58a260a11cc9ed01a6262a0f7c52b12f5079e1ce83f0836300f48224033806610ec22180f308d206c40e883c1076a2c0c0f38dd71b7e0164377870f094e05547e381ef0b56343202cc3af1f063d8c02c8d7b0ae2335c7dc8de683df1bbc38784a702ce48320f3c43b16060ed41e081c3088611a44458145028e375c7798dbf1e0a35ec7c186ef0e1e129c906816702d2343493b8c5e83a313fc98d41b1806610ec27f81b10e7219620d8c4ff09e600cc0e8812701e606c421986592352078c271866d1dfa141c05e87311502255c36f87c883c74c5c0e041d196ae19620e5cfc7250205240428017273106c621d8659027b1824203412389fe11f2078c0f102460f1469341239b720f4c62840f19b4a36ac1e68c4e819f00f4023817480bb0bec1104033819e03c41da803301e60804234813d160645dc21f83c102aa375c6df8d4100ba0ebc37686ef0e1e129c0d88deb0c2205ec0bb8081024506c607584451a1a36cc0238122827b03c427980cf006603cc27f8bab175a06c42409265027a0ed4279843d07f60ff40ca85930ada12d41cf83f0836300cc07880cf02820ed46df8dd7028604f4279843d078205542348fc1004e15d47b186ef0de61c3c35884a71b7e009c2ba8127078237340d881cb244a0ec404081d10b2a0f942fa87ad02da188a0e8c62127060fc20e5c22d08ae170c2ca8f290c4e37746bd816f1686317a0d8c1e7050235ec6c893171dfa19b405e81e2819f03c427f80cf22ee182432c40cf89fe072c0674193959e3bf44f640cf89fe196427f803301e20ed4279843d01e605040d88143024e11a431587390c1212e4266828103de033c3278b6505f60c1c9cd9319228a4b6a067c4ff078216e42b585930a8a18942ad8563044a027406781d1262e09ac0c9893683df13fc07981410c121ce426684b90c56049c1da84f3087a11a416a816f0c3e0fc4067859f03de15ac78f939b16c907be1e08545073e15747cb831b03a24c5c27187d1163107466c083ad1b0d06c60d881cba35219620d8c14102860ed42798fb50cb2)) (q (ReplayFast.packedGroup 6 0x8c409e826f07fe0e2c09b404981860ed4846818706660aa40fc93c722ee12e426586130e660fc402481ca85530ed419986150c3e3f041f8853f0876167c0e5419582f2065403b803304c602ec012825f0463037433e872b0a0e13845ea8942832b00cc012825f046200cc012825f032a00cc07983b509e60dc41ba826302f2097c7a0814507360aa42c786131f8210ec09e85cf0e961c04283850909c24e8a154c3f1008e04f40a8c151187231340b38c54846342340ca4227a1ce00ca0e5c043073e04020c4cbd5126505e601990e703dd040e292908681ef133415340f389fe00cc012800101ee040c199827906a6087c0798188824714c42cb40f3a11a097c9e885070e4e0b9c1a9827905e207d419984f301e608c491f8eeb0a4a182c0e18581039503ce27980bb03ea108c2e185bd087a0814079822702f244dc0919352844f049c33692bf123d087e0fa930b010e00ec95e418988661e4c1a9827903ea33647758143255d040e01980f706a609e417881f504be0ccc045810306ee0b5430a861f1de6087c00093d103123c2a10fc41509e603d42668484831337045c78c531b860c641ea8285143a233c0ee899a82073cfc3c985851da2185481f929481ef00cc12f81890176040c84680f7177e4edc5d841f986ee0d5494041038066097c08181f8832743342454103806613fc219808b004a097c30f8dc30206314c1ea819283f3022c27f84330206314c6cb8169027b04f44634189831200cc84681ef804a097c0ca41e98716374c2258da8832b03dc5df89370a5628320c7d3d101ee1e3c2838bbf0e4a24dc506865f031e1e320c4c08b09fe10cc0c4939c832724f42958a32831313fc219808b00660dd408190e718a6365c0b4878e824706243314101a2120892058d2d3271d01162e9944a804b0114019802505c602c404640f7934610944ca40b1808a00cc01282e3022e0bc419984ff25da0ddc07b8305060e4a1c98381ef032a10cc1da80b11f4601d4030861307e102c627f8195086600cc01282f1008a0ccc12f82e306ee0c1418381ef03d20ed41e080ad250e045c98392ed01ee164408092eb00c60ee458185f7244a16b40c980b1093e36146b98db7206e333a080c3b525da03dc2c8811707e24d5c30c86130f3a0ee43ad91b1024e16b4080849f024506560198025008a0b8c1998377060a4a1c08b8307260e16440fc83ef032907e6975808b00c61cba0f7c33305c64bb407b859109e60bc412f90a9033e166425c84bb163a4a0424383bd082a4bac9c740b181622a1409181291379064e0f78bbf1e6623d2091c0b103264a3c4de410183de2efc94788f480eb3e8c03486d080bf019c243404580ea00cc01282e3022e177c178833308d20114057821903a216441bd8d6727760f041da81e9060a0f646df8d7b056a36cc02f83af02022cf4376404580660094171807527ba13cc08b82f106661644656819f054a07a425c804502464a04414851a83df39d4462412389fe2c0c21981230e76022c3c893ff191239b4722873510f2380203ac033004a4bb407b859106e2045c1718185066607bc056821903f2065c28c821f04320274019837104c60b8c178825f066607a4113860f0c260adc188807501764f448e0850680eb0ef4154807500ee19fc06f867d0e56141c27084e30cde127c46242a98c160ef4279848109a60fdc1fd93d10e1a141c2b3872707261bec201422780660bc41de84f304c60b8c12f84ff0e361d6c245821525020aa458e86250b5a4f442c7850722721caa0fcc4f306da0ad415d84b9058e183c1de848483df00cc199819f097a12ec25c82a525da03dc2c884f30bbe0bc40c2825f09fe011430581ef077a121c9408b1d0b323eb43a441ef8b224bb407b80330666067c15284b9022e3c04581819591a2040a022c4b90ed644a42424025808a00cc88e802481e7089c2af8220804b0114019833301e6055417384210cca07a40e88d7b078218041da80ad1b7e32b40cf82a51f0612e43798b030cea05ac0128c5e81e713cc022818501e607bc21d84d90d52405c41c819503f216742d042fd80c64baa079c1e903a203cc0ffc43b0df103ce1e08d7b076a36fc7c186f10e7a375c7e086110c2e07fc6f54045830a00cc199804501e607d41a98ed10c2a0b9c07ac2a709e63f0407a800106310aae1eb8900854f132c2ee831883bf0f5c45c40f38066077c26c8ee30876061412f84f30d4a1aa480b860f0c2a4c3422f82a706e2085407986e714010a9e1998377060e42ac11140f386e2085437380f28137008417a809a847f07dc2d241df83be00cc12f8045047e0ccc0f782e70842199415386b9015a07dc2d2819f017612e458181270cda2652153c103093a26ec2278a7683df077c02281ee847f19bc1eb8a78842706542ed928883df1e343be88c683bf01145df81de83d7478c199821321d1077e019825f27a21bac07941cba6ee189209ec42511ad03d62ee848509120ef478140b18cde141c3928e970efe10944f6404580660ccc27b8355211a3d049778729028a0a9408d8045016207d442340b1806613dc0b9825f027a1e1405880f501e504f6019908d04be153446b40f3884a2862058c425146d016e1ea83cf18e5016621d90828067016c09e843b016203cc01981cb03a2138c2838b030e4a049c74b8efd0efe) (ReplayFast.packedGroup 6 0x1c2c395803309f201f492386690e4e1bec08985ad0ef2280a089c35d242e02e497d85f70c26183c41080f907360f6c093904b266e11dc21484b308660be420040f982264b0203ed247092e01f42fb92170b5a0df203ec49909be140c39586690e4e3a6c1ff87790932137c281872b0cd21c9c74d87250e1614fc41f8aa7025a16d413780f908ee3af431885cf0872151c2b2807c89f3125c26f84990ae2140a1bec49909be140c39586690e4e3a6c3bc83fe849f0a4c2a69247052615340ac8293092e126426f85030e5619a43938e9b0d12153427e835d0ca6093c05c85f70b5a4b141be855f09f10df61be82630b95157e24c84df0a061c94361855f025a0d1c16789388abf0f5c4b2454d8aea157c2a689988aeb15d414980330142126429386531ced15d624b84990aea0a4a2bbc4df093214143938e9b1e96137c34189488aeb194c6eb45718e4e3a6c89e893a8ad714143938e9b0c61153626f854c8ac73a6c9ad4535863e0c7452843f989be126444742b7a34e292a149c0330526028424c8534852700cc14980a109320adc175c5271ba10ade01982eb0142126426f8335030a14143938e9b0ac60b8c1fc835527ba4bb41bb81eb8c62071c2f081eb056d158e26f83d7143114fe26f83d687f3268c9f68a2085d700cc1758b4b07f2263c4a9847d89be50121fcc0a1170a2c32175c49709be126428187270d124b144a1429385d60fe41498ef306aa11f4171827d0fc511f62709405084a0f5c51f429387f200cc05084e1093214143928e931fb20a4c29f43f987f23bcc1fc80330142138424c85050e4a3a4c7ec87271d3610941eb84fb0c6229cc99285e105c64bb4410839a87f300cc05084e1093214143928e931fb20a4c1fc82f107ae27121fcc0330142138424c85050e4a3a4c7ec8293084a26da175c55f09c2126428287251d263f64175847d09c212641bfd4390a090bae2af84e1093214043928e931fb20fe41bf827909c214043928e9305d61c9a1bfc52b084a255a175ce9b09c218dc17586410b5a0dfa2afc03301410fe601980a109c2126428287251d262f541fc454d893214143938e9b28522cd223ed405128d0fe61498fd9124d0a4e1a88b3481b7120c310407984e20792019c0331de6036c03c88b28387070c14940db80f2009406d825f09c601e427f80250a0e1534393872b11ca1bec33e866908f90ebea0288e4841748c447240db89c602fe28387a9075d01e603c91a9006501e62af802500f217544d9407980661384283872b0cd219f439386fb0d6a08b42b180a904ea082c06f8681080a036c2e585cf0a9601e41fc80be8ac700944c9455f8a9a138c28387271d363d2c01284e30a0e1c9474b8f4f14b5153627185070d5e1c9223ec0a904ea101406d85cb07ee11f22a2c395139114fea0289a8885b46a48db4383865e500a17cc39307e102c61c18f4a8067175417c8025016211a446c881317aa251412f8a4909c24ecc87e83d70e4a1c9c1758a3f1d2e3a6c9f8842d05c6045c31885d10b5e16cc52285e10bca13cc36387510bfe4ac44d28355264a4ce401942f9816210945df919904be009429389b317aa13dc4a9817305f23742297cf4b1365147e7a58a488a370ed400c44f9a27a0f5c4aa43fd8e4a00667498e9709e646f41219025099200620a3c0bb2649002e0c284d90d4a129c113814707fa002a04dc2d3013513d62d48fca899b041c3e644af89d62d82253c18526e5127e17086d288b30d0c22c4497804a0282244c33109f1118e1f5939488bf13cc4fa4417876217f2203c4d51001100e1a083450686270a1ffd35b14e90fee36f920a87cb00945df925087b33d2c52943b9a80a3d2c257910a875f501446f43ad94ca47cc4c1439f863e1d7a1c5c32f057d0dee39391bb0e5502c601280b106f64e2490d437b804a02c413b921a862302a452143039d460c1c38b8842840b177c2f8820484f72a548cc8a64816313cc0588303087a09ec01284ff0cb2182439c9177087e1c147bd81491fae1d5c592430384f613fc21980250562360a154c615091502c61548415076a09ec01284ff0cb2212c93380b085530ed427f843304f60ef41da939d25b23d42005c1c3001509ee012827a854f185424440f58c2a03d214dc03d1e3d0a362db87a48463176c32a42278c5e4c8a0fccf1520a2088a0f7c3550065074666d8c6d01a232c20e5c29b1a3901a60348f02832b2f54450418f8aa64d1a0bcc43b027a0234042413d807a00e4230408d80c6019c89b4083876a40d2024c60f08c500ce2798f41028a0e6a012c03300924474024803301060094046413786320a9c2ed8488804b00cc12f802505ce063c01980490666020c84241018c16105a079c03d2795020e01981ef00660d54024833306f600cc04184f706aa3d0487380f308760404414909f007a11943088fc0820313dc7a0814508760ed41cd8fc1073a1762079c0250066439c05d825f01e601dc131823081e700cc171808309ee0d547a0814521ce012419984f7030e0ed41cd843d051a4a242c9840707e20e7c102408383a2012601980f30092020c1a982f103ea0ccc768861505ce3f0426680f4810701240668226809301240f780328093009401980f3211a06540bc80bb04be0ccc064804900ee4b949c580830442089401e8039061a04042ad82bd08ca))) (q (q (ReplayFast.packedGroup 6 0x43454a8a43029e07ae2958958829f043454a84e1067206742398a8f014212448d3410d820a08e207ec01f049a03f400f82e3006601f45ea81eb114903f600f80e300fa23aa00fc10d01fa007c071814f051608f4199827d8ca6450211ecbd512cd053e0a7801f084a2f544b7414f81fa0434071801f004a11e455a91cb271a1fc2086c14f01fa038c00f810d0dca292c4b3906d0ec104360a780fd003e038c428810c829f03f40a7908d003e028426f81d3047a10944b7423da38a109452841d385ce09f4059414f803e038c086d199149503f600f80e301fa043403e8bd5114d043603e815911f103f600f807d084a2402059c3550fc5007e07e801f047a02ca07ec01f01664ca4059801f01c635dc05084df01f90416172810922f6203401b817c8167007c24480b281f302c44a340b3803e038c08680f91f9200941ae84fd25de053c07283371ef6030c41a82810512074c2f98105057a02cc97d938b08324e3a0e9c4ff071a09bc6c2410d81c601f41ec88de81f30d740868025092e137c03e85070e4a1c9c395870b1d3619a431887790bc216b490b92fb0bee208407c839b07b6049c99b8beb244a3d84486410d80fa1af207ed40513f1007e071801f01fa043484680a109be0b9413685070e4e3a6c23a915924e1043600f80e3084a03f48f98a65004a472c34140fd81fa099c1aa9189211a0b84198818709fe09b41d4847509f6001c004810d24e2074c7518ec70bda17cc3078619056a05f4316844109b64d64187841d23de107c2c6858884db0d5413e8e9084cf0b8475a810922f6090425b82912649071e0f98267245a051e2f081c681fb051c4c184e105ca09b4012897f12e23f642fc87710ee6199c3808501092213ec4be85f3020a03f4751426da332252207ec26d12fe0b9418282fb0fd225f45f58127131a0ae407e848c828f090422b401f828e038c00f807d1156244c1a784e109fe00cc050844d0c7e1dcc380911f070d11362fc8902803f01f4212801e83d70d543f1833109f64c947a092ef01861464152941b2551007e17184ff1162447c0f5801f09be0e1428041eba7ba0d543f18331030e1c9c74d8f4b11ca4bb40f5401f8066007a1c3c38d0a01051e071842500fa244c03e80331236137c283872b0cfa029c27d814726c10e1624c8491122d02261958088849b01f4473423d9ef60d741728387076614b493883850bda09320e3c6c12672071a0f2c5f927e1038e23b83610562038c11e844d03ca28fa226c36118b60d0422686d71d261fc47a493e3014235dc528423d847a11de19187d9092d0a5e1908532847b11dc1b0827f05620a5c23d823d0142137c7a49405067e290211ec2e502821824009823d0b5a29043a3895688f70d84158920883ab35dc0ea429785ca0a5a23bc36108af0ac413f84ff264d0e1e1ae8387070a04344064297821245ec7bd82919f9605f20eac4df0141038e1b0807d01c60a4414b88d9092e07547a4429783aa4f8a148c34109fe00cc7a4801e84d30ca414b42098652179c89384350926456a101c1f304120a44101826888a3016c6414439801200140a9405b80b604ba21bcdd118b2059468344299a0633d40af8c388803321461883c918f50ffe50b8287143d0c7e81287710d8a150a134c26921e10ade18f82b687f30c8c15f439f868a3aa20dfc69323f106f60de81bf0d990de621883788703135c8c8437d9da644921bcc3b50a2e3ef217fc329065e229a177d2e91e950bb627282be8173194405c42b7856e459a168c3cf1c510ade589839e84173c4446541fb85fe07ec91a4113a3f216dc08941a581521d120cacd851b0e0f3c6bf412f9c8239941e88c8481c709bc13b88ea813f235404f80e30a4e195c6f14125814e02ec2b440e38d16038c0ca91010a921b8c04e88b70e8a2312071c6570d16038c3719101013a049426b81851bc616641bc8de70b9216dc6e68ddd11d210c42a990cb259223b42d18db301420e5411388ee824b23d4137812481c7038c5ea8e951149038e5ea88b1114a0e0405e80a38b5a0bba04fc09f01460adc3b486df0646241c11d92aa8007038400140a3813e192c19186370ed21b7c90580a3246204bc071845711d104be22b88dc81c70c8c31b87670cd6025c13b927d067e494c45440a388ae22ea04fc20b12220b44051809f11bd028e1b38642813f13bc04f88bd06ba1ee4815409f8676240c1b388eb04de02f409282ef013a16b42d885b527d603bc04f8e9723f22f4c487409f813e028c04e83490f0e19e43a1875d01ba173c31b935b0c6235bc2a382ed11f2485448685e30a46198421b812f034a038c34b420b86fa0fe448e8913064618dc3b486df241623d49258343118a025c10543f9a47a23321eccef30c850df61be891308ae24221bed23d05a32f5445542b7a3d22442149c54f0b15093e2f3845082271a6c3b990ea80fb01f401983f9014101f6149803309fe153403e81130142137c24c85030e4a1c9c361870b1d36093c17c822d019a17148639011024e17dc40a83d908f62fac1d5842908660f0435382d105b20adc90a8a2485f3149c13f82b11c51093e0198113014201f42bb411380fa0a4c2a680330ca602e42d68159016e028426f84990a061c9c39586890cd245ac293944d258a1de44a2407d8526153412784ff092e137c24c85030e4a) (ReplayFast.packedGroup 6 0xd144b1405185ae0e7a00cc4910141000e001828f003211f40f5400380060a3c00c81eb09be007c02884890f0226aa028c003051e006400f89b300060a3c00c81eb003e038c05f925d135a12441464003851e02fc001810906720064071834d03020b9402a81f322f602741074003851e0064071834d017e07ac02a800301621244028925d27c625f2001c0bf2656000a028c28f003207ac24880e3069a137c05f8155065e01447a54003851e00640f580e300aa03e40448491017e05540d5832f24ba06a417b8ec5000502261a684df0422141409a87310dbe0bdc564808912e103e6147801903d602c42488055017e0b94071925d066206441c140b1851e00640f584df0a0a1c9c74d8f4b00ab0154147801901c607ac05f80b1036e4974248846901f2093452a41b7869a137c1088505026a1cc41fd8a5281634cac05f4055851e00640f580e3017e49741a684690162087402a41ab851e00640f580bf24ba0e0a0d4c239158502c623481cd036d01561468a5a80a31d743b38e970cd60142001c34309c64b7c0018ada80a306a4001ce97030206ac0de8002803302fc92e80511de602c405f80190212081402a80a109be141c39387311d361b7c91d833f0579015677980bf003204240588051040a01541bf86d90dba3a6c380850709c214ba102c0bf13520cfc13b928d1e9226cc02a89ae80a33bcc05880bf00320b94084833900a23ad442882a5097212dc04e820521da05f457f8fcb00d6171c2d683b913522c2c4d940519356501413a84df085a014211cc349259204d43238ae2843b4b2409a81b7042102c671b80bf0032138c08480b110a20154050940501fa294a058c4e30162501400c80a11de602fc1028a652592294a102c109054a1d5c9dc8153093d02c600e82eb017e00641728109067202c475a82a506a6127c25c84b721da05f4093806b061a3f2c13085ad251e3bf452d40b189c6299452f849d0a0e02c452e41cd89224b2452a41b794d6124453740f994be124453040b1876a0ff202ac2e50bbe182476e85c10b76115410293410c4900660e680b109c6006428287251d2e02fc172805501f2254c1a88bf70486049c339894681f3138c28287251d2e46a405091f901f101560588055003302c427180bf05ca073410e894d092212744a7894b036e254c1da80191e150876069821d23520284248916b14bd087614780bf02aa138c19785070e4a1c9c74b86891d363ffc81e8449103a29ac1218003018d073600e80b19de602c45ea8920816302fc17280b11de647cc10e81cd04d908764968491093a028449581b78bbe18240db8edc81633bcc10e80b1124108768f980bf05ca3bcc4d685090e4e1a2474d8fff043a03bc22585e1057642846d441b7836e115210ed03d22462482029c053043a2c8a05fc28f050a02fc178849709be01f416585070e4a1c9c74b8e9b23d20a2a05fc2cb051201f411c84df017d0a262448357223e0b2c11c84df070a01f414492c909be501446e438580fa501445a4357859601f42448033279a0e1c1c28356870f227c8e288b4870b0b2c24493cd280a238496488dc8707262c964897286ff116491d423980fa00cc11c801d11c10d5e03e83ae869f3234621847118f90cae7148e730b9239ba187ce4908e2352a165c28f1de60a12148c5290a4a1832142c01f029e07ac148807d09120a12144c4df070a469c472428589be0a14165868305110b2e21288c4850b447c14293f909221c941658e93256a2312142c285117d0b2e1a684df0a0a084439281351d264ad448442bd9e9626a215acd411a620dd4697429183d6053c00f807d04ae137c148868311550a4645e834d08d213fc88f838d042204d4481428b917a47e448142899162044c4544285920a4b2448b427d851a27920f5c1eb0141064619581f3069a060476a875d0eca1d9c36686b70cd60a143f792d50321083e7a5832d041d07ae0a78bbf03d600cc0a7801f092e09f48cc8425136509f6170833106ae4c7a136c93323e626ca107c75d0eca1b3435b828524de083a0f5c1eb014108e603e88c083d7053c12b814f003e0f920a7c0e3029e007c4da84e30a0e1c9474b91f914e5053e0a780e3047229d4173801f136a29ec12f8a7f03d629ca11cc01f01c638dc4da40e3829e007c11c826d01c507ae27085071e663bf439282c5059600647778d6a81c70a2413e80e317aa125c964828b03d64354542428ba5920d442488211024e127c4ab428984fa038c27084970a0e1c947498fd9136d09f607189c3092e03f454540e384fa0e0c071423da80a2912071c4e3047a038c08484e30a0e1c9474b8243024e2bfa13ec9a5039a270a136c489047108f6a0289448473007c11c89951c6e08f2126c81123f108f64ca8497047a3bf4540423d826a2a0211cc01f047208f41588dd8847b138c87c90fc847326e44d2844527c507ae4b192c912ad0156271837e800701540018190829f007c03e88b7006623c4271810d8a0e1c9474b91f911d103f609a8efc81c75014524401f81fa007c071810d14ea423453d84df029e0ccc13e8a7f0a0e1c947498fd914e5053e071801f01fa043451f814f23e625520a7c01f01c603f408681d314e904360868bd504ce09b4994908d01420b844ab89631fb21dbc74d863124d611d2086c10d152a053c12081ea829f)) (q (ReplayFast.packedGroup 6 0x9fc158852724ce3372012c003004a278c4e090d510a227ac4f9807da2aa13941be4025800600945498033a1aa214454e8aa522aa1d747498fd9151100960018181017a0d3401990d504de3bfc53181f304d21a540124033800602f427383290066214403c91550eba3a5c91582bf15a901e600182bf15dd00ce00180bd15c245543ae8e97004b48ac563401f84d60d049119204803b139c57e401981d2000e00f8ef3003a00940a580330032000c05f801f04ba00740de80c113a500960198019000602fc00f825d004a06f426f89290646077a019c019000602fc00f825d004a00740de92c91c6e14ac4b8401d8066006400180bf003e09740de84df003a01e44f28459052d01e601980d3003202fc0de8003003e097400e80fd159100ce012801d1285006603c852b003200cc01280b080f300640198025003a25bc48091f314a2125c24c8078803306f426f8683006601f400c8333003e09e40449147004a300c4924089837a137c0198025003a1a0c4b7407d80660224091807d01c5048e012801d0066007c4b78ab501a63bcc4e840898112038c19787d90379038e01980250616259a044c1bd09be00cc012801d011225ba03ec07d029623e2058c07d114d022655a8297067e2aaa03cc49728720b22012c07d003e00940588088804b01e401280bf092e02c447b80c186960792058c80500f1022677981be80f300740128079118a3bcc00f407989c6007401280bf0555009603c80b1003e006406081bd09be007401285070e4a3a4c9e740799c6e06f403c92c909be006400f801d09fe3ccc60185070bee1c94044865907ae2a9c2b582e5262902c644b81bc80f3192c0de84df003e007401285070e4a3a5c8fc8ac8804b046400c401f804a00cc00f4025803a009405881bd0245009600e8025279a01f40fb80791386231428387310dbe2f54905893321aa279203cc42500fa053c45b86b300f2248c86a89b88163007401293cd03ee13fc28387250e4e1cac3988e931d3619a436f80b1000602fc19b80e304de10944f6849117aa1de490589330b5a09f4318810908423ad4170917b0bc212dc25d809d015a0ae45b8837b058e0edc21940b1803a0f5c0584079803a100c3cc401d803a02fc03c81d4821b17141ad927880f318ac001835b1d7207d467d90110b8a0b94303860f24e20ec41308f07256e05ea00ec01d006601e424b8897003901e603e801900f2236a00ec033021a00744e381d500fa23e49238018803b00cc08684e3003a141c5258725092e3a5c8fc8aa683ab081401981d4840b0434019801f133207de0198bbf029d077e493833f0a6500ce012853f014100960198025003104368b5810c837f006400188db003a22e20dec4970031043603e81bf004a028426f810d07ae007a086c1bf03ee009405084df037a043445b41bd837e009405084df03ee06f45df81de83ef450c0dfc1bf02b200640fb88a523e623620fbc01903ee2f5445141f7837e007c00c800305fe3d2c0f9875d23e650142589115115106fe12f8019000607dc46d88b911fa06fc47b41f78032113c29f88c0837f06fc7a5409581f6061c27d848d099a0e2404a8ec081db03b407d84cd03d6003c17a40ed84360ecc182833b033203b41b641eb89f6041c07d84cd07360c0a0f3c5f7059d076e11182250ace07dc9d741d3863a4d12073c33b030a08640e981db033214a4073419f896e067a091c03300fa246c019807d084a23c2022c045024617d20ecc43f0eb1075612b814e83230c740c841d3a3c6085a0e6c14f14f906f6147828481c70a3c071407d82aa01f20dbc265040d00c601882928033175400c84e307ae000c4fb40198baa00644c941ab85ce05ea0d4c3bd0551064619f836481b3011c1f840b193a21fc40a740899d2e3a4c41d82428033006477986e50111026602184650c360b3200cc01901123bcc13f82b109fe360c1ae83b31ef610cc20c92fb0a7902260588099011202c400c80a109ee05047ed88690bee4f649f840898162022404cd08d01410226058801901420264434808912a6299406c8a488113006405880a110d2026404491b90d221da41d680d90a3d04d614382d71f3102c600c84ff0162435432c8dcd033a0bec085843309f60ecc1ce80811d4611940be84150c3a079a058c4df1de6007c05886ad0a0d02c60588ef3026a10944a24135834a0bbc4ab40b19de6254c044d19912c5014618e8050803300640448d770162028477984df02b208f415881352332295209ac34723323d2452f40b1803202246bb80a10922056477982f881133bcc00c81d30032022407c80a08113022477980b109c208f400f919914be2954191826b00a102c65359199153d02260448ef30162028400c80f9a39205041c48009020e076412240b1803e12445824089811202c4846886904f50226001853501f202848e38869067a007c9df808881f33bcc24884df27aa000c29a93bf1e89006600c81d501f227ec8e2893f01f302c46bb801881633bcc00f87fd0141006600c80b1026a4234779801f0d6603e4571413581620064779801f0d662bb453584df238903e6535868f153d02c649f801980323bcc76b801e803302c47798019211a2564212898280333bcc00f80f900322c1207cc7fd131d02c6779801f00aa0c741b093ab01132bcc1b440558682) (ReplayFast.packedGroup 6 0x4da008c00326f9003e00e80a100220e0400180e9003a028400882e70cca108419d818500420dc4073800f000210cc04a8ee3097212dc015814300be06aa015c2d304620c6411484850bae2ccc312400f803a028400882e70cca108435c800f015a01447718fc1097a00aa010c011003a0284173842106761f8c18380750866008404ac665015a0bd425a91fb0ded01d6173866508421ae403a80ad227e42a203ec33b05a60bd4110407588420cec33287e30c020c1c33b402b867606143328601001e08c200bc01703b100868a290a880230cec00e80a1030a067410d803503ea01f427584d704923a3c5958513001e00440a1809d0d720e8c0008137004212b419e85f700ea16b42de824b04a2025413b86130c1e18546be8d691a5e361c0ca802b1b190256515863d0ede1bec74d935b155a4a44557407d80060074050807d0c12094a03ec01d014200d410d80219602435c25a86d1004100d6076801d014200d4304835f003a028401a86090676061402984d7049200441098fad00eb050c2798513077a05fc30a84c923f610ba029c00304a500d600e80a1091e00d427980750cb612e4242876b082a0cec0cc816b0f1100d600e80a104360cec11f84b5091646fc3b5836d077a00d2028c33b097210fc0d080f6806b041c07d809a803b000c00e91a10149007600e8053231e01f404a805118b601440298b2b00fa00740aa8ef30c9627444d3827701520bbc1398fb70812154401a90ac80a3014c747809d1dfe007404b807d0c96272c191805108110256508807d80a600748c78053225a014c26b801d0132186c04a81fb050601f4085819d2356119417d875700863e7c66c407d80a601f459580a300a62cac04c82d5012a01f40588b73041a034a058ca2b08b202c413b81e1134502c65678277183102660298b2b003a11a404a80991de602fc10680b10146034e293935b0eba3a4c7ec84a315822b0c2498e46817f042c8d58757017d02c600e805301323bcc04a8b2b014602c205fcff902ee4ee40a940b195ba2b8c5328329072a02a4204409580a62cac00e80970132028c0298e8f013a3bfc595809506524d6c3ae8e931fb2128c20440a388b2492a04ccb7300a5025677f80b080fb3bcc00e40538006014c00e8ef3155201f4559811910a2293c1778abe80fb09dc001833f139e47e474b86d70e25014e03e90d5012a21440298003143e0bbc51e405380060ca452c8a6914e2179c0294095803a046403ec025003a3bcc001924c804b000c514401f8006298c13a82530a4e02a431b8e9d0e3e1d942c783930d6e40440fe93330c1e072418a401d803e44bc00f91a1004a007453a8b2b14fe29cc3e28fd8803b007c897801f003a139403e81cf0562215a03ec01d09ca007c8d080251d2a0fe44e3401d803e2cac8d08025156a00740e7919914a10076191801f165600948d0801d13a101465b98544803f009400f81cd0067000c052401f8006009400f88510066099c5548abf01da3f641798a4e8067000c42880a500062aa44e78113157d007e00f803305ca09040828051028e0c8c13580a300fa014e974863480a3000c0e38a628067000c00f802501da4664527401f800600940528003139e2acc1918cc9003d009601280330a92073c26b82b128622cac02980d3012a01440ce810b23560bec0da875701223f2c04c83b280a32a7c0288a84812b14dc5408fd91529014e01984d7004a152405f82b104fe179c221846916e6014c000810703d602546c640d38066009459580bf01a6135ca188b7301fa038c2728e4e81c7466453540d38bce10d422180d3017e11a40128033165615245b98053056203bc8aa930927be1d742498e93256a2b2a069c0bf004a00cc59580d309ae50c42a48b7301c603f60ce810b23560bec3ab905f076605f4021861b08c9038e57181a514bd034e019802522aa1d8c384875d1d26179c21a8443017e11a4595854916e6014c07793df08a6124c2518fd915b9014e26b8b73000208342a482b104fe3e4c278818502aa3fe41b6875705f606d40d983b309ea105420780231d82461c029407985f648ca029cc6f1bf2387c70a8579078e014a019c00300f200cc549922f051e4dec194802501da291c138915e8067000c03c80328147000c9968a7080fb000c8cc8a5880f3000c012807906c2094c7e48f7b024e02ec13580d303221b5c36187210bee028c90b407980060ca401280e304a6435403e80fd09ca3f643b78e9b22aa01e207ec00301da4664538407d80062b5403e8acc81c7000c428919901da298a069c003233203b452c40bf81da009605f802506c2034c0718b2b1dfe4acc13f80fd138601444db40fd82163fe404e8b2b1dfe482c5bc8cf90dae1b6474981b7256a26ca071c00302160d841949259138209ac77f91ab136209fc04e81f30c720adc14e8b4d0405034e05f8995004a02fc0608b2b24161b5c36c8e931d36455495a89ec8183000c4d040bf8c960092044c003143d0096012912f01120094194935b0eca1bfc5b98a8d017e0ac413f8a430622149c74e82d10e3d02fe7478eff013a4a445474089804a44bc044802506522cac17689e48113009489780bd004a2cac05f80c1011246aa060c2b11d2a03042f38ae281833a549968a64817f3bfc74a80b195c6135c19d836d01de08245b98adc8113)))) (q (q (q (ReplayFast.packedGroup 6 0x4240838033026e02b407e83270d0e4b9c044412f8212041c05680fd01823a549a5812e82c31d749ad41098ca60062056c421001e0074084917b015a02820a5c4d71ff20db496c80610369042e0d9800d0215050641681de823313548409110822703b43ff410f8ae640a2076c539008e4fa2064c4d51f41007e00f8d4f1c62057463e401f803e35240af8c70803f05840b48c4080270b6c16e81e08017002c0068053003e004c2d6827726f1002e5ea80c9001603b412f811281db4d6c3b28669021e3bcc076410f8b6e1de207cc1f702e60722064c03317aa042a005c033006a3bcc005810b032a07340f0819101920cbc1a082db16d60d8a005c035013e3bcc07e800b040e1afa064c1cd04d60642061c4470431017e053897c806b472401a814102f605dc01c80c3098e076429680c9021e03e49f94035a11a21a416a82e5028213dc01a8fdb0ed61dec07c8025011203f409b810504124b4476281d2806b18540a091c9006a444c28a84b9082a4f1a01ac6150031007e779800b83be002c5ea81188017007c0a58521006a06440d080530c56002c15081ce803f080400c832d003e017a111c40118620f541e58e54840712e485c41ef85f649820e3c55d0445056e0b48d3882af10a40ad815702ca34e20adcc5502b630fa0d6c6131f81067e25d905a833b1dac7ab41998be64fa20a7c2d902fd034e0ce80d30406071c416814e82c7058c6328c6a82c750f41e883cb1c1505669ba81591c360f5470e415987960f34713413b9e36106a08ac657106502c621880b081b304bc00c814504f2048c19680d9028e47cc07e8159006604dc329810706a2058c2f085e70dce04149fb84d920ca04540cc813b268630320cccf39094d058e1a886330eba1d8c3b28e970e121bfc60682430276049c28d86a500b64cc408240d9825e006406c8653020d036606c8033026d036613c8123065a00641b98353051e058c044800306963bcc060818109d2066409d84f301b2435408291550eba477474b8e930d9a16b481281f10bee0b1407b8485035a3bac7654199a59203020b1c08904f2048c0b1810521aa03620b1cef3018208cc09d84f303020a1c1a5827902460cb40a2835322aa45848b1875d23ba03f407786cd0b5a4194152817d03e212ec01b8f9f12ed056607e800d018103668f980fc815b02b425a8afe819b00741c080a08167316465480d119a101f65088a251dae24ea006c00d04be1524083800d21ce01f40ac81ee80fb067c006908d013e13dc1aa92ef21ce152403e80b3028a0364293816301861464066817383ca0a840e6414586ea006206cc00d09ee05cc2a48ef3039102ce059800d211a027c27b81730a920b8c09b80890542041203ec00d06aa13dc7a0814502e64bbc2a483350e52066411680b3271e2064219807d0ab20ed406c422d833e0034846809f09ee05cc2a4827903ca072415085210399067e31d800d21ce02ec2a4822d0475056601c803705490036050801d212e3d640ac823d066a13ec40a800d03310566050801d06aa0cd40ac8835015e067c7a041598142007477990971eb20cd40ac80e5001a08e40cf41598a92056211ec0a1003a0d5419a883520c614747a041639b3a31640b18d06801b0d54992800d1e81056683284b7264a02ec0ac823b820e1a7c097423986aa4bc417a4231880a1b549ad4229828e04ac06042278a4e3892111c0471e3d087620584d284370fa401e83a682cf059c1024219879e3b7c3704217860e4d3c03a400380060ffa04fc003013d084e00188c28423000c9b8420f800608ea104c003243d081e001922e840b000c25542038006238a0fec003148d07ee00189c083ef000c47941f3800612920f5c003095107960018a8883c3000c55441df80062b1a0eac00315a9073e0018ae08393000c54e41c7800629b20e1c00315c906fe00189e6837b000c49841b7800627620d9c003139d069600189e28343000c488419d8006293a0cac00311fd06460018ab282ff000c55f414f800629620a5c00314c5051e00188d4826f000c50b412f8006282a091c00313fd046600189808227000c4c8410b800625b2083c003147904160018a3481fb000c4a040ed80062582074c0031525039e0018ae881c7000c4f940df80062a92069c00314e102fe0018aea816b000c54c4095812a3a82058c4e90dd102a662f86031bad02460489358814b0d1498e409b968e417a04cc4d71d6a004204bc0a7015224d203cc431203101d617d90a6809f019c1df402b9a6a02d40134011803a02840c2801109b2025477840118022003c0158003003a028402789e31aee094a027c52709ae013c4d58275065a02a45b98e9d1ba210241e789dc809f007405091c900f2471a015c011001e0074050802b16561824808805e8057000c00785270022094c5b9820d0056297c4428a5c805702a47a5871f1ba21d743b28e971d2619f4334802b15ae09d41e785ce805702a41cb839507322b74121902504ea173c02780de8023004400e80a101f22cac007864b246248f44d9401180060074050800f002203e40298609235200ac92c86a906d21b6474d8097000601d204bc3690db23a6c04b82570399025e001915523fa2a7204ac227038501d6527915514d1017e001927280b7000c518405188a2016c71f812e8057000c34640218126) (ReplayFast.packedGroup 6 0x10e020809f00f6010c06b8c4c817f010404f807b0086035c01980be80870104088804305aa035c131818f0be6072478a82bb22062f1c04441c9813e01ec29c81c3814208b462a418f8082027c03d827702220b5406b93a9031d065605a8c4e831f28940df81e88223070c0e481c314360b6450840d78082022a02ec2771331010e0cf820e8083010c020826300ba2d3c06b8eeb246e050206bc2630082010c0d0808900ba2d3c06b816f03ea096418282fb0442063c0888050831f06840b7808903ea098c020804300ba2d3c06b825923da01d2088d0ab21b250bc08882e50571035e2118195028101760d0816f0112010c020819f0132098c06b805d031e09547a8418f84c602240b780d700ba07d410f81ed26160cdc9419395232600f41129015048d035e9cb92b702060892021c2630082068402180d7011205bc0b8818f04bd01760fa825b04b24e5402e418f83ea42fc0c7873704b60964231805c83f3324c1198c7881af0684020804304c605bc06b817104bd07a605a8c7482e310540f440d78112098c0c785970afe05c410280d700b6086465a41bb8466313a021c263008602240b7855d03ea07e417d8103202648fa021c2631e2a08940444041833e068404c81bb1f22010c1248415008207f68f6825e8083041c0d081bb0492067c04c931904c602dc20c84151f22010c02081fd106e48dc07842498376067c0d08099020e02dc5a38f531f2200fc02181fd0a2a01448f68051033e026413192690c32091e232827700f908fe13b93d683fb00dc94141bb833e068404c809b033e068404c826303fa0354044816f047e06ec0f4820526ad09166478c930416320211fc2632739081662881d9189d07f60cf81a1013230d4131808902de07f4674805b0432075c6708ce5153633aa0fec1bb03fa338c10381e919cd07f602d821919be07a6775841304b506ee0fa81f9168e0bec66c41a1a316067e01280ad0245009613b8024803b00740504107820e3bcc0b7417198aa035c653416f84ee0912083d18b1de6041c0568208820f09bc13a81fc811309d413b89f88007000c0838f99011104c613b8a24825f00f41d2802d0a4a0682052c4eb09aa144c21d93e908c2158430d860f036a2d640524119845a0d3a087cc4d1b32057c698410b97aa042a052c3a520aa04f40da407989ae0074097406186620b84192402385ce043c0b780790262008c27890571e8201849ca928305f60c1c1ac803d006e0a0412f8035082a08841df82af1b89008e0988023007a0e8c087816f02e212bc43780a10056185412b4023821e05c401184650c360462011c13100f2008c124810f02e2029413341358ed6444a052c2d50c361944099892d13be27b405380a4826734240f4413182de043c0408171047e043c0b8815500f204cc30d816f04a6028430a802b07ba119401386510046020409882e5026a340c6e98da90896267209acd0908de27544e5813513d904ce28a8ddd1bae34341f382051b6504c611f899880f3043c0b7861f0c2e13b4289876b20a608f2011c07904ca008c437810f02de13b401684d50a260284047c6150055008e13280790492043c047825f0046019c2c18b4109da067c048842a811f09940b790530c2e08f2011c26500f205bc12f8fcd004e02841308269082a008c23782331a65008e033808700463f340138f2b1a72333c6b98ca7026204cc04781bb0626091a12fc25f1b72373c0ec8daa84d3369c1198dc084cf375c6d982331bb909960b7810f02e212bc17282490c9601f2086c03d0219097e12f820b0466369212fcdb703ee36a212bc611080d01e612f80a1049201e45ea825713064b244b84257821e097c21882770686028427382d516a60dac36b8e9723ee02ec050819f04ca009c12b8f7884cb11bc6e042619b9e11bc69d407980f2043a12fc10f02de0972129c25f09d6094c15383e10405097e27585150a260f84927425d8f424f9a041d3e70862020a12bc3e10c2a1452129c4eb090e0aa425c851282d312ec0b442519c2238740ec8e26849b383c1058e0a84970c3c71d42498132043a122c26f140509062938cb2847f13c47a0830527ce490c246423b837a014a087c2e7004a0b9408782d5047508f601580a08477009407e8b5b011107ae1e081ea80b70f4402d423987a6016a119c3cf00b508b624d805a8447124c02d421b879a016a10cc3cb00b5082e1e4805a840f0f1c02d41f7878a016a0ecc3c300b5075e1ea805a8277438c09d410f86c2004202bc057021d06be24081ae83a7155c10d41c985ba0b6c50741c3841623320b1c4d71ff200e43b6415980b6058c7978158837b192400581c903862f5432581bc8387070c12f8011039246a413b86bb03fe1ce421981c08393097c01241c38c9200ca0dfc4a100b500ae015944880f701ec02d41b582fa054404f417382ea05ca028c05107ea016a0d0c067081603241df412384ea048a0a3c013028d05061f9822300b5039e0c881c30282039a078c0f100b502d61ca805b816a016c962893c816b016ca1b893c80b7016c89686571446095c50281a106ce02d20d0d23d1de6192c4f440bf85d2313205ad24b068a0d041a180bf016a075c0df4195831e1cda0b9c157013d05a626185128027004c012412fa2260282086c3a5281a0e8a084c1f5021902b6097908d0142)) (q (ReplayFast.packedGroup 6 0x3e6203800281ef2cec00140f5a22e000a078c4c1000503ae7d5800281d345b400140e7a222000a071d1650005037e820800281b33fe400140d59f7e000a069cf57000503362d38002818313ac00140bf89da000a05ec4d5000502ce2788002815f10c400140ad8ca2000a049c6570005023e28a80028113144c00140838a22000a037c50d000501b626b800280a7000c26584bd098a0c5c267805280d3102c3ad40538a264f9c0cc40438aa6156c31240338906004a010c083000500567848014803f143c00f92f3188d007e0b2815f19ed006678c8f20802b122c00f80a1045a0464103824a80270fc40784011a7ce000a006cf09000a4172003c007000a00dc151400b83ae3872001c003013e003400580ad033e03f4021933a801b002c0568527033e063404b80b7041e32ca005c23b0006027c00e80be8007000c0d1800c8007002c0508003002206940ef812d0066039c77980e9068e08240c8832926b63a7c3ae85ad0d86079c90b40118066000c0099210801b000c0088053000702fc0198019001602840aa800d0042084c0a680151a5e09d4137865301a6000c16a8069011100560058155001a053410980330142042c0db882d05b2038c15a826f22d607ea005c00b018208ec0198015037a05fc0ea828705b204a410881810652058411b86cd01be03640f8835303b9005611d80bf00323a5406c8033034605540c28335002a01b435480f906a61f8c07a81f50246312c97582fd035101b606c863b0bee1854036831f06ee0d4c0f2406d83c22e240bf4069a592053a010c0690042010c00a85cc80d32dcc0104043819a008201fc16b2425008600c80d904c6194c00680c10066005405e8e9501ba05fc2b1867a802b00340108015003a027c01f8145029a009201fc00d002a00740a680431a5e008400a801d013e02840198137001a030402184e701aa069c34a8707049e0414034803f0a8201b4047801880d3005400e8025013d010e0108015003a02840068228802b0cd400680f7013e01ec02180150a4e01a491984b916063f1c26892c680d3027c03b803f01661d5c9dc8148802b010c010809301ee027c03d8019076a01dc0378069002a2c92034c00d09a201a2037c021013e0064154802480d3027c19a800d030a06d41b6815706de12f403492b8802b027c279802100ee4d5c01f8165006607fc00a8cf901aa330a00ac033015e027419a818501ca046c0cb8fa500de405c3c987ed09a60fdc206801504620732021c02101ee027c00c84f300ee00340c2814506e206d401280e51f8e052408780330242010c0758757261a085207bc021033e02b4293820f1b11024e0108093033e02b410782268127008400c8077001a027c03d935f07de155c0498f1f1f8e011c0ab4093887606b201fc07726ae057c0a34021a236056c04f8079007e0dbc0b6801d09ae3d5c03c850b223603ec8d0800f22020cd40c293e7246a0004010403f82b6027c03b801d09ae3d5c03c81a10a16440488d803f001e3ce486a91a1066a06140bd84b501264f9c00081991e3203dc1b8815882b73eac218807a828f331406a8d2e821f3b245bf402580ee043c0ae815a802302fc01280330022027c0de80a1028e065437e81b2828f00cc008809f037a02840d2812b028e05340fb41878aba0a6a02fc1cf0132017c01a8adf039e3bcc112818715c6139404c897d035e2a3a112c1cf013225f4083803515be2b0c218913d065e1d747498fd915c60d741d980811d3a10242c7839300a106be1c58ae2830f073c80c835d039e13c40c3902b1f921064207864d0c9e06bc0cc422183ae31a210fc1d700b639320fcc1f9191d083e83f80d8840b35442378e62801f468400741f785d234c2041c083270a0de20f6c219041607646258d8720ce35fa0f4cf192385078e0f18c551b52081c6db41e3840a016c10c8da483b73664626805b1b25072616180268387070c10c805b1c79070e64081d918f106ee1038e5c833314344074195a7920c8c74b86d726a1063e00283be827703c4822813a82df2e545c1805b021104ee09d816f0416086c645416f98fe075c72c413b992239bc10c8e5e8263187c028411798aa082c62841119cd2391402d8c888213315c0dd8c5481af36cc6eb805b18bd0316133850d04d2370a05fcbd501f9022676881e480bb094412681f70466386a02ccd8508d63602021c2a527ee0482020c043008210c40124043802e016410780431b2d01660b780170082098c276808903ea1fd402c85bd00ba0ed421e859326be0e44859908f267d017600b80a1029a017202cc041002e098c0b7808903ea1fd48c280bf211e0314050814d00b24f9a062c4ed076a045c38c40bf802e01047e381e3014201767ab805980ba1354098921d013d005e0b78263002e04240444017817e035c06281070082005c02c40bf8222067c27680bf0082045c0508107047d045e30283b526be164c2de8e8282270a6469240178102005c2b64111833e10c402040d7833e010421880bf020e2ae404186850c8a016205fc19f020e010421880bf04063f0402c40bfa02205ba021c19f0085016611f80a0808700cc17440418082027c03d80d7017e010c1748111038608d42f984d504c6066421d811700b2044c75982ad220a076c04441118262010404f807b01ae098c044813b0329) (ReplayFast.packedGroup 6 0xa02018c0311ba1013607383a08063316410c8dbb18b200c402d8dd0806300a40188c2717ea155c29d4031806200a45ce8095081636b40528057077603240268f2f011a07a4037862080af2e740528f15082a104c79587cf001a026c02b404d973a029478a8415081603248718f3b1e5e39bc65f8d2b1be633c473e8d5701c205940dc804d053e1b3a053c17b0c2e187c09a40959c8600a45ce8095014e03247978e6a812b00a404a80a7801a39aa02bcdf319e239ec7028e7d1a56015c7568b0e812b12ec0148b9d1cd63cbc7598094806300a45ce8c7719222c5c2ab83a1074a02f40028f091f42102c0694029973a00a463b8b17190e00c464a80a5a27602fc2058f268063322c6438b17173a00c46f08411201a311478a8c61081602343e7845b014230ec11681c4811b102c80680c91e7605ca018c5d1190e2c5c5ce8f1518c2023422180311876026e05f840b08b5023678a8c6119163cec61d8449006100a66d6802903ae2e7460d8e67011a102c0648f3b086d023660d8b9d017e102c3e7845b086d00a60eb8e67011a3cac7018415082633b404f8f151ce600746f881830d561a84014872301a2080405b8cba811b075c7338c1b173a030404680bd08760872046d0e3197610540688cec80e339a464482191cad002e038808d0432002a046cc67041631b2040c0c1017a10ec040408783f2087c73882391c9502060ab808880ff070c72581bb191d01c67138c6b0436386a035c38f1eb500660388018804b009403581b103f901ae01281030756013c030c0210115009603081b5220600948f68050804b01840da91030206000403781db03c601ac0f4817b013e00945a8406b97062bec02d8b9480c3187c030805100763c6a030c615004e186c30f8103000201bc0358061220601ce084807303ae08e46d440739b9e016c6d5406b802604ec78d80ed014201a46e7846b1b7101a608b81d7043636da030c17303d2470c0b780a51e35011617d82168087030405e8178807702f4069401b8af604dc05f804300de00ec01f857d008a0a0414186190006026c03082830006026c1408ef30036008c03b810304c601a405d80cb25064e548c9927123ca04cc18d899d01ba19e433d867d1d2e1a2436d80c726a2109a034cef3244a426c0508065005501162bd8137017e010c037803b03c5010e01f82830a4a15ec05f8089017a0e84081803f028a10bc03c81e30046026c9ca813f23ca0cdc022403f8af61494298809305ce051403c813f007e02fc21780f723da026c021406580c610e4043403f85ce024c09f857b0a4a14c4173817d056605ec0498145017e10bc07b91ed0ade00fa030c1f5017e1e5c07388170c3247b423281ef007203fc20b4043a72a00fe03081ef231100ee8338eb30112187c0da402f831608aa010c0c100ca00fc017808f023600ec01083e30c26121201dc065007e00bc0608083010e464c01d80c5008600d4047802301d6186471a8d5f057601cc0e5811280cb00bc060806300ce01fc9e384b90112012e396825e807f00bc01181550096020401b803b007205dc01f80691a36346468f848300ca08cc690406988d201a46c980c31b3101a60348483020238ca034cd9b1b2a019623f8064807f008c025803902ee00dc040803b005e11a40aa803f08fe3bac241806500d201ac04680a701b103be049862681b312fc351870f1b9e111c0f940a78532030c7aa86a30d9635cc0ac8026811b01ac6d58da90d9207246b6406b9a0a340c1198cfc80d301a46878d1304663442034cd5b1ac6030c6b04065818215fc034904d0b2e003c0ab8093060202ac8f28282807f00e467f802f007e00dc01c8da501b236dc6518447014e24fa025c02f010e0fac010403f818202f406a843b011a04f40a6803f010d00be060802f01aa0234851402f8b3e21346ae802f109a008c6ca402f83a621346dc802f03a60304426803d004611a40aa854b00ca42bc0bb83e703d6046c38a806b0e7a012c0ad4065909a05ac9e3811b07ce3cea017c84d007a05540778d2302d64f1c6a7811b07ce428c8718eaf00ca32dc72d802f1bf903be426803d004603bc85783e7008639620adcdff1a2a37bc7aa8f1303d504c6080800f0325048e1908e8880e7265c3258a108087035402181c702360304039805102d6121c0338021232500be01782c11dc101ce04786130246010c0b580d5038e0fbc8f64043811e010c30c80d50262061c039415985860b7a039c0d300420312021c0430262008c0bb80d5030e030408d819b011e0aec039803b0c4a120c84a40738182184c0398484808704c4060808f0236010c309848507c647b2021c0d501a604c40c380c50262008c0bb80d5030e0fb4241862500860a52098c0d502623c6c9af817d0c3e023a098c17d0262023a007c55527de188a001c00f0005055e0cc8002818b031400140a5814a000a086c10d000501e603c8002829f09740014135826a000a097c12f0005053683a800282972ae4001414996fa000a0a3c163000505160b48002826f3e7400140ed81da000a064c0c9000504b60a58002825340640014123833a000a090cb630005045608a8002816302c400140b98172000a08dc20300050466889800281330264001410f841a000a085cb7300050416a2380028037006c00140fd845e000a07dc8030005))) (q (q (ReplayFast.packedGroup 6 0x38c00a80010012006413b924b0806006e05f924b067a01540928ea2803302fc044802517aa002e05f898312b23a548cc87450d3e24a449a809d0176007c751400980122f5400a893a80132f5477980e30c9648f449940078bee163c2f086248003004400e808b000e000400e809f014208b403d8c5480030074000818501d2035400480430036102c3098068800f02fc00e80210022043c04480830016001c26e808500c6012a005c0bf0022020c00e809f00f6043c0008185001605440f18c4d00322d42010c0210022007404f80a100f608b40138023133900860088020804f01ec0d1812b18aa01ac69c40218142043c010402380723152010c2230041001600280a0804302d46d4401f850201d200dc01b25fd002604080d4800f001c004400f801e017a00ec00f0131005e1ae80b91e6e10640944015802a05240054015817e024c0738149017e00dc0498105001e005c00e8027023e047401581151e0204c49ff8014803b00dc0a8800f0115005e007808b012601cc006c00b1e5e44ec314400b801a002c01080688017005c005808b001a01ca00bc00d003e002c0508393017e027c3e7822d017a022c0448dcf004a00a2005c01f00460074006800b168e0efc292900500e5002e017801f00460b9400680732156104c00784151e56002c0b8828300ae07bc5ec8103031d002e0078281002e002c0e8402f801a007c010803b00a10086011808a803f007c0108615012600340378001075601841dd83bd082a104c0128073005e40fc0f4830900ae02aa010c3ab00c200346e18dc103ae314a00fc00d0182007c01080e72275008606d8002803f0eac0308072801b0034011861f0c3a000c0b680f91e5e035a00dc0bd1e3203ea006c08b018900161a880b080070014001808a800b00140388111001a39a473681d71911003600680fd1e5d001600280870036007c6478e71004239c410d8e5d184a000405286208043323c10d8e5d184a000420a8587011a33bc04f803f077d007e00d80050042007c018824503ae086473040318066021c0008031014a3c5404d803d03ae318c64b81c5187900f673f8df5038a34b2019cb2103ae30a2018c08d0f9d007e00280870042007c23780a1005f03047ed8f1b0061007e64c81d71d01006e00280870002008400f9055008e006c116815f01420914590808d0c41006e0438c8f1ce2086c72e8bd90061001600283ab00fe006c01980a1005e4ffc73c40338aae0304026401b800a0eac010846d00660282002c005006602849ff801a806f003c04f40338202122a002c0a9006e00140198f24806f00dc01e403f80f22d1c0688cbc807b031c6474037a0ba02a401b805b00660084050846f27fe326201bc021006e028423793ff1ca100de0108c7902be00ce053809e8043354c0578d55004235646a98b6d16de08cc10581d71a9a35440978c468043354c01b83eb20ce35346aa81d91aa200cc0109052806f354c0578c4716da2dbc6aa805b043235346a88f2f001a02f422f403381163554623805b03ae35346ac8eb3003e027a017c47108d63552004c009006e051a015d0d920aa0252013c11d2015002e00580271895002e013802b0016104c0eb858f06560094715402b84423882005c0270b1e00ac0054027805e00fc013803d004602bc019403f807a0f9c6c1403d8046009c017803f008a38847118033041600f41d28e190a4a013a022c045005e02da022c02700ba104c01f802700ba013c0818e2d065608cc70b80251c2500fe013802f004204341d5805c804f009c05080210756360c1f580c2804f419c6c28d7f004e11a482981d91b01009e1f5846920a6023c3098059004d00ce7108e0d1c46381c0b38d16805f05ac001402b815e0502009c003001e02fc009817b05ca00ac057810b019a028c03e402b800605d40159103006100ae001817b05ca05d403981e30c3e18740538f0900f203c42f54013800602b4090817502963cec06b4003800601dc0078013003a00ac016cbd5127500ae13b864b0246247a009c14f0026019c01181388027004c0158613005900ae015802d891608f2015c01304be033c1d183a50e9e02b41484003a09e02cc7a082fb005601b40019232805702cc7c7800f0502008c0bb904f01223d0429680450562025c1204013811e02bc009401b840a3972009c013003602fc073802d04be3f3401186268037023c00990530142166c0154013804204641d587a2801f03ac0578013001e008c0179053019200fc8524013801e00bc011801304be3f340774013817e003c07a802c801f037c017800f002602bc0a5805102820dd41db817d02f60394023847502a5004e007809305ce03bc314817d02f611748068012801f00cc04982e701be003c0a4801b0b2d00ce01983df01d500ce2bf802f238606aa017c02f0292024c173800f219a00bc049811909720524080909a805f052401780330046024c31480f300420eac12f403380420eac06080bd087603a481c874f02d60122017c2e702f605f4017814901de3cec019402f82f6050c02980c1017a10ec01782cc80a712f402980d280d301a462b8dcf043236e2064c55527de024c31140c780ee03168f68030807304b401c846727fa413a061cd8103da361201dc03b0f9d02de0be803d215d025608f8f7d06624a9a02bc2830bd2) (ReplayFast.packedGroup 2 0x28411180af0381001e0008005013e48f40368013024e2f5449482430d2a1a7474d935b12ce0b940208006800b48f40058ef317aa000405e806d12fa24a400481bf092a0012005d23d0c7600040368bd5001625642cc85b71bce01bc6e340099bae01bc6e040078eea1da43a690250c62001c2e740018022)) (q (ReplayFast.packedGroup 1 0x492c1a18188800704a405681bd015e003406b80650005002677980170035001e000806d0059001600080bd247a001404f8009000e3bcc0078107006a) (ReplayFast.packedGroup 0 0x2a001400080bd00da001c13b80090006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27064 : (runProg 6 (evenMask 217) (s27064,get4 s27064 0) p27064).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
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
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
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
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [12] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6233 := (m.poolC false [10, 15] [12] 0 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 63] [12] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 63] [12] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6633 := (m.poolC false [43, 53] [12] 0 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 58] [12] 0 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h20 h38 h56 h62 h64 h80 h84 h91 h102 h103 h108 h124 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u56 (R u38 (R u8 Z2046 8) 38) 56)
  have u45 := Z2295
  have u109 := Z2296
  have u46 := (R u62 (R u45 (R u38 Z2337 38) 45) 62)
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u62 (R u56 (R u38 Z2748 38) 56) 62)
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s27064 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4272 u20 20) u84 84),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1095,(R (R Z5327 u20 20) u84 84),Z1095,Z1095⟩,⟨(R (R (R (R u38 Z1945 38) u40 40) u46 46) u54 54),(R Z6584 u54 54),(R (R (R (R u38 Z1945 38) u40 40) u46 46) u54 54),(R (R (R (R u38 Z1945 38) u40 40) u46 46) u54 54)⟩,⟨(R Z3024 u60 60),(R (R Z7611 u40 40) u64 64),(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨Z182,Z4552,Z182,Z182⟩,⟨(R (R (R Z1252 u72 72) u84 84) u120 120),(R Z5521 u91 91),(R (R (R Z1252 u72 72) u84 84) u120 120),(R (R (R Z1252 u72 72) u84 84) u120 120)⟩,⟨Z2231,(R Z6855 u64 64),Z2231,Z2231⟩,⟨Z3405,(R Z7842 u64 64),Z3405,Z3405⟩⟩,⟨⟨Z491,Z4990,Z491,Z491⟩,⟨(R u93 Z1487 93),Z5978,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R (R Z2456 u40 40) u46 46) u64 64),(R (R (R Z7194 u16 16) u40 40) u80 80),(R (R (R Z2456 u40 40) u46 46) u64 64),(R (R (R Z2456 u40 40) u46 46) u64 64)⟩,Z3677⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5143,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R Z1658 u80 80),(R (R Z6309 u16 16) u80 80),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u113 Z2605 113),(R (R Z7425 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z4068⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4350,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1142,(R (R (R Z5362 u20 20) u84 84) u91 91),Z1142,Z1142⟩,⟨(R u103 Z2021 103),(R Z6645 u108 108),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u124 (R Z3099 u108 108) 124),(R (R Z7660 u40 40) u108 108),(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨(R u8 Z259 8),(R (R Z4905 u20 20) u84 84),(R u8 Z259 8),(R u8 Z259 8)⟩,⟨Z1330,Z5572,Z1330,Z1330⟩,⟨Z2257,(R (R Z6934 u16 16) u80 80),Z2257,Z2257⟩,Z3489⟩,⟨⟨Z509,Z5058,Z509,Z509⟩,⟨(R u29 Z1503 29),(R Z6026 u64 64),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2497 49),Z7242,(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3741⟩,⟨⟨Z722,(R (R Z5203 u20 20) u84 84),Z722,Z722⟩,⟨(R Z1759 u102 102),(R (R Z6336 u16 16) u80 80),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2731,(R (R Z7442 u16 16) u80 80),Z2731,Z2731⟩,Z4124⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4427,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1175,(R Z5419 u91 91),Z1175,Z1175⟩,⟨Z2133,Z6770,Z2133,Z2133⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7742 u40 40),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z340,Z4931,Z340,Z340⟩,⟨Z1368,(R Z5653 u91 91),Z1368,Z1368⟩,⟨(R u109 Z2318 109),(R (R Z7030 u54 54) u64 64),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3566⟩,⟨⟨Z545,(R (R Z5083 u20 20) u84 84),Z545,Z545⟩,⟨(R u29 Z1555 29),Z6154,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2520 113),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3823⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5230,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1818,Z6392,Z1818,Z1818⟩,⟨Z2831,(R (R (R (R Z7461 u16 16) u40 40) u80 80) u108 108),Z2831,Z2831⟩,Z4172⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4491 u91 91),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1200,Z5458,Z1200,Z1200⟩,⟨(R Z2184 u108 108),(R Z6801 u54 54),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3325,(R Z7786 u64 64),Z3325,Z3325⟩⟩,⟨⟨(R u1 Z408 1),Z4960,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1451,Z5733,Z1451,Z1451⟩,⟨(R u45 Z2385 45),(R Z7129 u40 40),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3620⟩,⟨⟨Z575,Z5110,Z575,Z575⟩,⟨Z1606,(R (R Z6236 u16 16) u80 80),Z1606,Z1606⟩,⟨(R u113 Z2556 113),(R (R (R Z7404 u16 16) u80 80) u108 108),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3875⟩,⟨⟨(R Z960 u20 20),Z5262,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1851,(R Z6504 u40 40),Z1851,Z1851⟩,⟨Z2946,(R (R (R Z7481 u16 16) u54 54) u80 80),Z2946,Z2946⟩,Z4231⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4292 u20 20) u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1117 u54 54),(R (R Z5334 u20 20) u84 84),(R Z1117 u54 54),(R Z1117 u54 54)⟩,⟨(R (R (R (R u38 Z1950 38) u40 40) u46 46) u54 54),Z6596,(R (R (R (R u38 Z1950 38) u40 40) u46 46) u54 54),(R (R (R (R u38 Z1950 38) u40 40) u46 46) u54 54)⟩,⟨(R u124 Z3031 124),Z7641,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R Z191 u84 84),Z4651,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u93 Z1286 93),(R Z5527 u91 91),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2238 u108 108),(R (R Z6862 u40 40) u64 64),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3452⟩,⟨⟨Z497,(R Z5001 u91 91),Z497,Z497⟩,⟨(R u93 Z1491 93),Z5992,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R (R (R (R Z2461 u16 16) u40 40) u46 46) u64 64),(R (R Z7199 u16 16) u80 80),(R (R (R (R Z2461 u16 16) u40 40) u46 46) u64 64),(R (R (R (R Z2461 u16 16) u40 40) u46 46) u64 64)⟩,Z3710⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5172,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6314 u16 16) u80 80),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2616 113),(R (R (R Z7429 u16 16) u54 54) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z4079⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4370,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1146,(R (R Z5368 u20 20) u84 84),Z1146,Z1146⟩,⟨(R u103 Z2026 103),(R Z6670 u64 64),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u124 (R Z3104 u108 108) 124),(R (R Z7668 u54 54) u108 108),(R u124 (R Z3104 u108 108) 124),(R u124 (R Z3104 u108 108) 124)⟩⟩,⟨⟨(R u38 (R u8 Z263 8) 38),(R Z4909 u91 91),(R u38 (R u8 Z263 8) 38),(R u38 (R u8 Z263 8) 38)⟩,⟨Z1343,(R Z5593 u91 91),Z1343,Z1343⟩,⟨(R Z2267 u60 60),(R (R (R Z6941 u16 16) u54 54) u80 80),(R Z2267 u60 60),(R Z2267 u60 60)⟩,Z3498⟩,⟨⟨Z518,Z5062,Z518,Z518⟩,⟨(R u62 (R u29 Z1507 29) 62),Z6050,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u113 Z2508 113),(R (R Z7277 u64 64) u108 108),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3760⟩,⟨⟨(R Z747 u16 16),(R Z5210 u91 91),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1763 u102 102),(R (R (R Z6345 u16 16) u64 64) u80 80),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R (R Z2785 u102 102) u126 126),(R (R (R Z7446 u16 16) u80 80) u108 108),(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩,Z4132⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4447,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1181,Z5430,Z1181,Z1181⟩,⟨Z2152,(R (R Z6779 u16 16) u80 80),Z2152,Z2152⟩,⟨Z3258,(R Z7752 u108 108),Z3258,Z3258⟩⟩,⟨⟨(R u103 Z344 103),(R (R Z4939 u20 20) u84 84),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1375,(R Z5662 u91 91),Z1375,Z1375⟩,⟨(R u109 Z2322 109),(R (R Z7070 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3582⟩,⟨⟨(R Z559 u91 91),Z5091,(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R u29 Z1565 29),Z6180,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2525 49),Z7344,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3830⟩,⟨⟨Z883,Z5237,Z883,Z883⟩,⟨Z1826,Z6416,Z1826,Z1826⟩,⟨(R u56 Z2847 56),(R (R (R Z7465 u16 16) u40 40) u80 80),(R u56 Z2847 56),(R u56 Z2847 56)⟩,(R (R Z4192 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4496 u91 91),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u56 Z1205 56),Z5489,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z2189,(R Z6821 u40 40),Z2189,Z2189⟩,⟨Z3335,(R (R (R Z7802 u40 40) u64 64) u108 108),Z3335,Z3335⟩⟩,⟨⟨(R u65 Z446 65),(R Z4967 u91 91),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1460 u84 84) u91 91),Z5746,(R (R Z1460 u84 84) u91 91),(R (R Z1460 u84 84) u91 91)⟩,⟨(R u45 Z2398 45),(R (R Z7145 u40 40) u108 108),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3641⟩,⟨⟨Z585,Z5117,Z585,Z585⟩,⟨(R (R Z1630 u16 16) u64 64),(R Z6268 u108 108),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u49 Z2576 49),(R (R Z7411 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3879⟩,⟨⟨(R (R Z984 u84 84) u91 91),Z5276,(R (R Z984 u84 84) u91 91),(R (R Z984 u84 84) u91 91)⟩,⟨Z1860,Z6528,Z1860,Z1860⟩,⟨(R Z2970 u60 60),(R (R Z7486 u16 16) u80 80),(R Z2970 u60 60),(R Z2970 u60 60)⟩,Z4250⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4312 u20 20) u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1121 u54 54),(R (R Z5341 u20 20) u84 84),(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨(R u103 Z2008 103),(R (R Z6612 u40 40) u54 54),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u124 Z3082 124),Z7646,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R u65 Z221 65),Z4671,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1309,Z5536,Z1309,Z1309⟩,⟨Z2243,(R Z6869 u54 54),Z2243,Z2243⟩,Z3458⟩,⟨⟨Z501,Z5007,Z501,Z501⟩,⟨(R u93 Z1495 93),(R Z6000 u40 40),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R Z2483 u80 80) u108 108),(R Z7208 u108 108),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,Z3726⟩,⟨⟨(R (R Z694 u16 16) u46 46),Z5186,(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z6320 u16 16) u40 40) u80 80),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2652 u20 20) u60 60),(R (R (R Z7433 u16 16) u64 64) u80 80),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩,Z4099⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4379,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1154,(R (R Z5377 u20 20) u84 84),Z1154,Z1154⟩,⟨(R u103 Z2061 103),(R (R Z6716 u16 16) u80 80),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R (R u62 (R (R (R Z3179 u46 46) u54 54) u61 61) 62) u64 64),(R Z7698 u108 108),(R (R u62 (R (R (R Z3179 u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3179 u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z294 u72 72),Z4920,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1348,Z5602,Z1348,Z1348⟩,⟨(R u45 Z2305 45),Z6976,(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3506⟩,⟨⟨Z525,Z5068,Z525,Z525⟩,⟨(R u93 Z1527 93),Z6096,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2512 113),(R (R Z7296 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3764⟩,⟨⟨(R Z772 u80 80),Z5217,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R Z1788 u39 39),Z6354,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u56 Z2791 56),(R (R Z7451 u16 16) u80 80),(R u56 Z2791 56),(R u56 Z2791 56)⟩,(R Z4144 u91 91)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4452,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1192,Z5442,Z1192,Z1192⟩,⟨(R Z2159 u46 46),(R (R Z6784 u16 16) u80 80),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u124 Z3296 124),(R Z7768 u64 64),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨(R u8 Z354 8),(R (R Z4945 u20 20) u84 84),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1384,(R Z5693 u91 91),Z1384,Z1384⟩,⟨(R u109 Z2326 109),(R (R (R Z7077 u16 16) u54 54) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3594⟩,⟨⟨(R Z563 u91 91),Z5097,(R Z563 u91 91),(R Z563 u91 91)⟩,⟨(R u29 Z1569 29),Z6196,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2532 49),(R Z7369 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3852⟩,⟨⟨Z908,Z5246,Z908,Z908⟩,⟨Z1833,(R Z6445 u64 64),Z1833,Z1833⟩,⟨(R u49 Z2895 49),(R (R (R (R Z7469 u16 16) u54 54) u80 80) u108 108),(R u49 Z2895 49),(R u49 Z2895 49)⟩,Z4202⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4515,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u8 Z1215 8),Z5502,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z2209,Z6830,Z2209,Z2209⟩,⟨Z3352,(R (R Z7822 u64 64) u108 108),Z3352,Z3352⟩⟩,⟨⟨Z471,Z4973,Z471,Z471⟩,⟨(R u29 Z1471 29),Z5856,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2412 109),(R Z7158 u54 54),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3649⟩,⟨⟨Z605,(R Z5127 u91 91),Z605,Z605⟩,⟨Z1641,(R (R Z6294 u16 16) u80 80),Z1641,Z1641⟩,⟨(R u49 Z2587 49),(R (R (R Z7415 u16 16) u40 40) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3883⟩,⟨⟨Z1042,Z5302,Z1042,Z1042⟩,⟨(R Z1868 u108 108),(R Z6540 u40 40),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u124 Z2987 124),(R (R Z7547 u54 54) u108 108),(R u124 Z2987 124),(R u124 Z2987 124)⟩,(R (R Z4256 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4322 u91 91),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1133,(R (R Z5351 u20 20) u84 84),Z1133,Z1133⟩,⟨(R u103 Z2013 103),(R (R Z6633 u54 54) u108 108),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u124 Z3089 124),(R Z7652 u40 40),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u65 Z233 65),Z4691,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1321,Z5546,Z1321,Z1321⟩,⟨Z2249,(R Z6883 u64 64),Z2249,Z2249⟩,Z3464⟩,⟨⟨Z505,Z5042,Z505,Z505⟩,⟨(R u93 Z1499 93),Z6014,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2490 49),Z7238,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3735⟩,⟨⟨(R Z718 u80 80),(R (R Z5197 u20 20) u84 84),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u38 Z1730 38),(R (R Z6326 u16 16) u80 80),(R u38 Z1730 38),(R u38 Z1730 38)⟩,⟨(R u113 Z2708 113),(R (R (R Z7437 u16 16) u80 80) u108 108),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z4118⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4402,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1167,(R (R Z5403 u20 20) u84 84),Z1167,Z1167⟩,⟨(R u45 Z2095 45),(R (R Z6749 u16 16) u80 80),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u62 (R (R (R Z3183 u46 46) u54 54) u61 61) 62),(R Z7733 u40 40),(R u62 (R (R (R Z3183 u46 46) u54 54) u61 61) 62),(R u62 (R (R (R Z3183 u46 46) u54 54) u61 61) 62)⟩⟩,⟨⟨(R (R Z299 u72 72) u102 102),Z4924,(R (R Z299 u72 72) u102 102),(R (R Z299 u72 72) u102 102)⟩,⟨Z1356,Z5611,Z1356,Z1356⟩,⟨(R u109 Z2314 109),(R (R Z7011 u40 40) u54 54),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3534⟩,⟨⟨Z536,(R (R Z5075 u20 20) u84 84),Z536,Z536⟩,⟨(R u93 Z1532 93),Z6134,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2516 113),(R (R (R Z7300 u16 16) u80 80) u108 108),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3793⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5224,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1800,Z6368,Z1800,Z1800⟩,⟨(R u103 Z2827 103),(R (R Z7455 u16 16) u80 80),(R u103 Z2827 103),(R u103 Z2827 103)⟩,Z4152⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4471 u91 91),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1196,(R Z5449 u91 91),Z1196,Z1196⟩,⟨Z2179,(R (R (R Z6788 u16 16) u54 54) u80 80),Z2179,Z2179⟩,⟨(R (R Z3314 u120 120) u126 126),(R (R Z7777 u54 54) u108 108),(R (R Z3314 u120 120) u126 126),(R (R Z3314 u120 120) u126 126)⟩⟩,⟨⟨(R (R (R u8 Z375 8) u16 16) u40 40),Z4952,(R (R (R u8 Z375 8) u16 16) u40 40),(R (R (R u8 Z375 8) u16 16) u40 40)⟩,⟨Z1416,Z5711,Z1416,Z1416⟩,⟨(R u109 Z2362 109),(R Z7110 u40 40),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3615⟩,⟨⟨Z568,Z5104,Z568,Z568⟩,⟨(R u93 Z1593 93),(R Z6216 u54 54),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2552 113),(R Z7387 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3866⟩,⟨⟨(R Z932 u84 84),(R Z5253 u91 91),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1845,Z6470,Z1845,Z1845⟩,⟨(R u113 Z2933 113),(R (R (R Z7474 u16 16) u54 54) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩,(R Z4208 u91 91)⟩⟩,⟨⟨⟨(R u8 Z146 8),Z4532,(R u8 Z146 8),(R u8 Z146 8)⟩,⟨Z1229,Z5514,Z1229,Z1229⟩,⟨Z2213,(R Z6847 u64 64),Z2213,Z2213⟩,⟨Z3392,(R (R Z7832 u64 64) u108 108),Z3392,Z3392⟩⟩,⟨⟨Z483,Z4980,Z483,Z483⟩,⟨(R (R u29 Z1483 29) u61 61),Z5968,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R (R Z7190 u16 16) u80 80),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3671⟩,⟨⟨(R Z615 u108 108),(R Z5137 u91 91),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1654,(R (R Z6301 u16 16) u80 80),Z1654,Z1654⟩,⟨(R u49 Z2591 49),(R (R Z7421 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z4055⟩,⟨⟨(R u93 Z1077 93),(R (R Z5316 u20 20) u84 84),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u45 (R u38 Z1880 38) 45),Z6560,(R u45 (R u38 Z1880 38) 45),(R u45 (R u38 Z1880 38) 45)⟩,⟨Z3018,Z7575,Z3018,Z3018⟩,(R (R (R Z4266 u20 20) u84 84) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4275 u20 20) u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1101,(R (R Z5329 u20 20) u84 84),Z1101,Z1101⟩,⟨(R (R (R u38 Z1946 38) u40 40) u46 46),Z6586,(R (R (R u38 Z1946 38) u40 40) u46 46),(R (R (R u38 Z1946 38) u40 40) u46 46)⟩,⟨(R u124 Z3026 124),(R (R Z7613 u54 54) u108 108),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R (R Z188 u72 72) u84 84),Z4563,(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨(R (R (R Z1253 u72 72) u84 84) u120 120),(R Z5522 u91 91),(R (R (R Z1253 u72 72) u84 84) u120 120),(R (R (R Z1253 u72 72) u84 84) u120 120)⟩,⟨Z2235,(R (R Z6856 u40 40) u108 108),Z2235,Z2235⟩,Z3417⟩,⟨⟨Z492,(R Z4991 u91 91),Z492,Z492⟩,⟨(R u93 Z1488 93),Z5980,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R (R (R Z2457 u16 16) u40 40) u46 46),(R (R (R Z7195 u16 16) u80 80) u108 108),(R (R (R Z2457 u16 16) u40 40) u46 46),(R (R (R Z2457 u16 16) u40 40) u46 46)⟩,Z3679⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z5147,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6310 u16 16) u80 80),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2613 113),(R (R (R Z7426 u16 16) u40 40) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z4070⟩⟩,⟨⟨⟨Z35,Z4351,Z35,Z35⟩,⟨Z1143,(R (R Z5363 u20 20) u84 84),Z1143,Z1143⟩,⟨(R u103 Z2022 103),(R Z6648 u108 108),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u124 (R Z3101 u108 108) 124),(R Z7661 u40 40),(R u124 (R Z3101 u108 108) 124),(R u124 (R Z3101 u108 108) 124)⟩⟩,⟨⟨(R u38 (R u8 Z260 8) 38),Z4906,(R u38 (R u8 Z260 8) 38),(R u38 (R u8 Z260 8) 38)⟩,⟨Z1335,Z5576,Z1335,Z1335⟩,⟨Z2260,(R (R Z6937 u16 16) u80 80),Z2260,Z2260⟩,Z3493⟩,⟨⟨Z510,Z5059,Z510,Z510⟩,⟨(R u62 (R u29 Z1504 29) 62),Z6030,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u49 Z2505 49),(R Z7258 u108 108),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3756⟩,⟨⟨Z724,(R (R Z5207 u20 20) u84 84),Z724,Z724⟩,⟨(R Z1760 u102 102),(R (R Z6340 u16 16) u80 80),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R (R (R Z2781 u102 102) u120 120) u126 126),(R (R (R Z7443 u16 16) u64 64) u80 80),(R (R (R Z2781 u102 102) u120 120) u126 126),(R (R (R Z2781 u102 102) u120 120) u126 126)⟩,(R (R Z4126 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4428,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1177,Z5420,Z1177,Z1177⟩,⟨Z2136,(R Z6772 u108 108),Z2136,Z2136⟩,⟨(R Z3237 u61 61),(R (R Z7743 u40 40) u54 54),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R u103 Z341 103),Z4932,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1369,(R Z5656 u91 91),Z1369,Z1369⟩,⟨(R u109 Z2319 109),(R (R Z7038 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3572⟩,⟨⟨Z547,(R (R Z5087 u20 20) u84 84),Z547,Z547⟩,⟨(R u29 Z1556 29),Z6156,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2521 113),Z7320,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3826⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5234,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1820,Z6396,Z1820,Z1820⟩,⟨(R u103 Z2832 103),(R (R (R Z7462 u16 16) u40 40) u80 80),(R u103 Z2832 103),(R u103 Z2832 103)⟩,Z4187⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4492 u91 91),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1201,Z5459,Z1201,Z1201⟩,⟨(R Z2185 u108 108),(R Z6805 u64 64),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3328,(R Z7796 u64 64),Z3328,Z3328⟩⟩,⟨⟨Z429,Z4961,Z429,Z429⟩,⟨(R u124 Z1452 124),Z5737,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u45 Z2386 45),(R Z7130 u108 108),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3633⟩,⟨⟨Z579,Z5114,Z579,Z579⟩,⟨(R Z1627 u16 16),Z6240,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2557 113),(R (R Z7405 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3876⟩,⟨⟨Z962,Z5263,Z962,Z962⟩,⟨Z1854,(R Z6508 u108 108),Z1854,Z1854⟩,⟨(R u62 Z2952 62),(R (R (R (R Z7482 u16 16) u54 54) u64 64) u80 80),(R u62 Z2952 62),(R u62 Z2952 62)⟩,Z4232⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4295 u20 20) u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1118 u54 54),(R (R Z5335 u20 20) u84 84),(R Z1118 u54 54),(R Z1118 u54 54)⟩,⟨(R u103 Z2004 103),(R Z6597 u64 64),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u124 Z3033 124),Z7643,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),Z4652,(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,⟨(R u93 Z1287 93),(R Z5531 u91 91),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2239 u108 108),(R (R Z6864 u54 54) u108 108),(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3454⟩,⟨⟨Z498,Z5002,Z498,Z498⟩,⟨(R u93 Z1492 93),Z5994,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2469,(R (R Z7200 u16 16) u80 80),Z2469,Z2469⟩,Z3716⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5177,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6316 u16 16) u80 80),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2617 113),(R (R Z7430 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z4080⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4372,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1147,(R (R Z5372 u20 20) u84 84),Z1147,Z1147⟩,⟨(R u103 Z2027 103),(R Z6680 u54 54),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7672 u64 64) u108 108),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u38 Z267 38),Z4910,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1344,(R Z5597 u91 91),Z1344,Z1344⟩,⟨(R Z2268 u60 60),(R (R Z6944 u16 16) u80 80),(R Z2268 u60 60),(R Z2268 u60 60)⟩,Z3500⟩,⟨⟨Z519,Z5063,Z519,Z519⟩,⟨(R u29 Z1508 29),Z6068,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2509 113),(R Z7278 u54 54),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3761⟩,⟨⟨(R Z748 u16 16),Z5211,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1765,(R (R (R Z6346 u16 16) u64 64) u80 80),Z1765,Z1765⟩,⟨(R (R (R Z2786 u102 102) u120 120) u126 126),(R (R Z7447 u16 16) u80 80),(R (R (R Z2786 u102 102) u120 120) u126 126),(R (R (R Z2786 u102 102) u120 120) u126 126)⟩,Z4135⟩⟩,⟨⟨⟨Z88,Z4448,Z88,Z88⟩,⟨Z1183,Z5432,Z1183,Z1183⟩,⟨Z2156,(R (R Z6781 u16 16) u80 80),Z2156,Z2156⟩,⟨Z3260,(R (R Z7753 u64 64) u108 108),Z3260,Z3260⟩⟩,⟨⟨(R u103 Z345 103),(R (R (R Z4940 u20 20) u84 84) u91 91),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1380,(R Z5671 u91 91),Z1380,Z1380⟩,⟨(R u109 Z2323 109),(R (R Z7073 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3585⟩,⟨⟨Z560,Z5092,Z560,Z560⟩,⟨(R u29 Z1566 29),Z6184,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2526 49),(R Z7355 u108 108),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3831⟩,⟨⟨(R Z905 u20 20),Z5240,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1827,(R Z6424 u108 108),Z1827,Z1827⟩,⟨(R (R u56 (R (R Z2864 u40 40) u54 54) 56) u64 64),(R (R (R Z7466 u16 16) u40 40) u80 80),(R (R u56 (R (R Z2864 u40 40) u54 54) 56) u64 64),(R (R u56 (R (R Z2864 u40 40) u54 54) 56) u64 64)⟩,Z4194⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4510 u91 91),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u8 Z1209 8),Z5493,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z2197,(R Z6822 u108 108),Z2197,Z2197⟩,⟨Z3337,(R (R Z7803 u40 40) u54 54),Z3337,Z3337⟩⟩,⟨⟨(R u65 Z447 65),Z4968,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1468 29),Z5782,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2409 109),(R Z7146 u40 40),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3642⟩,⟨⟨Z593,Z5121,Z593,Z593⟩,⟨(R (R Z1631 u16 16) u64 64),Z6288,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u49 Z2577 49),(R (R Z7412 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3880⟩,⟨⟨(R Z985 u84 84),Z5293,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1863,Z6534,Z1863,Z1863⟩,⟨(R u124 Z2975 124),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u124 Z2975 124),(R u124 Z2975 124)⟩,Z4251⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4313,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1122,(R (R Z5342 u20 20) u84 84),Z1122,Z1122⟩,⟨(R u103 Z2009 103),(R Z6614 u40 40),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u124 Z3083 124),(R Z7647 u54 54),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u65 Z226 65),Z4672,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1311,Z5537,Z1311,Z1311⟩,⟨Z2244,(R Z6873 u64 64),Z2244,Z2244⟩,Z3460⟩,⟨⟨Z502,Z5011,Z502,Z502⟩,⟨(R u93 Z1496 93),(R Z6002 u108 108),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R Z2484 u80 80) u108 108),Z7209,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,Z3729⟩,⟨⟨(R (R Z695 u16 16) u46 46),(R (R Z5193 u20 20) u84 84),(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨Z1712,(R (R (R Z6321 u16 16) u80 80) u108 108),Z1712,Z1712⟩,⟨(R u124 Z2662 124),(R (R Z7434 u16 16) u80 80),(R u124 Z2662 124),(R u124 Z2662 124)⟩,Z4100⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4394,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1155,(R (R Z5381 u20 20) u84 84),Z1155,Z1155⟩,⟨(R (R (R Z2082 u72 72) u102 102) u120 120),(R Z6723 u40 40),(R (R (R Z2082 u72 72) u102 102) u120 120),(R (R (R Z2082 u72 72) u102 102) u120 120)⟩,⟨(R (R u62 (R (R Z3180 u54 54) u61 61) 62) u64 64),Z7699,(R (R u62 (R (R Z3180 u54 54) u61 61) 62) u64 64),(R (R u62 (R (R Z3180 u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R (R Z4921 u20 20) u84 84),(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z1353,Z5603,Z1353,Z1353⟩,⟨(R u45 Z2306 45),(R Z6977 u54 54),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3527⟩,⟨⟨Z530,Z5072,Z530,Z530⟩,⟨(R u93 Z1528 93),(R (R Z6110 u16 16) u80 80),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2513 113),(R (R Z7297 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3767⟩,⟨⟨(R Z773 u80 80),Z5221,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1789,Z6360,Z1789,Z1789⟩,⟨(R u56 Z2792 56),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u56 Z2792 56),(R u56 Z2792 56)⟩,Z4147⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4466,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1193,(R Z5443 u91 91),Z1193,Z1193⟩,⟨(R Z2161 u46 46),(R (R (R Z6785 u16 16) u40 40) u80 80),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u124 Z3297 124),(R (R Z7769 u40 40) u108 108),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨(R u8 Z356 8),(R (R Z4946 u20 20) u84 84),(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1385,(R Z5697 u91 91),Z1385,Z1385⟩,⟨(R u109 Z2328 109),(R (R Z7078 u16 16) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3596⟩,⟨⟨(R Z564 u91 91),Z5101,(R Z564 u91 91),(R Z564 u91 91)⟩,⟨(R u93 Z1581 93),Z6200,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2549 113),(R (R Z7376 u40 40) u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3855⟩,⟨⟨Z926,(R Z5247 u91 91),Z926,Z926⟩,⟨Z1834,Z6454,Z1834,Z1834⟩,⟨(R u113 Z2921 113),(R (R (R Z7471 u16 16) u80 80) u108 108),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z4203⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4527,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u56 Z1216 56),(R Z5509 u91 91),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2210,(R Z6840 u40 40),Z2210,Z2210⟩,⟨Z3357,(R (R Z7823 u54 54) u108 108),Z3357,Z3357⟩⟩,⟨⟨Z472,Z4974,Z472,Z472⟩,⟨(R u29 Z1473 29),Z5954,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z7169 u64 64),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3651⟩,⟨⟨(R Z612 u80 80),(R Z5131 u91 91),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1647,(R (R Z6296 u16 16) u80 80),Z1647,Z1647⟩,⟨(R u49 Z2588 49),(R (R (R Z7416 u16 16) u80 80) u108 108),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3885⟩,⟨⟨(R u29 Z1044 29),Z5306,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1869 u108 108),(R Z6544 u108 108),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u124 Z2988 124),(R Z7552 u54 54),(R u124 Z2988 124),(R u124 Z2988 124)⟩,(R (R Z4258 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4327,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1134,(R (R (R Z5352 u20 20) u84 84) u91 91),Z1134,Z1134⟩,⟨(R u103 Z2015 103),(R (R Z6636 u54 54) u108 108),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u124 Z3091 124),(R Z7653 u108 108),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z244,Z4706,Z244,Z244⟩,⟨Z1322,Z5566,Z1322,Z1322⟩,⟨Z2251,(R (R Z6886 u16 16) u80 80),Z2251,Z2251⟩,Z3465⟩,⟨⟨Z506,Z5046,Z506,Z506⟩,⟨Z1500,Z6020,Z1500,Z1500⟩,⟨(R u49 Z2492 49),Z7239,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3737⟩,⟨⟨(R Z719 u80 80),(R (R Z5198 u20 20) u84 84),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1736,(R (R Z6328 u16 16) u80 80),Z1736,Z1736⟩,⟨(R u113 Z2713 113),(R (R Z7438 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z4119⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4418,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1169,(R (R Z5407 u20 20) u84 84),Z1169,Z1169⟩,⟨(R u109 Z2110 109),(R Z6759 u54 54),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z3211,(R Z7734 u108 108),Z3211,Z3211⟩⟩,⟨⟨Z300,(R Z4925 u91 91),Z300,Z300⟩,⟨Z1357,Z5616,Z1357,Z1357⟩,⟨(R u109 Z2315 109),(R (R Z7017 u54 54) u108 108),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3536⟩,⟨⟨Z539,(R (R Z5077 u20 20) u84 84),Z539,Z539⟩,⟨(R u93 Z1534 93),Z6136,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2517 113),(R (R Z7301 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3794⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5225,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u103 Z1808 103),(R Z6376 u108 108),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2828,(R (R (R Z7456 u16 16) u54 54) u80 80),Z2828,Z2828⟩,Z4163⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4472 u91 91),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1197,(R Z5453 u91 91),Z1197,Z1197⟩,⟨Z2180,(R (R Z6790 u16 16) u80 80),Z2180,Z2180⟩,⟨Z3318,(R Z7779 u108 108),Z3318,Z3318⟩⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u40 40),Z4953,(R (R (R u8 Z377 8) u16 16) u40 40),(R (R (R u8 Z377 8) u16 16) u40 40)⟩,⟨Z1419,Z5712,Z1419,Z1419⟩,⟨(R (R Z2381 u102 102) u126 126),Z7112,(R (R Z2381 u102 102) u126 126),(R (R Z2381 u102 102) u126 126)⟩,Z3617⟩,⟨⟨Z569,Z5105,Z569,Z569⟩,⟨(R u93 Z1594 93),Z6224,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2553 113),(R (R Z7401 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3868⟩,⟨⟨(R Z933 u84 84),(R Z5257 u91 91),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1847,(R Z6489 u64 64),Z1847,Z1847⟩,⟨(R u113 Z2934 113),(R (R Z7477 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩,Z4211⟩⟩,⟨⟨⟨(R u8 Z159 8),Z4535,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R (R Z1248 u72 72) u84 84),Z5515,(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨Z2214,(R Z6848 u40 40),Z2214,Z2214⟩,⟨Z3393,(R Z7833 u54 54),Z3393,Z3393⟩⟩,⟨⟨Z486,Z4981,Z486,Z486⟩,⟨(R u93 Z1484 93),(R (R Z5970 u16 16) u80 80),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R Z7191 u16 16) u80 80),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3672⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z5138,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R Z1655 u80 80),(R (R Z6302 u16 16) u80 80),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2602 113),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z4062⟩,⟨⟨(R u93 Z1082 93),(R (R Z5320 u20 20) u84 84),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6564,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R Z3020 u60 60),Z7576,(R Z3020 u60 60),(R Z3020 u60 60)⟩,(R (R (R Z4267 u20 20) u84 84) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4288 u20 20) u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1107,(R (R Z5330 u20 20) u84 84),Z1107,Z1107⟩,⟨(R (R (R (R u38 Z1948 38) u40 40) u46 46) u54 54),Z6588,(R (R (R (R u38 Z1948 38) u40 40) u46 46) u54 54),(R (R (R (R u38 Z1948 38) u40 40) u46 46) u54 54)⟩,⟨(R u124 Z3028 124),(R Z7618 u54 54),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R Z189 u72 72),Z4572,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1254,(R Z5525 u91 91),Z1254,Z1254⟩,⟨(R Z2236 u108 108),(R Z6857 u40 40),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3427⟩,⟨⟨Z495,(R Z4995 u91 91),Z495,Z495⟩,⟨(R u93 Z1489 93),Z5988,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R Z7196 u16 16) u80 80),(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩,Z3707⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5150,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6312 u16 16) u80 80),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2614 113),(R (R (R Z7427 u16 16) u80 80) u108 108),(R u113 Z2614 113),(R u113 Z2614 113)⟩,(R Z4075 u91 91)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4366,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1144,(R (R Z5366 u20 20) u84 84),Z1144,Z1144⟩,⟨(R u103 Z2024 103),(R (R Z6650 u64 64) u108 108),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u124 (R Z3102 u108 108) 124),(R (R Z7662 u40 40) u54 54),(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨(R u8 Z261 8),Z4907,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1341,Z5580,Z1341,Z1341⟩,⟨(R Z2265 u60 60),(R (R (R Z6938 u16 16) u40 40) u80 80),(R Z2265 u60 60),(R Z2265 u60 60)⟩,Z3495⟩,⟨⟨Z511,Z5060,Z511,Z511⟩,⟨(R u29 Z1505 29),(R (R Z6042 u16 16) u80 80),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2506 113),(R Z7269 u40 40),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3758⟩,⟨⟨(R Z745 u16 16),Z5208,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R Z1761 u102 102),(R (R Z6342 u16 16) u80 80),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R (R Z2782 u120 120) u126 126),(R (R Z7444 u16 16) u80 80),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩,(R (R Z4128 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4431,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1179,Z5424,Z1179,Z1179⟩,⟨Z2150,(R Z6774 u54 54),Z2150,Z2150⟩,⟨Z3242,(R (R Z7747 u40 40) u64 64),Z3242,Z3242⟩⟩,⟨⟨(R u103 Z342 103),Z4936,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1370,(R Z5657 u91 91),Z1370,Z1370⟩,⟨(R u109 Z2320 109),(R (R Z7053 u16 16) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3575⟩,⟨⟨Z551,Z5088,Z551,Z551⟩,⟨(R u29 Z1557 29),(R (R Z6174 u16 16) u80 80),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2522,Z7332,Z2522,Z2522⟩,Z3827⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5235 u91 91),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1821,Z6412,Z1821,Z1821⟩,⟨(R u103 Z2833 103),(R (R (R (R Z7463 u16 16) u40 40) u54 54) u80 80),(R u103 Z2833 103),(R u103 Z2833 103)⟩,Z4188⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4494 u91 91),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1203,Z5463,Z1203,Z1203⟩,⟨(R Z2186 u108 108),Z6819,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3331,(R (R Z7797 u40 40) u108 108),Z3331,Z3331⟩⟩,⟨⟨(R u65 Z434 65),Z4965,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u124 Z1455 124),Z5738,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u45 Z2394 45),(R Z7137 u40 40),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3637⟩,⟨⟨Z580,(R Z5115 u91 91),Z580,Z580⟩,⟨(R Z1628 u64 64),Z6256,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2558 113),(R (R Z7409 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3877⟩,⟨⟨Z981,Z5267,Z981,Z981⟩,⟨Z1856,(R Z6516 u54 54),Z1856,Z1856⟩,⟨(R u62 Z2963 62),(R (R Z7484 u16 16) u80 80),(R u62 Z2963 62),(R u62 Z2963 62)⟩,Z4234⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4296 u20 20) u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1119 u54 54),(R (R Z5339 u20 20) u84 84),(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨(R u103 Z2006 103),(R (R Z6602 u40 40) u108 108),(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R Z3051 u91 91),(R Z7644 u40 40),(R Z3051 u91 91),(R Z3051 u91 91)⟩⟩,⟨⟨(R (R Z193 u72 72) u84 84),Z4655,(R (R Z193 u72 72) u84 84),(R (R Z193 u72 72) u84 84)⟩,⟨(R Z1304 u91 91),Z5532,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R Z2240 u108 108),(R Z6867 u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3455⟩,⟨⟨Z499,Z5005,Z499,Z499⟩,⟨(R u93 Z1493 93),Z5996,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2475,(R (R (R Z7201 u16 16) u64 64) u80 80),Z2475,Z2475⟩,Z3718⟩,⟨⟨Z671,Z5178,Z671,Z671⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z6317 u16 16) u40 40) u80 80),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2626,(R (R Z7431 u16 16) u80 80),Z2626,Z2626⟩,Z4083⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4374 u91 91),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1148,(R (R Z5375 u20 20) u84 84),Z1148,Z1148⟩,⟨(R u103 Z2028 103),Z6696,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7673 u54 54),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z281,Z4911,Z281,Z281⟩,⟨Z1345,Z5598,Z1345,Z1345⟩,⟨(R u45 Z2302 45),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3503⟩,⟨⟨Z522,Z5066,Z522,Z522⟩,⟨(R u62 (R u29 Z1509 29) 62),(R Z6070 u40 40),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u113 Z2510 113),(R Z7282 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3762⟩,⟨⟨Z750,Z5215,Z750,Z750⟩,⟨(R Z1786 u39 39),(R (R (R Z6348 u16 16) u64 64) u80 80),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨Z2787,(R (R (R Z7448 u16 16) u54 54) u80 80),Z2787,Z2787⟩,Z4140⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4450,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1184,Z5437,Z1184,Z1184⟩,⟨(R Z2157 u46 46),(R (R Z6782 u16 16) u80 80),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3261,(R Z7758 u64 64),Z3261,Z3261⟩⟩,⟨⟨(R u103 Z346 103),(R (R Z4941 u20 20) u84 84),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1381,(R Z5688 u91 91),Z1381,Z1381⟩,⟨(R u109 Z2324 109),(R (R (R Z7074 u16 16) u40 40) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3589⟩,⟨⟨(R Z561 u91 91),Z5095,(R Z561 u91 91),(R Z561 u91 91)⟩,⟨(R u29 Z1567 29),Z6185,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2530 49),(R Z7361 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3832⟩,⟨⟨(R Z906 u20 20),Z5241,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1828,Z6440,Z1828,Z1828⟩,⟨(R (R u56 (R Z2865 u40 40) 56) u64 64),(R (R (R (R Z7467 u16 16) u40 40) u64 64) u80 80),(R (R u56 (R Z2865 u40 40) 56) u64 64),(R (R u56 (R Z2865 u40 40) 56) u64 64)⟩,Z4198⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4511 u91 91),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u56 Z1210 56),Z5494,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z2198,Z6823,Z2198,Z2198⟩,⟨Z3339,(R (R Z7807 u40 40) u64 64),Z3339,Z3339⟩⟩,⟨⟨Z455,Z4969,Z455,Z455⟩,⟨(R u29 Z1469 29),Z5842,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R Z7153 u54 54) u108 108),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3644⟩,⟨⟨Z594,Z5122,Z594,Z594⟩,⟨(R (R Z1632 u16 16) u64 64),(R Z6290 u64 64),(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u49 Z2578 49),(R (R Z7413 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3881⟩,⟨⟨(R (R Z986 u84 84) u91 91),Z5297,(R (R Z986 u84 84) u91 91),(R (R Z986 u84 84) u91 91)⟩,⟨(R Z1865 u108 108),Z6536,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u124 Z2976 124),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u124 Z2976 124),(R u124 Z2976 124)⟩,Z4252⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4314,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1124,(R (R Z5345 u20 20) u84 84),Z1124,Z1124⟩,⟨(R u103 Z2010 103),(R Z6624 u40 40),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u124 Z3085 124),Z7649,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R u65 Z227 65),Z4675,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1315,Z5541,Z1315,Z1315⟩,⟨Z2246,(R Z6875 u54 54),Z2246,Z2246⟩,Z3462⟩,⟨⟨Z503,Z5014,Z503,Z503⟩,⟨(R u93 Z1497 93),(R Z6004 u108 108),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R Z2486 u80 80) u108 108),Z7218,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,Z3730⟩,⟨⟨Z714,(R (R Z5194 u20 20) u84 84),Z714,Z714⟩,⟨(R u38 Z1723 38),(R (R (R Z6322 u16 16) u80 80) u108 108),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u124 Z2668 124),(R (R Z7435 u16 16) u80 80),(R u124 Z2668 124),(R u124 Z2668 124)⟩,Z4103⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4398,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1158,(R (R Z5398 u20 20) u84 84),Z1158,Z1158⟩,⟨(R u45 Z2084 45),(R (R Z6733 u16 16) u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),(R (R Z7707 u40 40) u54 54),(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z4922,(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1354,Z5607,Z1354,Z1354⟩,⟨(R (R (R u45 Z2312 45) u46 46) u61 61),Z6992,(R (R (R u45 Z2312 45) u46 46) u61 61),(R (R (R u45 Z2312 45) u46 46) u61 61)⟩,Z3528⟩,⟨⟨Z531,(R (R Z5073 u20 20) u84 84),Z531,Z531⟩,⟨(R u93 Z1529 93),Z6116,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2514 113),(R (R Z7298 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3771⟩,⟨⟨(R Z774 u80 80),Z5222,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u103 Z1796 103),Z6364,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u56 Z2794 56),(R (R (R Z7453 u16 16) u40 40) u80 80),(R u56 Z2794 56),(R u56 Z2794 56)⟩,Z4148⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4467,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1194,(R Z5447 u91 91),Z1194,Z1194⟩,⟨Z2170,(R (R (R Z6786 u16 16) u80 80) u108 108),Z2170,Z2170⟩,⟨Z3300,(R Z7770 u40 40),Z3300,Z3300⟩⟩,⟨⟨(R u8 Z359 8),(R (R Z4947 u20 20) u84 84),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1413,(R Z5701 u91 91),Z1413,Z1413⟩,⟨(R u109 Z2356 109),(R (R Z7080 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3613⟩,⟨⟨Z565,Z5102,Z565,Z565⟩,⟨(R u93 Z1582 93),(R Z6202 u40 40),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2550 113),(R (R Z7382 u64 64) u108 108),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3857⟩,⟨⟨Z927,(R Z5251 u91 91),Z927,Z927⟩,⟨Z1838,Z6458,Z1838,Z1838⟩,⟨(R u113 Z2927 113),(R (R (R Z7472 u16 16) u80 80) u108 108),(R u113 Z2927 113),(R u113 Z2927 113)⟩,(R Z4206 u91 91)⟩⟩,⟨⟨⟨Z139,Z4528,Z139,Z139⟩,⟨(R u56 (R u8 Z1217 8) 56),Z5510,(R u56 (R u8 Z1217 8) 56),(R u56 (R u8 Z1217 8) 56)⟩,⟨Z2211,(R Z6841 u108 108),Z2211,Z2211⟩,⟨Z3359,(R (R Z7824 u54 54) u108 108),Z3359,Z3359⟩⟩,⟨⟨Z475,Z4978,Z475,Z475⟩,⟨(R u29 Z1474 29),Z5958,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2420 109),(R (R Z7173 u16 16) u80 80),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3652⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R Z5132 u91 91),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨Z1650,(R (R Z6298 u16 16) u80 80),Z1650,Z1650⟩,⟨(R u49 Z2589 49),(R (R (R Z7418 u16 16) u54 54) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3886⟩,⟨⟨(R u93 Z1070 93),(R (R Z5313 u20 20) u84 84),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1870 u108 108),(R Z6552 u54 54),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R Z2997 u126 126),(R Z7556 u64 64),(R Z2997 u126 126),(R Z2997 u126 126)⟩,(R (R Z4262 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4341,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1135,(R (R (R Z5353 u20 20) u84 84) u91 91),Z1135,Z1135⟩,⟨(R u103 Z2016 103),(R Z6640 u108 108),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u124 Z3093 124),Z7654,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z247,Z4707,Z247,Z247⟩,⟨Z1323,Z5567,Z1323,Z1323⟩,⟨Z2253,(R Z6893 u40 40),Z2253,Z2253⟩,Z3467⟩,⟨⟨Z507,Z5050,Z507,Z507⟩,⟨(R u29 Z1501 29),Z6022,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2493 49),(R Z7240 u40 40),(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3738⟩,⟨⟨(R Z720 u80 80),(R (R Z5201 u20 20) u84 84),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1753,(R (R (R Z6330 u16 16) u54 54) u80 80),Z1753,Z1753⟩,⟨(R u113 Z2719 113),(R (R (R Z7439 u16 16) u54 54) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z4120⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4422 u91 91),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1170,(R (R Z5411 u20 20) u84 84),Z1170,Z1170⟩,⟨(R u109 Z2121 109),(R Z6763 u64 64),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7740 u64 64),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u8 Z308 8),Z4926,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1358,Z5638,Z1358,Z1358⟩,⟨(R u109 Z2316 109),(R (R Z7021 u64 64) u108 108),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3538⟩,⟨⟨Z542,(R (R Z5078 u20 20) u84 84),Z542,Z542⟩,⟨Z1553,(R Z6138 u40 40),Z1553,Z1553⟩,⟨(R u113 Z2518 113),(R (R (R Z7302 u16 16) u54 54) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3799⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5228,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u103 Z1809 103),(R Z6384 u54 54),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u103 Z2829 103),(R (R Z7459 u16 16) u80 80),(R u103 Z2829 103),(R u103 Z2829 103)⟩,Z4167⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4475 u91 91),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1198,Z5454,Z1198,Z1198⟩,⟨Z2182,(R (R Z6791 u16 16) u80 80),Z2182,Z2182⟩,⟨Z3323,(R (R Z7781 u64 64) u108 108),Z3323,Z3323⟩⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u40 40),(R Z4954 u91 91),(R (R (R u8 Z378 8) u16 16) u40 40),(R (R (R u8 Z378 8) u16 16) u40 40)⟩,⟨Z1425,Z5716,Z1425,Z1425⟩,⟨Z2382,(R Z7113 u54 54),Z2382,Z2382⟩,Z3618⟩,⟨⟨Z573,Z5108,Z573,Z573⟩,⟨(R u93 Z1595 93),Z6228,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2554 113),(R (R Z7402 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3873⟩,⟨⟨Z936,Z5258,Z936,Z936⟩,⟨Z1848,Z6496,Z1848,Z1848⟩,⟨(R u113 Z2939 113),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩,Z4215⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4536,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R (R (R Z1250 u72 72) u84 84) u120 120),Z5516,(R (R (R Z1250 u72 72) u84 84) u120 120),(R (R (R Z1250 u72 72) u84 84) u120 120)⟩,⟨Z2215,(R Z6849 u108 108),Z2215,Z2215⟩,⟨Z3395,(R Z7834 u54 54),Z3395,Z3395⟩⟩,⟨⟨Z488,Z4985,Z488,Z488⟩,⟨(R u93 Z1485 93),(R (R Z5972 u16 16) u80 80),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2424 109),(R (R Z7192 u16 16) u80 80),(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3674⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z5141,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R Z1656 u80 80),(R (R Z6304 u16 16) u80 80),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2603 113),(R (R Z7423 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z4063⟩,⟨⟨(R u93 Z1083 93),(R (R Z5321 u20 20) u84 84),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z6572 u40 40),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R Z3022 u60 60),(R Z7598 u108 108),(R Z3022 u60 60),(R Z3022 u60 60)⟩,(R (R (R Z4268 u20 20) u84 84) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4291 u20 20) u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1116,(R (R Z5333 u20 20) u84 84),Z1116,Z1116⟩,⟨(R (R (R u38 Z1949 38) u46 46) u54 54),Z6592,(R (R (R u38 Z1949 38) u46 46) u54 54),(R (R (R u38 Z1949 38) u46 46) u54 54)⟩,⟨(R u124 Z3030 124),(R Z7635 u40 40),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z4587,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨(R u29 Z1255 29),(R Z5526 u91 91),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2237 u108 108),(R (R Z6858 u40 40) u54 54),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3451⟩,⟨⟨Z496,(R Z4997 u91 91),Z496,Z496⟩,⟨(R u93 Z1490 93),Z5990,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R (R (R Z2459 u16 16) u40 40) u46 46) u64 64),(R (R (R Z7197 u16 16) u54 54) u80 80),(R (R (R (R Z2459 u16 16) u40 40) u46 46) u64 64),(R (R (R (R Z2459 u16 16) u40 40) u46 46) u64 64)⟩,Z3708⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5156,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6313 u16 16) u80 80),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2615 113),(R (R Z7428 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z4077⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4367,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1145,(R (R Z5367 u20 20) u84 84),Z1145,Z1145⟩,⟨(R u103 Z2025 103),(R Z6656 u54 54),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u124 (R Z3103 u108 108) 124),(R Z7667 u108 108),(R u124 (R Z3103 u108 108) 124),(R u124 (R Z3103 u108 108) 124)⟩⟩,⟨⟨(R u38 (R u8 Z262 8) 38),Z4908,(R u38 (R u8 Z262 8) 38),(R u38 (R u8 Z262 8) 38)⟩,⟨Z1342,(R Z5587 u91 91),Z1342,Z1342⟩,⟨(R Z2266 u60 60),(R (R (R Z6939 u16 16) u80 80) u108 108),(R Z2266 u60 60),(R Z2266 u60 60)⟩,Z3496⟩,⟨⟨Z512,(R Z5061 u91 91),Z512,Z512⟩,⟨(R u29 Z1506 29),Z6046,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2507 113),(R (R Z7273 u54 54) u108 108),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3759⟩,⟨⟨(R Z746 u16 16),Z5209,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1762,(R (R Z6344 u16 16) u80 80),Z1762,Z1762⟩,⟨(R (R (R Z2784 u102 102) u120 120) u126 126),(R (R (R Z7445 u16 16) u40 40) u80 80),(R (R (R Z2784 u102 102) u120 120) u126 126),(R (R (R Z2784 u102 102) u120 120) u126 126)⟩,Z4130⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4444,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1180,Z5426,Z1180,Z1180⟩,⟨Z2151,(R Z6778 u64 64),Z2151,Z2151⟩,⟨Z3246,(R (R Z7749 u54 54) u108 108),Z3246,Z3246⟩⟩,⟨⟨Z343,(R (R Z4938 u20 20) u84 84),Z343,Z343⟩,⟨Z1374,(R Z5658 u91 91),Z1374,Z1374⟩,⟨(R u109 Z2321 109),(R (R Z7069 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3581⟩,⟨⟨Z556,(R Z5090 u91 91),Z556,Z556⟩,⟨(R u29 Z1564 29),(R (R Z6176 u16 16) u80 80),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2524 49),Z7341,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3829⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5236,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1822,Z6414,Z1822,Z1822⟩,⟨(R Z2835 u120 120),(R (R (R Z7464 u16 16) u40 40) u80 80),(R Z2835 u120 120),(R Z2835 u120 120)⟩,(R (R Z4190 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4495 u91 91),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u8 Z1204 8),Z5488,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R Z2188 u108 108),Z6820,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3333,(R (R (R Z7798 u40 40) u54 54) u108 108),Z3333,Z3333⟩⟩,⟨⟨(R u65 Z440 65),Z4966,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u124 Z1458 124),Z5742,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u45 Z2395 45),(R Z7138 u108 108),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3639⟩,⟨⟨Z581,Z5116,Z581,Z581⟩,⟨(R (R Z1629 u16 16) u64 64),Z6260,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨Z2574,(R (R (R Z7410 u16 16) u64 64) u80 80),Z2574,Z2574⟩,Z3878⟩,⟨⟨(R (R Z983 u84 84) u91 91),Z5272,(R (R Z983 u84 84) u91 91),(R (R Z983 u84 84) u91 91)⟩,⟨Z1857,Z6524,Z1857,Z1857⟩,⟨(R u62 Z2965 62),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u62 Z2965 62),(R u62 Z2965 62)⟩,Z4235⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4310 u20 20) u84 84),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1120 u54 54),(R (R (R Z5340 u20 20) u84 84) u91 91),(R Z1120 u54 54),(R Z1120 u54 54)⟩,⟨(R u103 Z2007 103),(R (R Z6604 u40 40) u108 108),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u124 Z3079 124),(R Z7645 u108 108),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R u1 Z195 1),Z4656,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1307,Z5535,Z1307,Z1307⟩,⟨Z2241,(R (R Z6868 u64 64) u108 108),Z2241,Z2241⟩,Z3456⟩,⟨⟨Z500,Z5006,Z500,Z500⟩,⟨(R u93 Z1494 93),(R Z5998 u40 40),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R Z2482 u108 108),Z7205,(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3719⟩,⟨⟨(R Z692 u16 16),Z5182,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z6318 u16 16) u40 40) u80 80),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2628,(R (R Z7432 u16 16) u80 80),Z2628,Z2628⟩,Z4095⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4376 u91 91),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1152,(R (R Z5376 u20 20) u84 84),Z1152,Z1152⟩,⟨(R u103 Z2029 103),Z6704,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7678 u54 54),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z290,Z4914,Z290,Z290⟩,⟨Z1347,Z5601,Z1347,Z1347⟩,⟨(R u45 Z2303 45),(R Z6974 u40 40),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3505⟩,⟨⟨Z524,Z5067,Z524,Z524⟩,⟨(R u62 (R u29 Z1510 29) 62),Z6086,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u113 Z2511 113),(R (R Z7295 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3763⟩,⟨⟨(R Z771 u80 80),Z5216,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R Z1787 u39 39),Z6352,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u56 Z2789 56),(R (R Z7450 u16 16) u80 80),(R u56 Z2789 56),(R u56 Z2789 56)⟩,(R Z4143 u91 91)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4451,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1190,Z5438,Z1190,Z1190⟩,⟨(R Z2158 u46 46),(R (R Z6783 u16 16) u80 80),(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨Z3263,(R (R Z7762 u54 54) u64 64),Z3263,Z3263⟩⟩,⟨⟨(R Z347 u72 72),(R (R Z4942 u20 20) u84 84),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1383,(R Z5692 u91 91),Z1383,Z1383⟩,⟨(R u109 Z2325 109),(R (R (R Z7075 u16 16) u80 80) u108 108),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3591⟩,⟨⟨(R Z562 u91 91),Z5096,(R Z562 u91 91),(R Z562 u91 91)⟩,⟨(R u29 Z1568 29),Z6192,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2531 49),(R Z7363 u108 108),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3847⟩,⟨⟨(R Z907 u20 20),Z5242,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1832,Z6444,Z1832,Z1832⟩,⟨(R (R u56 (R (R Z2866 u40 40) u54 54) 56) u64 64),(R (R (R Z7468 u16 16) u80 80) u108 108),(R (R u56 (R (R Z2866 u40 40) u54 54) 56) u64 64),(R (R u56 (R (R Z2866 u40 40) u54 54) 56) u64 64)⟩,Z4200⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4512 u91 91),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u56 (R u8 Z1211 8) 56),Z5498,(R u56 (R u8 Z1211 8) 56),(R u56 (R u8 Z1211 8) 56)⟩,⟨Z2199,Z6826,Z2199,Z2199⟩,⟨Z3351,(R (R Z7818 u54 54) u108 108),Z3351,Z3351⟩⟩,⟨⟨Z459,Z4972,Z459,Z459⟩,⟨(R u29 Z1470 29),Z5846,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2411 109),(R (R Z7157 u64 64) u108 108),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3647⟩,⟨⟨Z599,Z5126,Z599,Z599⟩,⟨Z1639,(R Z6292 u64 64),Z1639,Z1639⟩,⟨(R u49 Z2579 49),(R (R Z7414 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3882⟩,⟨⟨(R Z988 u91 91),Z5298,(R Z988 u91 91),(R Z988 u91 91)⟩,⟨(R Z1866 u108 108),(R Z6538 u40 40),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u124 Z2986 124),Z7492,(R u124 Z2986 124),(R u124 Z2986 124)⟩,(R (R Z4254 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4318,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1132,(R (R Z5347 u20 20) u84 84),Z1132,Z1132⟩,⟨(R u103 Z2011 103),(R Z6632 u108 108),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u124 Z3087 124),(R Z7651 u64 64),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u65 Z232 65),Z4676,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1316,Z5544,Z1316,Z1316⟩,⟨Z2247,(R Z6882 u64 64),Z2247,Z2247⟩,Z3463⟩,⟨⟨Z504,Z5041,Z504,Z504⟩,⟨(R u93 Z1498 93),(R Z6012 u54 54),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R (R Z2487 u80 80) u108 108),(R Z7230 u40 40),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,Z3733⟩,⟨⟨Z715,(R (R Z5195 u20 20) u84 84),Z715,Z715⟩,⟨(R u38 Z1729 38),(R (R (R Z6324 u16 16) u80 80) u108 108),(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R (R Z2677 u84 84) u120 120),(R (R (R Z7436 u16 16) u40 40) u80 80),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩,Z4104⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4400,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1160,(R (R Z5402 u20 20) u84 84),Z1160,Z1160⟩,⟨(R u45 Z2090 45),(R Z6740 u40 40),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R (R u62 (R (R (R Z3182 u46 46) u54 54) u61 61) 62) u64 64),(R (R Z7713 u54 54) u108 108),(R (R u62 (R (R (R Z3182 u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3182 u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z4923,(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨Z1355,Z5610,Z1355,Z1355⟩,⟨(R u109 Z2313 109),(R Z7002 u108 108),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3531⟩,⟨⟨Z534,(R (R Z5074 u20 20) u84 84),Z534,Z534⟩,⟨(R u93 Z1531 93),Z6118,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2515 113),(R (R (R Z7299 u16 16) u40 40) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3773⟩,⟨⟨Z776,(R Z5223 u91 91),Z776,Z776⟩,⟨(R u103 Z1798 103),Z6366,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u56 Z2796 56),(R (R (R Z7454 u16 16) u80 80) u108 108),(R u56 Z2796 56),(R u56 Z2796 56)⟩,Z4151⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4468,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1195,(R Z5448 u91 91),Z1195,Z1195⟩,⟨Z2171,(R (R Z6787 u16 16) u80 80),Z2171,Z2171⟩,⟨(R u124 Z3309 124),(R (R Z7775 u40 40) u64 64),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨(R u8 Z365 8),(R (R Z4951 u20 20) u84 84),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1414,Z5710,Z1414,Z1414⟩,⟨(R u109 Z2359 109),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3614⟩,⟨⟨Z567,(R Z5103 u91 91),Z567,Z567⟩,⟨(R u93 Z1583 93),(R Z6208 u108 108),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2551 113),(R Z7383 u54 54),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3861⟩,⟨⟨(R Z930 u84 84),(R Z5252 u91 91),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R Z1840 u40 40),(R Z6462 u40 40),(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R u113 Z2928 113),(R (R (R (R Z7473 u16 16) u64 64) u80 80) u108 108),(R u113 Z2928 113),(R u113 Z2928 113)⟩,(R Z4207 u91 91)⟩⟩,⟨⟨⟨Z141,Z4531,Z141,Z141⟩,⟨(R u56 (R u8 Z1221 8) 56),Z5511,(R u56 (R u8 Z1221 8) 56),(R u56 (R u8 Z1221 8) 56)⟩,⟨Z2212,(R Z6843 u54 54),Z2212,Z2212⟩,⟨Z3390,(R (R (R Z7826 u54 54) u64 64) u108 108),Z3390,Z3390⟩⟩,⟨⟨Z478,(R Z4979 u91 91),Z478,Z478⟩,⟨(R u29 Z1475 29),Z5962,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2421 109),(R Z7187 u64 64),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3656⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R Z5133 u91 91),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R Z1653 u80 80),(R (R Z6300 u16 16) u80 80),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u49 Z2590 49),(R (R Z7419 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z4051⟩,⟨⟨(R u93 Z1076 93),(R (R Z5314 u20 20) u84 84),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1871,Z6554,Z1871,Z1871⟩,⟨Z2999,Z7567,Z2999,Z2999⟩,(R (R Z4264 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4347,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1137,(R (R (R Z5358 u20 20) u84 84) u91 91),Z1137,Z1137⟩,⟨(R u103 Z2019 103),(R Z6644 u108 108),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u124 Z3096 124),Z7657,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R u38 (R u8 Z251 8) 38),Z4904,(R u38 (R u8 Z251 8) 38),(R u38 (R u8 Z251 8) 38)⟩,⟨Z1327,Z5571,Z1327,Z1327⟩,⟨Z2255,(R (R Z6902 u16 16) u80 80),Z2255,Z2255⟩,Z3488⟩,⟨⟨Z508,(R (R Z5057 u20 20) u84 84),Z508,Z508⟩,⟨(R u29 Z1502 29),Z6024,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2496 49),(R Z7241 u108 108),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3739⟩,⟨⟨(R Z721 u80 80),(R (R Z5202 u20 20) u84 84),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1754,(R (R (R Z6332 u16 16) u54 54) u80 80),Z1754,Z1754⟩,⟨(R u113 Z2720 113),(R (R Z7440 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z4123⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4425,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1172,Z5418,Z1172,Z1172⟩,⟨(R u109 Z2122 109),(R (R Z6764 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R Z7741 u40 40) u108 108),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R Z326 u39 39),Z4930,(R Z326 u39 39),(R Z326 u39 39)⟩,⟨Z1359,Z5646,Z1359,Z1359⟩,⟨(R u109 Z2317 109),(R Z7022 u54 54),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3540⟩,⟨⟨Z543,(R (R Z5081 u20 20) u84 84),Z543,Z543⟩,⟨(R u29 Z1554 29),(R Z6144 u108 108),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2519 113),(R (R Z7305 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3800⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5229,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1815,Z6386,Z1815,Z1815⟩,⟨(R u103 Z2830 103),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u103 Z2830 103),(R u103 Z2830 103)⟩,Z4171⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4486 u91 91),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1199,Z5457,Z1199,Z1199⟩,⟨(R Z2183 u108 108),(R (R (R Z6792 u16 16) u64 64) u80 80),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3324,(R Z7782 u54 54),Z3324,Z3324⟩⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u40 40),Z4955,(R (R (R u8 Z379 8) u16 16) u40 40),(R (R (R u8 Z379 8) u16 16) u40 40)⟩,⟨(R (R Z1437 u20 20) u60 60),Z5732,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u45 Z2383 45),Z7128,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3619⟩,⟨⟨Z574,Z5109,Z574,Z574⟩,⟨(R Z1604 u91 91),(R (R Z6233 u16 16) u80 80),(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨(R u113 Z2555 113),(R (R (R Z7403 u16 16) u40 40) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3874⟩,⟨⟨(R Z959 u20 20),Z5261,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1850,Z6500,Z1850,Z1850⟩,⟨Z2942,(R (R (R Z7480 u16 16) u54 54) u80 80),Z2942,Z2942⟩,Z4227⟩⟩,⟨⟨⟨Z176,Z4551,Z176,Z176⟩,⟨(R (R Z1251 u72 72) u120 120),Z5520,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z2230,(R Z6851 u54 54),Z2230,Z2230⟩,⟨Z3399,(R Z7841 u64 64),Z3399,Z3399⟩⟩,⟨⟨Z489,Z4986,Z489,Z489⟩,⟨(R u93 Z1486 93),Z5976,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2435,(R (R Z7193 u16 16) u80 80),Z2435,Z2435⟩,Z3675⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5142,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R Z1657 u80 80),(R (R Z6308 u16 16) u80 80),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u113 Z2604 113),(R (R Z7424 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z4066⟩,⟨⟨Z1091,(R (R Z5322 u20 20) u84 84),Z1091,Z1091⟩,⟨(R u38 Z1931 38),(R Z6576 u108 108),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R Z3023 u60 60),Z7599,(R Z3023 u60 60),(R Z3023 u60 60)⟩,(R (R Z4270 u20 20) u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27064 ok27064)
