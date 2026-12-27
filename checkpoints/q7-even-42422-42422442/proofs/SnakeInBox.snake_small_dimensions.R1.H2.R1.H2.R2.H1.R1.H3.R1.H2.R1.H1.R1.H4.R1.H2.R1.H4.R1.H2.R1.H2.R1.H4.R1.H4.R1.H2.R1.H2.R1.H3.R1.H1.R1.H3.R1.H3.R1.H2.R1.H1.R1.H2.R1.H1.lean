import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s28697 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473729) (lf 57349) (lf 57349)) (node (lf 11611234443) (lf 101165472088072) (lf 11611234443) (lf 11611234443)) (node (lf 126458200121478) (lf 114361557778440) (lf 126458200121478) (lf 126458200121478)) (lf 7852564517)) (node (node (lf 42334217805837) (lf 3252619) (lf 42334217805837) (lf 42334217805837)) (node (lf 7583703085) (lf 138002669092878) (lf 7583703085) (lf 7583703085)) (node (lf 7449698375) (lf 6789194534027151147028) (lf 7449698375) (lf 7449698375)) (lf 68726792233005)) (node (node (lf 954862087519248530) (lf 8855220876281263800364) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 135802505339063) (lf 1130512369261789222) (lf 135802505339063) (lf 135802505339063)) (node (lf 119311441748167) (lf 972891880533196848) (lf 119311441748167) (lf 119311441748167)) (lf 16577896691)) (node (node (lf 12819095695) (lf 131953610063926) (lf 12819095695) (lf 12819095695)) (node (lf 12953559197) (lf 1107994370387132486) (lf 12953559197) (lf 12953559197)) (lf 6510321693) (lf 3219847))) (node (node (node (lf 2483200005) (lf 3539277) (lf 2483200005) (lf 2483200005)) (node (lf 90673421238059478307602444) (lf 134150821412872) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 128107132035271) (lf 1044953867785797640) (lf 128107132035271) (lf 128107132035271)) (lf 7047274567)) (node (node (lf 3154239495) (lf 94568469331996) (lf 3154239495) (lf 3154239495)) (node (lf 12282405043) (lf 1130504671472320532) (lf 12282405043) (lf 12282405043)) (node (lf 1080987069898653896) (lf 7969741119849947774998) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 130307497500845)) (node (node (lf 100615985488007) (lf 116559775957036) (lf 100615985488007) (lf 100615985488007)) (node (lf 1515577) (lf 114361021718576) (lf 1515577) (lf 1515577)) (node (lf 8191327264458147414166) (lf 1071971072872398904) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 134706483601589)) (node (node (lf 1315106070263537668) (lf 138551351017536) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 12953575583) (lf 1130533263338471512) (lf 12953575583) (lf 12953575583)) (lf 16980353181) (lf 3522833))) (node (node (node (lf 4764852231) (lf 3375457) (lf 4764852231) (lf 4764852231)) (node (lf 1433647) (lf 882790748511567884) (lf 1433647) (lf 1433647)) (node (lf 15772262603) (lf 7969786150348663422988) (lf 15772262603) (lf 15772262603)) (lf 16577781927)) (node (node (lf 3288440841) (lf 117658213859356) (lf 3288440841) (lf 3288440841)) (node (lf 101716973740181) (lf 828747553654112278) (lf 101716973740181) (lf 101716973740181)) (node (lf 64327403610133) (lf 8781442902787499622436) (lf 64327403610133) (lf 64327403610133)) (lf 1080995317913796782)) (node (node (lf 3825377289) (lf 9297978763947629002798) (lf 3825377289) (lf 3825377289)) (node (lf 417835) (lf 138002669436984) (lf 417835) (lf 417835)) (node (lf 119311441764553) (lf 9076861041537218084932) (lf 119311441764553) (lf 119311441764553)) (lf 135805928259798)) (node (node (lf 1324114369164140550) (lf 131955623329876) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 12953526449) (lf 1130538762238869612) (lf 12953526449) (lf 12953526449)) (lf 193520556818520) (lf 3473695))) (node (node (node (lf 80396297311661228071944203) (lf 3309929) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 131403384938639) (lf 1130538755796418572) (lf 131403384938639) (lf 131403384938639)) (node (lf 130305886871693) (lf 7969786151448175050766) (lf 130305886871693) (lf 130305886871693)) (lf 1080992019110461640)) (node (node (lf 1220629) (lf 100066161770526) (lf 1220629) (lf 1220629)) (node (lf 9002839869819446395028) (lf 1130500274499485732) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 134704738771093) (lf 936849888703348774) (lf 134704738771093) (lf 134704738771093)) (lf 16175194321)) (node (node (lf 10478020865789331144716) (lf 105565196386356) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 2056347) (lf 1062957274601717828) (lf 2056347) (lf 2056347)) (node (lf 1810635) (lf 1099005866386817128) (lf 1810635) (lf 1810635)) (lf 114852565098911132447113276)) (node (node (lf 15637880999) (lf 138001057775643) (lf 15637880999) (lf 15637880999)) (node (lf 117111747289221) (lf 1062930883167813640) (lf 117111747289221) (lf 117111747289221)) (lf 1892581) (lf 3457327)))) (node (node (node (node (lf 1204357) (lf 3178821) (lf 1204357) (lf 1204357)) (node (lf 1053937981860438154) (lf 108862053597192) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 40136939708425) (lf 972885277557686280) (lf 40136939708425) (lf 40136939708425)) (lf 15638241477)) (node (node (lf 95118293049477) (lf 3449251) (lf 95118293049477) (lf 95118293049477)) (node (lf 106114751783085) (lf 1130531059349127182) (lf 106114751783085) (lf 106114751783085)) (node (lf 1504253957554880526) (lf 7969822183543728963604) (lf 1504253957554880526) (lf 1504253957554880526)) (lf 132507057873101)) (node (node (lf 1237015) (lf 98967589650476) (lf 1237015) (lf 1237015)) (node (lf 100617327796375) (lf 1130531060959739942) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804653084887) (lf 1098992670099800112) (lf 135804653084887) (lf 135804653084887)) (lf 16577880243)) (node (node (lf 15100797085) (lf 138550679928886) (lf 15100797085) (lf 15100797085)) (node (lf 12684992669) (lf 118761215451224) (lf 12684992669) (lf 12684992669)) (lf 8389369933) (lf 3416479))) (node (node (node (lf 11074117765) (lf 3539279) (lf 11074117765) (lf 11074117765)) (node (lf 97318390243469) (lf 698136016963354636) (lf 97318390243469) (lf 97318390243469)) (node (lf 128107668906181) (lf 1108015258624950280) (lf 128107668906181) (lf 128107668906181)) (lf 7449927719)) (node (node (lf 3154370575) (lf 98966515908636) (lf 3154370575) (lf 3154370575)) (node (lf 16308953267) (lf 114359612375060) (lf 16308953267) (lf 16308953267)) (node (lf 14430150867) (lf 7305739397988488773654) (lf 14430150867) (lf 14430150867)) (lf 8855504637150434525356)) (node (node (lf 819742003734659206) (lf 131952938975276) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4362543157) (lf 1044931880975925296) (lf 4362543157) (lf 4362543157)) (node (lf 9076798001593970114710) (lf 9076861034940148318264) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 134705544077493)) (node (node (lf 15369347237) (lf 117661166649416) (lf 15369347237) (lf 15369347237)) (node (lf 1581121) (lf 1062977065811017832) (lf 1581121) (lf 1581121)) (lf 794719) (lf 3375385))) (node (node (node (lf 10134610055) (lf 3490145) (lf 10134610055) (lf 10134610055)) (node (lf 61026184060943) (lf 114359612309516) (lf 61026184060943) (lf 61026184060943)) (node (lf 1679437) (lf 972891878117277708) (lf 1679437) (lf 1679437)) (lf 13282160193960349040712)) (node (node (lf 149536802717704) (lf 138548935098396) (lf 149536802717704) (lf 149536802717704)) (node (lf 134702322573461) (lf 1130512368188047382) (lf 134702322573461) (lf 134702322573461)) (node (lf 102762089264516544363790356) (lf 7969885242734605287460) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 1974385)) (node (node (lf 1261056277933637652) (lf 105564793733166) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 1548459) (lf 1130533261190987832) (lf 1548459) (lf 1548459)) (node (lf 123159866687700) (lf 1071971073811923014) (lf 123159866687700) (lf 123159866687700)) (lf 135805122822326)) (node (node (lf 15503581351) (lf 131955757547606) (lf 15503581351) (lf 15503581351)) (node (lf 46734412161093) (lf 1130538762775740532) (lf 46734412161093) (lf 46734412161093)) (lf 1843423) (lf 3227941))) (node (node (node (lf 11476787339) (lf 3244397) (lf 11476787339) (lf 11476787339)) (node (lf 8781442908838841073806) (lf 738675560569667598) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 121510062301325) (lf 972891878251495438) (lf 121510062301325) (lf 121510062301325)) (lf 15906726091)) (node (node (lf 5704491029) (lf 109961766567966) (lf 5704491029) (lf 5704491029)) (node (lf 31339772796967) (lf 1130512369127571492) (lf 31339772796967) (lf 31339772796967)) (node (lf 9003002018649834406084) (lf 972891879862108198) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 132507057856721)) (node (node (lf 10537312397) (lf 131953475846196) (lf 10537312397) (lf 10537312397)) (node (lf 4362575917) (lf 1130537660042870852) (lf 4362575917) (lf 4362575917)) (node (lf 1827019) (lf 9076861052532334362712) (lf 1827019) (lf 1827019)) (lf 16980517089)) (node (node (lf 15637881009) (lf 85221546491912) (lf 15637881009) (lf 15637881009)) (node (lf 1026937276696404100) (lf 891795194289242120) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 1990887) (lf 3391797)))) (node (node (node (node (lf 80273610948740) (lf 3162439) (lf 80273610948740) (lf 80273610948740)) (node (lf 59926672416805) (lf 118757658394632) (lf 59926672416805) (lf 59926672416805)) (node (lf 57730333745221) (lf 972886377069330440) (lf 57730333745221) (lf 57730333745221)) (lf 15906676901)) (node (node (lf 774704907278172292) (lf 3416479) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 132504104607919) (lf 1130537656418992142) (lf 132504104607919) (lf 132504104607919)) (node (lf 123709085556937) (lf 1098992668220751892) (lf 123709085556937) (lf 123709085556937)) (lf 130307900154029)) (node (node (lf 2080563207) (lf 8855301941074556616748) (lf 2080563207) (lf 2080563207)) (node (lf 135802505322663) (lf 1107976778201088038) (lf 135802505322663) (lf 135802505322663)) (node (lf 135804250415255) (lf 9076861030542101807152) (lf 135804250415255) (lf 135804250415255)) (lf 68727329415253)) (node (node (lf 15033680028) (lf 112163071557696) (lf 15033680028) (lf 15033680028)) (node (lf 4362592311) (lf 129756331991148) (lf 4362592311) (lf 4362592311)) (lf 15101305037) (lf 3547567))) (node (node (node (lf 13221798021) (lf 3424599) (lf 13221798021) (lf 13221798021)) (node (lf 130304812884133) (lf 1130485979237498892) (lf 130304812884133) (lf 130304812884133)) (node (lf 1044949476249747652) (lf 6493920523659648335884) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 16040927463)) (node (node (lf 86871016292486) (lf 9298059818845317169180) (lf 86871016292486) (lf 86871016292486)) (node (lf 31339638464533) (lf 1062934734143586324) (lf 31339638464533) (lf 31339638464533)) (node (lf 14430134419) (lf 936856484699471894) (lf 14430134419) (lf 14430134419)) (lf 62129856897071)) (node (node (lf 963870386419851398) (lf 138550008840236) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 12953526453) (lf 1071953478740197424) (lf 12953526453) (lf 12953526453)) (node (lf 5973401685) (lf 972891881875374148) (lf 5973401685) (lf 5973401685)) (lf 1103514964915290292)) (node (node (lf 99517413499013) (lf 138551887888456) (lf 99517413499013) (lf 99517413499013)) (node (lf 1441187619047669808) (lf 1130538761970434152) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 778271) (lf 3391773))) (node (node (node (lf 13355901063) (lf 3195235) (lf 13355901063) (lf 13355901063)) (node (lf 97318524477583) (lf 1130531059214909452) (lf 97318524477583) (lf 97318524477583)) (node (lf 12249124496039062568972) (lf 1107999866938638348) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 1621357445551800392)) (node (node (lf 82814444134824463330082835) (lf 6641611579735509680158) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 101716973625493) (lf 1130531059885998102) (lf 101716973625493) (lf 101716973625493)) (node (lf 119311307530437) (lf 1062963872275464228) (lf 119311307530437) (lf 119311307530437)) (lf 62129722695729)) (node (node (lf 237595) (lf 116559910174766) (lf 237595) (lf 237595)) (node (lf 1564843) (lf 1130538758749208632) (lf 1564843) (lf 1564843)) (node (lf 778333) (lf 8707836089169320017990) (lf 778333) (lf 778333)) (lf 1007731)) (node (node (lf 100617059360903) (lf 138554572243056) (lf 100617059360903) (lf 100617059360903)) (node (lf 11953940565910847266820) (lf 972854491231649800) (lf 11953940565910847266820) (lf 11953940565910847266820)) (lf 15101272273) (lf 3162407))) (node (node (node (lf 1155085) (lf 3408241) (lf 1155085) (lf 1155085)) (node (lf 1450033) (lf 1130500273023090702) (lf 1450033) (lf 1450033)) (node (lf 130305886822541) (lf 1107999867072856078) (lf 130305886822541) (lf 130305886822541)) (lf 15772246187)) (node (node (lf 117108525670547) (lf 116558836432926) (lf 117108525670547) (lf 117108525670547)) (node (lf 65424633159703) (lf 1130533259848810532) (lf 65424633159703) (lf 65424633159703)) (node (lf 9003002017000365523092) (lf 1107999868683468838) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 16175145169)) (node (node (lf 8117414155484147122316) (lf 138550545711156) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4094074909) (lf 972886381565771846) (lf 4094074909) (lf 4094074909)) (lf 2056403) (lf 16913400032)) (node (node (lf 127555698213028) (lf 85222083428360) (lf 127555698213028) (lf 127555698213028)) (node (lf 12027736550504451858438) (lf 114360215437320) (lf 12027736550504451858438) (lf 12027736550504451858438)) (lf 7315726437) (lf 3506487)))) (node (node (node (node (lf 2483101701) (lf 3375437) (lf 2483101701) (lf 2483101701)) (node (lf 90671650296583557193433100) (lf 129752774836232) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 114912455614661) (lf 129756331606024) (lf 114912455614661) (lf 114912455614661)) (lf 9003074085041038983332)) (node (node (lf 7527046286980775231620) (lf 3539325) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1080969475564880044) (lf 1130493676355878932) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 123159329734856) (lf 7969732112650693017622) (lf 123159329734856) (lf 123159329734856)) (lf 139104396091565)) (node (node (lf 47832447049751) (lf 109962706092076) (lf 47832447049751) (lf 47832447049751)) (node (lf 9076653869361651925142) (lf 882802294390292528) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804653068487) (lf 9076689898154307928120) (lf 135804653068487) (lf 135804653068487)) (lf 13724936101522781798452)) (node (node (lf 15033958556) (lf 131954281152576) (lf 15033958556) (lf 15033958556)) (node (lf 4228309023) (lf 138005085552756) (lf 4228309023) (lf 4228309023)) (lf 16980353237) (lf 3490059))) (node (node (node (lf 2617319431) (lf 3440987) (lf 2617319431) (lf 2617319431)) (node (lf 8707655931444491223180) (lf 792718755963994124) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1663051) (lf 7969669056758351577100) (lf 1663051) (lf 1663051)) (lf 16577847527)) (node (node (lf 783713206178758790) (lf 112160655638556) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 93089501971846011145191444) (lf 1130538756333289492) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 64327135158341) (lf 9076861016248450646038) (lf 64327135158341) (lf 64327135158341)) (lf 132507192090799)) (node (node (lf 5972877333) (lf 9297969756748374245422) (lf 5972877333) (lf 5972877333)) (node (lf 516147) (lf 882806692436803640) (lf 516147) (lf 516147)) (node (lf 5973385289) (lf 1098992671441977412) (lf 5973385289) (lf 5973385289)) (lf 1684411689229664310)) (node (node (lf 1368103) (lf 1671244) (lf 1368103) (lf 1368103)) (node (lf 12953559225) (lf 1130537662727225452) (lf 12953559225) (lf 12953559225)) (lf 1843297) (lf 3522845))) (node (node (node (lf 4899020807) (lf 3178857) (lf 4899020807) (lf 4899020807)) (node (lf 131403384971431) (lf 1130534357749841932) (lf 131403384971431) (lf 131403384971431)) (node (lf 130306155323595) (lf 936831195394785294) (lf 130306155323595) (lf 130306155323595)) (lf 15638257865)) (node (node (lf 12013723795) (lf 95668115193886) (lf 12013723795) (lf 12013723795)) (node (lf 134702322458773) (lf 1130534358420930582) (lf 134702322458773) (lf 134702322458773)) (node (lf 134705007239381) (lf 8707836070477622345764) (lf 134705007239381) (lf 134705007239381)) (lf 16175194349)) (node (node (lf 1286299) (lf 138550143057966) (lf 1286299) (lf 1286299)) (node (lf 1466523) (lf 138002669535300) (lf 1466523) (lf 1466523)) (node (lf 778315) (lf 1062968273274765400) (lf 778315) (lf 778315)) (lf 2056427)) (node (node (lf 12416508069) (lf 16844546056) (lf 12416508069) (lf 12416508069)) (node (lf 112713432342661) (lf 792714901499052040) (lf 112713432342661) (lf 112713432342661)) (lf 843877) (lf 3326247))) (node (node (node (lf 3020005381) (lf 3195253) (lf 3020005381) (lf 3020005381)) (node (lf 4362477615) (lf 1130511268139532302) (lf 4362477615) (lf 4362477615)) (node (lf 8707800064226900869260) (lf 6789077440436839301140) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 68726792478765)) (node (node (lf 117110136348821) (lf 138549069316126) (lf 117110136348821) (lf 117110136348821)) (node (lf 101717107957927) (lf 1130500274633703462) (lf 101717107957927) (lf 101717107957927)) (node (lf 48934106488855) (lf 7969822198936891752496) (lf 48934106488855) (lf 48934106488855)) (lf 8892402629997261095088)) (node (node (lf 10551960982613777399830) (lf 109963377180726) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8389107741) (lf 1130533262130511942) (lf 8389107741) (lf 8389107741)) (lf 9224371956932425629850) (lf 16107962560)) (node (node (lf 3154485291) (lf 91269867290632) (lf 3154485291) (lf 3154485291)) (node (lf 126458200129735) (lf 1062940778772611080) (lf 126458200129735) (lf 126458200129735)) (lf 7852630117) (lf 3350935))))) (node (node (node (node (node (lf 1161938600137375748) (lf 3506497) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 15772000427) (lf 138001057775624) (lf 15772000427) (lf 15772000427)) (node (lf 1646665) (lf 972878680487821320) (lf 1646665) (lf 1646665)) (lf 6778560549)) (node (node (lf 95118293049483) (lf 3277175) (lf 95118293049483) (lf 95118293049483)) (node (lf 7583834161) (lf 972862741193359374) (lf 7583834161) (lf 7583834161)) (node (lf 5033746447) (lf 936845489448812564) (lf 5033746447) (lf 5033746447)) (lf 110016824881924623630630956)) (node (node (lf 954862087049461892) (lf 95669054717996) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 101717107859607) (lf 114360350629926) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804250415315) (lf 1044949474571255856) (lf 135804250415315) (lf 135804250415315)) (lf 16443662547)) (node (node (lf 14966579343) (lf 131953610063926) (lf 14966579343) (lf 14966579343)) (node (lf 12685058221) (lf 1130538759688732742) (lf 12685058221) (lf 12685058221)) (lf 6241820749) (lf 3227907))) (node (node (node (lf 4630683653) (lf 3359055) (lf 4630683653) (lf 4630683653)) (node (lf 97318390292621) (lf 138005084798984) (lf 97318390292621) (lf 97318390292621)) (node (lf 128107668906183) (lf 1062968266563715080) (lf 128107668906183) (lf 128107668906183)) (lf 7047274535)) (node (node (lf 3154370575) (lf 8855220867485170778140) (lf 3154370575) (lf 3154370575)) (node (lf 12148170899) (lf 882790749048438804) (lf 12148170899) (lf 12148170899)) (node (lf 1728595) (lf 6789194535126662774806) (lf 1728595) (lf 1728595)) (lf 139104127393965)) (node (node (lf 118208171532423) (lf 9298113870836938735660) (lf 118208171532423) (lf 118208171532423)) (node (lf 35737953558581) (lf 138002669371440) (lf 35737953558581) (lf 35737953558581)) (node (lf 9076798002144061571222) (lf 1098992670636671032) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 139104664461525)) (node (node (lf 10773348927599370608644) (lf 9298077857433082495048) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 12819292335) (lf 1130534362850115672) (lf 12819292335) (lf 12819292335)) (lf 9298167940976408625308) (lf 3358995))) (node (node (node (lf 2617434119) (lf 3408225) (lf 2617434119) (lf 2617434119)) (node (lf 26941189349415) (lf 1130511268005314572) (lf 26941189349415) (lf 26941189349415)) (node (lf 13758980235) (lf 936849886958518284) (lf 13758980235) (lf 13758980235)) (lf 15503777959)) (node (node (lf 1225005487863463944) (lf 131951865233436) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 134702591025331) (lf 1130504671606538262) (lf 134702591025331) (lf 134702591025331)) (node (lf 64327672045637) (lf 936849888569131044) (lf 64327672045637) (lf 64327672045637)) (lf 131957436268718)) (node (node (lf 5972860937) (lf 100067235512366) (lf 5972860937) (lf 5972860937)) (node (lf 94905178124558540946620442) (lf 1130522266074546232) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 123709622509769) (lf 972891882009591878) (lf 123709622509769) (lf 123709622509769)) (lf 135805928259766)) (node (node (lf 10847144912193109417990) (lf 138552693194836) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1581241) (lf 1130537662861443182) (lf 1581241) (lf 1581241)) (lf 193520556802136) (lf 3490079))) (node (node (node (lf 9597722763) (lf 3342697) (lf 9597722763) (lf 9597722763)) (node (lf 131404458745999) (lf 698139315632504846) (lf 131404458745999) (lf 131404458745999)) (node (lf 121510062301381) (lf 8781442890692871716878) (lf 121510062301381) (lf 121510062301381)) (lf 7449976939)) (node (node (lf 1946329107) (lf 7379562407478526738462) (lf 1946329107) (lf 1946329107)) (node (lf 9002857884217955877012) (lf 1130504672546062372) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 134705007206597) (lf 936856485773213734) (lf 134705007206597) (lf 134705007206597)) (lf 16175194289)) (node (node (lf 10478164980977407000588) (lf 9298059832039456702516) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 9224227824150015983770) (lf 1130533261996294212) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 2056413) (lf 1099008065410072684) (lf 2056413) (lf 2056413)) (lf 16980549869)) (node (node (lf 12416589989) (lf 16846028827) (lf 12416589989) (lf 12416589989)) (node (lf 1026937276964864197) (lf 747680004065902600) (lf 1026937276964864197) (lf 1026937276964864197)) (lf 1925349) (lf 3522863)))) (node (node (node (node (lf 1138823) (lf 3195205) (lf 1138823) (lf 1138823)) (node (lf 1417261) (lf 138001997414408) (lf 1417261) (lf 1417261)) (node (lf 57730333745223) (lf 1044942872669356040) (lf 57730333745223) (lf 57730333745223)) (lf 15638241445)) (node (node (lf 112710479093893) (lf 3187075) (lf 112710479093893) (lf 112710479093893)) (node (lf 132503030849709) (lf 1062934733740933134) (lf 132503030849709) (lf 132503030849709)) (node (lf 1504262753647902734) (lf 936856484565254164) (lf 1504262753647902734) (lf 1504262753647902734)) (lf 132507057873069)) (node (node (lf 2080563219) (lf 100067101294636) (lf 2080563219) (lf 2080563219)) (node (lf 135801968418983) (lf 1130533259983028262) (lf 135801968418983) (lf 135801968418983)) (node (lf 122610110881943) (lf 1107999869354557488) (lf 122610110881943) (lf 122610110881943)) (lf 16309182643)) (node (node (lf 15101075615) (lf 7896107289032050409536) (lf 15101075615) (lf 15101075615)) (node (lf 16980091053) (lf 138003206504536) (lf 16980091053) (lf 16980091053)) (lf 6241755165) (lf 3449251))) (node (node (node (lf 13221601413) (lf 3391829) (lf 13221601413) (lf 13221601413)) (node (lf 130304007577765) (lf 698139315498287116) (lf 130304007577765) (lf 130304007577765)) (node (lf 128107668971721) (lf 936826797213990924) (lf 128107668971721) (lf 128107668971721)) (lf 7986798663)) (node (node (lf 96217938911371) (lf 100066027552796) (lf 96217938911371) (lf 96217938911371)) (node (lf 16308920467) (lf 138002669142036) (lf 16308920467) (lf 16308920467)) (node (lf 16309199059) (lf 936849887629606934) (lf 16309199059) (lf 16309199059)) (lf 9298226494919463764140)) (node (node (lf 963857191810515078) (lf 131952938975276) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 106115288719541) (lf 1130531061630828592) (lf 106115288719541) (lf 106115288719541)) (node (lf 1777753) (lf 936857587298123844) (lf 1777753) (lf 1777753)) (lf 1135041812513980628)) (node (node (lf 12148056197) (lf 123158724870216) (lf 12148056197) (lf 12148056197)) (node (lf 11806208975238779568176) (lf 1130533264412213352) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 6510338079) (lf 3424537))) (node (node (node (lf 11208351879) (lf 3514795) (lf 11208351879) (lf 11208351879)) (node (lf 61026049777679) (lf 972862741059141644) (lf 61026049777679) (lf 61026049777679)) (node (lf 59928551661581) (lf 1044949472155336716) (lf 59928551661581) (lf 59928551661581)) (lf 1621357445551800420)) (node (node (lf 149536802701320) (lf 94568603549726) (lf 149536802701320) (lf 149536802701320)) (node (lf 103916265447589) (lf 114359612391446) (lf 103916265447589) (lf 103916265447589)) (node (lf 102762974726248130400632852) (lf 9076689887159191650340) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 62129856946281)) (node (node (lf 1261056277933637640) (lf 109962840309806) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 1548443) (lf 1071957876786708536) (lf 1548443) (lf 1548443)) (node (lf 119311374647496) (lf 1098992671576195142) (lf 119311374647496) (lf 119311374647496)) (lf 1112522164304265398)) (node (node (lf 12282290311) (lf 1753174) (lf 12282290311) (lf 12282290311)) (node (lf 11953940565911115726917) (lf 666609712007053320) (lf 11953940565911115726917) (lf 11953940565911115726917)) (lf 15101305049) (lf 3260709))) (node (node (node (lf 13624270987) (lf 3309933) (lf 13624270987) (lf 13624270987)) (node (lf 8781505959783715651726) (lf 747682759824424974) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 130306155323533) (lf 1044949472289554446) (lf 130306155323533) (lf 130306155323533)) (lf 15906726059)) (node (node (lf 5704687637) (lf 109961766567966) (lf 5704687637) (lf 5704687637)) (node (lf 31339772698647) (lf 114360216412196) (lf 31339772698647) (lf 31339772698647)) (node (lf 8117540287063797563540) (lf 1062963872409681958) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 16175177937)) (node (node (lf 14832345237) (lf 131953475846196) (lf 14832345237) (lf 14832345237)) (node (lf 4362575901) (lf 1130538759554515012) (lf 4362575901) (lf 4362575901)) (node (lf 2056415) (lf 9076861061328427384936) (lf 2056415) (lf 2056415)) (lf 16980517057)) (node (node (lf 101166882275492) (lf 137998104625160) (lf 101166882275492) (lf 101166882275492)) (node (lf 1026937276964839556) (lf 114359275798536) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 1990891) (lf 3424565)))) (node (node (node (node (lf 1089541) (lf 3211591) (lf 1089541) (lf 1089541)) (node (lf 59926672416781) (lf 138003205521416) (lf 59926672416781) (lf 59926672416781)) (node (lf 48933166948361) (lf 1044943972181000200) (lf 48933166948361) (lf 48933166948361)) (lf 16443547845)) (node (node (lf 918820095354028164) (lf 3441021) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 12953460909) (lf 1107970730014720014) (lf 12953460909) (lf 12953460909)) (node (lf 132505178579145) (lf 9076861015148939018260) (lf 132505178579145) (lf 132505178579145)) (lf 132507057823949)) (node (node (lf 3691241495) (lf 105564659515436) (lf 3691241495) (lf 3691241495)) (node (lf 135801968320663) (lf 1130538757541249062) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804116164807) (lf 936856486981173304) (lf 135804116164807) (lf 135804116164807)) (lf 64329148440629)) (node (node (lf 123158188507292) (lf 116561118134336) (lf 123158188507292) (lf 123158188507292)) (node (lf 4362592303) (lf 138004548681836) (lf 4362592303) (lf 4362592303)) (lf 16980386013) (lf 3383707))) (node (node (node (lf 1105927) (lf 3277145) (lf 1105927) (lf 1105927)) (node (lf 130303739076749) (lf 738675560435449868) (lf 130303739076749) (lf 130303739076749)) (node (lf 1044953874296258756) (lf 6789068428839538032652) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 16577798375)) (node (node (lf 95667109314694) (lf 109961632350236) (lf 95667109314694) (lf 95667109314694)) (node (lf 64325255864357) (lf 1130533258775068692) (lf 64325255864357) (lf 64325255864357)) (node (lf 16309182611) (lf 7969876227838769135638) (lf 16309182611) (lf 16309182611)) (lf 7584210991)) (node (node (lf 7896026205551422750854) (lf 6715425586424339398702) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 105565532897460) (lf 1130534360165761072) (lf 105565532897460) (lf 105565532897460)) (node (lf 6510288983) (lf 1044949475913433156) (lf 6510288983) (lf 6510288983)) (lf 9298262528114529304756)) (node (node (lf 125906229502117) (lf 8855392030659290234956) (lf 125906229502117) (lf 125906229502117)) (node (lf 1441187618913452080) (lf 1071986464089030764) (lf 1441187618913452080) (lf 1441187618913452080)) (lf 15101321431) (lf 3440925))) (node (node (node (lf 13356032135) (lf 3260771) (lf 13356032135) (lf 13356032135)) (node (lf 131403519221927) (lf 1062934733606715404) (lf 131403519221927) (lf 131403519221927)) (node (lf 12249124504285601153036) (lf 8707836057283482812428) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 1621357445551784008)) (node (node (lf 10134659219) (lf 7822203200455068467230) (lf 10134659219) (lf 10134659219)) (node (lf 134702591025317) (lf 1062934734277804054) (lf 134702591025317) (lf 134702591025317)) (node (lf 134704738771155) (lf 1071971071530221604) (lf 134704738771155) (lf 134704738771155)) (lf 1657386792662171696)) (node (node (lf 253979) (lf 117659421818926) (lf 253979) (lf 253979)) (node (lf 1564827) (lf 891820488761327684) (lf 1564827) (lf 1564827)) (node (lf 761939) (lf 8781623065464292442182) (lf 761939) (lf 761939)) (lf 1007723)) (node (node (lf 127005875364007) (lf 1966192) (lf 127005875364007) (lf 127005875364007)) (node (lf 11953940565911115702276) (lf 114358738862088) (lf 11953940565911115702276) (lf 11953940565911115702276)) (lf 15101272273) (lf 3211559))) (node (node (node (lf 1946263563) (lf 3457393) (lf 1946263563) (lf 1946263563)) (node (lf 35737416622125) (lf 828747553117241358) (lf 35737416622125) (lf 35737416622125)) (node (lf 130306960629901) (lf 8781623034677966864398) (lf 130306960629901) (lf 130306960629901)) (lf 9224444023324234301610)) (node (node (lf 117110136283283) (lf 116558836432926) (lf 117110136283283) (lf 117110136283283)) (node (lf 93696104730989123407855638) (lf 1130534359360454692) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9003002018649834291348) (lf 9076770953051996094502) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 16175145137)) (node (node (lf 1302559) (lf 105565330604086) (lf 1302559) (lf 1302559)) (node (lf 8389107765) (lf 1130522267014070342) (lf 8389107765) (lf 8389107765)) (lf 1728667) (lf 16913400000)) (node (node (lf 127555698294950) (lf 137998641561608) (lf 127555698294950) (lf 127555698294950)) (node (lf 127008023060679) (lf 1062939679260966920) (lf 127008023060679) (lf 127008023060679)) (lf 7852597349) (lf 3473723)))) (node (node (node (node (lf 4630585349) (lf 3391821) (lf 4630585349) (lf 4630585349)) (node (lf 90673421238059478307651620) (lf 138004547862536) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 119310502125765) (lf 130855843250184) (lf 119310502125765) (lf 119310502125765)) (lf 1892455)) (node (node (lf 918828892453707908) (lf 3383707) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1466419) (lf 1130494775867523092) (lf 1466419) (lf 1466419)) (node (lf 131955422757064) (lf 9076536757075279380502) (lf 131955422757064) (lf 131955422757064)) (lf 132507057627309)) (node (node (lf 100615985488019) (lf 7822338316140471222316) (lf 100615985488019) (lf 100615985488019)) (node (lf 9076626847213796245654) (lf 1130511270421233712) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122609976533143) (lf 972891881070067768) (lf 122609976533143) (lf 122609976533143)) (lf 13724904574675183108148)) (node (node (lf 1351717) (lf 131954281152576) (lf 1351717) (lf 1351717)) (node (lf 4228243487) (lf 138005219770486) (lf 4228243487) (lf 4228243487)) (lf 14832803997) (lf 3408145))) (node (node (node (lf 4764803079) (lf 3473755) (lf 4764803079) (lf 4764803079)) (node (lf 8707709976289488486540) (lf 1130500272888872972) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 630859) (lf 936838891842076684) (lf 630859) (lf 630859)) (lf 16040911047)) (node (node (lf 1006739465) (lf 116558702215196) (lf 1006739465) (lf 1006739465)) (node (lf 93091568025198314593337380) (lf 1130494776001740822) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 46734814781461) (lf 936839992964333604) (lf 46734814781461) (lf 46734814781461)) (lf 132507192058031)) (node (node (lf 3825393673) (lf 7822239238048180518958) (lf 3825393673) (lf 3825393673)) (node (lf 516139) (lf 1130511270958104632) (lf 516139) (lf 516139)) (node (lf 6510288969) (lf 1107999870696734788) (lf 6510288969) (lf 6510288969)) (lf 13798700558169410289718)) (node (node (lf 1324087980348203014) (lf 138552156323916) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 12953559217) (lf 1108015258624950299) (lf 12953559217) (lf 12953559217)) (lf 1585320401457348696) (lf 3359007))) (node (node (node (lf 73733) (lf 3211625) (lf 73733) (lf 73733)) (node (lf 131403384971407) (lf 1098963530625744908) (lf 131403384971407) (lf 131403384971407)) (node (lf 114912724082829) (lf 936838891976294414) (lf 114912724082829) (lf 114912724082829)) (lf 16175145189)) (node (node (lf 14161207443) (lf 98966650126366) (lf 14161207443) (lf 14161207443)) (node (lf 6936804533563976614036) (lf 1130537656955863062) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 121510599237781) (lf 9076770951952484466724) (lf 121510599237781) (lf 121510599237781)) (lf 132507192107217)) (node (node (lf 1302683) (lf 1425454) (lf 1302683) (lf 1302683)) (node (lf 2056371) (lf 972885282054144068) (lf 2056371) (lf 2056371)) (node (lf 104576584825608356753915930) (lf 1071975472529522776) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 2072701)) (node (node (lf 15637733541) (lf 85221681618958) (lf 15637733541) (lf 15637733541)) (node (lf 125908377215173) (lf 828743699054886920) (lf 125908377215173) (lf 125908377215173)) (lf 942181) (lf 3391789))) (node (node (node (lf 3020136461) (lf 3277173) (lf 3020136461) (lf 3020136461)) (node (lf 7583703087) (lf 891797947900542990) (lf 7583703087) (lf 7583703087)) (node (lf 8707854109071898132620) (lf 936831195797438484) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 68727060930637)) (node (node (lf 117110136283269) (lf 1294366) (lf 117110136283269) (lf 117110136283269)) (node (lf 101717107957911) (lf 1130504672680280102) (lf 101717107957911) (lf 101717107957911)) (node (lf 65426915254295) (lf 936856486444302384) (lf 65426915254295) (lf 65426915254295)) (lf 1990771)) (node (node (lf 10551960982613777399822) (lf 112162400469046) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 95509714830349899516968988) (lf 1071965573368102982) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 6510321749) (lf 138554573062336)) (node (node (lf 3020251147) (lf 137999849668616) (lf 3020251147) (lf 3020251147)) (node (lf 117661167575174) (lf 828759092217905160) (lf 117661167575174) (lf 117661167575174)) (lf 7315693637) (lf 3375425))))) (node (node (node (node (node (lf 1106053) (lf 3522881) (lf 1106053) (lf 1106053)) (node (lf 11745452171) (lf 107762541953032) (lf 11745452171) (lf 11745452171)) (node (lf 48933166964805) (lf 891820483057057800) (lf 48933166964805) (lf 48933166964805)) (lf 15906709733)) (node (node (lf 112710479093899) (lf 3309943) (lf 112710479093899) (lf 112710479093899)) (node (lf 11216124835161333678124) (lf 1130522263255973902) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 7449862215) (lf 7969786154746709934100) (lf 7449862215) (lf 7449862215)) (lf 110016382146554406048989228)) (node (node (lf 7822230220957683957892) (lf 8855247897879028072492) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 135802102669479) (lf 138002669289510) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311441748119) (lf 1062963873080770608) (lf 119311441748119) (lf 119311441748119)) (lf 16443662515)) (node (node (lf 8191210140077751713934) (lf 138550679928886) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12685058205) (lf 118761215164443) (lf 12685058205) (lf 12685058205)) (lf 8389369941) (lf 3293443))) (node (node (node (lf 4630814725) (lf 3408207) (lf 4630814725) (lf 4630814725)) (node (lf 95119232770189) (lf 135250333057032) (lf 95119232770189) (lf 95119232770189)) (node (lf 119311039013061) (lf 1108004263508508680) (lf 119311039013061) (lf 119311039013061)) (lf 7986864231)) (node (node (lf 253967) (lf 95667980976156) (lf 253967) (lf 253967)) (node (lf 16308936883) (lf 1130511268542185492) (lf 16308936883) (lf 16308936883)) (node (lf 5839167571) (lf 936845489583030294) (lf 5839167571) (lf 5839167571)) (lf 9298240007368016167116)) (node (node (lf 118209782210711) (lf 116559775957036) (lf 118209782210711) (lf 118209782210711)) (node (lf 3825655861) (lf 972874286937866288) (lf 3825655861) (lf 3825655861)) (node (lf 9076770979996205891734) (lf 1107999869891428408) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 139104664461493)) (node (node (lf 12148121765) (lf 8855392028460266979400) (lf 12148121765) (lf 12148121765)) (node (lf 12819292319) (lf 1130537661385048152) (lf 12819292319) (lf 12819292319)) (lf 1826911) (lf 3391763))) (node (node (node (lf 4764917767) (lf 3440993) (lf 4764917767) (lf 4764917767)) (node (lf 26941189316623) (lf 891797947766325260) (lf 26941189316623) (lf 26941189316623)) (node (lf 15772246155) (lf 936856484028383244) (lf 15772246155) (lf 15772246155)) (lf 9076870068535266164902)) (node (node (lf 149534520999944) (lf 138548935098396) (lf 149534520999944) (lf 149534520999944)) (node (lf 99517816152213) (lf 882790749182656534) (lf 99517816152213) (lf 99517816152213)) (node (lf 51132995510293) (lf 936856485638996004) (lf 51132995510293) (lf 51132995510293)) (lf 131957436235950)) (node (node (lf 5973155861) (lf 7822284274044454305838) (lf 5973155861) (lf 5973155861)) (node (lf 1564861) (lf 1130531062167699512) (lf 1564861) (lf 1564861)) (node (lf 123709622493385) (lf 1044949476047650886) (lf 123709622493385) (lf 123709622493385)) (lf 135805928128694)) (node (node (lf 12282355879) (lf 1736788) (lf 12282355879) (lf 12282355879)) (node (lf 1581233) (lf 1108016360619688046) (lf 1581233) (lf 1581233)) (lf 15101321433) (lf 3178789))) (node (node (node (lf 11476770955) (lf 3506539) (lf 11476770955) (lf 11476770955)) (node (lf 7010555477762724118670) (lf 1130484879860072462) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 130306155323589) (lf 936849887092736014) (lf 130306155323589) (lf 130306155323589)) (lf 109412288176133265261412394)) (node (node (lf 5704425491) (lf 7822284265248361283614) (lf 5704425491) (lf 5704425491)) (node (lf 9002857885867424645268) (lf 882795697320525860) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 121510330671253) (lf 936857585284857894) (lf 121510330671253) (lf 121510330671253)) (lf 132507191877809)) (node (node (lf 10478164998020038606868) (lf 112162266251316) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1548349) (lf 1071964473856475204) (lf 1548349) (lf 1548349)) (node (lf 1810587) (lf 1108015264664830060) (lf 1810587) (lf 1810587)) (lf 16980484317)) (node (node (lf 15637815461) (lf 138003205521435) (lf 15637815461) (lf 15637815461)) (node (lf 954875284611965060) (lf 792716001010696200) (lf 954875284611965060) (lf 954875284611965060)) (lf 1990885) (lf 3178801)))) (node (node (node (node (lf 1204359) (lf 3293509) (lf 1204359) (lf 1204359)) (node (lf 24741897609229) (lf 13959913480) (lf 24741897609229) (lf 24741897609229)) (node (lf 48933166964745) (lf 1062957271447273480) (lf 48933166964745) (lf 48933166964745)) (lf 16443613413)) (node (node (lf 112711552835717) (lf 3219847) (lf 112711552835717) (lf 112711552835717)) (node (lf 12953460911) (lf 1071941932995690510) (lf 12953460911) (lf 12953460911)) (node (lf 1504262754990112782) (lf 936857584076898324) (lf 1504262754990112782) (lf 1504262754990112782)) (lf 139104127639757)) (node (node (lf 3691175955) (lf 100067101294636) (lf 3691175955) (lf 3691175955)) (node (lf 135801968418967) (lf 1130534359494672422) (lf 135801968418967) (lf 135801968418967)) (node (lf 135804250415303) (lf 8707836077074692112432) (lf 135804250415303) (lf 135804250415303)) (lf 9224480056519836713138)) (node (node (lf 15101075613) (lf 109964048269376) (lf 15101075613) (lf 15101075613)) (node (lf 16980091037) (lf 127557308735592) (lf 16980091037) (lf 16980091037)) (lf 8389369885) (lf 3482023))) (node (node (node (lf 11074183301) (lf 3424597) (lf 11074183301) (lf 11074183301)) (node (lf 103915728511117) (lf 1130484879725854732) (lf 103915728511117) (lf 103915728511117)) (node (lf 8560262142083443769540) (lf 7969633027961332547596) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 7986798631)) (node (node (lf 96217938911367) (lf 105563585773596) (lf 96217938911367) (lf 96217938911367)) (node (lf 1089971177462849682) (lf 1130522263658627092) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 14295916691) (lf 7969822184643240591382) (lf 14295916691) (lf 14295916691)) (lf 1957999)) (node (node (lf 963870386419851410) (lf 138550008840236) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 12416639157) (lf 1062946279485440048) (lf 12416639157) (lf 12416639157)) (node (lf 53332287348821) (lf 7969885260326791331908) (lf 53332287348821) (lf 53332287348821)) (lf 1135041812513980596)) (node (node (lf 15369412773) (lf 131954818023496) (lf 15369412773) (lf 15369412773)) (node (lf 1441187619047702584) (lf 1130534363923857512) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 778327) (lf 3490073))) (node (node (node (lf 13355835527) (lf 3539297) (lf 13355835527) (lf 13355835527)) (node (lf 91277957943850287122169870) (lf 1130522263121756172) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12249124504285601153092) (lf 1062963870664851468) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 13282160193960349040712)) (node (node (lf 1204243) (lf 9297933719155262193694) (lf 1204243) (lf 1204243)) (node (lf 103916265447573) (lf 138002669158422) (lf 103916265447573) (lf 103916265447573)) (node (lf 102762974708232082422267924) (lf 972891879727890468) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 62129856946225)) (node (node (lf 1261056277933621256) (lf 9298077843139431333934) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 2056381) (lf 1130534360702631992) (lf 2056381) (lf 2056381)) (node (lf 123159866687688) (lf 1107999870830952518) (lf 123159866687688) (lf 123159866687688)) (lf 2056315)) (node (node (lf 15503646887) (lf 131956428636256) (lf 15503646887) (lf 15503646887)) (node (lf 11953868503918762827780) (lf 675616911396012040) (lf 11953868503918762827780) (lf 11953868503918762827780)) (lf 15101305041) (lf 3309861))) (node (node (node (lf 13624500363) (lf 3244399) (lf 13624500363) (lf 13624500363)) (node (lf 8781505959783715618958) (lf 1130494775464869902) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 130306960629957) (lf 1062963870799069198) (lf 130306960629957) (lf 130306960629957)) (lf 16040943819)) (node (node (lf 46732801187861) (lf 112160789856286) (lf 46732801187861) (lf 46732801187861)) (node (lf 65424767508519) (lf 138002669273124) (lf 65424767508519) (lf 65424767508519)) (node (lf 9003002018649834406036) (lf 1071971071664439334) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 16175177905)) (node (node (lf 12684861581) (lf 138550545711156) (lf 12684861581) (lf 12684861581)) (node (lf 8389140541) (lf 114362498113606) (lf 8389140541) (lf 8389140541)) (node (lf 1826971) (lf 9076870070726705397868) (lf 1826971) (lf 1826971)) (lf 16980385985)) (node (node (lf 1044936280432230564) (lf 85221680726024) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 1630279) (lf 972859988789870600) (lf 1630279) (lf 1630279)) (lf 133056612319460) (lf 3408183)))) (node (node (node (node (lf 872488965) (lf 3293511) (lf 872488965) (lf 872488965)) (node (lf 33538124849165) (lf 127553751547912) (lf 33538124849165) (lf 33538124849165)) (node (lf 57729259970569) (lf 118761215164424) (lf 57729259970569) (lf 57729259970569)) (lf 16443547813)) (node (node (lf 918828891447050372) (lf 3473789) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 16174686381) (lf 1130538755930636302) (lf 16174686381) (lf 16174686381)) (node (lf 132506252353741) (lf 7305649325995941199894) (lf 132506252353741) (lf 132506252353741)) (lf 132507057823917)) (node (node (lf 5838725143) (lf 105564659515436) (lf 5838725143) (lf 5838725143)) (node (lf 7010591510958326464662) (lf 828759098861748272) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 118211661586583) (lf 936857586492817464) (lf 118211661586583) (lf 118211661586583)) (lf 68727329169461)) (node (node (lf 123158188507292) (lf 116561118134336) (lf 123158188507292) (lf 123158188507292)) (node (lf 4362592287) (lf 130855843618926) (lf 4362592287) (lf 4362592287)) (lf 15101304989) (lf 3358987))) (node (node (node (lf 1006706695) (lf 3359067) (lf 1006706695) (lf 1006706695)) (node (lf 6936768500368374268044) (lf 1130493675819008012) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1044953874766045382) (lf 7969660049559096819724) (lf 1044953874766045382) (lf 1044953874766045382)) (lf 15638257863)) (node (node (lf 95668115988618) (lf 7822338307344378200092) (lf 95668115988618) (lf 95668115988618)) (node (lf 64325255864341) (lf 1130534358286712852) (lf 64325255864341) (lf 64325255864341)) (node (lf 1089988771796639890) (lf 936857584211116054) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 7449960495)) (node (node (lf 1543675913) (lf 8855247898978539700270) (lf 1543675913) (lf 1543675913)) (node (lf 516157) (lf 1130537658700693552) (lf 516157) (lf 516157)) (node (lf 5973401673) (lf 1062963874422947908) (lf 5973401673) (lf 5973401673)) (lf 1135041811574325428)) (node (node (lf 125906229436549) (lf 116561923440716) (lf 125906229436549) (lf 125906229436549)) (node (lf 12953575601) (lf 1130534364192292972) (lf 12953575601) (lf 12953575601)) (lf 15101321375) (lf 3473693))) (node (node (node (lf 891803995751956615) (lf 3309923) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 131403519221903) (lf 1130533258238197772) (lf 131403519221903) (lf 131403519221903)) (node (lf 12249124504285601103884) (lf 9076861010750892507148) (lf 12249124504285601103884) (lf 12249124504285601103884)) (lf 132506789404873)) (node (node (lf 12013707411) (lf 95668115193886) (lf 12013707411) (lf 12013707411)) (node (lf 134702591025301) (lf 1130533258909286422) (lf 134702591025301) (lf 134702591025301)) (node (lf 134704470319301) (lf 1098992669294493732) (lf 134704470319301) (lf 134704470319301)) (lf 1657386792527921200)) (node (node (lf 221203) (lf 131953073193006) (lf 221203) (lf 221203)) (node (lf 2056383) (lf 1130512371275055172) (lf 2056383) (lf 2056383)) (node (lf 761931) (lf 9076861042636729712710) (lf 761931) (lf 761931)) (lf 2072827)) (node (node (lf 1035927981531652230) (lf 138554572243056) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 117111747322053) (lf 972855590743293960) (lf 117111747322053) (lf 117111747322053)) (lf 1843417) (lf 3260711))) (node (node (node (lf 3020005387) (lf 3482023) (lf 3020005387) (lf 3020005387)) (node (lf 3288719405) (lf 1130504671069667342) (lf 3288719405) (lf 3288719405)) (node (lf 8707854109071898132676) (lf 9076861011850404134926) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1941613)) (node (node (lf 99516339626117) (lf 131951999451166) (lf 99516339626117) (lf 99516339626117)) (node (lf 93696104703966975552176150) (lf 1130537657895387172) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1761367) (lf 9076861025044543668262) (lf 1761367) (lf 1761367)) (lf 132506789224625)) (node (node (lf 10551816850382935736334) (lf 105565330604086) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4094009373) (lf 1130531063107223622) (lf 4094009373) (lf 4094009373)) (lf 2056395) (lf 16913268928)) (node (node (lf 127555698294948) (lf 137998775795720) (lf 127555698294948) (lf 127555698294948)) (node (lf 118210990497927) (lf 891803990382395400) (lf 118210990497927) (lf 118210990497927)) (lf 7047258181) (lf 3506491)))) (node (node (node (node (lf 2483134469) (lf 3457357) (lf 2483134469) (lf 2483134469)) (node (lf 90673421184014633310388236) (lf 130852286480392) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 128106595147973) (lf 134154378182664) (lf 128106595147973) (lf 128106595147973)) (lf 7449944167)) (node (node (lf 1171471) (lf 7379472334386467536924) (lf 1171471) (lf 1171471)) (node (lf 3691421747) (lf 792718756500865044) (lf 3691421747) (lf 3691421747)) (node (lf 131956429430988) (lf 7305658333195195957270) (lf 131956429430988) (lf 131956429430988)) (lf 139104127590605)) (node (node (lf 118208171532435) (lf 112161729380396) (lf 118208171532435) (lf 118208171532435)) (node (lf 9076653869361651826838) (lf 891809493645049904) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804116066455) (lf 1044949475108126776) (lf 135804116066455) (lf 135804116066455)) (lf 139104664576213)) (node (node (lf 1315079681447600132) (lf 138551351017536) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 12953575607) (lf 1130531064315183192) (lf 12953575607) (lf 12953575607)) (lf 16980353229) (lf 3457297))) (node (node (node (lf 1543626759) (lf 3539291) (lf 1543626759) (lf 1543626759)) (node (lf 8707709974640019669132) (lf 828747552983023628) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7181279307) (lf 7969732107153134878732) (lf 7181279307) (lf 7181279307)) (lf 16040911015)) (node (node (lf 3288457229) (lf 9298113862040845713436) (lf 3288457229) (lf 3288457229)) (node (lf 93091568025198314593337364) (lf 792718756635082774) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 64327403610181) (lf 936845490522554404) (lf 64327403610181) (lf 64327403610181)) (lf 131957436268774)) (node (node (lf 5972877321) (lf 7896026214343152943150) (lf 5972877321) (lf 5972877321)) (node (lf 516123) (lf 1130512370469748792) (lf 516123) (lf 516123)) (node (lf 12691792317210438565960) (lf 8560262135479863541828) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 135805995245751)) (node (node (lf 1324114369164197927) (lf 117661971955796) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 1581245) (lf 1108015261108060268) (lf 1581245) (lf 1581245)) (lf 1585320401457348696) (lf 3408159))) (node (node (node (lf 598025) (lf 3228009) (lf 598025) (lf 598025)) (node (lf 105015105872015) (lf 1130537656284774412) (lf 105015105872015) (lf 105015105872015)) (node (lf 130305886871749) (lf 936839991487938574) (lf 130305886871749) (lf 130305886871749)) (lf 15638241481)) (node (node (lf 14161436819) (lf 98966650126366) (lf 14161436819) (lf 14161436819)) (node (lf 9002857885867424759972) (lf 1130538756467507222) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 134704738771141) (lf 9076861023945032040484) (lf 134704738771141) (lf 134704738771141)) (lf 16175194345)) (node (node (lf 1269907) (lf 138550143057966) (lf 1269907) (lf 1269907)) (node (lf 1400987) (lf 1130522266879852612) (lf 1400987) (lf 1400987)) (node (lf 1827037) (lf 1098997070293794904) (lf 1827037) (lf 1827037)) (lf 14020088513050675216444)) (node (node (lf 12416589991) (lf 137998641618964) (lf 12416589991) (lf 12416589991)) (node (lf 125907571875973) (lf 114359141564424) (lf 125907571875973) (lf 125907571875973)) (lf 942187) (lf 3457325))) (node (node (node (lf 5167620109) (lf 3342709) (lf 5167620109) (lf 5167620109)) (node (lf 4362477613) (lf 1130512367651176462) (lf 4362477613) (lf 4362477613)) (node (lf 8707854107422429315212) (lf 7969669061156398088212) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 68727060930605)) (node (node (lf 810733704834072708) (lf 138549069316126) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 135802102669491) (lf 1130511269750145062) (lf 135802102669491) (lf 135802102669491)) (node (lf 65426780905495) (lf 936857585955946544) (lf 65426780905495) (lf 65426780905495)) (lf 7986913395)) (node (node (lf 10671546511) (lf 116560447045686) (lf 10671546511) (lf 10671546511)) (node (lf 12953559221) (lf 1130534361642156102) (lf 12953559221) (lf 12953559221)) (lf 6510321741) (lf 3187075)) (node (node (lf 7181017131) (lf 96767425511432) (lf 7181017131) (lf 7181017131)) (node (lf 126457260597382) (lf 114361020841992) (lf 126457260597382) (lf 126457260597382)) (lf 7315693605) (lf 3408193))))) (node (node (node (node (node (lf 1138821) (lf 3547567) (lf 1138821) (lf 1138821)) (node (lf 15772016811) (lf 138001863180296) (lf 15772016811) (lf 15772016811)) (node (lf 57729259987013) (lf 114362363183112) (lf 57729259987013) (lf 57729259987013)) (lf 16443580645)) (node (node (lf 112711552835723) (lf 3342711) (lf 112711552835723) (lf 112711552835723)) (node (lf 11879702701) (lf 1044920335231418382) (lf 11879702701) (lf 11879702701)) (node (lf 7449665551) (lf 936849887495389204) (lf 7449665551) (lf 7449665551)) (lf 139104396091627)) (node (node (lf 954862087519248516) (lf 98967589650476) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 135802102669463) (lf 1130522264866586662) (lf 135802102669463) (lf 135802102669463)) (node (lf 122610110881991) (lf 1071971072335527984) (lf 122610110881991) (lf 122610110881991)) (lf 16577880275)) (node (node (lf 12953313437) (lf 1490998) (lf 12953313437) (lf 12953313437)) (node (lf 16980091061) (lf 118761215713368) (lf 16980091061) (lf 16980091061)) (lf 6241820701) (lf 3350935))) (node (node (node (lf 10000375941) (lf 3457359) (lf 10000375941) (lf 10000375941)) (node (lf 130303739125925) (lf 138005219033096) (lf 130303739125925) (lf 130303739125925)) (node (lf 128107132035269) (lf 1099008059235991560) (lf 128107132035269) (lf 128107132035269)) (lf 7449927751)) (node (node (lf 385039) (lf 95667980976156) (lf 385039) (lf 385039)) (node (lf 12282388627) (lf 1130512368053829652) (lf 12282388627) (lf 12282388627)) (node (lf 7718232147) (lf 7969786155846221561878) (lf 7718232147) (lf 7718232147)) (lf 9298240007368016167084)) (node (node (lf 118209782145159) (lf 117659287601196) (lf 118209782145159) (lf 118209782145159)) (node (lf 4362543159) (lf 1130522265537675312) (lf 4362543159) (lf 4362543159)) (node (lf 9076798002144061472918) (lf 9076770962947600744504) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 139104664330421)) (node (node (lf 11611185285) (lf 116561655005256) (lf 11611185285) (lf 11611185285)) (node (lf 12819226783) (lf 1130538760896692312) (lf 12819226783) (lf 12819226783)) (lf 6510338135) (lf 3522835))) (node (node (node (lf 4765048839) (lf 3473761) (lf 4765048839) (lf 4765048839)) (node (lf 61026184060967) (lf 1130512367516958732) (lf 61026184060967) (lf 61026184060967)) (node (lf 128656552321162) (lf 936857583540027404) (lf 128656552321162) (lf 128656552321162)) (lf 1908841)) (node (node (lf 149536802717708) (lf 1277980) (lf 149536802717708) (lf 149536802717708)) (node (lf 134702322573477) (lf 1130511268676403222) (lf 134702322573477) (lf 134702322573477)) (node (lf 64327135043605) (lf 936857585150640164) (lf 64327135043605) (lf 64327135043605)) (lf 131407344877742)) (node (node (lf 5973155849) (lf 105564793733166) (lf 5973155849) (lf 5973155849)) (node (lf 1548467) (lf 1062950677531951160) (lf 1548467) (lf 1548467)) (node (lf 1008925627905638600) (lf 1062963874557165638) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 1112522164304265398)) (node (node (lf 11745419399) (lf 138552693194836) (lf 11745419399) (lf 11745419399)) (node (lf 1613893) (lf 1130538762373087342) (lf 1613893) (lf 1613893)) (lf 15101321433) (lf 3195173))) (node (node (node (lf 13624254603) (lf 3195245) (lf 13624254603) (lf 13624254603)) (node (lf 8781505959783715651750) (lf 698140415144149006) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 114912724033677) (lf 936856484162600974) (lf 114912724033677) (lf 114912724033677)) (lf 16040960235)) (node (node (lf 3557007381) (lf 105563719991326) (lf 3557007381) (lf 3557007381)) (node (lf 1499191) (lf 891802896575283236) (lf 1499191) (lf 1499191)) (node (lf 134704470204565) (lf 7969885243834116915238) (lf 134704470204565) (lf 134704470204565)) (lf 16175177961)) (node (node (lf 10478164998020038606860) (lf 112162266251316) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4362575925) (lf 1130534361507938372) (lf 4362575925) (lf 4362575925)) (node (lf 1827027) (lf 1108016364176457838) (lf 1827027) (lf 1827027)) (lf 9335178535360133824700)) (node (node (lf 15637880997) (lf 138005084799003) (lf 15637880997) (lf 15637880997)) (node (lf 1026932878649892996) (lf 828744798566531080) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 1925351) (lf 3244337)))) (node (node (node (node (lf 1204363) (lf 3342661) (lf 1204363) (lf 1204363)) (node (lf 26941055082509) (lf 16846028808) (lf 26941055082509) (lf 26941055082509)) (node (lf 57729259986953) (lf 114362497417224) (lf 57729259986953) (lf 57729259986953)) (lf 15906676933)) (node (node (lf 112711552966797) (lf 3391869) (lf 112711552966797) (lf 112711552966797)) (node (lf 16174686383) (lf 1130534357884059662) (lf 16174686383) (lf 16174686383)) (node (lf 1504262754990080014) (lf 972891878654148628) (lf 1504262754990080014) (lf 1504262754990080014)) (lf 139104127639725)) (node (node (lf 5838659603) (lf 7822284272944942678060) (lf 5838659603) (lf 5838659603)) (node (lf 105015642742935) (lf 1130537658029604902) (lf 105015642742935) (lf 105015642742935)) (node (lf 119311441649815) (lf 9076770958549554233392) (lf 119311441649815) (lf 119311441649815)) (lf 2007157)) (node (node (lf 12886196380) (lf 109964048269376) (lf 12886196380) (lf 12886196380)) (node (lf 1564735) (lf 138004280246376) (lf 1564735) (lf 1564735)) (lf 15101305045) (lf 3514795))) (node (node (node (lf 13221666949) (lf 3359063) (lf 13221666949) (lf 13221666949)) (node (lf 103915460010125) (lf 698140415009931276) (lf 103915460010125) (lf 103915460010125)) (node (lf 972891882211819716) (lf 5534689831825006821388) (lf 972891882211819716) (lf 972891882211819716)) (lf 6912794663)) (node (node (lf 783713206178758790) (lf 109961632350236) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1482805) (lf 1130531059751780372) (lf 1482805) (lf 1482805)) (node (lf 16309215443) (lf 9076626829067826954262) (lf 16309215443) (lf 16309215443)) (lf 62129856929839)) (node (node (lf 963870385950048390) (lf 1409068) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12953526455) (lf 1130533260654116912) (lf 12953526455) (lf 12953526455)) (node (lf 48934106603593) (lf 8560181070686570725444) (lf 48934106603593) (lf 48934106603593)) (lf 1135041812513849524)) (node (node (lf 15369281669) (lf 1638472) (lf 15369281669) (lf 15369281669)) (node (lf 1441187619047702576) (lf 1130537662458789992) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 6376054815) (lf 3522841))) (node (node (node (lf 11208417415) (lf 3162467) (lf 11208417415) (lf 11208417415)) (node (lf 97318524510351) (lf 1044920335097200652) (lf 97318524510351) (lf 97318524510351)) (node (lf 12249052438445024641036) (lf 1098992667683880972) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 1621353597059760200)) (node (node (lf 1543675923) (lf 94568603549726) (lf 1543675923) (lf 1543675923)) (node (lf 134702859493557) (lf 1130522263792844822) (lf 134702859493557) (lf 134702859493557)) (node (lf 102762974726248130400518164) (lf 1044949473765949476) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 62129856913457)) (node (node (lf 1269787) (lf 116559910174766) (lf 1269787) (lf 1269787)) (node (lf 1564851) (lf 1130537659237564472) (lf 1564851) (lf 1564851)) (node (lf 123159866671304) (lf 8560262136579375169606) (lf 123159866671304) (lf 123159866671304)) (lf 1024123)) (node (node (lf 15503515783) (lf 1835104) (lf 15503515783) (lf 15503515783)) (node (lf 11953940561512800755716) (lf 114358604627976) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 1843421) (lf 3326245))) (node (node (node (lf 7453250302387237781643) (lf 3285391) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8781505959233624260750) (lf 792718756098211854) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 121509793800333) (lf 1071971070053826574) (lf 121509793800333) (lf 121509793800333)) (lf 16040943787)) (node (node (lf 99516339626131) (lf 9298077834343338311710) (lf 99516339626131) (lf 99516339626131)) (node (lf 65424767508503) (lf 1062939682415673380) (lf 65424767508503) (lf 65424767508503)) (node (lf 9002984002601856041108) (lf 1098992669428711462) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 132507057660081)) (node (node (lf 14832345229) (lf 1474612) (lf 14832345229) (lf 14832345229)) (node (lf 4094074925) (lf 138002669551686) (lf 4094074925) (lf 4094074925)) (node (lf 1728715) (lf 9076897092324469669996) (lf 1728715) (lf 1728715)) (lf 16175079617)) (node (node (lf 127555161342116) (lf 137998238859272) (lf 127555161342116) (lf 127555161342116)) (node (lf 5839069255) (lf 1062931982679457800) (lf 5839069255) (lf 5839069255)) (lf 1876069) (lf 3424567)))) (node (node (node (node (lf 1409359877) (lf 3342663) (lf 1409359877) (lf 1409359877)) (node (lf 59926403915789) (lf 138004279394312) (lf 59926403915789) (lf 59926403915789)) (node (lf 57730333745161) (lf 127557308317704) (lf 57730333745161) (lf 57730333745161)) (lf 15369543845)) (node (node (lf 918828892453707914) (lf 3506557) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 132504104607917) (lf 1130485979774369812) (lf 132504104607917) (lf 132504104607917)) (node (lf 132506252353737) (lf 936838892513165334) (lf 132506252353737) (lf 132506252353737)) (lf 139104396091597)) (node (node (lf 5838921751) (lf 7896107278036934131756) (lf 5838921751) (lf 5838921751)) (node (lf 9076653869361651925158) (lf 1130504673351368752) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804116164759) (lf 7969885253729721565240) (lf 135804116164759) (lf 135804116164759)) (lf 13724936101522781798484)) (node (node (lf 15033958558) (lf 123158187999296) (lf 15033958558) (lf 15033958558)) (node (lf 4228309039) (lf 138004682899566) (lf 4228309039) (lf 4228309039)) (lf 14832804045) (lf 3391755))) (node (node (node (lf 1543577607) (lf 3391835) (lf 1543577607) (lf 1543577607)) (node (lf 8707709976289488486564) (lf 1130494775330652172) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1044953874766045380) (lf 6493929530858903093260) (lf 1044953874766045380) (lf 1044953874766045380)) (lf 15638257831)) (node (node (lf 95668115988614) (lf 112160655638556) (lf 95668115988614) (lf 95668115988614)) (node (lf 64324987297813) (lf 1130537656821645332) (lf 64324987297813) (lf 64324987297813)) (node (lf 1744981) (lf 972891878788366358) (lf 1744981) (lf 1744981)) (lf 13503521126143666995246)) (node (node (lf 3825393685) (lf 98967723868206) (lf 3825393685) (lf 3825393685)) (node (lf 499755) (lf 1130538758212337712) (lf 499755) (lf 499755)) (node (lf 6510288981) (lf 1071971073677705284) (lf 6510288981) (lf 6510288981)) (lf 2023543)) (node (node (lf 1026919682631049348) (lf 9298113888429124780108) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1581247) (lf 1099008061853302892) (lf 1581247) (lf 1581247)) (lf 14967038111) (lf 3490077))) (node (node (node (lf 73735) (lf 3342691) (lf 73735) (lf 73735)) (node (lf 96218744414351) (lf 1071941932861472780) (lf 96218744414351) (lf 96218744414351)) (node (lf 114912724082885) (lf 936830095883141134) (lf 114912724082885) (lf 114912724082885)) (lf 16175145191)) (node (node (lf 14161191059) (lf 9297942726354516951070) (lf 14161191059) (lf 14161191059)) (node (lf 103915996881045) (lf 1071941933532561430) (lf 103915996881045) (lf 103915996881045)) (node (lf 117112149942421) (lf 1107999868549251108) (lf 117112149942421) (lf 117112149942421)) (lf 132507192107241)) (node (node (lf 221195) (lf 131953073193006) (lf 221195) (lf 221195)) (node (lf 1466539) (lf 114362363895876) (lf 1466539) (lf 1466539)) (node (lf 778323) (lf 1044953874765250648) (lf 778323) (lf 778323)) (lf 2056435)) (node (node (lf 11879637157) (lf 2064508) (lf 11879637157) (lf 11879637157)) (node (lf 125907840344261) (lf 675621309442588680) (lf 125907840344261) (lf 125907840344261)) (lf 1843409) (lf 3309863))) (node (node (node (lf 5167489035) (lf 3424627) (lf 5167489035) (lf 5167489035)) (node (lf 62125695688749) (lf 882790748645785614) (lf 62125695688749) (lf 62125695688749)) (node (lf 8117504253868195217548) (lf 6493929535256949604372) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 68726792478797)) (node (node (lf 117108525670533) (lf 131951999451166) (lf 117108525670533) (lf 117108525670533)) (node (lf 93696104730989123407757334) (lf 792724804284579878) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 65426915254343) (lf 936849889374437424) (lf 65426915254343) (lf 65426915254343)) (lf 16174948529)) (node (node (lf 10551960965571011592206) (lf 109963377180726) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 8389107757) (lf 1062958374113345606) (lf 8389107757) (lf 8389107757)) (lf 1663131) (lf 138554573062336)) (node (node (lf 1400875) (lf 90170355646472) (lf 1400875) (lf 1400875)) (node (lf 127008023044231) (lf 114360349671432) (lf 127008023044231) (lf 127008023044231)) (lf 7047258149) (lf 3277117)))) (node (node (node (node (lf 4630618117) (lf 3490125) (lf 4630618117) (lf 4630618117)) (node (lf 90673421238059478307651596) (lf 138004682096648) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 119311039013063) (lf 135253889826824) (lf 119311039013063) (lf 119311039013063)) (lf 7986815079)) (node (node (lf 3154239499) (lf 94568469331996) (lf 3154239499) (lf 3154239499)) (node (lf 7717969971) (lf 1130500273425743892) (lf 7717969971) (lf 7717969971)) (node (lf 131956429430984) (lf 936839992024809494) (lf 131956429430984) (lf 131956429430984)) (lf 139104127590573)) (node (node (lf 118209782145171) (lf 8855392013067104190508) (lf 118209782145171) (lf 118209782145171)) (node (lf 9076653868811560468630) (lf 1130512369932877872) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076798002144061571270) (lf 1062963873617641528) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 139104664576181)) (node (node (lf 1315106069726666756) (lf 1572928) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 12953575599) (lf 1062968269717995608) (lf 12953575599) (lf 12953575599)) (lf 14832738461) (lf 3490065))) (node (node (node (lf 2617368583) (lf 3318163) (lf 2617368583) (lf 2617368583)) (node (lf 8707709976289488437388) (lf 1130504670935449612) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5167996939) (lf 936845488911941644) (lf 5167996939) (lf 5167996939)) (lf 16577781959)) (node (node (lf 3288457225) (lf 116558702215196) (lf 3288457225) (lf 3288457225)) (node (lf 101716973740197) (lf 1130500273559961622) (lf 101716973740197) (lf 101716973740197)) (node (lf 48933972254741) (lf 7969786163542802956324) (lf 48933972254741) (lf 48933972254741)) (lf 1080995317913796782)) (node (node (lf 5973155863) (lf 100067235512366) (lf 5973155863) (lf 5973155863)) (node (lf 1007679) (lf 114361558589496) (lf 1007679) (lf 1007679)) (node (lf 123709622509781) (lf 9076770969544670511172) (lf 123709622509781) (lf 123709622509781)) (lf 135805189939383)) (node (node (lf 1324114368627269638) (lf 131955623329876) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 12953526449) (lf 1108015258960576620) (lf 12953526449) (lf 12953526449)) (lf 193520556818524) (lf 3440927))) (node (node (node (lf 1138699) (lf 3260777) (lf 1138699) (lf 1138699)) (node (lf 131404458746023) (lf 1107970729880502284) (lf 131404458746023) (lf 131404458746023)) (node (lf 112713566560397) (lf 936845489046159374) (lf 112713566560397) (lf 112713566560397)) (lf 16175145161)) (node (node (lf 7748434236364146507923) (lf 100066161770526) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002857885867424759956) (lf 792723704772952100) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 119311307415701) (lf 936845490656772134) (lf 119311307415701) (lf 119311307415701)) (lf 132507192074449)) (node (node (lf 1269899) (lf 100067638165556) (lf 1269899) (lf 1269899)) (node (lf 2056363) (lf 1130531062973005892) (lf 2056363) (lf 2056363)) (node (lf 1810643) (lf 1108004269548552280) (lf 1810643) (lf 1810643)) (lf 14020088513050138345532)) (node (node (lf 15637815463) (lf 96767426125872) (lf 15637815463) (lf 15637815463)) (node (lf 125908377247941) (lf 972858889278226440) (lf 125908377247941) (lf 125908377247941)) (lf 1594336947366314084) (lf 3359023))) (node (node (node (lf 5167751181) (lf 3162487) (lf 5167751181) (lf 5167751181)) (node (lf 62126769446957) (lf 114359612325902) (lf 62126769446957) (lf 62126769446957)) (node (lf 8707854109071898083468) (lf 936838892378947604) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 62129722466349)) (node (node (lf 954848892909928580) (lf 7822203208151649861676) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 105015777091735) (lf 891803996086911014) (lf 105015777091735) (lf 105015777091735)) (node (lf 103367511432038939215151126) (lf 7969885249331675054128) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 111830139851395719213236274)) (node (node (lf 12819095703) (lf 117659958689846) (lf 12819095703) (lf 12819095703)) (node (lf 12953559213) (lf 1130537660177088582) (lf 12953559213) (lf 12953559213)) (lf 8389402717) (lf 3195139)) (node (node (lf 11745468587) (lf 138000520839176) (lf 11745468587) (lf 11745468587)) (node (lf 1035945575462789254) (lf 972874282441244680) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 7852564549) (lf 3440961))))))
set_option maxRecDepth 524288 in
private def p28697 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3c0e31584f707e13c061e287789d873b0c3ec4eff82d2001400684df01fd3bf62ea8548845b08b411183629df717542a64ef9828631fa77bc16903313bd604f80029de733542638c7e9de301447764eef882a006c755885b027605044468c9718fe202c0b483d1096e113a776c13b192d3bae3fc88169dd3001400684e105aa040a773c83f0fad3b962f8864e9dc718e43a58ee18bd61b1a285c50b0a0a15e276fc247037d3b763538edb8bd61caa76cc5ff097a0f4276bc17d02593b560a38ccc8a4f32f405f8e7918b5149629285670a4d3b4e0298dde9da312a42914ecf8e02184c2f64ecd897e0f42765c01b079e112409a80bf018231fc62d8ec718753b260138ec782d239fa762c2f11d653b0e3fc88630c953b06201841b0c9e17d46624ebf8032005461d4ebd8c5613f41f8431d804e003c0328e7706c50c6e18d834f06393aee17681c11cce194275cc5e91d6f143c1ff4eb5801200140944eb38c46010c0e04eb1809a0ff2172c1ab01f60b86172834705c104c628683f8825b04c4006812c8e6b034c07e472f8e6a17943974eaf8922164423f4ead8e9e162403f8e4b0d02087c44a87dd90ea1f72755c6210c9d3aa63e880a7037d3a9e30b81b69d4b0c4c18381ec89af135c2bc4ea380c60242750c7010e593a7e38086130e593a7608d80d905c60cca74dc30105fa0d8a74cc3a5074e075274bc3a306293a56069812a9d270b2407e4e91803a085c0cf4e8f81a6040a746c0f905bd3a2e03180ae9d13018c04a47498eaa1dd23a2c7450bd21d22743c64103a911461cf84509d0b02cc100806304791fbe44487ee9d07179425983eb0b3603c42764e81846e08fc10080929cff018c0494e7d82be05640494e7b89561c3243cc88d10f139e603180b09cef0b0407e4e7584020042739c2ed038139c602383f08f971f2c43dc86f10f539be15083629cdb00bc07f4e6b8c7a17b23f3c8810fcd39a632681bf1ccf1b0c42c4e2d801a38b2732c1ff04c9398e5a782b1156d20b6444882c90e31d3c43847078bda1d5c38385789cc310a433041a39b7e068a3c4c789108616f272fc88b1021397631886609cb71d5c38185789cb30ac42fb80210341395e2fa84110c9d39560ff8069015d113e06980fe813710ec2be844e812f025c003809a9ca7165c1ea84769ca3054c1cc811302f1393e0a9839b015205ea710c3931c413936391871d0bd9392e1bb86810ebd39261b6857f0b4e391e2df83af08ab2124425880288a307fc144826a820f11442aa84548203040400481069c8b00bc1f24e43801e00342db80b08f03000c3c0877e9c8319b42234e3f80a238fa3d5c8890f5538a62e9850f1c5138fe28e863f080138f630483e29c771b3c30e86509c7317dc0cf4e378dca02da271c50d07fd135626a84e30af138d60348257015d38ce39d85db0c9d38c60be8e2f825638b600780b09c57065c2ca818e9c53107c2a64df3800237ca713c2a906c5389615083169c3b05f470e80ae9c4700bc0814e2186da0eba70fc02f09ce040a70ec00f0255386e44588589aeb35d445b807f113d3866069812e9c2f0f142eb81969c2b0eec1b14e1380620042708c4a90af117362e684630931383e307846d07d53836705864e951b2a3c54685789c171f1c42d4e098c2e00c41f34e07907e2032702c17d0252380e00780ae8f8f22343e34e0182fa02d26ffc7010e8d37f62108dfb8c6a0ff26fcc50f083e0ffa6fbc0d506c537d60698de5805a0b6408147cf82fa37923c3c7870f9d01be0af806e9be717d43278df19b720f426f7c06b016137b631d8deb8c86099a6ecc1a700211eee6ec87ba9bd312246f3c78d0f811e4e3c987ba9bcb02c46f1c00f0251378633386bc9bbf190c1fe4ddd81b204a26edc0d30251376644d88409baf03dc07880109bab07fc1354dd38b2e13aa6e8cdc30b7d373e32184009b9b190c0ea4dcb895213c2411c89b104521a644088689b931c043954dc78b2211da6e2c88d101520be44d882e904f1e7c421478d8f1a209a3edc8910fb51e4e3c988410b7d370e44788429b83197c21b478b8f1620c26dfc80d107e1f326dec59d08f936ee1bf8da09b73202c446885a9b6f056c0af80b09b6b1fac44488929b6707fc1334db18c6619826d7c1ff0d4206a411b4dad8bc21d0a6d5c5e90bd61af26d4c5e10bc61af26d3c7b7112d369603886751b41368e31c874290e71e344394d8f86ea363a6d0c1ff0475367e3e8888b1011367622185789b371d541c586a30ecd213e3a7884e8f631ff43cfc8910f611e3e40180c70f1e1e7a6ccc1a5070608d26cbc2bd1b2b1ff43f4c8910fd1116e22d85789b27129427f4d9180a20ff26c7c58d0cfa1d7a6c6c1ff07060d8a6c5c1510b1a05926c4c88f0ff9213e2c6875c900b184c1f446c58f8a1b0e44587d0816f1b0c2f386c4816b02d400580b68f231e4440247e38f221f8a3bec77d109e177a3f0c8750fc1361e1cf87728fbf226c3ef4d85895213b26c1c1ab03e121c6369875f10e2223e448888e9b031fec6bfc89b0f751f0e42587c29afb0e0c11b4d7b8676087a6bcc39306d6054413983af00f6200c0b387b78f1e1eda6bbc15100f6059c063879b8f6222443cd4d7580f601f448e43b38b5216fa1d8c3b3066a0ec22e1c44108e917062e185510b8135ce1938391076135c6339835d0af1) (q (ReplayFast.packedGroup 6 0x3bfe36e86609317177c36e86e71315220666383bd081233142068ccd1ebe333c7878c7f1ec6220465e81351dfe325a433c88d10cd3d8e1de8cc7081a3dac6664f5f998e0ef47ba8f631ebe22060f48cce90db22044364f79842617ec22586849ebf2fc465e8f5f199e0ef42048cc51e1e3dde63f8135192d3dd66638f75077a3d8e7b18ccc9eeb2fc47b58cc69ee713742a54f0f8c123c3a7b8cda919a53dbe102826490fb1f6438d87f910f93db60be812a9ed70ef42018409198a3d2c66184df1ed3050463f4f63881a2fc2787c4df1e1d3d2e2ea854e9e6f325c776ccc309a304ec5f843bd999e0ef42688eed009a316c5f880bf1e953bb65f880511dd93c4631a8f369dab112471744d1999e0ef45f88ed509a23d2c77fc0491d9702fc62d498b99a6198c66844d197e2325c09e8ccd1e2204d463f8f6300aa331c65d862f1daa00cc002800d03d23d5465e8cd70c66030461d84d102d23bfc07e80ff198a0cb41988ecb03323c740df853f0a8a045c13c898a9ecf1c043a04f6383c23b527a7c4f91e9d3b566618bf1198e3b5466180331dda013c0248cbb18b618bc788814118fe02ec7548c3b11163c144048f189ec3181433386d70d513c667958f189e9f18bc7848f4785d63c721dec3bd17e13c367868dda9e8b1cec7a287d889e713842a744ef89de157c2794f25808e3d82784cee707e1390e2f186c08c5715bc2b4851e889f0d2413243bd999e113c7928cc3077a30ec0608f4a877b113c7928cc3077a18ac64b85cb199a050c63f80271c863d1c66a4e438bf217fc6688e43198918ae315844e9dd711c41f544e38056138a227ccc71dd633340a3844e9dd73bac227ccc3089e3d2a775c3bd0276050464b8c7f01a63cac7828c3b01763c2462d8cbb02fa3bac095851119ad3cae26f84e11e9e3312268c5ef15da2bac268444f818230ec05f8c5b089e33340a38143027a330c63f8c97004e05a40be87350662063a227c0c1187602fc62d83bd0bde2bb4575844f1986078465d8f2b19ae13462688cc50bfe33543808f6318fe04d464b817d1ecb1444183812c9ec70b542708730889f04ec0a08c9718fe05f4013816901a6113c095853f03210b0616682c106c53d867818ee71ce53bae01c82ed1eaa3c7464b87d91dd6149a7afc0c1187602fc7ae8c5a8d0b198c3424f4985aa0402717c16901250ef61de8cc71c5e30ec0608f489c5f0ef46638e2f18b602fc7a4ccbd1e92172c7af4f49992e04ec7a44eb782d2063a2e5c6351d6d136e2e584db0a9d3ade2118eb69c5f3d747174f1f82fa02c2784c0c103be32f2717cc97077a331c315c635027a3c7c666452782fa18ac01d8e2e877b016c1de8cd70076149c65d8f55192e18ac7848c3b0176316c0be8e2f102a20fc3eb8f1d037e0b9c1208e049c5f0fc427a8e2e9eab0bc475e8f1d1dcf3b9c40a4f09877a335c7958cbd0c5600ec7848c5b1d52222c4048f551ebf33340a38f489eab3d547a44f098c563c22795c62b007602fc0608c5b18763c267af8815107e1f5c78e81bf05ce0bc41208e05192d149e1de8cd703be00ec5768aeb197a02fc0608c5b1876018c7af8813111a202c78480130036005c6628c7f1d8e0044237845f01ae15e40c185269e133c247aa8f2a9ebf3af464b8f5d82fa39e2721c60500561074271c47107cd0ef61de8cc709c6390a7adc46f08be15e2271cf4909c63b5279bc6091e6d3cb628985789c8732f405f8c5b077a331c2718ccd1e0e04f464b851d060e3b5a2e3ce430af10ef61de85c7197a07a46618ed5077a32ec2e38cbd03d2330c09d8141192e31fc2888f2d1d2a3d6661d817d0176316a796cf1100723d5c78e82e705d63cb27abc7d3111a202c7aac13b0282325c63f80d3004e05a478c80fe8b8f32ec01c8271017e03040f58c5b1876171c6668f550c5e00e47a08241037e1f643fc881707e213e43e78c969eab18bc17383071e3a325c3ec84f90ff2205c1f845c7818230ec05f8c5b00c618bc01c863315da2bac78884d1198a171c7658ef3837e09040594ecb818230ec3e987d9111a1fe44058817079e0f441f8844909ea3b1c6ff8ef28b8f00e417383071e3a325c3e9888d10163b2c09a802718fd1346304842900560f9c1f4846f08be13442bc85090b8e1532271c6330846138a776ceed19853b1e01380bf1d8e316a1dec1e103be330c65e80bf0182316c61d83bd1da93d4e0b4802701253d460e28744877b18cc7a9870915da2bac2ea8f5103aa095c12e8363077a05b40cc4f538e863d4603181c501653d3e2ff8cd49e9b11742bc431180763c0a185c30b06220d8a7a5c1e919793d260f48cc29e8f05a416a87349e8b1fe44434f43911a21442ef487f911621fa7a0c06301653cfe013816900ca088c0484f3d827a333279dc0391ce718b47394f398cce1aa279bc41d0cc13cd600d83d09e67199c3604f3189ea3cbe173812e9db73b6c3524f2d8282325c63f85111c313cae0f08cc29e53081c1b14f2780363b62792cf211da93c8e31682f103813c8631a8f1f88460ff2787c02f1e1d3c7631781c08f2f1e5c0304f1b9dfa3c6625b84df07a2331278bc4f50e893c5628887449e23004c00d80171e213c4e31886dd0d813c4663f8cc509be1824787c42907d13c360be8c5a9e1709140df4f0983c23334783c14719853c160b48027089d) (ReplayFast.packedGroup 6 0xec1f88815107e2184440814319aa31fc7558e570bde33140178f748a4f00bc1de8aed15d6193c77285ef0be6334466a84e707d6383c7a644d781ca33341dc8cbd17e20ef423784d70a4e335c30f854b01a61ce402881dd1c3232ec173803903821f643fc88631c3d1ce61de852719ae03946668647198e10d427b89a88a972fc40728ef91999149e26b846f077232f45f88aed15d60c1c2728c7f01a63864096800b000a01240bf8c5b187605a473b822d012113960728ccd02862fc226bcc9709a30394666813d17e111be0728f0719990b3e0b483c50331088e27284d681cb0ee465e8bf1077a088c07284f50a1a143c66b8c97006e04ec66182510b8e3bba128c2f11ddd03961dc8cbd17e2094407280391ddd03961288223077232f45f883bd059e325c2378cd70c3e134463f801701c9140e12581be81cb01447188c5b077a335c30f84d118fe077465d8efb077a106c7608cc510b621642fa888d1116202c3bf87d107a206fc0728ef489a301441de8e1905ce0c0c65d81c10fb21fe4431864f1d823cac2a5446f84460b3c64b805104a20ee465e863f1eca0c1c6ff8e19025e0f041998e9d0baa0e140cc42cf84460ef41678cbb0c4611bc66b8ec50fb21fe4431864f1d8217cc2fa8cd51ee63312237c2cf19762fc4111813518fe0ef477d841b198a17d400d83bd1e36203441f87d71d660b9c3a242cf9e1a09461de8cc30446191c79b82510c8607c2128c22300a2094466b8bf107fe050420d8c7f198a3a5400d817d0a06221462d4251877232f45f882cf007200dc01a8cbb192e316c1288eca859f088c31f8bf1077a050409d8c7f192e01447bd80d31d2a106c097817d198a0b9c1898c5b0bea006c65d8c3b0c463d5c0e0422397e2331c01d84d1077a188423784f507e2205441f88610fae0ee465e8aed15d6149c4408cd50782077465d81c1037e0b9c1208333059e0b0c2ea819702fa05fc62d8363049630ec1118cd30dc60a62293cc9717e2331c01d84d1077a188423784f507e2205441f88610fae0ee465e8f0d19760704173813518fe0efc19982d519aa17cc32686c90baa1de2237ccc717e200ec2378cd71dfa325c7968cbb0e722fc40968527102a20fc43088871eb1149e5f8803b077a18842938c5b1876221c42c888b1d51221e1de88811d5633542fa8cc509ba00ac7194739877a18841738f1d0fb21fe443188871d56176c39c4f2d998e1344786c3b903ba32f2293c0490a4d3bf62378cd7198e13445f8803b077232f47aa8eef83ba32ea237ccc709a211bc183874488df11bc64b4eeb8c723cca442cf05187513466618bf100760ef4310864703e23bac27a83f1102a20fc430888509a2325c288804f19ae05047558c7f0bb63cac39d8f0505ce30ec7864eeb877a191c0f88cc317e23cdc027814118fe3a540be8c5b1876009c78284df1e563bbc6624c3b817630ea765c04f06263a1a719c3bd0c423aac77285ef1dd633422e3c62303821f643fc8863110e38ca1dccecb17e20ee477e84f51e5a331c1de82710c8e07bc029813d192e0c0c0a18c7f0b8e376a796c3bd082e188401d83f1102a20fc0a3813d028621846618c9718fe034c4408cd505aa030461d80271e3305a407e4e1f9cae193c66285f319aa0b5470f4f079e0e2fc277ec3bd17e20ee413886471d9607bc77c813d192e013c1818e189de313e41f84ecb97e23c1c1dc4ec780a20ffa1dcc3b9199920c6418888910713afe3118f0a9b9f019c2bc4d91809a1002667c5f50c3a1b3c32647898f1220aa440c5f31d5511be5f883bd0c8e04d463f8efb0862137c77e43b984e20ef432381f508de325c0f78bf10606013c5768aeb017e030462d8c3b02fa38146ee8e3504ba0d8c0b683b9031d171e0be8eca88df09c41de864703de2fc409a8c7f08de014c32183fd0806106c66285090a1a335c30f8ec100360ef42fa885b111a202c1e7844901823b1c61d450980a6373a281c3bd0c3e100c78c880d107e2184760446f97e204d463f8037021209c41de864703de140c21884df1dfa00bc5768aeb017e030462d8c3b0096018c763801108de117c06b85c68a070ef4663840f0c423bec27a83f1102a20fc43085030a12004c00d8ebf198a137c72283e908e217bc4288cd08a130ef46638621081e13d41f88813111a202c78c854f017e03042d98c5b187614a40258063004e12c400845039df6136c5768aeb0a12140c2bc888100363afc66284df08be3912440c3bd0c42103c77d84f507e2204c446880b1e323d2a428c6d10c990ef65f88ccf110218d41de84031b2221447af82f11e7a335a4c5c5191e59172e02885ca90a3333c77881e9197a262c3028cd10c0e335432d85ef1ebe00e44408f63009a316c12281bb0fa622344288f6b19ae18b437e85df0cc63dc27b5cccf1316182466283bd08263dac666498b999e220431a83bd0806262c666813d1b23364464b498b9ebe00e47be8cd70c5a07043e9888d10a20ef42018ccf110218d43308ef11ec6014464b813518fe3ba47878cd5198a1bf42ff898a9efb0ef42018ccf110218d47bd8c971e7b3dac79e4f7b80a214741ff4f6b999e220431a8f6b07793d7e66788810c6a0ef42018f5f19753dd627383e89de3330c5f888811de23d8a7b5c40302613d8e44083bd080637ec6674f5f80a60ff2440c88117e1))) (q (q (ReplayFast.packedGroup 6 0x2ec63a4f7180a237ea37ac6f51aaa3d346b246f5880630a42068d651ad21bd47984f659ada077c67a862903d234a40f28cdd185236bc62a80151eca359437a80bb18ea3dc44048147028235a4649842b0ba63c3c2508d4108923dd630183ce9ee31b0c0df8f371ee13d3631a8f4c9ee718040d04f7184823dae7008cb89ed311043394f6785420c627b2cc290072077c67a4f6380923afa7afc4bf1de936be6b68c2903d234a409d81471b5e32e46b48c750b96121c6aa4efb98523bec204802b1a813d660b480908b8f01242e34daf80c630a409d81411972324c0be802702d236ba7abc17d19713d560be80491cf13d1e7a38cb89e9f050c6b44f4d88423ac27a5cc29027604d469482d119253bee614840308123bea7a3c1351925192632483ce803b0074107819e9e7b008c15881a09e6f010c17581c09e63174424f4f2f905a1fd2796c5e107f93cae1c18da09e3b1f1c42d864c9e3700943018ecd05623c36407878703413c26023862f1dbd3c1e42c8e5f1d8213d41f84eff83c234a277ec4671ac93bee6b28d410c12218a77cc6311dfd3bd6301819f1b7e0f42779c35104753bc63118e0c9ddf0f046944eed85d608fa773c00f02053b762eb849e9d8f119c25047ed84aa3d0223fc7ed05e511e623c856108fd3b063618ebf1876003c7974ebf8c5e011c3618ef29d771a6c37c4c9b84c218f40ea4c99993213e464d4eb9874a0c62756c4b30e12037a754c3c503293a760228ef09d271b647994e918b7a1e944214e83840e17b273dcdb90bb1325627383ea8ca3194464a46499b72192273bc5b9032d398627481029c57063c71581709c9716e40c84e358c761002719c58f09d538c62c785789c3f05a40804e1d85ce08fa70dc59108e9383e07980de9c0b17cc3274dff8bfe0f426fccf09038137c608b83f09b9b137c1f44daf831e0a4c0484d9b868a0c7a66dc60907cd326e27e8cda9933326427b8c9a9b1f0a8c06f4d77897e331a665c6331ecd194e275856f08ed194627c84fb1995176632985d90ca135c6273880499af110c0374cd595ce2ba42bc4cd386ae0c7a668c7850fad17162e28578999b019c22f8e40998f32f42fa80231be1331601f8ebe9987188c0df4cbd8bea19321ffc63b07fd32ee7738c3a89af1c0426b4c978c1e0f9a44dcda91cb922466d584d69113190c1ff431d82be0c72441c6231d7521de1ba8d768ff3009c3fc44d18c461342428c5f110a10ef631183bc90eb011c7a7486f86ee3ab2432c0091d05215e0248e0490ab012470e47cf80921f3a429c7591ae1149e02785269097102c44048498d9a3de241fc0471ea920f60238f468e9f035474941758e9e392a0b2c6091cc105460a8816482a7054c0ba417b82a605ea3b0c74f0ec1059e0a8816682c305440b0416382a2058a0bcc15302f105de0a9817690770a1c6d7480b8e9e363a3aec74f0eb91d7e3a7875e900f10444054799900e1e623dcc8070f711ebe40387ae8f43201c3d0478390961e0a41cc84b1091207e425881e8f5b212c3d64785907e1e1240ac83f1029207643a881c8f3b21d43ce46ff91121bfa3f5c8890fd51e9644887a48f2b22443ca479791221e5a40dc89110351e9e44d87a681a3226c0684061913601821bdc86f06f520de43788828dff21dc37f466590ca19922efc8570bbd20d642a85de8fef214c2ef455b907a156a3fac8390ab51fce41d855a8f4f20d42ad47a5906e156a1bdc7f706f50d0e3fa83428f471fcc1a140d18f4603423ccc7a701a11e563d280d080c31e5403047838f320182001c78300051e163c2800298ff1d8c3068edc98b7014475c4c3b808e3c72188c40d06212fc63ab8e7a95db17f47484aeb8b62393a4d4c0511bf122360258e3481bf057406f470d8eae1c320b8c15902e119ce3ac8672830b056c0c247678eaa1d9a427c379109d222e31f8f7a910f014c6e648858b3a366a431c46707cd20ce1ab8351062d20c609281c5016920ae254851e90231b2435e44c5855e1cd21dcc411098908fe31183b9038108e611c8349047d1ce62088738901b18fc1fe480b80461ce23fcc16901fa003c04847d98c760ff23e8c6670d4914f6310853d1c363aaa3bfc3c30ee5138e30784e28a4f034c29345c782fa02ba2a5c7f90fb114f63e8881103823cc41f84527862604ba272c44308f5135e31c874089a3091c3678e68898b008c72b8db90e7112ee011885b10b22234445880b10220f3c1e883f1098a12ec2d6843b0ab620c427f43bd9ce60ee6733864e84a32fc41de80e5082a331420b8ccd081e331c20183b9197a134426b84df005e0fa42f0861319aa0fe427a850d0a1e335c64b861f04a21bf439d888310de1f547598eee89af2fc41de80e5082e33342078cc70806135c2878efa89af3ddc5f841318c7e04c2268cbf1077a039420a8cc5082e33342078cc70806134426f802f07d217847768c970a1e3b1a268ccc31ed22fc2237c891105503965f8877f197600e41de877f1976188c2a5846f09ae13d40728ccd077232f45f884e518fe134464b85150a3a146c0288cd70b8e0b9c6ed880d198a149c42f886f10660efc0be8c5b18763c140b484b7033216e429e480d877a17d400d8e5710b62234405817d07a2316c25b88848eff3c3423747398bea3b322a5c4d709ea03946668bf1077a191c66384350c42) (ReplayFast.packedGroup 6 0x30a40a3813b1ad2143c65c420d9ad630a400c8e39041a085410585f7034200cc1298d1104aa066c04e86ad17762efc0dc862303e21e8c36188590c9a1b241df82988f47188c01c8cc303820a741cb824d0fc21e8a6b7c04d0fb135060be813298eb131c6ff474f81a618bc614803904a605f47b68ddb0bff13d41738df88777185c21288628743090471b42cd8c46395a129cd650bae094c6b48c2918ea02fc68880bb18aa0b340b48c29028e3bbc0cc425398ea30a405d8c55059a02fc6888f3f02d2009c6b28daf04a6350400d8bc1177a174c0c8819907420eec1b180d50e9e03fc07e8d6f096e0abc16285ff07a23c3466e4daf9852094c6a084151ad6104c6b48d6500661b7c2018f3084a731d46d78c5504a635a40198c29017e34446b285d30dca3b1a129cdaf18aa094c76a8d6a84a736bc62a82cd04a633d46148c75082e3bf405f8d111aca05a42338097041608a466e80191de238e277ecdaf18aa0b3401785ef0bee17cc66e8d6f05b2139c0db83eb1df7023c0804ed59efe359270ac6e50d8136be7bb8c28859b30a464982cd192630a47a78daf1ad638546888c29002e094c67a8c75006a00cc05d8c551aca0efc2e986e503323b1c6a0849d0bea1054224808f079e0a6440482410d86330a763c4251d8d0b5e30b82d69c83143c2004e159c2a30a26d7cc2918ea07a46d74e2f86c6385e38282ac9c2b02fc63a4dcd80560f926b6c41b1b991fe62e8854884a730a463a82531b5d1fce2fb801c8cdf185c01883ea8c93019c72045cd883e0ff218ec66f0411094e63a803304a618f46148bc1177a02ec62a8d650dca0c7465c804f03ba0754694830f061205041168c9305323cfc70a45478bd6178c39843cd8bee18743678f1d00390b360a08d2880670b3465c8c290066315405d80c11aca31d4688817d1c2d0b36614803318aa0b3466e813b01821fe216bc03107d10b361e68d6b1ada0b5c2fb861d185200cc62a8d65059a3554283864d0d9e3444364813d1ad2174c7804507806e005442d88590f8e397c71c83f1021e01d43c042cd98521fcc1e68d6b0bee0b5c614803318aa00546b6861d083e0b346a085d3093e126436484490c91118e6dc83ce85af118c16b8cb888c70f346b58c291aca103c6aa84171c5d0b5e20183cd1ad630a46b2840f1aaa105c6b484151a822f045de81351926137c2e98e450a8e115c23182cf8a0e14042bc42cd98522f045de80bb18ea01342e983fb0b9a1264283850108ae15e2019c3cd1ad630a40198403081e105c20a8d651aaa35a46a0802b08ce12ec1f285e109be26a47a34033859a30a40198037006a32e47ae8c74859b0f346b582d719ba17dc1678d551ada30a41668d11017e134463a8d6519ea018c02686431e3e0ff4766ccb9083e1fce09e8d68859b35941e68d6b05ae33742fb87f3059e3554614831d19720b3425d8d4108d2324c0a18e2f9c5235a2234c02702d23c1439a84b7055e3c341e8431d985204d409e813b192635a469481690ba60efc0cc42cd8bc230a45e08051135235a40a18147192634a4013816901a60efc07e8011031e0b340bf831c85af30a416b8c9308d231d40a080bf0ff334a40f18d1088d30b5c64982cf1aaa013473c845b985204d47ab42d7859e355416b8c7500520134031801101ae2f045de8d651cf20ed60318e2f030611a422d42d7876a0b5c68843b5817e30a216bcbc1177a08a40b48f3f0ff20b5c1628f4b06c632e41da817f031d331e1258cc28fe70b3c6aa8c290032006c66e8d410c2e359425dc41910c50b3e614803b1ada0f346b5861d17762efc1678013005600a40138d4119ba324c2fa87f30c9a331c25f813509751fce1e68d6b185200ec2fa8d650d921fcc7038143079e35a422485d309391fce1e68d6b1ada1b3c68886c90bea1f5c3e68f3d1c7234a410583c1053207741208cc319e90b3e6b682cf090e31d237ac5f50fe50b3e0318c29059e006c00b8d4119263bf471742cf80c630a41678d411aca119c37a8e2f1ad2050c64946f5884a174c2338498859f018c6b683cd1ad618742fa86f51ad23b546e2885b0c9a3b343678d65192634442e982ce9dab018c37a83cd1ad617d41e784491c5e324c766c3cd1ad617d4614803b1ada18745dd8bbf026a32e425d817d0c9a1b3c6888e171ac91bd61e68d6b0bea35b430e86f5100e0f3c76a8c928deb371442d8e56879b30a437a8d111eca03046b28c5500c60f342158d69027a32e40248f1e879b30a437a8d111aca030462a8f7f1a82006c7b28f4d1aaa3bec1e68029004e337464986031dfe3b341e78d6908923e062e984989dff00a466e800500c620244078ebf0f0e3bfc67a43cd98521bd46888d65018231547bf8d4100363d947a68d551df635b4313803b00c63e0467a8247037e1f4c3eb8dc5102a0fc427a8f8308920f3425b85311ad2174c2a34f83985238bc24c8c930ba63d3a7c0cc291efe350400d8f4d1aaa3bec031804b03b633743018eff0f9a381c1e78449016239fc0c484989dff180c614801b0342067c157820b0ff2324c79e8efe9eff182421388629ae300bc6b848638056218a3f9c3d1079e160c2528453103a1fca76fc6291dbd3df60b48ea29ecb3d9463a4f7b804e02427b9c2b31ee53de630386609ecb30a437a8daf817e344237acc291b5e31547b286f51eef)) (q (ReplayFast.packedGroup 6 0x37143e3814713d227c400f801d07a23b644fb84b7144200b416c81049023186c30e8fc110b62c942ec866710213f060ae815f1b8a1f1c403814713d227c400e89f7005a0042592c147143920263338e6a82cb2c940b2880895ef175c0c84165964a0594594815d02b62af409482e706062bdc7d18fc11eda08fc01c89fc90a7183c4294abd957a2c927e0c41713f92af655e813d13f93ede0ae815b0a1e04aa7b6c5f50bee2c640188ade9e9b187c3274b2596423f14592489d8c1e1094429c46507cd064e2ea83c30325202658a814713f917ee2f386aa82cb2c840b289fd147217ec592815d0ada15cc0ad80bb14de051c09e8f4d162a2af47b68ddb060e147a2fdc165164a27f40a18a9c82cb3f1459040e386960d7411d8fa31f822cb451c85fb16322024018802f153a004c0b28b2116522b7c57687cd042e27f40ac842510a63edc58e803b081e227407180730f093ede4d48fd49f1b1b2c325485393fa05740ad81351f1a04a455e416580622b7c5968a3915da1f14361802f153a27f40ad8b211fae059458e863715ee30ec09a82e71d6a2af20b2c60915be2cb457687c50bfa2a747eb8b1d02ca2cb42bb856d0aca15cc4298b310bda198c3138fb69faf172c7eac135157920264fe802f1fa62a722fdcfc114722cb47d185fb08963f5410b8adf005a27f454e88091fa7050c592480993fa004c7e983cf10121b0c0168a9d13fa05740ad813502822af458a8eb502560764173850f15ee30ec58e4fd3880610542048fd316513f562b28577078e11f47e08a39165a112c1a5835d047624727e9cdfb16393f467e28b9e9f9f3f145c84fcd81762a2a7e5c41f0fb13f260a18b9e9f833f044f48db71f8f02f44f64fc582b2056c7e1c5d303213f060608db7017e28a20b2c6df02c93efe2258415079d3ee653d8fb915fd3ef65b6840d170d2aa65548143170d3eee0af815b1f73098405c486b90d6381c1e74fb78df61df27dacdb704d52ce65628b3906063ad279cc5ab1e713ece0ac815b0bae06527d8c0391dbd3ebe0af815b01713eb61ca83ac9f571b047d4cdb704c93e9e20e81ee9e3b3c7471c4fa5828e292a7d1c15d02be00427d0c11502ed3e7e04081669f3b1a2434985ec9f1315f4040816717763e227cdc7590cda15e27ccc58117e93e5e24983d9086d3e5608e812300213e4e24986970b3a12a42a083d51e9613a42e18e4c9f23149429484a90a9d3e3e254854109d53e360e681ee84db0b641364f8b840a09aa7c4c57d1d8d3e1e38f87250bd93e162f485e10e613e0e21b842f0c6a10027bbc5811e613dae2d48f658b023cc47aec8270b7d3d5e3dd85c09e9f170406387a18f4221327a5c65507e610b27a3c08b02e13cfe2b785690a453ce60bd82218f7616f210ec221066e0872798c37500f6059a786cd33182e10246a24f018db63ce277fc4a50a62132a324c6490af13bf61b482731df909b630a81b684d309b41a882689dfb07e410f4efb838a0c6a778c1f904ea21ba449c4b101bd20b641688928fc709343f1848c993b038464e4eef8b121d7a774c7090ef53b563ef824c9d9b1854308876682eb16240ba4ec78876114a416c82d0995380e0e88e96906b1e1441a4dff8d2a1a2c2f64df986e61c543ae4db5834a0b6a6d7c2a105bd35ae2b4847a9ad3072c18a4d659b121d7a6aac56f08f52fa61b98be90eb934a630983e69a2312b406f4cf58ec608da66ec1a505b932e62548520993b1c3c16f4c9b88761232649c04b002131566f3848c985318fc1fc4bf581ce05425f4cdb505792f8e1ab823697830d4411b4bbd873e09aa269c4d30af11f8e3f18828977720743da4855903e225a3f6c4470af11f860178c9684ab13843974253838a099210ac05107f505ae3ce87c0806f00dc0b58047008a2f8a0b5c03717ea010c5f44037806e00e401d8c9c803b180c00e4033806608540b58c2904a632e409e87e084a7094c3f68d1084a705ac129825500651fb61298049185203047ae8c548fc335a46b286df1e611e8e31781be842b05ac0198253042a344412ac25503d234a41298c2902763daa10ac253042a01243d14215842a1e8e65c816b185204f46b4842b1ac9085661480c117763152106c24105ce13d4099416b841a35540b58cdd0f46344410a81e31a511e8e61487e1018231523bdc0d505591d3e77d81b6841b30a46b5840f02d6083466e445b8096326a099c17d0092380c09943b580923db2106c2531852083468880c118aa359401483b5001a012465c8f4b026a3c6464943b584a6018c0148bc1177a3c7c0588cb908b63d2c6498169076a035c07e420d84a630a40f181d71a5233d409d81411972324c024874e82d7094c0cd820d009607c40f7803304a609540248cb9185204d409e8c931ad20efc77486e30baa0a640cc877b071205ac3b3420d985235ac3d18d55081e188401d82530fda3154060885519ea08343e286c31cbe30ec1f884f5022e3b0465c48559852030468882530066326c13081dd1a5204ec65c883110a91fb60cd82530fda00ca3d1c19b04a600cc02687a318aa1fb603187ed03de098405947e184a601343f08bbb19712efe64d8261024a02e25ddcf5d04a51f8601982531ade30a409e8d65083e35a23d1cc29018200cc1298d6f1852344412a80b51aca05f4766421584a60134019863b0802) (ReplayFast.packedGroup 6 0x17dc78e49db8c4200ec038814f02b6006c66785f510b621646e28e5f079e0fc42248485090239f437a80051cf2276a573c19502b22dec5b6846b08d22efc04b801300522d4c1058ae7199e382c71c4aff951639f2577c0130036006458c8adf08e208cc04c4ad3800a36da545c46b08e22d5a529c6c31cbe37c461d4a198bea0f3a39cc41909891b7e333863b0db61b02283cdd10ebd13162328e0888d311ac73e4195943205640ad8195173e06442e98b90832b2bfc0ca8a8b009236da0cac0bb14a613145b086df15de180c0128195080611a428346df8dbe2864002802916e11b7e0ca8b910dbe2ea42158a19173e079c39c4ab1812627a236fca19032a2e440ae815f0dbe2ddc20f8011173e014457f46df832a191c26283ed1f9e10ca262cb910dbe2e440ca8a19084a2e7c262850782862ac2262c4c515de00c45c88195143210945cf815d02b2051c07e82d1168d13165928ab1005e2e440ca8a19002a2c945588427175217dc20c8b770c4210945cf840302b22cb45db884b10b6141c3e38ad3098a0682596cb25156205740ac84e701fd2c965c88195143210947e446df977e294a1dfc10d0f0106561df819517222cb450c8fd1027a2b4c0248b24877f286436f8b9f077e1ce60a38b46877f0efc5c846df9722056c0ac85d31d51065650c8b710dbe2ea45c8815902b62efc5b085f516962ddc3ec8bb31f46004c014802714322bbc558841516b60f3c39c8449173e025c5c085d309420a5c0ca4b5b97222efc5b0880f1b8a1e1c42d8b5b199e2d1c59683bf877e3eca362c6c5033d2d2e36f8ba917222efc5b085f502b2057c5a58bc519aa11246df8091041608a45778ddf804a3dd44078787033d36fe5c8815902b6009c50c8ab102863f0c5cf4cd5972205640af8093004e286455881431f022e7a5dfc02b177d2f162078a18977f119c73e4b8186ba0d2c0ac815f0126025c01482368dbf2e446fe8b7714322e047bf8b610812006c6db8a8b090e2ecc36f849b08922efc05f8b2c977f2e447bf8b6103ca07a45778b471eea36fc5ad4b8194322dc65298db71f992d6e301815902be067c79e820b1ef62ac25a5ca19165a36dc592c0bf15152c460ae815f00a600420c9c15902b6064a57fc13d15a52bde2f8864c957b2bac6c083ac9493105420b8b5a947316343af4a2f82b2056c0c74a299b723812403c63d100d27a651c8a29017a02fc4f44a299472007455e89e9145229240248af7145d21d6206887495ef05640ad813d1f86292a55eca3902b2056c0608af7141928e600e8a39157a29bc05d89fc957b012455e4ac58786063a52fcdbf079d20461ae83531021293e3b18a20948b1b5c72e4a419b6e2a3251ecb8708262d5a500cfa514790076500801d141928ce70981ee9023099c7d74165802a006c520401d82ca057c0ad88110039038e0ac815b032102e62438dfd141100760b2801d13d20d741a98fb51f5e3f1a00ec16501c6199c36d801d017228044f480bd1f7627b249ac935081a10245ad493596a6104c5b849058032005451948118162204200ec01d02ca293c0608a1484db00b413648078db63cca3f0c6310d7902e6318835d06a63eaa00ec0e306ba05741a5815f003a02e43f088a31c2608d440348a388061f644518417082a103c56b48a39412101c50247f3941a10545ab40b981721f860b28a49141902e600e840302ca038c45180b9082e105420787f31496290452284650fc2297a3f9c7f30c8e2b123f9c5770ada15942b98cd516f617dc3f986cf0c3a1f1c42d864a81730d2c1ae88a3046a0074201816501c60d644f48a1d13ee1b3c10780bd13da02e4504840b080e2844502860f113a119401783e313e2137451082e3056e1bac48248a3803a100c0b280e306ba05741a9815f1c2624d450e8a050d9e101c50480b913da09ac124815f02ba004401689f102b21bac451493582be0574709840302ca038c20a840f16ca2d4c367801101721bac49a40b986ba0d4c0af815b017237ac7584935805a2a8c5b2835d02b20d4c1358a770492228e45181ab01ce24d256bcb5b1f962d4a403c60f100d0076500801c958b377c0f74ac19b6e29a2549caa31f6e04d45624a5f945604d47db8a2e949303045244a019b6e0594408c0bf018228a200ec01d14221cd67e28a0c879b1b6431c8de0803b05940ae815f003a1cd44f48a051c2627dc3f983cd0f8e287442d815f02ba384c4fb85f71d5628244088a0c8e6b1cd45008a4094b718ec35e4a578c763782500c0bb1b6e29da39ac16502ba05640af8e13018228cc2fb80191402216c3e381a1055e04f40a18a2f145600bc39a4a0182be05747098a330bee38ec7558a57148a2924408c4190fb1201e2328f00803b059400e80e2820b00ec1f8401d803a20442fa81051b8a216c2ec8ccf1cae3d3475586c90c36188c4038a01148a2dec5c08aff01760c1422d8a7a940314ac2b6857302be10045008b110a462f1452f8bbf01762a4a500ce3f1bc204f456b48079bc22d2a082c01b0bea057c40383d11db212dc0828a3d017604f45398f1f15810416060815914563d2452d401d902227a4500801d0c3a187c3118a1d144a27e4182845b1f8d007600f85f502ba056432783b910b627c46e287c707a23b6400e84b7144227dc16a802d020920462fa815d02b2204432783b910b6)))) (q (q (q (ReplayFast.packedGroup 6 0xa411981b688db117423685788db7183440442f78c4217d4755801b10b621646e28e5f07a214c408242f585ee0ce417a46b78cc61ada360c5b11bd205da06ac0d51c2d12fe01c8cc2890b00bc64a4469822a045c46f435382ba057c2b241938a1a1d120b2c763029f17443b840e5800a0ff205cc1e305bd026623286a4802f005c506816501ca005c50889e9032a0d740ac835308d6064c05c826504d6053c50a809914122c445208013004e00a450288a313e227dc04b84bf04163bd204cc017029e28540ca816506ba0d4c05c826b0db6039450889e9081611a40158098829f06540b2835d06a602e413586db0cce09940c9801713d211ac0728a110c0a076c7bf8dfd1ec21a944fb8a051412082c01284051dea12f452740b98326059400b8195029e121431b8e9313da02e450e4485829e005c0b289ed01ca28444fe89e9032a28542428a1d0d9e18742438a09162229040138a0513e210446bb4485829e201c0ca414f8326005c0b289ed01ca28444fe819513f2091401f814f14121e8c3eb8815090a285420584871e06287451286db1dd5121600b819501ca28440c9816513da27e401f814f14121ba42438a1d0c623cca0a7c9f913d227f452086df140a2874242814f142912162fa841109a1064e4f48195000a11a20b2c9e9032a29140028469002e2832095c6031bbd039600b8734813328140ca846b02b211a404b8013004e00a410589f113ee00d477a87cd098e381c510860d0ec600943018f7507a2112425b8eda806b0094301819e802f06544078017013200d4072893510223ef2072c195002e02642018fc514c6138c4f4409993d2005c20180351ee2005c201819509c6026451e8acb0276064c59f4099832a203c2344017901e005c53389e8802f005c5b689e9013212144ef88528133214c02689de802f00d40728015002e02640b2890514563c3c0f38a008133065440780e50032006c095809915c904ae0ca880f02b2057c09540e5901e06544f4846901ca27a442986c113be056c36bc04b1cf11b061ae835302b6099c05a89de81cb27a44298195006a181433386d713b61a94353846b046603940ca846b0c621b5c33386c10482292413089de94930654235844900762c0c54587a31b3e3dd24edc19513d2203c0ac815f01261a8c048485396420654429846b13d1214e407815902be2ac2408c42710a5203e4078811163a00d40ca814f16412046002801d004e203c54e8195006a050458a81e114f62cc4408848714dd203e01a89db149207845348141000a0074013880e94d302fc5394a49800a2916242801c93b7276c0ca803514f6001440880bf14d5276e0028035032a06e452489db148a2044002801d004e02fc4078143150529163748a7693b7001400e802b13b629240ca80350c0a29a42178a449493065401a8a4914d229ee36b8a778c623782534c1b9000a20444ef4a49800a00742158a4894c72d5c2048b6c94931ba4235849a93b7001400e8035032a053c790802715511fce352808d0d4d1bd63018f3c829f18d430286e90842198201ac19513d200d420184e3029e103c20a87f314922d4c5338005004e2a4a2b2c029002100d601a814f93d22ca40ad814f000a02fc73c8a86829f06542348b8c813311c473e403593d206540ac815f006a1594009801b0032005c5888a8b029e0264520823301c9159601a89e90aca276c37a8a6913b60fb4588802b004e2d5c551814315ad1bd64f480350aca298c588802b004e00a458c8b650d9e1bd2531c9e9006a15944ed819502ba057c53b8e13148209445ca8b21160617dc5314a779b6e2c6405f8a769483183c25d49db832a2a2c0028e7c8acb00d44f481950aca00140268469148115964ed80350aca29a65348a7b1b6e277a53dc1950dbf0d741a986de94d306541ae835316421b7e7d486de8acb276c2fa89e90aca2c84533802903dd299e23481948acb36dc05f8a6b0aca298e01c84d093b700d44f48b110052276c029835d02b20d4c0ad8db704d6221c0fa832f031d276e5888029004e014c7dd880f13b6290659089df817e29fa4edc19502b211ac7e580970416276c05f8fd293b729a47af8a82901f2a7405f8a628acb15dc2b685650ae6290237ac15b15ca2a8c2fb8b650c3a193442d87c71cb204d459c448582b639e20a7cae51546184411981b705a207ca01ac9e9090a053c01a801300362bfc0ca4035832a05640af8035012611a404889db041608cc40786f501c9276e22489de825708cc0484035832a0014013812b13b6112401a8dc513bf2864545412b8052009c002820b006a1f1c71c80bf158100d601a815d02b6204c05f89df0c420fc427a8db70256298c09a8a6693bf36dc53d403582be056c01d8039006a3ee24edc159012d1e1e07581a0829f2c7401d819502b2057c5778195029e2a3237ac7871c71053e31089df00e2053c0ac802b00523db458c8adf13b6025c1058e390f8a1f3472f8e0707e20f3c21d85ad0de9276e0ca846b164112164f4819513b62c74598803b151a004c2424a8d88d22c82242c62113be01c40ca814f02b200ac0148b1915be2c842358097041638e43e287cd1cbe381c1f8848509021bd24edc1950aee15b42b28573017e2b9c4ed8a8d172a2b4c23449db8c4206540ac86cf13b62a2c73e8097002600ac014820b15ca) (ReplayFast.packedGroup 6 0x3fce38584b105590ae607082b89fe30a1c0e283a31b653fbe259870c9fdb0ccc0f64feb8eae0aac1b14fe9801e00240494fe7801e024a7f2c1a703dd2fa638a858501d62fa27f1c0091cfd3f860d487309fbf0a543bc4fdd84f235ae1b58d6a9b4f03b46d38a449fb70ca47428a4e9fb3069c04682389faf02945314fd58e021d0a7e9c6350bd90aee38782ba9fa31acc2464fcf800a02ca753c3a51d4d3f363808f850e8533460238cd10f453f2e129835713f90c7612d831c9f930a34419c1c510663bec0be82529f8f0c2413242bb83360aea7e2c60b04712e562498b948c330f7c30c40ed86e2161c07681509f830e441d64da586f216343cf888f1b492a2e39a8da7151504661cc81189b4b203c6d2875e9f7b03641564fbb8c0e1cb23b0c58d06f21d844074fb99886300405d8c649f6f0da410d40b981720b8a3c7c78f07613ed631e86bc94bf180c52f4fb386d2087a7d7c00501fd3eae6348c49017630527d4c2df005a0b723f0c7e103e53e96005800501293e8e40482649f430e1c39385990ecd374e1f080fb1ba509be31c826f00213e7e1f984349f1308140428cd69f0318343554f7f8a8212a4701c3d51ba504860908e029ef7183435341b5836a0b827bac1d11c06012413446d784d61b5c1334f6d839207ca7b0c267039217b27afc6110d4d3d260e482689e531d647944f3d895215042cb83d509d1046e090811b00213cce1cc8af69e4f197424f4b218eae2c82790c02700520b8266ec02719b9297e52f81a09c23165c708431d80d20c7278fcbfd18be02ec61f4bf58b3e0e145fa4f1d895213c4276854109c53c3e25885789e170e1407a8cdc9e030da41d74b918e4e2e4277ec7bf0f56052277ac70f01c23bfa777c2db0c2a0b7a775c051025d35a61d28d6895470a84551481f903e114a76dc59d0d2e1d9a10cc1f904313af60158ea29d7716dc0c24eb99b120eba754c59708e93a9e2db812503093a4e31f87429d1b19043a147618f721d82061c07b01853a2e05380c69d0b1ec41d64e5d83fe0a1c11b4e578b0e395a72cc58706d6395e07481509c870d5c163823683630e0c0d88dde9c7301f40b1473586f21cd26c5c3791b1538862038c0e9c170a8418a47b780e21eda6fec433093132761bc858d19391d8644c87609bf3195c2f64df19caa3a2c11d4deb8c661d0a25ac4b50af1030e407879b01851ede3db880e90230e0c0d880f505b506ce0d9881098c331045ff80bb18c137a6201864e9ad304846b44a778d2a29da6efc0890469364e2988d929ba3044c1794dbf811e35da577c59b15dd36de1c88327075905ae05285b102d51f2e3e5871a9b3f0db43ae4d77834a0a5411c4d6d8d3608e263acefd06d21f6c63a4d6b973e1cd266ec1ab05b508f63b1823c99ab1d8c1704cc7872a2bda661c55f0ade11f264ec75f1b4e203a64ac55d1ad5324e3ac820306c52d2e0478b4a98eb1ff41d74be382ba0a8c6c64b6d8b1a0de45f1815095cb02b45b6485582ea21545724bf581ea3d1a565c0a307362b2a5f1cda7109d2f1677e87dd0f692efe2498eba8c9305bc0478648976f1cac16f4bb381de03d400841539b02054a5d4c35704cd2e7e3d883ae972b0f5423c4b91870a3a320bdcd8102f52b962c4868115c90b161c18357058a08d25bdc5e11c852dde1eb843696e30d5c1a482dc96db02ac0084b65854a1c325b0c47d084a11ea5adc2a300212d5e6c682a50bd92d4e2cb83d5151a13a25a5c59f02e12d1e1028010967f071c056826884df08141374b39805610da598c0291d452cb63d883b090df09f44374b29834a07ba592c04b03dd2c8615283628e8f17942f08746963b0d8c58cc2030bd92c56742804d08692c0e01583ea95ff003c097420980d2082257bc0a50b6205ea15fc2bf06c52bbe07c817095cf09e47104ae580fe3b1a255c4ab09d12b7e03f80c695af080c7b44ad38cbe0a3c37c4acb8b5e05ea560c389011e08ea558c11302a521be1b6817510de226419d8aa98f220eba551c3a506c52a7614a81a5120a0b6a08cc1190b5e05e2549c383034a0a5448282e2951b15bc23a4a8b8cf63bba543c1ad03e92a0e2c68f309017202c2c68da71e6129fe1508eb894f706940fa4a7787060a2c0d98a7383fe08da537c6b90d7617b23a7c0270e9d0bde20382f694d7188c57b4a6986ea3e224f8c28b13e114b62d3852c94cf17cc7a64a638b5e3e82527c37117e9292e1c18cdc949300e46634799804a3bd23a9c03f1e151d460aa879881a3055406846658ea6199237fc7510dfd1e560aa87948f07055c3c1406182ae01823cbc1570f2d28561ba8a14901f0de440747a3808e1e8a522c5851bf129062098f26947b008c63a4a2b805e35b2512c0451d791b7e30886de81ab0b2406a44858c261212444c053111128860188ea6943b15f42df4a158b163e7a508ce0909c608d2504c1cb03dd281607b817094030de42c6879f111e054464e884e93fb071474b49f98b0e3cc239ac58b0e6927de4f885ed0eae0a946c649f183921aec6d949ed8b4e16042de49df949a292c2bc416b82f605ac06449db8b5e04540bc49358a661702296c52d1b25094e1d182528ab710ec2c1855a920b0d5c1a388a3834a08da429c26704d6018c649481187062f8c16e480f8b1a059a403c04b1d0d1cd603e81668dd3069414a81f48dbf)) (q (ReplayFast.packedGroup 6 0x281c2fa864b0d9217b43088a1b0d961af450f42eb90ea07941ad8355062a1d5c17588131d26289a409d0b116be18fc4094b5f80721d643ab90a10bda17bc5af90bd1dda1d2c28690be9ddb3bb456e50bf8eae15ac2b887430a4542f609d8ad096bf1d5c85e8bb116be1d2c209850d173942f63ab8417082a2dac5ae850d0e950bae1ad8355062a0bac3ab90bd0e86289a85ec13b0eae1d0c56e42eb85d627ec858c13b15750bae1758639144e204e09d8adc85d700dc43a81e506b60d5418a864521620bac4fa8ad110261d1285dc14702822b3c26f8a9690272b2420785e10c361d5c2b587550ae213d429083f1102620546e288611c0a2b6c39584dd096e2b1c2fa8f34a163186c0f2856b0ae207043eb88150e8a13d429090b1159204ec50550b187e2100c7c6840f15a2426409b82d709be2aba7c6c403142e27d42038137140e27cc26f82d6927f17c47c6493d973a103c509487586b60d5418a856b0ae207cc6f590bb0cae18c431a8529127a289c5a88b1315ba2e0c43a90b5174d24f61aa835b062a24f449f835f06aa099c58f8b0116fa25fe17690b0927f0d7c1aa8267127e2aec177897e927f0bb485e8ad9127e091c55f50bd85da25fe27e897e927b0d7c1aa826706b60c5458b8afb15862cf45a682f109fa24f285dc1f32173182c85bc7590eae17b285ac7550baa1dc2859cafb15862cf441f8b509bd71d5c6f550a795f62d348538edea163091c49f493d848e24f2515c617145542be3aa8772933324a44aa8273133142b624a8748a14b1d6485250ab8c7e14743a550a990ae29d2853cb3d008e2bea852c63b0d8d428e31c86c6a1431d643ab86170bd9333e5da8ccf16c5427e4288e05177142762eb8770a13718843118b00a1332dd45af8409142d425e2fa85f316d14256108819ea127002c2234c3d842230f2848c6131b09423e33d8506a11b17d42038eaaa11718c431e81eea113188c3274e698c4639a27e3c3571f8d3bf61bb867d0a0d39c60898e51064a3bf20d1c6030345146628c8c2890d718bc73848498896007c435884893670acc69c45618ade1584274491f923e1a044d950878b6632e27d7c59709d1068e0d183d29dff00347d747898af6169c3c48efea10b044c1cc82caa10716540b84d858b1e14fc6c2508184fe3c0283fc36d04fe19f46b28f00a0fb1b4c4398846a0f70ea481350798c6a0fe283bc68d1ed141d634e87230ecd31560548c54905b291438a882c9f930cbc7e44e398b1638e20b2c6eb02c93e661b88f989fdf0aac7f7435d86ba005c33a834b047541ce00c82508a7b011c29e4ec180923b02283c57f0a0d41c61c28bb316b60b8a831c36b20c53fae0ae8fea8367181c0d9506f87260e444a1506d85ba35c416d506b86ee1d72834c00f01fd419e1a28318a0cb18fc3a550639d0a059a821c6092085418667d8bfd081233f282fc4dd05bd32160518c84a0bb0e544ed505b8f3e203c038838304760d5c500505992621cd445050459e3e02fc05e8bce9ff3002c002809098c3190c2f649198a762462610cc211a0130b629d89ae97ab318482c8bd5018230b2581c471160530867fc8c68981334f460490451841416605e80bf17a1415e1c38766a0ab09d448a505384f209f448150518b8211541d84095801e002404a504f81ae03fa826c5a10ecd412e3378430a093221c0f94aef870a2bba707c4ad1c1d052e02e814a89b30a9426c5047882a34c2551c15b154521de2c08876a08700ac1f44d4f8e8614a269ed0431a7a10246a75045880e3042821c40f082a34b2626c211041e3132526ca4d0182284a820c65703a940fe303860b05b940f630483e8919b0db41b488cca07736047804d79925e256c6bc88c69c870e0c7215039870e3e1c3b3503785460d6c15284b4a06b0e145ad8bb305bd40ce2d5879302ed383e1518e0e8bf717842fd50318e520b7226cc72117e102be0038005015d134e26c84d2963b0e0c58e48bd8afe16042bd88bca05f350c6ab840f18292c0e3078b02a05b0d3c1a282e2859716ac110817882f70e540bd42bf85960afa815c17d01bd40a629b853b134d409e2dc8198a04b01240258e0a91df15fc2be88eea0470e140ac901d96b60d8a6c4cd8907613fe605f8c149e7317a42f0872a9d730db475c8d9e997f310410b8cbe990b0e6c79c49b78afe15f42bd89b697ff2fec5ff814119093bbe16f8701176f3bbc5db4c81994e2ffc09a8c84937b14cc29b89bc97f733e45fd814319012bfe0058afe9473056c80e818486f30de43cf888f101e28e40388ff8949f162c527500b8e1e402a3dfc3990f7d408630a872ca03f1854399501da0320d8a6efc1a71bbd406618690189f9f001c7e7501b800e0014058501981b2405e38482ac96970e245a54a058b360e240448a049bbb013c6ee4de79bce326a80ac5b71da107ee1b382bc80eb07ec03a821ea0270ea40cb5011805a08d2807c36d0ebd40263de80e12011374625785788e0f18fc38347bf8f7e1fbc6e8500d8d362b026e8c29d064a3742770c5e91dc1402e07082bca0131fa415e4ee7800e3b9a7fac1a71fe9401e1c58362a00b06a411c4ffb8b2e11f47fd847a9bf3196c6fc5003846a199c30886a4a00301ac2234fff801e00340594ffd86460eaa7fdc3d5093d3fe633a82389fef1c143964a8b86f22a2a7fac08d0469) (ReplayFast.packedGroup 6 0x8a60a08ab8841b1d642ba83610ad6158c5b5870716a902e61d0822b017208342fd82eb0dca034c58682290a7a17cc0a38ba48a7b103c0a3853d0176012454245fb8dca139c40942298742191c0f9822b017208343728b0d05d6034c20780310aea15ac2b185710bf6051c29e89df001608a47ac45fba1421d542f885f314ba2ee411484710bf521f60a18a9a9027185c3ab87550e660b64372c14702822ab2106c0b907420834582842505ae137c136c1411535083605c822b2142185c1d082eb0eae1d5410686390a22296c850861b04da204c20784870dca381442c8ec102822992372c141156d09b620780d309be0b5c2128b971732121c2f98a81009214f2106c22b0172103c01d83ed2142186c32381f307421914106826d1792381442c86c3037e090471b8b9a84db185c3ab875514b50836207803b077a220c2f885f30d9220dc05b8bb9050e09b437240b98456185c32381f307420bac3ab875513f6083452d804721420d341ad8a230be624fc16b84b709be27cc05c82b514420a545158a271ce61bf443e4a2b8c72287c776896a927f1094507420d808e428430d8a1308163c945138639143e3bb424385d913de21643618e5f187606fc10683f08457185c1d087590aea0d842b583550ac60d6c11589fb14161c1c18b8a270ddf0bb44c3422b8c8e07cc49f822b15762de2115c93f0742191c0f986ef0c2e1d642ba83610ad6158c383822b15762c2c0198ba10072105c441422b869a0d6c515841b05ae137405c8a2104561b9249fc3a10c8e07cc37782eb127e014456190a10ad6185c2b187590aea0d8438385f10c362bec5598b0d828e2c1a57dc147174d24fe2f883a10c8e07cc37790a10c360bac580803915662e0c49f88590d8607041738f15156b051c5b9493fa142186c2f88ab3170618e449f8b7c95673b0c79d46efa1420f1c36488370dde2c045bc80390be21b2c5be863917060ef4201841705ae1f5426f887582822a9a377d0a10c2e1d642ba83610ad6158c383863b0dde2f1c36580328ddf428431d83c70dde2ed458685f100720ef420b87d51456204e0a08ab48ddf1b2c0a38ba114561b960a08ab287430bac1aa835b14062bec4098b3b07422cf43728317214218ec5a68635168a186c01c88750ddd2b0e287841b07f51bbe850863b169a18d45a2861b16821ce449f8b488743204c59d90a114060fb41d08b4503ca195c3198631162e2d4485387d7102a0c4485a8b428743204c59d90a10c36280c57d803905d6191c20781f307421bbc5a04abb8dda20da377c40f0eb21d5455d8a6b169208ac3778f5e9577103c01c88590d86397c0df83f1048213d471b8b4d090e3b0453a43a18c361b2441b8b490d962d345a08ee510b21b0c1d081be90272bec50182eb10262cf43178409157607cc5a28b5f169a121c53a8ac30092102431780391e0d2d7e2fa8a03081200e45af8e69048238dc5a04b5f94060bdc5a187550d922d042e88777051a02da55dca0310262cf42048afb06be0d540f2860b162e42dc32c863104ce2d34123894a90271d643ab8813168a182c7e9481395f60bac50186e516a218b41ad8355062e191c20a81f3102618ec5a68abb158732f436486cb106e2d2255dc03910eb216436181bf1492090485448138bea18b450180390eb21d5c2f686110c2a06b45a48b4f10261bf442d88591e861b0c33181bf169a2d041208e148dcb1d5c28e85db8c7e1d02175c75706aa0d6c18a887503ca0bac5018afb168a2b0c31186e516a22aec5af8b3b0bb6294c59e863f027a1d2c2868b428bb71d5c65e86c9106e368c2ed8b4894a7188c01c8a5296bf280c0f28b451576188c01c87590aea0d842b585630c2e1c1c59e8b5f14a7294c42c4b5fa14218e45a6856b0ac61d642ba83610c2e1c1c59e8031140607945a28abb0eae1d547c68b4f16be06948104f8d8c4617cc425864d16862d04365889d16912d7e510834d0eaa0d6c136813d168613747774abb882a103c59d8b3d0c7e4282372c2eb14062bec561887503ca2d141a6835b1d8a1b0c42c86e51576100c20b8415081e2d0c59d8b3d1456288482f82d69577299c5a7826d026a2a82409c7570eaa10545339021169d1b9643a81e505d62d1457d8ac31d8a1b0c42c862314060a541158b490dca103c59e8813127e2d32372c5f115f62b0c76286c310b21cdc31190b30c9a204c2edc6cb1699005600a85f11f7d0bae43a81e505d6176c37290bc94b7137439546e590ea0bac2ed86e52162296c41b861f0bb63cec3618859127e2b5252dc5db0d92296c2ec8403082a2aec37b8b5895770b5c09d90ba94b721643618f3b21611b9617588750bb6296c09d8ad90dca2b3252dca5b106e2aec2f88ad582762b5255dc61f0c9621643618abb1e763e345864abba16200e41de4a5b8c3e1b2441b8a5b16162aec58685f11f1a193c42c8e5f144a2d7a7c6c40f16bf204c5804a5b8d9220dc30f80391ce61b0c42c813b15b22b54772840f10262b2241bc7590eaa2d7a409c75914b51f565b98b5d174618ec85045db83ca285c4fd89f51026176c7768a1f0c76282c41f8f8d0816284a2edcec50d8621643ea883700860bb431188830c96100c2ed85f50be61cec5038a2309f60b5c26e8a129ddb1d643aa86c90d96286c5afc22b1ebd204e76286c310b2188c3ac87572142))) (q (q (ReplayFast.packedGroup 6 0xe5c00d829d0182216c76f8cc505e6043452987810f2e209424543bf8f5a1e0c1df8148819b10f440f8664813f425c84440778c4600e425f8b1b0bea083459a864f0bea006c42d8dc514323cd451e8449096e2a7c01682d1020603343c0809f00ee29c47648a3a841b1d5c3aa82ea82af08a400081e30eb215d43ab83610ad6158c3aa861702ae08341ff8707166e299c1758b3487ff08343118b1f09020ffc59a44818eaa17cc425864d164e1b243b885d116450ffe30b87570eaa0b4c39984e709ba2a7c0a18b26841b4284311803903820b9c42c8e5f07fe2ccc31d8639163e2cdc7628311157e2c9c1068a7101762c8c1dd8a3a87ff292453888591cbe185c311803903820b9c25f82410eb215d41b0856b0ac6215c55f8ec5022e2cdc0828707163d0ef602680b282af00e476f8157172e055c11490a100021d5c3aa863901822e6c1de83a114ce0f3c1ff86df204229721ffc7570eaa40845dc43cf8c2e1d643aa82d3034a2ee452e84710d550ef61148623007207046628157214218e41de84bf04822e6c76282e710b2397c43584f5159a04cc54043bda14218ec5b742eb85a640820abc0391dbe08a466290a1097e090431182eb10b203041de863b0c72055c53e8b83148e3b1403185c71591055e85082290c46331401c8edf05d6216406083bd0c72397c0e082e702ae0f3c21289ae879f33145d38a4d150a3b140318f63159d055e43584f50c463a740a1831115ba2ae40ab8a94877b397c30b8a8f14b20eec25d806317462df475f8e9d00922b62175c0391dbe428430b8031045200040f381e30eb215d43ab83610ad6158c3aa83a105d618e43838bb516fa22742328ba30d56212c594902117850bae1d080391dbe42841de863b05d50ef685086450e722ed21d0c6d114d50bae85084bf0482191437080b6845300040f38a1703c62cac11480bf151108a600081e7142e078c595822901823d5452842298002079c50b81e3165608a40608a50845300040f382eb142e0f0c1148ad085d700040f38b8e85d30b4451042cd87861d22136c1691f8508fe3ac835f06aa18ec6b782650d8d08ae1dd889d047508a609e8135173a2abc2e98ef6841b397c43584f51dad055e02480d31a8102e625b8e8e8003055c05c800107420bac3ac8757045208342f685ef0c2218540d48bab175e08ac28e874084572c241aa875506b60c5c5d8862d05da3cec37e854b130a242c33c85de841b055c000822921422c245ba909900be0832114c0b90002055c1d082eb041a18fc31c82290e8a08ac52880bb151205f471683b484572eb45ba822b090e2a22115c0290092018c008811b1c5908a6288814717390836000815716120e841aa835b062e1bbc5d8415785d615ac1aa835b0ae2182c01d90b90cae18cc18b81570eaa1dc43b9818b025907963aa90b50ee2175c5c54157a16a147a05cc0010742285c0f2860b216e27ec4ff835f06aa0d6c3198631062e289c133897f143d017e31780470eae1d042ff874280771d643ab8fd280030e84175835506b6191c0f980b9007627ec50386230bea017c5058157000200fc4f78e3f062e289c176820d2112192c2018eed1ade287a106ca270bea188c3ab875510b621646e286c310fe06f4120813309ea143c39d8a130dfa10441dc8a2307a227cc30a853c82af017c50586230eae055c42c86c31ce6070451382e72155055e02f8a0b00a217d431182cd1426143c0ab8a27077a192c2018eed07fe287a0abc7570bb5017e2fa8623008e101c1de8a2700be0b3465e8e0514263bb4511851109ae287a02fc5f5080e011c1de8a270c462764084874d10b621644308dc50d86397c0df81c107e2090417382e909ea16b47718a1f090e120435a89ef1e8601247a08ebf094e27ac02f801f0f0a0f441e785830ab61fd43a88a3d0dfd00ee05c864703e60e8417581090e9a0834310803b081e08a400d85f505ee423442d885910c237143618e5f1e6a0f3c1f88583094a10ec2d681550fea1e943c5884309fe16ec79d8b07160a174c4e7415582aa055c3c24229881e00ec3108afd04522dac11f822b0bb108fe207803b0c4221643618e5f037e07041f8824105ce13d47718b67090e04cc53c42299e76399c11f420d8172191c0f983a105d608a457e8b550072083479d86c310b208fc20b8b591c522d7211fc623110608ae77286c9106e2d8a106cb550eae2dac106851d0c7e222c2f7874b08063872114c3a105d617d420a822b04da08a46e2885b0c9e422484d8e3f162508a617583a1045609b420a85fb045208fc5878a3d153508fe20a85f50eae00e411f82e702821b94553851120c917ee2fa801b082a0f3c2248f35096e0bac1d0822b04da1d643aa802d01a617ec01c8147047e0b9c08180ff035a0694355861b16f205a400a8a468c371d642ba83610ad6158c77587070a1e2e9a2fdc0d3005a1d642ba83610ad6158c5808b130e0e06b4081426d882a17d41aa835b0e6e187c18b864f10b621646e286c31e762c045878051148228f45838a9b0a1e3862115c4150bea1d5c3aa86150456187c327885b10b237143618f351e7612dc39982d904d908ae30a84150bea1d642ba875706c215ac2b18755045617b4383861b0c9e216c6e28f35045214f625b82d90e6508ae20a85f50eae1d54580908910b6371479a84b70e55) (ReplayFast.packedGroup 6 0x75c58b8b4d16a21b3c2ec88591cbe0c445a18b410776030451f4061881e188400081d903ae01840668b1716762d3c17b80d1035606940868cbd0d920792086c01b10b6371450c8449018202fc51f8e8914e90336030840f0c421d34066801b05ee053c4f381410219053e06882d905ee006c20786210e9a05044ee810da11a216c42c8dc51cbe055450c81050b061294265843b0b5a3cba068c7570eaa4082066c06116d2051c0a0813b16ba2a9456384e11be901de3ab864106261d2a030c40f0c4200040ec81d700c2381442c8e5f020a13d459d8759028204ec5528ac70a4e013c0698e95025e0ed441981cd14f21b1c2438b6680c300040ec8061081e075c00d82f702aa286451e84b91102216420786211cbe10ec08285ad09ea160c25b85f30e9a017c03b813b01a21fd43c5810d1b261bf4066410d964e1fe459140cd818202fc06640d193ca1fe44f140cd88761e9c3d28819104a114c64d86630ef901de3a689e116a2156c51287af0291017e3ab805e80c3103c3108a2880bf19043a040018002078c114805f15f227ec0668afd082a018484d8b0105ee2c1c068885b1b8a01da068c755197a2c14364814e80ef017c11489fb019a2bf420a800103c62be41068077161d018620a80d1160e083458780611626299c42d8dc500ef055425b807680c31d5c03040d1882a1d642ba83610ad6158c0688b130e0e184430a8b0b161e1b4473d8a4081a310542fa801b0eae1d5430f8f4d0772216c54d8dc505a2055476c84b7203e2c3a03bca3d15360b44080816900ed033602f8b0500be00040f18af913f6033458380c1017e28dc53684671d9221f2066c617160a10944318077818228da02fc2290c46017c00081e313fe01dc42c86c3021a0b9c72f885b041a288c2f980cd1426058c5058157080610445038a0f098a03420abca2305ce08ac51386fd142637143ac87570ac61d542b88157214217b450384e90c2212f450d8f43138619dc1e541578c76055a115c7571d25058e023840b1e0621ac78b8a26819b08a402f80010c46078c4ff807710b21b0c66289ef021a0b9c0668a271d8a1f3c4fa415793fe0d7c1aa8267143e091c4ad410d837a30ec12082471416429450f40cd819a0b9c1838eb313e903363ab81931b46282c7848a1e813f1d643aa86c90da2283c04c8a1a80ef017c03b8a070c2e08a431187590eaa027c77285d914361b243528465141d027e02f8077140e00040f189ff0452188c201809f0c9617cc1068a22813f1b4450784c5143501de00081e300be27fc11486230bea4234327864b1416100c367823f143d018631f850d0e81017e000820d04520184361885900ee103c00081e3013e03341d080c10c461d643aa90970c9a1b2402f8a6714ba04345dc405f84520184361885900ee103c311864d0d9200e400081e3013e033426883a10fae030440a886b09ea017c0ab87450c720cb466786df14b1055e3ac875500662984086c2331ebd017e3ac86bd00be2f1a066d08d1635027e1148077081e018436188590c4600040f1820d013e120459a409f800208a403086c310b201dc207820d01820e8404f884b14ba0f3c36f8bb8813f08a400081e31d5617cc5d283cf00622e6203bc0610d8621643e98dc50452188c00081e30eae1d54066810d02ae0bac850809f00ed04360868157841a055c58d8b2714822cd20abd0970c4642243258417082a1b3c3ea41558bea105479a410d8eae1d5408682eb013d04363ab875505d6188c0aa80d1021a106458f41559bd21312086c0d1080610641d08b7881a3185c1af834d0ac615c416b886309da08ec17440cd80c21b0c42c82290c4600040f1820d019a428404f807700621094198815480ef2c8c5b7863b00ee2e5a066c001041a018436188590452078c84b80cd01a210545ac40d18c461934364803916462dbc26883a1172e295c5c940cd8002083403086c310b21f4c6e282290c46078c3ac8755019a100c20f8b1f16aa03041d0801b1432291c5bc84490c2208cc35540cda12e033420a8f35096e174c2a740cda12e2c6c5aa823f16ce01de367864a80c300e4114800103c601842018417082a103c03b810d0662033458d8b551dbe0342066c03902aa2c8c6628edf0199055670490ad215d04360868b1b00622c8a086ccc51dbe03340188b5501a308fc5b3403180622882066cb9716de35bc540403180620d7c1a6822a813f17c42f98bb917321ce45bf4077964e3b7c3ea406180021d5c3aa82eb007200040f1822902ae01dc76f8cc50c46070417384bf0482027c066806117862a448528b7f10ae294c56d40cd807200040f1822902ae01dc06088591dbe331425f824116ce29e45218063019a3b145638049214a3afc5aa40cd96ce1d648518b6a80c300e400081e30452055c03b809f10c2030442d8dc510ce217c84b84bf0486331431181c1072e0c843a6801b14323cd451e84c309723b640aa827b04f209d40308f43053e1bf438887130d06033421f8781021a1e5423f40cd877e114c1a1882106f61ee40b140618002078c114815700ee027c00d885b1b8a3b6401c90971e6a12e42618a3d1432030443c84bf04863b7c662862303820c842ee843d019a0efc33b87f10e320a741798ec502921ea403080d10f010bce11484bf0002078c0ab807704860c8431180390382)) (q (ReplayFast.packedGroup 6 0x132e10b820f1a09131632f8430898700040fa447f86be11fa25fc34d06be000411a431186223e62095c211025512ee2d485ba88fb024423e44b987260eba253d07d0b81122e19d8335043d120614086d288ff000411b446b80020d7c1a68289046d119e6af8d4319d220fc65b44658cfe29a2166c2890599118e0a08c7c88ab0d9c1948fc0887f41746c08fac887b16e4809440f881e301a110c53304424172165c533022a0b2a203c45507590ffe29b85bb104e395a1e7c0eb1ce10f2e2999084829b05343d587ff07590efe19483ac87771a6453943b9871a05c21b0c37d06c10e862cc84ea86f71ec40a8436185420cac16f434386da36da189c2a106560e7418a4311904e170217bc09d02ed0bce1448dba85d716cc28f416382c633fa174c5b30a410b361cf8e64853f18a479b426d841e314a121cd3d081a105c2098d2e847f10142058c0a834700940d142298822304a106c4091a85079620a8e2083c7210c2e041c385163caa0dec3c320b506be38780e116d905960388c9c82c7343c27e8ca682af199c335826a829f0bb412381bc82670ddc33e857f0ebd043630687631d4104162758d2909d903462fe9094819b18fc76740b98dee427204fc3f30a3d02665be8bc709ee2e8a03bc5d5059901862dc877080631d5401840418eaa1dc2018c3c50ee5007e3aa83c30bae1dda00dc6b31359005637e82f10bbe152c0e14001800200542018ed3002a010400081db14162dd420b841516de2dcc0188b54802b010400a8b6f0002075c58f81db16ea007c3ac87550182291c00d86c90da22de4308846b0d49006e00a80410002075c58f801f0182291c0ed8b7503b22cf404c87570eaa006c0308a7b0bb2216c6e28155027612dc56487331e0a2dfc2638aa680c30054020801f0002075c58f80c1148e00a405f8a7d03b22cf4751816910e9006e00a8041003e00040eb8b1f0182291c01480bf14fa02640ed8b750bea006c0d48e890892118c2ec4015800201140d681af0c2a1844321809900ee007c0ec81d703b6158c2b8806116562c5c59a8b2f1646027c00a89a909d202e204fc7590d921b2c35e8b3280c3000402281ad035e06a430a861100a6190c04c8077003e07640ed875900c20344066809e81a300040ed81d9003e0114308861500ee02643218053035e06b403090bd1689027e068809f15a9034608685d8813f005409d8ada802b176442d8dc502aa28f400a813b096e2a5c70f8a3080c3027c5c78b99172601843688aab0bb236e451e409f8eb2158c2b889a909d2027c05c80cd8d921b4436786bd1769027e04f8b448173006c04f8b4f168639ec76c409f9d1e1b9204cc077003e010400081d916aa2d6459d86430276051c56389a916b901de00f80410002076430b8045167a2dbc0188ab480c3158c2b880d31c823982022c7590eae318200fc041000207640eb81db0eb21d5c50b8a0b0c86014c85085ed0bde184430a81a9035e286c00f85cd141d007e5018a2313fe1b442ec885b1b8a281c3218a13097a3b6450783cb003e11244f58061143e187402240618eb21b8435e40458d5a198c7a186fd144e0114765813f13e901161af83551d1209aa020c00103ae076c3ac87570ad615c41f68061142e27fc31080990082284c02288591cbe3a744fa8077140e185c8508e6b039207343208a1f0a3e02e203bc077000201840208a130132076c50b862103ae27fc02288591cbe3a744fa804f07da158c2b883c7077210cc4f9802d013e184430a8a1b144613a425e80cd1349027e030800103b6285c310804114260ee44f9802d141e0fb41e3843300ee02640eb89ff008a216472f8e9d13ea013c42d8dc5013e286c4d680cd9426285c31089ff008a216472f8e9d13ea0ee44f980d3141e17d43708a1f090e21244f789eb00c6004204fc6eb0eb21d547af86a5046611244f5801f143101de030800103b6285c0eb89ff0eb21b243678fb5143d0116755908d0bb217bc04f8a068083026400081db00c2285c31081d713fe283c020881510c221447028a1b02ca288a020c7570eb201dc000806103b6285c04c804513ea01042f681c9039a18f450f80b9890e04cc4f740418c421d643ab84f507e201044f785ed039a1f3a022c0990002076c0308a170c42011451283f1144e13d402f40778002076c0308a17019a281c2fa80990c42075c4ff86110c2a06bc0d68a1b1446427c42d8dc5147a27cc05c83f109ea01dc4fa8a2500be289a03bcdc5147a27cc43c807701a6289c08186fd096e1c5c1e586771e8502e631080451be602e44fa40cd80c2283c018c00103b2075c1a6835b084a00c204cc00103b6018450b81d903ae0d341ad8403080e102c5038a0f142600c616b84dd09be0b7c018406180c200040eb81db165607645a280c1017e051c0a0813b171e29445448b9d155e2b440be826c80c300040eb87590eae188420780610c2e39ac06687590eaa3b942ec86c901a238ec5cb8099176903463ac8755165e026459140cd819a000403090a10c82073c0e681c90eb21d5c30b8e6b081e18840eb88591cbe041427a80d1166e2ccc5128487157e04cc53840d1881e188442c8e5f020a13d40a381410276030405f80d1029e2b3c1dd8acc829f2bfc09780b301a62992068ca2d1c3228c2066c00100c2428432087590eae185c735840f03b2) (ReplayFast.packedGroup 6 0xc8c14e81fa87770e2c1dd478584ea029c43b4783870e2a8a335c36b0cd51e063cf88430da11dde38787768ccf0cb433341af85ba06bc16d47398e720ce45f4477f8b5639423bec57f1b3d1afe1b586be8eef03846c242498496092466f476180f60582326c5370c991d461c29082877316841dc42bd8e1e0af239cc7391489194664c865119911cee1b88fda8e7322643c883be87770a2c1dd417b82f60ec2395c3a303fe09ac0ac838906c60a9c15483530d4b020c044801088cf18d46c8420d9a62119c1068c148ccf0714712460d9e3e41145e980c118550b1603f807d1141007e00f837d06b20b146da44c38ada15cc28f85d501c5007e00f839f1b1a130c48244d389a62fac655814118f5134e2698bdd0276321a269c137026a3002261c739073e0b1411982e10c1a130c34589f689870e7c1be82c50e7208cc170876303fe2c84306801f0e7616e43a5866717c6214c046872b096e00ac261820b0d4a179c3348a7b1ef2100c73c817d03061274269875104a21e646458135180d1d462dc849d04a232dc6558c7b1e3632c2333c23305c218343b18be30cce1b643f986a515ca023c0c8474b9f4609aa39dc739058a1cec3a5823319a91d2e1cf801f120a363239dc39f003e36344828739073e07fc00f82c517c608cc170860d0e760234348885321162d5a39dc2c50e7208cc170860d0e1e19d439d8071073e007c0ff8be30d4a199c429808913ae1d84463473b8ede273a39cc1ff1b311b6e35187708987114402584fe858b07fc00f837d073e130c162835d06c5130e0ff84c3034a35f2273c23f1809130e261839f03fe009c00f8be310a61b646d444c3873e007c33a801703fe0df4590802717c6214c119866716ae39ac31881ec803f0df41ad87550eae000416e801f08fe1834395837d06b6000416d839f06be007c11a8cdd05ba11fc306801b0eb21d5c3aa84e109ce03cc42987390ee2175c2f6864f0c6210b200fc37d06b6000416d80e105ba1c3c3ac835f0eae1d541cf84c3031a1dbc7bd86db0e5603ec079873b003e227c5b689308db70d6c1be800105ba130c2eb85d50036184c81f843689870df41ad800105b60b743ac835f0aea1d5c2b18755073e130c0b48031012e09ac1328e6b0db6184c23a86e10ee1130e3aa877106fa0d6c00082db05ba1d5c3aa84c301f61cac81f81f489870df41ad800105b60b743ab8755098603cc395903f150d130e1cf837d06b6000416e835f0eae1d54261872b15de06443a5874d95ca09aa261c37d06b640fc261474b80021d643ab8e6b0dba07b239dc03110a639ac132473980020d7c23f82350db2214a399c00b000a024a38cc58b00fa418a38bc6a315811c4610390768e13181c6e446ff8f420322377c5330b791b96258811d0a451b7e007800d20691b4629989ec8d9f16ac72746cb86da35941d740f7871a168407b8f4686a707fc1328da106a608d2362c3670b1a3f6a360cc5515d51afe7428e568d6b006401c86c5038108c6113823106c51a9e31987090bd91a0e7b986fd0f8a21fc39d4679888602ca33bc27d165a3cc2335c0e706522cb40b04665809a0fea327c6670c7617b2326c57b0b79192e052843b0d81188e2d9882a829f18940a7462180562c0c1f586130ecd187e3348067088d17ee1fe85e7088d00c60138f7c803717ec01886470036130a2fdc5fb0baa0f143a4461b8b0a20b22fdc5fb135d17fe0698f188bf700c42fd85ff1da6191c49e8b728bff105c2058ed3141517ee0188647003600040f843078f2236da15ac7570ac61d542b8872d0e5e184c2754031860e0ad43798030856b0c1c3ac8757056a37e485a42b58eaa1d5c00d85ff1f7600041af8575069a158c2b885fb0c12181427482370cb61dcc3b885d7031a11d40808097056a007c48345fb80021d643ab85fa8bff00043ac8757069a0d6c81f85fb8bda0f0631b81ea856b00041e08ae315ea0ad454c43c19cc60acc15b8aa086ab18141aa401f8002007c5708a3b042e2cba1aac6e70d4d0c1e00d84c30eaa02e45c7401b80360f0c2eb874880ef0f040f7401b935e006c03b8b8f141e105c5c540998eb200ee31e82610d8d007e000803b003e2bc201dc211041e295200dc1e10035007e1098a3480371d641af83550eaa006c04c801f0075026631a8d6f0dba1afc3b9828d04c900ee000835f069a0d543aa81e90bf6099c11b8099172e00041288b051726084412386cd0076240204cc1e9164500ee32d803a803701dc3aa801b0dba1dfa00fc6f1003d006e18385ff03d21d542b5835f0bf602641aa82670ae2147c30f801b07de188204cc00106be0d3411b85710ad6147c5998a1f1746026430d840d122d18864a986b31391006e00d894a8c3f1d643ab8df88c3700045798211176917fe1838b01170618b40008ae90eb21d540f48a0b163e006401c85fb16f217f4108819f0f8a1b0c0df8edf04823c4c5be45fb8dce1dfa183c56b0ae237ac2fd830700ee14822fdc7570c661d022f9c329087d17c6254853f09d1177e11d823700c637622eec35706920b6a1a9c611101100761a9801c8bb7180c01288348b9b09f478045c785061b522d6c5b90ee9156e2dc87788a7b0a0c828452d8e6e14b21dfc367077d149e1e28c6289bf0e7426f44ff873e0a246d944df86563d9a26ec3c5078607d2268c2810da9))))) (q (q (q (ReplayFast.packedGroup 6 0x28fe0268ea70666134a429c5a10eaa0e240ac8125023a048c0bf850b14b2294c00384470bd60ab464943bd8b4216e40cb8389147e05c451a87791486020c0448f950b421d542db838902b212a480a85530e461c741de86490c7e17b43a183a703fe0a2c4298c92947f16842dc8197071205640b48a51146a1de451f8a43077b1d542db84a9202a154c38e85790c7e1d0c7268ea7088a0ef2528c5b914a2065a52dc5fb0af129660ac8a051cea29643c546798cf21dd2431cf9b0f711c161ef8fae8def39d466b46799696023c2cf81970b6e1a8c4428a5b143e1bdc3bc87050cf229842a78b61092615bc43184788cf33e142a38fcd1d9e3a9c33c8dbc94c316dc37285231c46330a37bcb4b032e296c44286a3011e04746f28e23047211e437b877894b722143aa8b4b0b3e16dc0ac84a9140a13842bc844308823e546eb8e4d07ee154a528c11d024a05645288a05024639d40bf838902fa3e54041806f0aea0d8c52cce171469295e0448f94948307fc1438a4094ab3b4c6b78db294a7040c0088083077129462dc8a490ee92936257870c949316e40cb8a43946a151c2d087550b6e05645218a47801e12c43f64a43946a1de42d085b702b21a6414a8a4306a2080c10084471cb61cc4522801113ca185459289ea948b02240d3823894870e240ac8237047606a404187310bd6111c72d4a418712377a42cc36710b128fe34c8812947b14dc4e24a3b854e1e2a51bc4470bd6179c3a14a358ff21a643bc4a2b83fe0a2c11a4a29809a0042513c1a50bba33d41704a25878a288e0d28d9904721d8c5b84a1f801a00140814a198c6207ca50bc1c503d5225e6248d01017a31a244acb2d1cb112b603f84ac81b30364132416786d6059a382c885077618540ff815b074e1e2c4f8870514de1ee42f644ad8cfe114a078c4ad01e1087e03f867f043d204634f868f0bd903be19681a505422a8c2ee8d6910220804077801090f715fc2df8dc302e91e4e2d587930d9d054e1ca815290bf161480747f780ba031238dc71b10f61fda415c7571c4d032602e80c88fbb0e9c0c241c3874e056c34d838303fe0a2c53b81c3164211fc0468a6f17c61d32266c3c709991e5614587948dab0a9c572427f8b52391a03cc27d0afe41fc13f882b026619f419d8329112a225c3ee887310723ecc7db86d50b8201e42fb81a10c3a14ec70642a38b52217a0d8c28b03fe0e241d3815b14ee2c840d88a6f04d61d340778be3054615c48154829811e35b22a8c2830d6615421bbc3771051284e4218824941f10e42464a0b96421d02503c373211d227644e875c905b023c17945659bfe1592054c5b101511a06340882c81531acc0548de715d51efe3df8e50835f0e0c0d282a1035d280e3fe834281b30364027812e8e2f07fc143871681e303c470149ff87b23e0a4fdc36b1b6d27de30983e293eb081408d49f39f52046a4f7c3931fb927b603380108e730ca439c49eb8b6e3e540c243239b2a0c8a4f3c085011600424f2c6070c0a1fe213fc67d04fd278e37b823893bb1dac0cb44e38952166c4ee87271f4203e457784e309e127861dc85a11e3a1fe24eec5a109521c9c07c854109d92766258811d01de363a4d4c5a90911269638788848c430e342d08621077200bc24283eb0c1e1fe24bfc36701d60ca40a6407780ee07c2427c12706351dde447879f1b161ddc42748218b6620824a9c7271109252e00d8578927f0fe41fd85e1000a0f9a49ec3e70be1245e7228dcd2105241631f8eb092030f941f180051e59186e1418d6a82cb0f5430d870f16a6158433a81651ca52276387875f0cea2d4a44cc13f02762f7a365c2830d9522063878f3c8aa716dc65c44cf86fa39ba266c4cd0aa6133a35ac2f10d6921fe0b49011020521f614a81a90cb607d22a8c0a7072616a42a88e4707660cdc76a884090f3089415f487795ca0612032caef01f20a841c2832d1e160b6c0008aa300ca21dc08d8e0e90ef0a841968f0b1ad2004243ac32d1b5d15960ff8347054e08dc2b288128f6f0c0c1828f3e8ca73a140b0461b8b2e2db442780e1112e1edc32945578a6e291430d88970aae20e43264871864a0c9c4b0486b8b261d9a265cc4d0995219e143825290c7106c29448618b5623ca0b3cb9f02cd217e1c9885984f2391a429c2a710a513de27d84f719512146102806e909705145ec46cb8cf61b2a424cca9195e13dc6564837848a00fc0dd47cb856e1f2c0d0483580863c8a419c13902862f92416c081178a2852365c5890d9520ae1b688298afe19f44384827814a16c40bd41539ae6044c0a948258afe0eca410c4a90a7e148a40fc1a91cb920662ce8766861f0c3c1848362902b0a9c449481385163682404c4911d511fe61c6904c8feb0024002812e84ff0ddc13f8d890ebd1e063c08f988fe7322409a8c028997132c61f417382e610f23d7c2730f5d08c600082308be70d9c2f9423f881a08fa3f1c34f1f8d188e29f86228dcb16dc37246df80121b7a2f8c58f0be117fe01385fe8faf167483a47d58c0e3a8230fc4610c3d11fe1a6847e8f731a4456b47b194ee27da137c64104dd19260ac86488f5f0e4c63a47ad86b240da0d9c60503650afe00082be8f530aa438647a5872a17323cac1ff201915461c985510aaa12343f18829066e2aa2203c4070b791e2e3aa90068647) (q (ReplayFast.packedGroup 6 0x1dc4442859d0d4636f47e68569088619e44518a90948b16e404480b9010e0a4c51e8bd491a302e40448293011216e4043854f20522f5205cc5c301122a6c2dc88d11d4e064407183b705260dfc24e876b0dd61bc443e847f148a07cc0e681cb089a2b0c05c831986ae080c18c8ad98e7a17b23d4c4af0f5126de2db8ad891a3022456d876b136e170c3788a9b052616e426e81f314f619bc4438dfd0a562b340c388d095b716e424e85c295b3047473a8a38943f13740f5865903a9228e0c38a1f0771170e04485b9152a228a1a8c31b06a20c6223ac2930ee222142ce86a3100a11d42e1856f0ad22b1c294873d0e7e17b47bc8ad7835213721a8c2a703960d4255bc887156d2a561498a949593108c82448b195921e7c4584ad586360c6431b81db06ae0aa4408823695931e7c40788ae958f3b4c55b48a3958e022414985b90a9e228c32f8ac9159e0fd4568cac30c192b2656385b90a9e228c32f808915360a4c8248ace91472b1c2dc854f1592228c54ccac30396049c1fa805491472b242dc8a9b0112228c5428a98914716e40448a9b158e038c56488a30e66143c149854f0a562b3c32c81d503d606945664acfa0961372451d0b502de142c041829306fe018430f84470406228c2a34acd8b82210c076c79f01d9021e046808695930224149860c947328e453c851e958f02241498a3d18412b0e7538191157f1a940b48abb823e2052543ca871531021e043808f15212a56306808f15292ae60ea89a2956f268c31a81f28f531cf43d449a383e6268c0f54ab583e607ac3058ef891a3234464288fa956739d42ef4aa99d6a1ccc554479988261e62557c525095e368a556c5a3012639f46e7496385e6258c11b4aab801e00247ff89ea95533f9c0944aa789822f72552cf710a3d2a8602581f2953f27ac033860c953b000426e474d907607fc0f981f504c207240d3874d0f723fac2f6484b97fe2fec0a3884a95370f0c0444a9983220edc75d4a9782ba37da54ac60d011a021c548c191076e27aa49dc1a516e23662499c19102fa4052469c8871d0e1492468c5c1108235fc46885ab1ca224cc49d85571281234646888d2951f3ca47354a8d82862a2664180bf18ad2a1e3068a8582d2134a540cc8f182a04d465b46118476184411a4a7d90560ef253cc5711fe60d8a53bc0110d4a01ba4a6c57f0afa25324a1c5ab0b7e21046bf8e511285234646b855711a129d62578ff31027324c2f6444d823e39d4187409b887615f404d8813089929ce20b8411180d0ffe2c083fe943f287c6ed481380e219d44094a718dd63d2c6ff4a6d81fe134a526cf87149929ae2af8a8c94d3049c08f835094cf2c842f64a65816e1ee2530c38315391f6636c86e30fb21ccc11d47058e521c12470c39111c129662ce903894af16a421d8488897309e425c4a4f87c2023423c40ed92de271407688c69347182c3304963805239fa458c9a31162293c4b14a5182ba3c3a51fc7310e06147a044c089204d0d461a88087002128d67e78a3f085d25ce6288c1f017631c22a3c68f0a8e1fe2438c66d2001179e2f3887112e5278e34d8dbe930b0a0c13c89548bcf21c42f34961824e047c0084879834a0a546be46f7847208ec0ec8cd28d430c9c4c2469192c2267438a89928cf314a42928f910ade2d82266c4cd08f119561c4815906c6324c0ff86c68b5b0a8418f43bd8d421a442f643518dee0042161c795016908b60ff8287046905fe14a882881eb040c2a08552811316e41de8089011e16b43518d770ef102262dc81970caa05fc1de89d901ea022411685ad010600440d28a350e3e065c2db818506a20b0c1fb88111fbe35f2161c1970e3e3a9c2928e8d00a908b632a85b9032e0ef44ec80f50106022400885b702fe19e40ac8181009a012c29285210ae212bc2d68621146a1c944f187430c6610cc24c816902b208b443c84d2845b1d0c319815903e207bc161822c93c70a8439f8b1c8cab16e40cb83bd13b203d40418089002216dc0bf81690cf20e242a783f50caa06141a783510b5a28d438f81a513c52926053894893c70b6c02a81cf03ba20446be46558b5a0ef42dc8a350cf218840cb89d901ea020c04480110096060404e854f07ea14ac03881590caa10ac7a782711651191639f86448cab10c4392871f0eaa16e47a782710ef21d8c32a8e431639103e79f8672847b1bfc2e040f581ea0ee42d640f58cf216e4207854f032e0ef44ec823d0b5a065c0c081590eaa188451a80f50592379438f8725163a292424e869913c5292602684310caa1de2207c5b9032e05fc1de89d90cf208f40c0840f0b59290e73a804d0a4928fe1f5866f0c12183c58a440f82b216e43aa8a3501ea0b246f2871f0e4a0b54026804b163a149431981f0847b16b42dc81970b6e05fc0c28351077a276433c8389146a379411e40b981721bac11d417f8b72065c1de89d9024605fc51f85ad01eb056407a83b883cb3c340f2840f1a5503d607a8a351cea0b243c54a3f8106295a33cc5b9077a138c3ba43bd8b7219e42dc83bd0ee921de1d3887690a70c9c2f3c32912bd155e0758556877b29242dc8197077a214c2d087550b6e0e240ac84a9140a15042bc8a350932138438e81710106111c2f38203147e00442fd80df054e353a51fc5b9032e16dc1c48159147e14a47ea8e9b09a5) (ReplayFast.packedGroup 6 0x20c0be8089030e2a6c2dc80af01aa21f407183b705260dfc0868fff1f9e39fc1a8410d8112061c2dc8a9b010602bc06a876b02fa16dc43e8293083e39fc24c8fff021a3e440a5893b035303f4269410d809a221c6fd81f281ab043405a80e309520a4c1bf85b7030e05f406a85411e7a24cc29087010c7e3ffc7e7804d077a2aca06ac0d503962b1c7c8410d816a038c25483b705260dfc2db818702fa08042a08521126601347ff8fcf156639d473f82351b3208c407e810d202e13bc20e81a8840305f42db80e3076e0a4c1bf80d50352072c56a87708397006c1018770835305f40c383b705260dfc26e81f3034e06a40e68e7f0475035655b81cb1f2102be0418089153616e4057829306fe038c06a869b08fe3f64100830f0586061c18c865f154229ec559810110290b0e161819086330dfc14980d50d3611fc0718201061e3f6443e8fff1566012c5508d69156a0c6c3dc86a68403035414982010a9e197c5df845b03e5080642b829301aa1a6c7ec837f016a16dc7ff8ab3009a2a840e7c5250a42195c0d9c4af0e85035605a81b301aa0a4c1bf81251ffe3f3c3b880b70d461ee4559804b154235a418d865d0d4d06ce06a81cf036606420e7c293024a1dc43518fd9093e11d206ac0b50526073c212885701c60edc1bf85b7030e3ffc07f80d515921dc44428a271c2e3e147ea878b0a5239d453a865d154103563b88885144e3f3452180d4839f153c0e740af815e020c04483b715360a4c1bf85b901c6080443e865f154213740f9800107820c3c0e6831910560d8c6ff82a70bbd0f0604480af0402197c54d829314f607cc0418aa110ae234c29580b5030e2b32100c5b9015e020c0448a9b040202d407183b705260dfc2db8187024a12747e78e7f078242d420786590cba08ee18c882b062a08ea207cfcf1ffe0edc149837f15422b3c0598e750a020fcc03585df105615e440885a287833f3c7ff849d146a01341f98e750bbe20ac18ac8110ee1080604180b501122a6c05784250106215c2dc8187093a0802057c01b01062a6c04485b901c602bc18a80b510fa0dfc149830f1f9e0edc0c38e7f1ffe0d461a88aa103e639d40e685df105637fa1a8c6e70cae0c6411d430f809205f472a8df1061e1b9c0f94315811202bc2dc80831536215c20f80b5030e1264100cfff14d902be2dc854f01062a6c044829306fe12840e78e01015e06cc0c88e7f0b6e1dc45118ac70a4a148439e873f0abe20443b38fe11d0106ce0c380b4815f0a4c0d380af09ba07ac0c386370cc206cc08084d2839f2adc42b85250397201c0f986331345053e1f9864482973f5475086570dd1035615a8e2e817308040374083817202241db8a9b052616e404180d51d4e052c34d887d1fb229a41a8873f06322b040c8414b8ee222143518fd914d20d4439f8a651c99035604180890b72021c04185b901122a6c05c80d502961b843dc82930de229ec0f9869b08fe107c43e876b076e0dfc11d8357040227ac0a7852b0b8206444208b4b1bae35fc27081cf0bda2fc439b81cb062a16ac46a41cb8d9e23ea0a7c88701120edc1bf814f197214942d2873703960c56215857f128224e43df88d6839723ec3c9857f13ad052e04485b9152a020a06ac4a9076e0a4c1bf80870c1a27a424f85411e7a0f5470180d519261dc472683f30cb210ca041c0b901120edc54d829306fe16e404183c10ed621f40a585410cbe13740f98001034e07340e5801d089a0c5437586e1063220ac185840f0bd90c562dc8ad08297052c24c860c8297052c18a8ac303960c6c2868054862b006c43e8315039a3b4c65c85250ada1cf458c830a862b21f4705831b03e607ac55a83151d421b9c70482250d4e158433943c185260dfc1e0849d05262a6430643c180361284306877102960f0473e82030636072c56142038b321cf439f881113461d9c18582031c990f060028ac28297049c5614083817202241db8a9b05260dfc2dc80830a8210940a5876b10fa197c26e81f314f60004443814f0aa60f044a6842b928623521e0c8fb0f2615fc2be89ba829f221c2548ecb009e130c28f81d5136e15742f48ddb0e5a13b20a5c425076e0a4c1bf849d0c1a39f43b887550b3202dc0a581691ea61ccc50f800f0402069411983631c2e1d9a0a5c5990a8212a427684eb0ec6052c21a86591c9a3f54101862b0ce5052e4438f1103e5020e2dc849901120a4c54d85b9150e0224149860d15360f0420f8e7d10fa0f9c3b586c9003602e41db837f0752082c2dc808303221ccc049811d04020d8c0a58a7b0dce21e20a5c10900e217fc7fb82ad202e13bc2f485eb18b614ac0ea86c70b82210c42287ab1162418421582850fca1b0c02e814b18362fdc0a78c1e8857017460d824717ed020e254859b02d2020c27584f10a16187c2238a611fee324a20fc293000a069c26e904103d50f0605c8089076e2a6c149837f0b7212841e08a8701c61284306801b09521dc42cc841f032205a404184e313c21c8c38e83e709d6142c2238fbd1925107e2db8a9f0af10f061498005034e2ae41e084dc8173107c05c85c301120edc54d82930b7223442498771016e1a8c7ec87b914d20d4439e873f0bda197456b4425852600140d38a1e883f02e42e188d109262a6c04482930b72021c5228425083e10ac26e8a7b034e))) (q (q (ReplayFast.packedGroup 6 0x26e2232c12509bd09260c388f8848f14dc490406988ca0114034895d10aa240a034c069048e061c2d48a1d108235fc57588fa848f11942d48a1d0463210c3cf8230848b09141248c5f048e3172250c4a1088d06d639480fb0369127607980fb0021122e140867f00fe122a24ccf8716c91196034876b093216e4034876b093a01140c38097016e133c2328956899f0f142618d07187e1acc03f892a898709d413d892a88cb229c2328902893315f42d485bf108235fc24c895b015223ea250c67106c5126647a8aeb12a909166838ced048a31ba10fce7514ed03be1c480ee80870a0410f40158086005220fc279083d11d61ce84ce88d70f5440443098612377222dc39511c1114602289ca889b07fc433442b8746199a00fc289003d00563168014884b14cc3c4440f851e1ec2110c5af04410ee61c586990ecd0b561c9839511b1082629b857b06520d9c203406980d239da0f1c537117502261a1898080d326e44ad808900d215f42d485bf109a1e4449780f5872609cc780406980d2011420740698b72409c21280890b421d542db815b00d212a4271857903c60e940928ea715563f3c0358e890166111c1dc804d0d0e03d465c84f30ff101a681384250112078c1d28ea71f9e3a241dc80691556040a034c3a5071a1d545518069041202cc343902505aa1fe2212c0890b7202dc24e89490532109420f8d06884b1acc4cd441f84f609d448841e3808a078c20ed05320aa25220f1c99f03c641bc2d483b31c8e21341b487911ae62432207c9a1129224547788990878321bc48443b797660ee21a9c999130a09ec4a3402d836e00b401483b8803b07fc00e43518a823b42187c017061e0d7218ac65f0dd10c36352816911250c2e4f2866085fb18b435a42cd8d66274a118c9b913ae1cd446341b39d3e3e3a093c96f0622231a089c73d0e7e0bf2057c1b30a49023605380a511a9021e2d48c9a8107322c09a8cb0803b0744185801d06c501160448083051207fc2dc804506a20bcc2358ac1015e02341cf81ff06fe038c04381910daa0d8a057c0450112020c2dc835105e60a240ff8ac106fe08dc1cf83c3010e064405781db0e9902be022808901060a240ff85b906a22b041cf837f046e0bcc04683c301c6021c00f819102fa16dc53c846b15ca2a5c7f580af09fe20ec53740af8ee222142ce86150e62218c7bf85ed14aa3e446d88f6c808b020c02281c50b720224041804505120c640ff837f073e20ac1188113015e06441e184ff0db21b8417981691cf2049c2694231873e0a241bf8451059a0d4c0e88ac2822716e40448083008a0a2418c81ff06fe0e7c41580af03220f0c3b88755021a027408988110096042447d903303c715f44dc4113811216e40ff837f073e20ac05781910ee21e2c153849d05120f0c17986d7076e05a418684d2821b0a2416681d10e5502be1e181871d4e04941d0804b1bfe0c52025c1d3015d0116044808305120c641cf81ff06fe0f0c00f8045021a114427f86d7013a38b43e7804b05e608d411881db0392405c0f1876b0dd60f0408985250a822b3a089c3ed081e0fb4089440f91de0ecc420882314ae23b21e0ca1107fa0794292852b0b8221046bf88e91e6625e20f1c08301120a241e1801f008a04342288e2d073e0c640ff86d705e60dfc11a8231202e385c27f901b0392076c000804b1bde1f3c2dc819114f21dc424e85a114a615e42d281e30a8214941f688fb0227261c4dc81130c95078e50883fd03ca13a429585c1108235fc4758e5112f10436022808301120a241e1801f063216e40f1810d1c5a0ab46d586d90dba0bcc1decaa11cf104362dc808901060a2418c81e3008a06441e182cd1bba043436c86e1150a0bca086c2cd05120c640f18ddd003e12746d5877b09a50116044837f01060a2418c81ff073e0f0c00f8a790b7216dc0c3810d08a213fc055817d008a0d6c1d082850ee21a5434586e7077a08cc26e43bd873e07fc1bf8a2b034e2b947f589f10bd90e8614481ff06fe258a142c7650d1e1fb2022c39f03fe0dfc3c583630ee21d5c23586951d1a0114294410d8112061c2db837f01060a2418c81ff073e0f0c00f8a790b72043443881e306b615e414286d912c50a163b88dab0eca0e820f1c39f03fe1e2c1de86bb0ee1043604481870b6e0dfc0418289063207fc1cf83c3003e29e412083a9041616e416681850c7a04741de835b055a17946d586c90ed61b6437086dd05e608dc2ff8029155a078c2018541021a176442e87e7050a212a0f1c08901060a241bf81ff0db208dc179802900e21dac36e86e10b6e0c641cf87d907ce28e40f2852b1162078a1dec39f03fe0dfc79483630d7a1b6423543b787860edc0c886a503a2213a1dbcea7024a098418d43a1855a3f8c17943518d361b6a18cc01713d20c3e33a8b8086170aa40e9856485fb0bf440942c389520e8211dc6051f89080e1f986330a4902f663280bd18850806257846c839704ec65b41a98bca36b20a5cc6519ee02fc600410d9a06305c05f8c6a81ab17043d080c4815f1cfc18d4083810602d42dc80891536020c05780d501c60a4c1bf818702fa04342a0865f12662a8426e81f31ffe3f3c73a80010616234a086c08302fa02240c38a9b0b7202bc06a829306fe043434d8fd91ffe2acc0258aa103d61bc40d281a8821b) (ReplayFast.packedGroup 6 0x1702276c4e7182913a61a38d9a89cf29cc1ce440b982e40bc2058c0e89bf00bc1f340d381a639b2245cc81106631dc09e8bd888eb001407e445b8d3e1c8c3fc44558cda39aa229ce4d1db50c5e18b83fc887b1c9c79e443b8d3a40e21e3c1791afe1fec84042b98652365c15c402d871a1684766802c877f0d5c152874a82cf162c0b343bb8cde3e9a1dcc58f09d90d0e1a183f88103162c33f8081142a2eec76343ab87161a7c3038766873b34cc6ab8413182d0e061c5869f103d0d0e3328316867f07fc1d18a3a867b302412184e6862f18ec769826883a30e0c0e842f78c021f2a043c08713710aee401883912690ae6194836707550a6e5d9817084ff169c37741b1865a382a093c393077d0436150832d17210226198801e810f000c08689cb126a21343c8808701120a4c077412190a60bdc1d88fc104fa2432044c10d00060ea44e58935109a1e4413f81590b7202241d181b105420e140cb829b06420484093842b1e16003c055820504de282a14dc385074605641d88271024e10ac05582051f1618e45054221840a15b20d8c10d0ab2043400189cb126a21343c8808701df0ec404dc27d125d0226043810d0006272c49a884d0f2224bc07a895a810f043400189cb126a21343c885330b4e09fc04380ef013610f40d8808905260e240ff8159074e2c840d8853d076227541388a41034a1d546be8be30d3e2b943a5409b83fe24d442687911086223c40d87e9108214cc2d3857d04420564429853d062e0e9c04d878b053625bc2d0836708aa26041dd82bb0771026e429809b12be0d0c4b8409b871215f41b38455077e26044c48339067a0cfc39c877d0ebe25f438786750876026c2cd8e5d0f4e0f1c0cd84a3057213c218bc45b077e2372077c9cb126a21343c88293062d021e00189cb126a2104411808701dd0cee194853c810f11347f8809d0d5a021a077c27f0712043400189cb126a21343c8884308de15f42dc833b202601941c08ae701de0b2c3aa89c687030b2c4a8433b821a15640868003139624d44268791062f0ec413c895a85ef0da41b3890885970a8419681a505b63bd45254293864e261a13fd07b021907de4fa8aa283a30694116408986da423c044410d821a267a093c2a1065a3c2c08d89fc821b049c0c3827f052615f400181271396043403081d1062e23ec2be85330b4e16ec42187db0596421419d8335008624320e8c3310eaa15f429985a70b76210c23787db070205641508475172207dc0e888cf11ee23cc03f867f050208740cd8b711dea0b6a0e8c39d0afa14cc2d385bb10861f6c420882f1afe2b2c1658115066a0744021892505ee240a0e8c115073a169c0e889c105ef0a3429682f68527000c09389cb021a09fc0c382930afa14cc2d385bb10861f6c484896b11ba122c16542938afa14cc2d385bb10861f6c49788fb13a60a0433f807f06de35ec165427f8006272c086876b0afa14cc2d385bb1086223c274410d8006049c4e5827f021a01841c0829306621434512410d8006049c4e5827f0afa169c29989d312de281c4eb8755021909fe2be8453030e15f4198801f04fd114e14b876b0b4e14cc2de8843111e275c4b783730ebe19d423f810d821a261c8428231830e23ea086c5a70a6616f44208d7f030e23ec13f8a63013a0432093c003024e08c44638453125d08c61628231118222842d3887b0ac108c6118876b09bd15863b588c884631e7c42186d11395049e2be84510a66169c2dd88430f3e08c4093837f118e38e4149833101c2289a093c533024d08c6030876b0afa114429985a7046216ea286c169144d13ce07584248797000c4e54317930627241e588f683a323dc0e8895684ff23ec4ad89cb03a30e6c165410b8a6e14f2001c003137101a61d4855a80070c5c2be800309e60da413e8987072209fa001c50d02160c5c022800300d23a9c0e8809d125e09f403f878f0ab30ca44b7410b862e0114001855909e60da408545598afa3a9c04e83b3108e1e74497827d15bd143683d8317862e143400181870ab5143618b84f3118e114e03f857d1eca28542ac87b5103a114c33f89d289e7011449744ad82b63a9c092831388ea095c1894317862e000c0c3899e862f0c5c1dbc76b133d0c5e02285a90afa16fc421879f20b221ec50a88c4860f21c4279844683a30e3475380ad015604942db83a702b6276415081d1076e2ecc2d688771e5200a439f8f8705c5044633486a8821716a450e8561060e2132062c3271155016e14786bb1e91000e2868843103615f402d80c5008a000c465405b8aca23d4001c5b9032e15940228069108235fc2d58e511086206c2be82410006016c48680c5887612b202dc39f1082208c6bf80a5193605dc3568109051a0cbc0e28ba913f9000e2d588470f3a210c40d8841104635fc2be892b08762bdc0528c9b14ae01fc19d8177018a189c22987970222042c02d86b710da000a17bc1c51df60c5c08482f70fc515962be83b30b7215940cb456d874639ba2b2c76b1086223c02284e88ac3262443d890c8a1b15f41d94501864e237a279c20704cd0076000801c83a31d540ac838d07460a841b182051e52074c0e88f87176621d2274c9d702ea24ba270c96d02ea241a1e7c5ab079d0dde359827706ed137e4078a151261133e0c388f6879f14dc1e7406980d2)) (q (ReplayFast.packedGroup 6 0x7aa079ccc3008a0fa206cc1ab03d5034e0be803786fa000c27a82af044e0e9c2dc8331051a00dc0c28fcb0ee21d142b380d30e4e3e843eb8b650d1a17b40e48a1904d1034e1578227074e00dc0c2855d000613d4198828d1f961d142dc877106fa11242a489bd01a60d5c152826504d614240e48da90e96415c16382c90ca2058c26e866108060504213812b01b2009452f40d99a7e13f465940d3855e089c1d381850ad615742b3800309ea3f2c3a285b90ee2056c794836301a6072481c84990d3a3a0a069c2af044e012e3f08268806f0cc41578227051a0df400184f5074e16e404f803700960cd41d3815b0ee21d143aa872706c60b7c5f880f31d0604bc02281c9156a2cfa04fc28d06620df41508fc9038a094c134820509ae27ca025c2af044e0cc40c3801f000613d44de8560808b072432c81f2806f0d5c06c40039396011400185b70afa0abc113803705220e9c0ad804b015602b4069801b1c221104198817d1c1e2b9407d81ab05ca1774394872114de3d82025c003008a165c2be8037055e089c1be85b7074e056c04f801b1c22110c22089eb01f60f846e587290e42016c2f64045806e0abc11380030afa01142db82910b720cc409d81e3015a05f402582730a9e0fb46fd81ce84e70abc113857d006e078c148865f040509be3cf8f77140224b2101c33106fa2a7421e41e38afa00dc157822700060df40c380451d4e16a41d38ebb0246016c2dc813b0662078c3b588bd0b6e0a440ad82030a9e0ff45c28b8918d2350c24184871d22356c25186dd0a3e07cc3a182591641080e1488c210cbe0e9c75d85b702b6143c28284c507b213744f580011eb6162a09dc3310b6e0a441d384930de21b842a7801b167e12b40f98ed3039202bc0be811d1f1600440d584dc80971dac1be82a10656119409284ad00961cf477785630aea3e74018847a806f0f2c01b89ca81a715047bf850d0275027e25483a71d76047409185b702b615042708f3d0a1a1c1479487210bda09bc04f403780c2056c2db82af044e15f4228849f01a602ac05682730eaa12b41be818703c617044208823006e05f41e183c50406108c6fd85250c6602ba211c17d07db168476981f2840705f42d485b7055e089c04e859d0eaa108c10180af07da3c4424789a90d5a10e43888a5108ee3e1c7908ae488470abc21e8226806f056c2db82af044e15f4228849f01a602ac05682730b7200dc2a742738eaa1274139413b81e6004201bc52b055e089c2be8451093e034c3aa859d06fa061c1d3815b0482100c2e08841104616a421783c3078a10f421184290cba196401b826104ae1c445334037813a07ac01b8b3108ee10e4244848d0c4e0fc440b854b037e327c670813b17ed10f605685a2885f11442be849f02fa034e0ad85b70eaa0abc11383a71d7612b40c385b907860f14069842f0a1640a4634843d1ee2350c243889b1ab510f60f98ed30879142e3aa84a91c221c9c7d0845d1f5d10f68148c690b822e145c48d431082120c2d484871ab636ac6d1851f094615943d3442f9d7616743aa85b702b6142c2a7844304e603ec4f540d387860abc1138187087a16942dd81e3074e3aec21780d30283305468d8141191d16ee2db83c507860e9c75d859d0eaa056c28a83f30af2110c22089eb0d7a3e1c0d58b71177916961d38ebb0b3a1d540ad850f0a1614442828443088227ac1ec84310cba196424c85ec893f16e42d2849e8b5b296434e85ec8b4b15f40c38451087a078c2be818708a215862e088430f3e1582095cd2d1aa204ac6644247858e415a0f1c2471ed6078a2d1c0ab074e056c0f981f504ae06ac80e45a18b6e148429284af1d1a07ca057c0af0a41166e1328dab1b5218ec741458b840a335a2bec2af044e16e44e58003096a0662286c4a91ba512d61d389d917ea2b947c489ea88c7118c5f64227844e256c07a853311f60e6c7ab89da87ff40ec82e4227939612d4113895b01ea15f44ad83ff00061dac02285ab1c9e1ef46bf879f10821e4c2bf84f11362143429ec0f91efd0ffe4ad876b07fe14f22bec0610b72064427185ab0a7a15542bd89c10d661b0229eca3d190913867bf82c91e79130e7b485ec896b03d447d43ff8afe15ec4e343b78a663f5c3dd84ba844f03d473b4225844e089423c40f581ea256a06ac05d0192084c06a433789c22592156c70b0559093633a824c85db124c2a0889c81eb03d44b742778d6609dc2534117915622ec08b82ed1b250cd60d69030849b10e47fd41bd8f0a24ba07ac1bd01ea093214bc0a70dfe12ea126c99f030e231a0dec0f5010e06f41db8785049a14cc228892e849b02dc2c083b31082208c3ef80a70f0a16743aa85a902b616e414b824d008a22142a4871f059a123463984391ffe060c25a424d814e1e142d4892b0986249435983ff066e0cd412642978e4e3e8444286751256130c35984a6837b021c03085810766210c3c285b9125e1dd44eb82970d3606f2139c59d0e4e3e84254846d1b9508661b48273043103d64ad896f01ea14f41d485b90ef241ec04386991b7d03d6043853d20f615f449780f5100620e41d9857b138915f61c387271f422bbc76d867500e21ebc2a889288acb16042bd88ba8ac3271446389f9125d14f64eb857f15ce200c41c83b28a5b2094464450d91923ddc49844f18a76) (ReplayFast.packedGroup 6 0x7e41b7870f0e26015c3fc867500ea086c369813b0d5e1ac40a4810f0bb508264d089c707260822121c39310b1028e44782ec808323ec4ad86cf1afe2104020882513ad010602088fb12b6274c36787c10f1a028c2d587930aaa3f4211fc3890d4a368211ec8111cb908a62bd83670c9a101c42183390fd207ea113c9e7172902860ff828906fe0bcc1ae8a7c80af015c050823c84433fec3598a0e823321046bf8119130108667ce849308f5084e02e853b052d081e74587a10975080e1458db283c70d1c833419b833608620e7c949072e25d20e1ce5b1fdd06d629584e6835b057419f40dd81ba0ab20c8c755050905c643f810082270c04089415782ba291a010c02105ed0546265825082770acc1588424826704cc65f8213187904ce66c826d1a1904be19183911ff9045e47b813311f9015602a8cc681c73d740a840d992a226542a889c081a73dac49240899342266c1bb8914810b3a0c33940559b021e92025c9e702e100de0af82208007000c2dc8197006e0abc0448226806f00dc04340418b72277201bc041009600dc29989cb147a14f4616403780962fd402a857f006e0abc11380850b5616f4421888f01a60a4419582a102b20df4497906b0e1e0d8408b86df02d20d7c102801102763dd4370860c81a70154042857f210a261a042c00311f5015601b80458ed6275a020c5b90006065a01bc037010d00f600c81a0806f00dc2dc800303220abc1138197073e0df41e183c50ee22bbc0428bf501f23e8439387d709c62e44346847109de40d415283bf0a9a034c5504037800616e40cb83c50b72010401b803d00060abc113819101c62fd406c8e2d027500de1e285b90ee201041578227073e000c198819101c62fd401b81c70392055c7c480f3206a081c7c34037807a272c4de8037013a000c2e088411afe298c47d4037800600f42dc82af044e06445fa83310ee204b41cf8f89006e04bc02a9034807b0f1451e82af044e000c01e85b90ee2012c0ac804502af0e7c1be888d04c2072459087110b5901161578227007a16e4020804b02b22fd400187710b3a38b409d87cf06620e7c0f981eb0c8e055c133871106ae0814008804d008a18cc52c86750b8221044238d7f10e606b42d58e51121a13444c141ad91ee134446740458a4a153c0228a4d01a5055e1cf837d04b618c41b18de1048d04ee1cf837d065640945a3856c8097000c725403d855e089c2dc800303223e245fa83310ee20e7c1be803d103240d40ab81c7009500f62dc8771055e089c392871f007a2ef413481c91d0500f62dc87710e3e1c9400182af044e06441988041073e04ec0d6803c827709640e39022807b099401e835703da0b64449813b002106b638f87250b720abc11380e300060cc41cf837d025e0c24547412f8e4a0abc113871f025d04ee0e3812f807a07ca08bc2a10ada000416e40fb98120cf4121823f0451027e0ff88790d16103a032cc2517da13f4608405f8abe355201ec26904ca18c474140038006021a00fc20704d5000e00f82af044e0a3c01e805f00ca0a8400184f5055e089c2dc8199078627f40be809e80bf00f400f82af044e000c27a85b900be06645fa8aef025e2b947aa8e0e80bf0e9c1e1874509b2017c0be8e0f15ca03ec0da81ab14de177413381c91f3a130a02fc37d00b6017c7ce811704ca09ac35c8e6b0e5206b430c411786ae0cd4741405f86fa1b745de826906ae081c31b903f0bd900f600f82af044e0e9c2dc803d015602b402f8291049e1d24079819880bf0abc113803d074e02b4055805f17ea16e40c387492046095c00f815b070a2d6c7948ae502fa2ecc06f84b30b3e045c3ba86971db640e4169865703dd045e5fa8b5b17660e1481a8bb71f0e195c0f9405f807a05f41578227000613d40ad85b903320f0c08b82a106263a5c02f8a7e822f0abc113803d0b7206641e1801f0ed60df400181c3074e056c09d81cf022e095c0e48b211f3a1be47b48df8822f0abc113826706ae13d42d389bd117a16f4420882f108616e42a48d1b19d209bc08b41cf8dba050613081f282770abc113801f007a16e40cc86f1040500f601e82af044e007c14782af044e16e400f812f870a0e9c0c387751db61c9438f812b94de09ac02d8e82807b16e400f82af044e00f41488198807b007c1578227000616e40cc83c3025604bc7e584f50b7206644de83c30a921d1436484f518d2346c65b8d5f007a13f46a18509068633a4201865f1106355a097c2af044e0e9c09581850ad215742dc81990786007c0e184930dd61bc43708f8b03ea06ac16b847c8257000c27a801f0b7206641578227038604ac04f87f515fe02444de85b90a92225a095c00309ea26f400f85b903321524157822703860e9c3708f8b013e1fd40488bd481e72fd48114055838e015206cc42b038a224413440d38cb219742f640378a12166c134401f810e16e43bc83c5006e034c2dc82af044e0cc400f8e0f15ca0b943938770803f000c27a89bd0b72152401b82af044e060c1988187003e056c02080d3062602741be85a7074e1dc43a2859d0b82210441180d916420d8c3d68439088212343568267039210ec2f640d98b3a02740ad8357040e095c06c8ae51d4603cc82b82df209e15e421c8459091233a465b8d5f07de20fa079cc7f0e4a3e1c07980df05b2)))) (q (q (q (ReplayFast.packedGroup 6 0xdac1bd84b8829332ac600813d1a3504ee205902f082e10346a2412f99ce33cc27e8ca0824f13dc68c41218b260eaa071c66f05c6183c07140ed81da382208dc9450736239208cc61310d5045e1c182ca821f12a4258810281eb145c51b85788097012c49140efa16e15e2075c0eb08c6051c0a28bd681d72f9c656814318f1038e01783ea81af16c40bc400380062732055c003135500761ba8760802f07147f88287002e007407580e307120dfc1a6835d03fe3664226887101ea02ac572811b09d203bc08080d70217060c718819881ef10d4076843081d7069c07540f5802e3fc4143801d01c60e241bf818e81d703ac11c40ef8c723ab455d8740803b3fc436c801c81db1514337401d850e005c11c81a707460d740ff8ff1003a29bc415837f13e242dc1548655089a21c43ba818f15ca16d425980298b9e15e200ec6952009005e143844d00c600a40ac838901da005c40f801c81db00a43b9818d0ee100a6014837f0ee63fc4014822f050e071436e81ee80531134031828703fe03b400b82370052024a00bc6750d2a005c00e40ed850e3fc422681c503fe1ccc7f48e7f0bbe069c075c7d10c0a07ba071c1ff2006368206ccd43042a32da06ac521101a148a069ca6f1d0609aa064c3451de5029e14a869b1fb1028e1ca83af0ff635fc66340a189da06d4823839c8113000c4cb40879eaa09a203ac3891cea1a9411a406986ce04ba030c3c112cd015e497886f1371012e48f867d0cf6246a016c9cf0007000c016896e808304a4057402d809600b451e8c2d00820dc429980870b52160402b8f7f01c2038a02bcf65124d012e188802c80831e04228402d918e00b4001896e805b010404380690f2a00b4025857f06520ecc426879101dd012e4eb808700d200b41d485b900c2015c7c98c2d0096065a02bc08700d20e3476d870f00ae00b451e808900971704043806900c20e3476d870f00821e5401683670652167c421884d0fd21e441d6807506723a9c0fd80ad01c2012a044c32911e616a4075822880c30e3404380691db61c3c0208795005a0ea42dc89cb0a66022407b87d70e3a29bc3888061032e01e42e08041074e0d9c1948843109a1fa43c883ad076201d419c82710236074c0fd826904ce038457283571a21022627989c480f302ac7c4406980d200b203ac003024101861c6845280af05cc016404b9576012a022cf7f20163cf2016c02d008a267c02b89cb030e010404387950aae271447d83730afe021c4978825014a210c423888f0f3a1d743af870f1e7a26bc61680d480af15fc0c383b711f5011601683730aae15fc3ad8087133e015c02289cb08a2061c03085a90b7e21044218d7f111e1d743878f3d00ea3bf408b8f33130501d648c890d210a233a022c3730afe169c13f8843111e1d7c33a80451dfa046426740458082021c41681870089015e4cf802d06e6155c2bf875b010e015c4e58451030e01842d485bf1086211c447879d0eba1d7c3878f3d125e3bf408b89ad014a14ec06a4061938224944308efc80af15fc3ad8087008213d413f80751086223c0c38045076e045a022c3b7119d00b60168045133d00b62ad802d00ae2624124829d064a021c2cf877f079e1ef46bf89c70fd2210427885c1136214cc1ea845113963e3c4988f3d01c20dbc15e405780ae272c0c388fb0b560104043871700c2193427889af125e27144c38f3d1efe0dbc192829d0efe1c3c8044061908235fc3bf898680af14cc2e088411afe261c3bf8230805b01840018041010e1c5c016805680eb0e8c1c4815903fe20ac5a5808f05120bcc05082350c22074c000874b09fe2a5c1da832f079a3bea02bc28d065e285a00ec1ff074620ac537828b03fe0e8c415820303a600746ff82368083256c02080f500ae155c1b9807500f211444e5808901463e643cf8a12814715fc3ad80870a5a22844218847014e09d4447879d01921d7444088b28113034c45f40798f02231a03ac041030e010407a805706e615fc03c808900ea272c228841d054615fc04388250426210c051898e8113010407a805706e6155c2bf82a3132901e602080f500ae0dcc2bf875b00f21144151808880f3015c02080f50aae01e41b9857f0eb6021c2dc85a704fe090c4208a49133602244118fd10a0e023c1264079932a27041c9827900f22494724845080af010407a8057030e03643b588c90f02114407640d98082015c06c818701ea042c22881bd118d042e04385b90b4e1e0429988c30b8209ec05386b310823d3c253882300e219d411040ed9ed624c206cc04101ea015c0c385650766210c15780ec80af156c02b807513ae114420e80870082272c07a8f93185a1704423884d0f3a1e440938a490192263a03ac04101ea267c15d812680af16e40cc804101ea015c03a85a9041101d6043804101ea0e3434b8edb147a1c3c4e2857b01d613cc228841d021e15ec04385a90c9a081c109884300e2263c23784930999015e02080f500ae26844e389d50652042a02bc04101ea0abc06c80b70af614dc02b8451005a0a6403a899b021f0d9c1514075883e1704423884d0f3a1e4409389150d6609dc74582171981015e0758087094a10944d2853300ae15ec4ca833b1381015e299841f04fe210c4238845109a1f6c23788730f561e4409389951336245407584250992) (ReplayFast.packedGroup 6 0x349a093c4f9024d08d61b5865281b3175c2ea80d8844338cc1dc86391d9d086e3318014820b163c08241418b66050465c420d88060f42103c40307e1080e20989ae840310544d741d7882226ba02cc059135d074e29a89ae839f14bc4d741cb881a26ba0d5c409135d067620289ae832f105c4d740799bda01e20bcc5b302f104662cc8118807f00fc0cb4199a0de073a0c8c7690059032606486f683170d9c15c41638d4606420a4c06b060d051683c80a08287003423a41418b1e16cc41084a91b0a18fc27583fd000a088209ec329157904ee76884a9154904de29c89ae826712842bc412b8bae08ba02ec05d135d0476594833281731ea439e8e5b1e7e110c4b040af80be325423d852308822b62029c0b9023900c6769841903b2075c0298031015e3d540a540af80623b4c20c841b03b20522018c0531da6106420d81d903ae076c01880af184205140a38bdd02d23c142ff83d514f6025a018c03100a73b4c20c841b03b2190c0eb80530c1a03ac20080af10621f3a075c12b19ed02e605c80ea80633b4c20d81d9006202e4103403180c6185c7a9803107aa06943a7412f8ae615bc4c58515063d048e166895a823b03ac3f98139027a2f6a08cc71d0955031609e8799196102be05781470395030e54080c30272050c5f540c3991e31ec09e8bdc8143028421b89ae817304dc44c40af982a04fc5f540ad992e04641f3408b8ade12c405c801080f314246c8826480a30fbc4d7401980f20144238869b003226bc249808b005a06247fc8f828117090c02886970baa1dd203cc24300a211c423084730d2e00644d7849302b616dc03c8f4b0a861dd203cc693018a3e72028c0c300f2142400c89af09260e9c01685b5005201440c280ad0436080c75185d513fd01461d380af00a21f3c71a81d280f300644d78493074e0a3c32f86f90486047403c808b096a27ac1998140823b030c00c89af0cbe090c0cc8019135e150c2c8849302b6047421b822b08be262a08ec3f30b6e056c2c885430dca2ce421b887707ae117c28a80ee818b42dc6e840c3803226bc016865f0926175411740af95fe1fd4048409f8a8a00b2032c2011f39006601685d5005a030c24a818b066616d4147811d015a100c0be801900ca37ec7698eb10c7e1b9457281ab03dd019629280af0c6604ea00cc11d005a05f424a81890186062c1d38333055e056c04f828f015a100c12083fb13961d1409d81e103ce1b9c36e86510a6a019409780c502c6006475e8133033a1f143618fb10f46354a062c7450419030e091811d013a0e9c0ad802d0316179c04f87690312030c06288ac81870174061899d122601ec541879b0fed030e19386a1121609f40614123824604740be802d0baa0522095cc010182310a091c49500590476121811d074e056c1478123005a179c04f812a8247047414783a702b6048c199809f005a04ae2da84950312061457f87f501221832091c28f005a12540a5411d851e0e9c2db8ebb005a12542c8818b046e016c0918403062e04740ad814b0bce183411a865b025642dc2578579088600440d580270bba1b7413540bd817a33da121c18b005908de1d38ebb0246100c18b802d046a078436e8268846b12542ea813a84631b9c23c422f886a04ec4d741e5886207944d740fb81f626ba114c3c9135d07760358a2883ab0e1414d41b9824a3a9c2a98905202906be19681ae82df0f847ca416d8cfe1202055c2c5116a01ec48d406f836a30d2027c2d720d9007e11481e10606013c11a81d503ba02ac21b801f0aea0d7c85b860f07ae0f7423f806f025238b40dc406f823a3e54572806f012e00a60c4802c803f0c0c02780291bb600b40f080ab086a08bc11485150a3610dc00f8f5b0786063c3a88332803f07840558435045200a4181804f025238b46ed802d0a3608d40ec81dd03aa05b4562800f0b2a420c5288345003d05b6554816f012a05b4528861f1cb900a6016830303c202ac21a822f0452145428d8437031208c411b8b390126019c0144237845202ac0f08437086a146c28a8303045e00b4118804f046a075474c81dd046e001c0be801f005108de181804f046a077411481d5023a2b94306423187b216447ad846d09ca3e52117c15b1d6a2c4200fc4470cda007a0dcc0950c1902ae0f0822f0155036e1f3909107c902ae76980ab0452036c18183210372188c0c582308373036c11b81b902120c8439b824305ea1fbc3ff818b13f6263a121c30312ed036e11b8303009e08a40dc810901b61cdc4bc832105ea1fc43f787c30ffe090c1cc80d684870f0c4fd88e2846f0c0c027823503b208a411b8eb50252036c00780ab116606341998fd520e108de0168189115d08d611481e10606013c1908f9f0c86190409d80db0b6e147c25483c3046302ac0c4898d115e08c435f89a684630e444bc40db8252036c28f85b3015508be769813a8453142411481e1086a26ba114c1e10275088640286131d9e135422083e682570e9c095421b809a38d2109c96f138a1c544eb420992d2274438a89be840f3d5407541fb874e27aa036c06d06c507e619789fc83a70a2c6ea41bd840a3e2c03782651b5236ac22a41b5836a050c09c8bcc836b30bc09e8bca8307060c49e41978c52140a0c3cc41186204e461b41838be200bc6c241798a7e188c80c8cb882e7)) (q (ReplayFast.packedGroup 6 0xe8c0ac81ff0f161c5c1c4882b1fe2290422682870702012403c85470c42294c2ea85ed009a18c407d4079805a06b4520844d1fe21c5c14383890ed21d540ac81ff074620ac10d807911220c6c11e8179071203da11ec1e70c6208f207bc02d01ee28220bcc02d071201d40f380f78bae00b40f280f701590126016838900920ed42ef8a530c9e05e2126c5d70519092e2ea802c81f710cc07d42498bae00b2122c18d002e1e543b9423b805a1754095c12b0059086e01685b30a7e0772108c49b0531083628481e48417000c330420997fa34040cb824f20f2340a0efc1ef110e08ba0e0c00519b506fe0a583bd01d506ee0268dee831b063401641ab951a30820d1ca41038e00420cfc76d005904f625882e8826b35d440788b6826730747d581971ac104c65c38b8d032e2832068c5d303c903361ca83c6818b11ec02f84791e7e110406682e8817f0e645584089826a30e2041c393027900fe0d98dc0807301b409940238046216c6e287c70f0e083201ac34b06920d140f782bf03e500962c884e4802b344c68d82031801000e30486050cb6197411d801503be3b4c05f819d0376226c01286cd0baa000a012c24918350056305823b04a200d430486050c0e196c32e85e1002a347c69a8d6319d600947b987c50d8600e47588c6d1b5200fa01cc23b0c0a0054304865d0375005632d8da90c1608ec12880350c12181c32e85e10bde00e4758907907fa3dc413f84f5002a020c044803f18ca31bc14f8c58811333846778bf719da327c1018ce9026233c431282ef0d0500fe01f8c1b1a423cec1018d670262356a041cce31a6e00fc63340158fa61f1c0d080c50fa61f1c0cf820b03422bb40418d2319c230046908c651956080c331824b002a346c0988d2481070acc37a8c4f192205a47fc40398c1600d430486070cba00e43e987c7011100e601a86090cba034401c808281a30a045fb4039833a068c6078d4900723cec31481c104d63cdc17380d11969068e0ce8047107a30ec73982e704d61d1c2888beb035632c2068c5110e8d03164d98d12817f0a8c67d408984a209fc1428f730107344c68a81ab180101661a28bc0809718b41264035806a175c10d80358412078430586090c0a196c32e825104fe00d40dd80d10f8a1b0c02c4035809602fc30485cb006a020c6034035806a197402e4035809602fc3058251041218143038c19183a2f7410882b7098e068c01a802c8097182c304827f04a208240f086050c0e196c32e85e50bde031402581bf1832305406884bd0f9a381c1e9803500060a0c1e18088837f03140ce820319d2356406887c50d863ec46ad8d6f18d220dc3a982e70c5a368c6af40c5833a34c469a8c0719c6034410887c50d863ec469b8d6f18ce1d4c31681371a76222c062419d833a34c460381cb1a5506760ce82030356350a0cecc0f033a305205fc2450c160944104860904fe197430281bb01a21f1436180be83770a5c69a40bf84120784304865b0cba016605f865d0cb6182410481e100b20a047d8824916f609040df81bb0c5a0b9c132826a8503338c0d58ce484cb17947d88da304930a4469b40bf980e303c5fb80bf0f4609045bd42458cba136c2e5860b0c1209fc128820903c2181432d865d0bc20914224847920f20ff409882490bde000c2a784b70502067c3e68e0707a6301c6718cb105fa34ea124c8210491091632e801b048a07a418c42458cba178c2f0829c841318240f4865d047609946808cfb0c0e342415185cb194a17bc32d860503c234142f081311d62342c44d82088477197432d8edc8437196c793420999be091410d8d068243262c614404b983a080c6ae4035889207840f4860b0c0a196c32e849b04a2012c105847f061e08ec01a87c50d86048410482ad056202fc5bd881f002e0dfc1c183328563178c2f0907907fa3dc40058447059e3d4c06142ad8c12178c2f082651a022ff40d58cfd053b41e41fe9093059d082632e865b03d2078402581210476112424d85e10b2a163c39983fd0546197432d84490936181c30485e103d208ec39983fd050a182c128820b006a1f1436181e10c0a02fc5bd881f070609cc1d08208817f02fc6078bf71e12306a05fc1ab05223ec4672404b8c16112424d82510c12181430385e1017e112c025876d13ca21ac04b8345069236a461f826706a5012e224849b04520a74025821105472ff40d58cfc8097112424d804b0be2272c028805d181d0a7675883fd1f4a183205fcd0518320a5c75880bf18d90a5e6a381ab1831088e26f822304ef178413b800b07f908de050829708f105d64478175046d0a6e64682b71a950a666898c010402347214bcdc70cd20d52148c1ab1a910a362ea80a0851705944c842859a9630740d58d3880db01b42bc427f84a241cc0128c0684ef178c1ef844684eb12442a283d5014107de150842b038a07dc7d48ccb1b0509ce1a2844e8367125c01640b18b1e06cc6c2401980c602cc00c80b084db11c4136426f98922f3c0cb8c4a84db1b9c05041d7988a312c0eb8c4884d734ec6a681ab183d09a6134827d04f223fa134c90f04ea25120eec58f095232e40ee857884130824141869084cb2ff41018cfa849f2ff40e58cfc840f32ec103424d906a0bc47a2424982d23bfa123c00507d108de3bb889e824f21240938d1709fa) (ReplayFast.packedGroup 6 0x212072c0a101ca08ba020c14b0081061e45d8993138624844da8681129d02ae04b80ab04d2061a044c58d0b1222e2037c1b500de02245e84223872a23ea101c26f12e63eac0cb84fb01762faa0e5cc49188e072c5e7419581ba11ea06ac14b01a9048608c818481b7110422185ed07ee0042062c6690d5501e6199873d1bf1012e1eb817080430084124804b0396092c6ac4021804209246a3404b84923062010c0210492092c60c82031ab100ce49f814b0446036c003800507fa17ec2f083e309aa060a010c19500ba303450d8079184630640108c271ae22f8406280dd08ae012c0198229029615e428a813917dd031630989f707ce001c002893f0bf60312010cc191436065401080330a32012c31f8c2904460ff400280da8097037422b8120804301e46118c191436065437e802101ba115c7698bf9045213d40a585790a2a012c5f742299396085427d8bee8043286c0ca8e0917e6240425b802117c224fc0a5822280f301e460c422384463912106c0751d6107061fd83f90bc2091a0ddc9050375012e37e804a826340b419940e581ca07046fd40e581ca24fc00d84a90296049c098857904ee0f9c26f80050419039671e83e307ca1784072822e844308a409b8d30843f074c0288d4283b72abc0ed40858bda29bc042421b8296145c38482e10cde057c70942119faa04ea106c127020a04c40038a5a83eb0a54018415f81ba057c6ce41c989520722018c1f3006207d20cbcc6b032e2f4a062c14b09a900b6062802c804b0094016420b846e00b20bac175005907ae110802c83cb421c01641dd84ea00b206cc0d90059076e174802c820b041401641c99c6600b20e3c1dd005902c6058802c8283050401641c39c3600b206dc0db0059060e0c1802c837f1ddc01641bd922e00b20ddc821005906ce235802c8347188c01641938be200b20c4cd85005905e6841802c82e33abc016414b8b6600b209ec53f005904b62a1802c824f163c01641198b6a00b2087c76f0059040e248802c81f7173c01640f78b9200b207ac595005903b62c9802c81bb164401640d1805a258409e40ad8e0e070a043c2eb005901d62f083e880a71d643aa8f80809300b40248595148207140e380870f2a014c2d980ad1d1a17ac3ab80d100ea14fc0ab810280eb00b402481c7038a06240438053015a3a340688ddb095e07247ea828714820ba406e8075020600c42f840dd805a01240e2808700a602b474687570bd616cc3ca859502ad034601687570bd616cc3ca83890b2a420c0ab86a4815b00b402985b3010e1e5402481c7038a29041c48189015a034484186a50962147c06e802d03920a1c6ff847f0c923b4c24b8ad281bb00b41c490830d4a16cc2ca85eb0eae055a068c02d0b66376c08740ad805a014c04387690092071c52083890a7e03443978fef0d4a040c8414053805a021c3ca8049050e07140c683890312014c51581db03b202b42e980ed041902b62f38119037e06cc4444053805a01240438f510312071409681c7031a0e2435280ad0666014a056c02d0ed202b4068c1c9050e37fc72e81db103e00b453785d10df102b625982ab0e1a095406f40539d6e014a043c02d0092071c14381c5148206341c481ff031205642f38333015a03442b7857106c6097410f84b1010d03460168189031a0a1c02481c50392071c52080dd0e8a06a407a81930a7e150c1f4820b01a103d60168049038a06240c68287038e072406e8e8d0eae1d142d985eb0b2a03d42908ddb02522d2c0ab40f5809207143a2818d050e02b419981c70712147407d8249061a08b40ed80a081bb00b419985e7071203740968ddb025216cc8418b4b01ea147c07d80f70ee503ee0188f1103e903de0168755169616cc2ca82c30a8e055a07ac02d0a7e150c28785d31b9a082c0f240dd805a021c2d985230a52150c56340ad805a01240e2818d0666179c0e481c7050e0e240ff81890b2a05641a7835b01ba0c240568a971dd2068c3528171037a208403585090b8a03ea056c02d050e0e240c4908316961a941558743010e16cc29188210ba6150c093820b0531021e07a89ca809301240c6833301ee021c32f818d015a1dca043c02d0092063419980f7050e02b41c481ff0312021c55a82671b0e1b9c0a54087805a0124125818d0666014c143838921062ad40434163805a16cc2ca815905d206ec2bc410f821e148a0a5ceb71b41049e581866f1cb904662f380fa81eb04b44cf89d308d20a0c65140ad849600b40568049031a0ccc2f38717071206242ca815901f616cc07a83ab14820a1c0f581270296188c25486330e863f5408c886510d604a40058162829700b42d983891d1e420c11987f91f9a28fa093c02d0b6604f40298cb9020503ee4e5812d0e8a049a07ac02d0b661d542ca815901f61884311908701ea002c6f140ad805a01240c683330ed202b478880f6815b01240c68333015a18d407b40ad815a01240c68717049606b4520828708420ccc2f3817908ce052a0bcc02d0eaa16542d983f502f2151c0ab8a52835b09340164179805a16cc3aa859502b2116c25481191f1e15e42f684451bad03de14381f2815b00b4024818d0666179c38b8769015a03dc185821081ef00b405683330bce1da431a8210815b00b41c48621140a02b203cc5d3005901260168245035a))) (q (q (ReplayFast.packedGroup 6 0x28401883330036077c00082d1034a00847ad8515021e1074245402b821e107200ac0030eae04b423f400b821e063c753824b021e000c32f8249045e02840188333002a00840f7801f0016077a010c2d305a20624337401b849609241d3800b13d6007c7b7401581ee0924001865f049602840c1810f145e03c403981b507ae01942f68159004a07ec77040138eaa1e0a006c48501c6388a005c0f70fb90016001865f03e600d416883311c55000e087805d000a000c0c7824b00160924006860d02fa06ec07a400d81ee000c0c7824b01f6006c517800b0492003461081d313963a9c254857900ce004c0c981ad0cae0842009c0f700563d6c049400d8496000c0c7817d030206ec02889cb03a607546084005800a2712001c00500062712005c005078a0a3c005818f0006003447882710299003647883950235002e379823b0de6092c0058029052a0fec10a8c290cca3fe44e582490405002e01482950016025c7fc80f7078a28bc12586f3003604ac0d68f5b07fa00ac2548074801703dc01483c5145e0a3c14a80050492002c0098127027a12a40c8894b0dc61bb4379800d041615d40dc80210232148c016814102be035431f874302861bec15781331f5609bc2fc81970176306c60b861d0cc61c6a009c02900260a54124824b0dda1bcc0eb84791ae9004e14a800504920b5c12586ed0de60084128826f042e2492006c249027a1bcc072400b8de608ea002c00500260924125819c800b004c124800504960512002c0050016195c02784b7049237ec7b88eb11dfe1ccc03b84d2800b03dc009800b0cb6013c25b824901ba37ec7b8800d000a3bfc019847914d6070c7fc857701b60a540c8810f0496063c29180b9009a372402c8a9303ce179c00a40338dce002a009c00b096e40f40028dfb0026042401980511396073c06c40338026013c25b800b2086043c0c7817d049200cc03bc1e90c1900ce07b84b7001638f4027903d0026043c0c781250066064432b865b216e28bc032802f000a0024124821b0496021a019c10f0666179c0194013821e12dc0058e3d2086004c039c24908821a240ca401381ee013c0c784b7001640f4017904305ae195c1248df900ee0a9400982db05c20d147678703030a14a47e7824b00a2272c14780c0802712dc005903d000a001c821824903d2078400980b30c19004e25b800b1c7a40f4053802f0026410c16b804f0482092402e825104922fac5e78bdd181e2fdc5fe80cf19a2083c039889e80ef002c6fc804f031e12dc821824900ee07a40f08333074a0aa418f8079049601444e580c1839608240e780c1182101de07b804f031e12dc005903d0066179c1d282a9030a27f47e74033896e002c81e9043049203ac7dc828f1f9d002e11d8ed3096e06b416b807703e2013c0c7801b145e07040f7828f001617841f48fcf1d4e0ccc157802b005e004c019844904921b240c886e30dda092c0108f3904a209bc2fe81a1042e1f24434822d0d0a31ba005c04f031e12dc16b83fd1d62002c0028eff1d4e201409889ea809f0644027818d831a267a0b2c32d03ed00b606e802c8047180c0114141827a0502096c12d14e1040e0818164806f0e8c01b4119895204620ddc1bb026d020e1b38082820b15c408240d3851e034a0adc0dd0431011e023815a81a3003c06841b9827a06e20c1c12d1f3d05a632f8bbe81e3197c7cb409f813e03c20acc2490df104ee09e81c8826f04f40f2412f8d3605c2082c55f025d013e027827d04f204dc082805d12fe05641c2813b1372278c4974159920e012449b404f809e04140a6c05d02d5013e082805d000600a4478813702b225fc46d8385027623b4014800311e205a446585cd10021e7413e88cd026e01740c181bd02f203840a683210a021564150804e837b01740de41838052000c478816911961734400879d0ffa223c13e805d030606f603880ca830700a412484790cea217c47c4169800600a44788249052a0e2409d88ed1052403416b82248277000c1248449037a04ea0acc029031a239a09dc24b044104160c68029020a04ec4734037838a0e140d8832d054200dc7858960827700a41114105831a0e544cf40038496000c02e824901eb272c0e98c14800709240c88003039202840c981690275000e07a84a9000605a40158104800703d412480e501ea0644001813b030503d607b824902b203d4254894b003601740c6824504620f7c1f08f5b015e2bbc2f38333180108c612481c9014205a4118424584920644136869b08ba082a09dc0f7027a2bbc3ea813a847b275c4e281af1b4e25ba11bc9c50d7e231a119cc33185e04fc61a41118492030a076c0ed0eaa12a40888192841b1bb4018404d9ee237ec026812083ab08543328120810b15bc042417b81ea07520b7c9a1051626520afcfcf1ffe071c10641198232057c0b7408d8b6202340bd40958aea15dc2b78f5b012a00ac4f6422d826609bc7d580bb154d081e48a8925112a227a0aec02911f502be06e84e508f62584057873f1e7d02b60ae8dff0d2a1a2c056415b8c5e081a036c2fb00d9009e013906901210446307811902b615e4236811083470284018822e80a301444e540878346021c821805e845303742f68441043106d685b83d70035052e5448bdc807b17dc01e407b925e01ec4634085895e) (ReplayFast.packedGroup 6 0xa546ba828f04e2043c00c400b800a0004147829504e2043c008802900120c9c6ba800b003306644bd81671155002e07b8001052a00a4004809709520a3c0878a2f049603ec75381250016042c4ef813f14610046002832106da0004147829504e200b40c8810f031e0b5400c83af0ffa0c9c194888f130e0cdc07c8aef05420e1409d801b05b5001600080050021006600086ed005a000c04f8226802309c4147808d11f5001600086ed051e00b41248029000a00240088ea7002b3d04012800c800b00a40008005051e0a5404b801500223a9c7ff8fcf01fe35d40104015800209c41d887fd052a06fc0ba88b8800b000413883b10ffa1e7c14a8109000a00a40be8ea7002205d400481348023043c1478199046d003e2c68585117d002637682950496000c32f824903662e542218b3901210016000827107621fec6bf828f05aa035c47d4001800a00043e780f7001e00a400484a9000200141258003026e0d441158162801f03dc00484a9000200140878a2f0006063c0be813706a20fcc1158fd50e86042c79e85eb2001002607b800f000a00b4000800900321f3c0878a2f0496000c32f8249030608bc050803101e206d41eb833300ca08a40ac802500be3b841528263063a004416080de801f0024002802d0002006403987cf0496043c001865f02d204bc01d81db023a07d2004c001000a1f3c016824b0006197c124800911a600fa004c00500021f3c12580030cbe092400482610072076a004c001000a1f3c0878a2f0496000c32f824902b200cc1f980a1041a00d4307833304ae097485b82c1018500060028009001600340038063003e0734017800f005a380405a8033005200042578513002a35d46ff8ab3047207640f14015801200140068007002a018c00780b5005203fc7008021849601ba000c0f7000a0024006800f002a001c05a802901fe3804005801f021e28bc12580fb0af2148c1ad834d00020c1416d802a802b03dc0028009001600340038063003e0734017810f145e03ec001865f095200842bc8015032602640298158805f03dc0878a2f049603ec00180b902b5007e0028009016a0014004800d00c6002c12580030cbe092400f84a9095e00bc01fc0330073028401ac3bb000500ce12580030cbe04aa017c0030cbe0924012815b0db2053a015c005001a003c00380fd0496044200fc0f700520014004800d001e001c0c0817d036203f4031800b021e28bc12580fb0322000c2bc85210a461d5c15a84bf07e602c40ad8d750156277c51684c114b9003601680b2801700b403580b28013001401681c5001a01ac004800b0021002607b800d0aea15bc0e283a3000a00b41258191021e000c32f82490012034455d811f054e0fcc0708523036227f46f781490e7a0c8401484491f3a11042f6810102b2012c25b825b00e22a5c1b288c7020605840b789710f6608d43f583390089003607b81c501f6000c32f800d14a200040f7400d838a0e8c002802d021e092c001865f0492002c0088ae5040a063c13386d90d7600ac11f80a1000a018c124802505ce13d40c880030cbe0084309866f1f4e07b41968ee702a20944484829b008e084c677400b8496000c32f8249000e28cc050400581ee043c517824b01f6000c32f8249000a003400583a3038a094c1ab835f0af2041421a400b8496000c32f82490142001402d801f0db20034015800307ae03dc002805b003e1b64006802b0c26000c1ee80210352002c016824b021e197c337802f001e12c4838851f066600c2017c00500b6003400f86d90056000c1ee800b005200b4125810f049204a400888511d6e06ac6108beb0272052a015c0f7021e28bc07d808501dd008607b810f145e03ec00183db095203ba006c0f7000a007c35c800b005200b412580fb021e000c32f856f0aea00bc019802b088e055c0038129001a148c01083eb006207ac07c8332806703dc2ba856f000a007c005810f145e092c07d81910006197c124803707460714129827306ae00e40ee872f0f522ddc537402f81ee15d42b780050016092c001865f049210b43158521005e00dc2268a211d4900be07b8575000a007c35c805b001600a4016824b01f600ac0ab8040805b092c001865f04920fd4117402b8006197c002800b1f121e5400f824b049200ac050810f0006197c66683d907ae05ec0db8fec80573e242ba810f0492097c12c80f30666179c0108ccd01790086125803f0005007e002800b0496000c32f824902b2028407b805b021e28bc07d860f216e019400f8579095212bc1f58b0301a600bc1a28178803f064430f80c503a2012200dc0f70002043c51780fb012a29442bc89e7095219ba006c24b025206a479f400581ee002c12580fb0006197c1248183045e02841fa8031000a0e2400d801f02fe07bc0ef830505f21edc55f8ed1019202b40068178803f03dc00583890036000c32f824b049208bc050803107ea043c51781a703b2185c08e8abf0226022c291401b81ee000c32f824b049208bc0508031021e28bc07d8515003e07bc7f2811d00020bfc0368960800b03dc001865f0496092411780a10062002c014810f145e03ec00d8515003e07bc0008a21004215e422f80048037092c124810f0056122c75b860c801703dc0878a2f0496000c32f8249031e3a9c0058b39045e)) (q (ReplayFast.packedGroup 5 0xe54007800b000e0a0c008816b104e023c38b8147016a3eaa008c00500aa24ba007c00507520022006c1d300ba3052005c00b130e001c47d8005050602940a9400b91f600141ca89b9001a001c365800f0752063c005892d002e02a44ac400f800a001c14188fb001e25941b380a2801f001447d8395000e186c463800f11f60014024896f0106256a007c005001e23b446582230019003e002800f00aa2472007c005072a24bc006c007000a0a0c1b490810cfe01fc3fe88010fb6206c3ce8873043a010c08380cb02da171c1a081fd0bea080430e8de910b6008c6e287c71e86055401e87130315002e00589cb0eaa00dc00380a912b5002e005810d1372001482e87bd08de001c08a85af019a27144978583022d002e00285f312dd000600080ec801300043b940078002274a002c00113a606340c788fb000a02942d888c70012067c0034009800202d4091895b016e09ec293400781ee275c54589b906fe07fc1448da50f7a298c0bb80bf139604244c38ff503f2113411e82a706b20d6c12581c6800b231c497880b033e275a001c249043d000600380011396002c0018029000a0034497827d04460ffc47d4005800600a4003800506da00044e58321087e23ea001c003002a026c0034003800600540078005000e092c08788c70b1a040c00483210cee081a004c01100320024003824b052633e2008c00900160cb40084019802a003c00280011396092c0018531138a040c4634015801606940048005000e231c0d783791406261a007c00500ae001a004c005052a0a3c00a800901120062004c015051e0a540028009001e00666bc8006802b0a3c1388007000a0db400089cb00520b541d787fb1afe276c47d40118496000c32f82490345003618a80028017001c002836d0002272c006843f02ba002a006c559000d002e00580050496000c463896f1b4e040c4e2400b800a001c0c880890022256c00589b9118e21bc39d892f07220032008c005000e0e4c00886c5118d0046003896713de22a2006c017130d002e00280070322259c454871900c20e4400b895e80030004003c10f133d000600080058322275a000c001051e09c41b6800505aa0ebc3fd8d7f051e0b5457b88fa800b002c002832106da0004147829504e2043c0148007001e003475381990bce0ebc75c87fd0e1e1e7c3ed801100e2009c40782e1113e066c45240118006000400680290dda00b41248171004a0f645ad89eb068a2804463400d80021bb4147802d04920052003c029001600141908001051e0a541258191021e025c19381871aea00447538125074a0034555800701fe231c07482328023) (ReplayFast.packedGroup 3 0x50486267c0038005048600240028029001e002c1418755000601ec497866b12de0e1c00880e101d227147d087270002092c12489cb09de0f54006401186d6001400e87b50f3e1e743fe80c713f60ebc25c809d130e0e3c4ad81211d4e0592001c005001e002c14186a3110a092c124870f002225bc19480e70cd622540348071138a261c23c8723149e0e9405783d513960754001401187161a8c4a989c50b0e03a40b981a51cba256a007c00b050600144dc861b151602044f7807d0722275c497895b0cd6261c0ff801312dd002e0028029118d001600283a9031e23ec124824b000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28697 : (runProg 6 (evenMask 217) (s28697,get4 s28697 0) p28697).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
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
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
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
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5883 := (m.poolC false [6] [12, 60] 1 0 (by decide))
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5910 := (m.poolC false [27] [12, 60] 0 1 (by decide))
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [43] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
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
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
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
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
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
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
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
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h12 h40 h60 h63 h64 h68 h72 h76 h80 h84 h103 h124 h127 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4725 u60 60) u63 63) u124 124) u127 127)
  have u81 := (R (R (R (R Z4726 u60 60) u63 63) u124 124) u127 127)
  have u33 := (R (R (R (R Z4727 u60 60) u63 63) u124 124) u127 127)
  have u97 := (R (R (R (R Z4728 u60 60) u63 63) u124 124) u127 127)
  have u39 := (R (R (R (R (R Z5836 u60 60) u63 63) u103 103) u124 124) u127 127)
  have good : Claims4 f s28697 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3617,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u93 Z1076 93),(R Z5986 u68 68),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R (R Z1817 u97 97) u103 103),(R (R Z6831 u40 40) u68 68),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,(R u49 Z2531 49)⟩,⟨⟨Z267,Z3854,Z267,Z267⟩,⟨(R u8 Z1217 8),(R Z6140 u40 40),(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R u39 Z1989 39),Z7227,(R u39 Z1989 39),(R u39 Z1989 39)⟩,Z2754⟩,⟨⟨(R Z508 u76 76),Z5427,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨Z1393,Z6416,Z1393,Z1393⟩,⟨Z2217,(R Z7660 u40 40),Z2217,Z2217⟩,(R u113 Z2921 113)⟩,⟨⟨(R u80 Z758 80),(R (R Z5702 u60 60) u124 124),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1529 93),Z6594,(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u45 Z2333 45),Z3320⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3679,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1121,(R Z6018 u68 68),Z1121,Z1121⟩,⟨Z1850,(R Z6863 u68 68),Z1850,Z1850⟩,(R u49 Z2578 49)⟩,⟨⟨(R u8 Z306 8),(R (R Z5101 u63 63) u127 127),(R u8 Z306 8),(R u8 Z306 8)⟩,⟨(R u93 Z1281 93),Z6192,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2082 u72 72),Z7325,(R Z2082 u72 72),(R Z2082 u72 72)⟩,Z2779⟩,⟨⟨Z555,(R (R Z5491 u60 60) u124 124),Z555,Z555⟩,⟨Z1413,(R Z6462 u40 40),Z1413,Z1413⟩,⟨Z2237,(R Z7708 u40 40),Z2237,Z2237⟩,Z2982⟩,⟨⟨(R (R Z907 u17 17) u20 20),(R (R Z5752 u63 63) u127 127),(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,⟨(R u93 Z1582 93),Z6636,(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u109 Z2365 109),Z3399⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3758,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1148,Z6062,Z1148,Z1148⟩,⟨(R u109 Z1905 109),Z6975,(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u113 Z2616 113)⟩,⟨⟨(R u8 Z365 8),(R (R Z5182 u63 63) u127 127),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1336,Z6250,Z1336,Z1336⟩,⟨Z2152,Z7508,Z2152,Z2152⟩,(R Z2836 u103 103)⟩,⟨⟨(R u12 Z579 12),Z5530,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u29 Z1477 29),(R Z6504 u40 40),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2270,Z7761,Z2270,Z2270⟩,(R (R Z3046 u124 124) u127 127)⟩,⟨⟨(R (R Z960 u17 17) u20 20),(R (R Z5849 u63 63) u127 127),(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,⟨(R u128 Z1650 128),Z6684,(R u128 Z1650 128),(R u128 Z1650 128)⟩,(R (R (R Z2460 u16 16) u40 40) u64 64),Z3464⟩⟩,⟨⟨⟨Z218,Z3799,Z218,Z218⟩,⟨Z1193,Z6096,Z1193,Z1193⟩,⟨Z1960,Z7111,Z1960,Z1960⟩,(R Z2675 u124 124)⟩,⟨⟨Z459,(R (R Z5257 u63 63) u127 127),Z459,Z459⟩,⟨Z1357,Z6356,Z1357,Z1357⟩,⟨Z2178,(R Z7580 u40 40),Z2178,Z2178⟩,(R u128 Z2874 128)⟩,⟨⟨(R Z692 u16 16),(R (R Z5605 u60 60) u124 124),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1498 93),Z6550,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2315 109),(R Z7805 u40 40),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3183⟩,⟨⟨(R u84 Z1024 84),Z5910,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1756,(R Z6759 u68 68),Z1756,Z1756⟩,(R u113 Z2506 113),Z3540⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3632,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1091 u81 81),(R Z5994 u68 68),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1822,(R Z6841 u68 68),Z1822,Z1822⟩,(R u113 Z2551 113)⟩,⟨⟨Z290,Z3861,Z290,Z290⟩,⟨Z1229,Z6148,Z1229,Z1229⟩,⟨(R (R u39 Z1999 39) u40 40),Z7241,(R (R u39 Z1999 39) u40 40),(R (R u39 Z1999 39) u40 40)⟩,Z2763⟩,⟨⟨Z512,(R (R Z5442 u63 63) u127 127),Z512,Z512⟩,⟨Z1400,Z6428,Z1400,Z1400⟩,⟨Z2221,(R Z7664 u40 40),Z2221,Z2221⟩,(R u113 Z2934 113)⟩,⟨⟨(R u80 Z807 80),(R (R Z5707 u63 63) u127 127),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u93 Z1534 93),(R Z6603 u40 40),(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u45 Z2337 45),Z3331⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3688,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1133,Z6030,Z1133,Z1133⟩,⟨Z1858,(R Z6876 u68 68),Z1858,Z1858⟩,(R u49 Z2588 49)⟩,⟨⟨(R u39 Z320 39),(R (R Z5126 u63 63) u127 127),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨(R u93 Z1293 93),(R Z6202 u40 40),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2110 109),Z7344,(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z2783⟩,⟨⟨(R Z559 u76 76),(R (R Z5503 u60 60) u124 124),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u12 Z1425 12),Z6470,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨Z2241,Z7725,Z2241,Z2241⟩,Z2992⟩,⟨⟨(R u84 Z922 84),(R (R Z5776 u60 60) u124 124),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1606,Z6654,Z1606,Z1606⟩,(R u45 (R u39 Z2384 39) 45),Z3432⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3762,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1158,(R Z6070 u40 40),Z1158,Z1158⟩,⟨Z1924,(R Z7009 u40 40),Z1924,Z1924⟩,(R Z2649 u60 60)⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u40 40),(R (R Z5192 u63 63) u127 127),(R (R (R u8 Z378 8) u16 16) u40 40),(R (R (R u8 Z378 8) u16 16) u40 40)⟩,⟨Z1343,Z6260,Z1343,Z1343⟩,⟨Z2158,Z7532,Z2158,Z2158⟩,Z2840⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R (R Z5541 u63 63) u127 127),(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u93 Z1486 93),Z6516,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R Z2291 u76 76) u124 124),(R Z7772 u40 40),(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,(R (R Z3050 u124 124) u127 127)⟩,⟨⟨(R u84 Z969 84),(R (R Z5859 u63 63) u127 127),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1723,Z6704,Z1723,Z1723⟩,(R u128 (R u80 Z2471 80) 128),Z3491⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3813,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1197,Z6114,Z1197,Z1197⟩,⟨Z1965,(R Z7145 u40 40),Z1965,Z1965⟩,(R u113 Z2713 113)⟩,⟨⟨(R u12 Z472 12),(R (R Z5274 u60 60) u124 124),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1362,Z6368,Z1362,Z1362⟩,⟨Z2183,(R Z7605 u40 40),Z2183,Z2183⟩,Z2878⟩,⟨⟨(R u80 Z708 80),(R (R Z5647 u60 60) u124 124),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u29 Z1502 29),Z6560,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2319 109),Z7825,(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u128 Z3304 128)⟩,⟨⟨(R u84 Z1033 84),(R Z5954 u68 68),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨(R Z1762 u97 97),(R Z6770 u68 68),(R Z1762 u97 97),(R Z1762 u97 97)⟩,(R u113 Z2512 113),Z3564⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3642,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1108,(R Z6002 u68 68),Z1108,Z1108⟩,⟨Z1832,(R Z6849 u68 68),Z1832,Z1832⟩,(R u113 Z2555 113)⟩,⟨⟨(R Z294 u72 72),Z3875,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1236,Z6160,Z1236,Z1236⟩,⟨Z2067,(R Z7269 u40 40),Z2067,Z2067⟩,Z2770⟩,⟨⟨(R u12 Z517 12),Z5460,(R u12 Z517 12),(R u12 Z517 12)⟩,⟨Z1404,Z6442,Z1404,Z1404⟩,⟨Z2225,Z7680,Z2225,Z2225⟩,Z2952⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),(R (R Z5724 u63 63) u127 127),(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R u29 Z1554 29),(R Z6610 u40 40),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u109 Z2357 109),Z3339⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3719,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1139,Z6040,Z1139,Z1139⟩,⟨(R Z1867 u68 68),Z6905,(R Z1867 u68 68),(R Z1867 u68 68)⟩,(R u113 Z2602 113)⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z5155,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1321,Z6214,Z1321,Z1321⟩,⟨(R u109 Z2122 109),(R Z7354 u40 40),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z2794⟩,⟨⟨(R Z563 u76 76),(R (R Z5508 u63 63) u127 127),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u84 Z1450 84),Z6478,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u12 Z2246 12),(R Z7741 u40 40),(R u12 Z2246 12),(R u12 Z2246 12)⟩,(R Z2996 u124 124)⟩,⟨⟨Z926,(R (R Z5788 u63 63) u127 127),Z926,Z926⟩,⟨(R (R Z1631 u16 16) u64 64),Z6668,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,(R u45 (R u39 Z2397 39) 45),Z3452⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3767,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1180,Z6080,Z1180,Z1180⟩,⟨(R Z1947 u40 40),(R Z7014 u40 40),(R Z1947 u40 40),(R Z1947 u40 40)⟩,(R (R Z2653 u20 20) u60 60)⟩,⟨⟨Z429,Z5222,Z429,Z429⟩,⟨Z1347,Z6272,Z1347,Z1347⟩,⟨Z2164,(R Z7541 u40 40),Z2164,Z2164⟩,Z2853⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z5571 u63 63) u127 127),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1490 93),Z6528,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2297 45),Z7777,(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R u45 (R u29 Z3124 29) 45)⟩,⟨⟨Z979,(R (R Z5869 u60 60) u124 124),Z979,Z979⟩,⟨(R Z1736 u33 33),(R Z6724 u68 68),(R Z1736 u33 33),(R Z1736 u33 33)⟩,(R u128 Z2478 128),Z3498⟩⟩,⟨⟨⟨Z247,Z3827,Z247,Z247⟩,⟨Z1201,Z6124,Z1201,Z1201⟩,⟨Z1969,(R Z7150 u40 40),Z1969,Z1969⟩,(R u113 Z2726 113)⟩,⟨⟨Z492,(R (R Z5295 u60 60) u124 124),Z492,Z492⟩,⟨Z1380,Z6384,Z1380,Z1380⟩,⟨Z2187,(R Z7610 u40 40),Z2187,Z2187⟩,(R u128 Z2883 128)⟩,⟨⟨Z722,(R (R Z5652 u63 63) u127 127),Z722,Z722⟩,⟨(R u29 Z1506 29),Z6574,(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u109 Z2323 109),(R u128 (R (R Z3311 u124 124) u127 127) 128)⟩,⟨⟨(R u84 (R Z1039 u68 68) 84),(R Z5962 u68 68),(R u84 (R Z1039 u68 68) 84),(R u84 (R Z1039 u68 68) 84)⟩,⟨(R Z1789 u33 33),(R (R Z6798 u40 40) u68 68),(R Z1789 u33 33),(R Z1789 u33 33)⟩,(R u49 Z2523 49),Z3578⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3671,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1116,(R Z6010 u68 68),Z1116,Z1116⟩,⟨Z1845,(R (R Z6858 u40 40) u68 68),Z1845,Z1845⟩,Z2574⟩,⟨⟨Z298,Z3879,Z298,Z298⟩,⟨(R Z1251 u72 72),Z6180,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R (R Z2078 u72 72) u103 103),Z7313,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,Z2775⟩,⟨⟨Z531,(R (R Z5472 u63 63) u127 127),Z531,Z531⟩,⟨Z1409,Z6454,Z1409,Z1409⟩,⟨Z2232,Z7703,Z2232,Z2232⟩,(R Z2968 u60 60)⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),(R (R Z5747 u60 60) u124 124),(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u29 Z1565 29),(R Z6620 u40 40),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u109 Z2361 109),Z3368⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3737,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1144,Z6054,Z1144,Z1144⟩,⟨Z1871,Z6925,Z1871,Z1871⟩,(R u113 Z2612 113)⟩,⟨⟨(R Z352 u103 103),(R (R Z5164 u63 63) u127 127),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1328,Z6228,Z1328,Z1328⟩,⟨Z2144,Z7390,Z2144,Z2144⟩,Z2817⟩,⟨⟨(R u12 Z569 12),Z5519,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u29 Z1473 29),Z6494,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u12 Z2257 12),(R Z7745 u40 40),(R u12 Z2257 12),(R u12 Z2257 12)⟩,(R (R Z3021 u60 60) u63 63)⟩,⟨⟨Z936,(R (R (R (R Z5815 u60 60) u63 63) u124 124) u127 127),Z936,Z936⟩,⟨(R u80 Z1644 80),Z6680,(R u80 Z1644 80),(R u80 Z1644 80)⟩,Z2435,Z3458⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3793,(R u12 Z150 12),(R u12 Z150 12)⟩,⟨Z1187,Z6088,Z1187,Z1187⟩,⟨Z1953,(R Z7060 u40 40),Z1953,Z1953⟩,(R u84 Z2664 84)⟩,⟨⟨(R u65 Z446 65),(R (R Z5234 u63 63) u127 127),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1353,Z6280,Z1353,Z1353⟩,⟨Z2174,Z7547,Z2174,Z2174⟩,(R u128 Z2868 128)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z5584 u60 60) u124 124),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1494 93),(R Z6540 u40 40),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2303 45),(R Z7798 u40 40),(R u45 Z2303 45),(R u45 Z2303 45)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u84 Z1017 84),(R Z5874 u68 68),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1751,(R Z6752 u68 68),Z1751,Z1751⟩,(R u49 Z2490 49),Z3506⟩⟩,⟨⟨⟨(R u8 Z259 8),Z3843,(R u8 Z259 8),(R u8 Z259 8)⟩,⟨(R u8 Z1209 8),Z6132,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z1973,Z7177,Z1973,Z1973⟩,Z2743⟩,⟨⟨Z504,(R (R Z5310 u60 60) u124 124),Z504,Z504⟩,⟨Z1388,Z6404,Z1388,Z1388⟩,⟨Z2198,Z7636,Z2198,Z2198⟩,Z2889⟩,⟨⟨(R Z747 u16 16),(R (R Z5671 u63 63) u127 127),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1510 29),Z6584,(R u29 Z1510 29),(R u29 Z1510 29)⟩,(R u109 Z2328 109),(R u128 (R (R Z3315 u124 124) u127 127) 128)⟩,⟨⟨(R u29 Z1044 29),(R Z5978 u68 68),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R (R Z1812 u97 97) u103 103),(R Z6813 u68 68),(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,(R u49 Z2527 49),Z3613⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3618,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u93 Z1077 93),(R Z5988 u68 68),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1818,(R Z6832 u68 68),Z1818,Z1818⟩,(R u49 Z2532 49)⟩,⟨⟨Z281,Z3855,Z281,Z281⟩,⟨(R u8 Z1221 8),Z6142,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u39 Z1990 39),(R Z7230 u40 40),(R u39 Z1990 39),(R u39 Z1990 39)⟩,Z2756⟩,⟨⟨(R Z509 u76 76),(R (R Z5430 u63 63) u127 127),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1394,(R Z6418 u40 40),Z1394,Z1394⟩,⟨Z2218,(R Z7661 u40 40),Z2218,Z2218⟩,(R u113 Z2927 113)⟩,⟨⟨(R u80 Z759 80),(R (R Z5704 u63 63) u127 127),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u93 Z1531 93),Z6596,(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u45 Z2334 45),Z3321⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3680,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1124,(R Z6020 u68 68),Z1124,Z1124⟩,⟨Z1852,(R Z6864 u68 68),Z1852,Z1852⟩,(R u49 Z2579 49)⟩,⟨⟨(R u8 Z308 8),Z5111,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R u93 Z1286 93),Z6194,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2083,Z7332,Z2083,Z2083⟩,Z2780⟩,⟨⟨Z556,Z5492,Z556,Z556⟩,⟨Z1414,(R Z6464 u40 40),Z1414,Z1414⟩,⟨Z2238,(R Z7709 u40 40),Z2238,Z2238⟩,Z2989⟩,⟨⟨(R Z908 u17 17),Z5759,(R Z908 u17 17),(R Z908 u17 17)⟩,⟨(R u93 Z1590 93),Z6640,(R u93 Z1590 93),(R u93 Z1590 93)⟩,Z2381,Z3401⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3759,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1149,Z6064,Z1149,Z1149⟩,⟨(R u109 Z1906 109),(R Z6984 u40 40),(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u113 Z2617 113)⟩,⟨⟨(R (R u8 Z374 8) u16 16),(R (R Z5189 u63 63) u127 127),(R (R u8 Z374 8) u16 16),(R (R u8 Z374 8) u16 16)⟩,⟨Z1337,Z6252,Z1337,Z1337⟩,⟨Z2153,(R Z7514 u40 40),Z2153,Z2153⟩,(R (R Z2837 u103 103) u127 127)⟩,⟨⟨(R u12 Z580 12),(R (R Z5531 u63 63) u127 127),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u29 Z1483 29),Z6508,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2273,(R Z7769 u40 40),Z2273,Z2273⟩,(R (R Z3047 u124 124) u127 127)⟩,⟨⟨(R Z962 u17 17),(R (R Z5850 u60 60) u124 124),(R Z962 u17 17),(R Z962 u17 17)⟩,⟨(R u128 (R u80 Z1651 80) 128),Z6692,(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,(R (R (R Z2461 u16 16) u40 40) u64 64),Z3465⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3800,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1194,Z6102,Z1194,Z1194⟩,⟨Z1961,Z7114,Z1961,Z1961⟩,(R u49 Z2682 49)⟩,⟨⟨(R u12 Z460 12),Z5258,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1358,Z6360,Z1358,Z1358⟩,⟨Z2179,(R Z7589 u40 40),Z2179,Z2179⟩,(R u128 Z2875 128)⟩,⟨⟨(R Z693 u16 16),Z5615,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1499 93),Z6552,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2316 109),(R Z7809 u40 40),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u128 Z3195 128)⟩,⟨⟨(R u84 Z1026 84),(R Z5922 u40 40),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R Z1759 u97 97),(R Z6766 u68 68),(R Z1759 u97 97),(R Z1759 u97 97)⟩,(R u113 Z2507 113),Z3543⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3633,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1095,(R Z5996 u68 68),Z1095,Z1095⟩,⟨Z1826,(R Z6842 u68 68),Z1826,Z1826⟩,(R u113 Z2552 113)⟩,⟨⟨Z291,Z3866,Z291,Z291⟩,⟨Z1231,Z6150,Z1231,Z1231⟩,⟨(R (R u39 Z2000 39) u40 40),(R Z7249 u40 40),(R (R u39 Z2000 39) u40 40),(R (R u39 Z2000 39) u40 40)⟩,Z2764⟩,⟨⟨(R u12 Z513 12),(R (R Z5451 u60 60) u124 124),(R u12 Z513 12),(R u12 Z513 12)⟩,⟨Z1401,Z6432,Z1401,Z1401⟩,⟨Z2222,(R Z7665 u40 40),Z2222,Z2222⟩,(R u113 Z2939 113)⟩,⟨⟨(R u80 Z813 80),Z5711,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u93 Z1535 93),(R Z6604 u40 40),(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u45 Z2338 45),Z3333⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3708,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1134,Z6034,Z1134,Z1134⟩,⟨Z1861,(R Z6893 u40 40),Z1861,Z1861⟩,(R u49 Z2589 49)⟩,⟨⟨Z340,(R (R Z5135 u60 60) u124 124),Z340,Z340⟩,⟨(R u93 Z1299 93),(R Z6204 u40 40),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2115 109),(R Z7345 u40 40),(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z2785⟩,⟨⟨(R Z560 u76 76),(R (R Z5505 u63 63) u127 127),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1440,Z6472,Z1440,Z1440⟩,⟨Z2242,(R Z7733 u40 40),Z2242,Z2242⟩,(R Z2993 u124 124)⟩,⟨⟨(R u84 Z923 84),(R (R Z5780 u60 60) u124 124),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R Z1627 u16 16),Z6656,(R Z1627 u16 16),(R Z1627 u16 16)⟩,(R u45 Z2386 45),Z3434⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3763,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1167,Z6074,Z1167,Z1167⟩,⟨Z1943,(R Z7010 u40 40),Z1943,Z1943⟩,(R (R Z2650 u20 20) u60 60)⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u40 40),(R (R Z5219 u60 60) u124 124),(R (R (R u8 Z379 8) u16 16) u40 40),(R (R (R u8 Z379 8) u16 16) u40 40)⟩,⟨Z1344,(R Z6262 u40 40),Z1344,Z1344⟩,⟨Z2159,Z7537,Z2159,Z2159⟩,Z2841⟩,⟨⟨(R (R u12 Z590 12) u16 16),(R (R Z5550 u63 63) u127 127),(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R u93 Z1487 93),Z6518,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R Z2292 u76 76) u124 124),(R Z7773 u40 40),(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,(R Z3051 u127 127)⟩,⟨⟨(R u84 Z970 84),(R (R (R (R Z5861 u60 60) u63 63) u124 124) u127 127),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R Z1733 u33 33),(R Z6714 u68 68),(R Z1733 u33 33),(R Z1733 u33 33)⟩,(R u80 Z2474 80),Z3493⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3816,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1198,Z6118,Z1198,Z1198⟩,⟨Z1966,(R Z7146 u40 40),Z1966,Z1966⟩,(R u113 Z2714 113)⟩,⟨⟨(R u12 Z475 12),(R (R Z5276 u63 63) u127 127),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1368,(R Z6370 u40 40),Z1368,Z1368⟩,⟨Z2184,(R Z7607 u40 40),Z2184,Z2184⟩,(R u128 Z2880 128)⟩,⟨⟨(R u80 Z710 80),(R (R Z5649 u63 63) u127 127),(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u29 Z1503 29),Z6564,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2320 109),Z7835,(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u128 Z3305 128)⟩,⟨⟨(R u84 (R Z1036 u68 68) 84),(R Z5956 u68 68),(R u84 (R Z1036 u68 68) 84),(R u84 (R Z1036 u68 68) 84)⟩,⟨(R Z1763 u97 97),(R (R Z6771 u40 40) u68 68),(R Z1763 u97 97),(R Z1763 u97 97)⟩,(R u113 Z2515 113),Z3566⟩⟩⟩,⟨⟨⟨⟨Z35,Z3644,Z35,Z35⟩,⟨Z1111,(R Z6004 u68 68),Z1111,Z1111⟩,⟨Z1833,(R Z6850 u68 68),Z1833,Z1833⟩,(R u113 Z2556 113)⟩,⟨⟨(R Z295 u72 72),Z3876,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u84 Z1238 84),Z6162,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z2068,Z7285,Z2068,Z2068⟩,Z2772⟩,⟨⟨(R u12 Z518 12),(R (R Z5461 u60 60) u124 124),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨Z1406,Z6444,Z1406,Z1406⟩,⟨Z2229,(R Z7689 u40 40),Z2229,Z2229⟩,Z2956⟩,⟨⟨(R u80 (R Z826 u76 76) 80),(R (R Z5735 u60 60) u124 124),(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u29 Z1555 29),(R Z6612 u40 40),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u109 Z2358 109),Z3341⟩⟩,⟨⟨⟨Z88,Z3729,Z88,Z88⟩,⟨Z1140,Z6046,Z1140,Z1140⟩,⟨(R Z1868 u68 68),Z6906,(R Z1868 u68 68),(R Z1868 u68 68)⟩,(R u113 Z2603 113)⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z5156 u63 63) u127 127),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1322,Z6216,Z1322,Z1322⟩,⟨(R u109 Z2128 109),Z7355,(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R u39 Z2797 39)⟩,⟨⟨Z564,Z5509,Z564,Z564⟩,⟨(R (R Z1462 u76 76) u124 124),Z6480,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u12 Z2249 12),(R Z7742 u40 40),(R u12 Z2249 12),(R u12 Z2249 12)⟩,Z2997⟩,⟨⟨Z927,Z5798,Z927,Z927⟩,⟨(R (R Z1632 u16 16) u64 64),Z6674,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,(R u109 Z2409 109),Z3454⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3771,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1181,Z6082,Z1181,Z1181⟩,⟨(R Z1948 u40 40),Z7017,(R Z1948 u40 40),(R Z1948 u40 40)⟩,(R (R Z2654 u20 20) u60 60)⟩,⟨⟨(R u65 Z434 65),Z5228,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1348,Z6274,Z1348,Z1348⟩,⟨Z2165,(R Z7542 u40 40),Z2165,Z2165⟩,(R (R Z2864 u40 40) u64 64)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5576 u63 63) u127 127),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1491 93),Z6534,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2298 45),Z7778,(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨Z980,(R (R (R (R Z5870 u60 60) u63 63) u124 124) u127 127),Z980,Z980⟩,⟨(R Z1737 u33 33),(R (R Z6740 u40 40) u68 68),(R Z1737 u33 33),(R Z1737 u33 33)⟩,(R u80 Z2479 80),Z3500⟩⟩,⟨⟨⟨(R u8 Z249 8),Z3829,(R u8 Z249 8),(R u8 Z249 8)⟩,⟨Z1203,Z6126,Z1203,Z1203⟩,⟨Z1970,Z7154,Z1970,Z1970⟩,Z2731⟩,⟨⟨Z495,(R (R Z5297 u63 63) u127 127),Z495,Z495⟩,⟨Z1383,Z6388,Z1383,Z1383⟩,⟨Z2188,Z7616,Z2188,Z2188⟩,(R u128 Z2884 128)⟩,⟨⟨Z724,(R (R Z5660 u60 60) u124 124),Z724,Z724⟩,⟨(R u29 Z1507 29),Z6576,(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u109 Z2324 109),(R u128 (R (R Z3312 u124 124) u127 127) 128)⟩,⟨⟨(R u84 (R Z1040 u68 68) 84),(R Z5964 u68 68),(R u84 (R Z1040 u68 68) 84),(R u84 (R Z1040 u68 68) 84)⟩,⟨Z1799,(R Z6801 u68 68),Z1799,Z1799⟩,(R u49 Z2524 49),Z3594⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3672,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1117,(R Z6012 u68 68),Z1117,Z1117⟩,⟨Z1846,(R (R Z6859 u40 40) u68 68),Z1846,Z1846⟩,Z2575⟩,⟨⟨(R Z299 u72 72),Z3881,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1254,Z6184,Z1254,Z1254⟩,⟨(R (R Z2079 u72 72) u103 103),Z7318,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,Z2776⟩,⟨⟨Z550,Z5474,Z550,Z550⟩,⟨Z1410,Z6456,Z1410,Z1410⟩,⟨Z2233,(R Z7705 u40 40),Z2233,Z2233⟩,(R Z2970 u60 60)⟩,⟨⟨Z883,(R (R Z5749 u63 63) u127 127),Z883,Z883⟩,⟨(R u29 Z1567 29),(R Z6624 u40 40),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u109 Z2362 109),Z3393⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3738,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1145,Z6056,Z1145,Z1145⟩,⟨(R u45 (R u39 Z1873 39) 45),(R Z6951 u40 40),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,(R u113 Z2613 113)⟩,⟨⟨(R u8 Z354 8),(R (R Z5175 u60 60) u124 124),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1329,Z6244,Z1329,Z1329⟩,⟨Z2145,(R Z7493 u40 40),Z2145,Z2145⟩,Z2820⟩,⟨⟨(R u12 Z573 12),Z5525,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u29 Z1474 29),Z6496,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u12 Z2260 12),(R Z7746 u40 40),(R u12 Z2260 12),(R u12 Z2260 12)⟩,(R Z3023 u60 60)⟩,⟨⟨(R (R Z957 u17 17) u20 20),(R (R Z5816 u63 63) u127 127),(R (R Z957 u17 17) u20 20),(R (R Z957 u17 17) u20 20)⟩,⟨(R u80 Z1646 80),Z6681,(R u80 Z1646 80),(R u80 Z1646 80)⟩,(R (R Z2457 u16 16) u40 40),Z3460⟩⟩,⟨⟨⟨(R u12 (R u8 Z152 8) 12),Z3794,(R u12 (R u8 Z152 8) 12),(R u12 (R u8 Z152 8) 12)⟩,⟨Z1190,Z6090,Z1190,Z1190⟩,⟨Z1954,(R Z7087 u40 40),Z1954,Z1954⟩,(R u84 Z2667 84)⟩,⟨⟨(R u65 Z447 65),(R (R Z5244 u60 60) u124 124),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1354,Z6284,Z1354,Z1354⟩,⟨Z2175,Z7550,Z2175,Z2175⟩,Z2869⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R (R (R Z5585 u60 60) u63 63) u124 124) u127 127),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1495 93),Z6542,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2312 45),(R Z7799 u40 40),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3158⟩,⟨⟨(R u84 Z1019 84),Z5883,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1752,(R Z6753 u68 68),Z1752,Z1752⟩,(R u49 Z2492 49),Z3528⟩⟩,⟨⟨⟨(R u8 Z261 8),Z3847,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R u8 Z1211 8),Z6134,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z1974,(R Z7180 u40 40),Z1974,Z1974⟩,Z2748⟩,⟨⟨Z505,(R (R (R (R Z5311 u60 60) u63 63) u124 124) u127 127),Z505,Z505⟩,⟨Z1389,Z6408,Z1389,Z1389⟩,⟨Z2199,(R Z7644 u40 40),Z2199,Z2199⟩,Z2893⟩,⟨⟨(R Z748 u16 16),(R (R Z5677 u60 60) u124 124),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1526,Z6586,Z1526,Z1526⟩,(R u45 Z2330 45),(R u128 (R Z3316 u124 124) 128)⟩,⟨⟨(R u29 Z1050 29),(R Z5980 u68 68),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R (R Z1813 u97 97) u103 103),(R Z6818 u68 68),(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,(R u49 Z2528 49),Z3614⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3619,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u93 Z1082 93),(R Z5990 u68 68),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1820,(R Z6839 u68 68),Z1820,Z1820⟩,(R u113 Z2549 113)⟩,⟨⟨Z282,Z3856,Z282,Z282⟩,⟨(R Z1223 u20 20),Z6144,(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨(R u39 Z1994 39),Z7231,(R u39 Z1994 39),(R u39 Z1994 39)⟩,Z2757⟩,⟨⟨Z510,Z5439,Z510,Z510⟩,⟨Z1395,(R Z6420 u40 40),Z1395,Z1395⟩,⟨Z2219,(R Z7662 u40 40),Z2219,Z2219⟩,(R u113 Z2928 113)⟩,⟨⟨Z776,(R (R Z5705 u60 60) u124 124),Z776,Z776⟩,⟨(R u93 Z1532 93),(R Z6601 u40 40),(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u45 Z2335 45),Z3325⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3682,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1127,(R Z6022 u68 68),Z1127,Z1127⟩,⟨Z1855,(R Z6867 u68 68),Z1855,Z1855⟩,(R u49 Z2586 49)⟩,⟨⟨(R u39 (R u8 Z309 8) 39),(R (R Z5112 u60 60) u124 124),(R u39 (R u8 Z309 8) 39),(R u39 (R u8 Z309 8) 39)⟩,⟨(R u93 Z1287 93),Z6196,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u45 Z2084 45),(R Z7335 u40 40),(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z2781⟩,⟨⟨Z557,(R (R Z5493 u63 63) u127 127),Z557,Z557⟩,⟨(R u12 Z1416 12),Z6466,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨Z2239,(R Z7710 u40 40),Z2239,Z2239⟩,Z2990⟩,⟨⟨(R u84 Z920 84),Z5770,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u93 Z1591 93),Z6644,(R u93 Z1591 93),(R u93 Z1591 93)⟩,Z2382,Z3403⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3760,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1154,Z6066,Z1154,Z1154⟩,⟨(R u109 Z1917 109),(R Z6993 u40 40),(R u109 Z1917 109),(R u109 Z1917 109)⟩,Z2626⟩,⟨⟨(R (R (R u8 Z375 8) u16 16) u40 40),(R (R Z5190 u60 60) u124 124),(R (R (R u8 Z375 8) u16 16) u40 40),(R (R (R u8 Z375 8) u16 16) u40 40)⟩,⟨Z1341,Z6254,Z1341,Z1341⟩,⟨Z2154,(R Z7523 u40 40),Z2154,Z2154⟩,(R (R Z2838 u103 103) u127 127)⟩,⟨⟨(R u12 Z581 12),Z5535,(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u93 Z1484 93),Z6512,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2279,(R Z7770 u40 40),Z2279,Z2279⟩,(R (R Z3048 u124 124) u127 127)⟩,⟨⟨(R u84 Z967 84),(R (R (R (R Z5851 u60 60) u63 63) u124 124) u127 127),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u128 (R u80 Z1652 80) 128),Z6694,(R u128 (R u80 Z1652 80) 128),(R u128 (R u80 Z1652 80) 128)⟩,(R u128 Z2467 128),Z3488⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3808,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1195,Z6104,Z1195,Z1195⟩,⟨Z1962,(R Z7120 u40 40),Z1962,Z1962⟩,Z2705⟩,⟨⟨(R u12 Z463 12),Z5261,(R u12 Z463 12),(R u12 Z463 12)⟩,⟨Z1359,Z6362,Z1359,Z1359⟩,⟨Z2180,(R Z7597 u40 40),Z2180,Z2180⟩,Z2876⟩,⟨⟨(R Z694 u16 16),(R (R Z5622 u60 60) u124 124),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1500,Z6554,Z1500,Z1500⟩,⟨(R u109 Z2317 109),(R Z7810 u40 40),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u128 Z3198 128)⟩,⟨⟨(R u84 Z1028 84),Z5926,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R Z1760 u97 97),(R Z6767 u68 68),(R Z1760 u97 97),(R Z1760 u97 97)⟩,(R u113 Z2508 113),Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3639,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1101,(R (R Z5998 u40 40) u68 68),Z1101,Z1101⟩,⟨Z1827,(R Z6843 u68 68),Z1827,Z1827⟩,(R u113 Z2553 113)⟩,⟨⟨Z292,Z3868,Z292,Z292⟩,⟨(R u84 Z1232 84),Z6154,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R (R u39 Z2001 39) u40 40),(R Z7257 u40 40),(R (R u39 Z2001 39) u40 40),(R (R u39 Z2001 39) u40 40)⟩,Z2768⟩,⟨⟨(R u12 Z515 12),(R (R Z5453 u63 63) u127 127),(R u12 Z515 12),(R u12 Z515 12)⟩,⟨Z1402,Z6436,Z1402,Z1402⟩,⟨Z2223,Z7668,Z2223,Z2223⟩,Z2942⟩,⟨⟨(R u80 Z819 80),(R (R Z5714 u60 60) u124 124),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u93 Z1536 93),(R Z6606 u40 40),(R u93 Z1536 93),(R u93 Z1536 93)⟩,(R u45 Z2339 45),Z3335⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3710,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1135,Z6036,Z1135,Z1135⟩,⟨Z1865,Z6894,Z1865,Z1865⟩,(R u49 Z2590 49)⟩,⟨⟨Z343,(R (R Z5145 u60 60) u124 124),Z343,Z343⟩,⟨(R Z1304 u81 81),Z6208,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R u109 Z2116 109),Z7346,(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z2787⟩,⟨⟨(R Z561 u76 76),(R (R Z5506 u60 60) u124 124),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u84 Z1441 84),Z6474,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2243,Z7734,Z2243,Z2243⟩,(R Z2994 u124 124)⟩,⟨⟨(R u84 Z924 84),(R (R Z5785 u63 63) u127 127),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R (R Z1629 u16 16) u64 64),Z6660,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,(R u45 (R u39 Z2393 39) 45),Z3437⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3764,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1172,Z6076,Z1172,Z1172⟩,⟨(R Z1945 u40 40),(R Z7011 u40 40),(R Z1945 u40 40),(R Z1945 u40 40)⟩,(R Z2651 u20 20)⟩,⟨⟨Z406,Z5220,Z406,Z406⟩,⟨Z1345,(R Z6264 u40 40),Z1345,Z1345⟩,⟨Z2160,(R Z7539 u40 40),Z2160,Z2160⟩,Z2844⟩,⟨⟨(R (R u12 Z591 12) u16 16),Z5557,(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨(R u93 Z1488 93),Z6520,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R (R Z2293 u76 76) u124 124),(R Z7774 u40 40),(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,Z3105⟩,⟨⟨(R u84 Z971 84),(R (R Z5865 u63 63) u127 127),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R Z1734 u33 33),(R Z6715 u68 68),(R Z1734 u33 33),(R Z1734 u33 33)⟩,(R u80 Z2476 80),Z3495⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3821,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1199,Z6120,Z1199,Z1199⟩,⟨Z1967,(R Z7147 u40 40),Z1967,Z1967⟩,(R u113 Z2719 113)⟩,⟨⟨Z478,(R (R Z5282 u60 60) u124 124),Z478,Z478⟩,⟨Z1369,(R Z6372 u40 40),Z1369,Z1369⟩,⟨Z2185,(R Z7608 u40 40),Z2185,Z2185⟩,(R u128 Z2881 128)⟩,⟨⟨(R u80 Z711 80),(R (R Z5650 u60 60) u124 124),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u29 Z1504 29),(R Z6570 u40 40),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2321 109),Z7844,(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u128 Z3306 128)⟩,⟨⟨(R u84 Z1037 84),(R Z5958 u68 68),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1765,(R Z6772 u68 68),Z1765,Z1765⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3574⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3649,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1112,(R Z6006 u68 68),Z1112,Z1112⟩,⟨Z1834,(R (R Z6856 u40 40) u68 68),Z1834,Z1834⟩,(R u113 Z2557 113)⟩,⟨⟨(R Z296 u72 72),Z3877,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u84 Z1240 84),Z6164,(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨Z2070,Z7311,Z2070,Z2070⟩,Z2773⟩,⟨⟨(R u12 Z519 12),(R (R Z5463 u63 63) u127 127),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨Z1407,Z6450,Z1407,Z1407⟩,⟨Z2230,(R Z7697 u40 40),Z2230,Z2230⟩,Z2965⟩,⟨⟨(R u80 (R Z827 u72 72) 80),(R (R Z5737 u63 63) u127 127),(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨(R u29 Z1556 29),(R Z6614 u40 40),(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u109 Z2359 109),Z3361⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3733,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1142,Z6048,Z1142,Z1142⟩,⟨(R Z1869 u68 68),Z6910,(R Z1869 u68 68),(R Z1869 u68 68)⟩,(R u113 Z2604 113)⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z5158,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1323,Z6220,Z1323,Z1323⟩,⟨(R Z2133 u97 97),(R Z7362 u40 40),(R Z2133 u97 97),(R Z2133 u97 97)⟩,(R u39 Z2803 39)⟩,⟨⟨(R u12 Z567 12),Z5517,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u29 Z1468 29),Z6484,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u12 Z2251 12),(R Z7743 u40 40),(R u12 Z2251 12),(R u12 Z2251 12)⟩,(R Z2998 u124 124)⟩,⟨⟨Z929,(R (R Z5799 u60 60) u124 124),Z929,Z929⟩,⟨(R u80 Z1640 80),Z6676,(R u80 Z1640 80),(R u80 Z1640 80)⟩,(R u109 Z2412 109),Z3455⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3773,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨Z1184,Z6084,Z1184,Z1184⟩,⟨(R Z1950 u40 40),Z7029,(R Z1950 u40 40),(R Z1950 u40 40)⟩,Z2660⟩,⟨⟨(R u65 Z440 65),(R (R Z5232 u60 60) u124 124),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1349,Z6276,Z1349,Z1349⟩,⟨Z2170,(R Z7543 u40 40),Z2170,Z2170⟩,(R (R Z2866 u40 40) u64 64)⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z5581 u60 60) u124 124),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1492 93),Z6536,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2299 45),Z7789,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R Z988 u81 81),(R (R Z5871 u63 63) u127 127),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1749,(R Z6741 u68 68),Z1749,Z1749⟩,(R u128 (R u80 Z2480 80) 128),Z3503⟩⟩,⟨⟨⟨(R u8 Z250 8),Z3830,(R u8 Z250 8),(R u8 Z250 8)⟩,⟨(R u8 Z1204 8),Z6128,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z1971,Z7165,Z1971,Z1971⟩,Z2734⟩,⟨⟨Z502,(R (R Z5307 u60 60) u124 124),Z502,Z502⟩,⟨Z1384,Z6392,Z1384,Z1384⟩,⟨Z2189,Z7625,Z2189,Z2189⟩,Z2885⟩,⟨⟨(R Z745 u16 16),(R (R Z5662 u63 63) u127 127),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1508 29),Z6580,(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u109 Z2325 109),(R u128 (R (R Z3313 u124 124) u127 127) 128)⟩,⟨⟨(R u84 (R Z1041 u68 68) 84),(R Z5968 u68 68),(R u84 (R Z1041 u68 68) 84),(R u84 (R Z1041 u68 68) 84)⟩,⟨Z1800,(R Z6809 u68 68),Z1800,Z1800⟩,(R u49 Z2525 49),Z3595⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3675,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1118,(R Z6014 u68 68),Z1118,Z1118⟩,⟨Z1847,(R (R Z6860 u40 40) u68 68),Z1847,Z1847⟩,(R u49 Z2576 49)⟩,⟨⟨Z300,Z5092,Z300,Z300⟩,⟨(R u29 Z1255 29),Z6186,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R Z2080 u72 72) u103 103),Z7323,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,Z2777⟩,⟨⟨Z551,(R (R Z5478 u60 60) u124 124),Z551,Z551⟩,⟨Z1411,Z6458,Z1411,Z1411⟩,⟨Z2235,(R Z7706 u40 40),Z2235,Z2235⟩,Z2978⟩,⟨⟨(R (R Z904 u17 17) u20 20),(R (R Z5750 u60 60) u124 124),(R (R Z904 u17 17) u20 20),(R (R Z904 u17 17) u20 20)⟩,⟨(R u93 Z1580 93),Z6632,(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u109 Z2363 109),Z3395⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3741,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1146,Z6058,Z1146,Z1146⟩,⟨(R u45 Z1879 45),Z6952,(R u45 Z1879 45),(R u45 Z1879 45)⟩,(R u113 Z2614 113)⟩,⟨⟨(R u8 Z356 8),Z5176,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1330,Z6246,Z1330,Z1330⟩,⟨Z2150,(R Z7504 u40 40),Z2150,Z2150⟩,(R (R Z2834 u103 103) u127 127)⟩,⟨⟨(R u12 Z574 12),Z5526,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u29 Z1475 29),Z6500,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R Z2263 u60 60),Z7748,(R Z2263 u60 60),(R Z2263 u60 60)⟩,Z3041⟩,⟨⟨(R (R Z958 u17 17) u20 20),(R (R Z5840 u60 60) u124 124),(R (R Z958 u17 17) u20 20),(R (R Z958 u17 17) u20 20)⟩,⟨(R u128 (R u80 Z1648 80) 128),Z6682,(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,(R (R Z2458 u16 16) u64 64),Z3462⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),Z3795,(R u12 (R u8 Z159 8) 12),(R u12 (R u8 Z159 8) 12)⟩,⟨Z1191,Z6092,Z1191,Z1191⟩,⟨Z1956,(R Z7099 u40 40),Z1956,Z1956⟩,(R u84 Z2670 84)⟩,⟨⟨(R u65 Z452 65),(R (R Z5246 u63 63) u127 127),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1355,Z6288,Z1355,Z1355⟩,⟨Z2176,Z7559,Z2176,Z2176⟩,(R u128 Z2871 128)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5586 u63 63) u127 127),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1496 93),Z6544,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2313 109),(R Z7800 u40 40),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u84 Z1020 84),Z5886,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1754,(R (R Z6756 u40 40) u68 68),Z1754,Z1754⟩,(R u49 Z2499 49),Z3531⟩⟩,⟨⟨⟨(R u8 Z262 8),Z3849,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨(R u8 Z1215 8),Z6136,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z1975,Z7181,Z1975,Z1975⟩,Z2749⟩,⟨⟨(R Z506 u76 76),(R (R Z5312 u63 63) u127 127),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1390,Z6412,Z1390,Z1390⟩,⟨Z2209,(R Z7652 u40 40),Z2209,Z2209⟩,(R u49 Z2895 49)⟩,⟨⟨(R u80 Z755 80),(R (R Z5692 u63 63) u127 127),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1527 93),Z6588,(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u45 Z2331 45),Z3318⟩,⟨⟨(R u29 Z1051 29),(R Z5982 u68 68),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R (R Z1814 u97 97) u103 103),(R (R Z6821 u40 40) u68 68),(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,(R u49 Z2529 49),Z3615⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3620,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u93 Z1083 93),(R Z5992 u68 68),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1821,(R (R Z6840 u40 40) u68 68),Z1821,Z1821⟩,(R u113 Z2550 113)⟩,⟨⟨Z283,Z3857,Z283,Z283⟩,⟨(R u84 Z1228 84),Z6146,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R u39 Z1996 39),(R Z7240 u40 40),(R u39 Z1996 39),(R u39 Z1996 39)⟩,Z2762⟩,⟨⟨(R Z511 u76 76),(R (R Z5440 u60 60) u124 124),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨Z1396,Z6424,Z1396,Z1396⟩,⟨Z2220,(R Z7663 u40 40),Z2220,Z2220⟩,(R u113 Z2933 113)⟩,⟨⟨(R u80 Z806 80),(R (R (R (R Z5706 u60 60) u63 63) u124 124) u127 127),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u93 Z1533 93),(R Z6602 u40 40),(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u45 Z2336 45),Z3328⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3684,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1128,(R Z6024 u68 68),Z1128,Z1128⟩,⟨Z1856,(R Z6875 u68 68),Z1856,Z1856⟩,(R u49 Z2587 49)⟩,⟨⟨(R u39 (R u8 Z310 8) 39),(R (R Z5114 u63 63) u127 127),(R u39 (R u8 Z310 8) 39),(R u39 (R u8 Z310 8) 39)⟩,⟨(R u93 Z1292 93),Z6200,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u45 Z2095 45),Z7336,(R u45 Z2095 45),(R u45 Z2095 45)⟩,Z2782⟩,⟨⟨Z558,(R (R Z5498 u63 63) u127 127),Z558,Z558⟩,⟨(R u12 Z1419 12),Z6468,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨Z2240,Z7716,Z2240,Z2240⟩,Z2991⟩,⟨⟨(R u84 Z921 84),(R (R Z5771 u60 60) u124 124),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u93 Z1593 93),Z6648,(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u45 Z2383 45),Z3410⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3761,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1155,Z6068,Z1155,Z1155⟩,⟨(R (R Z1920 u97 97) u103 103),(R Z7001 u40 40),(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,Z2628⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u40 40),(R (R (R (R Z5191 u60 60) u63 63) u124 124) u127 127),(R (R (R u8 Z377 8) u16 16) u40 40),(R (R (R u8 Z377 8) u16 16) u40 40)⟩,⟨Z1342,Z6256,Z1342,Z1342⟩,⟨Z2156,(R Z7531 u40 40),Z2156,Z2156⟩,(R (R Z2839 u103 103) u127 127)⟩,⟨⟨(R u12 Z585 12),(R (R Z5539 u60 60) u124 124),(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R u93 Z1485 93),Z6514,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2290 u76 76),(R Z7771 u40 40),(R Z2290 u76 76),(R Z2290 u76 76)⟩,(R Z3049 u124 124)⟩,⟨⟨(R u84 Z968 84),(R (R Z5852 u63 63) u127 127),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1712,Z6696,Z1712,Z1712⟩,(R u80 Z2468 80),Z3489⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3811,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1196,Z6106,Z1196,Z1196⟩,⟨Z1963,(R Z7129 u40 40),Z1963,Z1963⟩,(R u113 Z2708 113)⟩,⟨⟨(R u12 Z471 12),(R (R Z5265 u60 60) u124 124),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1360,Z6366,Z1360,Z1360⟩,⟨Z2182,Z7598,Z2182,Z2182⟩,(R u128 Z2877 128)⟩,⟨⟨(R Z695 u16 16),(R (R Z5624 u63 63) u127 127),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1501 29),Z6556,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2318 109),(R Z7813 u40 40),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3209⟩,⟨⟨(R u84 Z1030 84),Z5942,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R Z1761 u97 97),(R Z6768 u68 68),(R Z1761 u97 97),(R Z1761 u97 97)⟩,(R u113 Z2511 113),Z3547⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3641,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1107,(R (R Z6000 u40 40) u68 68),Z1107,Z1107⟩,⟨Z1828,(R (R Z6848 u40 40) u68 68),Z1828,Z1828⟩,(R u113 Z2554 113)⟩,⟨⟨Z293,Z3874,Z293,Z293⟩,⟨(R u84 Z1234 84),Z6156,(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨(R (R u39 Z2002 39) u40 40),(R Z7265 u40 40),(R (R u39 Z2002 39) u40 40),(R (R u39 Z2002 39) u40 40)⟩,Z2769⟩,⟨⟨(R u12 Z516 12),Z5457,(R u12 Z516 12),(R u12 Z516 12)⟩,⟨Z1403,Z6440,Z1403,Z1403⟩,⟨Z2224,Z7671,Z2224,Z2224⟩,Z2946⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),(R (R Z5716 u63 63) u127 127),(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨Z1553,(R Z6608 u40 40),Z1553,Z1553⟩,(R u109 Z2356 109),Z3337⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3716,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1138,Z6038,Z1138,Z1138⟩,⟨(R Z1866 u68 68),Z6901,(R Z1866 u68 68),(R Z1866 u68 68)⟩,(R u49 Z2591 49)⟩,⟨⟨(R Z347 u72 72),(R (R Z5154 u60 60) u124 124),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1307,Z6212,Z1307,Z1307⟩,⟨(R u109 Z2121 109),Z7351,(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z2791⟩,⟨⟨(R Z562 u76 76),(R (R (R (R Z5507 u60 60) u63 63) u124 124) u127 127),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u84 Z1444 84),Z6476,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2244,Z7735,Z2244,Z2244⟩,(R Z2995 u124 124)⟩,⟨⟨(R u84 Z925 84),(R (R (R (R Z5787 u60 60) u63 63) u124 124) u127 127),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R (R Z1630 u16 16) u64 64),Z6664,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,(R u45 Z2395 45),Z3439⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3765,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1177,Z6078,Z1177,Z1177⟩,⟨(R Z1946 u40 40),(R Z7013 u40 40),(R Z1946 u40 40),(R Z1946 u40 40)⟩,(R (R Z2652 u20 20) u60 60)⟩,⟨⟨(R u1 Z408 1),(R (R Z5221 u63 63) u127 127),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1346,Z6268,Z1346,Z1346⟩,⟨Z2162,(R Z7540 u40 40),Z2162,Z2162⟩,Z2847⟩,⟨⟨Z618,(R (R Z5569 u60 60) u124 124),Z618,Z618⟩,⟨(R u93 Z1489 93),Z6524,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R Z2294 u76 76) u124 124),Z7776,(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R u84 Z972 84),(R (R (R (R Z5867 u60 60) u63 63) u124 124) u127 127),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R Z1735 u33 33),(R (R Z6723 u40 40) u68 68),(R Z1735 u33 33),(R Z1735 u33 33)⟩,(R u128 (R u80 Z2477 80) 128),Z3496⟩⟩,⟨⟨⟨Z244,Z3823,Z244,Z244⟩,⟨Z1200,Z6122,Z1200,Z1200⟩,⟨Z1968,(R Z7148 u40 40),Z1968,Z1968⟩,(R u113 Z2720 113)⟩,⟨⟨Z491,Z5283,Z491,Z491⟩,⟨Z1370,Z6382,Z1370,Z1370⟩,⟨Z2186,(R Z7609 u40 40),Z2186,Z2186⟩,Z2882⟩,⟨⟨(R u80 Z712 80),(R (R (R (R Z5651 u60 60) u63 63) u124 124) u127 127),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u29 Z1505 29),(R Z6572 u40 40),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2322 109),Z7846,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u128 Z3310 128)⟩,⟨⟨(R u84 (R Z1038 u68 68) 84),(R Z5960 u68 68),(R u84 (R Z1038 u68 68) 84),(R u84 (R Z1038 u68 68) 84)⟩,⟨(R u39 Z1770 39),(R Z6774 u68 68),(R u39 Z1770 39),(R u39 Z1770 39)⟩,Z2522,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3651,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1114,(R Z6008 u68 68),Z1114,Z1114⟩,⟨Z1838,(R (R Z6857 u40 40) u68 68),Z1838,Z1838⟩,(R u113 Z2558 113)⟩,⟨⟨(R Z297 u72 72),Z3878,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1242,Z6172,Z1242,Z1242⟩,⟨Z2073,(R Z7312 u40 40),Z2073,Z2073⟩,Z2774⟩,⟨⟨(R u12 Z522 12),Z5467,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1408,Z6452,Z1408,Z1408⟩,⟨Z2231,Z7698,Z2231,Z2231⟩,(R Z2967 u60 60)⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),(R (R Z5744 u60 60) u124 124),(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u29 Z1564 29),(R Z6616 u40 40),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u109 Z2360 109),Z3363⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3735,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1143,Z6052,Z1143,Z1143⟩,⟨(R Z1870 u68 68),Z6920,(R Z1870 u68 68),(R Z1870 u68 68)⟩,(R u113 Z2605 113)⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R (R Z5162 u60 60) u124 124),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1327,Z6224,Z1327,Z1327⟩,⟨Z2136,(R Z7370 u40 40),Z2136,Z2136⟩,(R Z2809 u63 63)⟩,⟨⟨(R u12 Z568 12),(R (R Z5518 u60 60) u124 124),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u29 Z1470 29),Z6488,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u12 Z2255 12),(R Z7744 u40 40),(R u12 Z2255 12),(R u12 Z2255 12)⟩,Z2999⟩,⟨⟨(R Z934 u81 81),Z5800,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u128 (R u80 Z1642 80) 128),Z6678,(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,(R u109 Z2421 109),Z3456⟩⟩,⟨⟨⟨(R u12 (R u8 Z146 8) 12),Z3774,(R u12 (R u8 Z146 8) 12),(R u12 (R u8 Z146 8) 12)⟩,⟨Z1186,Z6086,Z1186,Z1186⟩,⟨Z1951,(R Z7045 u40 40),Z1951,Z1951⟩,(R u84 Z2661 84)⟩,⟨⟨(R u65 Z441 65),Z5233,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1350,Z6278,Z1350,Z1350⟩,⟨Z2171,(R Z7544 u40 40),Z2171,Z2171⟩,Z2867⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R Z5583 u63 63) u127 127),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1493 93),(R Z6538 u40 40),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2302 45),(R Z7797 u40 40),(R u45 Z2302 45),(R u45 Z2302 45)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u84 Z1016 84),(R (R (R (R Z5872 u60 60) u63 63) u124 124) u127 127),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1750,(R Z6748 u68 68),Z1750,Z1750⟩,(R u128 (R u80 Z2481 80) 128),Z3505⟩⟩,⟨⟨⟨(R u8 Z251 8),Z3837,(R u8 Z251 8),(R u8 Z251 8)⟩,⟨Z1205,Z6130,Z1205,Z1205⟩,⟨Z1972,Z7176,Z1972,Z1972⟩,Z2742⟩,⟨⟨Z503,(R (R Z5309 u63 63) u127 127),Z503,Z503⟩,⟨Z1385,Z6402,Z1385,Z1385⟩,⟨Z2197,(R Z7635 u40 40),Z2197,Z2197⟩,(R u128 Z2886 128)⟩,⟨⟨(R Z746 u16 16),(R (R Z5669 u60 60) u124 124),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1509 29),Z6582,(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u109 Z2326 109),(R u128 (R Z3314 u127 127) 128)⟩,⟨⟨Z1042,(R Z5974 u68 68),Z1042,Z1042⟩,⟨Z1811,(R (R Z6810 u40 40) u68 68),Z1811,Z1811⟩,(R u49 Z2526 49),Z3602⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3677,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1119,(R Z6016 u68 68),Z1119,Z1119⟩,⟨Z1849,(R (R Z6861 u40 40) u68 68),Z1849,Z1849⟩,(R u49 Z2577 49)⟩,⟨⟨(R u8 Z303 8),(R (R Z5099 u60 60) u124 124),(R u8 Z303 8),(R u8 Z303 8)⟩,⟨(R u29 Z1267 29),Z6188,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R (R Z2081 u72 72) u103 103),(R Z7324 u40 40),(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,Z2778⟩,⟨⟨Z554,Z5490,Z554,Z554⟩,⟨Z1412,Z6460,Z1412,Z1412⟩,⟨Z2236,(R Z7707 u40 40),Z2236,Z2236⟩,Z2979⟩,⟨⟨(R (R Z906 u17 17) u20 20),(R (R (R (R Z5751 u60 60) u63 63) u124 124) u127 127),(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,⟨(R u93 Z1581 93),Z6634,(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u109 Z2364 109),Z3397⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3756,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1147,Z6060,Z1147,Z1147⟩,⟨(R u45 Z1880 45),(R Z6974 u40 40),(R u45 Z1880 45),(R u45 Z1880 45)⟩,(R u113 Z2615 113)⟩,⟨⟨(R u8 Z359 8),(R (R Z5177 u63 63) u127 127),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1335,Z6248,Z1335,Z1335⟩,⟨Z2151,Z7505,Z2151,Z2151⟩,(R Z2835 u127 127)⟩,⟨⟨(R u12 Z575 12),(R (R Z5529 u60 60) u124 124),(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u29 Z1476 29),(R Z6502 u40 40),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2269,Z7752,Z2269,Z2269⟩,Z3045⟩,⟨⟨(R (R Z959 u17 17) u20 20),(R (R Z5847 u60 60) u124 124),(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,⟨(R u80 Z1649 80),Z6683,(R u80 Z1649 80),(R u80 Z1649 80)⟩,(R (R (R Z2459 u16 16) u40 40) u64 64),Z3463⟩⟩,⟨⟨⟨Z194,Z3797,Z194,Z194⟩,⟨Z1192,Z6094,Z1192,Z1192⟩,⟨Z1957,(R Z7110 u40 40),Z1957,Z1957⟩,(R u84 Z2673 84)⟩,⟨⟨Z455,(R (R Z5255 u60 60) u124 124),Z455,Z455⟩,⟨Z1356,Z6354,Z1356,Z1356⟩,⟨Z2177,(R Z7570 u40 40),Z2177,Z2177⟩,Z2872⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5597 u63 63) u127 127),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1497 93),Z6548,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2314 109),(R Z7801 u40 40),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R Z3182 u64 64)⟩,⟨⟨(R u84 Z1022 84),Z5907,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1755,(R Z6757 u68 68),Z1755,Z1755⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3536⟩⟩,⟨⟨⟨(R u8 Z263 8),Z3850,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1216,(R Z6138 u40 40),Z1216,Z1216⟩,⟨Z1976,(R Z7207 u40 40),Z1976,Z1976⟩,Z2750⟩,⟨⟨(R Z507 u76 76),Z5424,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1392,Z6414,Z1392,Z1392⟩,⟨Z2212,Z7653,Z2212,Z2212⟩,Z2916⟩,⟨⟨(R u80 Z756 80),(R (R Z5695 u60 60) u124 124),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u93 Z1528 93),Z6592,(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u45 Z2332 45),Z3319⟩,⟨⟨(R u93 Z1070 93),(R Z5984 u68 68),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1815 u97 97),(R Z6822 u68 68),(R Z1815 u97 97),(R Z1815 u97 97)⟩,(R u49 Z2530 49),Z3616⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28697 ok28697)
