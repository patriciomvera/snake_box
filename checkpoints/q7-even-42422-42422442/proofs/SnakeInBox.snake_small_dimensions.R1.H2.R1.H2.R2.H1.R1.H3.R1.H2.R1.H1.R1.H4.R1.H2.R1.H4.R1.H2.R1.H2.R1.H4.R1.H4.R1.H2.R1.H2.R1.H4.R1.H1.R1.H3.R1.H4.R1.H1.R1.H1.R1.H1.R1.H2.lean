import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s18088 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 138550545711156) (lf 57349) (lf 57349)) (node (lf 16308936883) (lf 1153012773601722382) (lf 16308936883) (lf 16308936883)) (lf 15906709733) (lf 3277175)) (node (node (lf 95118293049477) (lf 131955757547606) (lf 95118293049477) (lf 95118293049477)) (node (lf 12953559197) (lf 1062939679261327396) (lf 12953559197) (lf 12953559197)) (lf 139104127590573) (lf 1144024269602144328)) (node (node (lf 1288063580369010702) (lf 137999716352036) (lf 1288063580369010702) (lf 1288063580369010702)) (lf 128106595131529) (lf 138554908754100) (lf 864777995511398430)) (node (node (lf 92919941079177) (lf 1130538761970434152) (lf 92919941079177) (lf 92919941079177)) (lf 1827027) (lf 3211535) (lf 7527172396562072010796))) (node (node (node (lf 7158066364012550996100) (lf 139650191573046) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1098981675319459988) (lf 1044942875622441028) (lf 1098981675319459988) (lf 1098981675319459988)) (lf 7986798631) (lf 864780749122306076)) (node (node (lf 1302671) (lf 16845537416) (lf 1302671) (lf 1302671)) (node (lf 8523341871) (lf 1062957271447273520) (lf 8523341871) (lf 8523341871)) (lf 16175194343) (lf 7526983236581629083676)) (node (node (lf 303139) (lf 91269867372582) (lf 303139) (lf 303139)) (lf 59928820162573) (lf 1144050110474928310) (lf 138549069316126)) (node (node (lf 8633859947400709554314) (lf 90169080676388) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 8523620447) (lf 3227943) (lf 9371954890327439704108))) (node (node (node (lf 2617368583) (lf 138551351017536) (lf 2617368583) (lf 2617368583)) (node (lf 532533) (lf 17181098032) (lf 532533) (lf 532533)) (lf 128108608430249) (lf 107213658685480)) (node (node (lf 85771907383428) (lf 130852286693486) (lf 85771907383428) (lf 85771907383428)) (node (lf 140750441922748) (lf 107757508804676) (lf 140750441922748) (lf 140750441922748)) (lf 62129856946225) (lf 105563585773596)) (node (node (lf 125905692565637) (lf 138004279394352) (lf 125905692565637) (lf 125905692565637)) (lf 53331750395977) (lf 9445872513899808129212) (lf 8855301938875533361192)) (node (node (lf 1062952877763674252) (lf 129751499767888) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 17248821471) (lf 3227973) (lf 8265105211006091182126))) (node (node (node (lf 9597722763) (lf 123158993305676) (lf 9597722763) (lf 9597722763)) (node (lf 2056371) (lf 882795691481890852) (lf 2056371) (lf 2056371)) (lf 68727060930637) (lf 11678277678)) (node (node (lf 7896026205551422750854) (lf 137998105100300) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12027736550504451858498) (lf 1071986461069115472) (lf 12027736550504451858498) (lf 12027736550504451858498)) (lf 140753663525096) (lf 138548935098396)) (node (node (lf 127005875364007) (lf 138004279394374) (lf 127005875364007) (lf 127005875364007)) (lf 135254830145746) (lf 141304358904033) (lf 9371954888128416448552)) (node (node (lf 1071961176664260750) (lf 140746883989516) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 1925315) (lf 3408225) (lf 8855355988668131672116)))) (node (node (node (node (lf 1138821) (lf 105565330604086) (lf 1138821) (lf 1138821)) (node (lf 3557187621) (lf 78070694854670) (lf 3557187621) (lf 3557187621)) (lf 16443613413) (lf 3391869)) (node (node (lf 1171471) (lf 9298240000213807661152) (lf 1171471) (lf 1171471)) (node (lf 16980091061) (lf 140748494864420) (lf 16980091061) (lf 16980091061)) (lf 9298240007368016167084) (lf 1080976073842098252)) (node (node (lf 10671546511) (lf 138004279754856) (lf 10671546511) (lf 10671546511)) (lf 127556839309448) (lf 13798700558169410289718) (lf 105563719991326)) (node (node (lf 92919873962120) (lf 140754334695542) (lf 92919873962120) (lf 92919873962120)) (lf 1728715) (lf 3473693) (lf 9371846803936382615596))) (node (node (node (lf 4630814725) (lf 112163071557696) (lf 4630814725) (lf 4630814725)) (node (lf 135801968418967) (lf 134150351650896) (lf 135801968418967) (lf 135801968418967)) (lf 15638257831) (lf 900827138461597726)) (node (node (lf 1171597) (lf 10402988080) (lf 1171597) (lf 1171597)) (node (lf 12953575583) (lf 17180442672) (lf 12953575583) (lf 12953575583)) (lf 16175194287) (lf 92369446043676)) (node (node (lf 1400995) (lf 137999850012710) (lf 1400995) (lf 1400995)) (lf 990904631520952460) (lf 2072827) (lf 8264916056523206393896)) (node (node (lf 59926672416781) (lf 1044926382142717990) (lf 59926672416781) (lf 59926672416781)) (lf 8523603999) (lf 3457325) (lf 8264952088618760306734))) (node (node (node (lf 10134560903) (lf 112163608428616) (lf 10134560903) (lf 10134560903)) (node (lf 516139) (lf 10066985030) (lf 516139) (lf 516139)) (lf 1080992019110461640) (lf 810742501865848876)) (node (node (lf 100615985488019) (lf 17181139080) (lf 100615985488019) (lf 100615985488019)) (node (lf 1663171) (lf 140750642266180) (lf 1663171) (lf 1663171)) (lf 62129722695761) (lf 7896125283639350624284)) (node (node (lf 8412526040113556504708) (lf 17181138992) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1513262256791060552) (lf 115457101795695841518534718) (lf 8265042157312772997160)) (node (node (lf 26941189316623) (lf 882786900220870668) (lf 26941189316623) (lf 26941189316623)) (lf 942181) (lf 3211591) (lf 9371954891426951331886))) (node (node (node (lf 42334217805837) (lf 138552156323916) (lf 42334217805837) (lf 42334217805837)) (node (lf 1548349) (lf 1071946878650023972) (lf 1548349) (lf 1548349)) (lf 110016382146554406048989228) (lf 1008905283517022260)) (node (node (lf 1302683) (lf 1130531059214909452) (lf 1302683) (lf 1302683)) (node (lf 12027736550504384708614) (lf 8781713156148537688168) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 16443662547) (lf 6420241643651337650206)) (node (node (lf 8486322021408760414342) (lf 17181925446) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 1108007568553951382) (lf 141304224555201) (lf 8264925065921484406828)) (node (node (lf 62125695688749) (lf 738671712278970382) (lf 62125695688749) (lf 62125695688749)) (lf 1597603) (lf 3211625) (lf 12080283700)))) (node (node (node (node (lf 1138823) (lf 12214501430) (lf 1138823) (lf 1138823)) (node (lf 134702322573461) (lf 90169886162980) (lf 134702322573461) (lf 134702322573461)) (lf 16443547813) (lf 3539325)) (node (node (lf 1215997190170861578) (lf 9372081019704308629600) (lf 1215997190170861578) (lf 1215997190170861578)) (node (lf 1564735) (lf 1044926379994775590) (lf 1564735) (lf 1564735)) (lf 9298240007367613317292) (lf 1080987066810892384)) (node (node (lf 1302685) (lf 10403102768) (lf 1302685) (lf 1302685)) (lf 1679563) (lf 140204310323415) (lf 10603888670)) (node (node (lf 127554691563656) (lf 9933226054) (lf 127554691563656) (lf 127554691563656)) (lf 9224371956932425629850) (lf 3408159) (lf 112161729380396))) (node (node (node (lf 13221568645) (lf 12885590080) (lf 13221568645) (lf 13221568645)) (node (lf 1107989974220161190) (lf 882795696984981540) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 1908841) (lf 774711505823563816)) (node (node (lf 10134659219) (lf 10402988102) (lf 10134659219) (lf 10134659219)) (node (lf 17114325175) (lf 17180524592) (lf 17114325175) (lf 17114325175)) (lf 17114718439) (lf 95667980976156)) (node (node (lf 88255274378863047984037892) (lf 140754334040102) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1062970472097415308) (lf 2072701) (lf 95668786282536)) (node (node (lf 90673421238059478307651596) (lf 127552476479536) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 1827031) (lf 3506491) (lf 864786791604420654))) (node (node (node (lf 11208417415) (lf 131954818023496) (lf 11208417415) (lf 11208417415)) (node (lf 1548459) (lf 7231871364596804927524) (lf 1548459) (lf 1548459)) (lf 1080992018976014504) (lf 94568939421740)) (node (node (lf 118208171532423) (lf 738675560435449868) (lf 118208171532423) (lf 118208171532423)) (node (lf 97926681115941660810297348) (lf 1098986069003206724) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 13577312605488510795824) (lf 10469670940)) (node (node (lf 88859811120682653817520134) (lf 138001863278660) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 16309215443) (lf 9445881521099734106334) (lf 8265060171711282511912)) (node (node (lf 91277957943850287122169870) (lf 7231862344203410636812) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 1990885) (lf 3342663) (lf 100067638165556))) (node (node (node (lf 13758472331) (lf 15033172052) (lf 13758472331) (lf 13758472331)) (node (lf 4094074925) (lf 882795692287361060) (lf 4094074925) (lf 4094074925)) (lf 130307900154029) (lf 900827140743299136)) (node (node (lf 156132597514252) (lf 1130493675953225742) (lf 156132597514252) (lf 156132597514252)) (lf 57729259987013) (lf 2007157) (lf 94568603549726)) (node (node (lf 2751782949) (lf 138004682096720) (lf 2751782949) (lf 2751782949)) (lf 696393) (lf 1157564758318907584) (lf 8855247897879028072492)) (node (node (lf 35737416605737) (lf 7231862345302922264590) (lf 35737416605737) (lf 35737416605737)) (lf 7852597349) (lf 3309933) (lf 9298122882434240004148)))) (node (node (node (node (lf 1204363) (lf 9298167919530025418806) (lf 1204363) (lf 1204363)) (node (lf 1098981675319574692) (lf 107762072191024) (lf 1098981675319574692) (lf 1098981675319574692)) (lf 7047274535) (lf 3473791)) (node (node (lf 1171595) (lf 85221547507724) (lf 1171595) (lf 1171595)) (node (lf 4228309039) (lf 91264834388006) (lf 4228309039) (lf 4228309039)) (lf 140203907735787) (lf 16912769148)) (node (node (lf 1581213) (lf 137999715532836) (lf 1581213) (lf 1581213)) (lf 1663115) (lf 1144050111280365782) (lf 123155906297886)) (node (node (lf 11611234443) (lf 107762206965828) (lf 11611234443) (lf 11611234443)) (lf 16980353229) (lf 3178789) (lf 117659287601196))) (node (node (node (lf 11074183301) (lf 9298122889031309770816) (lf 11074183301) (lf 11074183301)) (node (lf 4362526773) (lf 1062939682080129060) (lf 4362526773) (lf 4362526773)) (lf 13282160193960348811304) (lf 900812295390167080)) (node (node (lf 7748434236364146507923) (lf 127553751810152) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1581121) (lf 1071986461069115440) (lf 1581121) (lf 1581121)) (lf 9372026984762366017710) (lf 98966515908636)) (node (node (lf 99517145063557) (lf 16844898352) (lf 99517145063557) (lf 99517145063557)) (lf 15973564558) (lf 139104664527069) (lf 7379517376979811090472)) (node (node (lf 130303739076749) (lf 1044942874817134660) (lf 130303739076749) (lf 130303739076749)) (lf 1826975) (lf 3522881) (lf 109962840309806))) (node (node (node (lf 13490004101) (lf 13690896460) (lf 13490004101) (lf 13490004101)) (node (lf 1564843) (lf 8707610890496253411364) (lf 1564843) (lf 1564843)) (lf 16040943819) (lf 11544059948)) (node (node (lf 963857191810515078) (lf 137998104920076) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 918844288368394372) (lf 130849266335814) (lf 918844288368394372) (lf 918844288368394372)) (lf 141303419347177) (lf 8855446047466539712540)) (node (node (lf 100616656707719) (lf 1130537660042870852) (lf 100616656707719) (lf 100616656707719)) (lf 7852433477) (lf 9408965512754617893054) (lf 117659019165736)) (node (node (lf 131403384938639) (lf 9076536751577721241612) (lf 131403384938639) (lf 131403384938639)) (lf 1990887) (lf 3293521) (lf 105565196386356))) (node (node (node (lf 13758472325) (lf 1144052852273938516) (lf 13758472325) (lf 13758472325)) (node (lf 8389107757) (lf 1044925280483328036) (lf 8389107757) (lf 8389107757)) (lf 139104396091597) (lf 1135012670153392192)) (node (node (lf 12684861589) (lf 137998239399950) (lf 12684861589) (lf 12684861589)) (lf 5436416069) (lf 139104664576181) (lf 8264952079822667284510)) (node (node (lf 3288670245) (lf 1062977065811017832) (lf 3288670245) (lf 3288670245)) (lf 1810643) (lf 3383707) (lf 100067101294636)) (node (node (lf 11216124826914795126824) (lf 8707601871202370748430) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 7315693605) (lf 3408241) (lf 9298167918430513791028))))) (node (node (node (node (node (lf 90117) (lf 139650057355316) (lf 90117) (lf 90117)) (node (lf 12282388627) (lf 140747018207246) (lf 12282388627) (lf 12282388627)) (lf 16443580645) (lf 3187075)) (node (node (lf 112710479093893) (lf 138552827412566) (lf 112710479093893) (lf 112710479093893)) (node (lf 16980123837) (lf 1071946878650286116) (lf 16980123837) (lf 16980123837)) (lf 130307497500845) (lf 112163272949836)) (node (node (lf 1288081172555055118) (lf 10403086384) (lf 1288081172555055118) (lf 1288081172555055118)) (lf 15570903236) (lf 134706416615604) (lf 7896071241543333707806)) (node (node (lf 128104447402149) (lf 140754334580840) (lf 128104447402149) (lf 128104447402149)) (lf 1827019) (lf 3244303) (lf 7896107278036934131756))) (node (node (node (lf 1089541) (lf 8265042170506912530496) (lf 1089541) (lf 1089541)) (node (lf 1499191) (lf 1062957274131955780) (lf 1499191) (lf 1499191)) (lf 6912794663) (lf 900827138327379996)) (node (node (lf 1433743) (lf 90170356465700) (lf 1433743) (lf 1433743)) (node (lf 8523341855) (lf 140750642249776) (lf 8523341855) (lf 8523341855)) (lf 132507192058031) (lf 8264852999531353325596)) (node (node (lf 319523) (lf 137999849750566) (lf 319523) (lf 319523)) (lf 59928551661581) (lf 9372058511608756486326) (lf 139648580960286)) (node (node (lf 1417261) (lf 90169080938532) (lf 1417261) (lf 1417261)) (lf 6510338079) (lf 3309863) (lf 131952938975276))) (node (node (node (lf 4764852231) (lf 139650862661696) (lf 4764852231) (lf 4764852231)) (node (lf 434217) (lf 107762206425156) (lf 434217) (lf 434217)) (lf 132506789388457) (lf 1080956280485314600)) (node (node (lf 98966516703378) (lf 138004682309742) (lf 98966516703378) (lf 98966516703378)) (node (lf 565315) (lf 1044942872669372484) (lf 565315) (lf 565315)) (lf 62129856913489) (lf 900805693018800156)) (node (node (lf 8412526040113757855906) (lf 129752774836272) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 62127843418185) (lf 9335178535360133824700) (lf 105564391079976)) (node (node (lf 8707709974640019669132) (lf 134149546344528) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 17248821469) (lf 3260741) (lf 8855446057362144362542))) (node (node (node (lf 11476787339) (lf 9298167931624653324364) (lf 11476787339) (lf 11476787339)) (node (lf 1400987) (lf 90164651491364) (lf 1400987) (lf 1400987)) (lf 68727060930605) (lf 819754099167117364)) (node (node (lf 237595) (lf 85221547048972) (lf 237595) (lf 237595)) (node (lf 12027664485213765386246) (lf 1099008059235991632) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 1990771) (lf 139648446742556)) (node (node (lf 6715398561535624495238) (lf 129752774836294) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 122060220809366) (lf 141304358904001) (lf 131952670539816)) (node (node (lf 1071961176664227982) (lf 1062926485121712140) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 1925283) (lf 3514795) (lf 112162266251316)))) (node (node (node (node (lf 1204357) (lf 109963377180726) (lf 1204357) (lf 1204357)) (node (lf 7852171301) (lf 1153052356020912142) (lf 7852171301) (lf 7852171301)) (lf 15906676933) (lf 3416479)) (node (node (lf 9961448981879698046982) (lf 9372026976508780085344) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 12684992669) (lf 8781695104366632828964) (lf 12684992669) (lf 12684992669)) (lf 8855504637150434525356) (lf 1335380)) (node (node (lf 12819095703) (lf 129752775164012) (lf 12819095703) (lf 12819095703)) (lf 15570903176) (lf 140204310421719) (lf 109961766567966)) (node (node (lf 127554691580068) (lf 10067542152) (lf 127554691580068) (lf 127554691580068)) (lf 2056403) (lf 3490077) (lf 918828887621337132))) (node (node (node (lf 9463472261) (lf 963875879145603136) (lf 9463472261) (lf 9463472261)) (node (lf 105015642742935) (lf 1099005862360285288) (lf 105015642742935) (lf 105015642742935)) (lf 16577847527) (lf 10940039198)) (node (node (lf 1171593) (lf 16845439024) (lf 1171593) (lf 1171593)) (node (lf 17114341567) (lf 127550328799280) (lf 17114341567) (lf 17114341567)) (lf 17114718443) (lf 94568469331996)) (node (node (lf 1466531) (lf 1130531060959739942) (lf 1466531) (lf 1466531)) (lf 1062962225558880396) (lf 2089211) (lf 94569274638376)) (node (node (lf 59926403915789) (lf 140748629540902) (lf 59926403915789) (lf 59926403915789)) (lf 15101321431) (lf 3457327) (lf 819750795330633774))) (node (node (node (lf 11208302727) (lf 13422461000) (lf 11208302727) (lf 11208302727)) (node (lf 94905178124558540946620442) (lf 127553416003654) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 1080992019110461608) (lf 864785697394393132)) (node (node (lf 118208171532435) (lf 17181925512) (lf 118208171532435) (lf 118208171532435)) (node (lf 1728707) (lf 1044942872669454404) (lf 1728707) (lf 1728707)) (lf 62129722695729) (lf 112160655638556)) (node (node (lf 30239724216359) (lf 17181925424) (lf 30239724216359) (lf 30239724216359)) (lf 1513271052884082760) (lf 141304358953199) (lf 8855337967672552390696)) (node (node (lf 61026184060967) (lf 738672811656380428) (lf 61026184060967) (lf 61026184060967)) (lf 876647) (lf 3227975) (lf 131953073193006))) (node (node (node (lf 9887797121270128132100) (lf 139651667968076) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 4362575917) (lf 1107975676205858852) (lf 4362575917) (lf 4362575917)) (lf 139104396091627) (lf 12080930868)) (node (node (lf 1269907) (lf 1062934733606715404) (lf 1269907) (lf 1269907)) (lf 1646665) (lf 16577880275) (lf 7084324430306089467934)) (node (node (lf 8486322024707295297670) (lf 138004279394384) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 712789) (lf 141303419248833) (lf 95669054717996)) (node (node (lf 35737416622121) (lf 738672811790598158) (lf 35737416622121) (lf 35737416622121)) (lf 8929278100447367282850) (lf 3228009) (lf 1135006070466052148)))) (node (node (node (node (lf 1204359) (lf 117659958689846) (lf 1204359) (lf 1204359)) (node (lf 134702859460757) (lf 90169886244900) (lf 134702859460757) (lf 134702859460757)) (lf 15369543845) (lf 3359103)) (node (node (lf 1215997190170861574) (lf 138554572243056) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 4362592303) (lf 140748628820006) (lf 4362592303) (lf 4362592303)) (lf 1957999) (lf 1080987068958376032)) (node (node (lf 15100797085) (lf 138004279771240) (lf 15100797085) (lf 15100797085)) (lf 15772262603) (lf 140204310323383) (lf 8265105202209998159902)) (node (node (lf 1400875) (lf 9933226064) (lf 1400875) (lf 1400875)) (lf 15101305037) (lf 3473695) (lf 1080958476085788716))) (node (node (node (lf 10000375941) (lf 1135012667535818816) (lf 10000375941) (lf 10000375941)) (node (lf 1107989974220161174) (lf 90170020380708) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 13282160193960349040712) (lf 783718705078321192)) (node (node (lf 14161191059) (lf 16845439046) (lf 14161191059) (lf 14161191059)) (node (lf 12819226783) (lf 1062977062656868400) (lf 12819226783) (lf 12819226783)) (lf 140203773452463) (lf 7379508363183486566428)) (node (node (lf 88255274414891845003001860) (lf 107762541953072) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 16040681615) (lf 1711436586065756220) (lf 7527082322370501181480)) (node (node (lf 90673421238059478307602444) (lf 17180983344) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 17114587351) (lf 3350935) (lf 8265006131814288850990))) (node (node (node (lf 11342520455) (lf 138551887888456) (lf 11342520455) (lf 11342520455)) (node (lf 1548443) (lf 747687702794911780) (lf 1548443) (lf 1548443)) (lf 7449976939) (lf 1008900885470511148)) (node (node (lf 118209782210711) (lf 747682759690207244) (lf 118209782210711) (lf 118209782210711)) (node (lf 125907840344261) (lf 140750642348100) (lf 125907840344261) (lf 125907840344261)) (lf 132507192107241) (lf 1134992876326518812)) (node (node (lf 88859811120685952352403462) (lf 1130531062973005892) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 14430134419) (lf 9445881521099734106302) (lf 112161460944936)) (node (node (lf 96218744414351) (lf 738667309400621068) (lf 96218744414351) (lf 96218744414351)) (lf 1876163) (lf 3178833) (lf 9297978767246163886132))) (node (node (node (lf 95118293049483) (lf 16107044948) (lf 95118293049483) (lf 95118293049483)) (node (lf 4094074909) (lf 8560172045895129923620) (lf 4094074909) (lf 4094074909)) (lf 139104396091621) (lf 1080969474624847936)) (node (node (lf 156134677913626) (lf 137998239137806) (lf 156134677913626) (lf 156134677913626)) (lf 5436416071) (lf 68727329169461) (lf 7084333437505344225310)) (node (node (lf 3288670247) (lf 138005084799056) (lf 3288670247) (lf 3288670247)) (lf 794697) (lf 1157563658807279808) (lf 98967589650476)) (node (node (lf 62125695672361) (lf 738668408912248846) (lf 62125695672361) (lf 62125695672361)) (lf 7047258181) (lf 3162479) (lf 9371909858729212428340)))) (node (node (node (node (lf 1597579) (lf 9371954895824997842998) (lf 1597579) (lf 1597579)) (node (lf 1098981675319574676) (lf 134150351650864) (lf 1098981675319574676) (lf 1098981675319574676)) (lf 7449927751) (lf 3506559)) (node (node (lf 11745222791) (lf 137998105640972) (lf 11745222791) (lf 11745222791)) (node (lf 4228309023) (lf 1153052357631524902) (lf 4228309023) (lf 4228309023)) (lf 16175194347) (lf 16913031292)) (node (node (lf 1843357) (lf 1130531060825522212) (lf 1843357) (lf 1843357)) (lf 1679437) (lf 1144050111280365750) (lf 9298167906335885885470)) (node (node (lf 15772000427) (lf 10067443792) (lf 15772000427) (lf 15772000427)) (lf 14832738461) (lf 3195173) (lf 8855446056262632734764))) (node (node (node (lf 13221666949) (lf 9371909865326282195008) (lf 13221666949) (lf 13221666949)) (node (lf 450613) (lf 91269531828262) (lf 450613) (lf 450613)) (lf 13282160193960214593576) (lf 900827139132686376)) (node (node (lf 99516339626131) (lf 138004279656552) (lf 99516339626131) (lf 99516339626131)) (node (lf 1441187619047702576) (lf 140753326932016) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 1974385) (lf 8264961085922410414108)) (node (node (lf 125905424130181) (lf 10402529328) (lf 125905424130181) (lf 125905424130181)) (lf 130856783528078) (lf 9445872513900345131228) (lf 8264961092519480180776)) (node (node (lf 846771849111306380) (lf 9127460934) (lf 846771849111306380) (lf 846771849111306380)) (lf 17114587295) (lf 3547567) (lf 8265060175009817395246))) (node (node (node (lf 13490266249) (lf 8265105227498765598796) (lf 13490266249) (lf 13490266249)) (node (lf 2056383) (lf 8781397866791225835556) (lf 2056383) (lf 2056383)) (lf 16040943787) (lf 1135001675037114412)) (node (node (lf 963870386419851410) (lf 882790748511567884) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 8412634141899923931268) (lf 17180524614) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 132507124990184) (lf 123155772080156)) (node (node (lf 127005875314855) (lf 140754334285892) (lf 127005875314855) (lf 127005875314855)) (lf 1761367) (lf 141304359002353) (lf 8855446054063609479208)) (node (node (lf 855780147877691534) (lf 1153011673955860492) (lf 855780147877691534) (lf 855780147877691534)) (lf 1892547) (lf 3539291) (lf 900818887158333492))) (node (node (node (lf 11611119757) (lf 8855446079352376918102) (lf 11611119757) (lf 11611119757)) (node (lf 8389107741) (lf 1062939679261245476) (lf 8389107741) (lf 8389107741)) (lf 139104396091565) (lf 918844288233209928)) (node (node (lf 14832345237) (lf 1130531059349127182) (lf 14832345237) (lf 14832345237)) (lf 57729796874309) (lf 139104664461493) (lf 98966650126366)) (node (node (lf 57727649128485) (lf 1130533264412213352) (lf 57727649128485) (lf 57727649128485)) (lf 1810635) (lf 3195149) (lf 7896071249239915102252)) (node (node (lf 3691421747) (lf 8781388847497343172622) (lf 3691421747) (lf 3691421747)) (lf 7852564549) (lf 3482023) (lf 9371954894725486215220))))) (node (node (node (node (node (lf 90119) (lf 9372080995515052818484) (lf 90119) (lf 90119)) (node (lf 16308953267) (lf 882783596988366862) (lf 16308953267) (lf 16308953267)) (lf 15638241477) (lf 3219847)) (node (node (lf 112711552966797) (lf 139652339056726) (lf 112711552966797) (lf 112711552966797)) (node (lf 12685058221) (lf 1098968476817162276) (lf 12685058221) (lf 12685058221)) (lf 139104127393965) (lf 1008918477656555596)) (node (node (lf 1288081174635470874) (lf 138001863835716) (lf 1288081174635470874) (lf 1288081174635470874)) (lf 13490487432) (lf 138554908639412) (lf 8265006123018195828766)) (node (node (lf 128104447402121) (lf 1130534364192292972) (lf 128104447402121) (lf 128104447402121)) (lf 2056415) (lf 3375389) (lf 8855337969871575646252))) (node (node (node (lf 2483134469) (lf 109964048269376) (lf 2483134469) (lf 2483134469)) (node (lf 7986405415) (lf 9932767302) (lf 7986405415) (lf 7986405415)) (lf 16040927463) (lf 10940022812)) (node (node (lf 11745222795) (lf 91269868093478) (lf 11745222795) (lf 11745222795)) (node (lf 12953575607) (lf 5369282608) (lf 12953575607) (lf 12953575607)) (lf 17114734831) (lf 86871887822876)) (node (node (lf 1351843) (lf 137999849930790) (lf 1351843) (lf 1351843)) (lf 130305886822541) (lf 1024123) (lf 6641602578033813061672)) (node (node (lf 26941055082509) (lf 1044925282631090212) (lf 26941055082509) (lf 26941055082509)) (lf 8523604055) (lf 3326247) (lf 138550008840236))) (node (node (node (lf 4765048839) (lf 9372081002112122585152) (lf 4765048839) (lf 4765048839)) (node (lf 532521) (lf 107762206507076) (lf 532521) (lf 532521)) (lf 128108474212521) (lf 11275624488)) (node (node (lf 98966046916740) (lf 134150821576820) (lf 98966046916740) (lf 98966046916740)) (node (lf 581699) (lf 1062957271447289924) (lf 581699) (lf 581699)) (lf 62129856913457) (lf 7896107269240841109532)) (node (node (lf 8412490009117514285188) (lf 138004547862576) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 62128917192781) (lf 14093884496544902398014) (lf 7527172394363048755240)) (node (node (lf 1062952877763625100) (lf 6051171644292049518604) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 140752589668572) (lf 3293509) (lf 123156980039726))) (node (node (node (lf 7453250302387237781643) (lf 9371954907919625748556) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 2056363) (lf 90165322580004) (lf 2056363) (lf 2056363)) (lf 62129722466349) (lf 864790095440904244)) (node (node (lf 253979) (lf 137998105182220) (lf 253979) (lf 253979)) (node (lf 12027736542807803314182) (lf 140753326932048) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 7986913395) (lf 8264898036627138740254)) (node (node (lf 8486322024707362447522) (lf 138004547862598) (lf 8486322024707362447522) (lf 8486322024707362447522)) (lf 135254360342678) (lf 141304224686305) (lf 139649252048936)) (node (node (lf 26941189365801) (lf 1062926485121794060) (lf 26941189365801) (lf 26941189365801)) (lf 1990851) (lf 3539297) (lf 9298077846437966217268)))) (node (node (node (node (lf 1335429) (lf 8265060179407863906358) (lf 1335429) (lf 1335429)) (node (lf 99517816152213) (lf 747687708029403172) (lf 99517816152213) (lf 99517816152213)) (lf 15906676901) (lf 3473789)) (node (node (lf 1215988393071165446) (lf 138553498501216) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 16980091053) (lf 9076843009546522525732) (lf 16980091053) (lf 16980091053)) (lf 9298240007368015970476) (lf 1597524)) (node (node (lf 14966579351) (lf 138004548190316) (lf 14966579351) (lf 14966579351)) (lf 127556839309448) (lf 140204310421687) (lf 8265060166213724373022)) (node (node (lf 1044928033423917192) (lf 9933226032) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 2056395) (lf 3522845) (lf 8265060173910305767468))) (node (node (node (lf 10000343173) (lf 1008911876090396736) (lf 10000343173) (lf 10000343173)) (node (lf 135801968320663) (lf 747687708163620900) (lf 135801968320663) (lf 135801968320663)) (lf 16040911015) (lf 13087522846)) (node (node (lf 1155209) (lf 107762542510148) (lf 1155209) (lf 1155209)) (node (lf 12819292335) (lf 129749620490288) (lf 12819292335) (lf 12819292335)) (lf 140203773485231) (lf 7379481341585722294300)) (node (node (lf 1351717) (lf 1062940781927301158) (lf 1351717) (lf 1351717)) (lf 1062970472097464460) (lf 2056435) (lf 7379481348182792060968)) (node (node (lf 90673421238059478307651620) (lf 107761266884656) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 1843423) (lf 3178801) (lf 8264961095818015064110))) (node (node (node (lf 10134610055) (lf 117661166649416) (lf 10134610055) (lf 10134610055)) (node (lf 1564861) (lf 127553416003664) (lf 1564861) (lf 1564861)) (lf 1049465172316979368) (lf 918828892922937388)) (node (node (lf 118209782145171) (lf 1130481581190922252) (lf 118209782145171) (lf 118209782145171)) (node (lf 1613893) (lf 1062957271447371844) (lf 1613893) (lf 1613893)) (lf 62129722499121) (lf 963856087936303132)) (node (node (lf 88858040197222780681601030) (lf 138001863196740) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 1513271053890756680) (lf 141304358953183) (lf 109962437656616)) (node (node (lf 61026184060943) (lf 6125057699778824273932) (lf 61026184060943) (lf 61026184060943)) (lf 1892581) (lf 3260743) (lf 138550143057966))) (node (node (node (lf 10537246859) (lf 1080981565829988436) (lf 10537246859) (lf 10537246859)) (node (lf 4362575901) (lf 140748494602276) (lf 4362575901) (lf 4362575901)) (lf 139104127639757) (lf 864791194952532022)) (node (node (lf 1269899) (lf 1130533258238197772) (lf 1269899) (lf 1269899)) (lf 44535120453701) (lf 16577880243) (lf 8264916051025648255006)) (node (node (lf 1384489) (lf 129752774836304) (lf 1384489) (lf 1384489)) (lf 794711) (lf 1157564759124345056) (lf 7527082324569524437036)) (node (node (lf 62125695688745) (lf 6125057700878335901710) (lf 62125695688745) (lf 62125695688745)) (lf 1876069) (lf 3309929) (lf 8265105214304626065460)))) (node (node (node (node (lf 1335431) (lf 8855446061760190873654) (lf 1335431) (lf 1335431)) (node (lf 134702322458773) (lf 1044925283436396580) (lf 134702322458773) (lf 134702322458773)) (lf 7449944167) (lf 3383707)) (node (node (lf 10671480971) (lf 139654083887216) (lf 10671480971) (lf 10671480971)) (node (lf 4362592287) (lf 882796791127900198) (lf 4362592287) (lf 4362592287)) (lf 69826572574767) (lf 15033720928)) (node (node (lf 1581215) (lf 17181925526) (lf 1581215) (lf 1581215)) (lf 13758980235) (lf 140204310192311) (lf 117658348077086)) (node (node (lf 3154485291) (lf 134150351814772) (lf 3154485291) (lf 3154485291)) (lf 16980386013) (lf 3490079) (lf 11543412780))) (node (node (node (lf 11074117765) (lf 8265105220901695832128) (lf 11074117765) (lf 11074117765)) (node (lf 1107986125593821334) (lf 90170020462628) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 108807456308923179341512744) (lf 810740302842593320)) (node (node (lf 12013723795) (lf 10402988112) (lf 12013723795) (lf 12013723795)) (node (lf 17114325167) (lf 1071984262045827120) (lf 17114325167) (lf 17114325167)) (lf 16040911023) (lf 810733700471226396)) (node (node (lf 99517413531813) (lf 138001863180336) (lf 99517413531813) (lf 99517413531813)) (lf 15973728458) (lf 1711436586065690684) (lf 8264952085320225423400)) (node (node (lf 130303739125925) (lf 107761266901060) (lf 130303739125925) (lf 130303739125925)) (lf 14967038111) (lf 3375425) (lf 105564793733166))) (node (node (node (lf 13490004103) (lf 139651399532616) (lf 13490004103) (lf 13490004103)) (node (lf 2056381) (lf 747687703466000420) (lf 2056381) (lf 2056381)) (lf 16040960235) (lf 1008913530458210348)) (node (node (lf 118209782145159) (lf 1130494775330652172) (lf 118209782145159) (lf 118209782145159)) (node (lf 112713432342661) (lf 127550328799302) (lf 112713432342661) (lf 112713432342661)) (lf 141303419363565) (lf 8265105201110486532124)) (node (node (lf 100617059377319) (lf 1062957274601717828) (lf 100617059377319) (lf 100617059377319)) (lf 16309182611) (lf 9445881521099733975230) (lf 9298077839840896450600)) (node (node (lf 131403384971431) (lf 738667310071709708) (lf 131403384971431) (lf 131403384971431)) (lf 1876131) (lf 3211601) (lf 864790090139303988))) (node (node (node (lf 10537246853) (lf 16912449620) (lf 10537246853) (lf 10537246853)) (node (lf 8389107765) (lf 9076680879959936892964) (lf 8389107765) (lf 8389107765)) (lf 132507057823949) (lf 12886237248)) (node (node (lf 1279055281468424204) (lf 1130511268139532302) (lf 1279055281468424204) (lf 1279055281468424204)) (lf 57729796874311) (lf 13724936101522781667380) (lf 8264925058224903012382)) (node (node (lf 57727649128487) (lf 138005219033168) (lf 57727649128487) (lf 57727649128487)) (lf 12765696389844098957338) (lf 3514795) (lf 9297969755648862617644)) (node (node (lf 62126769446957) (lf 738668409583337486) (lf 62126769446957) (lf 62126769446957)) (lf 7047258149) (lf 3285391) (lf 8855446060660679245876)))) (node (node (node (node (lf 1335443) (lf 131953610063926) (lf 1335443) (lf 1335443)) (node (lf 1098977826827436180) (lf 107762072207428) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 7449927719) (lf 756694358065217564)) (node (node (lf 1171591) (lf 85221681725454) (lf 1171591) (lf 1171591)) (node (lf 8523341879) (lf 107756837699632) (lf 8523341879) (lf 8523341879)) (lf 132507192090799) (lf 17046986878)) (node (node (lf 1843393) (lf 1062939682415673380) (lf 1843393) (lf 1843393)) (lf 59928820162629) (lf 1144050111280234678) (lf 9371954882630858309662)) (node (node (lf 11745452171) (lf 17181098120) (lf 11745452171) (lf 11745452171)) (lf 16980353181) (lf 3260709) (lf 123156845821996))) (node (node (node (lf 13221798021) (lf 123158187999296) (lf 13221798021) (lf 13221798021)) (node (lf 532535) (lf 1062940781591756838) (lf 532535) (lf 532535)) (lf 132506789404873) (lf 918826693899681832)) (node (node (lf 99516339626117) (lf 129752775065708) (lf 99516339626117) (lf 99516339626117)) (node (lf 17248559295) (lf 140753461166128) (lf 17248559295) (lf 17248559295)) (lf 62129856946281) (lf 100066027552796)) (node (node (lf 99517413499013) (lf 16844980272) (lf 99517413499013) (lf 99517413499013)) (lf 15973728398) (lf 9445872513900345131196) (lf 100066832859176)) (node (node (lf 1062952877763674276) (lf 127552476479558) (lf 1062952877763674276) (lf 1062952877763674276)) (lf 1843297) (lf 3178821) (lf 11677630510))) (node (node (node (lf 900812293645844612) (lf 117661435084876) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1466539) (lf 9002758795676143108132) (lf 1466539) (lf 1466539)) (lf 9224444023324234301610) (lf 864786796906020910)) (node (node (lf 963870385950048390) (lf 1130511268005314572) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1026930679425286276) (lf 1062977062656868432) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 140753663541484) (lf 9371954881531346681884)) (node (node (lf 127004935774343) (lf 10402529350) (lf 127004935774343) (lf 127004935774343)) (lf 7986667591) (lf 141304359002337) (lf 123156577386536)) (node (node (lf 1071961176664260774) (lf 76970511958028) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 1892515) (lf 3318163) (lf 7896107282434980642868))) (node (node (node (lf 13758603405) (lf 123159664394326) (lf 13758603405) (lf 13758603405)) (node (lf 12953559221) (lf 140748494782500) (lf 12953559221) (lf 12953559221)) (lf 132507057627309) (lf 13423108168)) (node (node (lf 8117414155484147122316) (lf 1062934733740933134) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 7047028805) (lf 138554908754148) (lf 8264961087021922041886)) (node (node (lf 7046766629) (lf 1130534363923857512) (lf 7046766629) (lf 7046766629)) (lf 2056413) (lf 3244301) (lf 8265006130714777223212)) (node (node (lf 12282405043) (lf 9002749776382260445198) (lf 12282405043) (lf 12282405043)) (lf 7852564517) (lf 3277173) (lf 131953475846196))))) (node (node (node (node (node (lf 1106053) (lf 8265006136212335362102) (lf 1106053) (lf 1106053)) (node (lf 16308920467) (lf 882783597659455502) (lf 16308920467) (lf 16308920467)) (lf 15638241445) (lf 3375485)) (node (node (lf 7527046286980775231620) (lf 131956428636256) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12685058205) (lf 1107975676206120996) (lf 12685058205) (lf 12685058205)) (lf 9298240007368016167116) (lf 1008918479804039244)) (node (node (lf 10551960982613777399822) (lf 16845537360) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 127556839309448) (lf 2023543) (lf 8855301933377975222302)) (node (node (lf 128104447385737) (lf 1130537662727225452) (lf 128104447385737) (lf 128104447385737)) (lf 1826971) (lf 3391773) (lf 109962706092076))) (node (node (node (lf 4630618117) (lf 8265060184905422045248) (lf 4630618117) (lf 4630618117)) (node (lf 100617327796375) (lf 127553281785926) (lf 100617327796375) (lf 100617327796375)) (lf 16577798375) (lf 13087506460)) (node (node (lf 9597722761) (lf 137999850471462) (lf 9597722761) (lf 9597722761)) (node (lf 12953575599) (lf 129749620408368) (lf 12953575599) (lf 12953575599)) (lf 140203907735727) (lf 8264898035527627112476)) (node (node (lf 1368227) (lf 91269867634726) (lf 1368227) (lf 1368227)) (lf 1062970472097464516) (lf 1040507) (lf 7379472340983537303592)) (node (node (lf 59926672416805) (lf 91268592304166) (lf 59926672416805) (lf 59926672416805)) (lf 6376054815) (lf 3391789) (lf 139649520484396))) (node (node (node (lf 9597689991) (lf 8855355999663247949896) (lf 9597689991) (lf 9597689991)) (node (lf 499755) (lf 1044942875756658756) (lf 499755) (lf 499755)) (lf 132506789159081) (lf 13087604776)) (node (node (lf 98966516703364) (lf 138005219180662) (lf 98966516703364) (lf 98966516703364)) (node (lf 1614019) (lf 1071964470836248644) (lf 1614019) (lf 1614019)) (lf 62129856716849) (lf 109961632350236)) (node (node (lf 8412526037914533249156) (lf 134150821412912) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 12396716473473078755400) (lf 14093884496544365527102) (lf 7896107275837910876200)) (node (node (lf 1433647) (lf 738671712144752652) (lf 1433647) (lf 1433647)) (lf 843877) (lf 3162439) (lf 9298167915131978907694))) (node (node (node (lf 1155085) (lf 131955086458956) (lf 1155085) (lf 1155085)) (node (lf 9224227824150015983770) (lf 1044925280483147812) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 68726792233005) (lf 900818892459933748)) (node (node (lf 1286299) (lf 1044920335097200652) (lf 1286299) (lf 1286299)) (node (lf 98531217821732469624815622) (lf 140753863868496) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 16577896691) (lf 92369580261406)) (node (node (lf 8486285992611741450374) (lf 138004682096710) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 135254830145686) (lf 141304224686273) (lf 7379481350381815316524)) (node (node (lf 35737416622125) (lf 1098955282677628940) (lf 35737416622125) (lf 35737416622125)) (lf 1990819) (lf 3178857) (lf 963869282075836468)))) (node (node (node (node (lf 1597573) (lf 112162400469046) (lf 1597573) (lf 1597573)) (node (lf 134702322573477) (lf 90169885982756) (lf 134702322573477) (lf 134702322573477)) (lf 16443547845) (lf 3506557)) (node (node (lf 1215997189164187654) (lf 139653010145376) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 16980091037) (lf 882796790993518630) (lf 16980091037) (lf 16980091037)) (lf 9298226494919463764140) (lf 14362894422)) (node (node (lf 8191210140077751713934) (lf 138005085061236) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 1663051) (lf 135805995245751) (lf 112160789856286)) (node (node (lf 127554691580040) (lf 107762072748100) (lf 127554691580040) (lf 127554691580040)) (lf 1663131) (lf 3359007) (lf 8855355984270085161004))) (node (node (node (lf 11074084997) (lf 1080969471202066496) (lf 11074084997) (lf 11074084997)) (node (lf 855784546461073558) (lf 90170020200484) (lf 855784546461073558) (lf 855784546461073558)) (lf 16577781927) (lf 1144003926154002462)) (node (node (lf 9530605704) (lf 138001863737412) (lf 9530605704) (lf 9530605704)) (node (lf 12819292319) (lf 130849266335792) (lf 12819292319) (lf 12819292319)) (lf 16040943791) (lf 8264925057125391384604)) (node (node (lf 29140078370853) (lf 1130533259983028262) (lf 29140078370853) (lf 29140078370853)) (lf 8707854107422429315212) (lf 2056427) (lf 8264925063722461151272)) (node (node (lf 90673421184014633310388236) (lf 9127460912) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (lf 17114603743) (lf 3391803) (lf 100067235512366))) (node (node (node (lf 11208351879) (lf 123158724870216) (lf 11208351879) (lf 11208351879)) (node (lf 1548467) (lf 747687701318516772) (lf 1548467) (lf 1548467)) (lf 1080992019110232232) (lf 918841537910636588)) (node (node (lf 100615985488007) (lf 137998776762380) (lf 100615985488007) (lf 100615985488007)) (node (lf 97926681079912863791333380) (lf 1071964470836330564) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 62129454063665) (lf 1080949679992766492)) (node (node (lf 88859811084653856798556166) (lf 107762542051396) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 5839167571) (lf 141304358887647) (lf 918826688598081576)) (node (node (lf 61026049777679) (lf 738667307924226060) (lf 61026049777679) (lf 61026049777679)) (lf 1925349) (lf 3293511) (lf 8264961099116549947444))) (node (node (node (lf 11610988683) (lf 14362001492) (lf 11610988683) (lf 11610988683)) (node (lf 8389140541) (lf 882795691616272420) (lf 8389140541) (lf 8389140541)) (lf 139104127639725) (lf 12215148598)) (node (node (lf 1286173) (lf 738675560569667598) (lf 1286173) (lf 1286173)) (lf 4899528773) (lf 9224480056519836713138) (lf 8855211861385427648542)) (node (node (lf 26940786663461) (lf 138004547862608) (lf 26940786663461) (lf 26940786663461)) (lf 794709) (lf 1157564759124345024) (lf 8264952087519248678956)) (node (node (lf 62126769446959) (lf 738668407435853838) (lf 62126769446959) (lf 62126769446959)) (lf 7315726437) (lf 3195245) (lf 117659824472116)))) (node (node (node (node (lf 1597575) (lf 123157516910646) (lf 1597575) (lf 1597575)) (node (lf 846776247694688404) (lf 1107975678219698212) (lf 846776247694688404) (lf 846776247694688404)) (lf 7047274567) (lf 3408255)) (node (node (lf 11745222795) (lf 139654889193596) (lf 11745222795) (lf 11745222795)) (node (lf 8523358271) (lf 882796791798988838) (lf 8523358271) (lf 8523358271)) (lf 13503521126143666995246) (lf 15033983072)) (node (node (lf 1843359) (lf 90170355744804) (lf 1843359) (lf 1843359)) (lf 1925323) (lf 135805189939383) (lf 8855446048566051340318)) (node (node (lf 11745468587) (lf 17181081736) (lf 11745468587) (lf 11745468587)) (lf 15101304989) (lf 3522847) (lf 1135001672419541036))) (node (node (node (lf 13221601413) (lf 117660629778496) (lf 13221601413) (lf 13221601413)) (node (lf 1107989974220062870) (lf 1044925283570614308) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 13282128667113555558440) (lf 864783498371137576)) (node (node (lf 14161207443) (lf 16845439056) (lf 14161207443) (lf 14161207443)) (node (lf 17114325151) (lf 140753058463792) (lf 17114325151) (lf 17114325151)) (lf 17114718383) (lf 8264952078723155656732)) (node (node (lf 95119098552453) (lf 10402447408) (lf 95119098552453) (lf 95119098552453)) (lf 14899822734) (lf 141304224719085) (lf 98967321215016)) (node (node (lf 130304812884133) (lf 107761266982980) (lf 130304812884133) (lf 130304812884133)) (lf 2089183) (lf 3408193) (lf 9371810776238875213870))) (node (node (node (lf 11342520453) (lf 1080976068271833164) (lf 11342520453) (lf 11342520453)) (node (lf 1564851) (lf 8560036937906308562980) (lf 1564851) (lf 1564851)) (lf 15906726059) (lf 1080958479508570156)) (node (node (lf 819742003734659206) (lf 85221546786828) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1026932878649893058) (lf 129749620490310) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 141303419363561) (lf 117658213859356)) (node (node (lf 127005338443943) (lf 1130533261996294212) (lf 127005338443943) (lf 127005338443943)) (lf 1089988771729391762) (lf 9445881521099197104318) (lf 8855401018067335692328)) (node (node (lf 131403384971407) (lf 8560027917512914272268) (lf 131403384971407) (lf 131403384971407)) (lf 1925351) (lf 3244369) (lf 8265006135112823734324))) (node (node (node (lf 11610988677) (lf 17046683732) (lf 11610988677) (lf 11610988677)) (node (lf 4094009373) (lf 90165322760228) (lf 4094009373) (lf 4094009373)) (lf 132507057823917) (lf 13087801408)) (node (node (lf 10537312397) (lf 137998239318030) (lf 10537312397) (lf 10537312397)) (lf 7047028807) (lf 13724936101521842143284) (lf 8855220868584682405918)) (node (node (lf 7046766631) (lf 17181925456) (lf 7046766631) (lf 7046766631)) (lf 1827037) (lf 3547567) (lf 8264961094718503436332)) (node (node (lf 62126769446953) (lf 8560027918612425900046) (lf 62126769446953) (lf 62126769446953)) (lf 7315693637) (lf 3342703) (lf 123157382692916)))) (node (node (node (node (lf 1597587) (lf 138550679928886) (lf 1597587) (lf 1597587)) (node (lf 9002857884217955877012) (lf 107762072289348) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 7986798663) (lf 774708756574732316)) (node (node (lf 11745353871) (lf 10403086472) (lf 11745353871) (lf 11745353871)) (node (lf 4228243487) (lf 107757508788272) (lf 4228243487) (lf 4228243487)) (lf 140203907735783) (lf 17047249022)) (node (node (lf 123158188507292) (lf 140754334023716) (lf 123158188507292) (lf 123158188507292)) (lf 44535388872717) (lf 1112522164304265398) (lf 131951999451166)) (node (node (lf 15772016811) (lf 747687707224096804) (lf 15772016811) (lf 15772016811)) (lf 1826911) (lf 3162407) (lf 9298167914032467279916))) (node (node (node (lf 7231862348606289805445) (lf 131954281152576) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 450601) (lf 129752439291952) (lf 450601) (lf 450601)) (lf 132506789404841) (lf 918841537642201128)) (node (node (lf 810733704834072708) (lf 138004548092012) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 17248559293) (lf 140753863868464) (lf 17248559293) (lf 17248559293)) (lf 62129856946257) (lf 8265006121918684200988)) (node (node (lf 125906229502117) (lf 127553751547952) (lf 125906229502117) (lf 125906229502117)) (lf 130856783528078) (lf 9445872513900345000124) (lf 8265006128515753967656)) (node (node (lf 1062944631225090188) (lf 127552476479568) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 193520556818512) (lf 3195205) (lf 1144009971320127534))) (node (node (node (lf 1006739467) (lf 8855446073854818779212) (lf 1006739467) (lf 1006739467)) (node (lf 1466523) (lf 1153012775078117412) (lf 1466523) (lf 1466523)) (lf 1941613) (lf 1080959579020197934)) (node (node (lf 963870386419851398) (lf 85221546967052) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1026932878448541828) (lf 1071984262045827152) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 140753663541480) (lf 131951865233436)) (node (node (lf 100617059360903) (lf 16844980294) (lf 100617059360903) (lf 100617059360903)) (lf 135804116164759) (lf 141304359002305) (lf 9298167911833444024360)) (node (node (lf 1071952929991475342) (lf 76971183046668) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 1990891) (lf 3375457) (lf 109963242962996))) (node (node (node (lf 13758734477) (lf 9371954913417183887446) (lf 13758734477) (lf 13758734477)) (node (lf 12953559213) (lf 1044925280483409956) (lf 12953559213) (lf 12953559213)) (lf 139104127590605) (lf 13423370312)) (node (node (lf 1302559) (lf 140754333843470) (lf 1302559) (lf 1302559)) (lf 7047094345) (lf 1135041812513980596) (lf 100066161770526)) (node (node (lf 7046832169) (lf 1130537662458789992) (lf 7046832169) (lf 7046832169)) (lf 1810587) (lf 3162383) (lf 105564659515436)) (node (node (lf 12148170899) (lf 9076536752677232869390) (lf 12148170899) (lf 12148170899)) (lf 6778560549) (lf 3252619) (lf 9298239976024551850036))))))
set_option maxRecDepth 524288 in
private def p18088 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x268c016808b082e05fc5ad8b6d171e10e45d38a71150a0fb425d8a81058e2a245ce80f7167e16ce1428b81037516962d985a48b3f05fc2f7415182460b142cf85c702a22ef41734a879346012c04582f7082e0b141738bb106b62a1c11680dc96e30c541964b4982ea048c5a481cb16e12fae188832c97d30ec42824bc588562f125f3c45515d52cde093822d166d0da61c4836897cb0c4419a4be389d20e4405b835697c302cc1c84bdb824605425dfc037177d2f2e1448266978b152c28c416b80a2049c116816a977f0b1c0458417171e2e9c1f68bcb15012eee2048bba973f105c1724b6d87e22e3a5a6c123173d29fe1f98415098a10d24fac537090d275625b8b4a8bdf132c21a45ad87422d322bfc6050bdd0cf6188839086730ce41c1833c8843180c2bf42e983520fdc1918bc483f32db40fc408b94ee2efc52a8a7f14ca05cc2118045058a022c2138a8706ba10842d285b30ba20ba2045cbbf14aa022c4d182ef14e229fc20282eb14ca05cc2118045024611245ed89f50392053c2cf86030b5a27525edc0ab13452ee6016805c8bef16942d985f693ab12ec53f8bb903f22a040d489d4977f022c53f82ef13462efc538408b97b6022a4eac0ad13a92f7e1d683c497bb139c28c4bdb9346012451a4bd988021154269848a97af0f1c1724bcf80be2f5a5e4c04517910b7613f81ba8117268c0458a7e82d30b1c16e408b94ee2f3c51a80ad13aa02ac53289f50116017c0218127085205a40b3822d038e2a1c5ebcbd51761022e52a817301152f3e0c28a5514ca05b451a80ad179e27525eac08f0b06172a5e9c42708952f461c4838306c12f3e2e4808b8846011409182c50392017c0a7808b0b4a03fc2d985d105ce0d6c5c58a128b9302ac4fa45bf8b7e181402285c896db2db42cf4bcd84a2076a5dfc429030a0c045df4bcb864a0b7a5e1c2c7006e2f0a5e4cbb1175a10825e3c311067510860918420978b114c2344bad975a173a5e1c32505b5106e20d82e49783049c0b44bbf880a11322e4c5c916f12df600c8086884310845be4bbd86b6088c06e42d185a2121a5ddc4e70a6e13f25dcc4d915112ede2c38590976b067c1334bb38246108c0a840f781ee00cc5ac4bb1858a107c1ae82e6975f001c00980c0975b17742d14bab87060c9a5d4caab0b792e9e1f78436974b10dc1728ba396c6179a5d0c0f701812e7e0e5814e973b14dc24482d187be13f2161c2c307f60d64168436781f21402171c2c505c50d961b2838106cd2e6e273840f07d518661638618821b04345c542378092017211ac23504ae08da5ccc123044a05dc0a88b6f0871022e09181c9029e022c5cbc5a10b0717fc2c14b958016001c06b4221800e036210ec221049e08725c9c3b106c12cb615a8b2c81bf0df41bb82b10aa9036e06f801301b52e4612287d88a0b0c4419b4501816202fa248c50507a21402246c491079e1232306c393066117ee30685a98bf616a25c7c417086d07460ca81d0971b0ab41174b8b816203622fcc1d10a4e17e2557c40b162d2aae30185c705c904c60908025035604c2290c0b10189147628e83d90a4112f65568aaf097a2aaa0b5c42f02d52e261538b30970f10ac2a5851a970b0b1c20982de9707146c28c822d06c52e06094819900412dfe2a584b896fb08940a84b7b802a0faa5bcc42305cb0b1417245fd858a0114173459d8b3a17d42fe4b7783fa099a5bac03b01812dce093842d07d52dc60a78b6f8b72179a2ecc5dd0bb12db630185ac96d72d8c2e94b6985ea22ca5b3c19703b52d96212844a859f0b0c16742e1858a0b825b1c6030b8d2d861bf838f06511ce6112873896bf048409844e98a5a13a25aec2c307e60bec16744e989d20e425adc3f305fa10da5acc0b101812d5e1dd82b70aad2d5629583b30a2a15525a9c0e5053604125a0c29316812d4613c84670a69134623084d0969f0aac2ab454187321502063c5290a7e1504273840907d5030e061800b018d2d361df85470c26177a5a5c2b50ab12d2626284150871154e1588552968f100c2254b45840a099a5a1c1fd04612d0613782ba967f00ec06245598a56156258ec2c7024a00f401045f38c0617ca2e2c5dd0b89166e302859a80cb03b4032458f963a163a59ec39316770c4419446158c2a163a59cc49303c115e62c785790bbe0efa59bc42f02d12cd6093816a816b02d406b4b338162035a598c19703c1185630a85de965f0f7c27f4b1f963e0efa596c52b076e12dc2ab4b2b8b8215f62ff857c9653139c27e4b27872a0a24592c5290a812c8e30285be9643161c2f045a78c16169a58fc6090bc12c7630a8606963709fc58545538a56154a58cc5bf0c0a17a258bc45509112c560cb81dc88a3109c224444f889e0f342284b138aea183a588c06708be2c2a581c27716052c3e3098606961b04a409582669617065c0e045338a4a14ca584c5b70b0f182c2c34b07826a0a140dd4b0585920b2c1c84b0388c614d2580c1fd15ff065c142826681e7038c0794afd8c1216da30cc40f05b916e6301859e8aef15dc2dc45f98a8e18642d5c5fb0b55134626885350bf21826305860895f716d457cc6150b1d2bde30d85958bc61652309c6150c252bd614281bc95e70aec578c6130c2a16d22bac5750b152bbe071826d01e52bb607283a3052a0412575c3170669) (ReplayFast.packedGroup 6 0xd3621c83c7069908460ea82668127067c1f54091842217fa002c093000a02422c0c387071e0cda1f7c1cd092d0fb620b83f3174905361dc810e824705fc21c408d811a27b40458023087627cc4f782eb029a0fb44fb830113e2284c2e585af06960c7c09143ed85d605340ba8b5b1425053626784cd098e27dc4fc8b4913f5048e05689c4811b022c0918a4f029a008c51682eb009202b44e6805f011a0c041f68a56811b27345288027011a03fc5c58a0c87db010c20b84cf05ca172c5b185830b5e179c047834b07de10cc0e6831b14b20fb41f88a5b14be115452e84d513e9048e0a6804300460bac50985d10b4a108c2c081c90b96160c047805f02462e5a2c0c14d00460bac5178049015a2d5c07f8b8b141d048e0918092829b0534529457b87ee017c01381a900d62cac16743c786da1d5a0a6c08b004605341808a6f14c60bac5c281c900820f1a0a6c2eb02990f1e02f8027063e023c2c08421164615ec2e982cf00d60d2c1e381f31509182e1de811e824703fc30581229693109420084d3089505365aa8a63029a29e2519c311064d1766158826686af0e541ab45b38c022f7a1f7c3ef099210ca21dc05b004505ae2ec84cf169105362ec84cf0b7210ea011c14d13d6022c0a6816b171e012c2d9818500ba008c018802b0852059c0e38a11946628c44e5804300be0c7c508808e8b672e3c0b5814d0b66022a5ccc3f1086d29ce0138a7296bb139c5e245b380962d7402e8031005616ca5aeca33008605b45ae4b8f971e05344f54b8f829a28b45c7814d02d6284c2e58583008628bc0e4808f00be2e5e05689ca971f05345194b85815a274a5c1cbdb175a0b125bcc3b916df0abc0874b6d8392053a542c1c9150905ae045814d02d52d7651b8a2f082e133c1728b5b974610e25a8c4d708912d3e2138bdc94cb080c05c45b3939628dc5198a31082e010c0138ba914e510ee2f3843988760f1c21c41c588162faa0b5c2f314650536045804902d6002c0118031005600b40a681c501b203fc5a785b313d228560218b57011a268c2148167038e024c2c085831646172c17283c7083e29d44ec831f059d023602189cd14a22d4402f808d142316042c18b230b961d165eb82ce8b6705ac0168a10838b05ac0188a6501150536045816b006200ac2d98023029a27dc4e289f1063e29cc2e085af0696133c4f7414d969e01240b5800b01ba088c06c80ff011600c401585b3005a008c19c83b9022e14140a6842d02ce071c25481c51512010c50a8093082e160c2e582e4838b1d243a283450e9505360a68b5500862d5c4e68a5114ae017c53981c501192d5e0218a130b96160c046809300be07244e74b5594f2294c0ba8a62829b05343a28b0116a3273418f8a50969f015c0b54b3796322cda5a4cb6f166d16ce2d98a7905f629ba2ecc041039210640a7434d869a17642f64b3787e610d2580ca130b432eb41fc414d93e6274c02f8a5314c607240208a11011e02c42c180dd0b42088c0a64a73863e2d72302c23d0f9d16ce17a82ed14e505ae024805d009218140b581850b662e2c0888b588b6705b42d98a1095072a0c509416b8c0a05b4024818b024e2c0419c808b14222cdc116816b096e147259bca0f142a105c26784390bce2d8c17282e100860d744ff4b0387020e2419b4b018162043419b82c906320082302c08b0c0a299420281689513298c0bf8a78950f01b401045b38b66283c4f48a0d1426108c0e48a82950b023c5cb814e950717442d2814e950329dc533817314ad29de0bb817f149d29c6216816694cb0be41798a6e8c030ddc3004a5594c6133c53c4a35875a1412305c22301b5181617f82f314f118061bd83368bff2c145f145f5885e2e0a2eec4191731134629284d08b3f0fbc2cf45db88322d22174c03d17090b9e26082e882a70b1c5cd41338a4a2d42080c0e50201041e07281068243048409940f581c603d2078c0e301e1041607281048207039408141238246054a0a6c12302990b1616282e6829f048c0a745498a4e15222a2c5270a8916ee2928b028a6b149429a45478a4e151a2cbc5bb0b2d16362dd858c8b9f17742e7424b8c16092a2ebc5f50c0116be2ff85d68af718142bd43758bb60dd2125c5af0495106e021841a87f301145d9413187f204c2509c04516f1150629485408aaf14ac5a740b981d602e2277c52d09dd068609481a08aa314ac2a845558a56155229fc52b0aad059e093816682cb049c0b240fd81ce03f20a4c1250291051e0928146828704940a14145824a05120b1c12702c50b6616382d885bf0b1c16f445d8a5e117229ec5290a7d14ee294853c86af14a429d42cb85960d5a087c0e9021d150e294854293ab09ec29942db858e0b6a16bc2c705ad268e0288b368c070edc4ea45ef85622d522e4c52b16ad16ce021804513d916c612e82590461022e4d18a770116010c2e4436784260d9a108c0fb16b1071621085bc812b025401041bf8422099a0a8c1bf04a20712045ca13134616c40458a6502ea28d40248a77082e0bdc5a48a83005a02c40a886030bce10dc21c8ba716b62db454483ed09762a045388a850a6e11541638489018a2efc2d945e388162f0a2e3c2ad160116c62e3808b05ee29da2c5c58b0496178c2d845c794aa268c509804b14ee28d40588a870b9e17742f68a650162)) (q (ReplayFast.packedGroup 6 0x4c4129826303820c3402c837f00620e3c19782db006206a44aa878106e21e2a186c25304c6070409885cb061a0b6a035c05f00d50c360d4825304c607041c7837f065a22d426683210f1e193432782cd0be20c32327c8ad0076227a326c78105e622c22f8c4d711910b6e1c7837f113200c4017832f05b625543c8457b864615ea2e2c5f10b8a0b3a31fc42902cd172e1c7838706690b6e16d8b5b11d50b6e0d281a9123904c6129826303820e3c1bf81311286235c16d832d122e06ac326832112750b6e46b894304a6098c0e0838f01d60dfc0768125163a04ec010832f12660c8c49b82db0cf6016c45442db85e224fc0c388a8827703ac076864e8263172c129826303822e0c1c7837f065a04c40b6813b11a605bc0ba88d10876239a09dc0eb01da06a4326895506422c74493816f011504c607580ed027606a4326895506420b1c58e892712ba00840458423008a0f5409882db0b320bac555413b81d603b447184cd0c7e23440d3864d12aa0b1c01083e707aa0f741f186310cae0b6c02d813a8c7f237c47180eb01da049458e802111b62554176863f0d1219ec4b1c05b088e0c1a327c145024a0f4c010464d81d603b4326864f004125564aa8321063a236a4aac8e30646253a496c8a302de22922e5c25304c607045c180eb01da24b42e58021024a24740b7896312aa23ac092891d034a18c41ea896d05b6016c45e496d871e0dfc196496384a6098c0e08125123a23ac0d2838f06fe0b341978b850c99172e129826303822e0c475838f06fe0b1c19789550b962e3c48e45cb87a605142e58979030e22f22e5c16d125a258c0228423058e255417883f30b96108c2f685c312d92e0e1c780eb06fe03b40938021058e0f4c1978b8311d62e5c48e8145030222f25cbc2c712aa2e3e0d2864f170b0c7c4b64b8386fe0e3c163832f17060dfc1c782c7065e069c3278b8511b60c744714b85858e2e125c1c3d3058e2e0c0d4864f170b0c8c190894e970723440a2818111312d6e0d388d0831b01a407a413b888e0634092802102760faa5abc52f08b20e425aac0cb01a200825a8c19d03c12d3616382c9064d2d26239846b07d52c8627c84fb07d50da659083be8367020c07e41af8366091c0d7433f87620da419f42a985520adc2b84b3982aa077a59bc09d06712cae147853c94b70e7452d41e3896e077e0f1825903bd2a262b084a7151108e63ef823910152bf60aa8a8d8b620772545c40702912a2615a853e94e30e545384165885e059205cc35301712a161418b249507013c0b14a7d892a29e615183a90a8d29d6206814494e315a45924a6f81122ce2534c3b70aad29760ca81e90361296e1478b2494b312a4051833a94af0c6404c806494ab057c5c6453384ea13cc29949f7851a27da518c0771461294e0cb80a3096e0ad40f04a51826a085a51bc4950a8d28c60378020945b04d40c44a1783fa086a50ac40b02d1284657e853493ef0e544fb4a0d885a05924fbc56513ed27fe09a89fb13fb14dc0de49fb826a08624fcc04f004127de23d8b2493eb028c5c445fb88c616ec2fd81ac93e70a8c2a28af7020d27c612e81bc93db09640de49eb8376066c24349e982aa076a0a1c40702852766203802f0289275e20189d68a07140c27e81fd179503fe02780fe93af109426b844a93a30d6c1118b828123013c04849cd806a05124e5c039082208540a349c7881e0b7a4e2c45b03410d9e1ef83cf0a0500961fa8415098a0d9c01249a3882600f40b4461980761862478c41d16990486105812091df100c22443fd87fe0b3a090c3fd02411d16189845c8bff07f411945cb8b9e0b922e1c4cf05ea10d2012c025034a2d7a2cdc411028d160e017805c8a030a1458544e580fe071a21dc40702890d9e2cd85e908690cc62128b5086572f040b381470b8e0512161c25903810846209814482d710640b541c786560dec1984123884601140e58a82821b11f426d40ff83b210b459a4095816202545c5409183b229c2046cb3714e5008e07f811e800b00144f5800513e623c4477808d0096008c175843b134602b44ff89c5083e0d7408684290602059c5e089f104460ab4113802700b2048c4fe89e901220d9c108412389ca0b0c28485d70b850436002808d0876268c4ff89f306ba27bc4fb817f0eb10016046812300460c04175808b000a012c0c2842902ce071c0568a311396009c50840058bfe022c0468123030a012c056842902ce071c011830105d6268c021810d0a022e2c07f8005142a160c01385cb17622762280c9c70086017c04785830b962ec450b410d808627445e78a748123012c093802d016204345c580e902220784280825104ca067410c8021059202422ffc08d0246008c1808a6f030a02b44e9808b063e0bac19c8a630af62d2453d45eb854a0b022e8c027063e0d361a585d50ba62c8c5b18744864b0c9416f4123869a010c046804b00460bac0918a6700b602b44eb805f08362a2c21681671782071c04785830b962ec4546822d146d106e021841b039a2f52091c34d0046010c045808d00960bac20b82e50b962d8c2c185e7067210b402d80ad02ce071c047805f139e133c09145a5899e130c534443983fa085a1e3c42f02cd0d3601182eb011629e452a8a89087217ac53e85af0696016c056834d13a60c8453d84d50671) (ReplayFast.packedGroup 6 0xa64150881a9813157c5d28a688ac70aac2b182c0952305f45484c07853e0a8438e4bff8556158c5bc4ba589562ffa107c25d041e06f21ddc529113e17241dd842b17492e9e5d3883c842b0a1410a81b901f927b64f682c080570a1409e802a980b08fc40b4c03885a12e2600c3b70a7e1554255896c97ff12c45904bfd850a13ec240853a972f141c5cb4bfb892629e25fcc42903212e3e15183a9171e29e25fbc2f113752f2e1518bca97eb07f4117478584f61e124eac9d512152fce26b833897c70a145f14bf196ca112c213855897df0ec419a4bed84ba06ea4fdc3b113f52f8e09f840304312f6e060821697af124c19c4bd58c1e15d4468402b805606ea5e7c61b0b2a2efa5e5c19703b62c540448493178f2f1c219443785d610da5e3caf714f112ce15a84b2874b0e9449d4bc386e221c25d4c3b1056214545d44bbf87522d4a19fc051067d02160428bbd87362faa5d9cb0306c51cee122823d0e752ec60ff80b1042d2eb628a8558975312942ac4ba7848a1d725cdc493173515262498548946f04d40a844b3896612b451b49fb93f60d8a5d2cb05018d2e8e09c821696f312945bc4b9d876e2f1a2a0c4790a812e6e0448bc69183095c12e88c0972f15145c7caf702092c6614a8b18971b16dc15d4a71825629c2537ca7914de10ca5c2c52f0336099a5c1c463032a06b25bdcb1901e52de61db853e96db03ac0ff8afe96c309ec4ea80f2836702f40d949d5962627525adc5a90b112cbe0288166965713f410d4b1f817602f40104b1d847a205a58ccb0905750836142825d041a06ea555c2cb072129de12e825104311a4e10084ee8cab086410d80390289194e329865507d51a46348869307d51e36231878c94e307fc0104a37850a2bfc586820107d525b6289896c93f70e2419a431386260c540d04093856a14ac289850d161a024c13349f98402099a28fc3d1079a147a4f9c267161a066c1f549f185920cd24f4c13f02a1276603181a092f312cc1f5496d8a1a0faa4aec2af04cd255609a8899042d25261c48326928f118429a4943893612841f5493f826a064224ec49d09460faa2fdc27b0bf5174617685d08b5b149c2d645c3882e170a046c2fb011905ae17d816a87db0bc41f6493b854228da0e2c311038909ce13980f2926f0a144fd493380822db2496c17d14ed249e13b818c8a8b0ea42a24921875a2f1a48ec3ad1169242e13d80f491fb0e4c5f543fd80520ff2478c049171523ae20783f8842300f410848e7850629c2471c39d1655237e0c389d891b70d141df45458546151246bc27b11a7161c07948d184f603ca464c155171923161d782b10aa907160e28328918307fc03048bd81420ce245cc0d316f122d61c983c49163096412681bc915b0e9c08248a98746149c1df85ad0bbe124c57c8b890112041a452c3110732121419648a3855a27a244fc3bb056e155244ec4a50b91226612e824f026a06f2030c1dd03c201844fc478f850a04d44f889fa8f0b03d42c686110a69193601d8a1487f300ec16f40ed81d603b432642d188120b421c3c07f090d0c36186838707f119ee0568188871f005c5bd4387871e0e1c05483368caf02a4012464f8146076a326c125006a0082192c40b006e0c9231ec3f3059d18e658f8534826304c40b686390b960c341fc45cb806a172a31cc30d115205e4451461d925a22a22f8c4290895172e20681b902890cbe056802482630e3c1c38337026202a44754131917a0cbc47e8067026116e6044833688670ea40834131808e04c209dc0390275106e2198b1914e5105613d853487f30094197809d113907e60e581f911e10cbe0448580804b0094186c38f070e098e0558336804b22d4197831b004a22e4098838f04c603ac129838701da226418f88ad163a06ec186432f8262009445c8401071e03ac1c3837f01da2264458832f11462c7419488ad004e0bb42e5845509a6121c19b88c90a6e23141fd82cf0b7a2d8c50988a5030602421fac0a3015d0cbe1298263025a06ec0988025117203ac073889f0b962f645ba8b60861b2f6419a42db8306112a0bdc3a913e503865978488804b009445a82f5116100960bd88c1082a03842628025115a226445a817f0119017e02f841a82f704c446484d5004a22b444c843101c20e3c1bf88b50652133c18f8307108d009644c80e10262098c075825301da2c740dd88a3034a05ec01288c108aa0b6c26a88c885b7102c16380eb01da122c45a84cf0f0a195c16a802082d311545b940e1915205a449f82db061a0494093891712420fd40be8419086e179c0708936861b05a418680eb01da00841638303058e24cc0b4893f05b6235c1c7837f12760ca418f867a85b70bfc49d42c5827a06ea0b4c8d702620e3c075837f01da0cbc0b48021058e24cc49d8329063e0b1c49983e10802252426c84870a6e251c1ac868282d30494129826303760f8c197813108020b140b4844709162d8418088a882d30494129826303760f8c20082db091605a45b042c5926e0b14179893a858b22a446b8125122e049c490825304c606ec0b8838f01ce0dfc318861d0c7201a418083290c7903860938921008a108c092891701d603a42dc8b63058a24441ad80e1044605c41fc42db89b22522098c2db02620cbe454830d805a240a16dc2db026222f4016890a85b7))) (q (q (ReplayFast.packedGroup 6 0x2a4a2e2c4230bf90b9e19180270b8a0b9a27acad305de2b6a090c02906b2082c27a81208f271e4c233885687030e041e2425784fa095c1604c8b815a071a573c08b04162b9a4f6c27f13d9167608c80c089eb167427a4c8991a22edc0824c8783ea306a460c20118462302615c26f03ea118c5088c1a8a830a0c2b385408e8b11b43a243558abe17ba0b5c17502d5081e103835491530a8c4544061985601824ffc28513fd0d36176834c812b013404a45f58bea0d82607cc0f010d32161b68884990702a45f54c818432186410b49a582fe05e44d240118022001c0434c7f962604ca63ec295115931ee2bc844c98f30ec41b14c778c2a0efa63ac37310a931ce144854284af095c126821898d704946354c71873a150a637c2970b5926a61c2838d06692576074895c911726a44454c6d84da03d2635c129037931a6206848e93cb069c0d289e498cf100c203821895f72bec60d4c6584da09ac35547bf86de1efa107c285041d318e1448b210a8526a60bf8173135131860608c26955707fc13082011555305e1438a71043608640928b1e975b095c10f4579824a2eb2081c3a30af2040a03cc0790041302e14a82ba93e70a144f94bcf90521dfc49386c0975b049c0c44b978b0e249a595c40b05ad2afe158850d18a9185630a81048bb314ac0fe85d894df103c27e488b934e05dc4d8484b86de0dcc425486f809a013c5fa447d87b20f3427e408588fa021240cc36f0e21205637881330e411fe61b788308feb07f43d6c21b09ce162a36cc36d0d5f0dbc437458b98262caa27bc36d106d0a664938b09183509a614b82950e39063603484650319092e14f88ac81c303845cb41fb82c212d40ef40e181c22cb408a81190fee0aac160827f050607ec62785ef0f8a2eb414f824b0db507ee36c87170f8608ec14f81fb1029092e139858504132be4456887c83f717bc43d80e3911622b2070c0e101c61fdc40c828305820a9c08a811909ee092c1d481fb1276185c2c3823b18c107ee60b888b0d5d038e08a811909ee038c3fd86b70df21fe43e78bcf177d038e08c81150f5a0934134825104fe038c05181e1092620645d68a79075229bc30d85850fe9038e60580e30532082436e87c910361e840fd81950b1603ca3d6c2c1054e1eb440cc23b10351eb655f88190e361f1c1d487ac957f092c1d48abf1276305c3578bcf91ae164255fc6170c36161c3fac59516a63182125c23b0df908260718bad07521fd4104881904961f1a3fac3a90ed21ddc3d6cbcf127508263d6893b03d2082430b47ad84761eb227bc6d90e2e1fd440a84f7111731642c8424b875203940fd829d0a4e092c2c8810481c317ac152825105060a0413f81151116193c07087fb0d6e1be43fc8abf0edd03864458bad01c2318c632879c81c31f14446879d08c60654070820b0bf61b6a327c1550c9d31960f487c90d5e2afe60a8abe98c71f1c0f4879e975b1a8c3768bad0e35222e44586d90e2e1fd4628c273188730542c24bad8aea16ea5cbcc430eb9038e07180e50d452afe30385ba81c32afc0708aba962f00b458b41cf839e2a4a5c1cbad0fed09c6137853484970654138824a962f004c0624889879a103459a485f8c12251a3cdc2ad02aa0a8c1d48b970461149658b845518a108260ca82790a4a169c125820917051e363c688630f3e1194444478d8f3611843c6479b90be1e6a630c2730d75317e146826698bb10342434c5b85620edc62b84ab0ab10eee15b852b01d22c34592846f077531662c3827298af0edc1f5896d09621562588c2a704fe2c4262ac20504610d561aa84ee94df2be43098a6e8a6709cc589853298a70494093818a98a30f3425c4bad848220f25adc2b1175929761cc847917d522762ad889c831b29745ad818c85330a643d6829d0f912a3615681551862165430d854514f2141c2498a8c9673228c12e88c8938b12a459c41d783ae2712627c23b102d038620480e0989306ec2068c48989b080c1334c4b880e051a624c02f028d2c460cb8b110c2e16445374c47880e0542622c29f0d0d310e12187f6962309ec2c38609162129be1518a6e98830a6c4564b1192162c4429a460f854e0b022bac60f0aea09ca61fc1c1037a00d42cd4979806a00cc10b44f7977e222a27ac4f7079213d20d6c26b035912b62568978987b0a2432a854298772d646134c398512003c5908c37843600e410c4c35805a0622619c55f165930c61d482a3020910ce151843297872f0c4274c2f963a20f2616cc050eb91cee39d8807047e1cfa244c4890ca9217e233885e86770c4425b833a97670ec45d9448988121222615c129024e077252ac15f14aa01340ef4c2987661562613c21718260512612c15703bd2ed62978bb4984712bc25a83ea9843100422583d70911307e06780c9004127e629689f8978307840ed842d1781271603189c483670e6c14381b2983b111c26f4ba386a60e4205ec287017a2e8a578caf1183709ac15d468795f20402342c6850d0e00824e6cc13139a085a60cc3130659305e37a87c9177e1eb260ac3a905462be40824c13842e104410d495d83fa257232ac219081a195259ac18b0322012c59a4c118432086c01c80b381660302607c019018130365ad81b081a7034c5fa43b5809a035a087c3b5021d302e293852511210ff618e83fc8533) (ReplayFast.packedGroup 6 0xe2c1c2852d0a5e00040238003058e084420985f700d60ba449e805f12d605fc0478b73085e257c4b8810d12ea0d842628026811f24a40bf895f0c722f242ed8975085625c202fc05f000502360bf85c480d7098c03588b280db03bc08f406b8a5e000c163852d082601b400185f700d622ac2d084c711761094461406b800617dc035859f117501ae023806b1156229c4618175024501ae00185f70856011c45388c7008a177202fc59f0bed009e1ae87568007023c1938003024a009c203894d00be01ac4b2831d135214bc296842507d61a2426b896880d7000c19383fb09b225a202fc0031272023c19384bb099a0fec4b24027800622cc0478003129a25840138965008e000449c805f11c201ac492816b014e23da035c9a9000210d202fc4c907e60b9c2bd808d12ce024447b4027800625340478327008e00042e583fb00be238449c84bb0346009c18f8a730b822c8c2be85e900d623dc046809112ce05fc53f408d924a10640ba808c811f000c4af405f8a5e14a4634400380be000c047896b02fe24f2047c9a90006023c26b8976811f14bc212838d070a14ac172400387e2017c1938047000214bc1c6852d070a14ac09289a9011e101c21283eb001e10ec0f2800305cb12e405183368007099412a84bb09ae0704172831d1296000c47f80a711950b962c180a7117d0796297852909a6121a047c3f10002023c18e831f03ca25ec2e588e883cb26a41f8808f063e1742047c9a907e2017c19380470002023c1fd81e512f6160c4a084cd108e0c1c053841b11d10796193808f07f626a41f880470002160c04885c314e616f42e08b630b5e284c1a584c9125d023e4d4800109ea023c2e588e90b72170c466408f89ea12ec1f8805f008e179c4bd894111d2000c47d80a71175000e1fb804306960d342ea85d3000615fc5918b6308420b9404783cb03ca11a22f3c9a909ea17461c68385066e170e02f80010122170c2e880a7114d174602f8175014e22aa2e1c8d902ea23522dcc38d070a16e227ac9a907e2017c2e184bb09ea00044a088f3012217160bb89228b870fc425d89a900be011c000841b89ea106c47d809102e624aa20dc41707e6106a27ac0430ba110d61c683850b850fee297852918b90fc6193852f0a520fc44a9840707f626a42c1845f07e2254c20380010a5e09942968255024a10941f5800f028a070405388ae87e3017c0bf893480bf011c000805f12a224144e584f512a6105c1f885c511ba172c4ab84c9086a179c5b185f3015223d22f9c043173d171602f893500ce13d4000805f120a00e402385c5034606a453a895689eb017c193852f0a52101c27a83fb92ae0fec24345c592a2099412a8953099e256c181874b13521c9c26a81c08b87024419b44f5808e0004092840709ea14bc296863b07d6167e21289a889eb101c02f8951000214bc2968125059e133449a43fb92b60fb626b89a8859f0b3c3b1406d96e626a202fc06d00be22da167c43d0c8e0faa02fc06d0b8624f4193805f0002272c01c804704ca0954167896b087602b40e042cf92de25cc1fd84170b3e17a459182cf015a2392167c027059d017e000852f0a52172c206848711ca24f402f897109aa25da02fc04700be02ac47c406d8002170c4e583270a5e14a42e2831d00da101c1f6848709a626a21f6c407008e0004297852d024a261c4a283ed07d610a4212892f024626121f6c3590c8101b618f831d00da0fb444d80010b9622fa1f6c00109ea0fb2036c31d063e00e418385f300da2d641f6c0ad119d01b618f8001139600e403683d3028a01ec05588e9119a010c1f645f3807200040a3840d015a23b2036c265071a015460b806d015601922e2c001064e1d4a2e1c327120e170c296852909fa000412a82610436051c01788a08b87000412a852904c210342088c13121a243c18e874f0eaa13cc39944978be6125a1bec1cb0e59011e17580470b890c9e000838d06fa0ca42e58326844b2da445b4047844a011c2c1c385071a0cda247c96112a60bb44b5422585d6160c000c00104c622ca000c263173222bc45b82250306098c45d83f31602105c455816d099e170c04685e90bce226c5918b6305ca000420688be8003105c2978529173e0b9400088bf0c7a06e42474b99844a14bc1c6852d070a0b1c2098b7306692c06112818304c622ec1758c8e891f0c6c24745238a5a14ac217822d0a45168626788b683f313040fc451b8a5a14ac28c851b06b6088c2d049d1901608f441245c5934632322d0c5a10b8908966488263117627442fb8225115d274645388ab04ca096c1308427084a08c446381dd1732230a112c2cd1166229c11288c7191a108c022816d0a5a14ac28c89d10a35089645988a702da08945dc8b009923098c218818e859f0c8c1674c8f85e2268c4574b99844a2e62646c8af17730bbc4594b9983961eba56dc23d107d25663d187cb03ce20fa42bc85705ea0bec4a6485792be0bc44a84263871a0e141314639925201144af45f78a5e14b409282c708260faa2cfc59f1732261a20cc417083224921f8c3f307e22562284c34508c218e220fc35d083e1422172c2ed063a0fdc1728001059d12ce29584b289eb01245dc43ef89ea215a0a7c1cd02e610740a785f707dd13d617984f4959301f40e3485795920be427a45fd82e2)) (q (ReplayFast.packedGroup 6 0xc04a419180062e02063c003018d05fe00183ea8043000c0104147805e051a046c08d04c605fc0558224811b098c0c8817f08620004132825b0316076c04683ed086213940e48422811b05fc0c8808d0e61098e0c8817f086200040c5817f032202343a6419182fe10c40008263032210d44d442d980620b62119c3c70466058a1aec35d07161db423087708717119c23187e086bb1f943ba84650ffd05fe0bf82630a520d74295843f0716110c2b7811d0ad910fe00180010a5e14b424783eb085210fc0c4844e887f10fc1c5448f87ba31ea1bec0011202082c487417f921222ec000817f0316012c6298003005a09941c680ab015a019401080b1122505fe45d817f121200b458b805c82ff05fc4a9848f1176000412a8261042e00b402e804b06fa25820bfc001123625040bc825504c212ec640817e8977000448d820b12fe1864484448f859a123a0bfc9410002246c0bf8725034e069427a437d8002246c4a0817904ca096c49584bb1302146c215837d12f913d647485e312f5139e08b870a891f215c24744e5928224f417a8938884723e417a88f687db24ac49282f5125105fe000826504aa06ec2f1817e87170fb4227437d83ba0df21aec8cb084624c429683850a560e2c2fa896909ca2454291898906ba2132272c003024e14bc29682f705de260c4ad8429080a0faa211c94b0846168c2e7896914260bcc4bb44238002247c0bc8969084624cc05588fe8977096c130850704621ce224bc197055a11a6186826688a70c342e3444d855630a221dc25d04a2085a0d7c12f035d01e6001807100f101d60018075150d10be39b82410e851086001840d02d103b600180ed004908860058220883b139c62a441b86d620d220ccaf918f90ffe158853e87fb0a7c08241038112040a1fdc2a50bfd0f4e15583d2839f280c0e78abc87ef0a9c58a43f380f606ea1f8c55f0aad0c7613b80f285930a8c45642c7950205e40b88a908037028c0ef40038036000a0dec0a3067102460d581a51559006e00d8339058e02420bfc2650379043612a801f84ca00040dd401b803e006c34b401f803e18b408683a109260b2453c82a30c3616540838089066e0ec418e410d821a05fc34f43ef84fa17aa1f4c1a713b50a7614e85ac87b70a5464341bd800206f207ac277035203d20c6c27703190f4e141855f058104361ed83d3058e0434001c0030cfd0f96137894687c3217c2db43cb83fa309a1cbc2b9023d0d665cb85e082ff0b241db817e8657000419540fd851a11ec29d40c5818a03f21a6c55f01c10d2e2b3847b150906560ca81e90bf50c9e1cd807d01f9061e14780fc822709f450b402983fa0a94117401b8236006c1ca80288037189c00d869a80530c9c08983ad0052135c1e24147830e051a193c11307b60f4c16384490896016c182416b872a0ebc2ae83c482270b1c181800302260474338411380060b241d68029066e124c044832701ce0e5c089816b0c521a0414a8bc6864f000c16483ad066e188c13680890006045c314829501e61a1c2c2414f87560d8a00bcaa714c606ac4ee400f854e2d9a001c00305d60f6c1e9834b0892000c0a7834d064e0d2a001c14f05d6005c00782ef05f2000c02e434d858e0fba1a5c2c706962b0c17f8ac086970bdc1798aca86430e541d583c485cf02b40a841f984fa158a020c3a3053631da014c3ad13e1006e00d82eb07b60f4c16382e703f2000c17c82ff1586112416382e703f2006c00182f9029e0bfc5618a9d030a2a541f784bb09ae13645638ac508a601040558a048007053c16383ef15820bf456a8187030a022c54c8aa500520ffc1908ad9039610741a584bb09b22b5c2298003092e16621a5c2c715820bf456a82eb07b60f4c2244321858e2b0417e8ad507de0bac1e9833083f3006c0a782c707de05b417583d305e60bbc17b8acb030e06140458a97153e01140fc8331159d07e60f281a703f1053e1638320808301040a7432781562fca173c01b05d6005c007805d05ce006a190c321136a0bcc4db432185f20bbc4dd42e785d60f6c1e982c7064226dc4dd82f105cd0c8617583db07a60c8417682fb089a26f2190c2eb07b60f4c16389b505ea11344dc42e7889a26fa0f2c1e511a10b960fe828514a10b3e63f8926824707bc5a0409181560c1200dc01b01221a32086c305064e0c0a00dc01b021a1a5c00f862d07460d2c1df410d858e2b4c4a8894f0699007e16483b90245006e33f801f058e0c1400d80ab0b65006e16383030036007c22384bb0ad60fa41f083d307ca0b3c1228676803f0b9c34b401b85ce0b1c182801b003e0e4c086401f81de007c00780c10a620f841e982c7090e0d6434482e5144602b419089c886b303bc00f800f018209ec16388d10b1a184420a8947099a1a0c0488a18803709ec1f083db07a6007c00b800f07ca006c34883590d0a2f544a3435987c20f6c1e983e5058e23442c68611082a16ec22f84e50ca50d361e083c316090d2e46b85e0864f016c225431d86da1a3a173c36f0d190b9618f831d0f090796589841482ff129419a417589e22d820b5c52b075e2c12091c0a1066d043616482c7169a0ca422f80a780ce1e12048c35916c1023e22a845703c101ae1e683d70915017e2bc8636808f09e42318534804f0bb42df83fc8007069c0bc8b5e8003) (ReplayFast.packedGroup 6 0x136417342dd8c8a049c092867b05b915163228015025204941f944698c8a0054234805f0a8911a608e84690ce9068e3228129002a2c1c09381250cf5003e32280150346003a150c2a10bf10b76094812505ba06aa234c11b08d115e603e8bbc845712945ce404b809600bc208832a844f08ac11382668173080c05c457589e227522a9c28f18e10376005800701b9152614a8c2a8a230ab40cb81db02be14a41468511044a03ac6264511851a14a41568197061a2d142cf40918122277a0dac0010369020e1cd808289db0bec5fb44b3855a193a106c55b0419125e09584ec814b0ad40524423854a2d0a0a3c407028d0fc6000891884bf097c55543e9856212ca1f1c401111100360068c3887770a341dd437d8562108a140c3b30b5a15520f5c20509dd031e2af80c707e1072e2ae857e80bf0a34288400f8a920f8c1ee8127025204ac092800f00be09fc63581bb061a0a040f5847b070e12e415e8661015207260e58a0b03922a6a0f5c27f025204940dd807b03d50a06094812b0a560aac13341eb8d3204a4092827f0376019c635845f0f0a189202fc5490252049402f8c6b15ea0a3414583f680bf003c2a48129024a017c140824d03760df405683e903de07ac2bc864287d3197c0fb85790c650df609481250376019c22f847b025204941f986250f0a1a62140c30d025204ac1c3828106f90e1e2948c5e86fb049409483f3070e0a141fb428188f6049409483f30d3211ec1f4405f88be003c2a4828100ce017c33c878500f6188202fc65d08f619cc0f680ad00bd0a0622f8549025204940dd828d05160a1433c86210aea1992007c2810a92049c09481250cea09fc2a9800e85031524092812907e60a04122859c8503049409483f3057204ac2bc805b011a0df41408497051a0fda2cec24106fa18d22a9c0a903750fce14583f28a93005431881ab048a192a0e6c433039a29e21c3c3e307aa04a409281bb070e31aa2a2c3dd07aa314c2bc805b0891144623d8c6a86d30e841b444ff84da2dea27ac495171d11a62348015048a1912069c2af01a50fde34c83f70c4911a634c83e98c4a0fdc34c8625050a0fa21fbc5c116c10fa6095812507cf05d410c4385822e0362148c3af05210e0e1d78a8880470ae4011437d850a0e12148c561116900762a385b4802b00542bc805b0cf900560d5865906fa19d400a811706e61a5200ac579002a02ac0938129003a04ac06c80d711460a4411885070a2a13d431583830d390a46158862b0522079c33042918d3a0a441f34383875230c42ca861b0a920ce21bec37d070619d20c3c39d030d0e0e093823507d10df62bc80ab024e04a4095850707ee228c11783830a2a0a4415786750d3a18ac1be866087ef19d41f4c23d0cdd0f9e57d8c3086fb079c578854485030fdc33182410cd909e61d1825584f214220d5c25503560934140432f824e04942fe8a6c84ab06ac152866f047619aa0e5c493039e07340e58a00835706ac12a801d001a046405f83d507ce14a427f837d0cd509560d582550503003400e812b024a167410b41ab825204ac0d5828308d106ae288832f0356196c140861f04fa19242998650835714440d5832f82520054095832f04cd06ae15f85110aa602b409281ab07d227840d5c125035606a453645118a2215e4322827d0b851446160812902560afc1338125024e187428845c18b8219aa2a9c30d161a09f42a985c3848619aa2e0c4f30d15154e2888645050209f431286990aa615d62ba84148aa7016c08e866706e619a2288c127024a062432244f5852a0a5c317445d9322263c176899287ef08ec11e8664870b003400e812b024a2f6a1c1c3dd024e0f9c095822f046a0ac428c437b8a2a180a128c24d045d0836235820d0a7e0ddc1c18b2504a21172106c24d04b22c941bd845c83c30fac2a941b98a221542052c4a70ab1013e36c8bc2806b05545a14003861a0e14153819704fa2c3457f804f00060a9c13e820d009e06e410e819713f2102405481e102d2076a001caf5027e00d4001404f870a171c1538aff032e09f458381bb027a013c27a80a51781013e13e819703760a9c1c28501081a27e4586849d1712013c1fb420d832e0e1413e82a70b82083423445c1854e0e140198b6d174105f64d289b102fa26821c2c2a704fa0b0408e838d070a14a42958a590ad916fe14981e7053116f62c38aee833f067c3a2446788ce16822dcc33909262e3a2d7c4031651031e06385548b5b1444285817e8b4712dc19c45a184de284415d4421832e10822cfc197166210860ed8b0b084206ea2cccaf915d915461d985508b070a2429e457f875e0e542aa80c70a7d06de25884ab02fd06d60da81b704cd13b621384ed02fd15f65818b92868f0bd41a38b6b173d031e2158b2508aa031a2bdc26f03ee302a2a3c3a90a8d020e16a8083065115ae22f88fc8a8f0a8c57c86130866151c04484931241158e01b832505be155e20785428007000c4604523800627ca28dc00318c513d60018a7089cb000c58f44bb8006307a259c00318ad12b60018c5a893b000c611448f800612b221fc003174910d600189428863000c6044423800630021f6c00309650fae001896c8127000c0494061800601820b4c00302d10e2e001849c84cb000c5aa426380062d2212dc003164108960018a30812b)))) (q (q (q (ReplayFast.packedGroup 6 0x118438f8b111129180e0818341814612a419c4153924e01a460641038c8a054c1a0810282a7054c3018bff0bcd180e08a84ad874212b22e1c36f0f2915f61b787bc8207040c30a8152820715f41d183bf0bbe2be42e186030c8617bc08186348c870e8c1df85df15f230c43df45c382a6170c30ac1151031170e2be85c317fe1efa2e1c3a30b860efa301c3a30c8515f61d183bf0bbe2be41fe447788ee27a2268c42d165d050609385d1038205440cd81910282042a256c4ad103113060948692802b103400a4469899a1302140c28114d106061528468809706040254035855a00d20a9c1530c89128611e880e839f0ce40e7842b0af9054e25081530ff2180c5d4836f047a2042250c4d106830d141b7887282a713441a087f90142054c45c8319847a202a0a9c3b101420cdc5d9831902a601641828037015d11ce2ad820d0512126c09483790a7611cc095837d0d25126e14481290a790e261a2883e80eb0e7403a84a109360cbc09484d511c501d659b839d01ce14a41d8838907220c6406a82e7017201d2268c7f909a20e8c1df82950c29193e223805b0615119e149846689a3134440c45f3847a1bfa268c7f9014222e4268836f0c9d13fe37187a7059e21aa268c7f9014213442f980a111721932268c4ff0ff2194c1de86510ae61724249836f10e6134442c465386de21d2328c4a51179193e11e87aa89ff028445c84ff0ff217cc326c23d104117ce5eb8c6e89ff13fc05088b90be61fe227fc7f9113a028408888b909fd192e11e877889ff13fc324c36f0da113fe14984ff03de18021c4c38917dd140e294857114b6238c204848b07be115c281446783ce119a323c2930c63079c60d4601847a20721c7c28909f614ea06ac2e7030d00be13f81fd08d22e140c880d5071e17fa015c02f005a10ec015417382e626ca269c3b116b62afc0db41cf8b020ec419c8601160618c20e4c1c9039d12e622a842509a612e2322c36f10b10a0615582808c872d4c3d746418a2a108a31ec36f102118ee2008c468c730ddc5d5463787662d6a0f5c3b116b6145427581b6819b0d440f540b9819a02e231ac3b106720cdc5e883170c6907ae28781ea8c6b10ac5bf436586ca0d445c344cb86de1b3a262c58f082912f626284bc811f0a9c0cb827f163618b40478486898b130456e84c515c1130626084cb15bd0cfe4f5815082cb04d453b8b0682c72a0c506816302ca0cfa319ca15167518c65ab84b88c5f109419c417382e626aa316c1c1081a06ea1c6c38d17dd18ae2e4889f0a1606da314c36f105d0fb61d9846f09020fb41be8b4a8c4f0de44a44625876212945f24623850a2552310c427061517a61be8550896312c40db85e913d1187e1cc832e8c3b145411a40a58766029230cc80304e61b8a301c8190bce0e8c14a849c88672be43098433173629e22fec0eb174517de1858305080a0b7a2bfcbef060a15fc185406187da0182218c5f7086220222fbc4310bed17ee06a80cd004117e609a8af48bef09043e845f5847a207a2f9c23d0f5d17a6241847102150e3e28b850f071d13b60cb81ba865b0ca4326832c86a726fc27689b6818b0de41a980c48387066c0e144ef86a213ba275c351172501ce03984ea8bcf0dbc43b438784060e1a2f1c2410df51776471855308f615c22edc43b13fa08722eac135160e054429b8a768ba72c2463644eb81020082165c4eb016e0b2a2e8c48108de042a2e5c01d0575171e12087ee8b8b14b45a2442191fa285459e429b85363222115c2b10ac22de2102c089045506d658581bb084208140da45c3982a177a0e5c28d03951706142813503fa0f9a2dcc29703de2bcc49d45ad91ae16722cfc1fd0f3503d62c2860701ea10521acc35911b516762c88c3089a309bc0f784d08aff10140db428189560a0224cc3510d25083624c820c814b1454052456386222fba041c39b01ce0c441d88be901060e4404c809d06a600820dcc49f037115161db80c68a370a3c1ce8563030e00ec47582df0816154a288c3b901422dba283c55d165913ce00e83da89cb07bc15d44bb875212b6151849d8b7205ee044810702f61654283861b17f62f445f7448f88c21052234c27d16ed0776156815503ba09743cd443f95f2184c0e6443597c22cfa218c23b047a1f621fbc3950a8502464f2809087d71fdc43884f311190fa61568afc818f0aac1418399018d0f7615a8b1487ab11842d0438b875a2f92007c00f0a21031e00780c68503003c14041e1801e07820dbc00f036d0df600785ac8397003c0e54075801e01d203cc00f00f10cbe007851a85cf003c27242dd801e12ea163c00f07d10aa600784ac84cb003c24e4263801e123a12dc00f087d089600784348357003c21841a3801e0df20bfc00f07d505e6007838a82a7003c132412b801e098a094c00f04b5049e0078224812b003c04a4125801e054a085c00f02fd00860078020802b06d40a2400f87ba0f54093800f024a0b1c0b68015089613640078129024a091412186750cd62bd40d54015801e049c092801502e605e452f405f82e605e44cf4015865e003e16e854508d2003c3228015025204ac08f80e900be068c1c3810b1481068e2a281a307ed017e2348545023e017c173857280bf03a42348645002a04a4095805f05520e1a173c645002a049c092818b0312) (ReplayFast.packedGroup 6 0x1afc0f0c0e7051e01f419383b7062210d419441af801206bc1a6877c835f00240f08299035e0d3410641af801206bc14cc34d0fad06be1a680ef104e11940348927031a16243d985a903c606bc39f420d8476201a0f0c6db0012046441e40098012221a011c09f03c10026004802310c2082605081e187721412004c009072d06e644783a50f89068614483b3073214a418881a10bfa026404e807900422fac19481c5007611b401e849906fa15442ac8537175906861d98504833f0edc051833a818b067c0854083902e310443e40098f3a002404181110e320e7414783270a5201ac0888269190e16d457c88ad186221fa041c0230106044438640838012008c432829704d60ae41d483db047a16e42da880d0f762be445684ff10b500260048b1c80d701f418880830659002603581e106f60a3c0dc81e10a2a0ecc03e839d01ce14a400485d906260e441a880c48013078428a863707660a3c0dc807d05620e74073852900121714062c1c505510026073831308b60e440d080090189078614a83db041216d20dcc02310c106b623f861e83270a6436d4023910e1e7401180cb0db601ae088871880470ae461788870f3a008c03582b90ae2090414a831b0196321c2da8af9115a064c27f86da83270ab43f686d5051207f40c9406b857215c41208295063606b43ce826b0196321c2da8af9115a06e41d88c150dba296c5f3806a837306e43e041ad8f521dbc3fd826b071d064e0738bb500d5008e44380230f3a0a3c0738241052a11940fa8c870b6a16dc57c85a7115a1fdc2ec8193035a04b443e863704b629da0dcc87f071e21ea0d8c55b037211ca06fc20d0ab6078406f851306d104c609881f30a5206bc24d81b087bb14dc32a42b585622d0c2ff84d10ab1098e0cb82b5051a003c054809b0cae2c2c31685c50ba2098c0b083dc87cf04fc1f344998956096c0db837d093106660cc8a56894306343e240698efa01a435f449f852a139224dc7d703260a24030417582ea059221fc2970b0a161c21f8b8c885f05fc462412b89f204aa206c19b02510efe0bf8558841f083c61f43a1851a12042018542871f0ea42dc4387832e0ab41c34389826a056c516818b015a109c2d88b06812708a404941e18ab6083424d83cd03c10da6286817f02560e3a0f0c49f03c10d2e0198c0e868b2d6410f40fd841a0d2c23d80fd01be0d140bf43598dee07d43744283851a07f45c28282868b100c27042dd84821fc206ac2410d710206004800701020352159c40d0431078e051815503c50a0e0fe82b1126e04a4289815b168504ce03d8135160e10ec0cc82e700a60564516400d82662ce400682dc842b065c259405187f6108c11080511716309a0d7c1f3035d06d604e815380aa02ba087c36f0d99040e2b382830bd5034636c8041808204440684041820601040878153013e22e4250882882a7182c087c11501a301042568103037a21aa065c46503ea054a020c0cb0082040c04f85a28197180c02081030566027c08780d10196044408a88b9036a0d6410a83450c010d6608180410566027c45c8115021e032c0688358836b0d641c481b486b3065c0938bc1160e10c2124c05b015d0856325864d07420efc2f08587124e08f435e41b590860da45e7415384d60a6412481528267128c6124061855a2dda020c1b5008201842f94041808201840818215068a0dec099421582060d0438f4133877e0e843914041836a1784304806106b2010408183bd042a13fc09985e2853b0a5c3914215902a0a2c03d8b0b08be09c439041b5808201843844133851e0e7415680e703fa099c5da8133065e04ac1a8850f098104ce0fe82ad0a2e08c2030c0410746180c099806111b6207411e862880c3180c1ac81330746177c57c8b53103a17942bb8041036a0f6c3bc85e10c120e8c2ef8af916a620741f28103077a0a2c0cb807b07e62c2c000881f073a10c403082150bb906d609983a30bbe2be45a98041101104ce301810302660dec14e4133877a040c02083590c0610bc27f83a3052a177c57c8107011206d42f08609077a15cc2f78c15026506d615680e70516065c03d81b5166110be1ac842f0082180c08183bd09ff0ab407380a306f6003c281406b873a296c035849a885f180c02083bd0ae617bc14e85df07db305442142678a52039c14782ad03fa099c0ce8bb502c2057c09482e7142d04ce44b81330f4d0d66020860a86ab2bbc2cc8584837b12dc0de4061856a2db418682b5032e0fb42808af500ee04fc030429d874612b446d889484ab028c4e2408f885e090c5c840418232023c081860300821a9412a872118661c8a12ac3a104aa0d5438f86ff068a0a7424989f484ab0e8412a83558e3e0d64378425584f21c82020c603011e095425680410dc20d5437140418dbe1af41a2804084ab180c04784ad04aa13fc28489270b8513fe1d184ff06aa1e9c1ac889489ff0e8c3d2835911250956081825509fe1854020834507a6225230ac3d3104114261d185850b0e2be42f08b5311b6207227fc10314a6225a12ac25504f3028c007425586f6225a047c1030c06023c52982550dbe1a9413c86aa84ab0b3c28483a30de1023e3018103011e13fc1d085090dbe09543554509859e09ec28487a2811f14c4051808f00ce185437186df0d4a0d1445446158f0a)) (q (ReplayFast.packedGroup 6 0x1c4028801f10321b6414a823d0c7a029402040718ff20464038805100ea07e432485ad0bcd01d6011881880e301442a0865280a3034436c801f00ca0ef40118051023e0a1c19382e701362fa2028c05101d2007a032c19d012e0c54038806480a3007c0cf81410046007c1de85710ada09f415381190732028c03a805103f612cc0aa803517ea2f740788b59142d01d605181030732147407e807507b20f7c094407580ea09940ab80c481fb03f419c81d504ca16044fc405183fa09f461e84f900a214640b08029044230ea028c1fd04fa0142094c129040230442604141820e007a09cc0790049041e0518be882070f341e781ac81fb077c0ed84b5095e097407e406183fa0184000821881fb0f7419740f58882111408540f1827230d421d40e984fa183a011c0d10046007a06fc197050a0b1206ec52b076e0cf2063c287064d007e1b6801f0d5d011e304859c803f037400f80470afa0a7c0fc8040808f011c2be404180820e8c2f3817b17d1011e0238041053e0e8c063861b0b2a06bc08340c786de179c53e8872808f010408c829f0746031c5f485630112124c08385910b262be430485ab008e170c03f84b10a1613aa023c04703a203d426540c780820ec4063865281bb027c40c401f803e0342069c5b701be2d0200fc01f0db1020e1cd857900fa18ca00fc01f013e182c04185790a5a0e3423a822481070a1c041407b80fe0542035c099066d007e04f860b01a61b6403d828700820e6c193801f00d5034e36c80d3050e0104193839b00d615e429585250719034e1438529073a06ac02040c1818207bc0f386ee81831c1c0f486ea81770e6c294828f035502861198028813f08240684083873606aa040c39b00d501b61a982f905fe26e2017c9bf05ee26ea009c0b116e900260098115174e01b4017800900260204617813501d20a3429481fd055e25745c289370252056c06985b1169e062a040cbfd026a04441468081056e0eec2e480a1034618ac29c81b701ba08041a2402f8012004c0368c2f022203a41578283010615c2009c00900da00bc05d809f002630b204fc28d026a0b0412b89ed04b213e4583809f0ba102ee004802f002601b46168119051a04d42ea85db00ee02ec0ff80c08177175409a893713fe13e427d819b0216027e0568bf9145900be009802f0e7502065fe8135051a2c9429d889911620ddc1bf84f9170a14fc2aa842b021500be004806d005e047c09a807b030e020452d88e301760fcc23781290322014c04f402f805e047a04fc15d145900be004806d00f61752009c09f07a61c640368009051a03f408c83ef0206004c27d85370ace052c29486db01e204f44e5802f0eba1f140f68886805f0a94443888f037221f448180b9005d03c6004815101e202b42c2817d182a1d82078c00902a2019c078401383fa044c61b8b59018200a41fd8013078d040e0fe838913fe103449b40fd8a52114a04fc09f023d020e23d80830bf1027e036800902662e9a041c19b04b211ec51b813500ee188c53b8b590252056c5fa406d970604543fb8c4f00122e0c0368263054e065c007809b061a0a341c3888f0b8a05040b08bcb0e3101b614c800917060a34152806d0ace0b02036cb83022a1fdc0418b8302321f1438c8887111e1b6c0368a7c810700245c1855f01fa038203ac0a304ca077a036cc590c2d003603f88a4801300240068541185e00240818289001a0e6423c852900da020c0c9406d801200342a0806d0326040c00480750db5020e4ae88b90152027c60c401b8a82047a006c79d0206002400681150ace0fbc08c801b05421c6200dc1030012006c0d8888e8037040c00680090ace04641f781150e321b6c18e8bb70105003641e8c2f001a006c0818289001214a44ae81931172027c4ec81d708d613720c9c87106d621f2006cc2f00360734004811101d2040c144852903fa0abc4ae81930f8a027c5da819d001a2e9a0c9c29703ce064c43041cd8012156c447401b803620f206fc6170b22073200dcc2f023e037c08180090f8a099c254801a81bf002408180df04d218c42db858705022e9c28d800912c62f0a106c09716a10536127825082630ec42fe80788207040c098876f04761dda098c14d022a0acc10683d306261adc37c81310ff50c4e11d82b38206205a106c119029b040c0a68241020608320a6c6050fad040e004810317050286050814c80130024443414b83fa319c22585f1084e108a034c7c91036052c3b0400980d2045400440698f3a01a438c413182622efa150c817177e16442c382808533205c11d87f680d3002408c8069182a1614140c31d0db501a6034888e83730b2457b81b884ef12540d782a084b7310c18e4009801220f20d7c08917d106ae035832680d31e740d7825b00d209dc2af83b3018e046414481ab165a0a0429d83e30532128443042998d7608fc353427784b6151412d8069035e0aac2af8289076e29a40d58555095614ec28f848a84b730bc034c3d300d10686009800718c101a603480090e0a06bc0cf81a104b61ecc41a86bf053e22b4098c5910b0e0c72034c009104e1194004825b0d7e01a413b8927031a16243d985a903c604c439f425b801206bc416828903fa106c31b825b09320acc2a941e1873214a40f041af835e0d3403641af869a00240d783990a52) (ReplayFast.packedGroup 6 0xfec0af816101da06040ea8025823a00240fe8a5504fa000c01280010872086c3fa80ed08460fa40c0804b139a074c0574025823a00240fe8a55022a046413e82ad041a2e2c2fd8979186e00e4016803b004a13c416e842307d20bb40be8c67015e02140e9804085db06bc5b081a285bb08b42d781918612064216dc2d3068207f4464811d00060ab4004827d02a6062c0f98463122228fc5da848885a70474162c00904c90b0e1618a1d05fa289a161c2f705de2882123c2d71656155a0f3c1e70476091a128c241047a0942102c1f902361b02071c2050e021f54071882a856f1a8463e86c885670acc122876285670acc3a041e983d220a2159c245107d0a8624182d30c1900be01782ff05e626f20f4c46103c906ce13781e8810706cc041425584aa1d0a14fc2b1077d0a1e1ca83a085070ba410f840b07f109de5268a4b05da291a139cbe317a50986122823f10110956122823d0e7908163d8829f0e0107a61f0857a83870a3423781c283a30e542c14193832607dc0f981d082bb05740e881ef04e505760f481f502b907ee0f681e9037104be08b812f03bf0ae40494133822a024a097c11503f5049e09e833e81cf046c35640cf8012077200fc01f0f2d03260e6812f03c102f62048218814b0e4c519400184c2000410b409384ee0a0c0fc824103c2033c0fc824103c209dc0648283039a024c12a8157039a00240fc86470b6e161c150409383f2002413281fd01ce02f414381110402049c049813302ad024e0fe84a702aa232401a80a50126077c04a8c128267191c23385b504ba0814622412783f2041c2cf81570c8e30542da40c982a607e412081e104ee0a0c0048265019e073406485490401033e004826503fa24dc09984f116c206b2064c24103c21444004826502a6033c0648127039a118c0f281110359049e0048265024e04cc0ba81ac855f111c0c741b1801215ca0c9c1b1037207d40c942a184ca23440d6419180da063c4458190842711a425e84c7099e2ba20ffc14b042607fc247820e82f705ec230818685332d9419c424f849e2fb214bc07f038e268c03d4069874e322200dc01b00d1002600d80088527006c1f5428f80360d1a070c01b01c10a2e00d878c8507006c61742818036301213bc01b174d09d600d8c0684e7006c3b4426980361f1a133c01b0691099600d888c84c7006c431425d80362182128c01b0f9d091e00d88068467006c40b4225803621fa109c01b0d45083e00d870c8413006c37e420180361c620ffc01b0e2d07ee00d882283f3006c41e41e780361f5a0f0c01b0fed077600d879e83af006c37641d180361df20e6c01b0f39071600d8734837f006c39741b980361ca20dbc01b0dc906c600d873e835f006c3af41ad80361b6a0d5c01b0ec1068e00d86a68333006c3a8419380361d6a0c8c01b0e91062e00d875c830f006c3dd417b80361f0a0aec01b0f65055e00d87c482a7006c443414b80361c6a0a0c01b0e3904c600d8864821f006c44841078036223a07ec01b0f91034600d87a08177006c427409f87521272042c52d0a5e042a040c40705b501e612682c280e7006c389871d074a1bd2023c28b032201cc0dd4023875a0e4200fc79308c611843c5401b81a2006c08386d88037027c40c857d0036007c1d1829f1911007e00d8023003e01e4023836f0d69011e08c804704de0dbc3ea407986de09d4368804781a215e422f80470a69008e1b7802310ed006e0408085017601e400f801b01f901e600f836d00f203f62ce858704e60dbc3f5407981a20e64294801f062203f42ce809707622fa42c385fd013209cc03c802116760dbc1b982d50fb503f60a582730b0a0dbc3098a7d10d902ee01180bb01fa0dbc43c40fd81a20e6429480230622025c1d88be90bfa026403c802116760b5463a40bb8046321200dc0d1077a006a042c08106da043c042836f0da502161d880d1012e0c44294839917d217f404c807900422cec1b7837305aa1b0a040c0810176007c098814101a203f404283b1086616d432382410ee905061b680d100fa007c52e82dc82630db4068807d0232050406880fd0261050652e883881770e8c00f80d106da05040a9824102ae02ec3ff415781a207bc2dc824704ed054e120814b86de1f9a0a0c11901a213dc05d813186de20ca040c01f06da034403e8023026209043f98081100904c6068807d0232008c422883b010314a404081868047008c098814106da052c11e87ef17521f42098c14b02621f620a0c1410296007c04f86fb029615f40a9801f02ae04c41de85730ffa0d540688293029607bc11e86b900fa0e6c2bc81c508be068c2d087d282af054c00f835501a2052c0f086b882a7052c098801f0fb1052e120836f106204c60988141833e0342098c1310a8a0342098c01f02620dbc3f441318262046432441318ca60454139858515f214cc2be871107460ff2094c4290469040e02480d8800b02ac00240fd873214a452e8311012e04c2078c27d0295037e12e820e818b1b640c9409d90962f0a03ac29500e9026e03b80de812f02745f4406f80de0662048c091011501d6151829f0f6d01c653c849303b90196060835880a305fc2ff4041842606fa011c023003e034403a80030ff20d5442580410c91008e01180d080830194063807d05ce026c0a940238046))) (q (q (ReplayFast.packedGroup 6 0x2982002c00501c6065206fc0050116065405580ad13de273c18f8a630086039c06f400586b600120caca63001e022a0a7c181029d06462d2828e82fb0464049415f866613a2073cb6b01cd0506140818a826f036c1108b8b079504be104823f036d049626a856281a3065406884f503ad04561128141049603f207ac0070add03be202833081db10ac092406b875a01aa00bc091001e005a073c2eb04cd038e17582e081bf0bac171400f85e6003a066c2ef001d030602d82ae810310a404040bf80c20cba05cc35f0595026e0e8800880f3018463940778e2a220441b8799110a13cc36b879901962172032c2f9001d0176055857e80af030403286f280a70dc4007403f853608ca01ec213097a03b425e84c309922ae2015c0f71325006602b80530041003600c80be800f018402e8077001a001c00483ad026e054429b83c4801b002402e8077000e0a34030802b00ae003408b813702a2070c27681bb04b2072c123803d049e0a0c08e81910482032441b403d861603d425c80cd172a27ea015c00900ba01dc003828d026e06ec02b811b007e29dc0614007800e002402e8077023a0a34015803d007606ec21d808e800f002408e808f00ba001c14680790c7e002403b811d13ee04f40dd824f011a09cc2d8402b803a0174004811d0056023a03cc07701362c2c0cb8c4907e901b61a1800e80bb00244fb80ef00da05f4057805d00b601e41e680b880f300241d68061078a01b40be80af00ba016c07789f7051a01e42a1848101730a641814079861a0a34294853702a201e406f84110b3613e4291405d82fa00244fb8061051a017408a815f0a790176004811b00da05f40738b5900de02bc0718053004201741d68061078a04742ea8431017204ba073c06f00da05f405780e300a6008400483ad00c20f1408e811b0baa030c2188b0314c9038e007806d02fa02bc077823701cd0176004800f01de046c02e8baf0585017600483ad00da01840be80af01c60f142ea805c81c70024036817d0236030c0578117023a01bc047843100a609e401080b903220904071836b106d06463f4836b0fdd05f605580ef003a05f400483ad015601b407789f700c20f1418285d5089d05f600480ab01de046c18280c3032104be368836b0dad045603083a1022901b6030828d02fa2c9407780a9015a0674030800f025e0e84036412f825e003a0bec17d001201845ef417d81de12040ce817c833306643fe419d815a0c120ccc241107d064622e800e82fb003c05680a9025d057e31788ee825f01b408ac331067103be00680ef09020b7a077c28d001200344e383f68017001c005838481a70fbc07040c986d620c200bc0170192274c0d389e2819306940d48a7a817703240c540a3846608ec0f0408d84c20952017c30b005e003a038c115022e024a00ec30700da003e00e88490176003c3c3812f0e1601c442a808d104a046c11e86c7101609042df82450fbe1ee42cf874c803b003c3c3812f0e1601c442a808d003a2092007c07110aa04bc38583a9011a209405d811b0d8e09b400787b90b7221444fb885301de034a007c08d104a057c0518853001e0c620afc07110aa04bc38580bb023616b436340ef8176046c363808d0b7a2092046c11d017501c605d811b0d8e01c40b5885280e302ec038808d09cd01c63c3807110a203bc167884881df0a4405d4071817604bc38580710321023605d811d104a05f442880ef02be213404682971882117c262417d817604741c185610f72235c2c8824b03322132077c825052a212416787870a6203bc23081b307aa05f43a681ef00ce1ee40ba82150471057e05d815f03230474412415f857202ec097870b02be1e1c00e88550322214c2ae81998bde27420c8c01d10aa0a54615862510a1057e05d811b052e1b1c22f848502bd007614a80bb04d600743a681f10b95007605d831b0572212412089d10fbe167c3dc801d0c8d06061bc8380828b045c00440e7828a293452282f114910236405812f011901c614a826f01ce01c415d40e78a9216dc2c3860912160f9420a80670ad61e02038c54903ee1c9c0f787670302185c11e880b011a01c41bd8788811b1c2c04681910332048c1ed824101ce1e1c08d84530d6506662da8af918fa046c3624191852a30ac12081810b2216dc63e857b0f061f742e08746830309bc469417d90a61e14363417782ee05b44968211151d02860fe82a5014105ee0bd826882f309f421c41618aca0c820afc1e510a5051613b82fb05ea290a000c11d000104ee0e6846302a50006000813b0097012c121818a8277045410081e3151a041a076cab3097e2ad2030c3950011012e0e2824303c10106277820701b1008e1c98311004500960d781b903460b3c0cc4001800609f408c83ef023a0024000804108460fec01a802503aa012c27889cb13ae0bb40be802d16b10096020842302c200941fd4041823a000c020822d05b60732025c15502be07f410c813b00c10106000811d001204541f781fd04fa000c1568bf50082012c2a580ed16ba23c411082190ada152c26b8519031e0f440a240ed8a960ab45fa800903fa143c2b6817909ae03b4055802d03b606742fd40ed861606442098c80809707f408a8001004a0106215851714aa2e2a000c27d0002047400487f4800309f421c80010846) (ReplayFast.packedGroup 6 0x5740d8809b016201f41cd8001007e2adc0a980090af22cec5588aaf09862af2000c001002e007a000c001008e005e04980170232009c0d682c502ea022c0338574804f0464012c1ad007e002413280a703c9000600080170306002401281fd0126046413e81ad043213c45b08264804b024c00fc1190012000400b818501860a4c2488994802f050401f809301e2012a002c44f002e1122000c00100a602b431d80ab000a00fc14c400580a6016c00b803f0892109400f8017007e014c02d8449084a0f5c04880048003014c01f8001002e016c224809107ae109400f8005800a013a00fc03f001215b404980ab009207240ab4005807e17a422681b08003000402988df007e04cc004844f01420c0402a801f01b602d45998025000a024c013856d05560ecc5f88403014609f410f4025807e054c0c581f30399007e029803f089e0c0405088df0052322c01f80090516007c51e8a3902de0464012402980a600fc227830101420024014828b147d00a631c862706c60312013caa315262aec55880271551000602988df007e002402c8099089e028418080010362007c04d8abb15920a2a000c03f02a60004014815703f602ec0024099807e005c02d80a480b3014c01f81330012034c2b681b10562016400b805b0662024422680e680b300fc06980090ada014c2278059018a0ecc28a85fb06c2026458140d381a6024a073c2310406040a029c0530125034e01f80d281c704cc13a8105020230c41cf80890a0a04c2068c03f02a604cc0db81bf09ea06aa02fc03f02a604cc004814b021e13d41344053823200fc02982a705560af416280e7031204b402f8a2d01c1017e0d6803f02a604cc068815680a7014c08c81330316005c02f80f9157e03ec320842301c62f14088817e8213115c18685d881f7017c029818b01f22afc00b80fb04fe042415482c704520c345c2410981f609fc160805f00a6062c07c8abf002e044a07dc05f00a6062c0c480f9157e005c0998a8b01f60b040848113845e08d430e8497178a04462a68aea821304cc269822081f70afc0a685ef044103e601f80090ada034a02fc0a30012099408c80530316062409a81ad007e04ec0f24053807e00240b6817300a60af42b6840717e22f4c1d98281007e04cc07882350442312a029c05f00a60012067c03f001205ea050c03f00123082029c171134d00fe0298107026600fc100408b8f1e117c031403f8126022c1d480a1007e0b12050c133001202840298093023206b407c814b021e096c06740f9812604640d6813311ae03e42ce820081f3014c08340a180a603e40048111012604640d680a10b820992050c119001204245d7830d054a07f414280a101f603dc61b847709fa11f40b3841c82130a940fe8285021104460ef800103f10426089858b0f5a0b9423e841d165e0fea07dcb59054a07f4142811302f2162c1728c1308fa0cac20e40f98126041c08c8133040206b462881e081cf05cc0c540398312063c01c8a8a814b02440948448813b003c03289b48123113c00b8450811704640d6401d815e0074192804280db0a8c034405397fe024a021c4db007a054a00fc19302a5005e22184030802101c00b801f0086027420280a500a60d5c0458ae515ce069c048878f0332200423087e280a70d5c12b89ed15ca2b9c1ae4043803e005c558401f80a60274201840100da005c20384050886111404580a501ce007c4e08043034e02463c887a308c21e9200fc0a500da03e400f80ad012103e656680cd15ad039e07380ad0c75039e00b8405088a01ea04ec4450139014e07d811d00a6005c20384050802100c221856f0a6205b40458acd02422b8a029c445080a03e407d8401014a039c029887508c22162073c401080a03ec05284030886111403c82870ad2014c07382410fd103ee22180090ad903e622181530802100c07c87fd00f204742b740f98886100c2008405080e005c0a9808b014a082c4338ad10646270c05689e6803f014c00f40a782760992024c0490c1d01ee4db80cd137501b62ae8356802f005c221844500a621ca00bc407080a1004221801700da071c564807b00ce029c0d6813b0f09029e200806d080a0292036c017088a01b412e80a708c613343c8811b0c761b2c033811704f61c3c07c8829163231b207cc44500da047412e40a7888a01b412e8017080a100407c8791023618ec05386ca81f301b412e811d00da20a40fa80651541005e169844500da101c2028401002e0024099884104c6052c0e38ac900f60a5403381ad03ba174c6434017888a01b42038405080203ec0528869000e1e4407c801681f7100420280a5088a01b441481f50f22001c43440f9815a010a076c26d1815039e41f877f08ca20a2071c3ef023d02c6058815281bf0a141f340b1851612340ae8aba813701c408f4063814e05d2024c24d1799011e12881e6808b04ac04d4043935e01944d640059342037c5178a0f009202c45ba800502222cca002c043141e28bc05880df032a0c045338a63082e00142e68b7501f603e40248031008e148407b85cf0bda175c01082cd0116088c0fe8219081e23ac18d8b71032211540768a6b083e0f24271843702d205da021ca0f145e02c406f8a6316ea03e4018804900420fc448b80450086293c4f7810900c6089c59940df81be)) (q (ReplayFast.packedGroup 6 0xc03880928083000c02f80410d5630ac370404196f607940fa87a4807f013c11e8241048a001c0018c6500e2019401f82bb0b6a16dc2c380f30d4a3054371403f80e207d40f786f10e561e9c3b987790b3e1daa008c011103d00ae00d831117d22fbc05580a9005600ba01dc01b08be079201bc88304da03cc2c68611047a16ec3ac88130b821e6201ac26d00e21c7c079858515f231f44404023802a0812010c2410ffa09b400a88950566015c2cf8aef087e1f2a00ec8930b82145401a895880231f342298800801b01c438f400b8eca091442140018002002c02680548017000402a800b00e2036405b8001002200bc00c80a901ba00240158bea80170034007800105aa002c5c98bd1016e025c035802080030034007803700e2003c020800f00162e4c00a800d06a201f45e8807100b200ec0178405003a111c02981eb000215ba00ec02f001a0ba400e800100610076537809a8017002c00e80128017008c030800b06be00fc026802f001a10140078621010a01c432b83910bee2e5428780488017002c00740618046003c0068037815e00dc2fb402380aa00bc0068405001e188404280b9009a008a02cc0db076a02dc5c94041844217da01ec03d02be010201dc03b012a000c0374053801e00240188bd10017002c2fb40238022008a009c053001a000c009899680af2b6c40e4053933a011e055808280870054007804709be0514021808d011e07f40018045051210ac21681a1026e08d2025c03f0095011e223843d008a023a01cc0150e12003c122864f0dcd00ce5e7884318861c2200dc0550032320a008c0eb02710036182807a800b21a4365886b0e1e01b442e400180c2000426b805280031094002800717b2011c000805b168e01e40474001884a0014006803900010036212800516ca1014182400180360004038804f0006001c5ec80470926062400680af01120764061898d00ae01d45c781010b22161c30c400d800602a4006898b002205540e7401180222e545be80d6803701842128005000201c401f8003000e2f642948079017e0a245a38459031217f400d80af00220d2c21c80d71315006e07f8059087100062128005000e2f64030803300f202fc1448001168e116402d80390036097c10b805991d60c1201cc2e9060900ce00380710066051c20380810286052401c80a08067001c5ec842500b20012006c033001a021a02cc071009e011c047843100b606240aa8c0302b200f4001806101860d9c4c5805901b2094c05b8b5680df02cc5c9402797fe009c252806f183a0232032c2950539017e136826f0dc10116022800080930c5c0854031807a0cd2016c6a5171e1b8a007c02d001e00c416c80ad00bd00b6007802f080a0b5c007802f001203bc024402b87ea12e2007c00f005601ec0558a09019a281a007c00f00f500ae044802d015e00ac032898f01ee2662016c00f005a287c0668a24805b003c0168a45019a2922016c02d0145003e032800f014a00b40518a42814b003c0328a1c8147000c5ac402b815e00ac4cd40a18442262a04ec8410efe1b04167882881370874047407b813a01ea04cc36518f1024e35281e50e41000659380008123053c000408b82c20002035c06b000101de03b8000810716cc000400b8016000203ec1810001008e011800080e70a84000406f84560002033c5070001017e210800080b30fdc0004055946a0002029cbdf000101462a38000809f05ac000404b916a0002024c91d0001011e4738000808727dc000403f8756000201ec3ad000100a62b28000804f15840004025875e000200fc55d000100761e1800080370f0400040198726000200bc00107fe11542174015823a0002004c38b0001000e08d8001812604640018001007e054c00480c309220a4c5158a1b099e28a2001c093002a00fc00480030ada0fba001c119035a0054001805f0032007c00b8415161e00a200cc1ad004a000c01f8153026600242c885950c12186c24781ff030e29f40984017802a000c02f8119035a005c01f8153003e018c068801902c6007461880fd003600f200fc025000600fc0a98133019e1184071820e8033005400180190232017c0d688d70c2e16440148027004a007c00b8285007e00240fe85fb01be25e40934029807e054c099807318620452013c00300be235c2c8801d1862041a00cc01f002e0a140008135127e2ec400c401d826604ba00ac0270282007401382ab0266000c00083ef005218dc110804303fa009400b8285007e0024084830d090e005405e40298a9e152c15a401d804e0aac0008029015202b40a083ef0bfe152c00e403d83da28ea014c017061a009c1558029027a00f400a81fd028100f600b8029027e009c15582850382066c02881408053009400b8285007e00240a8824f017a0cfa013c025002e000401f8009127e02b40b282d1146d009600f8003002e0a14000800900fe00945838135146e0964013893f058200640b28bb117760fec23e8b34804b0094013c01700fe007c04d80c7010606d417340258282005c1868003050a000401f815300120fbc0fe82a50ada2e141db82b50a9605fc241803c803f01bc00b4003802e000c0494017803e00fc004856d002e04cc0be811f01d2038200fc017000200fc00484b7033e12340214017804a046401f81530012) (q (ReplayFast.packedGroup 5 0x2be463e823d0b8e010c40980c102b60112009c00f0002009c00186e30da2004c00f86d6802700341d48527000e039463e834f0b2e2e3c1ba8493061e00c2008caef000f0044011800f0002009c0068009002a000c0388843106e0b240198591000e161c46888408023003c0008027002a007c421400180060004008801680030064008800d0012000c00d80010d961b5c1f2858f18f9000600a8013003614c42b78000803700440018019001a006c1ed86ab000e1b8200dc0110006004c00d801f0dc5006e00685b515f231f400880030dad004e0088003009e1b840098019002200240018071003616d42db8af90c120f9415b401b8022000c00c800d07b6048c3558a530d61004e0de80128033004400c4001808e000404840118036004400a883e8027007400986350156000404c89fa8027011c009401f8976003200dc011001a002400a80031052006c04e877f179e06342c287b500ce0fb200dc009002a004400381e9108100460068009002a003c14a80110036007c04f800b10d6016c065801301ea1e9a00fc01b009e007c00e85f4803f006c008801d001a0a540048c2b047a090400a880f0fa2192c046846100c5007600781bd0bde14540f5863517a20f4402e401b8022006c00e800d005e001c00a800300e201da00ec011009e006e0068295048a00f403480370b8d0046577800d04821ff400885850b0e2be42db8c7d01da220400a889500ae0acc027801c802300d40068295013d00360068071007100360068071002a1c24038801b00122bbc2c6861104da007c00d800900e21c8438780070021007e4a3870e8037000c03886a48023032c37840098012005400d88410076004200dc01b009e00aa00dc0070022002400a804f00361dec18e85850012005441d807100a21c0a00dc009002a032200bc0150d81004600180150d82002600d800908f2005c22f8003003e004402482710c0e106436b401f8012006c092804a8013005c004801980061b7a00bc0090032005c00d847900e2008438f4017803611e423f8015004a007c00b80568033002400d845f001e006401381e51125006600d845f00e20064016803903ca00f6441802f98fa16f42c8402d8032002401a40198032012c00a856f0096006c26c802e803302ac5f4401180061b82004c019007e006c22f807100ca010403f8009021a0042004c0710032000c016849300110066007823d048a00fc00d845f061a006400180710a5600940248295008201fc23880730022035435486bd02ca07f412482b1053e05fc27e886f007a17fa008c049052a0104001805f047a090457781e50b0e00442db849e8093) (ReplayFast.packedGroup 2 0xf0002009c00a8003000a007c00540058002193c0074003800e0044009800d052a00f40348013002201c40018009001e00040138005000e003401e82cf047a09143cc85c70eb2170440940118026001c0078001001a022c01480110b0a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18088 : (runProg 6 (evenMask 217) (s18088,get4 s18088 0) p18088).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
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
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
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
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h12 h28 h44 h46 h60 h64 h72 h76 h80 h88 h99 h103 h104 h106 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u11 := (R u44 (R u28 (R u12 Z575 12) 28) 44)
  have u10 := (R u44 (R u28 (R u12 Z581 12) 28) 44)
  have u16 := (R u44 (R u28 (R u12 Z584 12) 28) 44)
  have u4 := (R u44 (R u28 (R u12 Z585 12) 28) 44)
  have u92 := (R u28 Z1413 28)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u108 := (R u44 Z2242 44)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s18088 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5650 u60 60) u124 124),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u93 Z1287 93),(R Z7106 u64 64),(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u113 Z2549 113),Z3855⟩,⟨⟨Z290,(R (R Z5857 u60 60) u124 124),Z290,Z290⟩,⟨(R u93 Z1529 93),(R Z7541 u104 104),(R u93 Z1529 93),(R u93 Z1529 93)⟩,Z2778,Z4588⟩,⟨⟨(R (R Z745 u11 11) u16 16),(R Z6180 u10 10),(R (R Z745 u11 11) u16 16),(R (R Z745 u11 11) u16 16)⟩,Z1860,(R (R Z2995 u106 106) u124 124),(R Z5261 u106 106)⟩,⟨⟨Z1018,Z6668,Z1018,Z1018⟩,(R u109 Z2318 109),Z3384,Z5464⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5706 u60 60) u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1359 u92 92),(R Z7251 u10 10),(R Z1359 u92 92),(R Z1359 u92 92)⟩,(R u49 Z2590 49),Z4146⟩,⟨⟨(R u103 (R u72 Z335 72) 103),(R (R Z5964 u4 4) u10 10),(R u103 (R u72 Z335 72) 103),(R u103 (R u72 Z335 72) 103)⟩,⟨(R u29 Z1568 29),(R Z7647 u88 88),(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u103 Z2819 103),Z5064⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z6402 u88 88),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,Z1940,(R Z3050 u124 124),(R (R Z5310 u60 60) u124 124)⟩,⟨⟨Z1091,(R (R Z6794 u4 4) u88 88),Z1091,Z1091⟩,(R u45 Z2385 45),Z3501,Z5502⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5750 u60 60) u124 124),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u28 (R u12 Z1425 12) 28),(R (R (R Z7342 u11 11) u64 64) u88 88),(R u28 (R u12 Z1425 12) 28),(R u28 (R u12 Z1425 12) 28)⟩,Z2664,(R Z4288 u106 106)⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z6014 u4 4),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R (R Z1654 u88 88) u92 92),(R (R Z7733 u99 99) u104 104),(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,Z2844,(R (R Z5145 u60 60) u124 124)⟩,⟨⟨Z928,(R Z6472 u88 88),Z928,Z928⟩,Z2041,Z3208,Z5369⟩,⟨⟨(R Z1145 u88 88),(R (R Z6858 u4 4) u104 104),(R Z1145 u88 88),(R Z1145 u88 88)⟩,(R u80 Z2471 80),Z3635,Z5572⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z5808 u60 60) u124 124),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1495 93),(R Z7502 u88 88),(R u93 Z1495 93),(R u93 Z1495 93)⟩,Z2748,(R (R Z4410 u60 60) u124 124)⟩,⟨⟨Z564,(R Z6068 u99 99),Z564,Z564⟩,⟨(R Z1786 u39 39),(R Z7808 u104 104),(R Z1786 u39 39),(R Z1786 u39 39)⟩,(R (R Z2892 u88 88) u104 104),(R (R Z5190 u60 60) u124 124)⟩,⟨⟨Z980,(R Z6580 u99 99),Z980,Z980⟩,(R (R Z2236 u99 99) u108 108),Z3298,Z5411⟩,⟨⟨(R Z1198 u88 88),(R (R Z6981 u64 64) u88 88),(R Z1198 u88 88),(R Z1198 u88 88)⟩,(R u113 Z2516 113),Z3759,Z5621⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5660 u60 60) u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u28 Z1309 28),(R (R Z7137 u99 99) u104 104),(R u28 Z1309 28),(R u28 Z1309 28)⟩,(R u113 Z2553 113),Z3874⟩,⟨⟨Z300,Z5864,Z300,Z300⟩,⟨(R u93 Z1533 93),(R (R Z7545 u64 64) u104 104),(R u93 Z1533 93),(R u93 Z1533 93)⟩,Z2782,Z4608⟩,⟨⟨(R u80 Z755 80),(R Z6212 u10 10),(R u80 Z755 80),(R u80 Z755 80)⟩,(R (R Z1868 u99 99) u108 108),(R Z3023 u60 60),(R (R Z5265 u60 60) u124 124)⟩,⟨⟨(R (R Z1036 u88 88) u92 92),(R Z6712 u64 64),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,(R u109 Z2322 109),Z3455,Z5472⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5722 u60 60) u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1402,(R (R Z7269 u10 10) u104 104),Z1402,Z1402⟩,(R u113 Z2605 113),Z4216⟩,⟨⟨(R u80 (R u72 Z381 72) 80),(R (R Z5982 u4 4) u88 88),(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u93 Z1582 93),(R (R (R Z7659 u64 64) u88 88) u99 99),(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u103 Z2823 103),(R (R Z5085 u60 60) u124 124)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z6420 u104 104),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R Z1972 u104 104),(R u109 (R u93 Z3141 93) 109),Z5322⟩,⟨⟨Z1111,(R Z6812 u4 4),Z1111,Z1111⟩,(R u45 Z2398 45),Z3531,Z5516⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5758 u60 60) u124 124),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u29 Z1474 29),(R (R (R Z7362 u11 11) u99 99) u104 104),(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R Z2675 u124 124),Z4318⟩,⟨⟨Z550,(R (R Z6026 u4 4) u64 64),Z550,Z550⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z7740 u64 64) u99 99),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2852,Z5159⟩,⟨⟨Z934,(R (R Z6490 u64 64) u88 88),Z934,Z934⟩,(R (R Z2052 u8 8) u39 39),Z3237,Z5377⟩,⟨⟨Z1154,(R Z6907 u10 10),Z1154,Z1154⟩,(R u49 Z2492 49),Z3644,Z5580⟩⟩,⟨⟨⟨Z267,(R (R Z5814 u60 60) u124 124),Z267,Z267⟩,⟨Z1500,(R Z7508 u88 88),Z1500,Z1500⟩,Z2757,Z4450⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z6080,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1791 u39 39),Z7833,(R Z1791 u39 39),(R Z1791 u39 39)⟩,(R u113 Z2927 113),Z5208⟩,⟨⟨Z986,(R (R Z6600 u64 64) u99 99),Z986,Z986⟩,(R Z2241 u99 99),Z3306,Z5426⟩,⟨⟨Z1205,(R Z7039 u10 10),Z1205,Z1205⟩,(R u113 Z2520 113),Z3794,(R (R (R Z5635 u60 60) u106 106) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z5690 u60 60) u106 106) u124 124),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1343,(R (R Z7206 u10 10) u99 99),Z1343,Z1343⟩,(R u113 Z2557 113),Z3879⟩,⟨⟨(R (R Z324 u8 8) u39 39),Z5868,(R (R Z324 u8 8) u39 39),(R (R Z324 u8 8) u39 39)⟩,⟨Z1553,(R Z7572 u88 88),Z1553,Z1553⟩,Z2786,Z4694⟩,⟨⟨(R u80 (R u72 Z805 72) 80),(R (R Z6246 u11 11) u88 88),(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,(R u109 (R u103 Z1899 103) 109),Z3042,(R (R (R Z5295 u60 60) u106 106) u124 124)⟩,⟨⟨(R (R Z1041 u88 88) u92 92),(R (R (R Z6755 u4 4) u10 10) u99 99),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,(R u109 Z2328 109),Z3462,(R (R Z5478 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z5735 u60 60) u106 106) u124 124),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1408 u92 92),(R Z7310 u11 11),(R Z1408 u92 92),(R Z1408 u92 92)⟩,Z2628,Z4254⟩,⟨⟨(R u65 Z434 65),(R (R Z5994 u4 4) u99 99),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1592 93),(R (R (R Z7666 u64 64) u88 88) u104 104),(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u103 Z2830 103),(R (R Z5112 u60 60) u124 124)⟩,⟨⟨Z906,(R Z6448 u64 64),Z906,Z906⟩,(R Z1976 u104 104),Z3158,(R (R Z5337 u60 60) u124 124)⟩,⟨⟨Z1119,(R (R Z6823 u4 4) u88 88),Z1119,Z1119⟩,(R u109 (R u103 Z2419 103) 109),Z3595,(R Z5535 u106 106)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5783 u60 60) u124 124),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1486 93),Z7491,(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R Z2680 u124 124),(R Z4342 u106 106)⟩,⟨⟨Z556,Z6046,Z556,Z556⟩,⟨Z1736,(R Z7745 u104 104),Z1736,Z1736⟩,(R Z2864 u64 64),(R (R (R Z5175 u60 60) u106 106) u124 124)⟩,⟨⟨Z960,(R Z6540 u104 104),Z960,Z960⟩,(R u109 Z2121 109),Z3258,Z5385⟩,⟨⟨Z1172,Z6949,Z1172,Z1172⟩,(R u113 Z2508 113),Z3651,(R (R Z5595 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u72 Z277 72),(R (R (R Z5844 u60 60) u106 106) u124 124),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R u29 Z1505 29),(R Z7523 u104 104),(R u29 Z1505 29),(R u29 Z1505 29)⟩,Z2770,Z4516⟩,⟨⟨(R (R (R Z693 u10 10) u16 16) u46 46),Z6116,(R (R (R Z693 u10 10) u16 16) u46 46),(R (R (R Z693 u10 10) u16 16) u46 46)⟩,Z1821,Z2946,(R (R Z5219 u60 60) u124 124)⟩,⟨⟨(R u28 Z991 28),(R Z6616 u104 104),(R u28 Z991 28),(R u28 Z991 28)⟩,(R u44 (R u12 Z2257 12) 44),(R Z3315 u124 124),Z5439⟩,⟨⟨Z1212,Z7085,Z1212,Z1212⟩,(R u49 Z2524 49),Z3816,Z5641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5700,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1355 u92 92),(R (R Z7228 u10 10) u88 88),(R Z1355 u92 92),(R Z1355 u92 92)⟩,(R u49 Z2579 49),Z3884⟩,⟨⟨(R u103 (R u72 Z330 72) 103),(R Z5954 u4 4),(R u103 (R u72 Z330 72) 103),(R u103 (R u72 Z330 72) 103)⟩,⟨(R u29 Z1564 29),(R (R Z7597 u99 99) u104 104),(R u29 Z1564 29),(R u29 Z1564 29)⟩,Z2815,(R (R Z4722 u60 60) u124 124)⟩,⟨⟨(R u80 (R u72 Z817 72) 80),(R Z6356 u88 88),(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,(R u109 (R u103 Z1912 103) 109),(R Z3046 u124 124),(R (R Z5304 u60 60) u124 124)⟩,⟨⟨(R u93 Z1076 93),(R (R Z6769 u4 4) u11 11),(R u93 Z1076 93),(R u93 Z1076 93)⟩,(R u109 Z2363 109),Z3488,(R (R Z5496 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5741,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u28 Z1414 28),(R Z7315 u11 11),(R u28 Z1414 28),(R u28 Z1414 28)⟩,(R Z2653 u60 60),Z4274⟩,⟨⟨Z455,(R Z6006 u4 4),Z455,Z455⟩,⟨Z1606,(R Z7678 u88 88),Z1606,Z1606⟩,Z2835,(R (R Z5124 u60 60) u124 124)⟩,⟨⟨Z923,(R (R Z6460 u88 88) u99 99),Z923,Z923⟩,(R (R u103 (R Z2026 u99 99) 103) u104 104),Z3201,Z5353⟩,⟨⟨Z1140,(R Z6842 u4 4),Z1140,Z1140⟩,(R u109 (R u103 Z2423 103) 109),Z3619,(R (R Z5548 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u72 Z180 72),(R (R (R Z5799 u60 60) u106 106) u124 124),(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R u93 Z1490 93),Z7496,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u113 Z2719 113),(R (R Z4358 u60 60) u124 124)⟩,⟨⟨(R Z560 u76 76),(R Z6056 u88 88),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R Z1760 u106 106),(R (R Z7772 u99 99) u104 104),(R Z1760 u106 106),(R Z1760 u106 106)⟩,Z2877,Z5183⟩,⟨⟨Z970,Z6560,Z970,Z970⟩,(R u44 Z2150 44),Z3263,(R (R Z5405 u60 60) u124 124)⟩,⟨⟨Z1193,Z6957,Z1193,Z1193⟩,(R u113 Z2512 113),Z3694,(R (R Z5605 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u72 Z286 72),(R Z5852 u106 106),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R u29 Z1509 29),(R Z7533 u99 99),(R u29 Z1509 29),(R u29 Z1509 29)⟩,Z2774,Z4546⟩,⟨⟨(R u80 Z709 80),(R Z6140 u104 104),(R u80 Z709 80),(R u80 Z709 80)⟩,(R u44 Z1829 44),Z2979,Z5242⟩,⟨⟨(R u28 Z1000 28),Z6654,(R u28 Z1000 28),(R u28 Z1000 28)⟩,(R u109 Z2314 109),Z3341,(R (R Z5451 u60 60) u124 124)⟩,⟨⟨(R Z1224 u8 8),Z7090,(R Z1224 u8 8),(R Z1224 u8 8)⟩,(R u49 Z2529 49),Z3827,Z5645⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5651 u60 60) u124 124),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u93 Z1292 93),(R (R Z7117 u64 64) u88 88),(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u113 Z2550 113),Z3866⟩,⟨⟨Z291,(R (R Z5860 u60 60) u124 124),Z291,Z291⟩,⟨(R u93 Z1530 93),(R Z7542 u104 104),(R u93 Z1530 93),(R u93 Z1530 93)⟩,Z2779,(R Z4596 u106 106)⟩,⟨⟨(R (R Z746 u11 11) u16 16),(R (R Z6186 u10 10) u88 88),(R (R Z746 u11 11) u16 16),(R (R Z746 u11 11) u16 16)⟩,(R (R (R Z1865 u99 99) u104 104) u108 108),(R (R Z2996 u106 106) u124 124),Z5262⟩,⟨⟨Z1019,(R Z6672 u64 64),Z1019,Z1019⟩,(R u109 Z2319 109),Z3385,Z5467⟩⟩,⟨⟨⟨Z35,Z5712,Z35,Z35⟩,⟨Z1360,(R Z7252 u10 10),Z1360,Z1360⟩,(R u49 Z2591 49),Z4152⟩,⟨⟨(R u103 (R u72 Z336 72) 103),(R Z5974 u4 4),(R u103 (R u72 Z336 72) 103),(R u103 (R u72 Z336 72) 103)⟩,⟨(R u29 Z1569 29),(R (R Z7651 u64 64) u88 88),(R u29 Z1569 29),(R u29 Z1569 29)⟩,Z2820,Z5068⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z6404 u88 88),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z1943,Z3051,(R (R Z5311 u60 60) u124 124)⟩,⟨⟨Z1095,(R (R Z6798 u4 4) u104 104),Z1095,Z1095⟩,(R u45 Z2386 45),Z3505,(R (R Z5503 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z5751 u60 60) u124 124),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u28 (R u12 Z1427 12) 28),(R (R Z7353 u11 11) u99 99),(R u28 (R u12 Z1427 12) 28),(R u28 (R u12 Z1427 12) 28)⟩,Z2667,Z4298⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z6016 u4 4),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z7735 u99 99),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2846,(R Z5150 u106 106)⟩,⟨⟨Z931,(R Z6474 u88 88),Z931,Z931⟩,Z2042,Z3209,(R (R Z5370 u60 60) u124 124)⟩,⟨⟨Z1146,(R (R Z6860 u4 4) u104 104),Z1146,Z1146⟩,(R u80 Z2477 80),Z3637,Z5577⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5809,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1496 93),(R (R Z7503 u88 88) u99 99),(R u93 Z1496 93),(R u93 Z1496 93)⟩,Z2749,Z4422⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z6070 u104 104),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R Z1787 u39 39),(R Z7809 u104 104),(R Z1787 u39 39),(R Z1787 u39 39)⟩,Z2893,(R (R Z5191 u60 60) u124 124)⟩,⟨⟨Z983,(R Z6582 u99 99),Z983,Z983⟩,(R (R Z2237 u99 99) u108 108),Z3299,(R (R Z5412 u60 60) u124 124)⟩,⟨⟨(R Z1199 u88 88),(R Z7004 u99 99),(R Z1199 u88 88),(R Z1199 u88 88)⟩,(R u113 Z2517 113),Z3763,(R (R Z5622 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5669 u60 60) u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u28 Z1322 28),(R Z7169 u64 64),(R u28 Z1322 28),(R u28 Z1322 28)⟩,(R u113 Z2554 113),Z3875⟩,⟨⟨(R Z321 u8 8),Z5865,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u93 Z1534 93),Z7553,(R u93 Z1534 93),(R u93 Z1534 93)⟩,Z2783,(R (R (R Z4662 u60 60) u106 106) u124 124)⟩,⟨⟨(R u80 Z756 80),(R Z6214 u10 10),(R u80 Z756 80),(R u80 Z756 80)⟩,(R (R (R Z1869 u99 99) u104 104) u108 108),Z3037,(R (R Z5274 u60 60) u124 124)⟩,⟨⟨(R (R Z1037 u88 88) u92 92),(R (R (R Z6748 u4 4) u10 10) u11 11),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,(R u109 Z2323 109),Z3456,(R Z5474 u106 106)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5732 u106 106),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1403,(R Z7280 u10 10),Z1403,Z1403⟩,(R u113 Z2612 113),(R (R Z4242 u60 60) u124 124)⟩,⟨⟨(R u80 (R u72 Z384 72) 80),(R (R Z5984 u4 4) u88 88),(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u93 Z1583 93),(R (R Z7661 u88 88) u104 104),(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R u103 Z2827 103),(R (R Z5099 u60 60) u124 124)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z6428,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R Z1973 u104 104),(R u109 (R u93 Z3147 93) 109),(R (R Z5324 u60 60) u124 124)⟩,⟨⟨Z1114,(R (R Z6817 u4 4) u64 64),Z1114,Z1114⟩,(R u109 Z2409 109),Z3540,(R Z5525 u106 106)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z5771 u60 60) u106 106) u124 124),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u29 Z1483 29),(R (R Z7364 u11 11) u99 99),(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R Z2676 u124 124),Z4326⟩,⟨⟨Z551,(R (R Z6028 u4 4) u64 64),Z551,Z551⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z7742 u104 104),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2853,(R (R Z5162 u60 60) u124 124)⟩,⟨⟨Z941,(R (R Z6492 u64 64) u88 88),Z941,Z941⟩,(R (R Z2053 u8 8) u39 39),Z3242,Z5378⟩,⟨⟨Z1155,(R Z6918 u11 11),Z1155,Z1155⟩,(R u49 Z2495 49),Z3645,(R (R Z5581 u60 60) u124 124)⟩⟩,⟨⟨⟨(R Z270 u8 8),(R (R Z5815 u60 60) u124 124),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u29 Z1502 29),(R Z7510 u88 88),(R u29 Z1502 29),(R u29 Z1502 29)⟩,Z2762,(R (R Z4458 u60 60) u124 124)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z6082,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,Z1818,(R u113 Z2933 113),Z5211⟩,⟨⟨Z988,(R Z6608 u104 104),Z988,Z988⟩,(R u44 (R u12 Z2246 12) 44),Z3310,(R (R Z5428 u60 60) u124 124)⟩,⟨⟨Z1206,(R Z7054 u11 11),Z1206,Z1206⟩,(R u113 Z2521 113),Z3795,(R Z5636 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5695 u60 60) u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1352,(R (R Z7207 u10 10) u104 104),Z1352,Z1352⟩,(R u113 Z2558 113),Z3880⟩,⟨⟨(R (R Z325 u8 8) u39 39),(R (R Z5869 u60 60) u124 124),(R (R Z325 u8 8) u39 39),(R (R Z325 u8 8) u39 39)⟩,⟨(R u29 Z1555 29),(R (R Z7577 u64 64) u88 88),(R u29 Z1555 29),(R u29 Z1555 29)⟩,Z2787,Z4696⟩,⟨⟨(R u80 Z807 80),(R Z6272 u11 11),(R u80 Z807 80),(R u80 Z807 80)⟩,(R u109 Z1905 109),Z3043,Z5298⟩,⟨⟨Z1042,(R (R (R Z6756 u4 4) u10 10) u104 104),Z1042,Z1042⟩,(R u109 Z2357 109),Z3464,(R Z5490 u106 106)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5736 u106 106),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1409 u92 92),(R (R Z7311 u11 11) u99 99),(R Z1409 u92 92),(R Z1409 u92 92)⟩,(R Z2649 u60 60),Z4258⟩,⟨⟨(R u65 Z441 65),(R (R Z5996 u4 4) u99 99),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1593 93),(R Z7673 u88 88),(R u93 Z1593 93),(R u93 Z1593 93)⟩,Z2831,Z5117⟩,⟨⟨Z907,(R Z6454 u88 88),Z907,Z907⟩,(R u103 Z2019 103),(R (R Z3181 u46 46) u64 64),Z5343⟩,⟨⟨Z1121,(R (R (R Z6828 u4 4) u64 64) u88 88),Z1121,Z1121⟩,(R u109 Z2420 109),Z3613,Z5537⟩⟩,⟨⟨⟨(R u72 Z173 72),(R (R Z5786 u60 60) u124 124),(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R u93 Z1487 93),(R Z7492 u99 99),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u49 Z2682 49),Z4350⟩,⟨⟨Z557,Z6050,Z557,Z557⟩,⟨Z1750,(R (R Z7747 u64 64) u104 104),Z1750,Z1750⟩,Z2867,(R Z5176 u106 106)⟩,⟨⟨Z962,Z6548,Z962,Z962⟩,(R u109 Z2122 109),Z3259,(R (R Z5387 u60 60) u124 124)⟩,⟨⟨Z1186,(R Z6950 u99 99),Z1186,Z1186⟩,(R u113 Z2509 113),Z3689,Z5596⟩⟩,⟨⟨⟨Z281,(R (R (R Z5847 u60 60) u106 106) u124 124),Z281,Z281⟩,⟨(R u29 Z1506 29),Z7525,(R u29 Z1506 29),(R u29 Z1506 29)⟩,Z2771,Z4538⟩,⟨⟨(R (R (R Z694 u10 10) u16 16) u46 46),(R Z6124 u88 88),(R (R (R Z694 u10 10) u16 16) u46 46),(R (R (R Z694 u10 10) u16 16) u46 46)⟩,(R u44 Z1823 44),Z2965,Z5224⟩,⟨⟨(R u28 Z994 28),(R Z6620 u104 104),(R u28 Z994 28),(R u28 Z994 28)⟩,(R u44 (R u12 Z2260 12) 44),(R Z3316 u124 124),(R (R Z5440 u60 60) u124 124)⟩,⟨⟨Z1214,(R Z7086 u99 99),Z1214,Z1214⟩,(R u49 Z2525 49),Z3818,Z5642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5701,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1356 u92 92),(R (R Z7235 u10 10) u88 88),(R Z1356 u92 92),(R Z1356 u92 92)⟩,(R u49 Z2587 49),Z3885⟩,⟨⟨(R u72 Z332 72),(R Z5956 u4 4),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u29 Z1565 29),(R Z7629 u64 64),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u103 Z2816 103),(R (R Z4724 u60 60) u124 124)⟩,⟨⟨(R u80 (R u72 Z818 72) 80),Z6380,(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,Z1924,(R Z3047 u124 124),Z5305⟩,⟨⟨(R u93 Z1077 93),(R (R (R Z6771 u4 4) u11 11) u104 104),(R u93 Z1077 93),(R u93 Z1077 93)⟩,(R u109 Z2364 109),Z3489,Z5499⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5742,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u28 (R u12 Z1416 12) 28),(R (R Z7320 u11 11) u88 88),(R u28 (R u12 Z1416 12) 28),(R u28 (R u12 Z1416 12) 28)⟩,(R Z2654 u60 60),Z4276⟩,⟨⟨Z491,(R Z6008 u4 4),Z491,Z491⟩,⟨(R (R Z1630 u16 16) u64 64),(R (R Z7681 u64 64) u88 88),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,Z2840,Z5133⟩,⟨⟨Z925,(R (R Z6462 u88 88) u104 104),Z925,Z925⟩,(R (R u103 Z2027 103) u104 104),Z3205,Z5358⟩,⟨⟨(R Z1142 u88 88),(R (R (R Z6848 u4 4) u99 99) u104 104),(R Z1142 u88 88),(R Z1142 u88 88)⟩,(R u109 Z2424 109),Z3620,Z5554⟩⟩,⟨⟨⟨(R u72 Z186 72),Z5802,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R u93 Z1492 93),Z7497,(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u113 Z2720 113),Z4362⟩,⟨⟨(R Z561 u76 76),Z6062,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1761,(R (R (R Z7775 u64 64) u99 99) u104 104),Z1761,Z1761⟩,(R (R Z2889 u88 88) u104 104),(R (R Z5184 u60 60) u124 124)⟩,⟨⟨Z971,(R Z6568 u64 64),Z971,Z971⟩,Z2189,Z3292,Z5408⟩,⟨⟨(R Z1195 u88 88),(R Z6958 u64 64),(R Z1195 u88 88),(R Z1195 u88 88)⟩,(R u113 Z2513 113),Z3741,(R Z5610 u106 106)⟩⟩,⟨⟨⟨(R u72 Z287 72),Z5853,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R u29 Z1510 29),(R Z7534 u99 99),(R u29 Z1510 29),(R u29 Z1510 29)⟩,Z2775,Z4556⟩,⟨⟨(R u80 Z710 80),Z6148,(R u80 Z710 80),(R u80 Z710 80)⟩,Z1830,Z2990,(R (R Z5244 u60 60) u124 124)⟩,⟨⟨Z1002,Z6656,Z1002,Z1002⟩,(R u109 Z2315 109),Z3373,Z5458⟩,⟨⟨(R u29 Z1255 29),Z7091,(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u49 Z2530 49),Z3830,Z5646⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z5652,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u93 Z1293 93),(R Z7128 u99 99),(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u113 Z2551 113),Z3868⟩,⟨⟨Z293,(R (R Z5861 u60 60) u124 124),Z293,Z293⟩,⟨(R u93 Z1531 93),(R Z7543 u104 104),(R u93 Z1531 93),(R u93 Z1531 93)⟩,Z2780,Z4602⟩,⟨⟨(R (R Z747 u11 11) u16 16),(R Z6196 u10 10),(R (R Z747 u11 11) u16 16),(R (R Z747 u11 11) u16 16)⟩,(R (R (R Z1866 u99 99) u104 104) u108 108),(R (R Z2998 u106 106) u124 124),Z5263⟩,⟨⟨Z1025,Z6676,Z1025,Z1025⟩,(R u109 Z2320 109),Z3451,Z5469⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5714 u60 60) u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u28 Z1369 28),(R (R (R Z7257 u10 10) u99 99) u104 104),(R u28 Z1369 28),(R u28 Z1369 28)⟩,(R u113 Z2602 113),(R (R Z4178 u60 60) u124 124)⟩,⟨⟨(R u103 Z342 103),(R Z5978 u4 4),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u93 Z1580 93),(R (R (R Z7652 u88 88) u99 99) u104 104),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u103 Z2821 103),(R (R Z5070 u60 60) u124 124)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z6416 u99 99),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z1969,(R u45 (R u29 Z3115 29) 45),Z5314⟩,⟨⟨Z1107,(R Z6800 u4 4),Z1107,Z1107⟩,(R u45 Z2394 45),Z3506,(R (R Z5506 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5752,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u28 (R u12 Z1430 12) 28),(R (R Z7354 u11 11) u104 104),(R u28 (R u12 Z1430 12) 28),(R u28 (R u12 Z1430 12) 28)⟩,Z2670,(R (R Z4302 u60 60) u124 124)⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z6018 u4 4),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z7736 u99 99),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2847,Z5151⟩,⟨⟨Z932,(R Z6476 u88 88),Z932,Z932⟩,Z2044,(R Z3234 u64 64),Z5373⟩,⟨⟨(R Z1147 u88 88),Z6887,(R Z1147 u88 88),(R Z1147 u88 88)⟩,(R (R Z2482 u104 104) u108 108),Z3639,(R (R Z5578 u60 60) u124 124)⟩⟩,⟨⟨⟨Z244,Z5810,Z244,Z244⟩,⟨(R u93 Z1497 93),(R (R Z7504 u88 88) u104 104),(R u93 Z1497 93),(R u93 Z1497 93)⟩,Z2750,Z4426⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z6072 u104 104),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R Z1788 u39 39),(R (R Z7811 u64 64) u104 104),(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R u49 Z2895 49),Z5203⟩,⟨⟨Z984,(R Z6584 u99 99),Z984,Z984⟩,(R (R Z2239 u99 99) u108 108),Z3304,(R (R Z5416 u60 60) u124 124)⟩,⟨⟨Z1202,(R Z7011 u104 104),Z1202,Z1202⟩,(R u113 Z2518 113),Z3764,Z5623⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5675,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1341,(R Z7202 u10 10),Z1341,Z1341⟩,(R u113 Z2555 113),Z3877⟩,⟨⟨(R (R Z322 u8 8) u39 39),(R (R Z5866 u60 60) u124 124),(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨(R u93 Z1535 93),Z7555,(R u93 Z1535 93),(R u93 Z1535 93)⟩,Z2784,(R (R (R Z4664 u60 60) u106 106) u124 124)⟩,⟨⟨(R u80 Z757 80),(R Z6216 u10 10),(R u80 Z757 80),(R u80 Z757 80)⟩,(R (R Z1870 u104 104) u108 108),Z3038,Z5280⟩,⟨⟨(R Z1038 u88 88),(R (R (R Z6752 u4 4) u10 10) u88 88),(R Z1038 u88 88),(R Z1038 u88 88)⟩,(R u109 Z2325 109),Z3458,Z5476⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5733 u106 106),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1406,(R Z7307 u11 11),Z1406,Z1406⟩,(R u113 Z2614 113),(R (R Z4244 u60 60) u124 124)⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R Z5990 u4 4),(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u93 Z1590 93),(R (R Z7662 u88 88) u104 104),(R u93 Z1590 93),(R u93 Z1590 93)⟩,Z2828,Z5105⟩,⟨⟨Z883,Z6430,Z883,Z883⟩,(R Z1974 u104 104),(R u109 (R u93 Z3150 93) 109),Z5330⟩,⟨⟨Z1117,(R (R Z6819 u4 4) u88 88),Z1117,Z1117⟩,(R u109 (R u103 Z2410 103) 109),Z3545,Z5527⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5776 u60 60) u124 124),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u93 Z1484 93),(R (R Z7371 u11 11) u104 104),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R Z2678 u124 124),Z4334⟩,⟨⟨Z554,Z6032,Z554,Z554⟩,⟨Z1712,(R Z7743 u104 104),Z1712,Z1712⟩,Z2856,(R Z5172 u106 106)⟩,⟨⟨Z957,(R Z6536 u99 99),Z957,Z957⟩,(R (R Z2055 u8 8) u39 39),Z3243,(R (R Z5379 u60 60) u124 124)⟩,⟨⟨Z1158,Z6946,Z1158,Z1158⟩,(R u113 Z2506 113),Z3647,(R (R Z5584 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u72 Z275 72),(R Z5839 u106 106),(R u72 Z275 72),(R u72 Z275 72)⟩,⟨(R u29 Z1503 29),(R (R Z7511 u64 64) u88 88),(R u29 Z1503 29),(R u29 Z1503 29)⟩,Z2768,Z4470⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z6084,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,Z1819,(R u113 Z2934 113),Z5217⟩,⟨⟨Z989,(R Z6610 u104 104),Z989,Z989⟩,(R u44 (R u12 Z2249 12) 44),(R Z3311 u124 124),Z5434⟩,⟨⟨Z1208,Z7082,Z1208,Z1208⟩,Z2522,Z3799,Z5638⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5698,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1353,(R Z7209 u10 10),Z1353,Z1353⟩,(R u49 Z2576 49),Z3881⟩,⟨⟨(R u72 Z328 72),(R (R Z5870 u60 60) u124 124),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R u29 Z1556 29),(R Z7588 u99 99),(R u29 Z1556 29),(R u29 Z1556 29)⟩,Z2796,(R (R Z4698 u60 60) u124 124)⟩,⟨⟨(R u80 (R u72 Z811 72) 80),(R (R Z6292 u11 11) u64 64),(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,(R u109 Z1906 109),Z3044,(R (R Z5300 u60 60) u124 124)⟩,⟨⟨(R u29 Z1044 29),(R (R Z6761 u4 4) u10 10),(R u29 Z1044 29),(R u29 Z1044 29)⟩,(R u109 Z2358 109),Z3465,(R (R (R Z5491 u60 60) u106 106) u124 124)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5738,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1410 u92 92),(R (R Z7312 u11 11) u104 104),(R Z1410 u92 92),(R Z1410 u92 92)⟩,Z2651,Z4262⟩,⟨⟨(R u65 Z446 65),(R (R Z5998 u4 4) u104 104),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1594 93),(R Z7674 u88 88),(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R u103 Z2832 103),(R Z5120 u106 106)⟩,⟨⟨Z920,(R Z6456 u88 88),Z920,Z920⟩,(R (R u103 (R Z2024 u99 99) 103) u104 104),(R (R Z3182 u46 46) u64 64),Z5347⟩,⟨⟨Z1128,(R (R Z6839 u4 4) u99 99),Z1128,Z1128⟩,(R u109 Z2421 109),Z3614,(R (R Z5539 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u72 Z174 72),(R (R Z5787 u60 60) u124 124),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R u93 Z1488 93),(R Z7493 u104 104),(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u113 Z2708 113),Z4352⟩,⟨⟨Z558,Z6052,Z558,Z558⟩,⟨Z1751,(R (R Z7770 u99 99) u104 104),Z1751,Z1751⟩,Z2868,Z5178⟩,⟨⟨Z967,Z6550,Z967,Z967⟩,(R u109 Z2128 109),Z3260,Z5388⟩,⟨⟨Z1187,(R Z6951 u104 104),Z1187,Z1187⟩,(R u113 Z2510 113),Z3690,(R Z5601 u106 106)⟩⟩,⟨⟨⟨(R u72 Z284 72),(R (R (R Z5850 u60 60) u106 106) u124 124),(R u72 Z284 72),(R u72 Z284 72)⟩,⟨(R u29 Z1507 29),Z7529,(R u29 Z1507 29),(R u29 Z1507 29)⟩,Z2772,(R (R Z4542 u60 60) u124 124)⟩,⟨⟨(R (R Z695 u16 16) u46 46),Z6132,(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,Z1824,(R Z2969 u60 60),Z5230⟩,⟨⟨Z996,(R Z6624 u104 104),Z996,Z996⟩,(R (R u45 Z2312 45) u46 46),Z3337,Z5441⟩,⟨⟨Z1216,(R Z7087 u104 104),Z1216,Z1216⟩,(R u49 Z2526 49),Z3823,Z5643⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5702 u60 60) u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1357 u92 92),(R (R Z7248 u10 10) u99 99),(R Z1357 u92 92),(R Z1357 u92 92)⟩,(R u49 Z2588 49),Z4126⟩,⟨⟨(R u103 (R u72 Z333 72) 103),(R Z5958 u4 4),(R u103 (R u72 Z333 72) 103),(R u103 (R u72 Z333 72) 103)⟩,⟨(R u29 Z1566 29),(R (R Z7643 u88 88) u99 99),(R u29 Z1566 29),(R u29 Z1566 29)⟩,Z2817,(R (R Z4726 u60 60) u124 124)⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z6382,(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,Z1936,(R Z3048 u124 124),Z5306⟩,⟨⟨(R u93 Z1082 93),(R (R (R Z6778 u4 4) u11 11) u64 64),(R u93 Z1082 93),(R u93 Z1082 93)⟩,(R u109 Z2365 109),Z3493,(R (R Z5500 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5744 u60 60) u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u28 (R u12 Z1419 12) 28),(R Z7327 u11 11),(R u28 (R u12 Z1419 12) 28),(R u28 (R u12 Z1419 12) 28)⟩,Z2660,Z4278⟩,⟨⟨Z502,(R Z6010 u4 4),Z502,Z502⟩,⟨(R u80 Z1642 80),(R (R Z7684 u64 64) u88 88),(R u80 Z1642 80),(R u80 Z1642 80)⟩,Z2841,(R (R Z5135 u60 60) u124 124)⟩,⟨⟨Z926,(R (R Z6464 u88 88) u104 104),Z926,Z926⟩,(R (R u103 (R Z2028 u99 99) 103) u104 104),Z3206,(R (R Z5360 u60 60) u124 124)⟩,⟨⟨(R Z1143 u88 88),(R (R Z6850 u4 4) u99 99),(R Z1143 u88 88),(R Z1143 u88 88)⟩,Z2435,Z3632,(R (R (R Z5569 u60 60) u106 106) u124 124)⟩⟩,⟨⟨⟨(R Z191 u76 76),(R (R Z5804 u60 60) u124 124),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u93 Z1493 93),Z7498,(R u93 Z1493 93),(R u93 Z1493 93)⟩,Z2731,Z4378⟩,⟨⟨(R Z562 u76 76),Z6064,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R Z1762 u106 106),(R Z7803 u104 104),(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R (R Z2890 u88 88) u104 104),Z5186⟩,⟨⟨Z972,(R (R Z6570 u99 99) u104 104),Z972,Z972⟩,(R u44 Z2197 44),Z3293,(R (R Z5409 u60 60) u124 124)⟩,⟨⟨(R Z1196 u88 88),(R (R Z6973 u88 88) u99 99),(R Z1196 u88 88),(R Z1196 u88 88)⟩,(R u113 Z2514 113),Z3756,Z5611⟩⟩,⟨⟨⟨(R u72 Z288 72),(R (R Z5854 u60 60) u124 124),(R u72 Z288 72),(R u72 Z288 72)⟩,⟨(R u93 Z1527 93),(R (R Z7538 u64 64) u99 99),(R u93 Z1527 93),(R u93 Z1527 93)⟩,Z2776,(R (R Z4578 u60 60) u124 124)⟩,⟨⟨Z722,Z6150,Z722,Z722⟩,(R u44 Z1832 44),(R (R Z2993 u106 106) u124 124),Z5253⟩,⟨⟨(R u28 Z1004 28),Z6660,(R u28 Z1004 28),(R u28 Z1004 28)⟩,(R u109 Z2316 109),Z3375,Z5459⟩,⟨⟨(R u93 Z1281 93),Z7092,(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u49 Z2531 49),Z3847,(R (R Z5647 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z5658,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u93 Z1299 93),(R Z7129 u104 104),(R u93 Z1299 93),(R u93 Z1299 93)⟩,(R u113 Z2552 113),Z3873⟩,⟨⟨Z298,(R (R Z5863 u60 60) u124 124),Z298,Z298⟩,⟨(R u93 Z1532 93),(R Z7544 u104 104),(R u93 Z1532 93),(R u93 Z1532 93)⟩,Z2781,Z4604⟩,⟨⟨(R Z748 u16 16),(R (R Z6204 u10 10) u104 104),(R Z748 u16 16),(R Z748 u16 16)⟩,(R (R Z1867 u99 99) u104 104),Z2999,Z5264⟩,⟨⟨Z1031,Z6680,Z1031,Z1031⟩,(R u109 Z2321 109),Z3452,(R (R Z5470 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5720,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1400,(R (R Z7259 u10 10) u99 99),Z1400,Z1400⟩,(R u113 Z2603 113),(R (R Z4180 u60 60) u124 124)⟩,⟨⟨(R u72 Z380 72),(R Z5980 u4 4),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u93 Z1581 93),(R (R Z7655 u88 88) u99 99),(R u93 Z1581 93),(R u93 Z1581 93)⟩,Z2822,Z5083⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z6418 u104 104),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R Z1971 u104 104),(R u45 (R u29 Z3121 29) 45),Z5317⟩,⟨⟨Z1108,(R (R Z6806 u4 4) u88 88),Z1108,Z1108⟩,(R u45 Z2395 45),Z3528,(R (R Z5507 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5757,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u29 Z1470 29),(R Z7356 u11 11),(R u29 Z1470 29),(R u29 Z1470 29)⟩,Z2673,(R (R Z4304 u60 60) u124 124)⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z6024 u4 4),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z7737 u99 99),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z2850,(R (R Z5154 u60 60) u124 124)⟩,⟨⟨Z933,(R Z6482 u88 88),Z933,Z933⟩,(R Z2051 u39 39),(R Z3235 u64 64),Z5376⟩,⟨⟨Z1148,(R Z6903 u10 10),Z1148,Z1148⟩,(R u49 Z2490 49),Z3642,Z5579⟩⟩,⟨⟨⟨Z247,(R (R Z5811 u60 60) u124 124),Z247,Z247⟩,⟨(R u93 Z1499 93),(R Z7506 u88 88),(R u93 Z1499 93),(R u93 Z1499 93)⟩,Z2754,Z4430⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z6078,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1789,(R (R Z7816 u64 64) u104 104),Z1789,Z1789⟩,(R u113 Z2921 113),(R (R Z5205 u60 60) u124 124)⟩,⟨⟨Z985,(R Z6588 u99 99),Z985,Z985⟩,(R (R Z2240 u99 99) u108 108),Z3305,Z5421⟩,⟨⟨Z1203,(R Z7013 u104 104),Z1203,Z1203⟩,(R u113 Z2519 113),Z3793,(R Z5632 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5677 u60 60) u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1342,(R (R Z7203 u10 10) u88 88),Z1342,Z1342⟩,(R u113 Z2556 113),Z3878⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R (R Z5867 u60 60) u124 124),(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨(R u93 Z1536 93),(R Z7568 u88 88),(R u93 Z1536 93),(R u93 Z1536 93)⟩,Z2785,(R (R Z4684 u60 60) u124 124)⟩,⟨⟨Z776,(R Z6224 u10 10),Z776,Z776⟩,Z1871,Z3041,(R (R Z5282 u60 60) u124 124)⟩,⟨⟨(R (R Z1040 u88 88) u92 92),(R (R Z6754 u4 4) u10 10),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,(R u109 Z2326 109),Z3460,Z5477⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5734 u106 106),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1407 u92 92),(R (R Z7308 u11 11) u88 88),(R Z1407 u92 92),(R Z1407 u92 92)⟩,(R u113 Z2616 113),Z4250⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),(R Z5992 u4 4),(R (R (R u72 Z402 72) u88 88) u104 104),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨(R u93 Z1591 93),(R (R Z7663 u88 88) u104 104),(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u103 Z2829 103),Z5110⟩,⟨⟨Z894,Z6432,Z894,Z894⟩,Z1975,(R u109 (R u93 Z3151 93) 109),Z5335⟩,⟨⟨Z1118,(R (R (R Z6821 u4 4) u88 88) u104 104),Z1118,Z1118⟩,(R u109 Z2411 109),Z3591,(R (R Z5529 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5780 u60 60) u124 124),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1485 93),(R Z7489 u88 88),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R Z2679 u124 124),Z4336⟩,⟨⟨Z555,(R Z6040 u11 11),Z555,Z555⟩,⟨Z1735,(R Z7744 u104 104),Z1735,Z1735⟩,Z2859,(R Z5174 u106 106)⟩,⟨⟨Z959,(R Z6538 u104 104),Z959,Z959⟩,(R u45 Z2084 45),Z3245,(R Z5383 u106 106)⟩,⟨⟨Z1167,(R Z6947 u88 88),Z1167,Z1167⟩,(R u113 Z2507 113),Z3649,Z5593⟩⟩,⟨⟨⟨(R u72 Z276 72),(R (R (R Z5840 u60 60) u106 106) u124 124),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R u29 Z1504 29),(R Z7522 u99 99),(R u29 Z1504 29),(R u29 Z1504 29)⟩,Z2769,(R (R Z4502 u60 60) u124 124)⟩,⟨⟨Z671,Z6114,Z671,Z671⟩,(R u44 Z1820 44),Z2942,Z5218⟩,⟨⟨Z990,(R Z6612 u104 104),Z990,Z990⟩,(R u44 (R u12 Z2255 12) 44),(R Z3312 u124 124),Z5438⟩,⟨⟨Z1210,(R Z7083 u88 88),Z1210,Z1210⟩,(R u49 Z2523 49),Z3811,(R (R Z5640 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5699 u60 60) u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1354 u92 92),(R Z7213 u10 10),(R Z1354 u92 92),(R Z1354 u92 92)⟩,(R u49 Z2578 49),Z3882⟩,⟨⟨(R u72 Z329 72),(R (R Z5872 u60 60) u124 124),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R u29 Z1557 29),(R Z7589 u104 104),(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R Z2810 u39 39),(R (R Z4700 u60 60) u124 124)⟩,⟨⟨(R u80 (R u72 Z812 72) 80),(R Z6354 u88 88),(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,(R u109 (R u103 Z1911 103) 109),Z3045,Z5303⟩,⟨⟨(R u93 Z1070 93),(R (R (R Z6763 u4 4) u10 10) u64 64),(R u93 Z1070 93),(R u93 Z1070 93)⟩,(R u109 Z2359 109),Z3467,(R Z5492 u106 106)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5740 u60 60) u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1411 u92 92),(R Z7314 u11 11),(R Z1411 u92 92),(R Z1411 u92 92)⟩,(R Z2652 u60 60),Z4270⟩,⟨⟨(R u65 Z447 65),(R (R Z6000 u4 4) u104 104),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1595 93),(R (R Z7677 u64 64) u88 88),(R u93 Z1595 93),(R u93 Z1595 93)⟩,(R u103 Z2833 103),Z5122⟩,⟨⟨Z921,(R (R Z6458 u88 88) u99 99),Z921,Z921⟩,(R (R u103 (R Z2025 u99 99) 103) u104 104),Z3195,(R (R Z5349 u60 60) u124 124)⟩,⟨⟨Z1139,(R (R Z6840 u4 4) u104 104),Z1139,Z1139⟩,(R u109 (R u103 Z2422 103) 109),Z3615,Z5541⟩⟩,⟨⟨⟨(R u72 Z179 72),(R Z5798 u106 106),(R u72 Z179 72),(R u72 Z179 72)⟩,⟨(R u93 Z1489 93),Z7495,(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u113 Z2714 113),Z4354⟩,⟨⟨(R Z559 u76 76),(R Z6054 u88 88),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R Z1759 u106 106),(R (R Z7771 u99 99) u104 104),(R Z1759 u106 106),(R Z1759 u106 106)⟩,Z2871,(R (R Z5180 u60 60) u124 124)⟩,⟨⟨Z969,Z6552,Z969,Z969⟩,(R Z2133 u106 106),Z3261,Z5404⟩,⟨⟨Z1190,Z6953,Z1190,Z1190⟩,(R u113 Z2511 113),Z3691,Z5603⟩⟩,⟨⟨⟨(R u72 Z285 72),(R (R (R Z5851 u60 60) u106 106) u124 124),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u29 Z1508 29),(R (R Z7531 u99 99) u104 104),(R u29 Z1508 29),(R u29 Z1508 29)⟩,Z2773,(R (R Z4544 u60 60) u124 124)⟩,⟨⟨(R u80 Z708 80),(R Z6136 u99 99),(R u80 Z708 80),(R u80 Z708 80)⟩,(R u44 Z1826 44),(R Z2972 u60 60),Z5231⟩,⟨⟨(R u28 Z998 28),(R (R Z6628 u64 64) u104 104),(R u28 Z998 28),(R u28 Z998 28)⟩,(R u109 Z2313 109),Z3339,Z5449⟩,⟨⟨Z1219,Z7089,Z1219,Z1219⟩,(R u49 Z2528 49),Z3825,(R (R Z5644 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5705 u60 60) u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1358,(R (R Z7249 u10 10) u104 104),Z1358,Z1358⟩,(R u49 Z2589 49),Z4130⟩,⟨⟨(R u72 Z334 72),(R (R Z5962 u4 4) u10 10),(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u29 Z1567 29),(R (R Z7644 u88 88) u104 104),(R u29 Z1567 29),(R u29 Z1567 29)⟩,Z2818,(R (R Z4728 u60 60) u124 124)⟩,⟨⟨(R u80 (R Z826 u76 76) 80),(R Z6400 u64 64),(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,Z1937,(R Z3049 u124 124),(R (R Z5307 u60 60) u124 124)⟩,⟨⟨(R u93 Z1083 93),(R Z6793 u4 4),(R u93 Z1083 93),(R u93 Z1083 93)⟩,Z2382,Z3498,Z5501⟩⟩,⟨⟨⟨Z87,(R (R Z5747 u60 60) u124 124),Z87,Z87⟩,⟨(R u28 (R u12 Z1421 12) 28),(R (R Z7338 u11 11) u88 88),(R u28 (R u12 Z1421 12) 28),(R u28 (R u12 Z1421 12) 28)⟩,Z2661,Z4280⟩,⟨⟨(R Z506 u76 76),(R Z6012 u4 4),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u80 Z1648 80),(R (R Z7686 u64 64) u88 88),(R u80 Z1648 80),(R u80 Z1648 80)⟩,Z2843,Z5143⟩,⟨⟨Z927,(R Z6470 u88 88),Z927,Z927⟩,(R u103 (R Z2029 u99 99) 103),Z3207,Z5368⟩,⟨⟨(R Z1144 u88 88),(R (R Z6857 u4 4) u104 104),(R Z1144 u88 88),(R Z1144 u88 88)⟩,(R (R (R Z2459 u16 16) u46 46) u64 64),Z3633,(R Z5571 u106 106)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5807,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1494 93),(R Z7500 u64 64),(R u93 Z1494 93),(R u93 Z1494 93)⟩,Z2734,Z4406⟩,⟨⟨(R Z563 u76 76),(R Z6066 u99 99),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R Z1763 u106 106),(R Z7804 u104 104),(R Z1763 u106 106),(R Z1763 u106 106)⟩,(R (R Z2891 u88 88) u104 104),(R (R Z5187 u60 60) u124 124)⟩,⟨⟨Z979,(R (R Z6572 u99 99) u104 104),Z979,Z979⟩,Z2231,Z3294,Z5410⟩,⟨⟨(R Z1197 u88 88),(R (R Z6974 u88 88) u104 104),(R Z1197 u88 88),(R Z1197 u88 88)⟩,(R u113 Z2515 113),Z3758,(R (R Z5614 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u72 Z289 72),Z5856,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u93 Z1528 93),(R Z7540 u104 104),(R u93 Z1528 93),(R u93 Z1528 93)⟩,Z2777,(R (R Z4580 u60 60) u124 124)⟩,⟨⟨Z724,(R Z6168 u64 64),Z724,Z724⟩,(R u44 Z1835 44),(R Z2994 u124 124),(R (R Z5255 u60 60) u124 124)⟩,⟨⟨(R u28 Z1007 28),Z6664,(R u28 Z1007 28),(R u28 Z1007 28)⟩,(R u109 Z2317 109),Z3382,(R (R Z5461 u60 60) u124 124)⟩,⟨⟨(R u93 Z1286 93),Z7093,(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u49 Z2532 49),Z3854,Z5648⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18088 ok18088)
