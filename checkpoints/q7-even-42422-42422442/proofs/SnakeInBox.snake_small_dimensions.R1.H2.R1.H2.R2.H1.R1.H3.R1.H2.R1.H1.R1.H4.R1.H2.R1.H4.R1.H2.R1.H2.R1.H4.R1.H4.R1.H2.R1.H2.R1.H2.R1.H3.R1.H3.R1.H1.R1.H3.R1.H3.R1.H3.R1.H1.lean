import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s34257 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227973) (lf 1153055658313941062) (lf 57349)) (node (lf 1279038238836817932) (lf 711652313672122384) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 125907571875973) (lf 6715425586424339398702) (lf 125907571875973) (lf 125907571875973)) (node (lf 7315693637) (lf 11812274184) (lf 7315693637) (lf 7315693637))) (node (node (lf 13356032135) (lf 3277175) (lf 13356032135) (lf 13356032135)) (node (lf 59926403964965) (lf 810734804546256920) (lf 59926403964965) (lf 59926403964965)) (node (lf 8560262142083443769480) (lf 1130533257969762312) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 132507057873069) (lf 11812323342) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 96216999387275) (lf 86871888125980) (lf 96216999387275) (lf 96216999387275)) (node (lf 12282388627) (lf 131951865233436) (lf 12282388627) (lf 12282388627)) (node (lf 7852466197) (lf 1269816) (lf 7852466197) (lf 7852466197)) (node (lf 134706416615604) (lf 135251071254566) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 702645114753925252) (lf 15033172035) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 2056383) (lf 1008906382693105718) (lf 2056383) (lf 2056383)) (node (lf 1810587) (lf 138004279394360) (lf 1810587) (lf 1810587)) (node (lf 3326217) (lf 1153029267752779812) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1204363) (lf 3424597) (lf 1204363) (lf 1204363)) (node (lf 1335331) (lf 10604380176) (lf 1335331) (lf 1335331)) (node (lf 8486466154191170060422) (lf 8855401021365870575662) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1892455) (lf 882780298319167496) (lf 1892455) (lf 1892455))) (node (node (lf 84122371432581) (lf 3473791) (lf 84122371432581) (lf 84122371432581)) (node (lf 8707655931444491223180) (lf 6420241640352802766872) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 129757137731724) (lf 1130485979371716622) (lf 129757137731724) (lf 129757137731724)) (node (lf 16175194287) (lf 114359142055956) (lf 16175194287) (lf 16175194287))) (node (node (lf 1187857) (lf 900827138327379996) (lf 1187857) (lf 1187857)) (node (lf 1098981675319574692) (lf 6715425576528734748700) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 103367511432038939215052822) (lf 15838961772) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16577896665) (lf 15570108472) (lf 16577896665) (lf 16577896665))) (node (node (lf 100615582834823) (lf 878307492130979886) (lf 100615582834823) (lf 100615582834823)) (node (lf 499741) (lf 98967723868206) (lf 499741) (lf 499741)) (node (lf 1827031) (lf 140754334285892) (lf 1827031) (lf 1827031)) (node (lf 3326231) (lf 972886382975057990) (lf 3326231) (lf 3326231)))) (node (node (node (lf 4630814725) (lf 3473761) (lf 4630814725) (lf 4630814725)) (node (lf 125906229502117) (lf 131951059927056) (lf 125906229502117) (lf 125906229502117)) (node (lf 48933166948361) (lf 7379562420672666271798) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040911047) (lf 1153030365385375752) (lf 16040911047) (lf 16040911047))) (node (node (lf 765696608578928779) (lf 864770297789153296) (lf 765696608578928779) (lf 765696608578928779)) (node (lf 131403519221903) (lf 7896017195049270280216) (lf 131403519221903) (lf 131403519221903)) (node (lf 53331750363153) (lf 137998641856532) (lf 53331750363153) (lf 53331750363153)) (node (lf 141303419363537) (lf 114359276273686) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 114908697043081) (lf 100066498166838) (lf 114908697043081) (lf 114908697043081)) (node (lf 93696104730989123407855638) (lf 8265105201110486532124) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076798002144061571270) (lf 891802896575283236) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7852630077) (lf 118760544075846) (lf 7852630077) (lf 7852630077))) (node (node (lf 1253401) (lf 1008905279020490804) (lf 1253401) (lf 1253401)) (node (lf 12953575583) (lf 109964048269376) (lf 12953575583) (lf 12953575583)) (node (lf 1013431976714764496) (lf 1130533263338471512) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3309863) (lf 140753864360052) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4764803079) (lf 3178861) (lf 4764803079) (lf 4764803079)) (node (lf 819750800901554310) (lf 8264961079325340647440) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 119310502125705) (lf 1130480481410842632) (lf 119310502125705) (lf 119310502125705)) (node (lf 15638241481) (lf 90169349013516) (lf 15638241481) (lf 15638241481))) (node (node (lf 95117487743109) (lf 810737553325326360) (lf 95117487743109) (lf 95117487743109)) (node (lf 132504104607917) (lf 8855446045267516456984) (lf 132504104607917) (lf 132504104607917)) (node (lf 16174948553) (lf 137998776074262) (lf 16174948553) (lf 16174948553)) (node (lf 9445818464106941382832) (lf 11812503588) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 1220629) (lf 13087637548) (lf 1220629) (lf 1220629)) (node (lf 1405158271937331224) (lf 963864888861179948) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 12691792317210438467608) (lf 140754334040102) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 141303419248833) (lf 135254426697816) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 119307280507017) (lf 1008911876090257472) (lf 119307280507017) (lf 119307280507017)) (node (lf 140750441922748) (lf 7896017206044386557996) (lf 140750441922748) (lf 140750441922748)) (node (lf 1925351) (lf 76974940848136) (lf 1925351) (lf 1925351)) (node (lf 3309881) (lf 8560262135479863541828) (lf 3309881) (lf 3309881))))) (node (node (node (node (lf 155659) (lf 3211591) (lf 8707908152260916215888) (lf 155659)) (node (lf 121506572181645) (lf 6715299469142098378768) (lf 121506572181645) (lf 121506572181645)) (node (lf 12027736550504451858498) (lf 8264952088618760306734) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 6778560549) (lf 114358336749576) (lf 6778560549) (lf 6778560549))) (node (node (lf 40133315338247) (lf 3219847) (lf 40133315338247) (lf 40133315338247)) (node (lf 11068532865973856059404) (lf 963857191877132312) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 15906513093) (lf 140754333794312) (lf 15906513093) (lf 15906513093)) (node (lf 16175177901) (lf 114358739402766) (lf 16175177901) (lf 16175177901))) (node (node (lf 9731956871) (lf 878296495806578716) (lf 9731956871) (lf 9731956871)) (node (lf 31339638579237) (lf 7084324429206577840156) (lf 31339638579237) (lf 31339638579237)) (node (lf 1531287650886631444) (lf 16845930564) (lf 1531287650886631444) (lf 1531287650886631444)) (node (lf 7986798679) (lf 13288996934) (lf 7986798679) (lf 7986798679))) (node (node (lf 810733705035423876) (lf 16107044931) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 2056363) (lf 1008911880251244608) (lf 2056363) (lf 2056363)) (node (lf 2056403) (lf 138005219033144) (lf 2056403) (lf 2056403)) (node (lf 3162383) (lf 972874287676063782) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1597587) (lf 3424599) (lf 1597587) (lf 1597587)) (node (lf 417827) (lf 819742003264143376) (lf 417827) (lf 417827)) (node (lf 57729259987013) (lf 8264961099116549947444) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047274535) (lf 140746615619592) (lf 7047274535) (lf 7047274535))) (node (node (lf 684626317392527492) (lf 734170311808974864) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1433647) (lf 8264916047727113371672) (lf 1433647) (lf 1433647)) (node (lf 14027382927) (lf 1130493675953225742) (lf 14027382927) (lf 14027382927)) (node (lf 1974385) (lf 17181081620) (lf 1974385) (lf 1974385))) (node (node (lf 44531361882121) (lf 1008892084880957468) (lf 44531361882121) (lf 44531361882121)) (node (lf 1098981675319459988) (lf 8264952078723155656732) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 119311441748119) (lf 16375513115) (lf 119311441748119) (lf 119311441748119)) (node (lf 17248985321) (lf 16509747256) (lf 17248985321) (lf 17248985321))) (node (node (lf 118208171532435) (lf 1008913530592428078) (lf 118208171532435) (lf 118208171532435)) (node (lf 12685058221) (lf 117659421818926) (lf 12685058221) (lf 12685058221)) (node (lf 1585320401457315920) (lf 1130531063107223622) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3440925) (lf 1044949474571255888) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13221568645) (lf 3162467) (lf 13221568645) (lf 13221568645)) (node (lf 1026915284114751620) (lf 8855211853688846254096) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57729796874249) (lf 8265042165009354391606) (lf 57729796874249) (lf 57729796874249)) (node (lf 15503777959) (lf 9076734907762302648328) (lf 15503777959) (lf 15503777959))) (node (node (lf 15944059559941) (lf 963849490866397200) (lf 15944059559941) (lf 15944059559941)) (node (lf 8781505959783715651750) (lf 7896026202248525037592) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12396716473473078722576) (lf 1130522263658627092) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 132507057856721) (lf 17181098006) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 7674638247921714299016) (lf 107215269904448) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 135801968320663) (lf 11678236718) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076798002144061472918) (lf 1130534359360454692) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 25502253116) (lf 17181491270) (lf 25502253116) (lf 25502253116))) (node (node (lf 31337759301641) (lf 864791194952532022) (lf 31337759301641) (lf 31337759301641)) (node (lf 864796144030826654) (lf 123158724870216) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1153045214430691536) (lf 140754334449752) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3391789) (lf 140750776483896) (lf 3391789) (lf 3391789)))) (node (node (node (lf 2617434119) (lf 3342701) (lf 2617434119) (lf 2617434119)) (node (lf 8486322024707295297670) (lf 85772107743256) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 114912455598217) (lf 9127026696) (lf 114912455598217) (lf 114912455598217)) (node (lf 7315742763) (lf 114358605185036) (lf 7315742763) (lf 7315742763))) (node (node (lf 11611021453) (lf 864780748853870616) (lf 11611021453) (lf 11611021453)) (node (lf 1080961229026328720) (lf 819742004069449756) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 16174948497) (lf 1130522263792844822) (lf 16174948497) (lf 16174948497)) (node (lf 7852679219) (lf 118758262374436) (lf 7852679219) (lf 7852679219))) (node (node (lf 29139004497941) (lf 13087703092) (lf 29139004497941) (lf 29139004497941)) (node (lf 499739) (lf 900815593589506094) (lf 499739) (lf 499739)) (node (lf 119311441666201) (lf 138002669371472) (lf 119311441666201) (lf 119311441666201)) (node (lf 3219847) (lf 17181769832) (lf 3219847) (lf 3219847))) (node (node (lf 118757524684948) (lf 963880284506996808) (lf 118757524684948) (lf 118757524684948)) (node (lf 1597507) (lf 8264961094718503436332) (lf 1597507) (lf 1597507)) (node (lf 1990891) (lf 7305577260705321746440) (lf 1990891) (lf 1990891)) (node (lf 3506491) (lf 1153055658179723332) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1138821) (lf 3342663) (lf 1153056758496673872) (lf 1138821)) (node (lf 990895282651873420) (lf 8264825971336519286800) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12027736550504384708614) (lf 8855256906177794457646) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15638241445) (lf 130851011411976) (lf 15638241445) (lf 15638241445))) (node (node (lf 79791760533807327459983364) (lf 3441021) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 130304007577765) (lf 95667712540696) (lf 130304007577765) (lf 130304007577765)) (node (lf 15906513037) (lf 138000521592844) (lf 15906513037) (lf 15906513037)) (node (lf 7584211051) (lf 135249460641806) (lf 7584211051) (lf 7584211051))) (node (node (lf 96217938911371) (lf 810733699330375708) (lf 96217938911371) (lf 96217938911371)) (node (lf 64325255864357) (lf 8855211860285916020764) (lf 64325255864357) (lf 64325255864357)) (node (lf 65426915254343) (lf 13959299099) (lf 65426915254343) (lf 65426915254343)) (node (lf 16577880279) (lf 15839133804) (lf 16577880279) (lf 16577880279))) (node (node (lf 84023517546404981246148614) (lf 878300894926897196) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 4362575917) (lf 1008923974879150166) (lf 4362575917) (lf 4362575917)) (node (lf 1810589) (lf 1130517868833275972) (lf 1810589) (lf 1810589)) (node (lf 3440913) (lf 1153035864956862502) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1409359877) (lf 3391835) (lf 1409359877) (lf 1409359877)) (node (lf 1466531) (lf 94567664025616) (lf 1466531) (lf 1466531)) (node (lf 44535120453641) (lf 8265006135112823734324) (lf 44535120453641) (lf 44535120453641)) (node (lf 7986798663) (lf 8560172030501967134728) (lf 7986798663) (lf 7986798663))) (node (node (lf 900803498022609030) (lf 878287698908119056) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 11142328850567594852390) (lf 7084333434206809341976) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 16040648847) (lf 1130531059349127182) (lf 16040648847) (lf 16040648847)) (node (lf 62129722695761) (lf 7674737328758622568468) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1225023080250834952) (lf 1080971123422527516) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 65424767508531) (lf 8264961085922410414108) (lf 65424767508531) (lf 65424767508531)) (node (lf 119311441649815) (lf 16846340214) (lf 119311441649815) (lf 119311441649815)) (node (lf 1153056760913527000) (lf 118760409858116) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 118209782210711) (lf 864790095440904244) (lf 118209782210711) (lf 118209782210711)) (node (lf 4362592311) (lf 109963242962996) (lf 4362592311) (lf 4362592311)) (node (lf 123710025179345) (lf 1130538759688732742) (lf 123710025179345) (lf 123710025179345)) (node (lf 3178789) (lf 1044953872617767000) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11074183301) (lf 3309923) (lf 11074183301) (lf 11074183301)) (node (lf 30239724199943) (lf 8855220860888101011472) (lf 30239724199943) (lf 30239724199943)) (node (lf 114912455614661) (lf 8855337980866691924032) (lf 114912455614661) (lf 114912455614661)) (node (lf 1621357445551800420) (lf 1153040260990173192) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 9887652990688889487364) (lf 1080953530431176720) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 8781505959233624260750) (lf 7896071238244798824472) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1712273) (lf 1130538756333289492) (lf 1712273) (lf 1712273)) (node (lf 132507057660081) (lf 891795194289520662) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1543675923) (lf 117658348077123) (lf 1543675923) (lf 1543675923)) (node (lf 1107986125593821334) (lf 13423067208) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 5973401673) (lf 137999849816102) (lf 5973401673) (lf 5973401673)) (node (lf 210014640652382) (lf 130855843250256) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 48929945329673) (lf 1008906383028650038) (lf 48929945329673) (lf 48929945329673)) (node (lf 1441187619047702584) (lf 131956428636256) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 827427) (lf 140754334580840) (lf 827427) (lf 827427)) (node (lf 3277107) (lf 140753326932024) (lf 3277107) (lf 3277107)))) (node (node (node (lf 10134560903) (lf 3375473) (lf 10134560903) (lf 10134560903)) (node (lf 90068884478223274941366282) (lf 7084252369413516525592) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 128107668971721) (lf 1130494775062216712) (lf 128107668971721) (lf 128107668971721)) (node (lf 1941613) (lf 134149814779916) (lf 1941613) (lf 1941613))) (node (node (lf 11611119757) (lf 900803493190197272) (lf 11611119757) (lf 11611119757)) (node (lf 1466419) (lf 1008893188419354652) (lf 1466419) (lf 1466419)) (node (lf 712787) (lf 1130538756467507222) (lf 712787) (lf 712787)) (node (lf 16309182643) (lf 135250937036836) (lf 16309182643) (lf 16309182643))) (node (node (lf 86321931657363) (lf 13422362659) (lf 86321931657363) (lf 86321931657363)) (node (lf 1564861) (lf 864790095105359924) (lf 1564861) (lf 1564861)) (node (lf 14564270233) (lf 138004682637422) (lf 14564270233) (lf 14564270233)) (node (lf 3416479) (lf 135255903092846) (lf 3416479) (lf 3416479))) (node (node (lf 237595) (lf 1080973874818842696) (lf 237595) (lf 237595)) (node (lf 680003) (lf 8265006130714777223212) (lf 680003) (lf 680003)) (node (lf 1990819) (lf 6124994647185017716744) (lf 1990819) (lf 1990819)) (node (lf 3408193) (lf 9076734941847163109446) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1138823) (lf 3293515) (lf 1153055659521900632) (lf 1138823)) (node (lf 999886538786652302) (lf 6420169578360718196752) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 118210990497927) (lf 8855301942174068244526) (lf 118210990497927) (lf 118210990497927)) (node (lf 16443547845) (lf 1153011673687425032) (lf 16443547845) (lf 16443547845))) (node (node (lf 9740205143287027277828) (lf 3359103) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 130304812884133) (lf 109961363914776) (lf 130304812884133) (lf 130304812884133)) (node (lf 15906611341) (lf 972862741059141644) (lf 15906611341) (lf 15906611341)) (node (lf 7449927727) (lf 7674521155976508391444) (lf 7449927727) (lf 7449927727))) (node (node (lf 10671480967) (lf 864780749122306076) (lf 10671480967) (lf 10671480967)) (node (lf 99517816152213) (lf 7379481341585722294300) (lf 99517816152213) (lf 99517816152213)) (node (lf 65426780905495) (lf 14496784472) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577650871) (lf 2097328) (lf 16577650871) (lf 16577650871))) (node (node (lf 118207768879251) (lf 1008900885470511148) (lf 118207768879251) (lf 118207768879251)) (node (lf 4094074909) (lf 100067101294636) (lf 4094074909) (lf 4094074909)) (node (lf 778327) (lf 1130533261996294212) (lf 778327) (lf 778327)) (node (lf 3490067) (lf 891820490170613828) (lf 3490067) (lf 3490067)))) (node (node (node (lf 2483134469) (lf 3318163) (lf 2483134469) (lf 2483134469)) (node (lf 10773348923200854310916) (lf 105562780467216) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 48933703852101) (lf 8855337974269622157364) (lf 48933703852101) (lf 48933703852101)) (node (lf 16577798375) (lf 7969885227341442498568) (lf 16577798375) (lf 16577798375))) (node (node (lf 2885787659) (lf 10939924496) (lf 2885787659) (lf 2885787659)) (node (lf 97318524477583) (lf 8855220865286147522584) (lf 97318524477583) (lf 97318524477583)) (node (lf 130856783577230) (lf 16845537300) (lf 130856783577230) (lf 130856783577230)) (node (lf 132507192107185) (lf 1153040261795479572) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 97316511015049) (lf 107213927727148) (lf 97316511015049) (lf 97316511015049)) (node (lf 65424767508503) (lf 8855301932278463594524) (lf 65424767508503) (lf 65424767508503)) (node (lf 135804116164759) (lf 1130494776941264932) (lf 135804116164759) (lf 135804116164759)) (node (lf 140753999036632) (lf 134153572876356) (lf 140753999036632) (lf 140753999036632))) (node (node (lf 7896026205551489900690) (lf 900827139937992756) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 516151) (lf 105565330604086) (lf 516151) (lf 516151)) (node (lf 141302345474265) (lf 1130533262801600592) (lf 141302345474265) (lf 141302345474265)) (node (lf 3309861) (lf 1062977067220303976) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1105927) (lf 3228009) (lf 1105927) (lf 1105927)) (node (lf 10847144912192639614982) (lf 8264952072126085890064) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 119311039013063) (lf 8855446071655795523656) (lf 119311039013063) (lf 119311039013063)) (node (lf 1621357445551784008) (lf 1153051256106614792) (lf 1621357445551784008) (lf 1621357445551784008))) (node (node (lf 95118293049483) (lf 10939990040) (lf 95118293049483) (lf 95118293049483)) (node (lf 106114751783057) (lf 8265042148516679974936) (lf 106114751783057) (lf 106114751783057)) (node (lf 16175079633) (lf 16845553686) (lf 16175079633) (lf 16175079633)) (node (lf 141303419117745) (lf 1153029266813255702) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 14161191059) (lf 131952335372400) (lf 14161191059) (lf 14161191059)) (node (lf 35737953558553) (lf 810742501530304556) (lf 35737953558553) (lf 35737953558553)) (node (lf 6510288969) (lf 1130522264866586662) (lf 6510288969) (lf 6510288969)) (node (lf 1720439936224313406) (lf 127557845188696) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 10330573011789929414664) (lf 900825483422752832) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 141300197744817) (lf 7895990184446622285868) (lf 141300197744817) (lf 141300197744817)) (node (lf 1925349) (lf 1130538762373087342) (lf 1925349) (lf 1925349)) (node (lf 3424567) (lf 1153030369411907652) (lf 3424567) (lf 3424567)))) (node (node (node (lf 11208351879) (lf 3539313) (lf 11208351879) (lf 11208351879)) (node (lf 11745452171) (lf 8855139800492854706200) (lf 11745452171) (lf 11745452171)) (node (lf 8560262142083443769540) (lf 1130512367248523272) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7584194605) (lf 7969930265536739541004) (lf 7584194605) (lf 7584194605))) (node (node (lf 25839664226311) (lf 963877532842246168) (lf 25839664226311) (lf 25839664226311)) (node (lf 92487031301390908245950482) (lf 105563585773596) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 16309182611) (lf 1441819) (lf 16309182611) (lf 16309182611)) (node (lf 958565) (lf 108862791794726) (lf 958565) (lf 958565))) (node (node (lf 99516339658901) (lf 14362632278) (lf 99516339658901) (lf 99516339658901)) (node (lf 2056381) (lf 1080962877219536948) (lf 2056381) (lf 2056381)) (node (lf 1558297153620230170) (lf 138001863180344) (lf 1558297153620230170) (lf 1558297153620230170)) (node (lf 3547567) (lf 17181884534) (lf 3547567) (lf 3547567))) (node (node (lf 1269907) (lf 1080987063388209187) (lf 1269907) (lf 1269907)) (node (lf 1613893) (lf 8855337969871575646252) (lf 1613893) (lf 1613893)) (node (lf 7852597349) (lf 8559964864919107715080) (lf 7852597349) (lf 7852597349)) (node (lf 3522881) (lf 1153040265150922822) (lf 3522881) (lf 3522881)))))) (node (node (node (node (node (lf 548869) (lf 3293509) (lf 8560262142076933308496) (lf 548869)) (node (lf 1279055281468424212) (lf 83572547584016) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 15369543813) (lf 7084360467899201519662) (lf 15369543813) (lf 15369543813)) (node (lf 7315693605) (lf 9127264264) (lf 7315693605) (lf 7315693605))) (node (node (lf 7305658333200028598407) (lf 3342711) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 59926403915789) (lf 819742003801014296) (lf 59926403915789) (lf 59926403915789)) (node (lf 8560262142083443753096) (lf 1130534357481406472) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15906726061) (lf 9529917454) (lf 15906726061) (lf 15906726061))) (node (node (lf 9731956875) (lf 107212988186652) (lf 9731956875) (lf 9731956875)) (node (lf 16308953267) (lf 6420241642551826022428) (lf 16308953267) (lf 16308953267)) (node (lf 7852302357) (lf 2056248) (lf 7852302357) (lf 7852302357)) (node (lf 2023543) (lf 17181229094) (lf 2023543) (lf 2023543))) (node (node (lf 810733705035423890) (lf 15033983072) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 1466539) (lf 1080963976731164726) (lf 1466539) (lf 1466539)) (node (lf 1827027) (lf 138004547862584) (lf 1827027) (lf 1827027)) (node (lf 3195149) (lf 1153030367264423972) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1335435) (lf 3539285) (lf 1335435) (lf 1335435)) (node (lf 303139) (lf 774706006990356496) (lf 303139) (lf 303139)) (node (lf 1646665) (lf 8855446057362144362542) (lf 1646665) (lf 1646665)) (node (lf 7449944167) (lf 891787497708126216) (lf 7449944167) (lf 7449944167))) (node (node (lf 110510650499205) (lf 3506559) (lf 110510650499205) (lf 110510650499205)) (node (lf 8707709976289488486540) (lf 6641602569237720039448) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 129757137633420) (lf 9529679886) (lf 129757137633420) (lf 129757137633420)) (node (lf 16040943791) (lf 118757188632596) (lf 16040943791) (lf 16040943791))) (node (node (lf 9346855575561) (lf 963856087935901724) (lf 9346855575561) (lf 9346855575561)) (node (lf 1098981675319574676) (lf 7084360458003596869660) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 103367511432038389123694614) (lf 16846258284) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 17249001705) (lf 15838576696) (lf 17249001705) (lf 17249001705))) (node (node (lf 118207768879239) (lf 900815587817930787) (lf 118207768879239) (lf 118207768879239)) (node (lf 12953559221) (lf 100067235512366) (lf 12953559221) (lf 12953559221)) (node (lf 14967038111) (lf 1130517868967493702) (lf 14967038111) (lf 14967038111)) (node (lf 3424537) (lf 1044943977013116998) (lf 3424537) (lf 3424537)))) (node (node (node (lf 9463472261) (lf 3490145) (lf 9463472261) (lf 9463472261)) (node (lf 125906229436549) (lf 6420241635954756255760) (lf 125906229436549) (lf 125906229436549)) (node (lf 57729259970569) (lf 8265006136212335362102) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911015) (lf 7969930263337716285448) (lf 16040911015) (lf 16040911015))) (node (node (lf 1155085) (lf 900809545336029200) (lf 1155085) (lf 1155085)) (node (lf 105015105872015) (lf 8264952076524132401176) (lf 105015105872015) (lf 105015105872015)) (node (lf 62127843385361) (lf 1130511268542185492) (lf 62127843385361) (lf 62127843385361)) (node (lf 141303419363505) (lf 118757322850326) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 114910844559497) (lf 107214598815798) (lf 114910844559497) (lf 114910844559497)) (node (lf 93696104730988573316399126) (lf 8855401011470265925660) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 8191327264458147414166) (lf 1130512369127571492) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 25502318700) (lf 127556637229126) (lf 25502318700) (lf 25502318700))) (node (node (lf 13745439023113) (lf 1008913530995081268) (lf 13745439023113) (lf 13745439023113)) (node (lf 12819292335) (lf 117660629778496) (lf 12819292335) (lf 12819292335)) (node (lf 1153045214564942040) (lf 1130534362850115672) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3326247) (lf 936856480001851448) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1543626759) (lf 3195245) (lf 1543626759) (lf 1543626759)) (node (lf 1035927981531652258) (lf 7379562399781945344016) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 128106595147913) (lf 1130481580922486792) (lf 128106595147913) (lf 128106595147913)) (node (lf 16175145161) (lf 91268860657676) (lf 16175145161) (lf 16175145161))) (node (node (lf 9731940485) (lf 810731500307120152) (lf 9731940485) (lf 9731940485)) (node (lf 132503030833297) (lf 10604478492) (lf 132503030833297) (lf 132503030833297)) (node (lf 14027399313) (lf 1130511268676403222) (lf 14027399313) (lf 14027399313)) (node (lf 9445818463007429755056) (lf 11006312484) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 1677893651) (lf 11678277678) (lf 1677893651) (lf 1677893651)) (node (lf 1405158271937314840) (lf 1008900885134966828) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 123709622509769) (lf 16845766712) (lf 123709622509769) (lf 123709622509769)) (node (lf 141303352131776) (lf 17181638744) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 119307280490633) (lf 1008913531800387648) (lf 119307280490633) (lf 119307280490633)) (node (lf 1153027620231151792) (lf 8264952087519248678956) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1990887) (lf 78074452492296) (lf 1990887) (lf 1990887)) (node (lf 3359035) (lf 1153040265016705092) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 286739) (lf 3227975) (lf 9076843033735778336848) (lf 286739)) (node (lf 846763051944411276) (lf 7084234350616960499728) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12027664485213765386246) (lf 8855247898978539700270) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 15906709733) (lf 118756383326216) (lf 15906709733) (lf 15906709733))) (node (node (lf 13745036271621) (lf 3375485) (lf 13745036271621) (lf 13745036271621)) (node (lf 97318390292645) (lf 1008893188150919192) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027366541) (lf 1130484879725854732) (lf 14027366541) (lf 14027366541)) (node (lf 15906676909) (lf 118756785979406) (lf 15906676909) (lf 15906676909))) (node (node (lf 96217938927759) (lf 783712101566103580) (lf 96217938927759) (lf 96217938927759)) (node (lf 64325255864371) (lf 7379472334386467536924) (lf 64325255864371) (lf 64325255864371)) (node (lf 1531287650483863572) (lf 13288128539) (lf 1531287650483863572) (lf 1531287650483863572)) (node (lf 7986798647) (lf 13960085584) (lf 7986798647) (lf 7986798647))) (node (node (lf 1237015) (lf 16107724912) (lf 1237015) (lf 1237015)) (node (lf 2056347) (lf 1080969474289303616) (lf 2056347) (lf 2056347)) (node (lf 1126021967398977690) (lf 17181925432) (lf 1126021967398977690) (lf 1126021967398977690)) (node (lf 3211535) (lf 140749300875302) (lf 3211535) (lf 3211535)))) (node (node (node (lf 7158066364012550996100) (lf 3490135) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1351843) (lf 864777999537930256) (lf 1351843) (lf 1351843)) (node (lf 40136939708425) (lf 8855256909476329340980) (lf 40136939708425) (lf 40136939708425)) (node (lf 7986864231) (lf 7305793433487435923464) (lf 7986864231) (lf 7986864231))) (node (node (lf 7379382255801213173892) (lf 684626312694005776) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 25841409253391) (lf 8855211858086892765208) (lf 25841409253391) (lf 25841409253391)) (node (lf 14966988943) (lf 137998239203342) (lf 14966988943) (lf 14966988943)) (node (lf 62129856946281) (lf 936830091722686484) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1224988445433233416) (lf 1008913529384468508) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1499191) (lf 8855247889082935050268) (lf 1499191) (lf 1499191)) (node (lf 122610110881991) (lf 16846323828) (lf 122610110881991) (lf 122610110881991)) (node (lf 17248985305) (lf 2097208) (lf 17248985305) (lf 17248985305))) (node (node (lf 118209782145171) (lf 819754092724666420) (lf 118209782145171) (lf 118209782145171)) (node (lf 12685058205) (lf 123156980039726) (lf 12685058205) (lf 12685058205)) (node (lf 193520556818520) (lf 1130533262130511942) (lf 193520556818520) (lf 193520556818520)) (node (lf 3473693) (lf 1062963873080770640) (lf 3473693) (lf 3473693)))) (node (node (node (lf 10000375941) (lf 3195235) (lf 10000375941) (lf 10000375941)) (node (lf 1026919682161262724) (lf 6641611572038928285712) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 57730333745161) (lf 8855337975369133785142) (lf 57730333745161) (lf 57730333745161)) (node (lf 9076870068535266164902) (lf 1153035862943596552) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 24740152582149) (lf 963877532305375248) (lf 24740152582149) (lf 24740152582149)) (node (lf 8781442908838841073806) (lf 8264961083723387158552) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1712329) (lf 1130531059751780372) (lf 1712329) (lf 1712329)) (node (lf 132507057856689) (lf 7305658333195195957270) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 936845489248256140) (lf 109961766568003) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 855784546461073558) (lf 12080889908) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 9076798001593970114710) (lf 1130537657895387172) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 208914994790460) (lf 118761215164496) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 48929945346057) (lf 864791188510081078) (lf 48929945346057) (lf 48929945346057)) (node (lf 1581121) (lf 131954818023496) (lf 1581121) (lf 1581121)) (node (lf 843877) (lf 1130533264412213352) (lf 843877) (lf 843877)) (node (lf 3457325) (lf 1044949469739221048) (lf 3457325) (lf 3457325)))) (node (node (node (lf 4764917767) (lf 3211631) (lf 4764917767) (lf 4764917767)) (node (lf 1400875) (lf 6346382606463792283672) (lf 1400875) (lf 1400875)) (node (lf 128107668906181) (lf 10402988040) (lf 128107668906181) (lf 128107668906181)) (node (lf 7449960523) (lf 118756651761676) (lf 7449960523) (lf 7449960523))) (node (node (lf 95118293049477) (lf 864774695835664408) (lf 95118293049477) (lf 95118293049477)) (node (lf 8855301943827497320592) (lf 864778000343236636) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 132506252353737) (lf 1130531059885998102) (lf 132506252353737) (lf 132506252353737)) (node (lf 7986896947) (lf 129753378816036) (lf 7986896947) (lf 7986896947))) (node (node (lf 1946361877) (lf 12215148598) (lf 1946361877) (lf 1946361877)) (node (lf 516147) (lf 963865988372807726) (lf 516147) (lf 516147)) (node (lf 14564384921) (lf 138003206242392) (lf 14564384921) (lf 14564384921)) (node (lf 3285391) (lf 134156257230956) (lf 3285391) (lf 3285391))) (node (node (lf 972861642219094152) (lf 1008916280780783688) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 565315) (lf 8855256905078282829868) (lf 565315) (lf 565315)) (node (lf 1925315) (lf 7674512142180183867400) (lf 1925315) (lf 1925315)) (node (lf 3522875) (lf 7969930297422576746566) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1204357) (lf 3424585) (lf 8707908156658962727000) (lf 1204357)) (node (lf 8117414155484147122316) (lf 8855121781696298680336) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 14430052551) (lf 7379562416274619760686) (lf 14430052551) (lf 14430052551)) (node (lf 16443613413) (lf 134149546344456) (lf 16443613413) (lf 16443613413))) (node (node (lf 9740205138888510980100) (lf 3473789) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 103915728511117) (lf 98966247473176) (lf 103915728511117) (lf 103915728511117)) (node (lf 15906611397) (lf 137998104985612) (lf 15906611397) (lf 15906611397)) (node (lf 7584211047) (lf 17181032462) (lf 7584211047) (lf 7584211047))) (node (node (lf 10671480971) (lf 878300893853155356) (lf 10671480971) (lf 10671480971)) (node (lf 64325255864341) (lf 6641611578635998052380) (lf 64325255864341) (lf 64325255864341)) (node (lf 48934106488855) (lf 13959913552) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577880247) (lf 15973351534) (lf 16577880247) (lf 16577880247))) (node (node (lf 10256777044238822162438) (lf 878307491996762156) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 4362575901) (lf 1080981568917209174) (lf 4362575901) (lf 4362575901)) (node (lf 1826911) (lf 972885277557686299) (lf 1826911) (lf 1826911)) (node (lf 3457297) (lf 1153040263003439142) (lf 3457297) (lf 3457297)))) (node (node (node (lf 2483101701) (lf 3440987) (lf 2483101701) (lf 2483101701)) (node (lf 1351717) (lf 95667175669776) (lf 1351717) (lf 1351717)) (node (lf 57730333745223) (lf 8855301945472603127860) (lf 57730333745223) (lf 57730333745223)) (node (lf 7986798631) (lf 8707745983091911983112) (lf 7986798631) (lf 7986798631))) (node (node (lf 900803498022609028) (lf 89620802043920) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 11142328850567594852366) (lf 7379481339386699038744) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 130856783577286) (lf 1130533258372415502) (lf 130856783577286) (lf 130856783577286)) (node (lf 1657386792662171728) (lf 8560181044298291658772) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 79724190736521) (lf 1335454) (lf 79724190736521) (lf 79724190736521)) (node (lf 34638441930791) (lf 7379562406379015110684) (lf 34638441930791) (lf 34638441930791)) (node (lf 135804250415255) (lf 2097179) (lf 135804250415255) (lf 135804250415255)) (node (lf 140753999134952) (lf 127556503011396) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 118209782145159) (lf 864790088998453300) (lf 118209782145159) (lf 118209782145159)) (node (lf 4362592303) (lf 117659824472116) (lf 4362592303) (lf 4362592303)) (node (lf 141302345490649) (lf 140750776483867) (lf 141302345490649) (lf 141302345490649)) (node (lf 3195173) (lf 1062968271127281752) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13221666949) (lf 3342691) (lf 13221666949) (lf 13221666949)) (node (lf 56628540203047) (lf 6715425569931664982032) (lf 56628540203047) (lf 56628540203047)) (node (lf 119310502125765) (lf 8265105220901695832128) (lf 119310502125765) (lf 119310502125765)) (node (lf 13282160193960349040712) (lf 8707908112678497615880) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 86321394720907) (lf 734172511369134104) (lf 86321394720907) (lf 86321394720907)) (node (lf 106114751783085) (lf 8265006119719660945432) (lf 106114751783085) (lf 106114751783085)) (node (lf 15101206729) (lf 140754333892628) (lf 15101206729) (lf 15101206729)) (node (lf 141303419314385) (lf 936831191234314262) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 3422724115) (lf 123155906297891) (lf 3422724115) (lf 3422724115)) (node (lf 1107989974220062870) (lf 14362591318) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 5973401625) (lf 1130511269750145062) (lf 5973401625) (lf 5973401625)) (node (lf 210014640652350) (lf 134154378182736) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 48932092846101) (lf 1008906378532118582) (lf 48932092846101) (lf 48932092846101)) (node (lf 175926223028284) (lf 6641611587432091074604) (lf 175926223028284) (lf 175926223028284)) (node (lf 843843) (lf 1130537662727225452) (lf 843843) (lf 843843)) (node (lf 3326259) (lf 7674737355146901635140) (lf 3326259) (lf 3326259)))) (node (node (node (lf 11208302727) (lf 3408241) (lf 11208302727) (lf 11208302727)) (node (lf 11745468587) (lf 7379400274593406222360) (lf 11745468587) (lf 11745468587)) (node (lf 119311039013001) (lf 138000521560072) (lf 119311039013001) (lf 119311039013001)) (node (lf 7584194667) (lf 135249326424076) (lf 7584194667) (lf 7584194667))) (node (node (lf 6346382602072256233604) (lf 900827138058944536) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3691421747) (lf 1080950782457413660) (lf 3691421747) (lf 3691421747)) (node (lf 679955) (lf 16845668388) (lf 679955) (lf 679955)) (node (lf 9224480056519836713138) (lf 17181212708) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 99516071190675) (lf 13423108168) (lf 99516071190675) (lf 99516071190675)) (node (lf 1548467) (lf 900818892124389428) (lf 1548467) (lf 1548467)) (node (lf 1008925627905540248) (lf 138005085290612) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3449251) (lf 17181818990) (lf 3449251) (lf 3449251))) (node (node (lf 221203) (lf 1008923970718318659) (lf 221203) (lf 221203)) (node (lf 1614019) (lf 8855301941074556616748) (lf 1614019) (lf 1614019)) (node (lf 8929278100447367282850) (lf 7231799291609604079624) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3440961) (lf 1153035867104346182) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1204359) (lf 3244369) (lf 1153055660864077932) (lf 1204359)) (node (lf 999903581552459926) (lf 6641530507245635469328) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 15503909063) (lf 7896107279136445759534) (lf 15503909063) (lf 15503909063)) (node (lf 16443547813) (lf 7305658325498614562824) (lf 16443547813) (lf 16443547813))) (node (node (lf 84122371432583) (lf 3383707) (lf 84122371432583) (lf 84122371432583)) (node (lf 130303739076749) (lf 117657945423896) (lf 130303739076749) (lf 130303739076749)) (node (lf 129757137731780) (lf 1130522263121756172) (lf 129757137731780) (lf 129757137731780)) (node (lf 13503521126143666995246) (lf 90169885884436) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 11745222791) (lf 864776894858919964) (lf 11745222791) (lf 11745222791)) (node (lf 103915996881045) (lf 7895990175650529263644) (lf 103915996881045) (lf 103915996881045)) (node (lf 103367511432038939215151174) (lf 16846094424) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1112522164304265398) (lf 13288128568) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 87421443301511) (lf 1008913530458210348) (lf 87421443301511) (lf 87421443301511)) (node (lf 499765) (lf 109962706092076) (lf 499765) (lf 499765)) (node (lf 15101321431) (lf 1130534361507938372) (lf 15101321431) (lf 15101321431)) (node (lf 3162391) (lf 972885283463430212) (lf 3162391) (lf 3162391)))) (node (node (node (lf 4630618117) (lf 3375457) (lf 4630618117) (lf 4630618117)) (node (lf 10773348927598900822020) (lf 109960827043856) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 57729796874309) (lf 8265105214304626065460) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638257863) (lf 8560181037701221892104) (lf 15638257863) (lf 15638257863))) (node (node (lf 9597722763) (lf 13087408144) (lf 9597722763) (lf 9597722763)) (node (lf 131403519221927) (lf 6715425574329711493144) (lf 131403519221927) (lf 131403519221927)) (node (lf 130856783495310) (lf 1130493676355878932) (lf 130856783495310) (lf 130856783495310)) (node (lf 141303419363561) (lf 11812388886) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 114908697059465) (lf 95668451655726) (lf 114908697059465) (lf 114908697059465)) (node (lf 30239992635415) (lf 7896107269240841109532) (lf 30239992635415) (lf 30239992635415)) (node (lf 135804653068487) (lf 138000521789476) (lf 135804653068487) (lf 135804653068487)) (node (lf 140753864818904) (lf 135253084520516) (lf 140753864818904) (lf 140753864818904))) (node (node (lf 7896026202252887867526) (lf 963869287243235380) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 516143) (lf 109963377180726) (lf 516143) (lf 516143)) (node (lf 141302345474257) (lf 1130537660848177232) (lf 141302345474257) (lf 141302345474257)) (node (lf 3162407) (lf 1071984266475061352) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1006706695) (lf 3260777) (lf 1006706695) (lf 1006706695)) (node (lf 88859811120685952352403462) (lf 8855247882485865283600) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 128107132035271) (lf 137997836312584) (lf 128107132035271) (lf 128107132035271)) (node (lf 16175145191) (lf 1153055654153191432) (lf 16175145191) (lf 16175145191))) (node (node (lf 10537246859) (lf 774708756306296856) (lf 10537246859) (lf 10537246859)) (node (lf 132504104607919) (lf 8855337958876459368472) (lf 132504104607919) (lf 132504104607919)) (node (lf 15101206673) (lf 1130493676490096662) (lf 15101206673) (lf 15101206673)) (node (lf 9445818464107210014928) (lf 8560226081394077073430) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 12013723795) (lf 131951999451203) (lf 12013723795) (lf 12013723795)) (node (lf 35737953542169) (lf 819749700785061932) (lf 35737953542169) (lf 35737953542169)) (node (lf 6510288921) (lf 1130531060959739942) (lf 6510288921) (lf 6510288921)) (node (lf 17248952545) (lf 129756868477016) (lf 17248952545) (lf 17248952545))) (node (node (lf 10330573028832560971784) (lf 900827140743299136) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 141300197728433) (lf 8264925065921484406828) (lf 141300197728433) (lf 141300197728433)) (node (lf 1990885) (lf 140754334629998) (lf 1990885) (lf 1990885)) (node (lf 3178809) (lf 7969930296323065118788) (lf 3178809) (lf 3178809)))) (node (node (node (lf 13355835527) (lf 3162487) (lf 13355835527) (lf 13355835527)) (node (lf 15772016811) (lf 10604445720) (lf 15772016811) (lf 15772016811)) (node (lf 7969930299079227113608) (lf 1130517864806744072) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7315693613) (lf 82472901722126) (lf 7315693613) (lf 7315693613))) (node (node (lf 1215980696489771014) (lf 1008889885857701912) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 12282405043) (lf 109961632350236) (lf 12282405043) (lf 12282405043)) (node (lf 1089988771729391762) (lf 1441947) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 958517) (lf 114360350015526) (lf 958517) (lf 958517))) (node (node (lf 99516071190661) (lf 14362894422) (lf 99516071190661) (lf 99516071190661)) (node (lf 1564851) (lf 864791194616987702) (lf 1564851) (lf 1564851)) (node (lf 1827037) (lf 138001997414456) (lf 1827037) (lf 1827037)) (node (lf 3178761) (lf 972874287541846052) (lf 3178761) (lf 3178761))) (node (node (lf 1269899) (lf 1080987066810892384) (lf 1269899) (lf 1269899)) (node (lf 11953940559313576148996) (lf 8265105209906579554348) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7047258181) (lf 1153003977105915912) (lf 7047258181) (lf 7047258181)) (node (lf 3547567) (lf 8707908146763358076998) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 286727) (lf 3342661) (lf 8707836094666878156880) (lf 286727)) (node (lf 1279055281468424204) (lf 6420151563962208682000) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 1026930679425286276) (lf 7379508373079091216430) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7852564549) (lf 107761266884616) (lf 7852564549) (lf 7852564549))) (node (node (lf 1122313) (lf 3449251) (lf 1122313) (lf 1122313)) (node (lf 11068316684945203691532) (lf 864778000074801176) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1486246156182241290) (lf 1130537656016338952) (lf 1486246156182241290) (lf 1486246156182241290)) (node (lf 16175177957) (lf 107761669537806) (lf 16175177957) (lf 16175177957))) (node (node (lf 87420906365063) (lf 10940022812) (lf 87420906365063) (lf 87420906365063)) (node (lf 8929043885775664726162) (lf 6641602571436743295004) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1531287650886631492) (lf 13153894427) (lf 1531287650886631492) (lf 1531287650886631492)) (node (lf 7986896983) (lf 1441848) (lf 7986896983) (lf 7986896983))) (node (node (lf 810731505810817156) (lf 16107044899) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1466523) (lf 900825489194156096) (lf 1466523) (lf 1466523)) (node (lf 2056415) (lf 138004682096696) (lf 2056415) (lf 2056415)) (node (lf 3244301) (lf 1153040262869221412) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1597579) (lf 3359063) (lf 1597579) (lf 1597579)) (node (lf 319523) (lf 783713206245113872) (lf 319523) (lf 319523)) (node (lf 44535120453701) (lf 7084369478396991160372) (lf 44535120453701) (lf 44535120453701)) (node (lf 7986815079) (lf 936823494652919816) (lf 7986815079) (lf 7986815079))) (node (node (lf 110511187370117) (lf 3539327) (lf 110511187370117) (lf 110511187370117)) (node (lf 8707709974640019669132) (lf 6715389545532692463640) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14966988999) (lf 10403037198) (lf 14966988999) (lf 14966988999)) (node (lf 16040911023) (lf 134150351650836) (lf 16040911023) (lf 16040911023))) (node (node (lf 44531361898509) (lf 963856087936163868) (lf 44531361898509) (lf 44531361898509)) (node (lf 1098977826827436180) (lf 7379508363183486566428) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 119311441748167) (lf 15973179502) (lf 119311441748167) (lf 119311441748167)) (node (lf 17249001689) (lf 15972810808) (lf 17249001689) (lf 17249001689))) (node (node (lf 118209782161559) (lf 900827139535339566) (lf 118209782161559) (lf 118209782161559)) (node (lf 12953559213) (lf 105564793733166) (lf 12953559213) (lf 12953559213)) (node (lf 1826975) (lf 972886377069330459) (lf 1826975) (lf 1826975)) (node (lf 3375389) (lf 140750777352262) (lf 3375389) (lf 3375389)))) (node (node (node (lf 10000343173) (lf 3514795) (lf 10000343173) (lf 10000343173)) (node (lf 810742502000967812) (lf 7084324422609508073488) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 57730333810761) (lf 8855301946572114755638) (lf 57730333810761) (lf 57730333810761)) (node (lf 16577781959) (lf 8560226073697495678984) (lf 16577781959) (lf 16577781959))) (node (node (lf 24740152582155) (lf 900827137522073616) (lf 24740152582155) (lf 24740152582155)) (node (lf 131403384938639) (lf 8855247886883911794712) (lf 131403384938639) (lf 131403384938639)) (node (lf 62128917192721) (lf 1130512368053829652) (lf 62128917192721) (lf 62128917192721)) (node (lf 132507191877809) (lf 127553416003606) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 792713258540826760) (lf 105564056305728) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 100617327796375) (lf 8855446047466539712540) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076798002144061571222) (lf 1130522264732368932) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 208914994790460) (lf 129755660517446) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 31337759301653) (lf 1080962877555081268) (lf 31337759301653) (lf 31337759301653)) (node (lf 12819292319) (lf 123158187999296) (lf 12819292319) (lf 12819292319)) (node (lf 1153045214564942032) (lf 1130537661385048152) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3326251) (lf 1044942872669356088) (lf 3326251) (lf 3326251)))) (node (node (node (lf 2617368583) (lf 3244397) (lf 2617368583) (lf 2617368583)) (node (lf 1035923583015338118) (lf 8855301925681393827856) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 119311039013061) (lf 1130484879457419272) (lf 119311039013061) (lf 119311039013061)) (node (lf 1080992019110461640) (lf 11812306956) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 95118293082253) (lf 819744752580083736) (lf 95118293082253) (lf 95118293082253)) (node (lf 132504104607889) (lf 774706007795662876) (lf 132504104607889) (lf 132504104607889)) (node (lf 16175079633) (lf 1130512368188047382) (lf 16175079633) (lf 16175079633)) (node (lf 1990771) (lf 108862657576996) (lf 1990771) (lf 1990771))) (node (node (lf 1946329107) (lf 12080930868) (lf 1946329107) (lf 1946329107)) (node (lf 516157) (lf 1080958479173025836) (lf 516157) (lf 516157)) (node (lf 15101272279) (lf 138001864065092) (lf 15101272279) (lf 15101272279)) (node (lf 3187075) (lf 130857453863016) (lf 3187075) (lf 3187075))) (node (node (lf 84122707067016) (lf 1080969474624847936) (lf 84122707067016) (lf 84122707067016)) (node (lf 140750441922736) (lf 8855247897879028072492) (lf 140750441922736) (lf 140750441922736)) (node (lf 1892547) (lf 81372987424776) (lf 1892547) (lf 1892547)) (node (lf 3391803) (lf 1153049061109858372) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260743) (lf 1153049061915164752) (lf 77978150488493595035746308)) (node (lf 990878240020267148) (lf 7379382255796850196496) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12027736542807803314182) (lf 7084369475098456277038) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16443580645) (lf 127552476479496) (lf 16443580645) (lf 16443580645))) (node (node (lf 40133852274697) (lf 3391869) (lf 40133852274697) (lf 40133852274697)) (node (lf 97318390292621) (lf 1080950782188978200) (lf 97318390292621) (lf 97318390292621)) (node (lf 15906611409) (lf 10403020812) (lf 15906611409) (lf 15906611409)) (node (lf 1080994218402152620) (lf 127552879132686) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 10671497359) (lf 878297595318222876) (lf 10671497359) (lf 10671497359)) (node (lf 64324987412517) (lf 7895981168451274506268) (lf 64324987412517) (lf 64324987412517)) (node (lf 1761367) (lf 13288824902) (lf 1761367) (lf 1761367)) (node (lf 7986667575) (lf 14496956504) (lf 7986667575) (lf 7986667575))) (node (node (lf 30238247673875) (lf 810742501865848876) (lf 30238247673875) (lf 30238247673875)) (node (lf 9224227824150015983770) (lf 1008916278297755720) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1843421) (lf 891820483057057819) (lf 1843421) (lf 1843421)) (node (lf 3244303) (lf 140748628885542) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1089541) (lf 3277145) (lf 1089541) (lf 1089541)) (node (lf 1368227) (lf 900806796556959760) (lf 1368227) (lf 1368227)) (node (lf 48933703852103) (lf 7379562419573154644020) (lf 48933703852103) (lf 48933703852103)) (node (lf 7449927751) (lf 7674728314962298044424) (lf 7449927751) (lf 7449927751))) (node (node (lf 900799099506311300) (lf 734172510832263184) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 61026049777679) (lf 6641611576436974796824) (lf 61026049777679) (lf 61026049777679)) (node (lf 16040730767) (lf 1130511268139532302) (lf 16040730767) (lf 16040730767)) (node (lf 62129856946257) (lf 7305793440084505690132) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1225023080250851340) (lf 1080949679992365084) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 31339772796967) (lf 7084369465202851627036) (lf 31339772796967) (lf 31339772796967)) (node (lf 122610110881943) (lf 16509747227) (lf 122610110881943) (lf 122610110881943)) (node (lf 16443580633) (lf 108864805060676) (lf 16443580633) (lf 16443580633))) (node (node (lf 100615985488007) (lf 878301994975412276) (lf 100615985488007) (lf 100615985488007)) (node (lf 12684992669) (lf 100067638165556) (lf 12684992669) (lf 12684992669)) (node (lf 193520556818512) (lf 1130534361642156102) (lf 193520556818512) (lf 193520556818512)) (node (lf 3490077) (lf 1071971072335528016) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11074117765) (lf 3228003) (lf 11074117765) (lf 11074117765)) (node (lf 8412526040113556504708) (lf 6715398548333900709904) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 99135164195684672269221896) (lf 7896107289032050409536) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1908841) (lf 8560262102494514708488) (lf 1908841) (lf 1908841))) (node (node (lf 24740957921293) (lf 1008885487811190800) (lf 24740957921293) (lf 24740957921293)) (node (lf 8781505959783715651726) (lf 8855256894083166552088) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1843409) (lf 1130533258775068692) (lf 1843409) (lf 1843409)) (node (lf 141303419347153) (lf 972874286602321942) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 936845489248256136) (lf 109964250300488) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 1107989974220161190) (lf 12215107638) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1777753) (lf 1130538757407031332) (lf 1777753) (lf 1777753)) (node (lf 7986864223) (lf 127557308317776) (lf 7986864223) (lf 7986864223))) (node (node (lf 48932092846103) (lf 900819985864613942) (lf 48932092846103) (lf 48932092846103)) (node (lf 1441187619047702584) (lf 123159664394326) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 942181) (lf 1130534363923857512) (lf 942181) (lf 942181)) (node (lf 3359023) (lf 140751447654456) (lf 3359023) (lf 3359023)))) (node (node (node (lf 4765048839) (lf 3285391) (lf 4765048839) (lf 4765048839)) (node (lf 3154485291) (lf 6420169582758764707864) (lf 3154485291) (lf 3154485291)) (node (lf 119310502109321) (lf 16845438984) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040960235) (lf 127552744914956) (lf 16040960235) (lf 16040960235))) (node (node (lf 10537246853) (lf 878307490654584856) (lf 10537246853) (lf 10537246853)) (node (lf 1080969475564880016) (lf 900806797362266140) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 132505178546321) (lf 1130533258909286422) (lf 132505178546321) (lf 132505178546321)) (node (lf 16577896691) (lf 130852890460196) (lf 16577896691) (lf 16577896691))) (node (node (lf 3556974613) (lf 12886237248) (lf 3556974613) (lf 3556974613)) (node (lf 516123) (lf 1008901984646594606) (lf 516123) (lf 516123)) (node (lf 15101272265) (lf 138004279984232) (lf 15101272265) (lf 15101272265)) (node (lf 3293443) (lf 135255768875116) (lf 3293443) (lf 3293443))) (node (node (lf 118757524684936) (lf 1080973869248479267) (lf 118757524684936) (lf 118757524684936)) (node (lf 581699) (lf 7379562415175108132908) (lf 581699) (lf 581699)) (node (lf 1925283) (lf 8559955857719852957704) (lf 1925283) (lf 1925283)) (node (lf 3350935) (lf 8560226107782356140102) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1335429) (lf 3457353) (lf 1153049062452035672) (lf 1335429)) (node (lf 105014031999119) (lf 711654512695410704) (lf 105014031999119) (lf 105014031999119)) (node (lf 15503794375) (lf 7896071250339426730030) (lf 15503794375) (lf 15503794375)) (node (lf 15906676933) (lf 135249057988616) (lf 15906676933) (lf 15906676933))) (node (node (lf 9740205143286557491204) (lf 3506557) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 130304812916909) (lf 100065759117336) (lf 130304812916909) (lf 130304812916909)) (node (lf 14832672909) (lf 1130511268005314572) (lf 14832672909) (lf 14832672909)) (node (lf 7584210991) (lf 140749300678670) (lf 7584210991) (lf 7584210991))) (node (node (lf 11745222795) (lf 819740898585133084) (lf 11745222795) (lf 11745222795)) (node (lf 64324987297813) (lf 6715398554930970476572) (lf 64324987297813) (lf 64324987297813)) (node (lf 65426915254295) (lf 16846028880) (lf 65426915254295) (lf 65426915254295)) (node (lf 16577781975) (lf 16376004724) (lf 16577781975) (lf 16577781975))) (node (node (lf 87421443301523) (lf 900827139401121836) (lf 87421443301523) (lf 87421443301523)) (node (lf 532541) (lf 1080987066475348064) (lf 532541) (lf 532541)) (node (lf 6510338135) (lf 1130522266879852612) (lf 6510338135) (lf 6510338135)) (node (lf 3522833) (lf 118759067680824) (lf 3522833) (lf 3522833)))) (node (node (node (lf 4630585349) (lf 3490139) (lf 4630585349) (lf 4630585349)) (node (lf 10773132750418740527108) (lf 98965710602256) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 48933166964745) (lf 7896107282434980642868) (lf 48933166964745) (lf 48933166964745)) (node (lf 6912794663) (lf 1153029265873731592) (lf 6912794663) (lf 6912794663))) (node (node (lf 1138699) (lf 86871082819600) (lf 1138699) (lf 1138699)) (node (lf 11142328850567594819598) (lf 7895990173451506008088) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 122059750949006) (lf 140754333843470) (lf 122059750949006) (lf 122059750949006)) (node (lf 1657386792662138960) (lf 7969930269934786052116) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 97316511015053) (lf 1597598) (lf 97316511015053) (lf 97316511015053)) (node (lf 31339772698647) (lf 7896071240443822080028) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804116164807) (lf 2097307) (lf 135804116164807) (lf 135804116164807)) (node (lf 140753999134936) (lf 129755526299716) (lf 140753999134936) (lf 140753999134936))) (node (node (lf 6715326495144419672198) (lf 900818892459933748) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 532543) (lf 123157382692916) (lf 532543) (lf 532543)) (node (lf 141302345490641) (lf 1130522267685158992) (lf 141302345490641) (lf 141302345490641)) (node (lf 3227941) (lf 1098997068146311256) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13221798021) (lf 3178857) (lf 13221798021) (lf 13221798021)) (node (lf 10846928735012479320070) (lf 7084360451406527102992) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 128106595147973) (lf 8855401031261475225664) (lf 128106595147973) (lf 128106595147973)) (node (lf 1621353597059760200) (lf 9076842994153359736840) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 95117487743115) (lf 702645109250031640) (lf 95117487743115) (lf 95117487743115)) (node (lf 97318524526737) (lf 8855301930079440338968) (lf 97318524526737) (lf 97318524526737)) (node (lf 16174948553) (lf 10066550806) (lf 16174948553) (lf 16174948553)) (node (lf 141303419314353) (lf 7674728322658879438870) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 82814444134824463330082835) (lf 123155906297923) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 35737953558581) (lf 15033679968) (lf 35737953558581) (lf 35737953558581)) (node (lf 53332287348809) (lf 1130512369261789222) (lf 53332287348809) (lf 53332287348809)) (node (lf 210014640521278) (lf 135253889826896) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 48932092846089) (lf 1008913531129298998) (lf 48932092846089) (lf 48932092846089)) (node (lf 175926223028280) (lf 6715398563727063498796) (lf 175926223028280) (lf 175926223028280)) (node (lf 106994141370981130044981282) (lf 140754334613612) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3424565) (lf 7969885260326791331908) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13355786375) (lf 3457393) (lf 13355786375) (lf 13355786375)) (node (lf 11611234443) (lf 7895909108658213191704) (lf 11611234443) (lf 11611234443)) (node (lf 128107132035209) (lf 137997836550152) (lf 128107132035209) (lf 128107132035209)) (node (lf 7315742765) (lf 17181016076) (lf 7315742765) (lf 7315742765))) (node (node (lf 1171471) (lf 963859940656201752) (lf 1171471) (lf 1171471)) (node (lf 3691405331) (lf 95667980976156) (lf 3691405331) (lf 3691405331)) (node (lf 16309215443) (lf 11141341222) (lf 16309215443) (lf 16309215443)) (node (lf 2007157) (lf 11812519974) (lf 2007157) (lf 2007157))) (node (node (lf 99516339626131) (lf 13422362691) (lf 99516339626131) (lf 99516339626131)) (node (lf 1548459) (lf 963869286907691060) (lf 1548459) (lf 1548459)) (node (lf 778323) (lf 138005219508342) (lf 778323) (lf 778323)) (node (lf 3482023) (lf 135256305746036) (lf 3482023) (lf 3482023))) (node (node (lf 1286299) (lf 1008923977362178134) (lf 1286299) (lf 1286299)) (node (lf 1630403) (lf 7896107278036934131756) (lf 1630403) (lf 1630403)) (node (lf 1876069) (lf 7305586267904576503816) (lf 1876069) (lf 1876069)) (node (lf 3473729) (lf 8560262136579375169606) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1335431) (lf 3375445) (lf 1335431) (lf 1335431)) (node (lf 999903581552459918) (lf 7084252365015470014480) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 14430036103) (lf 8265042160611307880494) (lf 14430036103) (lf 14430036103)) (node (lf 15369543845) (lf 972874285662797832) (lf 15369543845) (lf 15369543845))) (node (node (lf 110510650499207) (lf 3408255) (lf 110510650499207) (lf 110510650499207)) (node (lf 6936768500368374268044) (lf 123155503644696) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 120960239304844) (lf 1130537656284774412) (lf 120960239304844) (lf 120960239304844)) (node (lf 16175194347) (lf 9932570644) (lf 16175194347) (lf 16175194347))) (node (node (lf 11745353871) (lf 878307490923020316) (lf 11745353871) (lf 11745353871)) (node (lf 134702322458773) (lf 8264925057125391384604) (lf 134702322458773) (lf 134702322458773)) (node (lf 103366625961301253300994070) (lf 15570108443) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 17249001717) (lf 13959299128) (lf 17249001717) (lf 17249001717))) (node (node (lf 100615985504407) (lf 819750800632234030) (lf 100615985504407) (lf 100615985504407)) (node (lf 4094009373) (lf 117659287601196) (lf 4094009373) (lf 4094009373)) (node (lf 1843423) (lf 1130537660042870852) (lf 1843423) (lf 1843423)) (node (lf 3211543) (lf 1044942877501489220) (lf 3211543) (lf 3211543)))) (node (node (node (lf 2483200005) (lf 3408225) (lf 2483200005) (lf 2483200005)) (node (lf 88255274414894044026257412) (lf 117657408552976) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 44535120437257) (lf 8855401024664405458996) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638257831) (lf 8707754990291166740488) (lf 15638257831) (lf 15638257831))) (node (node (lf 11476770955) (lf 878296495001272336) (lf 11476770955) (lf 11476770955)) (node (lf 105015240155279) (lf 7084360455804573614104) (lf 105015240155279) (lf 105015240155279)) (node (lf 1712209) (lf 1130494775867523092) (lf 1712209) (lf 1712209)) (node (lf 132507192074449) (lf 10066788374) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 114910844559503) (lf 107214061944878) (lf 114910844559503) (lf 114910844559503)) (node (lf 65424633258023) (lf 8265042150715703230492) (lf 65424633258023) (lf 65424633258023)) (node (lf 135804653068439) (lf 137999715598372) (lf 135804653068439) (lf 135804653068439)) (node (lf 2056435) (lf 17181474884) (lf 2056435) (lf 2056435))) (node (node (lf 7896026205551489900678) (lf 963869282075697204) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12953575607) (lf 123157516910646) (lf 12953575607) (lf 12953575607)) (node (lf 141302345441489) (lf 1130538760359821392) (lf 141302345441489) (lf 141302345441489)) (node (lf 3211559) (lf 1071986465498316908) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1543577607) (lf 3309929) (lf 1543577607) (lf 1543577607)) (node (lf 100617059360903) (lf 7084369458605781860368) (lf 100617059360903) (lf 100617059360903)) (node (lf 114912455614601) (lf 138004279394331) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638257865) (lf 78074720927756) (lf 15638257865) (lf 15638257865))) (node (node (lf 11610988683) (lf 774702703288090648) (lf 11610988683) (lf 11610988683)) (node (lf 132503030849681) (lf 8265105198911463276568) (lf 132503030849681) (lf 132503030849681)) (node (lf 16174948497) (lf 1130494776001740822) (lf 16174948497) (lf 16174948497)) (node (lf 8892402629997261095088) (lf 1153035863883120662) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 14161207443) (lf 131954482856048) (lf 14161207443) (lf 14161207443)) (node (lf 1405158271937331252) (lf 864785697058848812) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 5973286937) (lf 1130537658029604902) (lf 5973286937) (lf 5973286937)) (node (lf 17248952513) (lf 130856380121176) (lf 17248952513) (lf 17248952513))) (node (node (lf 84122774184073) (lf 963875879145463872) (lf 84122774184073) (lf 84122774184073)) (node (lf 106115624304816) (lf 8855220876281263800364) (lf 106115624304816) (lf 106115624304816)) (node (lf 1876163) (lf 1130538762775740532) (lf 1876163) (lf 1876163)) (node (lf 3211577) (lf 8560226106682844512324) (lf 3211577) (lf 3211577)))) (node (node (node (lf 11208417415) (lf 3211639) (lf 11208417415) (lf 11208417415)) (node (lf 1417261) (lf 774706007527227416) (lf 1417261) (lf 1417261)) (node (lf 8560226109437932765320) (lf 1130522262853320712) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 13429734148749317144620) (lf 90169483231246) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 9961448974183116652550) (lf 1008913529116033048) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 12148170899) (lf 117658213859356) (lf 12148170899) (lf 12148170899)) (node (lf 7852466245) (lf 2056368) (lf 7852466245) (lf 7852466245)) (node (lf 16443662517) (lf 118758396592166) (lf 16443662517) (lf 16443662517))) (node (node (lf 99516339626117) (lf 15033172003) (lf 99516339626117) (lf 99516339626117)) (node (lf 1564843) (lf 900819991636017206) (lf 1564843) (lf 1564843)) (node (lf 1810643) (lf 138002668585016) (lf 1810643) (lf 1810643)) (node (lf 3211529) (lf 140749300858916) (lf 3211529) (lf 3211529))) (node (node (lf 1286173) (lf 1080987068958376032) (lf 1286173) (lf 1286173)) (node (lf 15369576645) (lf 8855401020266358947884) (lf 15369576645) (lf 15369576645)) (node (lf 7047258149) (lf 90169080578056) (lf 7047258149) (lf 7047258149)) (node (lf 3178821) (lf 9076843028238220197958) (lf 3178821) (lf 3178821)))))) (node (node (node (node (node (lf 548871) (lf 3162439) (lf 1153040265822011472) (lf 548871)) (node (lf 103914386137229) (lf 6641512492847125954576) (lf 103914386137229) (lf 103914386137229)) (node (lf 1630279) (lf 7896017207143898185774) (lf 1630279) (lf 1630279)) (node (lf 7852564517) (lf 108860778528776) (lf 7852564517) (lf 7852564517))) (node (node (lf 13745036271623) (lf 3187075) (lf 13745036271623) (lf 13745036271623)) (node (lf 11068532865973856059428) (lf 900806797093830680) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 14832771269) (lf 1130538755527983112) (lf 14832771269) (lf 14832771269)) (node (lf 132507057823917) (lf 108861181181966) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 96216999387271) (lf 13087506460) (lf 96216999387271) (lf 96216999387271)) (node (lf 1482805) (lf 6715389547731715719196) (lf 1482805) (lf 1482805)) (node (lf 1531272257321074708) (lf 13154607172) (lf 1531272257321074708) (lf 1531272257321074708)) (node (lf 7986896951) (lf 13154779204) (lf 7986896951) (lf 7986896951))) (node (node (lf 810733704834072708) (lf 16107462768) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 2056371) (lf 963875883977457728) (lf 2056371) (lf 2056371)) (node (lf 1826971) (lf 138005084799032) (lf 1826971) (lf 1826971)) (node (lf 3293453) (lf 1153051257985663012) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1335443) (lf 3408215) (lf 1335443) (lf 1335443)) (node (lf 352291) (lf 810734804009386000) (lf 352291) (lf 352291)) (node (lf 48933166964805) (lf 7379517383576880857140) (lf 48933166964805) (lf 48933166964805)) (node (lf 7047274567) (lf 1044909887320424456) (lf 7047274567) (lf 7047274567))) (node (node (lf 110511187435657) (lf 131954482479139) (lf 110511187435657) (lf 110511187435657)) (node (lf 8707709976289488437388) (lf 7084324427007554584600) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16040730823) (lf 16845488142) (lf 16040730823) (lf 16040730823)) (node (lf 1080995317913796782) (lf 135249863294996) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 44531361898505) (lf 963877533110681628) (lf 44531361898505) (lf 44531361898505)) (node (lf 9002857884217955877012) (lf 7896017197248293535772) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804250415315) (lf 16846274670) (lf 135804250415315) (lf 135804250415315)) (node (lf 16577798361) (lf 16375513144) (lf 16577798361) (lf 16577798361))) (node (node (lf 100615985488019) (lf 1008901984982138926) (lf 100615985488019) (lf 100615985488019)) (node (lf 12953559197) (lf 109962840309806) (lf 12953559197) (lf 12953559197)) (node (lf 1843297) (lf 1130522267014070342) (lf 1843297) (lf 1843297)) (node (lf 3391773) (lf 972891880533196880) (lf 3391773) (lf 3391773)))) (node (node (node (lf 11074084997) (lf 3539297) (lf 11074084997) (lf 11074084997)) (node (lf 1026919682631049378) (lf 8264916043329066860560) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 48933703852041) (lf 7896107283534492270646) (lf 48933703852041) (lf 48933703852041)) (node (lf 16577781927) (lf 8707800026287440527368) (lf 16577781927) (lf 16577781927))) (node (node (lf 24740957888523) (lf 963859940119330832) (lf 24740957888523) (lf 24740957888523)) (node (lf 7010555477762724118670) (lf 7379517368183718068248) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1513271052884049936) (lf 1130517865612050452) (lf 1513271052884049936) (lf 1513271052884049936)) (node (lf 141303419347177) (lf 135249997512726) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 936828446616682632) (lf 105563720015936) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 105015642742935) (lf 11544018988) (lf 105015642742935) (lf 105015642742935)) (node (lf 9076770979996205891734) (lf 1130533259848810532) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 25502318652) (lf 135253218738246) (lf 25502318652) (lf 25502318652))) (node (node (lf 48929945346069) (lf 1080971125033140276) (lf 48929945346069) (lf 48929945346069)) (node (lf 12819226783) (lf 117661166649416) (lf 12819226783) (lf 12819226783)) (node (lf 1153045214564909264) (lf 1130538760896692312) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3375405) (lf 140750642249784) (lf 3375405) (lf 3375405)))) (node (node (node (lf 4764852231) (lf 3309933) (lf 4764852231) (lf 4764852231)) (node (lf 1035927981061849222) (lf 711654513232281624) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 128107132035269) (lf 1130485978969063432) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449976939) (lf 9395699724) (lf 7449976939) (lf 7449976939))) (node (node (lf 10537279629) (lf 819738699561877528) (lf 10537279629) (lf 10537279629)) (node (lf 864788446912544912) (lf 810734804814692380) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 15101206673) (lf 1130517865746268182) (lf 15101206673) (lf 15101206673)) (node (lf 7986913395) (lf 114360215797796) (lf 7986913395) (lf 7986913395))) (node (node (lf 15944596496389) (lf 12080144436) (lf 15944596496389) (lf 15944596496389)) (node (lf 499755) (lf 864786796570476590) (lf 499755) (lf 499755)) (node (lf 14564384969) (lf 138001998282822) (lf 14564384969) (lf 14564384969)) (node (lf 3195139) (lf 135255500439656) (lf 3195139) (lf 3195139))) (node (node (lf 972861642219094152) (lf 963880277192015939) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 140750441906352) (lf 7084369473998944649260) (lf 140750441906352) (lf 140750441906352)) (node (lf 1892515) (lf 7231790284410349322248) (lf 1892515) (lf 1892515)) (node (lf 3473723) (lf 1153051260133146692) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1106053) (lf 3293511) (lf 1153055658985029712) (lf 1106053)) (node (lf 990895282651873428) (lf 7895891089861657165840) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 98531217821732469624815622) (lf 8264961095818015064110) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638241477) (lf 129751499767816) (lf 15638241477) (lf 15638241477))) (node (node (lf 9739988966106397196292) (lf 3416479) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 97318390243469) (lf 94568200896536) (lf 97318390243469) (lf 97318390243469)) (node (lf 14832771213) (lf 16845471756) (lf 14832771213) (lf 14832771213)) (node (lf 1957999) (lf 130851414065166) (lf 1957999) (lf 1957999))) (node (node (lf 11745239183) (lf 810737553593761820) (lf 11745239183) (lf 11745239183)) (node (lf 31339638464533) (lf 8264916049926136627228) (lf 31339638464533) (lf 31339638464533)) (node (lf 48934106587207) (lf 16845946950) (lf 48934106587207) (lf 48934106587207)) (node (lf 13798700558169410289718) (lf 15570698344) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 47832447000599) (lf 810742495423397932) (lf 47832447000599) (lf 47832447000599)) (node (lf 4362575925) (lf 1080973872335814728) (lf 4362575925) (lf 4362575925)) (node (lf 15101304989) (lf 1130512371275055172) (lf 15101304989) (lf 15101304989)) (node (lf 3408145) (lf 1153029267886997542) (lf 3408145) (lf 3408145)))) (node (node (node (lf 872488965) (lf 3359067) (lf 872488965) (lf 872488965)) (node (lf 1400995) (lf 1080950781652107280) (lf 1400995) (lf 1400995)) (node (lf 57729796874311) (lf 7896071253637961613364) (lf 57729796874311) (lf 57729796874311)) (node (lf 7449927719) (lf 7969876220142187741192) (lf 7449927719) (lf 7449927719))) (node (node (lf 900803497552822404) (lf 702640711203520528) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 11142112669538808283150) (lf 6715398552731947221016) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 14966907023) (lf 1130522263255973902) (lf 14966907023) (lf 14966907023)) (node (lf 62129856913489) (lf 7674728321559367811092) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1225023080250851336) (lf 1080949679992627228) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 31339772796951) (lf 7379517370382741323804) (lf 31339772796951) (lf 31339772796951)) (node (lf 135804250415303) (lf 16510050422) (lf 135804250415303) (lf 135804250415303)) (node (lf 17248887001) (lf 114362363281476) (lf 17248887001) (lf 17248887001))) (node (node (lf 118208171532423) (lf 864790088797028387) (lf 118208171532423) (lf 118208171532423)) (node (lf 1564735) (lf 105565196386356) (lf 1564735) (lf 1564735)) (node (lf 193520556769360) (lf 1130537660177088582) (lf 193520556769360) (lf 193520556769360)) (node (lf 3522845) (lf 140751448440912) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13221601413) (lf 3260771) (lf 13221601413) (lf 13221601413)) (node (lf 1368103) (lf 7084333429808762830864) (lf 1368103) (lf 1368103)) (node (lf 99135754527527676485877768) (lf 8265042170506912530496) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 13282160193960349040712) (lf 8707836055084459556872) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 9887580933094851559428) (lf 1008913528579162128) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 8781505959783715618958) (lf 7379562404179991855128) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1974481) (lf 1130537656821645332) (lf 1974481) (lf 1974481)) (node (lf 141303419347121) (lf 140749300744214) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 936845489248239752) (lf 117658348077091) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 1107989974220161174) (lf 12886196288) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 6510288983) (lf 96768163627035) (lf 6510288983) (lf 6510288983)) (node (lf 7986864191) (lf 129756331606096) (lf 7986864191) (lf 7986864191))) (node (node (lf 31337759285257) (lf 900827140072210486) (lf 31337759285257) (lf 31337759285257)) (node (lf 1441187619047702584) (lf 131955757547606) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 827459) (lf 1130537662458789992) (lf 827459) (lf 827459)) (node (lf 3457327) (lf 140751984590904) (lf 3457327) (lf 3457327)))) (node (node (node (lf 9597689991) (lf 3342703) (lf 9597689991) (lf 9597689991)) (node (lf 7181017131) (lf 6641530511643681980440) (lf 7181017131) (lf 7181017131)) (node (lf 128106595131529) (lf 1130493675550572552) (lf 128106595131529) (lf 128106595131529)) (node (lf 1126030764565946538) (lf 129751768203276) (lf 1126030764565946538) (lf 1126030764565946538))) (node (node (lf 11610988677) (lf 900809545872900120) (lf 11610988677) (lf 11610988677)) (node (lf 1080969475564863632) (lf 963857192145567772) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 1728595) (lf 1130537656955863062) (lf 1728595) (lf 1728595)) (node (lf 16577880275) (lf 134151425392676) (lf 16577880275) (lf 16577880275))) (node (node (lf 3557007381) (lf 13087801408) (lf 3557007381) (lf 3557007381)) (node (lf 11584834534455200006170) (lf 819754098831573044) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 15101272217) (lf 138004548419692) (lf 15101272217) (lf 15101272217)) (node (lf 3326211) (lf 17181802604) (lf 3326211) (lf 3326211))) (node (node (lf 118757524668552) (lf 1080973869248479299) (lf 118757524668552) (lf 118757524668552)) (node (lf 614467) (lf 7896071249239915102252) (lf 614467) (lf 614467)) (node (lf 1990851) (lf 1153002877594271752) (lf 1990851) (lf 1990851)) (node (lf 3375425) (lf 8707800060372300988486) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1597573) (lf 3539273) (lf 1153051261475323992) (lf 1597573)) (node (lf 855771350710796430) (lf 85771570872336) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 13490512007) (lf 8265006131814288850990) (lf 13490512007) (lf 13490512007)) (node (lf 15906676901) (lf 17180983304) (lf 15906676901) (lf 15906676901))) (node (node (lf 9740205143287027277830) (lf 3539325) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 130304007577741) (lf 105563317338136) (lf 130304007577741) (lf 130304007577741)) (node (lf 15906414733) (lf 1130512367516958732) (lf 15906414733) (lf 15906414733)) (node (lf 7449960495) (lf 82473304375316) (lf 7449960495) (lf 7449960495))) (node (node (lf 96217938911367) (lf 878301993364799516) (lf 96217938911367) (lf 96217938911367)) (node (lf 93091568025198314593337364) (lf 7084333436405832597532) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 65426781003847) (lf 14496235547) (lf 65426781003847) (lf 65426781003847)) (node (lf 16577781943) (lf 16510222454) (lf 16577781943) (lf 16577781943))) (node (node (lf 100615582834835) (lf 963864889196724268) (lf 100615582834835) (lf 100615582834835)) (node (lf 4094074925) (lf 98967589650476) (lf 4094074925) (lf 4094074925)) (node (lf 794719) (lf 1130531062973005892) (lf 794719) (lf 794719)) (node (lf 3391763) (lf 17181311032) (lf 3391763) (lf 3391763)))) (node (node (node (lf 1409392645) (lf 3539291) (lf 1409392645) (lf 1409392645)) (node (lf 10773348927599370608674) (lf 100065222246416) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 57729259986953) (lf 8265042163909842763828) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040927463) (lf 7674737322161552801800) (lf 16040927463) (lf 16040927463))) (node (node (lf 1006739467) (lf 107212988088336) (lf 1006739467) (lf 1006739467)) (node (lf 105015240155303) (lf 8264925054926368129048) (lf 105015240155303) (lf 105015240155303)) (node (lf 130855843971214) (lf 1130485979774369812) (lf 130855843971214) (lf 130855843971214)) (node (lf 141303419363565) (lf 8560226080294565445652) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 114908697059469) (lf 94568940027948) (lf 114908697059469) (lf 114908697059469)) (node (lf 65424767508519) (lf 8265006121918684200988) (lf 65424767508519) (lf 65424767508519)) (node (lf 118211661586583) (lf 2097403) (lf 118211661586583) (lf 118211661586583)) (node (lf 135256306680024) (lf 130855037943876) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 7895918115861830975622) (lf 900818886352986164) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4228309039) (lf 131953475846196) (lf 4228309039) (lf 4228309039)) (node (lf 123709890961617) (lf 1130531063778312272) (lf 123709890961617) (lf 123709890961617)) (node (lf 3260709) (lf 140751985311832) (lf 3260709) (lf 3260709)))) (node (node (node (lf 7231862348606289805445) (lf 3211625) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 10847144907794593103878) (lf 7379508356586416799760) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 110514274869385) (lf 8855401035659521736776) (lf 110514274869385) (lf 110514274869385)) (node (lf 1621357445551800392) (lf 1153049057083326472) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 9731940491) (lf 86871619690520) (lf 9731940491) (lf 9731940491)) (node (lf 132503030849709) (lf 7896107267041817853976) (lf 132503030849709) (lf 132503030849709)) (node (lf 14027399313) (lf 10403102742) (lf 14027399313) (lf 14027399313)) (node (lf 132506789224625) (lf 8560172038198548529174) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10134659219) (lf 131951999451171) (lf 10134659219) (lf 10134659219)) (node (lf 31339772813337) (lf 16107421808) (lf 31339772813337) (lf 31339772813337)) (node (lf 53332287348761) (lf 1130517866820010022) (lf 53332287348761) (lf 53332287348761)) (node (lf 210014103650366) (lf 17181573200) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 10330428896601853558792) (lf 900825489529700416) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 175926223011896) (lf 7084333445201925619756) (lf 175926223011896) (lf 175926223011896)) (node (lf 1892581) (lf 1130537662861443182) (lf 1892581) (lf 1892581)) (node (lf 3522869) (lf 8560181070686570725444) (lf 3522869) (lf 3522869)))) (node (node (node (lf 10134610055) (lf 3482023) (lf 10134610055) (lf 10134610055)) (node (lf 15772000427) (lf 8264843990133075312664) (lf 15772000427) (lf 15772000427)) (node (lf 128107668906121) (lf 1130511267736879112) (lf 128107668906121) (lf 128107668906121)) (node (lf 7584194661) (lf 140749300662284) (lf 7584194661) (lf 7584194661))) (node (node (lf 25839664226315) (lf 963853888912908312) (lf 25839664226315) (lf 25839664226315)) (node (lf 7717969971) (lf 98966515908636) (lf 7717969971) (lf 7717969971)) (node (lf 14430134419) (lf 16845684774) (lf 14430134419) (lf 14430134419)) (node (lf 958579) (lf 11140530214) (lf 958579) (lf 958579))) (node (node (lf 86321931657349) (lf 13423370312) (lf 86321931657349) (lf 86321931657349)) (node (lf 1548443) (lf 1008905283181477940) (lf 1548443) (lf 1548443)) (node (lf 778267) (lf 17181925552) (lf 778267) (lf 778267)) (node (lf 3514795) (lf 17181868148) (lf 3514795) (lf 3514795))) (node (node (lf 1302683) (lf 1080981571400237142) (lf 1302683) (lf 1302683)) (node (lf 1728707) (lf 8265042159511796252716) (lf 1728707) (lf 1728707)) (node (lf 7315726437) (lf 7674521149379438624776) (lf 7315726437) (lf 7315726437)) (node (lf 3506497) (lf 8707836089169320017990) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1597575) (lf 3391829) (lf 1597575) (lf 1597575)) (node (lf 8191210140077751713934) (lf 7379400270195359711248) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 15503777927) (lf 8265105211006091182126) (lf 15503777927) (lf 15503777927)) (node (lf 9003074085041038983332) (lf 140749300629512) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 110511187370119) (lf 3441023) (lf 110511187370119) (lf 110511187370119)) (node (lf 8707709976289488486564) (lf 131951596797976) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 129756332327052) (lf 140754333827084) (lf 129756332327052) (lf 129756332327052)) (node (lf 16175194343) (lf 107762072190996) (lf 16175194343) (lf 16175194343))) (node (node (lf 6420178585566483398790) (lf 900805692213452828) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 846776247694688404) (lf 8855220867485170778140) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 103367511432038939215151126) (lf 16846225512) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577896681) (lf 14496235576) (lf 16577896681) (lf 16577896681))) (node (node (lf 118208171548823) (lf 864786796906020910) (lf 118208171548823) (lf 118208171548823)) (node (lf 499757) (lf 123156845821996) (lf 499757) (lf 499757)) (node (lf 15101321375) (lf 1130538759554515012) (lf 15101321375) (lf 15101321375)) (node (lf 3277079) (lf 140750643134532) (lf 3277079) (lf 3277079)))) (node (node (node (lf 4630683653) (lf 3440993) (lf 4630683653) (lf 4630683653)) (node (lf 99517413499013) (lf 123154966773776) (lf 99517413499013) (lf 99517413499013)) (node (lf 57730333745221) (lf 8855446060660679245876) (lf 57730333745221) (lf 57730333745221)) (node (lf 16577847527) (lf 9076689871766028861448) (lf 16577847527) (lf 16577847527))) (node (node (lf 11476787339) (lf 810737552788455440) (lf 11476787339) (lf 11476787339)) (node (lf 131404458762415) (lf 7379508360984463310872) (lf 131404458762415) (lf 131404458762415)) (node (lf 62128917192777) (lf 138000521658388) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507192074417) (lf 108861718052886) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 97316510998665) (lf 98966650249268) (lf 97316510998665) (lf 97316510998665)) (node (lf 65424633159703) (lf 8855337961075482624028) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804116066455) (lf 1130511269615927332) (lf 135804116066455) (lf 135804116066455)) (node (lf 2056427) (lf 114362497499206) (lf 2056427) (lf 2056427))) (node (node (lf 7896026205551422750854) (lf 963877534721294388) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12953575599) (lf 131953610063926) (lf 12953575599) (lf 12953575599)) (node (lf 9445746397716005191888) (lf 1130531064315183192) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3260711) (lf 140753327489132) (lf 3260711) (lf 3260711)))) (node (node (node (lf 2617319431) (lf 3342697) (lf 2617319431) (lf 2617319431)) (node (lf 127005875364007) (lf 7379517363785671557136) (lf 127005875364007) (lf 127005875364007)) (node (lf 128107668906183) (lf 138004547862555) (lf 128107668906183) (lf 128107668906183)) (node (lf 16175145189) (lf 81373255860236) (lf 16175145189) (lf 16175145189))) (node (node (lf 86321394720901) (lf 783709902542848024) (lf 86321394720901) (lf 86321394720901)) (node (lf 106114751766673) (lf 8855401009271242670104) (lf 106114751766673) (lf 106114751766673)) (node (lf 15101206729) (lf 138000521674774) (lf 15101206729) (lf 15101206729)) (node (lf 9445818464107209818288) (lf 1153040261929697302) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 7748434236364146507923) (lf 11544059948) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1405154423445291032) (lf 900814494077878316) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 53332287234073) (lf 1130538757541249062) (lf 53332287234073) (lf 53332287234073)) (node (lf 17248821441) (lf 134154915053656) (lf 17248821441) (lf 17248821441))) (node (node (lf 119307280507029) (lf 1008911880586788928) (lf 119307280507029) (lf 119307280507029)) (node (lf 1153027620231151792) (lf 7084360466799689891884) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1876131) (lf 140754334679156) (lf 1876131) (lf 1876131)) (node (lf 3277113) (lf 1153035866970128452) (lf 3277113) (lf 3277113)))) (node (node (node (lf 13355901063) (lf 3252619) (lf 13355901063) (lf 13355901063)) (node (lf 24741897609229) (lf 783713206781984792) (lf 24741897609229) (lf 24741897609229)) (node (lf 8560262138234951729288) (lf 1130531058946473992) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16175177963) (lf 91268994875406) (lf 16175177963) (lf 16175177963))) (node (node (lf 87420906365067) (lf 1080947480969371672) (lf 87420906365067) (lf 87420906365067)) (node (lf 16308936883) (lf 123155772080156) (lf 16308936883) (lf 16308936883)) (node (lf 5973254165) (lf 458779) (lf 5973254165) (lf 5973254165)) (node (lf 16443547829) (lf 130853024677926) (lf 16443547829) (lf 16443547829))) (node (node (lf 6641530511650192507012) (lf 15033720928) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1564827) (lf 963870386419318838) (lf 1564827) (lf 1564827)) (node (lf 2056413) (lf 138003205521464) (lf 2056413) (lf 2056413)) (node (lf 3293449) (lf 140748494667812) (lf 3293449) (lf 3293449))) (node (node (lf 10478020865789331144716) (lf 5756068777307456864272) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 13490495621) (lf 8855446056262632734764) (lf 13490495621) (lf 13490495621)) (node (lf 7852630117) (lf 91268592222216) (lf 7852630117) (lf 7852630117)) (node (lf 3195205) (lf 1153049061244076102) (lf 3195205) (lf 3195205)))))))
set_option maxRecDepth 524288 in
private def p34257 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1efc3cfc86d0f3d0ca626d90bc864b0ca41b98324a25b16842098540a257166c2e050878102421a894c19f0b461512893c4d9224b16742e241bd872a0e7c5ef41b9837a006c0dc4ebd9eee3bcc18a8ea89d2f08ac0268244838f071c7518f1f038a3b0a0e3c1c71d3a073474b41c783a6071c75e512382ae05fa275c4eb0ada1d6c2e351218042036c822511f8512224c3e5c8770f9544763138654a23702ec0795119822600aa88bc3f30c3a09340ba80db005544561e1834aa227055c0db45d98bae17643535037a06e0aca10dc1f72086086a42fc7ed10bd444630a90768ecb1d9442a4239844600e41418238a21f055c0c24fad8176047a7d5c5a10b153ea67d58fad0d563ea282fc1f720be162a886c22d04d3191c134510b8af612ca2e4c59d0965086e2d2821a8b8f17242bd85c6a21322943f5c36f0ff61faa1a0c341113e1f6644287d8843b0f1c10e421183ea0842883c3bf0d4d44162cf85c0a20708bc13a802aa1c301848705101866e096287fc3bf07b943f63bd87658eca201c20650fb803a17ca87cc635081b0fb420650f7857e1a9a87ac3ed00da103a879c2fb071943c60f08e82a1df08b432185f2a1db40f43bd50eb82ba14a427d50e98b3a12d2873c64300e609923d9c7b321cb22243be50e3a07a2152870c3ed081a024c86fc807110e1dea86ec273058d436e3868d30a1b3361c1878ccea1af141486ac8911043221441050d387e611b4868c04908091bbe2f9873d0dde162a446c22320fe08f23b8c88d0ee220f42d543fb87d60fea867c3ed081143364438806a1970cdc5dd50c9844608e2863c0710155431603a84b4a1870fac2fd843b07f542f62ce85c0a16f0c3c2fe803d047542be2fd843f0ca942361af907b8f76221c3ed506d84e602fc08f504382ae060277cc19f0b46087a772c3c520850f9e1f385aa9d1f198c27086e29d1b0ecc85e4e87872a1654742c5ad07cf0f4c1f2c843108a1fda101c1f7043506260f885ab0a02080a0c1c18300260622059c3e706e20f92058c0b3001e02c2741c07101611da63be8767801a1da43b34e7f8b5a39ee3ab8ca5a05a20ea3d1c2d320d9098644287a281131844332408780ba017c030805b0242021c09490af01123cfc7438ebf1e123be402c82b90ed63d0c1168261068e0d1478d8ca50db23d22652cd0f1a1a001400082ed05d20f2c13e83a506c20e343ee828b0ed23b943d9887b8bfa08e22e6c22d04c90226094805d00b6022476084a91cf50226094806100b602242e68e8921223d422e6c08900b612a42538e8e811304a402f805b00b202247858e891df60ae422dc22d0c920992044c0870112017c02d8059211a173473f845b0ed612a4746445b845a192415c8e8d08b641ec86145cda11a42bc043808900be016c85b8e7f0c4619341fa80590c92422c1a484a9194e32947418e9110f61084252850d0a6214dc2c585cd06c21ce41e586d91d0942de84680870112017c02d8e7f0572192411683f500b221ec210907ba16e099a742c5bb0ec521ee228907b1d091f7e1a782fb030d1dae116863d04c917363ed87df0eca1dac43d885b0e1e173432a50c387ea116c31d8420a1830bec1a650bf80a6061285ec39507a542ee85287dca173221c42a509f83ea427a85bc1a5153142d643687dea15f42bc195805f00c2016c02c8e871e123be415c90b3845a0982857c12900be016c8578efb1cff12a473f50b1890e162a857c059065608b4843508d8252018402d908ca1570fcc85550ad87e608ac02a802aa157132c20250a98caa429e8528856900720e440150a591121eca851c35515254286028831d030903060fd80c0905b21b4416509f8b160de4109509d8b1a133424e509b8952129c16650998c8e099a84bc22d04d142560ab81b4a12704741665091895a12c479f508f905616b2846cf0b1d0212a4784421d8b4a07dc08e821ca10707d4841508b845a1924134478590fe1e1283dc62320f542060fa908090cb21fc43247d78b1a12723bcc7790fad422644487fea10f1924133482591362092842c7a710791f2644787c8905740bc41e4829908a20aa3b9c7731051420e2c89081874e084283fc80310721ee283ec3a520cd408e2c89022a0f7001c00085fb07f6195483cc7ff1112215a83bc66d0d1921c643886b28fab1f544428890a0eb09cc16450738eee225244cc0c30ce2419a438c899113621c243ad0710cf2224c35987758eea21d2838c39d20a941be816888aa0db0e941ee506b81da0842834c22f04620e32833c273054541963f887a7911e1e9a831d04d079d418608b821ca0bf057410d505d87ee162a82dc4f10a3d4166077823f0549415e33c8288a0ab19e43a4505385f6414613983a90719413e0f88202a09b40bc3f8504b875641260bc820ea08f0bb41515045842208341d58184a08707dc0ce821aa0831864202503f8f6240f644387baa077229481cc3cf0ff31de43fc48498eca21242ea50378eae40d645087cf90ee1f3a3e6c89b0f9940ce0ab802aa06307dc10e48738d661d24439902f911e2232816c89b113140ae06182a2a0530e8c1ee502787a6409644c889b0fdd408e0fa80f1075a0842810c3b30f1f0e4c0f883d3019a1fdc10287778eee1eb21ebc7a7111e1e3a107c1f5041d0f561eb836507a9407e0f88393040540761ac83b107a9) (ReplayFast.packedGroup 6 0x1cc05651e58602057a873c5910419196615d90e68caf206c40045cb8cb2172c32b51e390aa193a8f0c6150941477e024807523ad477603a9056a3b7183c20251d9909e12da6a0cd411a86162a8ebc4210bae10128eac5a5043141e683c91cd8bf6194a8e3c6410841453e8a79164a36f1cec37687389897312c56d8357187146460ab90eca303160c25a517f81a600aa8b7c89d205e41c28b0c59f2061452e195871aa28f163c1065145896e44f615d913b8c86173288bc75d016543b60db81bb078a41ae2d29030a0c3192421050578c761082822c0772279226e314913a911f017c8764889886e4512442c22b222d22060fa904490ff18a48db487b8c5a458243bc06d230121b61cf905690a7010c8e6485180de471a427c637110d213619b916e908b01a48bf4293826a0a4a421c3f3229520e61f69146906f01b48c84835844621ea419c59120d508de1118236847b088c11e4235844608d211dc223047508160f8820483ff07c40ff420183e2080212dc22504b509561128254881f0fb42074257844a095a3fdc3c720c110461f684108f5f1fec3d747958ff61e523e9c8450fa5055642281548fdb211442142f98fda0be2138c7ed04e11dbe3f6876e8f031fb43c0448590721212006c8390019203e41c880e8f0f20e43c3481590ee20523c9c8770f25204e44288128fa3223c3e84799911e1e623b6c88f0ed91f9644d87e48f2f21b43cb483190da220240dc87f10351e0e44487828bab214c2ea482f90a2175240cc84f0ba91fa642685d48af320dc2bc47e7906615e23f2c82f0af11f4e41a85788fa320c42bc4485903212121b7c7e906dd1f163f3836e8f331f941b742f98fa60be23cbc7d105f109c63e2827082ab1e640aa476d8f2e0552006c76d00191dbe3b7800ca2eb019c8ba51d38b1e441289cc07f22714596036916486a70fd41a95173886a45ca873c22d21cd08e63018238a1d70fdc87550f980da43e277cc1f71df11e8e1df87a2811318f4044415f83f2057a379c73d0de5098e1168262841707d4105420d83ea0832109c1f504250936115824c849708ac12542478456091a124c22b049119be39f866e88430fd4210430584620c1227dc3f709f509161158244843307dc10c421f83ee087a10bc1f7042d47461d08746a13301f484c519d8c8a46728bcc07922f1422e040908a84cb00ac2f282648813189c1f6914d08113a0e09c8e82a39f065401551cd827e02a28e5c0ff005509663148225236a0962153c073045a0ae413242a185420dd415351c98d421b728e3c13901514716355864ea38705fc01080f2a383043c0a550b98af612d23ddc6270f7642e488e50538786414a8dfc049015d1eb63d6836f108a1fa2403c30703091f0e3f687c28f7708941f687bb100e0964207832b0a1a06ea8dcc1e3008a46e205fc11f05ce3eb417680bf0d9e0a928dec5a1096946ee024846d22811d963138764a37301cc05751b7813246d68718654a13308b41a49098a367434432951b18ece20228d7c5a5096544862c89120a35b20f440fc88f103d46ae83283cca3430fb48d051a9844a09628bec2250c5245f28b0c22522ea0ab48b050fd8c4e43f2134c07d045a0d2413451a78c4e10328d2c03103a202528d1c11500554686289840e90bf1e0442f86528a6b14ec29a513780fe44da8cfc4af0b1546761fa807f0a7e1082897c069225d45be02f916e9cff0ed4441c5971cfd212e38c90868f430cac843400b8c56199c387887d110622243f6884b0f4217540058190910f1afc33248639112218a3c4c8870f1146160f19184a2c7183c8b140fd816a03f23f1c89b0fc60dba8cdc3a9064d46660788180a32f1e348ba5195a32602428c0c5132301464e3c087ed1022102e1f6840aa3030fb431a918123230cd48b2518f83c6463602280aaa2bb01b48ae9164a10f08b4843516f8c660264373870f22de1f0a8c5c71906a146260ee80aea2bb45743e15187874a0a728c2c045015d460e38c8546880b0fcc2025181a29e103a405c40d0f1b03f43c6880a8f37221c3cd517f8ba2172c8bec33504b1457e030915f012902661128098a2f7199c33e51378c760fd422f9136a2f30ae43b5514fa29e203a8bbc4950b1514d629a858aa2eb18b4206517380c2456a8b8c4550cc945be3f68882a2db222442585d484cf08b4133516ba2be0242880c22500be02663199100812f025c0008098a2c70fcc8b1516984f60e32872c4b102991ffe87287fea2cf081c0c3516380a6458a8b2c2250c6a09628b1c46b08094586407914f04ad457e3c0915d8fda204487c515b87da18c4288840ea2b30aec3b5515790ba19528aac335062644c68469130a2a718a419a913121c614b28a8d0891011453e41c87c08bd317a4353452d8bee1952294c52d0a52162a8a6c65521a3433442a42938526081c88d454987ea115c86845478a8e160c2a4514b8dda18642f951498c32434a820c3f32081451e3188519081d451688e806110ba450e04a877f90721dfa8a0c1e1227f01c405743538c8a01d4210435186a20dec1a950b7844642da898c225226144f60dd81b900260434055513b844a0cdc12c90e30cad1e3643f878ca27317bc2f191378a62108289ac013001e06d2899c00f036d43b6112825721da0252898c62900d20962897c22502a2071419a82590322)) (q (ReplayFast.packedGroup 6 0x4a5c202939d81da084a9cdc5a109754e6626784b8a72f0e7406682049c8b3f74722842b1fd94e5621e843b1cad4e4e7ef8e3508923f929c8c05326294e3e37d874b21aa4e2a9c6c59b0aca17029c5c4f10aa614229c4c56b03dd4e1e0bc8324a70b0e449a1538389a21272126c61b04990b3e2d0841d09750b2e167837d05954e062d081990ad615129aec3ab26b94dfe03d8420a6fb030c0a3537b8e060d329bcc1a303d94dde44f8754a6eb40943aa537381ce08329b8c59b0b854dbe3e682aea6db186c124536b89ee057a9b4c41d09694bc63af92f0a6cf0114056536587460f829b1c07921654d868ce906106994cde99b8890a6bf0efc16c83dca6bb05e4105535b8c2e09229acc16125f54d161df93448bd3178c2f452b984da4ae29abc7e30f8e0a1a9aac58f25ed091e30b8246a6a71d7470d535189a2052a9a7c3a707c14d360739082a6970efc16d83e2a6931a3c9a3c40709754d1616c9028a68709b414453418b1e4cb299fc4dd02994cf6179933b8df61f5299cc4dd0d42043c25c53379042142299ac25d22294cce006882ea6631a1c34085f2a65f0ed43aa532d8eb6449a995c56f26531d6c26c85c6a64f0ef41ee532587361bec3a348299052147a982c3ad01ca082c0b88177013600ac881930502720302991c4db0b894c7e273858d0b810386070931ea6431a543ab531f81aa00aa98ec10301814c6e17d8322a63341343a35317893a4c5630a84048ef31de44115313879e4c4682687488fab0e6c3ea874684c7190c131530f8b1e083a986c59d09b21702985d02d0ead4c2627385c0a60f1ebc411530581ca082c151829d02ee4c0e30b824aa6030e8497fc6710e914bf60bc8322a5bb0e9416992dca5f71bd419152f985c2445a97bc4db22494bd62a68328a5e7058419248718d2a21c2978c59d0b854bbe44a87ed0b514bb634480e9054521c64388756a5d7167c77252d3878e4b4a974c169209d1f563ea8316a5cf0e0c14f52e5a0de47423acc8290eb14b8e3e988a2a5c3208428252df8b3615942e152dd877e0f8a96dc2810f314b663868754a5af0bcc3f152d582de07fa969c10b22c14b4608582cc905320a445152cf8e061d52966c0e504214b2e02882449d97163c1084e1b877a0f826f8cecb1c3601b40358df09c373b2c70d80691be93b2e02e805f00c23b2a964c05f086a18d404a90df081d4b1e0238248a3bb118c8ee52c5a5260c4485d52c3839e49e43d980968f8b0ccc3e2503380ee40ca960c63504ad0b1603c82c4a57f17f4019877d0ef6429481e88350476488c1cb826d257d021e04a8087012d4afe314805f244646a417983b70f8b0acc3e787c4a57b048487050c380f2430a95dc6290ca9459e0259167030e41a48bf52b98fc61f1c14446bd8d7a199295bc04d04914ad63f1888b0e8945c63079170a543187495052b38f6608ea403c609100d4ac62d19030a2cf012c8b352518c3a0154928512380a20c6c12283ad22454abe028861b063a092a956c8270a354aae2298404a55300c4953c1cf11114a9601a8094a54714c42299060a5430154202529f805e188c09486af10be024a295c52b0a4a162a8abc77f22ad4a761569222a53712ac2c551b38c4646ca94cc05524a54a5e0299040a5270c449495295912e1d2a949c60704754a4630483faa51b18b4946528f8dae119c332528d805e04a4870528b8c761992944c2fb069d42ee85d835ea50f18bc12b5285a3f21dea941c351066a2eea940c07d24a549fe017812324fb016c8ba90df0121431e0f090c6a4f70cd454a5151a2a20fea93cc03f061e08ea93bc477008e450293ac069066a46a2939c42900d64532930c0410852498411d5271a472215a42cc859015949be17d83c3069d49b62bd8544a4d70ea4833526981d2127a933c19902bd4996023807324a5498e3088248a4c3429492fc857223949768fc87b0a3f747ec329525b83ba02a292cc0710159495e18790b721760d8a92ad06f0ead494e31e861124a3099c2e6824b20a60922927c61d049549361d283dd06fa0a8a884d1090ea5492e23a92498dae1992923c61d049149161478248a363054405b803707da46c48d050a9a16e17f48545243809202b2920c76f1022104291fc5a1097148f603980a8a47716842a05239a14a08ea91bc07508c602b291ac5a5040548ce024846f015948c60bc922f875648b62c8820ea457194c42b9229a1120fea913c80f10ba489631491f6900f0104403823aa44718a412b522180be469290fc649021e173290ec6890db9472e885849c858b0b143219096a277055c8e59112a1870b1489d5079a0f2430a90dc3c5069d468603591a0a4330ef41ef52178b561f4441e521582ae42fa909c2fb063d484632385cca41f1c3c418885aa41b09ec2f9520b8b0612e2904c8570c9d45162c384b490b315c4054481b80e64512263c8591036131a903c3c107c548162c8882ca2b70aa41744561a2b614442b052038fe21e9c80f52018bee1ac432751ffa04a1d5a8bec06922f947f62d38762a367103435791b29593073419c8515159147ee42a91f9a19a43e28a6c627081a17ec8a651f78bf619528fac58d093547ce2fd8258a3e317e432a50c38076430a8f7c03b07f520b61d3820e8ac320344168560a3db0f1410b515d866a45728f5c2fd02bd47a602180aca3cf) (ReplayFast.packedGroup 6 0x15a40f64111822e0442a6ec23f02f60c92a6dcf911dba0cd47e6539d82fa4e72a6cd07323a1535e3e587aaa9ab4e5c59854d389c24872a68c3fd093d533e15286cf053953361d4868704820a929b7c3b31d1a09b49b787ee83f707ec25984b9082e047aa65c17502fa00aaa64d06507a5531e0ce9450a6db0eac976817904260c7c076936ca98b0ecc5b654c3a76a080aa15c5672855530612790c0a8fb1bfc330824128f952fe27d858aa333012c8cc54bd80fa1732a3ec68b28f952ee7b98f690d563dbaa5cc38306ea0c82088c111005552de0b9802aa96b0bfc37954b386420c8c028824893fb26644cd85f293f727ec4fe85f2a96315c439b54af8dea1d1aa56c2fd005552ae0dd807f08f950e61cf9439272d52a681787488ff716441d58833041e1fec89094a782ea00aa9ffc58127fe1282906d069241a0e32931c04d24c55296026911aa9430ecca5054a3a0ca0f52a50c3b1181d527e0948e64a93b0bfc1c6549b87e60fd423c5499a8ee0c9a3dac8650f69525e1c6906904ee17caa4ac5911eae124410854938252385aa48c0732165523e1758f18a91b0bbc78c548b81861282a44c4cb093d521e1d89062a90b132c250548385da3c62a40c2770cdd49160269244a8ff1a3c158547d87fa187aa3dd07120e64e5a12fc5f328da097c1a654798cf23dbaa3bc383054951d618c82a4a8e7414c17654718dee45b2a37c2a1054a09cc176546d8e261c5c2f9546b8d3a1a7c2f9521b85f6486aa34c7110e2a4efaa33c3ab041d51361d482d7048209cc14f427b84f619baa15c4130a8d21c61dd8870a60b5134982529f88924a7aa10c429285511d623a9420a7f718a49fd5465872a4c4a9e7c05f279d4f4621a93d0a32f019c8cb51b3885e46ca930c60924c141e621d9078a3e710fc8f9514d88524532890c011224122160298884a6430eec990543f8b2a50fa8e2c62323894e3e2fc93d2881b0184206538187364e3a97ec4f727014bb61d592fca5d30e649744087805e021a94ec2e325d948862259220a51f183c947521f8102487a948c05f253907ce01c929082ab07cc0aa476d83e61db217cc22905f11e5e114879684e3089c138448587de12128aac1c522a94b661dc92d8a8a71674a2954638b3a16faa1dc58d2875509e03a9426a8c3010494854138c7e504a960c06d25814f5603f93d4a2e318ec8b852cd875a4b32951c07f25450a4e0258292907301ac41c483383ea20ca3fdc1f70ff551462d29450a48f0154923506181024182a2fc3c12751517644b945b8ff23a329acc3a10f4e40bc827935923a151660b594578742413a96cc59925b151563898717277d514e26684b8a8a30f1c08e821ea89f165c2d551e1a3c21272a26c0e526b9326e2ca85aa9933326c64c858aa3db06c48f645bf8b1a13342df544ba05a1d5c3a98577067a1f8aa24c3b916f9511e2d29445821a40c2a21c5ab288332943aa543f8a9e416aa1ec19d078a0d2a973c3a925ce0c82a1dc4cd094150e63d788970e9150c6a1884b8a86f1644108543587420812a19c4cf094150c67d6807b096550be1d8826d079a0dbc19682aea85b124c2c5542b806a17ec44486270bf6447442a90cd0aa64f7aa14c0330bfa2222911c05f2445509e22e91e88533185c14c8248900f429440351c58bee4712a12c60f0a91508e22a8404a84318f48f384e90cc9507e038815703ba06ea9e5c07f233a4f2aa0ec07f279714c49e5541b866a096268ccd071a32109c686507f8c12010483f487b80da21ea864c0410c12432287dc01f21f541fe1fd907f2191450e93c81cf22861ee2961c609258549e63049278a8335064503816b143550660b7816d13fd505e3d8879b032150562fd83faa82719b435b86a6a11f423c3a4541190561d22a07c4cb09690a6e026829aa6b701449ad540d80aa4d6a9ebc05327ad502e0d281e8a7e31b2c31e93f0a8130ae425d429b8c2e0a6c1245407808e4d6a2e0c56d0b814a2e365860b25154fae0fc81fb27d54d6e148935aa49318449245405909e12eaa01c7b3216d40fe81f90c8881b10ac20651e9828247a2a00c58703f607dc08f82c109654ffe0fa858103f603cc027849aa7fb072404b46578cae0fea9fdc5f70ca54fe61d0874888b7020422d53f7889217f494f53f58f961fd2946c43125194fce3f1883aa7e3182c33253ef886a21da9f6c1cb0a264b229f5c5dd0bbe00aa9f4c3f509694f9e1fa84b2a7cb06949f2538f82da4e3a3b3c04503d105960b28766a7cb1c641a7424d80a209329f1c50d27bd232e2a788ca9017019c40553e18d6e1a329efc061081d0c7618e8186a7bb19b487753db89ae053a9ecc3f307ea11fa9ebc1f903ea06029eac1f903ee14c40db53d38c4a19529e8c061279f075404a46c98d9219929e6c33717594f2e0fc837f070a07dc1a681bea7931aac328488d911a0fea9e3c52f069d09961168264a78b0fd425d53c3895a12829e0d0a510ae1942928c649010249429dfc67f0d0a17ca9dec3f707ea150a9ddc5a30e3206c42a253b98e7e162a9dbc4e107fe120a9dac1a9035e00aa9d9c59703e21f42126c31d04994ec61f9849aa75f0f142d181b104054eb61e2819d042d4eae2d1819f04314ea62d1819f04054e9e1e281ad042d4e7e9cf849aa74b4e5c84285aaa7474e5c84285aca7431e54423539f8c32))) (q (q (ReplayFast.packedGroup 6 0x1dfc44e889f11421e9c81787730f9e1dd49188aff03e20e84a1a82ab0e92048c09480c9010e19dc15a86b5066a112c444852081172eacaa483a907c248d41838a9d177a0b845e8869520462bfc6ff827d1c063bdc792808d0116169481884b1095a3c6c78e91f902521ec47338235051e3b8a6ffc3a103e22f4434a83b7055602340e781d51792413c3d2902d25b21d4c5e683370ace3bf2155c6951bfe38441968337055638546f18723282612b47068e0f0d623822aa7c31907194426261812e85570edc19b82ab221148d61d48121153a48d403880a910a608fc022820b064a2bfc1d094af2a9b22543bb9458aa970becaa3c19d2a8e50f2a88c5a50406544481855499e422f12aa3c34f0c8e173403c8216aa8b1d549ac889caa5354a488c55438ad607b2aa0c043053921e609786b50f2a21e2a9fc07304cd54f6859936300fa085a790c3cb1e4151361fc8506a1271664990505b8aba076a3b6c2d704e61db2828c3c720a11a1e343944c8edb0f1c849418d8aa6416a0b1c18d02c61db2a9dc71903620d3aa9cc18b040554b6131952ca3c721248f1553784c6422c9b1939aaa6b03c4a99c591094154c62d186630ace1354209848108f201240548071023254be8c085429e43408c790552da1164d8c25b551b8d1e4e62a39c2fb2712414c39e951a9e43048479087631a6a34dc78c947301723c843b1952c9e433c8417d83b507520e541e994f90fe13c8605c8f212a5b54ac7954f2181721aa413e952b1e0a1b3c36a86c31e463c8479285f70c46199ca96885710c619f2a96c5f70ca154ae54e8359177954a617e8157063d549e53b8359166154961ca8746aa4702c470b50938d42424aa90c39307222c3aa8fc37b05fa547688c9030a917133ca454e959cee048c74a551b85f6414c1e1873f04bd54662b5819f03d1545e2d09060aa2b491c192463f8c7e1c6aa3bc3a928ee0c7aa89c663090154460ca9118aa1f1a24150550d8dfa1cda9fac4a3290a4a821b3c367055d4e169fa9384aa17104c23d550984660c82a83c06f00ee079aa82c04d041509c60df81ea817302e4138812105de541292cd25916c5541613895018ec63c6292ccb9528f62bc2138d259076a09c417d92ed0dea4db61ca931907a509c6138925901721a842c884cf13064db41189500aa07104c25b550182f20eac2c8821301da4db41bd838305fa468c25b908705a1496605c8271072a0ed492c83d30fe21e9ca6394e8a9eb169435094f4a9d715f42515259876a02e4138839507a61fc43d394e9076a0e541e987f10f4e1fbc816925925b253c4a7554ff84660c92a75d4eb168153d608e9398a91f08c4a5640b981721d8c69a8271291e09c45aa8395078e0ed41e987ef205a2ef496c8bcd023a3be2a78c19f28a102e613886a9076a0aa405c89a715fd473e67e91cea9df34d4a47cd3720a54bfe81792fea5f741cca1a40b9872a02e28e7ccfb20a509c609082710ec6523c138839502420ea41da83d30fe2473c97d94f516394bee81787a707524d64a1a8749070653ba8e7c271072a0ed41e987f1205e1d8c8e7935d1e320a3ca579386a39f0ed4138839507a61fc409092fb29fe473ca7854ff875253e69ac8afea39f0e541da83d30fe240bca5794dd0f4e0ea4118837b07060bf48e7943529de1d228e7c3b507a61fbc8168b3112564b645a091191df109c613894f924620ed41ca83d30fe21e9ca748395076a0f4c3f7902d239d53e64d386a9072a53e458e83b5017153e697d8270a9cf15ac1a8845b230552c639f827707194e261d482410dfe0c8297dc3b307520bec1ca83d30fde1fc4816935915e2473e17d83c5287a06741a787030c8e1d542c9821f02321732824c5a1273109c69188270981f512c158427184e252841ca83d30fe21e9c5cf939715fd269e0bc83a929e51fd633194b084e32d541d487f501ea303c4d389a904e24d7482480d901d615ec10c8c1f8336473a138d4a10d520e541384c0f8fea03d41d483951d1a1fc48178c0f02f241242bd90310e8e0dec97d4c0f9d1a1fc43d387ef205a1fd407a8395181e05848278b3125b24eac5a04c0f9d1a1fc481787f501ea0ea41ca94af06460dec83547f5a942539c0bc935d018653e4607839507a61fbc3fa902d0f264b640958c1f010a4e22a7cd35d01d603640618179072a3a343f887f5205e1e4c3a3812b0dea021497681e504620bf40cd89830055539ea5086a9072a53e4138cb1d01730f4c1d4827d0fe2539c3d3902f286a47443a480b90bfe09c2a7cc3951d1a1fc43d394f902c2413c57f54f99d1a1fc481787ef205a0ea41ca812129f252bca6e832306f653fc5de92d9179953fe77c819f0ad653f60f594fb80de02b2a7cce8d0fea1e4c3f8902f0fde40b41d494a1072a198c2b894af0e765374191873704620e0c17e87030ea61d5434785930e9219c4a7c84bd0db240ac09654f99306446425c54f797b651ec58e54f1875253c4a7ac17929e703c410554f1a9420e541e987f1205e1e9c1d4812115e2539ca1a874904d653be0618671208d5326a64904ea9db0b9c36f54eba72e2feaa74cb63272e2bc2a6acbdb272e2c7292cd4d517d1446608c911890d349640f442718cd209c4434867ca9cf1fc43f781f129cb4d64a71c2f10fc5468e08d91a2a9c307e417e9050a9bf0e84a6c904e822f) (ReplayFast.packedGroup 6 0x1adc9f34999878a54ea0d8d06b05622eac05c952704a60eac04581b10b4a080c42c903101ea266491881bb02ae48b24ccc3bb073e09b41d581a913aa2664746936f0fde1fc481685910422030c999857719fe274419b875493ab1bd498c83ab13c6277c419957e93a327544e895089333278c4ef950883630ac405c9527073e094c1d5837b070216940d89349133248c4a5783230642535c0ba822b22320864a6a84cf0969266644b89990ff20bdc62141b184a641ac1c082b10b464d241bd83ab011606c4190822b2a114d260fa859120b906c615885a320d62eac05c9527073e094c045871d0e5606c410a8545277a15f427b946702fa25fcabf41b183625174a57499baa36303a4ccc88b112e40b43fc92d905ee314a0d8c9e313be4fa4a8440b997560ac483582530756022c4cd89990776545417d83c50eba2fc4a6080b91d1a0c8c55487ef02fa05d481688250b4a148488c818b03622fec2cc855309e214749a48756a56f541495b831eaa2b2eac045899913360ac4835825317d21d745f894c11d1a1fbc81692d917f65426a9e85a3099e542435b9574aa13133c2d185912866126c07680db276a54540ba911904310ac6835808b2a121d8c5b18b6d2ad60ef41cf826d172a19e434a82b12ac955ae5c0839f04da2e5433c8695181e5592ab3c33d055d55964458748aa13094c1d5808b2aca53145b1956716da09b417d839107a61fc481787c9075616443a382110dea030ca845567a98a0e441e987ef205a04845b6826d1702164496c8c0f04222e4434784cf0b4250c2ab2d52717112b265648f0caa4f1d74835551f8d8650c2a82c31f0c360c8aa7bc5a52a3d535e1d5817d2a0a0c92a6ac07f0375530637a8bf1072a4c6698c8e8ca6671f24ac28798a0d7022c999812120d50ac61dd902d0f9a303c3a982b117021c0ca60537b8642185ca59533384a60eac92cd55516a9308e923849e8e971f2c449874a8513535c14442538242308c1298b3701722c741d9808b161e0e7c13682f70fde40b43e68af10b4a496417d93af078a2d04818859901ea1d549bd82aea4b32cdca9382e71e0941ae1738f18981f0eec3e68c0e9847308c1d1808b024249641e094f698470e8cab382532aca2c72129c2531846408412983cb0172022c554904d87260bdc3f887a72ab1308e045839329aa1e9c3f882f7876a0f4a129c1f1209a022c1838c23182e2fc41d080cd04da4e5cac395812ad60dc417b80f520d62e22128c25304a24ccaac4c0770369561e1ce87a50f8e53fe0ff94ff050955ae1ce8321064608cc0b0956aab0b0bc4a84d5090509538e1db94e2aad755ac0ff4c238746308c82681f107425614066826d272e1e943d587cb050a08cc19082f107761f8aac2c08b173d53fe0b094feaacb1d741d1904d01160f841bd832104665592ac1c49b009e446a611c08b18461d741d183e107822db2ac0c2f105f61f8c1db8c42aa430f041d194f785d20f72611d4f7184553a62b886630e75413682694e901162cdca908b1d07662cdc1e987f1205e52baabdcfad001e446aa17c2eb2a010bde1dd826d0f4a1eac3d387770f9a1f8c3c987cb0fe20acc157822902560a2414286990d2e017c301803304761ec481e91a905ee50bc4f08848a09b53a437a808b29b241329f4c5a5099e4fa4abd504d97e22f6c1c983b307a641348e8557fa23255eaabec3c1206155ee2d293992af31bfc37e946aaaef16949cc5569878255a2abad3bf083612caab9c7a728b155c62d28ee4a6f7093c9bd556f8eee228aab6d02d21251da63b48094a4b3022c92c54d9a9b24e5aab5d4d7050953a6045812129d20ba4ab59029878240a294ac7af252955ae045925929d30e8ca7495678782559a064c0cd019153a604586f515e25364a74551389aa544aab4c3a32acf1d741f0556595e253a45b183a10f56033413687cb0509558e40f8508aac3421c25d555f83364752aaec4f70a95556e1c9955982d6413a133c6a504ce0b1aaa0c3a9047e5502aabc01700520602aaac3c107c1554e32186a686cf0d9c3a35551a2324752790c415096d022e790808b1789552634484cf0dbd54f627a871129f31bf4a5a5413a66237fe33785f28117022c1e08b54811737fc790808b171148d678183371e553c6e16b8762811708740454ef78ad6151a708c4291c6d37fe3d1808a93530bec1a548a18b4a2166101807720611f661d4817d01d6082a3e7c88b0e2f40b496c467782be160c101463f808602a2290d119042d0d0e8368fad05450aae209823481173c8404582aa856b010c05542ab87520f745e242358b4212ca045d54901162eac5aa82e117a20bec9d78bcd07521664990902329f22272045cb552a7a022c5aa40c9a86a0f5c095408baa9207dc04583a905c20f841d482fb29620d349c487170e261c744fd86a7064208ac145946d071a26a434a8d268117022caa4945f05c22ef4064823517a22eac1db945f179a070479083a9060e04841b190b50e1a4b642cc889d113e1e9c81787d924622bfc1d0954523a2413ca57874905e20584a6e86730cee0aac10b81e900de2162155c3b7130225f40c5834304a61bdc40c40c9aa920b84045945f019208d65e68bbd17a22eac34a870d1e4a3ca42f4863e81932ef47908bab076e517c5e68bd126ca070418383630fc21a5438692d90b32)) (q (ReplayFast.packedGroup 6 0xa642b8866309061b74b15849703da527c51083f5022622e460f42fd983e085483442c385fa52fa14cc633082a0fd426a86630dba58ac16184830e4a1cac9bd868106e20ea414c911b2c3e0c948439043069d4dee118962e8d034dec190832327121a04115818109f217ca161c4d50cc61b7467d8415095e0fd430a849329a619fc24b82492c3e08b422d90870586468c9df86ef05f64e6c27c562b882a0fd426a80152c56114c392872b1cda12749df857d296958be17f93beac57198c9db54bf870e0bfca5f463380f60fd426a86a919fe58ac229845f0e4a1cacb1680bb022a116c319562d8756523c19183210456532ab15c3ab09aa198c36e84830926125c10856298b22126ab13c3bb28c95896071802aac0358941b58b47169e58045a45625968e2d3c8358b48a58f185c963526785fa499ab0fcf0b1dc23c3c77a8f131cca587c70056238022003c08f562194723a34519561f80be4fdaa4bc3a9292d58767d88fa71c3a586e2248b50ac3307bc0f68173037d52de02594b6ab0f0dec1b883269cd30114a5b80ae9bc7378cac38e6902463822ac3c125024e3782744c0751cbb011c0564de39d1239740948de29d033a04ac38f0aac2f0c1c24181ef00a63c7c88d895f11722414761c0cd1cc502fe05f83a905cd226e7618efd00d2226ab0ac0692835584e92395e5090558460ee8202a93305ec0b99118a53f0ea40278053293139ae7358f591e963d7477e8f5b1c1617dc02f929e8c673c5c77a8f0b1e0e3994787863320f12b2678b8ebb15923c12b07c405093d58364af88b912c625b48108904a93f3c2ca4f8e00ac1710842f184fa9e3f05cc0bd91a2935301dc03c89a891373d2c7988efd1e3e3d647b0843b113558261d581f5295b41a4a56838cac0f1a242679534ac0b039ca1b56039f62387421b8fa0ac030ecc1c8826d056258041f3512f8c5e44bab00c7ef0aee1f8a51bc359146d57fe3f685aeabfb157c04684c1089957ee17386dcabf3165428d55f7821a4eaaafac01b001e061aacdd59b268557ce1e29446ab37566c3e355f185e61f52af7d44516a93a5eaec889c848f491c1238e97093d56e61d087a7205e50d43a480c32b7151162d283c128894b2e74b92cb0415542633c9380970354245c05143806a450aaf0d5bb2bc217caaf6c07d212d57ae19a8eceabd30cd47645589abc65622a84d5091515579e07581770415579602380a8abc7008400d811eabc343ec012811eabbf12c42568478a5ab1864380439987324b52aeec1f115e1575e0ab8216ab9f16440bb95ceab5f1694a9c54f3834601bc0f654c38b46530aa46c37b256d4ad602181e4a4b30eb4a794745a4b21d1495a8121291a56ba92cd2b520464964aeb95db876a0e3c1e987f12bb340bc99255d7ab5a2cdaad7cf19043a0bb292cd2b5074a4962a46c3a52aa94ad695a81210796523295ad5af178a4ad41df934eabab0bcc1ab87d4a56b0484174920716a909fe1cb827f06220c2495a55d38e3206da18bc38f062d57463f782b0ab9f03b410647538c5e18cc3a955cd835e107404155cb872a1d22ae4c4f50b15571e38884f50a81557e88c955f00551bbe32286eeab8b05b49c55207874e481a3a2c08b16ed0c363a287c90f320c3414355c38cf20e7ca5455a7a0ee19b4ad355c18b4a07d483485911066417c4e854a386b6528c97455bf86b63a72adec0dd054956ee011801d023d56e633882a0a5af0edc96b46f1a5d20edc17987ac860b1bc427b8304ab6f0c0c1a6503b8af612e2379c3b5207513e627c86f2ab6b1c9439586f2ab6740e43ab47d58df605b43ea55b1a86250caad7caff01162ed4ad6d58f20e64c9281cc3a1207156461ad91ab25d140e644e88a52b2240e2ad5d5910fe156a61e083dcab4f175c3534341831e0d02ad2c301069d223e21a8635111d568e02181eaab4305bc72f559f8c7617caa76c4bd0ce253b2acec4f10a0d566e8169320ab330dc481851c38096470aac8c3a12b210d061dc870d06824b62acbc68f0e061d42acac6110495539e38c81a529cd564e338849eab231e9c817904f06264742ac7c39902de413a99dc16f267522661d087a7205e50d444c8748ab1b0154927558b808a006c0bf529587424a54a1a4e8b9e96382c0938e8aab0f049c700558585063c42ac0c16b1bc955fe82193e8aaeb0c8c0288320aadf009400b80f2aad7010c8f3408b811608745aa5565a7d2011c18f552baa562f12ab0c4cb055554eeab082d0aa5f1a849cc552784f2036c06043cd87620f32a8ec6110c1a0c92a8ac5a12a5d54260c78b90a983184c34654af82fa090c192503ba0761d5aa53c27901815276117822d05914fa618f950504914ef630b868ca73b55bc3ab539b85f61bfc37e825ea2d31cfc8b453858d461a942f9536f9cda446a999c1ad034e00aa133c26700fa0b1a98cc73d293939b6025804d0649099e13382cc9cc7398c7368de11cc239a473780330bfa08ec22490a510ae4fea835d385056133fe2c883ab2739277e27b858a93ab0ce40ec49d18b4a4174a8e42b187220f4a129c52b273502e61d581f50b2248c44199121294e519a045c25320d60ac405c876307820eac1ee812101160ba20d8c07f096902e683582b1175602e4a93839f04a606c41e282fb075616941019031034e2754a6b83210456164426791192762) (q (ReplayFast.packedGroup 6 0x2fc51886b70d8254d273fce7f12dd398e115937e946302fc36186a10d821aec35b86a9060e41b49ff957b26de527ca5290c31462398ca5fd5851dc14ffe9ff96292462448408f805900ee01e4923961b1dc23c147878f111dea3aec2118603283541b605f86c309621b0435d86b7060e044c08c906d26de52948618ee11e163c3c7008f111dea3c2430180330476112492e536f8eba12c435086c10d761adc240847d07fa1c9439583f326de12842be94b52c1a51aa836d06d19fe58a424083f3290b1cacb16539f8ae2120287fc47d07e60ff42f950db8a221022836c3ab0b2233fcb1493b1080a177cb074f9587ea0a362c284b283f70dc4a5940c9874643fa05fc1fb01921d749cf86cf0db20b5c1468f95017e153483640bf83da01dcb1d80be9f2b588c7ca86ff080a126c24f857b28613e56b1195e32a6a58ec0c08324851b03249cf86d907521694089811927ce0a347ca85a51dca07dc1d481ed290a08540cf85f10bce41a438d897921b625aa146d39f0db216949f381190226032436781fb051a1cacb1d948e851b4e7c36c85a527ce046408980c905ae1b54367875d075207ec35483072c7612cc22d8efd2c3e523c37a86fd0dfe58f414680ef282652fc20d83af26da510ab1ec49f252e51daa47c3a92c6a523c190563ba5420a3c24f563581de0a6424f4a0d8ab628329cfc4cf019258d49cf921d07521b4c39486c70e5e537497381ed03de08ac03b81730686468c1fa9639a2164ec29cfd6350192133c089939f24393e5639594dd291e0c84191822b1f294e7e2d286d30e521b1c39793e7273e4b9ab1ac4cf019258e490e560fa996083ab01c5970b594e7e115823f183e07b27fac39304090a2e1458fe108563fd29bfc22f053d488e1458e2f173710a471c428b886e110c7ea40c983f6032414586cf0daa1b64a528b9b244615ac395832526de05ec24f9433080a442c2eb937ea44707bc0f6817b2236127ca1992972216467439b4b9b875616449cf93868517133c145489b9ace31cc6b6914d1ac90a2e064875d03f6226c33886c7173648c4911854d0e564dbca4f828aa44748c40f7817b2236527c7868f518ab228ea761c39505ed2e6e2d2811927ce580a44dc6dd294a197c3949387064a4dbc0bd960e857b156446140c98eba07ec07a86a9060e133cb1a86cf0daa488c17382a90236045415e82b904f6529444d854d2c3e3d445cd83f31d861bfc94b939b080a013c67f91351cc6071c0648a029d870fccb0f8307064a014ca65911b2c5628847618b4697371534b14849b093e55bc2bd936f27361c74b1d489ba94a03d418385a711360fcc77e85730e4a1cac286832500a658b49b78a211cc6032477d8e091ea63d544268f1c819313040948b9b01922bea77ecf4b1c163d642248efc913758a424f956f26de446c499939b0e561c7489a889aa94b4a84b1494a5093d488e08e82e6a1c74a8424f4f519e9e3d3477d8f511c1217dc311844b0c9e438c911563bac52126c24f962b0afa030c88d83a1286a44d43d385450fe20bdca215635899e58e4b1a81fb2c373c2c700961b1e1d58e60fd84cf0e5e58de7858e011e1a3c1422381d5153158d60fd84cf0b4a047408c93e7096658d436e86712c073c2c7008f0f089225cc51d80b92c0558d6391872920ae116c2868f171e2a3c14700884d1de94536030914c9bff196c32f87290d8e52cc11883831bfd499e27b9266ac670e4417b56318b2e16ac41e87a715c6413c1ce8b46ac5f4a84192560389822beca1c8b9a9f2b16949f394989d9b3e547668f892c0645747d056178d8e476c24d55bb8b2e0ed41f3554585ee409499755299dd24feca214ee99eb2382c7ad8ee90b9617dc94f5485a93207baa21c55b0a9e2b429fdc3b526d93bf67ac8e0b1eb63bf477485f727f64a7e01992708517165c2d5883d205e288c51583910e9107ee26a81fb2216544c33185710e560a2c90e86cf05ae1284259828f0b4a0c94af19198a0db2d3c319c59707930ed417ec39507cd0a6602a929e851707ec26a866308fa0fcca89872b0eba442c923832500a60a2c36782e702360454b16911b29090a2e36e849709661694a4f8a208437165ca2185ab07760ee441e9359162907ee26a83f5095e01ec20a82990d9e18cca94961705ae07ec2b884530e4a1cac10d9431093d086e1d48113291e4e24191818109f2086a0fdc2992c2e0b5c22d83a92a5218cc3ae86d50d9e105403d84af07ea1354241828b2b7602fca18906d03f609049fa866f282615f437e9319296a51b41e4428b875207dc089948f27120a2c190831f0dfa1c7410d8ee503da526417e896b1a0633dc19b8d308437086c0c0837d004e504a145d38907521b54367822b051e0a2c85694130dfa4c6427c8323075e1c0c0b98e6b2c56165caa25617aa5218cc14c86cf09aa446cb0b8453093d585e1fa952905321d741738633023a1b3c15c911b0daa13543548307090639ac9238e632c2e58ac5a380cd29a558ae2ad8a68ac3f156c46c552985321b3c26a952908a61cac736849eaa530a6436a93b6a9a7156c50054bf895e0fd4a9482028d03165ca21463385321b5403d83f509aa18cc3ae83ab0d9e1a0408e811505ae523c9f4937b9266532a340d53505cd18ce1d5817d0c66082c241804d0e560c92319c3ab02fa013c105429989aa) (ReplayFast.packedGroup 6 0x1684a9e93e70966106c9df895f12da258c1cf945d0e91124e05e810d0d0a19fc338875d09ba165c8de936f09024f642418415095e124c49986ef2a1a4efa745c10f021a19c40a780c31d15499e99f80bca3af15642a789e8a37b16ac5a7883d20570e54a544f518ae215ac2104e8b8a9a5802700d36f2c3907ee17d81fb218109c6009817b04e12be60b99266817f3804785843d1e0d02f62d380bf017a086c36186cf0db212dc81d8af9093648fc740c4530ae52be63ae80bf04361b0c36c903b0d9e02f42a68e810e5615c49cc94330936164c06192a1270e0c940b085ab107a211c3d387f904022be47468af49d0302fc10d86c30db240ec25b86cf017a0b5c39585710ad63a04a19849b1dd239b48eb4e81a076412a506c07d2225086e10d80bf099e3a0451044c7a6b250d41c1902a85ff2d247468b4e817b1d7405e80bf0d520c1c17f86c30d9e1b5436c82d7096e40ec22d8a0d03de07b403f84c71d160fd420984a101ba52dc786c54f12f1283605e82ff05ae1b0c05f86d9096e116c36a86cf0d520c1c2638e8b060e12dc22d84c707ea108c2098417141a378c14783072a521bd406e948e898f39ac1478efc85ff02f405f82ff0d6e1b048de81ef03da05ec0b98e811e1a4a7c2638f50a53f0ea473183f500fe440c01580dd054546f605e82ff0d6e1b0405f8e811e1a46f42638298a37b0ea473183f52af24b9c50682412a7a51aa17fc4cf017a02fc90e83a90da61b1c17f920b1cc60fd431d865f0e461ca494f4f218b0a12e217fc6d305fd131e26a848105ff1aec25b42bd8b42150a05ec4cf0eba02f436193e905fe07b405f86a91d023c8426382bd27fe46f49b753ff87ea4674abc87369e430bfc0f78179043602f434e86a127d212049ec84830826105cb0c83fd1e421cdcb0695789e435834a3640bd817e4fa417f821b0d5202f4263904926dd02f60f684b700fe0fd4905903b03de05e40bd8f210906104cb0c93ff0d9e0ff425080f3004602f433785f328da53e29ffc6dd1d0222e49df945529f14fa605f86bb096e18ec17f81ed00fe198c27c51918b0612ea836c07f08413ba600c800f01e5387632485f285ff02fc17f86bb0d821b0c7408e1d05323c3270ece810d52544c2098a0d098d0bfe26780bf0d520bfc70e84c71d1748fc9b744c79c163d2c7ac8449098d387617f86d52c6d0bfe17f80bf096e0fd481d821b0d52108c79086630906105c26383ff07fa3874367943301e6008401180bd030219bc2f986fd2c260c9270ece8129a5283651e85571405131e7458f4b1eb2131c2e542ff817e12dc1fa920b07562214506923f26de3a2c17f4a0d8e461ca4a5a8dfe910b40ec1d5821128ce07d425b83f50d520c1c21186630906105c24b88851dd24484b0f960e89f348fc21042ff9eb2382c7a5844914750a662ac8a0c843713e414c906d04361b042d280bf0b4e12d436183a90d6e398c1fa957925ce387412082ff28d654f42b944f9853241b436186c10d6e086c2d280bf0e561c942b884b525ce08fc12083a91cc60fd420b8e1d28d60c6427c81810056440c06c82a29c3b0ea473192e70646090470e42ff83be475214cc0bf20da1b042d284b520da1aec36180bf04360a641d486b71cc616941fa957923210a6636183a90d6e398c34e86c10d7616940fb95130906105c9ec957905321cdc973824128d61bbc17f8323092a0a8c1be95d722054dfe2ac8972a1a34344206536f8ab2153c5e3461f8dfe187a94fd4b523fd187e120861ea3ff17cc13b9412a393165c7424b9b87263a1251cce2f1736393210dc5a5017e086c36686b70971086e05f85a51472086a8c8c737233a08627d9c39d209d28e6abe821d05cd22eea2085ac8437133c10d43279d86510a10dc75d0b4a02fc2d383271f6628e436e91c90d1e583445d9579043646442b584b5238e006c007807f2aa146462d285732322475210dc5a50e6e1c0c25a919d042e0dec1b883af078a3e24923849f0186086c191816123fd086e10d8a3aa3ff165c3ab8883113a13043d3820115f528e62d295991471464629884b49f6702fc2d283ab14721b748e4875d0d1e40c41d785970eae22943fc8e812c4128e632f87290d7652cc9e282ff1bfd0c9e3ae85a5017e198c36e91c9064e58347d9857120623a0478283c5140628dc51c4fb38cc6169424193d9248e55e48188f8986f60dc419043278cc6169405f83ab064e1cac2b8856720624754a6b837b078a4fa41908175248e52aa131c263274e173270ec2ff28d50c9e33191c90dba108c18384830902491c22d8e1d064e3dee0bc81ee864f198c9ec83ab2c3e55e41934e1d9f4e3ec470e8fb31ef63e242fb8629253e480287fd08b23da4182836c0bf2aed0c9e2d2903106f6475424084832a62105c9239191064d39fe2cb91fe817f1d7405f4a3182b2060205fc0bf0d6e1b0c51883a91cc61a7434f84b10d421b0435d906d1cfe578cb118343003e01dcabc92e70482578417f832303024e7c0f692a12b6a3b362be849a9cff41b405f86c30d7628c486186b70752398c34e869f09621a84360868f0b4e39fc45d957925ce58d4120911929ee51ac191953d09f205cc0ab85730e0651b4766821b8ab2086a766ca990ab63b3273fc3a91cc6120423e87250e560fcc14c90ff29ee13e488c48bb917625dc2608e7ea0db))))) (q (q (q (ReplayFast.packedGroup 6 0x70415492c525820cac7c94e798e461c9c38f86110c1e3f8c73c8f809f6b01049494f819f0a01047cb92931f6939e67bf860b0c221c9c7c08143027e3b9c80282391cf13e0639187270c22197c30787b91fc60bbc13e90c91f093dfe30787270e463dfc7f187230e4e3dfc72887230e4e19844468f7f1f9e184438f803508563e149b09019258a0cac76f4f7f911a183c30886610e3e1c8c94f843508823f1c0ea8fd91fd23e048ce80331db24b141958335210e3e3a585c4fd20010b46139860b0c22509c25382d1054908f6020823c911b4dc43dc860f0c161844330871f0e4e1c8c4468b0b17611a4e3498848961719843dc95db178122365e083070bea2c2c4468f7f2825512e44e902f27f1504e3818bbb0e324dd45e34f7f86b22a62446cfc71fa23dfc33c804111192c2e1928161270e2c2c1d88afb202f0e54a644b0ba02e19e49ff8b0b165e0bec9c453ffa03e4fa63d393d98fe23b0a9e8c54f19354dd61da859926ea3b0a9b8c65f0cc24dc45e54f93aa7e3e4a9b8c7230e4e197c9b893d09dbf3fe48ce90871dbe0cd47c953d18e461c9c7b153718ab215445e88bcf0b1a4dc29bfc1430159405e80b901aa6cf57d49b3537b827e127a99fcae10ab22b6a99bd4fb097522ee2cb88baa53f38d427e8e5a9c533b9c80783111f99212e42590608ecf1d9c8f347b98e4e1c8ca3187b89bf74cdc5e54803838202c440181d508823f1a401ce351c52109c0e68e41233a37ea3dcc7230e4e1c7c33086110cbe182c30785f5253e1ee499f86791006156c2ac8a9926de517c5a848038e8a2e7c51f80e905be0a823dcd0191fc61bec2818fcf1f0a0f2c020823b0f6e1ee485a880328c20d8c0e08eb926c2394402280af0162006c9a68180a6c310ac0e48ff9233a3b7a94fc7230e4e1c7c33086110cbe2f2c5e8855920321bec94f8bb6a67f4cfc80d5017a02e4cfe27e8fe6a66f2a7c0468a40a53f3e249b244a59f06109c7c042d186ea0dc433084a9094a54ec168871920c1499e1e094c2a43f16a441591d0a43b1d74a745203907a46f63d3902f286a4fe4061959286830bcc1a051b189a642f28c1c597072a16b441d883d205a40bc99787470e061bd439b513b872a19e498882b0a24332942d7503ba64a1bec99b44f989f212da7fac3bb0d013c3601993d09dfb07d48904e8b827e55aa73dc3a72aa91a8e08a94a684f71a8c13d47bb80da1eea0b2c3eb02c939ae1dc944a9593019c8d8488580ee44ea36ec07f26c10c9e2ac855b159d02fe1dc8c0c817b02f426e80bf05c603a40a742ff821a053205fc3270d861a8435d80bf017a13743ae814d021a12c417f854d0902380233fc5971cf616aa241c53120d90c9e24180bd0cfe04d417286d50d9e02fc18386dd084613743549433093e0aac8858453248e487c2cb8e6b288654a419383b50dea1fbc39b902d259d1b7624180bd0cfe04d40818109021a137436e83ab041608442bd93e726f51b7624180bd0cfe04d408682dd0daa1b3c05f84dd0d520c1ca19849f2216491c22d8e011dfa58c439592f28cff02f426e84b70cfe104c0a380c309060b7422d903b05ca1b5436780bf0d520c1c36e849b08a6491c77e962b28860e4c1029065064d1b7605e84dd096e105c1fa8147017e034c06f9485110919fe05e84dd09060b7436a86cf017e1aa425b845b2076169c183849b247e491c70085731df9120e05e84dd029e039c3ae80bd09ba0534084810f021a053c0618ac90cfe02fc36e86710d8e125c2418e012c011b761fa86dd0cbe1ca432d86631cda1084124953d29720c9433785f3004e0602700c55b0ab22a62564c0bd09ba053c25b810f021a1d7433f9513159212cc2d0867101864dbcb004ac98cfe02f426e814f096e0424087810d017e1b7432f87230e521dac73682491f120c948609095046a2b226ffd297063d2d3e1cf87468cff1d7433f80bd24ce043c086854d09ba19c40a780c32c0119fe05e84dd0e5e1b72100c39d040907ee0d29182817f02f410084dd017e1aec0fd84b10902040c084810d0d421d7417f936f26fe2be433f80e3126a00aa17fc5970b56211c3fc82fe8cff02f410080bf0d861aec0fd810d09ba12c4240810302121a7434f86b71c025874a9e8af926fe127c1f985f3080600aa257c371069d08060fd80bf017a1b0c26e875d021a165c2a6814f0186039c2d5883d0f4e2b8c7fa8b4e83f702fc3619266817f02f426e875d017e1b3c17181fb0212040c09a935d040207bc0b0817b02e6127c1f9802b12be25b4482839f24060bda100c0bd017e07ec09a935d021a0b8c36784dd0a9a1cac24f9247064a0584b1841fb817a02fc17182dd0daa1b3c26e86a9060e12dc81d83f508b607eca19849b247e038c06b924703de07b40b9807f00563c3477e41fb817a137481d904b017e0b8c367854d0e564e64a19849b0b2616940619247064a05842d5883d0f4e080457140bf817a07ec05f4493a5b22dea138d4110b5507ee26e80e9243a1a2424f82a10cc64a8205fc0bd09ba124c36386630cb6197c3918729095e043408781090b9a02fc0fd8270817f196c05e865f0cc61b1c26e85a12a7a4f9c6ff83750cde17cc00a8405017e25ca138c6630e5e415c138910b2c2d12be81d81490936038c20244938eba02f426e86dd19f6499c74580bd021e19c43ae84dd0926) (ReplayFast.packedGroup 6 0x19142f9841f04561cf439f83f50c8a17cc32086211c3a529c21d843f0886108ca548c7b18e2320c2548c63055a0194639937b0dde3204333869b10de1f0c12b54a984560fd41c483870b12011c7448249295245048c2815f0056038498e54a99b6a050c6b54ce7a30a0c8a322d4a7087610fc22183f908460e041c3861b009a31ec87a8dbb008e01d48a0918519ce331c9e38d7d22aa355a026c61b0c2e17ec1f58381070e12a4026805900fe020403a8c6718e231f46408c8518c618a42538c830cce0ab4a548c8706961912a54c2250dce0cfc2ea825b8f86096a026c61707f215fca54804d094552a62eb84a90c2e108463683f507120de41158e89284e02bc0a180c1054600ac57c8244a94f347c9b0c22b0c224dc2322c73d0c8a4d829e3d087278e4182952c05d03924a92a52c4a71bad332e6e78d970a06332a70ec73f0e7a0fd470e50cf8a22433aa4fc5332909523e8c98094a90b1cf432383490e35518e63d844518f951762538d9aa827122415151a5a50a46928a7d14f0f714dc639f873d07ea567a377c6d126e10e2e39f838b0b0a15fc6cf8d8f07ea1bba444c5f711114f26017803119150c7602a831ca77b00bc09480928ecb10dc02f8764a6e31cfc9b8537b8e7e1aa43558c8126e30a449de52a588864a929b0c52f0e354d2e21b84431b1d4a7e2fb93c8a4c736fc21b8c7c99e31c346c48d5f066a33c28c4d18918fa369c2158d94a313462463b84351b1d4626213844118f143d687a8d95087636d2893cd7f086635ea87ac43f088a3642864cd1b088a3452846c7150a81411668784331a35406e80d842f0876363a80dcda30852364280cd019085210cc6ca50199b4e10fc6c750018912374a7fcc5670a813fa6230853103c241127f3cdab0912368a7f1cd83091235f27e8cdc1091236d27e4cda91b2e10ac63f46578bf617e46ce44c98c02195c2644e5d80e639727e3c75d26953f062fd842922393ed61d3820a9f4b01ac28c84109f3f18dc35d86649f1f1ab433382830cf93e1ea2783e507993df62c691269dbf1a544414ed9873e19e4847488d911a18e43324ecf8fe21fdc3d3902f0fda3ae60c491d09d2b05aca2b8e5ba10a4f42728c59f0782080a714c47323d1387e026828f0492175ca5e4e1980e201148c4484b9f6a3f4472047b38f664a4a38fd08d22c914ee3918727094a3e1c29d805300921c7c02a804f001e18e42118e19251e212c70f8fa5086a3eda425c2d10c7219943918727094a212c8ce84a91f8e07ac26e8e9514053866425832508463944203919d084207ac38c8a93152a38a476f84471cb60c4470c4e519ca23ae47fc8431200d3ae621a84471fe539467288e4b085a3902425c84b1ca2074c6f7484b83aa073c75c453b9f0e005400b82d10c72108c332871f0e4e1c8c4258fc9008a3b3c8ee87110a7651ac8ff84b90be63b6409c86cb016209ecb11945f05cd3b667d78f9f087240642818eb89d9f3b647f98fd908723fe2425c2d10c72108c33287270e461b5c767884b1ef93b3e7c38f8f05a218e421186650dae011c393802d0e463b3c7becfb71f4a109c7cf4ecf85a218e433286d7094a1c7c391919d09ba02c40e08fc11f163df4767833525893e3e16886390846199436b87270e463f8a7c3c2d10c72108c33287230e4e3e3c7c38fc90dae3f8e7e38f9f08823eda7e8cfd908823fe27e3c2d10c72199436b8fc69f933f2471a8e510872392a7e4cfc9088e11047ef4fc99fc610f48034fc78e46387a7dacfb51ca210ac7f14fb5884e10d471a4f8f8e4e1c8c7c38f8f1ec63e4e2138f3c9db33b647f18425200d3b66203842d1db13e3e7c382d10c721c9c3918f8f1fb23fe421c8ed924963e927c7d23705a218e4211866509ba3e1c39387231ec63cf421c8f569f0f0b4421184049dbb25ac4b6835512c939e603780aa9cef00cc0494b0b851e491a401c28f24c51ee631a90f4894b1c8c79542d18e46183c4468e7905a212947e484271f8d12961688e771cf23dfc44687b90c1e197c30886610bea1c7c31c8723094a3b7476c814305da0bbc40182a904fa2c2c7ec8fe9062208dc3d887b7207a42d4960835f1f023e3a76ec439085a3f6276ccfdf084e3fca168ce791efe22349b8860f0c161844330871f0c721c8c8ce91dd05a21c64a9f8ed908723b9c0208f8729b63b7480781cd25893e1e4468e790e46182c30793710cc246741688f7f23ba1c6431c953f1db210e47e64ed99db23e3c7c383351f8d3e1e7ef84bf23ea2ef27c0c32b2a7d0b4673b8f7f0f72197c0a182ed05a20bba73bc60f0c16184438f87231f021f748528e771fa23e1c7f38fb5203539de7bf87230e3e17d4308860f111a39e47c087dd214a3e4c7cf84391ced3e4e2528f9f084e01047e4929320013e067c08e79111a183c38f87231e7a2c2e2138b0a9cef3df40208239047639dca138e289f0318e47bf91dd0e3254fc330919d1cf2184438f87231f163b3c7cb8f7d1f82073419a831106bd39e639387231f6e182c3078f7f1cf2050c9bd4e799efe39e43dc860f0c16197c17682ef246e0b44021849e9cf339e439187271ff139e639187271f9e1c8c393871f0c1e22347bf8fe3084a3edc7c08e7920313e060a18f4a9cf31c8c39386110cbe1ee47bf888d0c7219843078fe3084a39e43d8903d1f6e3e1402080b105da)) (q (ReplayFast.packedGroup 6 0x152e69385fb0e060e041c3866b0a2e0d3c681841f0a2e1f0c2a5833919b1152e38185850b12101c2a58c470a32337432c8cde8ddf132c0028db7083e37346c0870307020e1c3778d5b114f0d34865487f9aa61f0c6bc466b8bf6107c6bf8fc110aa43343e18d59218619aa3e1c06d10fd1bbe3258d6c8cd7107c41c91a700c2019c6578c630a2e3282325c73f0576554a28bc04708e6450201dc0051b6e37446ed8da11aee17ec20f873f0076175c35384ad057632d46b0806710fe362a01dc5fb083e00eca0a908924bd00ee016803b04920a3c64f40059136001428b86ab1aee1bbc6ea45179b6e0014381873311360014318841f255e368466985fb007e48aa002c0051cd200143818db70e6e001420f889b1b82471442b90891b2a17ec9578cc9007e0fea002c89b0e061a3c6db8407000a192c20f8585070215fc2de872b0ec61f0c45389ed0a2e2e3cabe82030572387c25145178c62195c3278855097a159c31883ed17a226145e7874d0b52145c382883b1092199c3358c5f0fc927b61bc838107b9229e3558d22913736dc68f47c386f20e043e140059b6e1cfc39e822b1b7e00142f990fb002e09244f6889b0e56374244dc63107da107c44d85f7114d226e9578db7080e315c44d8c590dde0a3c6cc8d83199a4f242fd92a698af005c23980ad0e56050c6bb49ed84561cf439f85f3002e092c87d86311b6e101c1f6841f06f20e1c68f8657114e315c19189ed18b33204377889a98af107c1f686310cae315c453c6ab114e159c4f84c57880e36dc042889b13f31bbc69149ed88e6078c05740059b7e36dc20f822b0bea177430b861b000a348c3558d971ada332c02889ed18fe00d48a8863127c6315a4f6c47303c6090e0a180b0800b36dc6df861b0c2e17742fa8631083e0de42bf822b000a372c6cc8dd30c9e21548668503107245d46668ced196601440ef815700ee00ac05d8211208500163338db71b7e186c2ee85f50c621c0c25e840707da107c1bc8585070e162411580050a1a152c4fc85bd0ace15ac4f68c590e9a16a441e902f264a30e412182412a0a55fc5fc8b4f28e23bf440494cb00b2103a4fcc7030e650016333861b0bba17d46df86311b6e12f41f6841f0456001462e8dcf0dce1d343a78dd10b7a332c0288c57101245b4113822913f21d063a093f30b51315e3818381070e20e48ba8ceb196201dc0ef8157222606ec08885cd06990016333863107da193c42a90cd000a2124373870518ae4f7c2398c84800b18c43278855219a00148d34dbf8c621c0c6db840707da16142c48dbf1b2a15048f1861b0e6d478e2fd841f0e7e1cf411585f3114e3704734c6ef1ad5229e3558667114e27dc38291e29b6f39a42388db71aca35ac27f84fd197e4abc6b94ddf9b42372427e8dde9cd339a46db86110d7a107c1c4838123d202241648ba797961a545d351e98da635da734c6110d7a349a20fc41f08464a82322c4351a35107e322841f1a1e31b42158d088d7b18dc35e4db7853615fc377880309450a6e2bf849d0536126a63dcc7b18f2368c2238da698f736dc63d842d18f936de21884351b6933969a58c79085231da656cd0f086e31b23e1c6ef07b91c7e36683e28c8b107c322871f00e601c46db8ce48e3f1c7cac680472b2a1914037807100e61f0c2148d1e8f8716141c083871aa6338c6568d788e3f19140378585083e12d420f842307120de438f80b10282050c68787c308523424a0992468e3f1c7c3228071083e33940398db79aaa01bc2c28381070e35ec656c21f066a0d2c5a6471f8c8a0704183807100e61f0c2198429195a39a438f8379070e33a46db8ce29cd30de41c38d591aa636de0f18db68e3f0cd438f4cad86f20e1c65681e31af236de8a48322995b107c21192a120311f0e3e18cad1a3d339e2c284ba995b1914037841f0846161430894048f8719140378585083e1f0c68f863709751f0e322801f0e7e1cf411585f30c2235b2322c047083e108c1c48379015a1f0c1f985dd0bca0924125864523d2050c1518cad20321b246df8da9084e365a656c42306f20e1c673872d1a3e32b42148d0e995b0fcc684464588460de41c386452036339c3968b0b9b52365c2128db68f87108c02380ad07120de41c387c3195a39a49488b0b2b1939a61c48423008e02b43e18cad0042107c1bc8387045619148c28e6901c24adc1224e69808e108c1c480ad0f8632b42bf849c995b47a409d80c08f87011c21180ad083e0e241bc83870b1208ac0158cad0f864a448f4920f1cd2559415184891ad64dec6c784ff19894dee2138d64a523108c20f92a10c893f466d38dbf085e3f423e1c57f2521191632287c31b4e10946da47c38872109c6d146459b1e36442168d94883f108c2bf87c30c8a3a2420f9291a80e050c09f84a0883f108c3e186451d12134420f520f87120de4122824b0c2e0a8a656d141230a057a20fc41f1a12108c3e18645294e01d41bc83872b1a2c2c6b484451ad52c2e8a48ce68f87107c9b084230f864a846cb486f8afe503458584a08f87107c2118449089614be9508d911b2a1f0c6ce8cad1aa6421c830832b094e14342978d9b1b3e188c43786e7241d32b631484a71b3621bc42a903d252212a4656486fa53e36643778d648f871cac6d04645883e108c9508c76883f0fd439f873d0456) (q (ReplayFast.packedGroup 6 0x19c4a44497d89ae26224bbc5b7099625f244dc97711360fcc2da85bb1a12341c82e497d899225de1f98f2e90ff137c4bb44c98b6e0e8443f84c912fa15342b3856d0ae227d447e84f113ed27ee2dc85b320b926261fa85a5131127deaac816b13db1ea441085069313043425a497d90fe153462b883d289d23e61d183e2899316dc43f854d097a0e840fe85eb0bca177401480170bde0fccad68c47107a23e42b8944f0302232c47e81212ab205ac3d7889727f219c493489fd0cf2132402082491d3523e62b6887f897a0fd41f984790cc621fc25e83f307ea11ec00f801711f202a44be89778b1a25da4bec4bd0bd617942ee85ef13f623f42f585e50bba17bc1f994590f5e225c9fc90710ce249a44fe48f9897a0fcc1fa887f08f6029c4bb858d119f56b4465c8cf0116270a43fc4bd07e6165c90184bd07e60fd423c847b0b5621fc33188c58a9e27dc2ad84c511f2029c465487f90fe0e843d3902f1d7121fe25e889d07ee44b4acb82aa8b6f0fd44f689eb131223142db84bd098a315c4f8889d12ee442c34786a1134a165c1dd87568b6f27b44f596030b6e20f443f8c4712f9315e25e83f3237927e683993f8931327b44f585b707e627e47988c47107a2622623c7a7205e515c28191d0931316bc2d584bd131127e64f689eb0ab6475c47995f7129927b62c684cd12ed261637a816129bd16de2a685b68b6316f469a85b08b6f16dc4c4894d03ee16c44c2498992ee16344c2c59713d516de4c484bd130a27e42d889ed13d516c62de85b10b6e34dc82e49f9897a27b44f585bd1a6927b62d5921f107a1e9c2819456930b26144c4c3f312ee16344f592030b5526164c289eb0b7a226a4c2c94d074212f42d7883d0f4e0fcc81793f90ce250d4061955911e615ac4f484a30af620ec8168ee525b2273a4bec3f31e6125de1f993b1093a19c40618975a5f64fe24b8c4fd09fe537a44dc3f31e7921fe81787a723a21404a2b486f87ea0fcc22384351fa520e6270949a8f872bdc0b58a928ecb016c093844901251d3e02e874e8ea317f4329474f8066072404a474d873e41523a0c60123dd19ae3358f591e9610bc7a045158e823afc28a8f468e83144c2888ec68e431c8474f84fd1d491c8628084ff1e7119ae3358f4d08663cfa335c445085a3d0a1b2c46f0c1e213a002c3651a2a001402a861d215514be1d0906327f1107e6d68dd90a22370a1b2c005097a21bc67e429b8d5a45ea002c005097a0a6a026c2b91e4100160268d15000a0d946d480050996107c22c92491acd11666bd8381070e18e431e8db1114e35521b2d3611a3e013602683651a290e2e038925a86cb001468784a71a4d013668a866b0bee107c33386ab0c461d3c390804d1aca31cc6b183eb006a0d94329885d0efe4a9466f838b1ad613f427f93cf0e9a35ca1c5c4590a6225c48ce8bc722da1c146ba404d9a2a1c843a786230cd61aac20f804d06ca42243a0838b0a9a11643b2852e871719ac2fb8005083e08ac3a8865310aa40f43e18d9d0c3638741c591011aa51f0e20f8765806a50523a6c22b0c364abc3a647519af235fc6c384ff255e33023a0cd150cd61aac31183650cce1d442fb86f51bbe1b644c487408ea3345433587210c460d9433385f7083e11644b8897528e10d9631186ab0bee107c904404d8cd617dc20f920918ee19ac2fb841f211247bc63092450c360d94026474f800a1d3c6c78d6702861d442398da709fe331495784fd1b5d1d46023868f0b0a4cda3a7c65719f9013663e845900991d3670e8cbc8e43001468746ef90ae4224a0a466b93f233f232bc45d02863a2228bc3890702426c22d447f80ce469a002c00505350506331949a800b107c002889b0c4e05049578d09215e13fc42a90cd234232dc23f8cd1213243e465e447f8c4e433a0a0c89b0c4e00142a68db7080e107c39e822b0cae145c6ce865510aa216c86690b52342338c2808cc3028211fc63b803b22e64f7c1838d9f0a1a154c6bc866b06be175c8a5451791360014a108627083e13f427f8c85199e05048578cef10aa43348d0436589fa32120a0c071008e0de42bf81dd2bca410c0a08210800b107c002851711360d946ca8d7f1b8e17e431391f110aa40f486685030dde332463e87211ab242649398ce88e832614a38472180da45f412c87b919d21b16195850d283d0d9628b889b0bf2189c20f865510aa43341b2864b80c2469a1b2c3650c9611cc644464b86ca11cc44d80050e4a367c8a68c8686cb226c00284bd083e34dc2de8bc90b2e16a441d883d205a40bc99787550ea22f041b287490d561d745e5454b8d8a192a28bc0050a2e152c69546ef8c4e10322a5c0050a951b060308031039e0252335d0cd0e7e1cf44bb85f30c8e43e46a9454b8e4234c228bcdc71b8a1c746e4403b8df62ec2002cd1b1136152c0028d370c621aa420f91cd10aa433441c866b0e9a145c25e83ed0d9a16f4360803a8a2f145c66c403b883e473442b85fb18b6320401d872b19091b0631886a921a24732335c66b0d82349a335cddb0d8a35da2a5cda1000a1b646b2403b8cce1b9c8b68227045225f43a78740800b107c002803b0dde152c6ca8d9b0e56195c43f864b1ac9152e37784cb0076001420f83790702152c693866b0b7a1d8c1ee864b0f86354463a87651f811f0e2fd87c319ed) (ReplayFast.packedGroup 6 0x25ee2b880f092d30e6c83193249257029c0f74927a0ca413a489c3bd0695226e1fa8f49001610a47b4482ba10a16ba2dcc3bb0cfd07ee69b8d3520b903c62ee85ef03f60c1c07887010df63dda078c0f10b8216e44f1828b13b607ec1fa83f3264a22543f687630cc611e425e96028b7317044c1882b03f616e42cb83e91136232e48385ac91370fd41f984bd08f611e405386631162131449845b983f6165c37d882b03f60c1c2f785dd0e0248740fa839b1a561d1c2dc889520ba1fb42d0889a905707ec18385c1051617742f789eb0e021bec7af91d728be25320fdc28b03f6316414581fb246226e22ddcf631e7a0a5e27f8ea883f727dc1f4882b052e0fa449883f507e6132c23d8479014e22c426285bb03f63c2a14bc9f70bd617741f984cb052d20ae2e089c3119624aa14bcc5b2c5107ee2f585dd07e6126c24e82970d1903c649383950b820fcc41589c307d207ec48989bf0b2a226c41e902f0e9219c44b489c70cf226442c880f1094525a6415828b137217044e183f507e6198c23c84bd2305241eaec883c905725a40fd897b0b2a4c94415889b8516241c1fa83f30b5616b425e889b08f5249e0fd83e90b82269c4958927118b165476187f70fda153c2d5489ba3ae0fd41f984bd113623124d3d3fb0dea005c9c385dd134e0922465c3070b820a2c46589ea92871fe4761490793d2475c64d41fb872a0fa448383b507a60fd40fd87f1128640bc99289ac920f241c4b4c5c11305232e46580a71ef5241e4838c7306aa25a2639c597072a31ca483c3e918fe549437a85dd002e241c0bc938724b2092263fc88b205a0fd41fb8597265e1c0c2a091290af6412c481494387ea07ec48b81792a32250a639c3cd0fde40b4997870318ad318e2cb932e98bf32942d445c18b1a170262ec2d320f9316e811868c98b30fa44904c478e021cea51cc3c1256127ee0cf854293f30efc86e48fd802e007c056486f85ca445a145c28b147210b44fd88fd001621ba47ec28b147210cc4fd89f9084617942ee83f311fa3cca51cc3f313f60fd479649fb8516109c21f843907ea002c7a149f985160fd41f98f931e91170e2c785c290df0fd41f9886f1fae11147e9486f886610b47ee46bf81320cdc83d835c89f3188c94f428b87ea3d0400b801f08460a2c05683f309f227e40a18fb108523e6a27cc017003e108c14580ad0bca17741f9866509f2108c2ee85e510de199227cc9fb02721afc27c49fb9f4e10947cd486f802e007c437828a93f327e47ed8429200527e621784251fc121be26e80ac909746b428346318c623e92145c3f307ea27e414584230bca177433283f507e621bc4fc828b0da6212a145c28b086a112c2208fd693f321bc4fd89f90da628e41fa83f3188e109c2198e3093f30fd41f9884a90df21bc4fc4a3987ea0fcc51c49fb93f60fcc1fa92231c9a108c2ee85e50cc927ee2ee85e508460fd462c842713f531661f983f5084617942ee8e2b1c5e10cc3328e3098af0fd41fb923a988f38ac21f8e3a93f710fc3328e3a93f30fd41f989f91c5e38e42128e4293f30fd41f989f9086210f47ea49f987ea0fcc7ed842b1fd50f7e1de83df07464c9448948cf87ee165c1dc85ad107640b496c8755124e1c0c2b591289137198c23c45b98b22132c1f484df125624c42dc83f507e611ec2dd847890f30f1c81845bb8c9a02141fa910b21721a3c07a85bb10f222c22ddc1391e1516e626288b112fa240a26fc58d07d2132426f84cd0b7216ec364c56d0b83133485e45bb899224842c785eb0bca0fd41fb859d0b160a3425a86a7058233f22dcc4c907d24cb42c784eb124116d62ce93e68b0f16742c544df83ea248426f85870b021702264c3f507e616d21f4c3f507e613241f485b58d9216e42da8d191a1a10942d845b987ea343c21484250016347a2dac89b0d920fdc2da85bb0b6616e42c545bb87ea27e4005866a8b6b0fdc2da85bb0b15226e36483f51e9225c421385b11ec51b2644d83f507e6342479e8f2d1a0e10b44fd8f3087d3132421183f5003e005c1f989fd00160fa47968f2f1e6610dc70280ad02863c1a1f4c4c907d227f421386c9188e20f42d788ce8d9313241f4842913fa002c2688f4c87d3132421183f513fa3cfc0058f430886381c1fa801f002e02b40a18f088017108c2f285dd07ea002c79f88fd1e91002e62b84230bca17741f4801f002e10ac2138c591eae3d8c70b853b0e5a3de47bb8f2b0c0a1b9c35e86c9015a02bc8a08f731ede04ec0e08ec91d26018c19c85190015316662b8427084617942ee872f11fa3d2a62bc4230bca17741f98f3d11fa3cba4fec4c907ea0fcc4b889f50e5e27e4796842d1e6127e621c84251e8127d61fa83f313ea3cb42178f3293eb109421d8f4292e30fd41f98f3d084a3d22437c86f07ea0fcc4b84977888638424b8c9711c5610b471649718872109c71b486f888221ba47ec6d30cc908a64fc9456844f089c114879890ff0b5c93545b787463f1a264c5b7099225dc4fa887f2b5a25c44658c5713fa07f41fa8029002e0fcc23d80a711fa06040b58eb498af27d443f84c90b6e07f44fe8c571d4215c4aab4c5782d615c447e49fd93ea21fcad688cb09ae16da2d8c5b11a2634544fd8f5690ff21fc2db49f78cc620e24fac4c92c0616dc1f9883d0f4e40bca1a93f90186)))) (q (q (ReplayFast.packedGroup 6 0x2c26e402589be260c00b8025098222da012c42302820fd41f984cf221623f429e849a802f24f40a083f50b4a12cc25e801f1dca005c2cb88b1076a007c5cd88ce802f007c078854d003e137c4c189fb0016513c41d883d205a40bc2b88499004a1d8c395872f13ea005c2d28ee5264a26fc96c89ac802f1b6426f8983003e005c825935d25da15ec1bd9031040604dc863821a8933007c4fd8ca113d2412c96c857b1dca273a1f4c2730b690a2e08593ac803f007c4c185c10b62007c4c1814107d1007e47688f3076a165c24c854d05160fd400f801707e60e54054847b097a3a12476c8f30016156c47648f38c6622c6005896e91371c0ca1f4879871e0d6c1e845b5878e4b4226ec763004913262d18878851713242da828b0016009439789f509ba1d8a264c4c90b6b24f400585b513b625f400589488b6b226c4a685b518fd226e2d2887912fa26941da889b093219fa44dc69513e213744c44839a10a55622dac4e313c50fa625e85b4804b25c444d400b801623cc63f400ba88a0094005902311610096479802507d224c2012c1410016009441c84df130613140148c889213131401448f3a046002a45ec3bd251109962cb932080530eec76f402580161e8c014801f002e00941324839877e0b4c83a471f9e023dc41568e908d6f039414e45ef89da22f21f4d2f9001507ee17080b2801707ec00584bd09be260c2f783e88c030e74aac44998a9a0a2c35b41fb8bde002c26f849903f64d244c184cb0e3e16842b9828a8bdf133c00545eb8eba198c39c45e58a9e317a2eec72f1ef1126600584cf0932002c25e84df13060fa6498859707d1126600584bd09be260c24c89610c02262a24cc00b002e177412485ef24621c0425e875d243a1264779889b1e560c444dc44999eee1b6478a43e987d2327a1fbc59710e109c6977874c80170fd41f9800b07ee09c4053857108f509c6138814107e60fd424c956f2395126600583f70bba17bc2c8904b11e50fde2f585dd07e6179465785e507ee002c1f983e91212164424c849c8bcb0fdc9a683e912110fde0a083f507e60fdc8e5449987ea007c1f986630c7e11f21fbc499001617940a083f522160fcc24d8671096e46bc00584df1306007c00b802501e6047c1d383bf07ee20e42a6839f12435044a2748bd8cc61b822f2c3f5028212dc8d783f3026611f4331895c89331aa41fb400b80160fde2f585dd07e632c40a083f5221509c62f585dd07e632ba005c14107ea58e445e800b0ce2137c4c185e5112a1fb41fb827105ca33ec145854d03f6126482e85930b5522f60a083f507e6472a2f2c74927f20e7c4844271801605041fa801707e6009407991ca801707ec9a4859307e658a433889e307ee0a2c2a684df130609c4260800b13e909c645e839f04e114f61fa83f318b61b1c2f243f789be260c0fd83f3132a165c1cf83e9124258a49a486710e9222543f683f507ee16ac2a691d718ae14f415e4935874e4c9a146c597274907ee0a083f503f60a3241cc8390d8e1b2c1f141fb89be133c0fd828b13061c7e25e84cb132a27c4300c5971db107ee2c2857f0c021cbc0fd4601999a0de41c085eb0bba24d4300871f0d19180649a8cdd199a15fc1fa801f002e0fcc25181371ade18042118cd28c030fcc6b283f51ada359c30080050282189c69d8d7100821aac915493599ba33342bf83f3027a24d467284a319be55ba672c5eb0bba1b443464cdf8afe42042488d22926b33342658cdd199a04f41f9857f0ce2128cab78379003e24d48c7820e926b0fcc66683f5126a265433c84cf13e133762c281412789334e0568934999b05047ca4cb7871232da4fec42f089238aa4d0c0e90939264e3ad85c48283050449ec4df13052476278816d2075245e1e28202921b15bc2e049038a9e16a2479c70124391ade2ad88f28bcb3f7c7f9842b1c950f7e1dc8882828305042f283f307be240cb1486b70d723eba1efc3e90bca165c0a0868f110616b41da83bb077220f448e890d122e40bc16d875d07bd24e671a8ccd1c81240e26785e482830fcc25e89392c5205041f484bd1312240a43cc10b10f1050625e85e50d1e22c426083e912420504350854d0b72243249cc9930bca1a24338893d113a40bc3a4839f127124f62cb85e50d1e1d5c1dd86a11279264e2f286710d1227f466986b70d72481c4d089930e9126862f286710d1227f466986b70d72481c445902d0bca1a3c2cb8757076a0eec35089a093270e541cf899299a7179434789090b2e0e7c3508749121a222c1dd930a999f1e9c10049e387e6278a666c4291cad332e1d983d299631a3424d4caf996232ba65bc005053d32d69ca9392926b33947e445e58bca17ac353821d1269233e4678916996700141c4837905a60a7a4fcc2d313f132c63469628995f17ac2ee83f32ade1a3424f49e38b22278a652c3a707b9328699289b893eb27d41fa83f31e5e3cfc2148f4c993f3b64484489b87e6226c79e493187d224c2644c3e9121922c61f488b098ff0fa44814c5b87ea0fcc62d8e45085231ce21b8e2c98b70fd41f98fd312ee3fb21f2c3e507a131661e2819d251127ee1fa83f70ad6168c4fd49f7ab1e4c1c28449eb8df63a924f1c0e70939271e1f9859101ce4e0a4e1c59101ce084a4d3c59126e526462158e0c8a3f227c3b995af0a3d) (ReplayFast.packedGroup 6 0x1a61aa83cc8077107c69b800506f20e1c034835f00760d4c164871d064225f45d8435380920e041c3835f06960de42c2857f0b120d841a9854300ea02b42b083dd217a1d8a1a9c35320890d8632687370b1216142a28049119e1934002873f06f215fc1c3929729820c7c0af8361224e18944b8848b11e518965cc8b9d172e1c344b7436180ea108405685e709a20fd4250403b9a6e107c034835f00761c741648d65087e35aa164c381070e0d2c5dd85850b1215146788bc680770e041c38d37083e01a41af834b000a0de419082c9177600ec6c38d5d066a33ba164c005083e01a469b838906f20e0480c90f500ea509c253829d05920d8402280ad0ac30f7426d876286c312f4002838706f20c842c2857f0b1225ec84f8bb7172e2e8443a8af686bf00141bc83871c320c7c1b0835f12f62ec480c919d0ac10d7e70c857f06c200141c38379063e1cf4380861306be010c251435f86f215fc038858507020d7a1b0c07106f216141c0857f00920d7e05683dd26121d8a034c41f1a6e22c445b85fd00d2386468d871d06be357c6a88cbd0c4a42dc0e990a524ae215c1e586550ec61334476435f9a0601a470c88b71a3632e431485fd216e074c18784ff0f6e429485a885706be4aec19b844508661c746d88dbd1b3e12242538f6d253e37620e6c71d1b8d01a668d8cf7116e340c66c85fd039a0cd4034917d23e6506c3de87bf088a429485a90b706c20f2c3b18d09252e133466348b1883e00142c2857f0b1224f44588d3d1a8a34e4314896112f6386466d833500d245f48f9941b207a34fc222843310aa3b9c6a08651094e12246a486ab1a8d25860028d3d1a7235144b08cdb039a0cd48984961800a352c6a28e190a0232ea458c41f0c9a34dc45889611c3225ec39b919d131635742808cbc90eb1a5443a498b883e18a469b88b112c224f4002838706f20c844c592bb1872215c42a90a5207a08ec11b8039073e19e4000825704b24d0c13686951cd61f1a4c5d019086601246d7913f03ba140466249618c9a35fc3e18737233a369c9308d95009244fc0e081dd1992495c1e585c10ec522c620f88b11a06258449e898999ee585466c496180ea16141c08961097a050c25382031a3610fc4c48d511b0a35e46708fe30c5201a494f885710aa429481e823904ae324c15482ad1f5a32aa4c4ccf719b218a40e6833524ea1efc81e90b510aa0d7c4c583110912375c94f8dd292c301d439f857f21ea01244b086410d4e260c88884a1027e02b24c1c2d50159258687a80490c9a1cdc1a98961247d259e6e084451b7122c620f90451a1e340c68d8cf710ee336220fcd371a3e1ca420f888f8d8e22da3e1cd7f06223712363c9831a0513766d783111af5107e68f841f09ba183c024840489bb347c69b8cfd0daa107c391872f0e5213742b0c38707020d3400283790642158430584fd1b0e35749e68ddc8c170e1c1c0834d1afe35649e68dc68ac30e1c1c0834d1af2354c9e68d9e89bb15fc31e8e8b27e2199430784a2883f347c69b8cfd0daa00141bc8387083e31d4637872f18fa13743948321190a0c4422c863d0cca183c27e8c7688b3321c63a8381070e31c41a693cc883f347c67e8d370daa1cbc26e8729083e12f4305845918f6111c21e91711b2911662bf869308b21582349c005070e0de4322c3211afe1f0c6e245618b1216142a08005070e0de419085611b0e140427e8cc11af2014c8ed456183aa00ec9b78ddd0ac236ba305c005070e0de419085850afe16246a28d4b1a9a111c30585411a82144437d8c348c1712f42bf8459a2e24a2c24d441f800a33cc36a84dd0e5e00cc305860f22e23e7c332841f0c8a343a20fc387070218f41a685890b0a150422c8bc717761c3420f8dc71b12357c458867383aa223a305c005070e0de439483210e5e1cfc339860b25161b1c8c4827d007641fc6ce46738daa1ca43978005070e0de419084dd13122654695803304460e041c383110c0e4a4c01d8967176e1ec48c486f7094e19cc0ea84fd0aa22a4c6cf8bb3109a4f948438d528ce737046e186730d2526566da8dbb09fa36424c5cd79062236724c4cd87007635fc6bc844118e9260e1888d2a92fb00146b18d3b062235ca4bdc00512f634f46a58313197525ee86c8311062a33024b8c0051a7632441418d6e8d8f1b1c346496f800a35341878cd08fff07cc3ff93bc809b19640264961827253ea2b0c061086a15824aec05f1ced25362c2857f0b12326421f8c94929308e42458c60927b00142fe85f91a9524c6a318449089636d247ed01b16150136026845a91e735b46b4842f1acd23b66ab84451ab1233e002838906f20a7424b8cb6916f001467948b1855216145d386d70965229e30c8e1c8f870c445d846ed87020e1c38188a68c2f002c2c7859d0226185c1c08379040620cc819820e8c2f002c266858f03ea16742c5861701da446431cc15920be0dc410746178b1e128424e9391228d16c62509391093914f62628e8489bf0e0c1ba831e80ab0154923926b249d137631c8f7f0cc9126605b919687eb002c06b962487e7002c06f917e8437034c0bf414182da1f0a00fd443003d04de005861727b903c60099132804b1bb4adb401f98a6154c569401795824f44561400b8016005c00f897b1299002e00b800b138e31fa005c02509be)) (q (ReplayFast.packedGroup 6 0x32e2164c005081235ec6a18daf1b623314164938e881324f4002911d10ae215485290cd0c9631bc63a90b718c909a669b803b000a0de41c391b904d20e26395832084d334dc20f803b06a609a4395821b000a343c6798d090d8e4982134c21b07020e1c02984050bae09a485f801b02ae425c392834e84d300140e08d0f19e650a4636404d86a6107c01d821b0c9a01346568381070e01cc0e681e12376090c47e404d84d201cc69b841f0076086c326804d0b7a15bc8df88fc809b0de41c083dd000a00ec69b872b009a09a40398353083e00ec10d864d07020e1c1c488fd237607321c4cd3700761cac002838706f20c84002838906f234dc3b186cd053e01cc01d8e2912e22e5a134cd370076086c0028379070e1cac190897d04d10d86687842f1a290d4e01d821b0b0a33f415d9408869313c481d4269883e32b45d8421b870e0e043248483278d0736908834f216501363638cf28077073401d822d0436387430c8005070e0de4190804d176208b470e8619111d086e0058353039a013401d822d083e1934002873f0e7a16142bf858904363504313836108120c1c22c86470be6210c2fa897b223a014c42a90cd23424f7c2078cdb18de016403382690692055c0ee8ca90222425222cc73d25aa1cda204c03b06a6086c2c480050b0a15fc6a08361083e0734026864d06f20e1c20487030a8230d46ff87368813002c01d83530436162400285850afe35041b0841f009a08b439f873d1a9a191c2f985f508110d86002850d0a22144c6a6948519b5086e0e6804d000a0de41c3821b252e0c7c5d8800b083e17f401d804d0e7a1cfc11681cd043618642f992970c8e0d4c1b090db1af60c3c662436192de362210dc00b083e00ec0e6822d0c9a1cfc39e821b0c2a17cc32387368437107c2fe803b06a60134326821b1b0636ac6e98627223a0c4442b8855214a433439b823b23420004676840f0a1a521210dc005070e0de4190841f0bfa00ec1a981cd009a0d8426e897b0c4e4474029885710aa217485290cd0efe08e48d08d03001608b41888f0d193a33bc642807d02ae0774015821b01550d86002838706f20c840268bb086a70734026841f000a0de41c38d451afe17f41a98da7223a215c85290b719924a5c3224353800a35140e6804d007608b41bc83871c3a186432241cd809a00ec20f800506a635146bf8d9506c211643be88570a964674674874f0399152e0028d450bfa4f4c6e34459800a145c6a24361800a35142fe854b1b4d0d4e026803b083e34dc1a988b70bfa0d846bc8d8f0c4e447442b885510ba4294866877f216e46847868cc319c6386463b43618bfa13f41b08561284236bc28b84588ac317f463c854ba23a215c28bd08928c10d861b08d0e88b3215c9e9871d1b610d8627f85fd0c4e447442b8855211243348d0845906c23a2c65f445986be33621b0d1ef19150d7e0ab81dd008a201a1a9c03b20c201342c4908727762d42026c03b083e013480c8353089610fc63b83611ac90d4e80c8d950886073628b8c7c809b107c01d8353039a08b4026835f1c3a18546e084590a2f0d846b54459800a35144988c7d094e00cc6e192930c46429c94f435f8c9a369c313842f1fa236d41af90a510ae4a7c6e1854b1ad50d7e6d3864d24c600146a285850afe162411c845919310136002844b086611140268d4318f2368c2448dab06be36b4311929f10ae429411c8c971d16359a1afc54b1acd0136222844b06be145c498804d1ad1145e253856119050d7e1168e1d0c2a112c1af8c810ac2259a1afc623088a112c002835f126231bc94f8857214a25221afc3610ac235a21a9cd7f224e0d7c22283610a2e35f20e6c22d039a35fc8938d87087e387430c8d78839b08b41a98433088a10fc30581cd0c42189470e8fe72031189630c86131b3118866dd90011b39182e21f8445086608b43058e1d0c421864a528dba8c43517487a460b80161cfc39e90191b5e36b430c90ee839b0d4c21980050c46073480c8daf1a864a5c662929f0593429c85b41cd86a6111416481cd045a38742b08dbb0c3243d22b0c51706c3418402690870486050c0d2876686a70b240e6822d000a35146e2835321ea40643248e1d094e184c6e18dc10c461aac333836110d6429411c894d08b33a2c6b5436180e61a6c15485cc86a7002c0028d450bfa08b4326873f0e7a186494b8e1d21de17cc6648fd11b86188485b86ab27810b26116844b086e110c6e28da7114e36520e6c22d18fa3214219843f18f2229c63b403b883e00141c48379070e00ec0e6893106a60d7c164845918de31f4642843f18ee4a5c244848b063e31946408c61054a0d8222cc00507120de42c2857f070e162422584431a8a37146ca92970912122c18f8cc91b820a9464c8361861e0a0c5cb435f9afe112c63a435398e2112c6ac42c9800a0e1c1bc86f506420e041648c6f18fa0c44219845918f246741a58c67066a2eb2164c005070e0de437a8321089610dc6a28da700661f0c949860b0f62467481e917d19d1073620f8005007634dc68182c91a8a356434986ed03990b260028c6d19ee33cc0ea94290dda17f46878d31233a262201dc03b1a6e33f436c841f219234dc20f8cfd00761b64367857f06a63864164849a86a7336467b8d0322a6348a164c0490afe128409f88690161) (q (ReplayFast.packedGroup 6 0x234405588c302da13944dc498d8eb64d52463c8c7131a24744cb48c78cf2269c45f9381118d2c2e0468ebd11c126d67028de50a06384a477c015004e06142ef85f10e0223bc4da89fb82da27aa4fbc58f236125ce090890d002a00742e0856d015625b44b2897311b20d6c0468e0293eb0bb415049f18b3a163c96f81f5121a005401385f1030a13ec10783790b15276e48689da93d3163425049c78d2a19e47de49138b364c7a194c56f0b1a0ca2472c22d003a009c11883bd138e244a12cc25911c922163d3902f1109244e11682311225278e1da89ad935a4c924edc8e12b5a234a4dcc9b913b63ac421e8eac93b710ac2188eae937337a46f384251bd51cfe046905a89df13bc28342599372096448788e10e7e009c00a817f02d63a724dcc8d90e7e57c24d6c8970ff221e239fc73f06ae236239fc96504b3005401382310456060418f40018bfa4aec12c8857000248e2368c015004648b4079454b861e42dc0e990ba85cf257c368822f046208ac2a58c8f1cc2323473382e712da0ef44d6838d120a0e8c4b2831129b10b9e368854b1cce04841e58e6505ce0f0c39f890512f34fa49cb473f8456398464785df002a08bc00e85f100461cfc4b283110e0239c22a5c1210bce177c1168015045e00742f882310456008c07981f512f2340c7718f05135a0b9c1e1854b069a1cfc10389651d3a0c54793871d1e5526b60fa89ac92f3048400a802301e616444dc896d12f233f44ed8933002a08bc00e8023078a067439f88d906b625924edc22d04620d2c1e2893292f3005401180f30b2226e44b6822d003a08c417382ef12f2276c4294979846208b41e1834d222a07d44bc83ab12ca0d6c46c89dba87a24ca4bcc703078641a49ba8d37007225e436c86d50a6614fc24049b983ea08b400a823104560ef41d383e1105a0d341a59069071633cc67b803918da108c13787231a3d1b46090822b0da2257c4e789ab1372258c1d382e712da26fcb1349cf843a24ca368c6d112bd271eae9834c937f0a0c77046d18da2030c00a80271356164444049b9818650dc4d546d193561b4406181f5045a08c40e080cb004e17c4115832b258a33cc2c889b9042237f41b8812302520d2c73e8ee7034a13ec94d49b9845a08c42c890e7042207741b8834a8da3030c9ae85df0be21c042f6822d046208ac77782831ed63c54346859121ce1b441088f5306e204a41a581dd1c2526b61de83a720d126ae4af80cd1209236e46980cd11b526964d28df71da6073c74c49a5934a37ac0e48eaa934b07140e18e24932b04bc9d085ac859b0b34a4e811093171684209940e9313167c436497d89a212824bdc5590b5d25c608691d492df0f1c085821692cf4e8409745c58b3a13342e247fb89ee06a42a240218042006c3fd49618aae326a144c0cd05124e5a4aec39526220f4a3b8c5970ee24c924a6c413057904de13982c720ce04dc14e494988aa1cda2e3c38f2b21134e26985c6927b0ed4340493182de27da47ec43d0ffd23ce019805f207e46a23e2d1650f8a4b0214ac2950d19027e052809f005523b68c0912c919f1c640d28ef6916f02ec025800a916340c42f0c3710421097e2f082fb0bc6175c12f4759a48e4b1c24f466d8cda19041644523876a16643ac8522914f3d5474881271c290f5e09583d70409223e1ff80ed0939185e26691d303ea16742c6856d0aca15bc01c86170b16458425a91d502ba0f14a6a4885a86a4fe40618671287521d627885950a3921b62c693228343065c0d083f48017002c81948698016499a421c00b2c1d1fee005962c8fbb002ca4b47c3801647fa3dfc00b29311ede0058f1e8ecf002ca56473f80165822376c00b29951b1e00593328d7f002caaf46938016307a348c00b28d1192e00595508c8f002c9cd464580164e1205cc00b01711896005946a8a43002c290462180165442305c00b29ed17ce00587fa8b0b002c8d1456180164462088c00b0221152e005920c8a27002ca3945118016515226ec00b2661097e005825e88b3002ca36441f80164ed2204c00b277d0e1e005916681c3002c070436180164c121aec00b11090d4e00591028593002c2f9402b801600aa137c62900be17f4019826f23520b2404a835724e24aea164c5fd22ad09be31485fd236909a602f92bf12b904ee09d94fa8437049c870403b82ae077c29894d500fe444c1e292a3218200ea04cc05124a5013603e8215068e425201dc1df242900e601d8d370e4a34dc01d804d083e086c01c8cfd070e0e041a6800506f21cac190893d013216f436c876319ee33cc6818d311a5612b41e582250c521b1c19b86e71a4e30ac1ae89ab0d2245b43ee409999ee1cac1c38381069a340c69583611a2a01ec2248c6d02723fa48c78cd922aa32e201cc41f009a00ec69b872b0e4a001401c83cb19ee33cc6818ca71a621b1c03286be80731cac49e8005070e0de419083810e4a0d3467b8cf31a06329c6988d2b044a18a43638065066e1b9c04c8c2513561ef481e8ec3214a45b442a87f1252608dc13786510f9200e4436421b809a00ec69b8cf71a061bb43928d30809b013467e41cd80d646ca026c3530076086c1c08387009a01cc32c81cd19ce0784741404d84d2013469b841f0076086c395897b0812527c1644409800a0e1c1bc831f03ca336455f8c6d0386) (ReplayFast.packedGroup 6 0x385463b84551e8e31848fc4c799e2e09a47b388511c2a3d8402f91a498ef09a47b38f1710a23854630860f147604a47398c75809e1012630c4230862111c7a38f610962415c89b91631ee214347638ea7225e3ca2428c06f027248ca134cf1704d239cc0278135092e3db435888511c2a01bc6308423015931860378f17026a013c31485fd0ca621548fc8c611e8d2146224826f1e5109a607a8d2d10a2385402f844902524fdc13448519e2e01bc09c804918ee490c23688511ec23d1c2178f290c5221dc8548c7498ef012478b813900de318263acea703ba3b1a638ce73092e3db2637c4a71ea931b62538f7098cf4a4c362c72d1ee90d7e31a806d06be1ef440491a90d8a1ee2632c5470a2a2f1a630c4570159317e27f8ea698b713f47ba4c578c4e3f0427f88551d4e43341c591a11d8d1ffe3ff91431ce622dc7534c1f80ee01ec28a4ba183a2072c75388b71d8d0c0e3898303069d2e6e0b785088a771cd429d873a8bc3086410b857b0bc10c4e18981cf15252e66009800f0375221e0a88339038a0642308c6370c22221a3dac60304721ed47c74b97876a165cad94b0b913a27ee3d3958e93e30a844f5d58d093d27461c983e690eb153c43a488f8b22223a4e2c00524a102660028098933f0e8caaa499d83ee41424bbc43b12ed0d061ab834084c7430c1314941800a4a6249dc00525010a561718294871701141c547fb8b461fea010c013004124de1de90c091c311dc8dc447f885e11fa11ec6090479210e00292648f870de465b471b8d06520213fc28304fd094611282508d6f07dc4e845f3a46217ca0b2c03f02c9191e1e186468d570ecc83546438756210a131c64304c518be31287c285870e14161460b82325732299c2310c1514be268923e87cb13042628bca87131684a9742ad87ca16aa14ac0e92a1d04f607482a0823f0eb435b400187960aa43548001023e511c1178d371a6a08c41c68f190796179c2ef85f105d61f741d689b8823f1aa469a8d370bda179c117823100020e3408f86a71ee5047e1168f030bda177c00e80230d520ab478c8e93023e04f47ab86ad052a3dba000c0010d2a0cfe795833f1ef208b4781833707120f141e1893a87130cfc7bc838913390cfe000822d1e0618bc2f385f1067e0cac38d852f0a6657a2297c52f12d90cfe000833f138a267a19fc33f0d561c644ce46ab800208b4781862f05520f1c1e183891ef214cc764852f066a2502297c0010d1e0ebc1b884a51ed252ec35786ab292a14bc48245338a1a14cc29f8f631e9201b496087c1101e103c29d84331ed10e26116870311c20f0c1e38940867f08b478185e7003a009c2f88963078e0f0c0df871b1d923de419f894080030e247b9838900020f64789400187120dc43b1817f000222fc49b8918800305fc2c7820f060e08ac776822d1dfe08c479283210e521cac38e8f651eba3dc419b8001084610fc94b8f3687130dc4118822b13e227ac3b1817f071217024f8c5ed0bce441a4f5cf190bda179c87b49e9a38e12d218bc35505e60c5a4f2c38f0a79276e05e808a93930ed48e448ed882623b24e3c563236127161e189c8933f279434a899e937f22fc3b149b9920a56b44b249b59d9e0f4a4d8c3b5118d265e11782311a4a349c1c6498d875224da4c2c08d089d25ce118822b233522fe45f890492b3139c4f448bf879622fc11593fb0dea0c940b093fe926f08c41158321130a0c7a487c55b0c6523d633895ca91df250c42348e5872a521c3a348e1a46a3de246dc3b111b30d544b448d39f1657ac7cb48d1a97e39bc3eac9bf1cc90dae4d6836b0fa9231e1c991ab2ab5230e44287f0858f08b411783c7058d22ce2cb8756915b09b434a8c0e9153156c47a47618ab616aa2e2c5ed0bbe4f8212cc0b304b20efc1e085ed0bce177c3ae91070d1a24dc4ac89c71275096667e82588b7f1d5c35685ac84b33c6412c895f0cf21d744c3425999f6096483442c782160b1a269c43b245509661d383a312be259448285ed0bbe08ac88b868d1e463baca5f83112529071e3b08f7c836b16342e2417f917e1d7c0da9355121a2364013801502fe177c2f8870113f625920dac4d3117e24342ef8015003a009c2f88259074e05fc0da856d0e0202ac4778405136a071c04688ac838f005401180f3004e05fc47088a911a6236cad041b5917e1d7c0da859f0b7d06d645f890d11ca134c00a8023117e09641d380f3004e24340bf801d045606d40e388e11152236c7308e5f061e399a12cc8bf0ebe243400a822f003a009c1188e1b1166230c0bf88c70afe16041c683c1036a071c12c48c791664bc445f48c3917e1d7c4f848b3921a005401388b3030a4c3a269c8bf0ebe27c445f875f074a386c2f385f11186231c459858d09a64b7c38d85e70bbe199439c48b3804e243400a817f117e1d7c70d85df003a17c411585650ada1c0447781bb080a02ac72889b5161622ca463c3a505c21a2473148c3917e0e94117822b05be03a414e48bf921a22fc47489b10bbe005401385f10e0206144fd48bf921a005401388bf030a269c48688bf12e6230c45448bf921a177c00a80270be205fc38089db13f6413448748ad917e22b40b489ea9187163c00a8027121a17040c2820f075a15b42b2854d118e230c45f898d1389230e00e85e70842177c00a8405134e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x229c763847f21be4ff20ddc487091600ec23280971e02021401880530276006c03e81ed1102060204bc6290076108c0188f2904de3c5c778822b03a206ec739828f049a3dd42fc91f12c2a215476390cd116e122c2118085114e43e404b8f4703aa114c7b041d18c5200ec21180310ef61dfc81e885d22fa47c47638f7502ae0934811831c837700bc02f8423277a4f3c0dd403d810200f20ddcf5508ca3d8209dcf17027644f47b8413b807a3d1c0dd8f6102763ca20ddc061007611947aa91b3251a074209dc03103aa50a4778861d248a4d6c7398f6d005e222201ec03b084634bc2288f55007a3dc431186af1e2e271477880330ea221743bf87651d220ae422d403da27a3c5a01dc03100a64a5c7ba85f91e5200ec70a92a11de200cc94990a510ae4c547b684f91ee204ec2e5911d0d6200f209dc437089200f66378f46807706ec018803b00a64c547b6803d047239cc7458f16807b00c402993151eda00ec852885709f23dc432c8f16807700c494b8f751e5217e478092a11de200ecb0a826f1d8e38540ee803c807700c409d92a11de23c0479492971eea074c70a843700663d1c949803b0f623b1c81e917c83a73c04018813b25423bc478b8053262a3db479481e3007a3b1c8be87bd214a08e4739813f016100f602984050bbe055c038803d005504ee3268031252e1cda01ec0531dfa410a018c03d1e8e074c2968ec700d6152c7948f1700623d9c753813b1eea4aa48aa8e151e02012432c91e71ee2050c8d98f548277074c01e8f471e5204ec0188f671d4e452470a92a1086e1b04a018ef083a700f47a38f29027600c47b38ea7084611b470a806103a514b6296854b80623d9c2fe81ba8a5b00f47a38f29027600c47b38ea7255246ec70a403d8276114c01e81bba5423bc201ec13b08a614b47948f1700623d9c753803d0bfa42dc85288570376385402491491eea19442a58ec722aa071478092c50c923e022a5d0c70906050c3208f550d5e3dc20ddc52d1e5200c47b3854b1e0206ec137454b9e523a9c0e780311ece42dc3d8879b0276114c95190611d8e143402e81510f420642296cf2902763c5c0188f671d4e34bc31386290c463d1c7808f7108a6271495190610cb20aec7788ec70a1a385484590b700ba070c0a8832b282d095e31382911e8d06ee0188f6700be10dc2248f471eaa12247b68257050606ea12bc0311ece3a9c01e824f106a1ec481e8257094e12a438f413b82763ca2148c6290c463c047b88081227904ee3348f4700623d9c7b0813b1c2a112c78b8ea705223bc413790a90a963c04311832b1ee20aec845429180623d9c7b0813b1c2a19a47a3844b1e2e3a9c69789c51e0218a4910877f10ba14b42e58f6d0d520a442448f550d5e44447b846699d4e3d8409d8e1500623d9c22580611e52074e87e86c082773d8409d8ef10cd23d1c0188f670c4e074c75390a91e5119a67b0813b1de23a9c01881d308ae3ca41878bb10e6e1bfc2a441d380923c5c0188f67084610cc2228f471eaa01d49bf413b9ec23c5c0188f67027610cc2228f470cae3d5209dcf6102763d1c22b92a082773c5ca038f6d0c3a01241258307049209f40188f671d4e04ec7aa8f290d62189c2fb8d2d03a6193c42b885510b6218c81e90cd216a19f48bd847f0cd23dc474890c31e0245941b1832d072a1f1209dc0311ece189c30e8f17248a39cc0248ea708d2050c09d8e5d015a3a447808071044a2b24763421ba1f23c020e8c5f718e106ee2458e7280633c5c2ee8030810710c410d403183763a443078ea71ec200c470a9425009211bc4278f471ee20fb4033862d0106122c23a81431ce63c040568037016e08940388ec70a2a05449204083a84a183c23791d880633d840dd8ea7006207440418e910c1e1ed436b848b08ce1af48b88e731ee23d1c21a927e8f6b3a440428f55114e111c3728f4722e21b547bc46e580b602443bd90cd21f249f478091591ee1020e7538f6103a200c40dd8e9100b602140418ec700fe01f47a38f01086a1b94453916a8dcb183c24584670d7a39cc93f8f7081073a9c7b081d1006206ec042818b03ce02147b086e5010618ec22a8a99251e111c7aa46e59d22016c042863d01024a3c7a38515114e10d48ca44ab810a3d8474888031ce6048c30180830a8e145431e8a0f251e051a0ddcea7037601bc03d80791c2a3d1c78080310bba3d8460f84350dca437c3dc41bb837617747b041bb9a5e06ec77886031e8e25047808ea7095638540188435250a1b969e78f288c07115495044ab90a23c5a0ddcea703763c04111d1791e2d06ee78b82231e8e115425884a91ee23d540dd81351ce61ed49458f6c84473c5c4288e15007a088c6978d3107da18d42358f55091639cc2568f711742457c21a8f611e5212247b68603050608e433388f30f62212419a86e51d8e12ac87590b09743073c794446b8c6a3c5c4288e15037610c495e4293a3f23d1a0ddcf1704d23d9c4288e150066017c6988c6118ee11542358f471ec24fb47638c791d4e014c0ab81bb0a1a453c3dc92c9065620440e090950f0208549de8e73052657040c041bb9e2e09a47b388511c2a00cc63b84551e8e11ac7b093ed1d8e318463c8ea702ae017c6978d3118f61dec9de80951ce607045d08293222606ec1e2906898f73c5c1348f6710a2) (ReplayFast.packedGroup 6 0xf404a80931ec23a9c0e0812100a2055c03385612b11019e02d8ef100623c0402f8085114e019c23886111e2d0176018821a80b7016c02e877d00c342240304081a1f23d1a033cf011ee21c7c9434061805e518479d405d80623c040178f3b00b600d49e7874f1ec23b1c89b8f4700623c0492e8c6680b700c4780805f005e3cec01a842b088210f47a38f611eaa44dc2548ec70e5a0cd47ba92930f6240f412a84a70e3d00f621586c0806318f40178f3b00623a9c01e8e1500ce01747788f1722f21b5c748805b1e52450c211842b088219947a38f610c1a54740408f751ea20c4a02ecf1700ba00f470a917910063a440918e7280bb019c030803d1c2a00bc79d80311d4e00fc31e8f1722f23a4402d808f0efa429479492791de24924238805c80cf019c78b40798ae207ba033c0311d4e00bc79d803d1c2a3d5421e80671e524b0c7788061007e45e44018e911ce6016c05b80910efa42243c183fb019e17440b240678446229a030c03d1c2a00c45d08ea6807b00bc79d80311d4e00fc31e8d2f108601cc778876b055200f473982231d2202dc0308f55024a3c5c32c8f7100ce03441418f6d27e2108c23184991e8d019e30487870f0a219c4008f8f03e63db421193f080c33c5c0178f3b24961834026c5031ee900f6021804d005e3cec03980311d4e13fc7b08477015e00c475381e9007a1b12026c02f1e7601cc0188ea7009a078402ec4ff1ec101364298f16807b00bc2818f3a807719647b840318c7a08b46978d310062143401d8e1511c201cca9f804523ba3d843b583c30a2a055c0ee838b068a00ac1ae8279071a03041039042807701347aa802f1e7634bc0428035087a00ec763805d007a3bc404c92af1e5201e47ba81c9114e181404892290ef900f601d8ec7009a3d54794802f1e7610f401a8087007900ee0268f550c7a08b4697815700fa52f4794809905523bc401d8f47226e3d840ea806104463a42030c02f1e7610f401a805b024e23f404a8e730ef6012c3c480fd005500ee697807d01323bc4794863d297a055c0178f3b009a3d5421e8035010a08b4203806111fa1ffc7398e91114e012c01d809308f61df40ef8806809b00bc79d806708e201347b040878f661d3a01dcf55024e03d40178f3b087a021405a40318c7a00bc79d8f290062385401d82231d22021c7aa88a7087a025c05aca3b029a0b749f882bb17963db43568f70812f00bc79d843d00b600d422d94bd1e8e3b1c0e49194810f00ec0334083a4923c5a033c63d1e2e00bc79d86d70cca18347ba8f7909fa1cbc7b0403b80763d1c22f8f61005e3cec026c4fd007b3dd43948f78807700c470a8061084600bc79d8d2f007a01e486180991ee23bc4316803b081d00f60188423007a00c470a806108463ca40178f3b08e23d8420588110f0213f47868f75255e3bc201ece1500c200bc79d8035114e464c0494031845a01cc022876b055200c470c81570716108c231802b024204047a380b51d22019c3c6840a806301cc3b5863d2a7e0f0c69788431de23b1c937834f0062108c2318f4700d600bc79d840b0077145c4044031808a08b4039863d2a7e0c0401583830ed60f0c6978d3123ce0e1c98e402f9a5e00c4029802f1c2a00f47a3803b1ece183c8b1846f1ec24a5c7ba804d1e0218f4421847500e61734a9f8ef11eaa3ca40578e1924de233c188842d0a2a30d2026c03100763d9c8b18f61005e3854237803d1e8e093c03686351c323b1c28a8f1710a20d9438f84111e52204419a825a807700bc70a803b08d200f40438f17009a206c780404d8076020c407885d009a3bc42fe84232575021e0268ef1007a3d1c0178e15007611a47aa8f170bfa00c413481391e020e2c32c8ec7039a3dc2041c02f1c2a00ec2348f5508da3d84211803d1e8e189c01891a108fe3b1c748838b02723c5a026c03b084600f47a38627005e38542368f61009a3b1c8d0880f10ba11a47aa92011eda503478b404d8c3a00bc70a803b084600f47a386270062014c6978d3102ae01c40ee90ad016a020c78080a90492092c891812106a60c641c68347009a524474882a91015020e0178e15007600c40ab81dd21423dd42fc8071084600f43dd8f46807b00bc70a942508ae00ec7b3402f807a3d9c04b8ef1005e180c7a3402f806200f47b380971de23ca4697805302763b1c49d8f0100be08948b18f6103aa08ac0b08d2d07da10d40418e91116e002c73980b5005e021c3b4867325921df43bd850f0f0640f48b28333065a055495084671eaa04a406780d1073a09b41b74083812e3bc401e8f671a5e00c4029813b1d8e24ec780863522c63d8421a887b1ee218dc78b8803251e39cc7aa802f010504ee018803d1ece458c7b080971de23ca40ea80851a5e062c0f6813b1e8e4fbc780809900f212ac78b413b807a3d9c04b86031de1025e018803d1ece183c029809728463d1a04bc031007a3d9c8b18f61086a01842038033012e3b1c28a81cb291d025e09d8f01006200f47b391631ec210d4019808500fa3ca40ea80971eea4a5c23382231d22229c3728f16827700c401e8f670c1e014c09d8f5508ce101209dc033006200f47b391631ec24fb431a8ec701063a4403b846a812f181c0198f0d06224aca01ec0971e0200f47a3803b084602140dd8f55027601e403e8f291d22)) (q (ReplayFast.packedGroup 6 0xf4c33887f11cc656e41d6890480bb0004117822b04b201741d29023053e030c482867112e90176000822f0456461c12c403d8756581201dd393196a40342218e4a800300ec031805d000225b200ec0e70b22169408688b08003261c00e85ed0bbe00044b182d50079018e01d805d003a17b42ef82df130e00f64af868d28f100ee00e803b00c60b544b68963076600f4338895d12d900f6074822f0456018401e82a480c700ec02e801d0bda177c3468061137e25b2030c4d101ce54ca01dc05d003a17b42ef82d905be0f6c1ec934d130e257c4b1868d0076241433c839f04da25f49fc80c3223d017600e82e505c60b74118822b12c6257c4b683b3072224cc02e87ef11160f3ca2395f306e23b7419086f5169d017649985a5003a0b744b182e312be09b4172896d07220174030899b12d5018649995f30039017600e810d126501362cb80228083169425c403f83ea0eb4834403b8afe16048344023898a3b6200ec03f003a1d74499803f003a0f040fb82e1117200540118d3720d20e9c0204031a5de4c9200ec96d007e0e5400e82d7204624144b183b326da00c4a64401d803a0e5401d88b905ce25ac1d883d312ba1fbc3f8902d0ce208b478183950456257c026833d18c501060798040803b00744bf403b803a25fc4b68395139222e401f86d90d9e1b0c36a86a90442130403083b51d864fec319895d0fde01743c789050bbe0054b1484050556153c454803b0df626ea030c8b909820e5401f86d50d52088413e83b512ba0f4c9b687ef00bb40b42ff85970eae318c315866705361b9c43088631092215c1f783f10c9e34743f2401d803a22fc9a0803e803b251400e858f007e167c0308992803b017401f88b9123223a400a801d004e13ac05589d7011a0604ac0406189b200fa02ed32b007f00fc4c3405b8d1e0aaa026cd331de64b6c7b7403f807e013402e805b0ec605fc45f898d1231017e875858a80bb013401f805b12da34dc69a85e70bbe17c41188001067e1f744dc405ba0460136177803f807e0e9400a8023074e03cc1ed88b9008326ac73a403f807e17b42f389cf0d4e258c34a8996807f0f04499403d875226e201dc3ab02f21b449ae40358b3e13944c9403182c21bd44b989b8805f158c895402d80623d9c0178f3b005a110c70a843b1eaa10a47a380351de2195c78b40359e5200b4211802f1e7600c47b3843b1eaa10a47a3805f087e3d842218e15006a07840f18ec71d4e42dc3d8903d24ea3c0402d8f16806b3ca40168423005e3cec0188f6708763d542148f4700be110c70a8075087e3d8478b805b02863c048c780ab1d4e004c85b87b1207a49d47638531095243b2016c031005e00b479d8e15006a3d9c3778031005e3c5c02e8f3b23ee3d9a016cf17005e3cec0188f670bf600f47b6804d1eaa1ac401d865309a641e442a802d007e0104739903d1d4e3bc409f828f049a3dd41c584fd1d8e3ca47b0917d03c648f4780403b80623d9c314862300763c02026c04d00623d9c01780611e7500f6a038ef100c63dc432c8f01007a00bc79d804d00ce3dd427e8f6108c20202033c6b9005e3cec309907704fa41fa031c02f1e76501c778804100623d9c2fd8623245600c47b3802f1e7601343578f5500c311cc0a1845d1ec2315c7a3404d805e3cec0188f670bf601847a3804d0caa0a4478b404d805e3cec0268e15006a00c43778f6680c300bc79d804d1c2a00c48a68f6680bf00c47b3862318d9017601882571ecd013602e804d1e0201cc8c28ea7005e3cec2818f750e563de202ecf6100ba00bc79d8c651c32317a02ecf17009a3c04830951700e608b40178f3b1d16116c351805b1ec2317c0228e19005605642a2405b9d16116c35182b7210e0cac32482a71d2241842868073045a00c47b391b90a623a9c763815100c63ca49e381c506020644015879d008e429485b8ef0809b0134778805b1eda501c78b405b809a3bc40188f670c5200bc79d85fb00b6194c42b90890e8239cc02e8f471d1204fc78b405d805e3cec0188f670c5217ec8fd805b809a3bc402380311ece00bc79d86b11e2e3d5432b814304863d1c056805b21121d04739828f1dd248c4122405b80da20248d3404d80623d9c0308857005e489479d403d805e3cec01892271ecd00c60268ea700ba3bc402d803d1c2a00c4780802f1e763ca42ee8f6100be118c7a3887706be3b1a02fc0311e023ca40268ea700b600f470a8e1925063b1a026c0311e020174778805b007a38540178f3b1e5249e427f87b11ec2433423b804d0101017601e8e1500ba3d8493b8ec708ee016c0188f0125063ca202ec05f00ba3a9a02fc02f09fe3cea02ec02f1e764abc62d405b807a38540178f3b0bba3d842138f4708723d5431d8f170286492c91b860d008a1c82026c02f1e7600f470a8075230a1cb40268ea6807b3ca40188f0100be00bc79d803500b600f43e0877f101e4f3c04a8f6103923b1c89b808080b7016c778802f1e76108c215843d1e8e3d5431d8082807b00c4780805f005e3cec01a803d0ffa20143c093cf012a3d840e48ec7226e0a4a01ec0311e0200bc79d8035007a3b1c42283fa807b00bc79d803d1e8e016c77891371ec213f47ba92af18bd00f602d8ef1045600c4780805f005e3cec01a88372582459476382a9065601744088781279e) (q (ReplayFast.packedGroup 6 0xae627b81a902ea47aa14dc2b9061a0ae448d82b71252165c148892507d60fc41f683ef242e16ac1b6883b108219fc3408901205a2054347870328be2354afe891f068a242c990892f053613548d74345924a24042d183eb07da0a6c08e91910a82363423284b685730adc494859712020a4449283f107de24f490b8387057223541c5835912220b1c48a42b98b46067c7728cd506722452148c29112020ae41a2957112290d162cc83f107da0d12082c5e101ff041407f802a85230ae41fa8595204648c4ae7840107d60fb420482910df6341468b8d0b1a521864955440993660fec49f440187e20fbc2d58347242e211c4c7836d0ff20ac21fdc3c101f90fd615b9231068e27021f9d507042d0cfe1e38099042d0a461f583f107de1bec14842b98572235415b88fb0b2a0fc41f6833f0e0657e43b9883f056e16ac47d433f856e23ec19f82b711f60fac1f883ed0e1a239c1a388e307560fcc0c58875104e207c283850502c21bd498d43f385f60d3c1e288d6867f16541f883ed2bf20cfc3b9836d26ed0f6e6d289491b250e1e1ca8386859b0b3490b438b871e0d6c1c3c3f107de0ab41b6921686cb1d8c3a242b9856e0ae449482b706ca2334b0283ab123a27021b2c50d056e0fac1f882cd01160d944e0881d02da141a15cc2b90a1a0b3615b83eb07da345c6858e811a090ae61b2883b19350ade0da875f065a0b3415b83f107da27644ee8551057223ac2cc894725d6272c1a2c3b90e1a146c3b9937685730b3419689dd068a246c15b89d90aa20ae21b2c3f107de16643f24345865a0b344ee82b713b215441f583f106ca0d14413881f0a0d0d1619682cd13ba166415b89d90aa20fc41f6851d128e062c0c7859f06890d962c782cd02c205b4a3389b2867f0fc41f6833e86bf163c8924345922e272a19ac4e722090cb62b285c086331d7c2e1430d915e246ca228900859b0c641948319061a0b34196890109b616349c68334859b136c2c6938d065a262488287250a9a00b41668333924a1c34199433592a216640f88292861b0c642c684e7061a153488288d6861b0c6419a88ff065a2354273858d271a23dc0f883eb07e20fb41f785990fce1f4c18688210ee6228c47385070a3a146c849816f03161c0c46f926f11c50cd618c858d0eb64bda196c58f25ea0074b0283ab068e24fa18cc319063b1d6c7be43198b820d1448688d7068a0adc4a5835f0a9a0cb42ce890d056e130c0468335063a205c0618795025e03d4266909d048a0c647044345865a0d7c48685c1056e0d8410d854d056e0d14261836511aa237c1bcc39307660dbe46183d286cb1534266858d011a0c74061909d23c2434c70443618b1a07dc2ce9451023a514c12286a520da14dc01c858a86bf243445588b504364134457435da8a6471c122432d921a0adc4f7895b04360cb42ae88fe868f0fac1f893250df6435a1a2c91f059a23c219fc26925590cd61f583ed011a1132196c32d125d0cceaf98914865b0b3447f431d811a0fac1f68131089a204c3c84319809201d4055431382e20602186c3f107de166497192d885cf0d6446342cd87d60fc40b589ed2ab50b2633886da858f0bec4cc423588260af411a951509ea13dc35d95df023e100405a42b987d60fc40b589ed28b10ade2b685c0854f029c0a3429b88262492149c3f107de250c2bc4291a5c21f9a141c2fb2a0a021c944428185023f942158ffe8503110c21b8fd884df4c94573426987de0fc43e8425f899a43a212dc3a1211d09662ad9325207622542ba82578fda1d8203dc07b20ad09562cf8191040509362d28591016a09341c083790406002c107424d83ea18e42c5424ba8b2156c415424987222722122c4cd0969090e3fb87ed0fde40b41da85970b7e257211cc395139108c6386893c845f167426684b2845b08b40b6816f14e508b6592816b157d08ae099863e8003000445b409f8002027a0d0c0010341088e000866c8443000412f421b8002185a103c00107e507ce00083f48017000400541e3800221a20efc00126e1074e000864283a3000431741cd80021efa0e5c0010f6d06ee00086ec83230004363418180021afa0bfc0010d250596000869082ab0004325413b8002191a092c0010c8902e600080b8823f000431241118002148207ec0010c4103ce00086b681c300042f940cf8002161205ac0010ac102660008110812f0004289409380021442047c00109b9021e00084588107000420f408180021022039c00101c101b6000836080cf0004164402b800200aa031c20b041a0dc402ec57b040500fe1dd9036804f12fc76c40159f1258441924001800208c4499805d12da01b445c8cfd002a241403183b1076625ac4b182e7133a26e200ac00100ba25b403688b919fa00541d783b1007e019a00ac0152046257a00ac05d12da0e541e987ef000208ac7708f1919f224cc00a822f004e09f403987e304da0a044b18f11078e1714166407380da22e4173896b000208b477a832d1e0901b602e896d12660004117822b058e01b44b183b300e6241408f895f04da0ac467c87f1205e581407383ab0faa0c344b2407380ba25b44998001058e258c1d9806380ba25b4000822b00c6257c1588ee112ba1fc41418cce80db0004117822b07220e4c4af811f1209019e173896a80c70e54000822b12ba) (ReplayFast.packedGroup 6 0x165c767438b921e2cd2003cbcd000e08745a9400796a62a6c51e8459000e0e2c81183eb098a30f4ad68b4287d7165c2d6883d0f4e0fac014844c87d730f49748b428717001c51e84590eba0b841c5859707d612f4260843908aa107c60d445587762f1c33186e30dc219c4347925527f110e620f8b3a87d7165c2d6883d0f4e11341dd88830d1e5522003ca3d07820fac22a8439074e001a22ac45f098a2ff221cc59708a90fae1e0875d07d61d7451e84590b2e117425e84c108ce10e45ec83bb08c9119e2cb8b1b161a119c59d445d8b2e28f42d6883d0f4e11749cb92e917c111762cb85ad107a40bc9928b2688b30f0422e84c508d211642cb9023168611beab9846b907a1d82234c45d098a0f042348bfd0b2e118c22a446988ba130425e875d1cf611a458d8bd91836165ca6c8663274a1bd42a6873a88d311a42cb83bb08ca4e5ca6c93a50f4a1bd42a6902d259e1cd2232c59707422fd4331846488d32cec586859708cf0eec331839f08cb1d84164c83b107a40b481787570e921a3c164445d87821174231c8a1017111761e08afd08ba1164b01883b205a2f3c1328ba888b31d7422c445f97b200a45fe445d8b2e4e8c5ce445985c223e222ac02308722d0a229c8991079114617d9358889b2c6c9748c068873156c9d2441f8d123a3a20ac5970ec1103e5b58909172510262cb8b6100462e4a12ac8bd141a24da05dc58f1d96083c02583c504aa02ec8b0405d8fb2412c9ae81790afa03640bf805d06f6057c0c0440183723aea1fac01309f50fce3af81b487e357fc44a40d1876a409c9904037806e03421f7c88527b10fb606d817e8487090c74643eb874e34dcae043db874227221d7c265068b40b41a2407b80f61b6a1c3c66320ad0db69fd90170a0218ca1a2c3a10f4a20ec4458eb886671d749a7430d82e207a216dc2db222d0ade1218ec281930b4c064426985c21d7490c4003800607c41f783f1081e165c3e9889504d21ebc9d9883d07423ae2148c3b900b509a6001840f03e20fc41f785970af1085638a871100cd08262d2810d09a212e2076c393076a0f4c4fd87f080070adc00180ed12a905d62c884e303ea16844c5888f0b16040c08484f70055049e2d181f50996262c2c5888f09ee02d2076c2b7000624a407690e7056e000c49480ed05220584104837d024e27040bc817502fa23ec0aa8553042a27cc06080828413058415b80030412278449480ed024e27041d5817902ea05f410888fb0af640c418680ff1199082600182b7125203b41e08fb5210215ec818885902c20adc0018929024e270408981ba81db0adc0018929052203b40b0820904d2278418b89f30aa623ec825812713810c5e1e085a307ea28e2134c2b7000609a447d8003056e0a442a989f30b4624a418680e7119909a615b8003125203b4104816107d60fc482589c10b4a3b944e986fb0a161de418b40ed856e000c49482910a9a164407680db041e519c1b983711382049c0b688fb02fe19dc134430d856e000c04589c108120daa134d5cf01b60a4c0bf83f28007000c19989250b2a2404134892f061a13141a285ad107640b413292d91216531c48a433380062404134892f061a13141a294f128be242c48d83b31dbd0c3600188af04d224bc1f883ed06da2494480830d043a0ccc48589710d2a062c291436d80060d14afb890084d3000c14882690ab2247a134c003052209a42a7892484d3000c26a8345052215341f68413119e24542cb83b900b622744808269033e08d46d941658cc61ce40b28e8e868b000c46a855b05210a6e20e829381b603b4015412787d60fc437d932521aa142a001c2910536153c4a8800313ba02461d383c1000f20cc2d2824d2061000e093855b11ee23241e5859707d615644f380a70526341415b80070006174c2e783ed1a1634cc63484550ec6024468e86a910bd049e1f583ed068a342c682855b11ee15644f3845108ae344463481271946573c1264347882a02021a2c59705250a6e14d82910a9a15641a3945f033e4ea49d783af068a0db420989b713b2236c4e6436d8b2e0fc41f683ef0a8e1c0c3aa889d1a161f421b4c0bb03ce541c021802a868f1564918894b0b2e0d1c4459325127d0d1e1f883ed07de0d1a103c17915f24d7410381a30136079a14dc2910ab60a6a02dc05b0ead0d1e3f284131a150b361fe811e85370a4414d88ab2c0a4d341d588eb11c60ed446b93af11b2239a14dc54d11ae165c1f883ef2046237401188ff053616b441d87e51a663444369875d230623aa14dc4bd098223c44c5888f049b044c126429185220a6c20782cd06d20db446b836d0b464ebc473838711d60f0442c83470172238a1c3c3b90b2e0fc41f683ef242e1a041c38d171a160ce42988cd486db165c1f883ef242e15ac68b4369859a165c1f883ef0872485c1b686810e064d341b485ab107a40bc3a386f5108220541f583ed083e100445a95fd1296159c1ed441f82c2107a21cc347059a165c1f583f107da0fbc90b85ab1082205431989b30756581446095fd13b2159c2098da4859b165c1f883ef059a48c41a389bc883f0fac1f8884b0b55103e15b898088130adc1ad835511f63b944e944018b460fac1f68a3907823ed405d820303c6013c79885311e590fd6000820287171d741709206868b067c2b5817903d1)))) (q (q (ReplayFast.packedGroup 6 0x15862b08a2a824f1644093405185460a8402883528af30d6c37945638ab228b21e8c299289e211c3fc83b5072a0f422b0ca2911b6289a1e8c3d1146e280a2aec94311491546340893d077229722a5c57d24d914ee347867e8a6f0e0ca3a452d848252e4a6645238d161a0c03344fd89fa00aa290c3b510f114764b385ae8a370014aa745179c8a25dc6398fd2817f0eec05f45158ec6137ca674513816a13dc8cf82bc8a23197433080668a1f106c38a854684b305b412c450b8b5e4e840984281850224e2282c5d70e0113f61a980c089f31cd439c860d0cc913ce2c48ff9007113be27a95b50a8913960d2926e80d30e3c03440eb8346139206cc0d901d5023e04781d10cbe187a275c41d0a8d13960cc802a861b066418644dd8ad200ac04f9378898715ac0f44499a7520dec9d5819f02260604189936a88bb15ac22e8663236e1ce438a84d5082607441fe8478846b135411a445d83da07a402294fa889b006c21040eb81d600aa1b6c5ff08990c662b7831885671cd429d888d0e750aa634a826d181e222a03dc2a9121a01ea154c2a907960aca154ca3d05661174159839506da0aa451e84990b2e0ed429e895d26da0f4c3f7902d0bfe318c3ab86e70c56199c34d886b129e11da24cc21d06d90cfe19f858302e247921b6c36d056628f422ec08b2bb630ea1b6c2b3072a01ec263836d08ba4db41e98597093248c41df44999d9e2bba1b6ca3d06da0ed418e84c286db09f476187f1205e5494ae59023076a0db424c44d9875a579a263c7632905130e1ca83d309860fae1ca83ea89870e541e987ef205a4db437a8b0d0492165c3aa84c10e061fd459d44998fde40b42ff86a91636248c2cb87550eae1b9c34c8697089b12648bd43bf8df62dd216dc2932105057e06c857d030205fc0af42b38566113416d83be88130e947e343bf979a28f41df821d08110efe1df83a505a656a4652859715de226441e85ad098a2e4a226c2b3043a2e1a159c2b307da2f0a207c7a7098d0fb65a9875d2ad239ec2268afc863b1694ae78591049a47541f688b085070ea40fb82fb033a0f149d694b1039a0a0a159c31d081e0acc51e440f80f6103c51e808b18760f0407e95cf2b5a2d02226d5ad1765103e51e8bcf098a00a45d4431d98a6113451e42c3878204b407e42b3881e2e42096c17701d63ed203dc07b000e04b41598ab5043a2a22159ce8d15121fc4442821b14e901ee003812d05660c741618b61076a0ac43f8902f06ba2e4c47a84cd0b3a54bc350875b09d601ec117435d876a44ea18ec007025a408c1f78afc85870874159c12d000e0b0c18e82b316d63b0c3f8888509850ace26c8e8d06f21fbc3e68b6104da16741d984e50b1a13ac1ae803915de105c0fa80c32862162c355868f0ce20acc24d80f5080a12d42ed91c7003613ea26cc59f076613942c6930d043615b44ae867109361284774804f2236134e4f49452863b0b0c096831d08ba2e4c89d8b60863b0b0c51e8007063a30845ec947b0987086c58d431d858604b4003837904360ecc586913b16850b0e003831d058512de33e849990ca12621fac3f508090b0e003812d0586408c1f78b1a858704b400383790586001c09684cd096e19c4a9a8aee896f3a3481587f0858704b40038379000e04b41d9859d0b1a0f2c10d8e8d0fe240bca9295cb0dea19c4a1d80ef135a0b0c5934003800651c2128c00304a112ae001876e8933000c3f4447f800620ba23bc00322d911d600185d488e7000c40c447180062122234c275032111761d98b6a825b04b400383f315a104b622e812c88cb02348844417a8764c5484e435d8b3a003cb11835c84d30e94134415d8072467a096c12d000e105c0ae445f8dfa1bfc08f4417970e13942c68b350b3e07dc994856d0a9a00e4a2c816b0f521ebc410889727f20916338849b0b160fe4277415d970e001c51e812d166a3154232859f03ee16342668361023a5144a298245082e51ec5f7845f018603bc06e8975005619c40ae849b22ee0ff4233c73d0249119651e8b3518aa51ec5f7859f0b1a117c06180ef286a25d43d78671112e474437a95ad185e0b0e16183a90b3e07dc232858b14620c8a232c2ed0f85117ea1d86712a9a4fe2096c12d08bb0fcc00344598ebe548a096c12d170d0e2e1d580ba825b086c003c12d000e28f46298add0116278c61d412d800e2d4c51e838b025a2b4415b8adf08b253d455a4459856e2b7c1ca83b31d1a25743f787f10ce240b4817859713921d5c25e84c10d1e46bc56b85910936198c99284570db6276c560412d921e04b222ac7f70fda10520b1c55b124104b651e838b000e2d4c09694f518aa408c0268bee825b001c51e812d18aa13140b1874d112a1fb4a2185ae82c7001c1c5902317dd04b60038c1516a60e2c2d28a3d0b2e0eec0b1839f0b22133c09684c1189a223c22a8c2f264a222c81687570d1e09349cc44558b221154338944312411156267849b07fa510c3b0867f0d1e198c8d782c90a9202f2096c5ad110620f4420868f205e1e4c9cc874901ea19c4a45812c82c7581c5f7400d80061b9c37c8819105e20c4006870f09e6058a226cc15121231521c5c00716a60e2c5688a75089a087455a444d8b2e10e61ca8ecf1d190e2e003838b121e165ca2c87a7107a510c2d5441fa72e1e9c41e841487d7) (ReplayFast.packedGroup 6 0xec343953d03a112561b580ce88bb466429b423da14a08f2028c0510a9a18ca0e8c5a103a2047c20d80be80a300ec2d384c700a20d0e215953d092a0d0a215c6ff0cbe1cea028c5a70076129c263805108560ff634485a1057a133c04792a1080a4104296951f25cd01463448af92a7a0ea40cf93a927560ff4261837b29e6117438a817b271200ac03380dd0e361b0c02844a9833e4eac0e684c2894f00ec08e84a9096202f425344b1857a02c2254c11d0b4e1d8c253cf630532165c1da84cb0aba016a251c3b10766293224ac71503a10d0e39a87390dfe196c0e8408faa7a0ea42d0808f0a1e1a7c20d908d033e068c25991910d9a1b641a143eb816202f2088d53d07d6023c12086ff08063e2408843fd833e0ff42a3442b875208fc077817b0a290ff620e842a87d7143c0e8411d823a0bde1c983eb05ed0fde2ac8b8e86a713141fb411d91de04720a8d45b108d04760a89023023a580c26282cd857a2bca08ec1512046580c25e84c5057a262c08e8b1f076a165c02d90251d19054681182cd02a21304576415182a216ba166c3950b4600ec8118597076a16b429e84c1059a53d458c87611d1a29cc9fd87ef15f21bd481694dd0eae02d4a8d42cd967e13044bd42a18d1e4e720f3cb712b1e2baa0a8c55915d9048e077849e817f133c259403b817e00ec8118123099e0af47ab82a103ce05442b585591ec50a86260835307f9048e05f803b20460af4091815103ce0b343478495076a156433f4123807602fc15e84cf2046048c2b582cd0d1e0a841fe84c10ab2401a150d0230b2e0ed444187570cfe130444e902d205e0a842809524859b133c34485a109721c6c36d81190cbe0854215412383063d5c0918ea8857b159c16641e78306506475440bf8076408c0f380bf057a160a24aca552b5a287215ec56b059a133c15e83fd098215647a542cd899e168420982cc857b0af42608353872a0ed42cb89b515d90af6267856b23061b5478540bf83ce15ac01d9023033e08d415e841d08561c0c38c80bf02a215642a840bf8076079c2b5819f057a107421587190e0608d43b690230b2e0d4c1fe84c10b5a02fca20442b8d12067c2b592fd0a960a5c077943287fb2cccad68c2c86a700ec0f38597076a133c3448353072a0ff43819027265d0ff60cf856b2252152c39b84f525aa126a15ec4cf0d12168425a91af057a046408986c309ee0ff401543538ad6067c28787230cbe44a427a81d083cf079c2a683530c662dc412c8a8486a7079c3929023030600ec2d08689099e0d4c25a91af0232044c36183fd0106557401543fd81de27c21a9c7250b4214c420d841d040608641bd811309de4dac251802a85db3cfc7a68429086e3cbc0248e0883cf00ec2d081e708261354166c6632b8e11e4166956083cf408c01d81e70b010b462ac822c85431e94445901f264a2c92116c55b150d079e2678e0103063a8c7a58123898208b2035c199034603ac1a995bc8077079c209812300d6233c01d8560824701ac0f384130ad6067c09141e7a3fa01ac2b5803b20463d8c2ac8151943e56b452b403b80d615ac01d4115822a0544214899082a33d0c2218e06822b3cb479984371c0900ee08a806b0b42408c287803b2b8e150c29184f702a2061c0f4415181de0544a7541238b42150c27b95c70a1e01ac0aa857d0a4603bc1fe94eb278610aa01dc1150a1e47f403585a12046104c20e803903ce00ec16892fd06d61c442918123091e3d5c26084c5187256b459f41239cea048c74984a92bc6127c7ab92a102520a844c18e168247048c78c8e1713060bb2168c18729fa13f201dc06b23fa04540f384130072107428785a129e20a5c3fd836b0e321c4488684a7091e12549d584b10e36019c16894fb00760bb44698bba894f143c20e82970ff61c4429194f10826129c24f84a92755129e95089f4852f02d427e41e78a1e03bc0f3871109463d8c0a88e751d263cf40918e17008a0a5a1fed4f107fa3be2251c52301de12a4258849f08571c6c201806687fb0dc41be904683cf03bc2d0854b0a8a079c27a84030a46019c25084a70e3504568fe806b034606641fe80eb09fa0454a4143fd80d647f421583fd09960ffc052847a87fb408c035819f23fa03bc73a842b1e9234dc69a8f63034a168425187030a72162c1fe8f3d084e165ca24875515da2dcc81c8b84894747f421585a12b8e13e428282b2885714fc209841b09f10ff6243804929263d5a1b5c1f913bd079e2a58545094613d429141518092014c0f3406b80d6159c0a841938ab62a320a8c06b082616842d390232b8e060c3b18f631d5213fc79e83fd0e0214047bb406ba046060c2d3852706d60cac81181830b4e14342df8719005a1d8c754822d09823d5c2158ec902a2170c7a4806b0c6220343cf819286d7408c0c185a706d6149ea0c87631d510dae01c90230306169c2d0850d0b7e1d8c1b58f571d5234d4116842b1d92170c7a485c51ef21c9c2938f690b1610a42438f3c8b8b01ac318880d0f3e221c79545c39a6a00e429584a9091e3a4c73a81232a4510ae69a80390a6214a47a484871e7a10aca9145bfa046060c2d387631ec63aa42ac822c8b03060c2c045859f5a4f0a2c1ca152b5a289a2c0c29928323a8a27ec4fd01ba00aa1b5c4c1098a30e46258c5106d62b6a2bfc2770545)) (q (ReplayFast.packedGroup 6 0x506816805a820b0d6c1c782ac81ff135ca8140df8752048a02bc4d700ae1c5447640d38b460ae408280df01a603fc0418218820b168c15c8141020a020c07f812e82830eac0be820a825f40c41be80c081e71764111403b81e61e8c01d4123a05e048a079c03b025e07ec079412f80761d740794123a602103a08ec6950b71045625f802881e7408c0128597148228cc1d78a1680af104c8a284130b42540c02b91810565023e075808e815309744fc4095a7ea52e2035c55f1309015e20990b8804b00ec05492dd007602a41d280251c3654da012c03b2046009402b856b015202cc2b3806b0a9a193417085a1097a0fac2d7830510821e4c40a87750d6a1a3c5d3808d08ca113c07a934680d700942b58567007602a402b80b301620b84393872d0a1a0f947e68e4b1f224044426900e80af015c267803b00ae0b8405486890dc5015e054803b074a386c0128567012a00ec054856b204602c4a9b83e500d615342d783eb107a21043d3879301e6015c07a812f060a02341258afa81e700942b382aa80af00e42d081f70782182c10f8531035214a414b848f090e08fc02b828102c2515c57d4095815200942b383e51ead01ae012856b0ace02a481180b10a9a060c15f82c1028202346f740258076009405480b2804b048c4c580f5007602a408a811d0cba0094209842305c2408c1d283d900d6386c0f1406b8996104c042898b2bc6588c2d095c70cba148c21182e1074a0f2c10a84a500d60a3c079406b83820214286806b1be207ac0c3830706c61f6c3f090cd0efe102c04a80331f0508564c59623047a50ac14f857d27ea01aa0f1d5891e563c0c7a4915d1d910096a9b94bd0e320ef445e802482530d1402d411d824600ec08a82e10826132c4c5848101ea0472091c03b022a0b84155411580760f0405483a507c103ce70b8e7502523d5a054c03b0f4600ec3ae80a90ace0aac1e88113023200ec1e085a303ee02a42b380390e5e1cac2b5854d0eba408c05893af0406078c9b185290a6206a41f283eb0b5e21043ba80f3235e12342438115058208fca5c84c281e71a3c25690910d6a1acc77d82ed0bee1eea054c03b0f4600ec3ae834301ea02a4079811d810a0f62079c123068602a4209811d00761d741d2956109961204391865d053e0852054c03b0246517c2d1811d06860e9420981192b8e03cc11595e501520a7402482770a22132c23c40f3878203ca08ec03b0eba0d0c07a83fd010a0474a2f83d98b2e26542628b56823b0d0c1fe806f00760f6409183a52bca02a4b118049008a07dc9d7811d2bbe558208ec7290e46198432e8325023a44b21fec03b07b20d0c09180f388261684ae395610996542c24083ff0e461974896942b09e6148c2be84f700ee03cc2c243eb9602092c54f43d1947200ea1a1c98b024700ec3d1803b0eba048ca2f82ab87ca0aaa091c12300761d741f28343095a0f940588e011c163d746fd8ba7011a0c121a1ce011e950c160148a90824700ec3ae830528be0d0c01d875d060a0f442d0923f096a17642f480750a92088c09180ac87a307b40f78de30346066402584fc860b00ec51c80b10eba0c141a1c4bd05550c161f28a7b1e3a3d2c0ea8e08860746dc62342c18ee22ec215fca931c021dc215dc55915650ace9dc86a6847b1cd439c860d04790aae5a4802916ad0a7e7d6807709d509062888480847b168439c8541225a106c33240258e321cd439c860d0e02178c01294bd060508562f486a70a4615fa0d9c25d0366462a0e8c2ab0071072e12c8a7e823b13d418294b100cd0446845872f0e4618f4af68546811f15a44a6408988321202028c40708f500ee08884a702220224047805114ca408c50e803b2a7a047453184bf0ab2092c7b1856b141502260478111007654f402883a92046143410e8d3703a215342b58567039616bc7ab883d0f4e02c411b8e17042a1c9c3968f2b005a3ddc4268f03011218f47c48321064a148ca70845c842b54f410a81250e3652ec0338489083604545c2421587520904345861f091651ba0e8c03b0222023c10e8d371a6a414c028953d023a0acc37f81250e360854033802d0e7218f491a8b7a823b558408e812482230144811829f143a00ec08883a1149e54f404781d1099e08f432f854d0b2e0eec16485aa853f04440478051099e0af47ab84c1178108f60478343007508de59c945915a90446a41808fa3fa129c01d91fd046e02f457c953d0ad6023c02483fd03a2067c2eb8110846f47f415e91fd07d600ea0e5c4c50982314208ec273075209f42fa82410d160a7c26182a501ba08da028c051096200eca9e8d371a6a414c08e85a1039612c469b8d35047a014401d953d20a609cc08e83a9053e0a8c12080dd024a0b0211bcef3084634dc69a83070a1a0afc15d87671e0610647a487b91012429411b423d80a212c401d953d1a6e34d4829811d0b4208f40e5c68b0a46049420d9561097612cc1e881cb091215ac2dd423d896234dc69a8051007654f4829811d047a090414781250d460b0211ec03b00a209cc26184b11a6e34d4829811d075209f477982a501ba08f4160c2c12ac20f42160c27309862be401580cf059d08f62d08d371a6a0c1c28682c1057e0aec3b38f0300b210747a484b50c6a10442458809047a3cf2261c3a920b112c602891fd094f) (q (ReplayFast.packedGroup 6 0x25c40ca819b09a212d40f984b9054e471a20ac025072a169408683b309a212e43478e7f07a50f3e347957680bb165c0f54025856e009420a805d079e2f4c462821e88ab55c460043cf882a009402e8a4b076a1e3c18e8b1280bb0f3c141805d14a2128c22a405d879e0a0c02e821f0b2a11dc58f848d982212261a292d8879f0f3c5288bdd246225e458f43cf88ee290c1e7807b0912318c96c870318b22932244c3b5205a57421e7c597076a290c0cf856b079e574223bc3b50b2e4db44ae8ec304721bd42ff87ef098240b43ab8c630cce1c0c31586e70d361fd443589a308ed11561ca821f0b2a0f9c9b693750aaa1bd4381870d04561fd452f4415882a0f3410f4415804a115420a8e8d0b2e0c740f58a1a890f0af403d4455804a105422a8be520420c74595445588aa0c740124455879606f466587f70fda1fc43d387ef205a0ecc1e581bd08aa4db40c4c597031111561e5895d0472165c3ab8671097a13043478b250cc657ea20ac0250796169ca17841500f60f361ca83cd199510562cb83b3033e15ac1ca8ccb0fde0f3e816875718c61a3c38191290a96162419bd53d0ad6067c0fb850f2aee02040e685132b4650ca012c2b700490c161828e8c853703d4abb42238d1e55820d5c4cf016a0a6c9cc84b50d0a088a012c0250b4e0cdc0d58ac515720b1c7468007079b1fdc1b1c7ed27a106ae2d381ab155a0b1c4628006835706ac50381510b4e0b1c1b141ab87660e542d38e8d0fde1fdc81687ed035627242608abf057a0d8e9e8800683572574338936d0dea0f141e585a7058e08ac00385951d0e12f43ab8c630d1e1c0cafd92890356430219bc33714660cdc01283cd06c60ed42cb83950b4e001c10f8bd304920f4c25e84c10fde050460243cd8b4e0b1c00383638aae0ed42ca82fc866f00942d38e8d0fee1fb44b093af000d00960128337159a2ae41db8e8d0fde40b450983950b4e165c96c87571392001c34784c12ac22b6a19bc025079e2efa012c025072a169c19b8a09139218cc2608ac7057a153c0034337804a2e8c22a8e8c822316541d8839506b20d8a012c025079e2a42012c3b1004a0f3c1e6833726da18cc37a854d02222a3a19bc21f06631c349ba411187620e542d38e8d04da1fbc81692d918c6001c381833706621cdc39a87e30daa04446a743cd87620e541e585a728ca0f3447286710fde1fdc37a902d0fda165c3ab92d90b5a1a3c003821f097a54f4afd865f0cb6019c337838306ea52ca1e7c45520390a6e2c885a3016a50cc14d84b4804b169c0128c0118562aec74687f70fda258400382bd184e157c31940258796169c0128763158a0f3c1f2821f05d635da012c5a7082a0d645568a071d1a1fbc81692d9090e00940034415872a0f343f787f7205a1fb496c821f082a121e2d38a0715464b64124800709820af455f43cf87620e542d38a5b158a0d641e787f10fee1e9c3f68961000e087c5f293970ab62cac2d78127098230e223dc4e901d21a244f5829488af13b49cf424789d2091a051d5ef01462f12185c1972b49028e05195db0616115c3b182d5181230fc34a83b301d20e54068895d1ee6164c33885d909a2043423cc4b524d215240a344578616087405195db17c630241d9913b187d0c2eaed8b768613134498e8419028d09fe136867906160c2413f92b882eb16440ba40a3976a2f142748395076a25a40518a9d08ae039c2c880612b9e12748f086cb0d9e10142b8830288af2bfcad583d286174d5c185874b050d028e22b8bc4813b028c04e802a8597043c09282ca88e7159c02bc10d00ad11a605393da8637166418d445d86d607ca22bc35b1769085e0868216881f043c2d0840e889f09b401f80f510e2566c25e937c82eb05d44e1440f8a5e162c27a812481e704342d284d1097203cc25a417581ce13440ba85b082ff05fc050840e822f029c08b4423872a0d5498941b385aa09cc0d94419821200aa0bfd44712e20df40ca819b02fe01cc98e4411834a550a207c971021a06540cd840d80e60512205c00b03d906ce14581b28137026c0154079814e01e2153c4d7054d09d613a931c87ff41bc99043fd87420e7c53543f1a1462a521f5c6fb12610f962ab83b903f5099e96c818f04cd0f662ab84f112c220f440f8507107e098441d88251fea1c0c384928908fe062c4078875081a07621e8c3bb1fea1fac382870906850c6e0c7870d031908ae1d481f7078a0bec98d9575064252c49c4822b010e0c6a1c8c08d1c2d0d8e2ab82ac83670f1c0d943438f2e11ca18dc46924350c4e1d4845084cf1c344144191822606420fdc70d0d0106ce085826712dd06ae32d94bc82771c641e181f5075607ec17d953d24de06cc8b48067035604eca8294af00560c8413c822a860b570c3f842f5898a4e8a176c53f0a621cc2160c3c321e50afe1c88ae481ff043c07f40318ab200c214fc567053d0aee0f887ad272d0ace26283f10e99003600682f509550aae0a087a4853f1c642f54297874a0b7c993428f8856047a144c25916f10a061d0839b15cd09de2ad82ba8497169c2ad933e80d71304035423d82ee0c4a079c5e901e508ae18d851a806b163401a42218aa6247210fc03b00f5085622b91de83f70f0c110402582420092001c5ff000507ae1d08ece83c70e7414440e183ea03820bec39301a1) (ReplayFast.packedGroup 6 0x1c3444f8773113a40bc01d807b0752474437a943f29ba062c299805881972424622870d0a9e3fd202bc06b00ae2914532916f04c9015e1dd859712122fcc13693972746015c3d284bd098231148168c5125b2016c03d4015804a010403585a5002a00ec1d4828300f6032c52e870d25b2227444f902f0ee64744a1f86f50316537410c8533039a0c8a065c6a9008f153c1254015877607c401280cb148a0e741368119017a12a403d85a51dca297496c889d205e1e645a782f10dea005402380fd06e20c8c0b981dd02a9046652284a900f6153c254807b04da0e742d283bb03e23b9452e870d25b2227444f87990ee613c4a1f95f903160cbc19d840704323e3416280be81970eec08c807b019602f41d081a7010a0642065c11900f60eec06581a78b2e153c1a2868125b21c0c62c8be681970eec2cb93970542032a08cc3bb033e15ac1d08119046a02f401c808503222fb426088bb11061c0c347854b066d06461dd9397019a1e941eb902d01ea0f3c45941198ad6067c287953d15f210ac08f806705360204337817b03de011c26f40cb84da4e8ca7681e2818b15542d4406b80d648c4049956928be0a0c23b889d205e0fec0bd94dd047e03bc37a94770ce21d0a049d5692a4101ae9188a1d012600ec1418b35165a4b6445187ed018a0a0c59692d9113e1dcc386806a818b2cd42cb8b39098a240a035c5a509e2153ca1f95f90316101c10180bf08be01aa049c597161209b407b839f1672133c02b8b2d09522cd496c870d113a227c8178773169e1d2437a867100d603f40bd8e6d18460c92035c4a9166a0dec1b8943f031655d402cc32302e6055202bc3bb05f64eb462c943d01ea1c0c1278755206a0aba020c02500ae0164a228041007a29c2020c03d0b2e010459c8265113a228c81787ed0e9a2c24074806b166a155c2d484bd097e2ccc08685a501e651f423c406b807a165c035855b0b5101ae59c84bf08e62cca020c041007a2cd42ab859709e2099c0498b2c8083168c274806b021a010425a86c3083a25c40a581a903e501aea9e85a309d2043402084b508be047c4b8865f05d9016602b802500d601645388a0b0196031456a40cb81ee408c55340c599fe02e400d85a5099e055412681b080b301ac0d38cff032204640d5400d8186032c06280c10056016400641ab80f6155c1dd867f0d1e06aa129c3bb0aae19fc34b8ff50e0a1bd437c931b02c20f620d5ccff049a55da0c8c06b034e164467f85a70ec60644003803b05720bac6bb855b1f6e0eec0fb867f0d1e02d412941918356155c67f83e5077624247fa867f177e1c0c34783c52182486c0c88316853702d4abb41ab94ca099444e902f20461d3452241a7877628744848b39034e0af45998327011a130433f851d0d1e0a6a0d3ca1d12122ce42d283bb166a155c1f28ff50cfe2cb4381868f078a430422d80be823354f415c80f98b4606aa035c06b057629a207bc67906a501ae1e084630232285ca9e82c701ee1d742ad85a30776165c15e84cf0cfe16ac3478841017e2054203841b01021b6c326806b15f503de2ad803b0a1a0eec2cb85ab107620f4816902f04ca1d544598bbf125a2c4438587070d1e1a5c1cf8b4f2ac224842ff8b3f08ea0234260851d0a1603dc07c80cb0019046603d85570776069c3ae85a70b4a19fc340868f0e0655dc05f8119070e1ce439982ab0ae5069e03d85570776165c1d183c10b5620ec41e902d0f9a40bc3aa88b308ee1c0c34782fb218222f40d3824f062e03d405a95750dea0d9a18bc5a5097212ec26590fe85770f042314211878226a49d341298b2220b418b821080af04a401283bb00ae55a427485a700821a3c33f801f057a0c9a02bc3bb288a169c26880410d1e19fc2a6801f00ae0c9a155c663099e1bf422f91af068e1b6a125c3bb0cfe3fd434b86990e0a165c9d282378b2e16ac41e902f0cfe07c41d089210e8e089c1b64129804a0aec09483bb0b2e07f403d854f0cfe3fd42d586950e1a20f43d38237074655cc2288acc825300ec2cb8129068a09942378aaa82530eec2cb81290b564e9433f883d0d2a1e9c3008a1282530eec2cb824b0532132c094424b8b2e4e8c25e83bb0b2e24249cb82ab04950aee15d84ab07761aa40f8807b0742153c64d867f1fea248441e86970d321c1425344ab80f6153c1e8c3bb04da0e740f88c9b0cfe3fd4490883b107a211c34b870d0cf61f8c3d3822707a2054c82742bb804a165c01d82c7057a0aec255846f154912ae1d083bb0b2e1aa40f88e010cfe3fd42d589210d2e1a64383883d094f40bc11387470bfe12da15dc2bd058e0eec2cb803b04da129c15d93a508de282215dc39d0a9a0c9c14c83a30eba0aeca6c842b05e21bd4a5944a78b4a165c15e826d073a0eec0f88e010cfe3fd42d5868f10764e643e687e301ea559a252c4c12745128e347820880830434020441581d21a248718294842f165c23740df81be20f20d6d2d9155d0096012819b082a009425181ad021a169426884b90d1e0ed433f41ad8ab61292049c10d2aee1a7422f85a509d212d41e282fb042e1b740d381ad0cc607cc04987370e66118405e40938126534404344a58a9e2ad2251c415004a168c08684d10972262c34783b504ee19fa247c3c52a9511de1328bbf25b22d0a153c4e91845066e08685a52bee))))) (q (q (q (ReplayFast.packedGroup 6 0xc7ca718b7e8127134404d4041899e168405f9431083600ce0409432800705d40148007000600cc065886f15f20e8c04984d10082026e16f80e9029e09d4050809a80830eec2cb80b116ca2bcc5c7826d073e07c42ac80408163099408e889d2b86069a019c03b0ad648c4019875d085654f42d084cf057a04ac08f96232af602fc202841b0102127a019d231007615ac04a803313165584abd95a70bb24f0c2be912d05d20e8c05983dd0e3a0deca5940338ac624241fb40018ad200cc27180a708d2053400081ec80d72bcc1598a14801b0654579400382ea00a400380030eba0034172806b05a254f427480b10d1e16e2058c6df0dc2196c040400d8eba0e8c2cb800d07c20dec07b85ab1ec620f42b3935915da02c453383911429003600680f7857a0b42006c591074616e434785a1099e0af4a1885b10425000e001934d0b2e003408e8265113a40bc3a683a303ba0b7c091855b14cd0036546846f15e5000e01d8003001a02562cb811d145e2d949d28af2800700ec2c88cff000600360c981dd01ee534a001c597007604747fa85b90b56255c5468a2f16ca18ac3478697107a21041cf902f0f2624842d095610e8e19c433d8039171e1bd4373800308ea0dac260808d10fa04c44ca870f018603d404a800c8313156c53a40618b220184073931682eb00a4003817500f62e1c1ca83b31d1a25749b687f10fee19c43d387ed00c20624577417989d203a41718469082905d60c88007005206f415e817502f23a3402ec55900ba2bb20d3c55916bd05e674687f70fda513a0bac2bd0072133c2d081f507561644b03817506d63a343fb87ed289e15342b181e302f2069c10985350526541c25a41e3845a0774260824883bb156c53e41bdaa7a168426782bd0b2e00e45c283bb0ab216ac33f883d0d1e1e9c81780bf083602040de8aeb07420814a2b91d10186058437a962f093d06f626785a10b2205d4ad841ad87ce274415f4191800e06445c98191000e06b20d8c01f023906b615b8b86835700544ae4191800e2d5c01482430321069e57c83ab0b2233fc0bc821301b60a4c07584ea832b1d345724191800e06440144175875605d20c8c19115d6165c1d74191807a00ec5158b5d098a0acc33c839f0ab221cc1118b8482fb165c0be417b8b4213449b4416581d211a2095c4cf0ad654f4147923e82070e8c0bc8333291a3ed2065c56b040d02e63a684bf25dd024e0538033131615a40bd8103081500ce2b4892a8053001c5a44025898a092200ac67100c1001e003819b000e005401280291806292ca2f8c070b2a00cc97c8c0b098a16b441d902d25b21152019c025002a001c0148c0328be301c1e08a4b17a600cc58993970f4a1ebc81688970e9a302c3ae955506e6551c96c8c008067005401280070052300c1e08333025500a601483c128be01ec2ca8093050600cc52684f10a9e4b64386851e806700cc04982832ad2517c03d8595091a00cca2f807b0b2a13142d6883d01260e8c12d93590ce20e0c26183fa806755a4a2f807b0b2a48c450c8b1f098a024c1418b150bca4b62014d231149e2c5c2cb802917ae0a0c10f8489181900a601193a3274a30642608c130a9e0af460a4007804a00540038029288a300a014d4450195001e00a8007149602e460584c5155a165c76c8bd32046087c74a8b12800f00a405c80150746001c5028ab90b2e13140488a6d28f616b4550883b107a087c81684510359001e1d185a702ca29440198a430076408c0038a1912c20f9441e8451149900ce3a6888b205a00cc10b8a1880670e8c094803300f64b6452641658122059410f859508de2bd20b2c55b02c905ce58f804d1605059610b8b1f05662c0a065cab1007a085c58b40b9802a00a4ab48aad0b2e02442378b128067084405c4029802a00945d24015802a066c0144015805251140148015004a165c55e801d08de2c8a014c015146a00a401d801502ca01ec01989090a9e032a019c0330052009400a8165058624246194165805200ec00a802525f230bc3549023008e2c8a014c029002a28d2014c03302ca517c00a807b0b2a05cc0958155005213145db4029a74600a45f2412b85d204aa0b9c5a5006605941e0875d002a40c4101819507f6133c0898f5709822ec42b88663013e4eda0b2c033002a00945ef817302ca30ca0b9c597098a4e8c18e8b2282cb00540128bdf0b2e00cc18e8b23272e4e8c3d384c1107a30b415e93d1185d055658280231655032e1258b2a8067005401280330122032a095c3c1194904662d2845b04c602fa065ca93042e2bda035c56702c900ce52a8abd0066087c2ab806b18660994262912080d7155c354824b2c0e2c8a019ca5517be00cc07b8c32806729545ef8abd0066107c5914033957a2f7c26785a504da0eec4d781f70b2206f40358c2f0aae258433f8681124220f4420868f0d2e1a6438286710cf61f243c9957708e2128407a87b101860a140958033047501ae2678abd0b2e0af4616832700720234260867f0b16265434780f524150166262854f04e1015e41c8760808316ac41d94e510790056020819b004a010403580152ad2015c04983fb29ba1bd452092e504c9015e1e0936528be01ecab4890901260a0c1fd94dd0e3a00b43868bbe802b0104012801500ae00ec03d828300d6032c5328a5d04ca) (ReplayFast.packedGroup 6 0xc0038029008e0f345ae4047808e0c1c02e8003000e00a4437817516c9011e183805d000e011c0918b5c808f0c1c02e800714460c1c002805d0006001c014890916ca040c0238ae481632bcc0118a1480bb0174918800480d7153c5c9405d843a01ac02e8ae514464d145ae80bd0d52165c1da83450eae4cbc31580b30a9e02c40d340b38b2e2b941a28757074216ac490883d0cce40bc05986f7046d02f610e8a23268a2d7415b8b6480bb01ac10e805d017a28549a280c0817b017406b80f7017a03fc2d540bd873a087441e87a7205e08047d980b30e92030c0b086f50ce202f207fc593267103de06b839d00ba01ac10e85b72b7628aa06bc39d00ba01ac10e80f7268a18cc06b8b8a81ef0e7451780d78cf22482065c597076a06b205ec2a706490176035821d000a017450a854f0ab24d145778aed15d6029c1da913b01ae2bca02ec0bd00d608742a7855914424d140588b8500ba3b0a058c00505ba4d1405380cb0b2e2e1c1da83450eae1a3c05885ee819703dc00240bd843a01ac2a6854f0ab2032c9a280ff017a2e1402e963281ff165c5c381eb2c6502f600280a72a7a03fc26b8413017a542a065c54f000a28bc2b18a3d0b2e032c1a28ed9145212f414840d78cc6035a07bc663014e035e2098456817b12043078124814b156415e8b3280d7048410e800500d602940d380bd0b6e153c5b28b61098a032c5ad822307bd029610e80d70b6e02940268af2814b048406b85b700d6153410e800528f650e4338854f0ab209ec03d8b8f2a7a2be405284cb0826090206bc12100d6087406b85970a9e15640118aef059a2bb206bc121272e1e9c2a785590fe201ecb1985970046033e5c582bd1709032e38c84e4817b087457282f716b901ae10e80bd15ca01ac2db80c18c662baa05ec28d043a2d1a052c0a5019e262a059d1d1169e2b92058c5a7017a1d8a002c097000a0ea4183808704e64a740028307010e025c16a85a72a02001418380c9010d025e0028307010e169c06480b1012e473c78d8d348163032c1838087000a032410f809b0a9e2a141188a8281370014183808704e60ea404d929d043e155c16b91cf0192032c31980b28137001418380870192169c3b194ef000a0c1c04380c90196026c2ca8557079202ca04dc005043e0c1c043800505aa169c06495008113153c03d40058112026c06580050a9e2a2204dc0890162032c07b4089800a02c418380870b6e032c3198a84800b156c0b180b10196026c5a385970b5620f48178b4f0dea18cc065922f075607d42cb85ab10762094183808701122dec1e182fb027600145c382790376097499a90c10316226a044c0cb245e05842cb85ab107e0984183808706560ee406b8681026e021404480c101ce0b742748107029102260428a2b031a02345c2866309c2159c044409b82c6165c2d5883d0f4e032c319809a820f041c0dd416381620c1c2db8086826f27540ed41318c5640bc8e886e7022340bc1d093f923a2089c3f185ff0cce0d0a058c1b1075607d40658307010e02c4917816102c62a345c58193072a04dc2cb8b930b56044441e8bbf103e0f0c17d938b0dea001413c81bb04ba4cd4860818b0e0604c209bc0cb151a0c1c043813b026e2e0a0b1c0cb0162058c15b8a8482c7032c2cb81630ec104de1ac8f868163032c5ab81b1269a032c0588a7d009a2802058c1b1019604dc058896102c720f48178190826f4d3467f859101960c1c043813b02c6288c5ad84c507be1a3c2d09561007204dc1b59527059e00aa0d8c0cb03622a3406581b1042e2bca0d8c0cb037a06c453e8a8907fa19e42a7892083630c1c04380cb037a299c53e947b0b2e280401381b1150d06f6065859702c611bc5724163873e19e40b14101836229ca06bc0b3170d030613c810101ae030204ec4e3013a05340a7810703e506c6087898a832b2d5c0c8c74d168d06362c88efd03a505460e4927a826f168424a400585f60b0400283208217042c1e381f705aa09cc1d483e901d24c6409b40cb860e0874043c0870196000c00381510eba0e8c70d93d1107640b496c8a8282a3001c0148003010e05420bac54f023905469e8883b205a424c54641318b2a20ec412818c810f032c003802900060e8c098935305f60ef41d1850d12c220ec41e9359205a0544043909315e5021e17d9389077a0e8c0fa92592962021c12a415192c220f4817883b205a424c4ab8b6504a62d3a098c0cb000e00a400181510eba4be44b0883d205e14342ab85a707ca2d6c5a78ff50dea1c0c098415182a2155c08e415187ca2e0a065c0cb0247231400140cb8196001c54240cb8196000c0148007024504c6399812b8e6a198c2b9412392c2211c3fc8e8d02462d744b0883d205e0e7c3a48671169e1bd440f85570b2a11bc2788aeb07561644059931b02c2133ca26849a8197000c0148007019604ac1e68ad50a1a169c0d8412b824605444b04123a0463a5457540cb800600a400380cb150a29f41828a8c8197258441e8847205e1fe47468b8b0e9a2d72059c3e516f5026e5ae860115d5000e0ba809b00060fb204dc029000e05d4001809a81634d3403d409b972601ec9a6809b16c20e8c5c9807b15de0b7c091889d04c9026e1d1807b269a2bbc1d081f104da41c433c888b112622543e58777050e515c11981612426)) (q (ReplayFast.packedGroup 6 0xdf407482a30ce24d7c9fc88950fda0a7404980132606000c2ca80c48023066c00080cb05c600445c582d516ce165c990889d205e4c945b880030a9e033a008c06d0726000406582d505c60ed41e987f70fda03b400893d10005032e00080cb000205fc03680e5000203dc00180df27a103962cb806d087256b40144011802200a206ac2df02c900460088b7902fa2dc2067c0ff171501b6000817900d9027e3448295013e03a443f406d8002035416f83a500da000406a80cf074a0b7cad48af2819f035400083a505be033c036c06d01ca082c096814502e2009420c40eb81d6550a067c00101aa045418383a505be56a406782df050203a4132924d25fe2272067c00101aa0b7c08a81030b2e03a423480cf1631045606a81030052000400882df01d211a408a8aec8207000406a83a526bd023e27b808e81ab000481180d503362baa06ac2b715e60adc06a95f32bee2efc0348b42819703a426880ca81ab000400882b715e5033e25f803081970b548e040b98b32099a058d4f50231027e23d8246813b136c17f409b874e04a204ac10902f5021e145848e80bb00a460440598382026a013c307010d000e1838002804b035413a40118366001a000c0cb0022009c012921d0ae21d7400686630606186c37a8001079607041cf874711222084243854f09e23f3c80a8f8524ae1422013c025004e004400080a50ae228845ab8059061a014202cc07b0b2e0162028d5cf2106036c26e4027800202940068583004e56b4058402795ce009c5bc4011814a00442ac8b50804f165c17a4011804a0004052800d00220e9c01383330eba0ef4965809509e201449e88f2b1de620f4188830f2ac501469e8883b0e2e2dba013c0250002004402e800d0ad61dc4013805109823d2c84184911eb619e45db40278b2e009a02ec001014a003403d80bd00b901461598c38804f296c0138a5680230094008875d0002014404ac07b0ad63d8a028c001014a00342ca93d1107a1e9c02893a52b1e289a028d3d1107a40bc052800d04dd00463b8800d00020042025c155143500462cb8a3515ee0bd45db4001804a21bc012934d014a2d5c0528025012a012c02880010ab204940538079001a550c0cc81870022027c0b781f101720b6404e40b9872e2d345a4933d077209fa04fc0a515c50256052804b072e000408188950eee222c81680250b2e01842ac854f0732049406180ce80c3153c577404b80020094052800d16f22b9c1ce85590a9e2dcc5ba80a700f2045c0cc81870b2e012c33c806100520b642344001804a21bc012934d000101462b58411034a1c641de940b01420c2c3ef4001812a0e5c0288025014a0004a73819516ae2d341548b4880030b6400081250b2e02e45ab409580a20094052800d16f20a040818597111602e48168b73023a0b640004051804a4d3402840618d2a113a028c02510de01441cb8061004a02940068597013e049403c8571014e05840f68197030e012c081888b205a0254067cb9308d24c8416c8b6a813f02940678051814a00345738b7500ba0e74278810300f2138c2b880a7111622440b081ed104a2084283818b07f2014443a4061814a0034030805d072e049408188911042027c2ba859515de0efc5cd4125ab5a2bb2067c597013f027c0678b93024705bc04a40cf8b2e02e204fc02715e501765ba8b7900ba2dca030c0790ae2029cafa81ed02ae06fa026c597013d00fe05e8b78804b00940528b5d001a029401f80250b2e013451580cf00c1044606793d080c31aa45b885ad098202f403040cf907a40bc9928b70809b033c0528025009a2e2a012c0a5007e00940678111001a2d641c793d10b2e0ed4a27853d00f6069c15e8b6482230094052883d205e00349928b58804b576c067803f014a003401282390c6613042a7848716e5033e01f80a5144100965bc8025144d027e1da82ac80c3033c03d403f807e58141ba89a702e2573c07384d1263a0c2404f8060820700343a687470df62de201fc0a5007e040c00680f6820f563c0144103814a2bac01fc03f019702945a3403f814a00fc08183b50f1e288201fc103007e029400695ad16b100fe06580f50206041cad683b5072607c4014859704da3a3480b803f0fde1fc434c902d0f9a1f8c63182af067a1bac0a98110823b2de41328028820f043c0654103814a2b9400683b505621fc4817826e8163165c05840ff823a2d9a065c0cb014a003407f40cb819602940838103014a563c3d387f1076a0ac45a341038a9e15640814107801a153c2ac8b7513162dca081caed13162bba07fcaeb01ef56b45b840cb814a032a06bd4f5000d030626283da80c7004c0bb836900c502ce772819d016615ec0bb92b50419029618e80a481673b940ce833e814b029410e95ad000d0296059821d000e066c060945f162e28744848b39014a1dc2060c21d000e066c044c0890ee102f648393d081670874aed800680d34b648128068812b153c1a4405d8b2a009a023c21d000d00360068047060e017400180070052153c2ca8307000a16ac42387f91d1a0f449188aea801b011c183805d0006001c0148005012a21bc2a792310b2a16ac41e902f07a2003204ac30700ba000c2a7800524620c1c02e80030b2a16ac41d902d0746011c0038029012a4b643ae83d11c362ba2023c30700ba) (q (ReplayFast.packedGroup 6 0xbd45514059804600a45138b790182079a01fcc2514a603046154023ab5a1dc42ad87710046000c014800700b20222011d5ad0b2e00fc3b880990a9e087c03d8023057a156c014855914e5008e2ad802914d6008c53c4099807e00a412c89fe8113153c0c4405b87721c3426288ba80b315640804031800e00c410f404d83ee0f0c13983a518ba0e3407780dd06020264054802a80630b4c1d28453193500a60188029009a016200cc1f50d420062026c2590053016c07f80290242001c026807b29ea0014094404d80b6001ca7a80ff009901b600280c480b7001c811805b005203fc03684c5153d01b62cb88ca80b7087406c404d800a042a019c21d150100c610e80068053001c01480030062164407381f5043a134408791e1151214bc233840e806300a40018005013e042a014c0ff140500662d09049023600ca00ac0010006087a003c05b003200a400a8007014a041a013c19d0e0602c41a84019802a00c40488027003200740148007022a0e3c1ad804d0aae121c13b4031802a0074003803101360222018c029002a006400395db1561009e00a859700da02f405a9445006200a400a8007004e087c3b0883d0f4e4ba40b94031802a02d4a2280bd00da165c01480070062286205ac0bd00da165c0148015000e02fc06580b5183102fe05e802900da07042cb8015000e02fc104868f073615e408a40bf949e528c50c40bd817a00540368091003a169c05f807b043e0bac06781270ec635da067c5970ec200a400a8007108220fc423879304c21fe42908c19182605b439f846506ae03d48f68c0c817f005403680910382165c01480070aae04541da8104817b00540368091003a165c0148007149e02d629082570fed01b62cb8015005202f40369445016a033c05f821e819f02945508ab905ea29b205fc0bd005201b405a8597002a001c05f84c50b5a20ec81692d9019e55c4ad68b14819f00a400a8007024629b205ac015288a00a4519406d817a01b4090802901962ae405f80b4819700a42cb8015000e13142d6883d0f4e033c2cb8116817f00a400a800702462c7a036c0bd005200540368a51056e293a036c00700060824558868f00d902f6014801500322ae40488029002a006400e8a05098a08e45584061899e16940fb91af083a00ce05f84cf0b2207441b5841b0b160a4c27a803280b7016c00a4029802a00a402dc259000d00c697487a708d500a600a80072b5a032c02d8061002a00a42cb8007017a29d415e8a73098200c2065c05b00c200a400a80072b5a242453c405b80c2048402d406187760054003806104121a3c74b88b280c30054003802900c256b44ff40618006016e0008027043d00fe001806080530054048802902420eec00a800700322424013807b2bb6165c56a93250ee2133c4458141064d00a60148091002900a600a80070736165c00e801914160344509802700f60af414c8632804f005405e8006802b00a40018119007e165c0148003004e005412c80ca802b4d3412c8b710ab60e5400a8920807f00a4001802700062a041dd859702164c943b88a8911160b4481684e300b500a601f8029039600fc0148061800202f410f403f823a00fc01380610b2e11bcad68a8080c3299c12c8ae6807f047401f83bb0002087c01d868902220e9417082690eba0f8c1be82a30186018472d943480c301840fd8ae882230eec2ca812b118a4f441a2883d25b20442095c06105fa2baa088c11115d60c4c5bd4125843e165450a93d1017a0d1441e8a2725b20ea42288a28823b07d41dd80ff0b22049403d803f057a0474168853a82532a0415e82d10ee104961dd850d01fe00fcb0380270b2e169c085855712c21a0441e88470e0640bc3fc8e8d02221d7405e8b59073e2d3c26786f502560b2208ec4cf0081042e05e8a80820f56b453640418b420744ae48040807f041c2cb810b000203fc10f8af327a200fc1a2883d0752114496c8b828217009c1448a8c820f041c085821f0002242408cc1cb0051042e08389090215045e1da89e4820f165c5178a252642228c3f68107043e00043b08a00820f165c5178a25020e4c8208ac02904b22ac2085c0bd0051041e1b188a282072bcc57483b10a79006600c800081ff408c00040fd82b2061206cc001001a2a0205ac21f0001025e04b8a06803303f40b8823d016a006406c40fd89b203f41bd83ad0416057c10740b58b4a05dc0b8823d016a04ba031d3ab0932067c03140f79dd20ad2076c10f071103961b984ae81bf08cc9509593050d035627883ea819f041c58b409f800602f4003809f019e511455e40cf800602f4003809f0022031615b8ac4813f042c00640118022027c062805980b22d2a065c46f15cd031606b809f84420042049c4a30de500464378003000a02f455e80930006001405e8a81000602f40028abd076a29bc00882dd072607c42ca809f15465744816932f0eae4b6434785b504d61f8c761901702a604c43f84011800602f40084093876a06aa036cb9714d9004601380071501000e000801105be0e941ee837d01d20a8c33880d510de4d7cad4806d00062e3c5b4859728964c82001c00100220b7c1d283dd06fa03a41518671053a21bc9af95a9052e01b49fc888b205a024c25e84bf029e2e0c05092d900064c0a049c06d0002004416f83a507ba) (ReplayFast.packedGroup 6 0x3fe2e080ef05c60b7c3b18e171ec63cac0ea80d681df0ca403640e18a2e038421e84251c75038671884311fad03660b6806a817713dc0c240b98ebe2b5204bc6790451022e08c80dd29460502044c047011208740454089abe604ac1db80b9017a024408d80bb011219e4211803d012d02ee05c9023017902e6a2295f30256046c1db806d05ce0402023c59f09b604344b8858d008e082425a86c90c82120a02dc4f10171015600b805501822d1c01e83ab072a0f2c03d859901a2016c2cf80bb01c2049a02dc00501fd015602a83ef01dd015600b805501b201ec76193750fe2221402d412786622f5206cc0d902f6049c1bc8bd882f70e542cc80d117aa04dc96c889d0f4e40bca1a93f9018619c44ac40d9a5a6049c02d937480ab57cc00b855d00f6424c02a83ef026d01561da83cb05de3b0c9b6895d0fe21bd433887a728ae50d40b080c30a060c9402a8f06802f03642e08b6501b215bc555854d17fa005c060809117e613c44f180b900d60e2c5df401781b215b45fc856f155615340b5817b00d6515c3d287a9205a09840bf8a49011a07640c5818f1ca22fac5f9921b0e06005a0bfc0d90b1a15bc555816b28ae1ea4410859f03ee15b42a684e7045200e4122417b81b215342b280d517f903060c380c102f603042b2817104422c320bdc56f14d505c60bf8b0901822b942cf817b0eb6060c44e889f205e1dcc0c3856f0aca29ac586831b160e572c1e28671206257cc0b841878b8203020c1cb1115ca030410e8b0321260cb4586417f960a2b94060817d8ebe267a0bdc1b5018105e6064821d002905de0258175812200520b9c03d014500ce003803300f505c6266858d2b0650ea0a8cd0118d633d40a88cd682cb01140218fb482c70c940618c22821700e41b5406d83360052035c06b0216086c5bc406b80d62b140368c3d0aa6042c5bc859f1656060c0b5816314b6516475187a50f5215b4412826118720c6c0468c2b03b20f14a9c416396f2058caf98c2a82c701b461e84f100d62b142a980b880d7042c2b7806a80030004a6240a38002028a0afc00117010566000874482ab0004aee414b800254aa0a4c001294105160008a8a82830004554413b8002298209bc00117b504c60008ab6825f0004598412d800230a2095c001189104a60008c42824f00045fd412580022e42091c00118a5047e0008952823b0004569411b8002313a08cc00117c5045e0008a58822b00045614111800230c2085c001187d041e0008aca820b00045704103800229da080c00115b103fe0008a4681eb00045f440ef80022d8a06ec00117e103660008bfe81af000454e40cf80022f32065c001176903260008baa818b00045cf40c180022c3a05fc001166d02f60008b3c816b000459440b380022f42058c001147d02a60008bc8814b0004508409f80022c7204dc001182d02660008b44812f000461b408b80023072044c00117ed01b6000832d187d01ae00085c1187d016e0008be90e1a2fea02cc00115e1015e000890d03362ddc486804dab5a012e0008afe808f163419a404181d250ea01fc58d1341006600c800700f615ac2e04019800e01ec2b58063000216441b284cf000e01ec15e85a10ad607d400c8041007200a47d5836b09ea047c32f91e105261074335403b80022f12019c59b063100a60008b8c800f48c448680010052001c10e8b76805300cc000839b177a1bec01440338002001c0598b54800f243400340318002022a014c7cf0e8d001e18e80072462008e0008b76800f0c7400340178b324cba003c0152682001a00ac00116a900460008bbc801b00045c44007921a00045b68b95264a16641ff400580020d92001c4d1021e168404a845d02950006003821d0002001400a800d000e03241d4800305ae005c0088899113a1fc47618492802300040068005000e03240148015118a2baa001c001001a00140148003002a165401d802300220ed417e8125018201aa008c001001a001400380c90006004400a8a2b16f6016c5c54023800200340028007019200a40018011002a16545758a15072a040a00bc001001a473c0034011800e0004006827301920ea42d387631a6a34dc1604001802e165c2378001000e00cc01880110006008c01f4031800200cca2280170b2e0e8402b8030807f132456040338066165c2378016806700040018023150100c601180010006016200bc0230052001c0188017000100c6014802300022cac15b8b23288a2b9a00bc01101da2c9a000c0330b2e11bc01980470b2e00c4000803f0046001c2d38aa3272e12943d38abf107a1a84ab080168067008c014803f000e53d457340318066087c025854f0061012e0148023006600fc003821f000229bc1f2868915ce2c84659804c806700fc011804b0066011c0368023000e53d45b840338096000410f8e95004600cc003406d92f2035c5ac404b8002008c0148a6f121e2c8a000c03f000e0004204803f000e00043b68015118a008c5b840478046011c513403f8b2e012c044804b0b2e008c01485ab107a1e9ca2b803f00620004a0c93a508de2a8a01fc04b0b2e008c237803f00b301b455e403f8096165c2d5883d0f4e008c41d902d000e005496c803f298e0162025c597004600a4003804b043e153c31987a316450226011855b0a9e005410f8ac5012e)))) (q (q (ReplayFast.packedGroup 6 0x2cc17282dd014e0184004867b12b9002600080a3020a02cc16e84e905ca023c0538113021a021c03094e7246205541368307023e0164092859909e201e402d889d0eae1d5434c86970e0a11d423f80a10fc61f9417c8009090902860518001020a02cc172808f09d21f1c44593f923a219c437a80a1064a07940d080de821b09b4918808f09d204bc09483b30219044e0538001020a02cc17280a30226041405982e50075044e918804b09d2044a02dc7c9205e474437a832500b6030c06f4113876e09b4047810d92ba0f4c9b686710fe21bd40b1805a814f000406240a18146000409f8759014e028424f90410649041601f801481a73e747d180d31f6103ce7cd80f31f3101a60348082805311040144103888600a2080c43f005103fe21e802881f710ec01440f9888e00a207bc437005103d621a802881e710cc01440ef886200a2076c42f005103a6216802881c310a401440d3884e00a2068c4250051031e2258028817b112401440b9888a00a205bc0b9016502d627387d6815f500467d401982420062056c001027902a61ad8359175902961f88a96813f01acad68b38811b05640584071811a00a2033cfa900e2019a017c58d005d01c67d486af0d623ef2032c07100c900d601a8f0e81331ac478540938062032a044c029011a09f401881fd038204840b480891bca470c6f0408981ee397cac5918c802711f4009802880b71f243d394fe806b3c2c3578f128053029404f811b0b82027c0528b85023600a401a8c508053027c052811b0ade153404f80a501523134567802900b6024a014c0a5013e2b3c0148099013e02940b580a9189a2e140448a630442537ca3d8c2d0dea08ac5f640a9814a027c08d8565013e02942e0811a811302a404f80a5011102a604f80a51709027e04f875f015100a605780ad012200a2057c3f30159022608d8121006a0222056c0a50236086c5c240a5814a2d42022c0450fdd02961da80a9014a02641c9836e814b086c054409f836a02a2044cc510112298a03fc45b06a20d3403f815b036d026e04d810302de045204dc16d02d602d204cc099166602f4576809f017a2bb404d8b3b014a29cc97580931d2e4b62052c09b04422cea04fc17d1649026604c809b865a02f204ccb3b0b320e5405e8099167e03445a883611631026605e803515d9024e0498c4107e604aa049c12b1d861fc44428b7d04362cba036c06d002a517c03d90230096024c0658b0b25b255c4008409380da01ca022d02d25b20112047c395073e0372022c04500f5022e14292d70f8d020e012807a8103008c04880b480cf3ee43568fba80cb03c405740638b1a161a030c3b50776026a012c065099e00942c882bd0b4607dc01c806106d6162c34e869f09ea0204033806301f101960128091000a0192012d3af004a0114ad6808f0205009601280ca80cb020c00e808b0106511401d810d23da009402280650126040c083835505e64cea049c5c7011f5754097408b810651141da803a80cb02d409680650229020e02280a5004a045c9d795d502750096039802500e600fc0228083011604c40768104811701cc08691ed288a01140a5808300e6511401d83b501a600fc04594f5118e027a045c8c70131020e03980d3288a00ec1ca810d23da0ed418380450106023c04580930282041c10495d10d1e39aa049c395007e3a343f787f1205a1f8c3d3902f0ea6024c09784a31cd5024e1129457286a4fe48e8815302ce17fc374809301ea0be433a847481270894735869708e2094443080c722f5023e13680c4811701cca22803b076a511401d8e8d0fde1f34a3f820881070e540f88577010604bc1ac809280e700c4058406586b226c2031c4031d99015605694fb26d101061c98040808b4eac0cf856b03da07a402281130302023c0e680632bee4d9a020c927199500fea228055008200fc01e80be807f0154a22803f01ba0e7c10e809b20e2222caf988ad0251015603983b322760194020803f0d520152041c03d020501ce10e803f06ba04da032c041043a019489d82c7029101960cd803f02820104183803f01a605c410e81371d1a55cc3f840418146511410e803f0d521d8c0cd801d01e63efc33c808b01810096012810d0002511c4b8837d035206bc0419541081900fea2286a90ec6000478c4037821a4d42017c02f0809004e070851712ee27f2000c01309b600fc0008013006e019407782d500e6185402040738ada159420281b5001e03c4392835108b644f411740138146019401e817a8003004c000806501de0512000d02300ca0004009c06501de03a401b82e305aa167484e858d00e61b242688147021250ec84e86150b1a1674a968039082e004c89a81510b1602dc25985650bd20fd205bc52b2c1501ce268813908da012486280ae80cb00dc03280730aca00da039d44706fa0dc416a8971004a0b8c05180b7035e06a40418073047e03cc15240b7806e019608685a509a203a425a84b9028e01d423091c6806f170407f8139027e021407782e305aa0b7c13e81210202049caf98971029652443b1818b007639d47818e9307aa019405b87f301f609843c581d70f0600da093c0ff028604fc09c80a3024e05ee080800185be0b54025816b0001049e1d48025259a082c0dd80752171040607780d6800300ec0258001202d) (ReplayFast.packedGroup 6 0x10142ed85d7089a13ea045c03f00d1022605f8dea806300c471f80bd1fe1021e07b80ed1bd5005e6fb8df301f637e2002c017000902168fa800481071724002406380c60012040c09d000901ce20b800480e3097c002406d93120012034c1b500090186a29800480bb16cc002405b8aca001202bc59d000901563ad800480a3167c002404d899a0012020c75f000900fe2de80048077163c00240358b1a0012019c56f000900be04780050066139c0008035000a00bc01984e7000200ea01ec0f9202500ee78880991e1d00be00284e70b1a000401e91e12706053c002859d09ce01242a4825f02124c7c017846d007500f600284970082013401f8075007a00ea026c0050066125c00084e7009901060028033092e012c00084e7008201368728012809717040024045807601d401f403b800a170401d909d007e04cc0224003800a139c01c859d0b1a0004087800309a501168e3945280130024002404188c200fe002858d270604cc12f403b800a139c2c68001042a097c099808a806700142ce931f0e5e21b2018c0ed01ee3922015d43b0009009e2b68004804b136c002401f81fa162a00cd125000900561af80048023021c052400d8e2656da002c0050029002e8ed80078002012400f4005800a00940674005800a02c400c801d00960e84003800b002200ec3868022801700048144007800e0014058803f08f602ca003c01d000a02c402b80cb0032007402583a103e2087406280110192035c13686f0800b001c0308004800f04840064005800a002c0518031004e00140ac800b0242012c0198007008215acaa1830d02ca420c02882db083a151c02a872309160222013c121004e0c1c002802b009600c6ad6802680570e9c01540278062009c088800b022a01b408c80b328f60202013c15907961d8a005c00502f2002c049804b0242011403d80b325d255b43d2400b808a0704048800b004e029a022c0250029009e49a800b808a009c019812100161162022c0270ada27dc0134033804e04840194027a046009a005c3f30242002c00380a300f601cc11080ca8017002c2b383f3001615ac02d400b87e60114005898b00b5002e026908301b648141d38833001601141f9894d00b5013602283a7106648141f9812100e602ea022d08301b60e9c419808501d501062d08007014500ae84192051066036c0ab910f0056068c003403d8b1a167404a89c7021607ca013c00102f201c48ad401f809e053a00cc01f003202cc01f87630119008e2cc9544803f006404880b3007e012c05895ad01250066020812100c2003605880932bb60064011800d003a012c9d7807b003e0352011c00d0032008c03489e3020d008e00c800d0252020c08e4019803201cc006803d022204b40228ec28033008c03980b10032012c01e811100ba4084013403d816200640264023a98e0036039800d2bb6008a013c0270231007610d801d007a01ca00ec01d0122086c050803b13c6032a050c21b0141021e054808681430244058801901ad011e000814e8013039c0508001801200040238b528013002405a89128183381407d8e0c817f37b40768de8816f02fc05b80ff01f6389a05fcfc31c4a040c7e540b79c4202f47e240b58aca002204bcedb01fe3b5a000c0bf000101e672780ef1fed00060618097016e011c000807915e60304a848ae680f3030c05b8079044201aa03cc001016e011c03c822116b101e600489a702c2039c03c80b70cf202d41fc855309e2141c86a95ca8187025c01e804715c5025e05b816b008e00045ab8097168d01e605b804700f200045c58b5d2a122dc205bc009016e15bc0238a7a817f00242ce84e7036a1b3c361943b026a12e205bc5c10011005e9c68016808f011c004409b816e026c79980d11e85026e07d80ed1e59009e00a80272be601ca020d5f30161009e01295f3016201ec002876d0082009c9ba40418096026c02080c881070d0404140b79e7e3cbc0708f4c814f057c200406180c2445a051c3f301ad0286273858d011642f2047ca8d011e2b54059821b07de29e2047c08f079602da047c1b50165022e9c191e121a6053a044c0d301e603840808fa0810f02945dc8357175d001e003807a80f30fcc004407185ca01c40e380b080e3071c030c07100c2024c1cd817905c2031413680152ae205dc00881f1019a022a038c01502f20b84062826d00c2024c1cd957102ee00440f880cd25ae1e9444581ff062a2d3a030c17501260e6c0bc82e10096031406b81f104da03349cb87a50f524b5c410801101121becae2829f019d016e03880d680b319048364009820a02cc172800900b2047402d87af02e6516405f405b814600f4000810501660b9404788970e9219c402c88230012047427480bf02d6016c24f83f9001a009400f959d0245016e08280b305ca002402c811d017e05ac000808f112e1d1c37a82dd0192037413680c301c607fc3d587cb050a08cc00680a3288e25c4821958680b305cc00080a3020a02cc17282dd09d203241d9808f12ba0f4c9b686710fe21bd43d38059093e491c02592f328ad016606194350095002608280b305ba0324051810501660b94000800902c2066c02d9231011e0ecc1e987f10f4e515c02c405b820a02cc172819b001900260518001020a02cc17280a702260434043800d020a)) (q (ReplayFast.packedGroup 5 0x9c0008003080a176c98a80390022016c019807b000a0154392805d000e006c055802900e6003c013800323b600c4820803300b6004401c84050bb6001c010801b204600ec028801f245a00ac072808f0e1a19e45524007800600ec44084fb22ed001600a80008007013c02990e6800300cc000805b00f6009c00780690e5e1c94006802d0006146479f8f43017a381c0248e7900e1000e75f8ec501da3b02000c035003200040138035000e4c5482092a1015a009400580390022003c01b803300aa0174017800300ce0014468917714620c9401e40038bb2000c038403d80d60364adf809e802300440fc837f070a07dc02d8033007e06dc03e803d069900fe1bf8385069e00f63928d34801f009c02d803320c2003c1c2837f27aa0d2c008400f80b6009c01e800f262a00e4046403d80b6009c01a8421238e178c2eb806107ea0572008c027254200cc9eb8377070a0c7c01b80111a0100de0208068805700ac01b89a50386073c0778ed0806f00ac01e89a5038a37e40768df4801b016c006402b8112011c75980ef1d6d003601c804300b2004c006803500ae01c403b8050801b004c01b803f008600cc01c805900d20174038802b00e601dc05790c301e250b41e2800d21d50146027840527d6176c02f40438026010c04140478112021c05e8eb080874a8c89c93cb00c243ac01a815c806300c48058e5501de3ff201fc05b007e004c0198b99262a00aa01fc013009e10142ed90eb0072016c021917700a200fa021c1f7007d00de00991bb008e013c20285db21d600040a6803900ee4fac031401380f2000401b80130a624674836913920c250742eb90eb0596010c0198001010201fc1c08062808700dc009853100f20004040803e806f01e400081e1227e010c01b81e100ca14c404d4079a1e2004c298919d22724184a0e90eb0072018a01fc0330371005e00b8097020602f476a403d9c4a388c0768e26804b00940038404800704240014029807a00fc01480ef1e9d00a6014803f010a38f472380e900f21cbc72c4085807e00a40428e3d1c8e03b47294085810a02f40778ffa810b402407b8fee807f021401f8f6e810b3d6c70780f5007b3d14014ce0f1ede00f40148085007e3d6a042ce0f007a03fc7a7403d9a42022c0488093009a00ac042804f012a476c01e4095809a021401a852b0119024e6e58d990c1e077a01ec03d201102460458e331ca6183c63a802a8117022c71980911c9e02e40268e46812302442928c811a42018a048cc811a420232045cf35018e02f4045804d2009022e05e8d21011636e4048852500c50246690808b1b7202360158063009e) (q (ReplayFast.packedGroup 2 0xdc0008005016e001c53d803300b601ec5018a9714d20ed41ca878f2b5a008c9fd8a8f15260ce437a822b1529001e0138001000a00cc0098007005e01540368a7a800f000c00b4005800a01d40378070800b00cc000802700b6001402282b4800b00d4000849c800702dc0e480c11c11000602680010012) (ReplayFast.packedGroup 1 0x25804d00021cbc03440018002009c002800d002e000c0198007003a29ea003c001000a009c00b8033004e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34257 : (runProg 6 (evenMask 217) (s34257,get4 s34257 0) p34257).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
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
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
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
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [12, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [12] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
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
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6109 := (m.poolC false [6, 15] [12] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6233 := (m.poolC false [10, 15] [12] 0 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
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
  have Z6325 := (m.poolC false [15, 51] [12] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 57] [12] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 23] [12] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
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
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 63] [12] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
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
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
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
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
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
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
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
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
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
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h15 h16 h20 h24 h42 h62 h63 h64 h80 h84 h92 h102 h103 h106 h124 h126
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u46 := (R u62 (R u45 (R u42 Z2335 42) 45) 62)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u127 := (R u63 Z3211 63)
  have u101 := (R u109 (R u103 (R u102 Z1899 102) 103) 109)
  have good : Claims4 f s34257 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3635,(R Z7795 u64 64),(R u1 Z3 1)⟩,⟨(R (R Z693 u16 16) u46 46),(R Z4734 u15 15),(R (R Z693 u16 16) u46 46),(R (R Z693 u16 16) u46 46)⟩,⟨Z1754,Z5509,Z1754,Z1754⟩,⟨(R u49 Z2528 49),(R (R (R Z6781 u16 16) u24 24) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z130 65),Z3855,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1102,(R Z4924 u15 15),Z1102,Z1102⟩,⟨Z1869,Z6012,Z1869,Z1869⟩,⟨Z2764,(R (R (R Z7070 u16 16) u24 24) u80 80),Z2764,Z2764⟩⟩,⟨⟨Z329,(R Z4123 u15 15),Z329,Z329⟩,⟨(R u93 Z1292 93),(R (R Z5084 u20 20) u84 84),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u42 Z2152 42),(R (R (R Z6306 u16 16) u80 80) u92 92),(R u42 Z2152 42),(R u42 Z2152 42)⟩,⟨(R (R Z2997 u106 106) u126 126),(R (R Z7421 u16 16) u80 80),(R (R Z2997 u106 106) u126 126),(R (R Z2997 u106 106) u126 126)⟩⟩,⟨⟨(R Z507 u106 106),(R (R Z4295 u20 20) u84 84),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨(R u93 Z1492 93),(R Z5253 u15 15),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2317 109),(R Z6512 u92 92),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3359,(R Z7530 u64 64),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3710,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z830,(R (R (R Z4768 u15 15) u20 20) u84 84),Z830,Z830⟩,⟨Z1815,Z5573,Z1815,Z1815⟩,⟨Z2575,(R Z6829 u92 92),Z2575,Z2575⟩⟩,⟨⟨Z178,Z3884,Z178,Z178⟩,⟨Z1144,Z4952,Z1144,Z1144⟩,⟨(R u102 (R Z1974 u101 101) 102),Z6108,(R u102 (R Z1974 u101 101) 102),(R u102 (R Z1974 u101 101) 102)⟩,⟨(R u103 Z2823 103),(R (R Z7194 u16 16) u80 80),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z353,Z4152,Z353,Z353⟩,⟨(R Z1355 u92 92),Z5115,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2214,(R (R Z6330 u16 16) u80 80),Z2214,Z2214⟩,⟨(R u124 Z3081 124),(R (R (R Z7438 u16 16) u80 80) u92 92),(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨Z546,Z4380,Z546,Z546⟩,⟨(R u62 (R u29 Z1510 29) 62),(R (R Z5327 u20 20) u84 84),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z6568 u64 64),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3430,(R Z7653 u24 24),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3761,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z927,(R (R Z4795 u20 20) u84 84),Z927,Z927⟩,⟨Z1833,Z5653,Z1833,Z1833⟩,⟨(R u113 Z2613 113),(R Z6855 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z244 u101 101),Z4007,(R Z244 u101 101),(R Z244 u101 101)⟩,⟨Z1184,Z4985,Z1184,Z1184⟩,⟨Z2048,(R Z6192 u92 92),Z2048,Z2048⟩,⟨Z2874,(R (R Z7299 u16 16) u80 80),Z2874,Z2874⟩⟩,⟨⟨Z392,(R Z4206 u15 15),Z392,Z392⟩,⟨Z1383,Z5178,Z1383,Z1383⟩,⟨Z2236,Z6366,Z2236,Z2236⟩,⟨(R u62 Z3176 62),(R (R Z7454 u16 16) u80 80),(R u62 Z3176 62),(R u62 Z3176 62)⟩⟩,⟨⟨Z565,Z4451,Z565,Z565⟩,⟨(R u93 Z1582 93),(R (R Z5363 u20 20) u84 84),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R Z2483 u80 80),Z6636,(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3505,(R (R Z7686 u24 24) u64 64),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3810,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z983 u84 84),Z4844,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1853,Z5956,Z1853,Z1853⟩,⟨(R u124 Z2668 124),(R (R Z6932 u16 16) u80 80),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z285,Z4070,Z285,Z285⟩,⟨Z1242,Z5047,Z1242,Z1242⟩,⟨(R u102 Z2068 102),(R Z6252 u92 92),(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨Z2891,(R (R (R Z7399 u16 16) u24 24) u80 80),Z2891,Z2891⟩⟩,⟨⟨Z459,(R (R Z4256 u20 20) u84 84),Z459,Z459⟩,⟨(R (R Z1438 u20 20) u60 60),(R Z5216 u15 15),(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R Z2267 u60 60),(R Z6448 u64 64),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3310,(R (R Z7472 u16 16) u80 80),Z3310,Z3310⟩⟩,⟨⟨Z600,Z4535,Z600,Z600⟩,⟨(R (R Z1655 u80 80) u92 92),Z5437,(R (R Z1655 u80 80) u92 92),(R (R Z1655 u80 80) u92 92)⟩,⟨(R u113 Z2511 113),(R (R Z6716 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3586,Z7748,Z3586,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3644,Z7803,(R u1 Z12 1)⟩,⟨Z715,Z4739,Z715,Z715⟩,⟨(R Z1786 u39 39),Z5516,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2532 49),(R (R Z6785 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z148,Z3868,Z148,Z148⟩,⟨(R Z1119 u24 24),(R Z4931 u15 15),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u102 Z1962 102),(R Z6028 u64 64),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u102 Z2776 102),(R (R Z7074 u16 16) u80 80),(R u102 Z2776 102),(R u102 Z2776 102)⟩⟩,⟨⟨(R u103 Z333 103),Z4132,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1309,Z5091,Z1309,Z1309⟩,⟨(R (R u42 Z2159 42) u46 46),(R (R Z6312 u16 16) u80 80),(R (R u42 Z2159 42) u46 46),(R (R u42 Z2159 42) u46 46)⟩,⟨(R u63 Z3016 63),(R (R (R Z7425 u16 16) u24 24) u80 80),(R u63 Z3016 63),(R u63 Z3016 63)⟩⟩,⟨⟨(R Z511 u106 106),(R (R Z4299 u20 20) u84 84),(R Z511 u106 106),(R Z511 u106 106)⟩,⟨(R u93 Z1497 93),(R Z5263 u15 15),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2323 109),(R Z6528 u92 92),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3382,(R Z7571 u24 24),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3719,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4772 u15 15),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1821,Z5593,Z1821,Z1821⟩,⟨(R u49 Z2579 49),(R (R Z6838 u64 64) u92 92),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z188 u84 84),Z3974,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1148,Z4961,Z1148,Z1148⟩,⟨(R u103 Z2010 103),Z6116,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2840,(R (R (R Z7201 u16 16) u64 64) u80 80),Z2840,Z2840⟩⟩,⟨⟨Z366,Z4171,Z366,Z366⟩,⟨(R Z1359 u92 92),Z5122,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨Z2219,(R (R Z6337 u16 16) u80 80),Z2219,Z2219⟩,⟨(R u124 Z3089 124),(R (R (R Z7442 u16 16) u80 80) u92 92),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z551,Z4404,Z551,Z551⟩,⟨(R u93 Z1531 93),(R (R Z5334 u20 20) u84 84),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R Z2456 u46 46) u64 64),Z6580,(R (R Z2456 u46 46) u64 64),(R (R Z2456 u46 46) u64 64)⟩,⟨Z3454,(R Z7661 u24 24),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3765,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z932 u84 84),Z4809,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1837,Z5667,Z1837,Z1837⟩,⟨(R u113 Z2617 113),Z6861,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z258,Z4027,Z258,Z258⟩,⟨Z1196,Z4996,Z1196,Z1196⟩,⟨(R Z2056 u38 38),Z6208,(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨Z2878,(R (R (R Z7306 u16 16) u64 64) u80 80),Z2878,Z2878⟩⟩,⟨⟨Z402,(R Z4212 u15 15),Z402,Z402⟩,⟨Z1406,(R (R (R Z5194 u15 15) u20 20) u84 84),Z1406,Z1406⟩,⟨Z2240,Z6388,Z2240,Z2240⟩,⟨(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R (R (R Z7460 u16 16) u64 64) u80 80),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z573,Z4470,Z573,Z573⟩,⟨(R Z1604 u127 127),(R (R Z5377 u20 20) u84 84),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R Z2487 u80 80),(R Z6652 u64 64),(R Z2487 u80 80),(R Z2487 u80 80)⟩,⟨Z3528,(R (R Z7704 u64 64) u92 92),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3817,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z988,(R (R Z4905 u20 20) u84 84),Z988,Z988⟩,⟨Z1857,(R (R Z5969 u16 16) u80 80),Z1857,Z1857⟩,⟨(R u49 Z2688 49),(R (R Z6938 u16 16) u80 80),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u102 Z289 102),Z4078,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R Z1250 u84 84),(R Z5061 u15 15),(R Z1250 u84 84),(R Z1250 u84 84)⟩,⟨(R u102 Z2072 102),Z6268,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u49 Z2902 49),(R (R Z7404 u16 16) u80 80),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z471,(R (R Z4264 u20 20) u84 84),Z471,Z471⟩,⟨(R u29 Z1471 29),(R Z5225 u15 15),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2277,(R Z6464 u24 24),Z2277,Z2277⟩,⟨Z3320,(R (R (R Z7478 u16 16) u64 64) u80 80),Z3320,Z3320⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),Z4568,(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨Z1659,Z5449,Z1659,Z1659⟩,⟨(R u113 Z2515 113),Z6755,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3595,(R Z7767 u64 64),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3651,(R Z7817 u64 64),(R u65 Z20 65)⟩,⟨(R Z721 u80 80),Z4746,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R Z1791 u39 39),Z5528,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2552 113),(R (R Z6789 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z163,Z3876,Z163,Z163⟩,⟨Z1134,(R (R Z4938 u20 20) u84 84),Z1134,Z1134⟩,⟨(R u102 Z1966 102),(R Z6056 u24 24),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u63 Z2789 63),(R (R Z7080 u16 16) u80 80),(R u63 Z2789 63),(R u63 Z2789 63)⟩⟩,⟨⟨Z340,Z4139,Z340,Z340⟩,⟨Z1322,Z5098,Z1322,Z1322⟩,⟨Z2197,(R (R Z6317 u16 16) u80 80),Z2197,Z2197⟩,⟨(R u124 Z3028 124),(R (R (R Z7429 u16 16) u24 24) u80 80),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z536,Z4320,Z536,Z536⟩,⟨(R u29 Z1502 29),(R Z5298 u15 15),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 (R u102 Z2364 102) 109),Z6540,(R u109 (R u102 Z2364 102) 109),(R u109 (R u102 Z2364 102) 109)⟩,⟨Z3394,(R Z7611 u64 64),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3735,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4784 u20 20) u84 84),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1825,Z5603,Z1825,Z1825⟩,⟨(R u49 Z2589 49),Z6842,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z192 u84 84),Z3980,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R Z1170 u24 24),Z4968,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u103 Z2022 103),Z6148,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2852,Z7257,Z2852,Z2852⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4176,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1364,Z5133,Z1364,Z1364⟩,⟨Z2224,(R (R Z6344 u16 16) u80 80),Z2224,Z2224⟩,⟨(R u124 Z3099 124),(R (R Z7446 u16 16) u80 80),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨Z557,Z4426,Z557,Z557⟩,⟨(R u29 Z1554 29),(R (R Z5342 u20 20) u84 84),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2466,Z6596,Z2466,Z2466⟩,⟨Z3488,(R Z7667 u24 24),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3773,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z953,Z4822,Z953,Z953⟩,⟨Z1845,Z5713,Z1845,Z1845⟩,⟨(R (R Z2650 u20 20) u60 60),(R Z6868 u64 64),(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩⟩,⟨⟨(R Z270 u38 38),Z4034,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1200,Z5006,Z1200,Z1200⟩,⟨(R u103 (R u102 Z2060 102) 103),Z6228,(R u103 (R u102 Z2060 102) 103),(R u103 (R u102 Z2060 102) 103)⟩,⟨Z2882,(R Z7344 u92 92),Z2882,Z2882⟩⟩,⟨⟨(R u1 Z408 1),(R Z4231 u15 15),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1410 u92 92),(R (R (R Z5198 u15 15) u20 20) u84 84),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u42 Z2244 42),(R Z6408 u92 92),(R u42 Z2244 42),(R u42 Z2244 42)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z7464 u16 16) u80 80),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z580,Z4494,Z580,Z580⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5408 u20 20) u84 84),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2494 49),(R Z6672 u64 64),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3559,(R (R Z7726 u64 64) u92 92),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3826,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1065,Z4910,Z1065,Z1065⟩,⟨Z1861,Z5980,Z1861,Z1861⟩,⟨Z2734,(R (R Z6943 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨(R u102 Z293 102),Z4083,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1254,(R Z5068 u15 15),Z1254,Z1254⟩,⟨(R u45 (R u42 Z2084 42) 45),Z6288,(R u45 (R u42 Z2084 42) 45),(R u45 (R u42 Z2084 42) 45)⟩,⟨(R u113 Z2939 113),(R (R Z7409 u16 16) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z486,(R (R Z4273 u20 20) u84 84),Z486,Z486⟩,⟨(R u93 Z1484 93),(R Z5236 u15 15),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u124 Z2288 124),(R Z6480 u24 24),(R u124 Z2288 124),(R u124 Z2288 124)⟩,⟨Z3331,(R (R Z7484 u16 16) u80 80),Z3331,Z3331⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4576,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5459,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2519 113),Z6766,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3615,Z7774,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3668,(R Z7831 u64 64),(R u65 Z24 65)⟩,⟨(R Z772 u80 80),Z4754,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1800,Z5538,Z1800,Z1800⟩,⟨(R u113 Z2556 113),(R Z6805 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z167 u20 20),Z3880,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1139,(R (R Z4942 u20 20) u84 84),Z1139,Z1139⟩,⟨(R u102 Z1970 102),Z6074,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u63 Z2805 63),Z7180,(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨(R u103 Z344 103),Z4146,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1341,Z5105,Z1341,Z1341⟩,⟨Z2209,(R (R Z6322 u16 16) u80 80),Z2209,Z2209⟩,⟨(R u124 Z3035 124),(R (R (R (R Z7433 u16 16) u24 24) u64 64) u80 80),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z542,Z4350,Z542,Z542⟩,⟨(R u29 Z1506 29),(R (R Z5315 u20 20) u84 84),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6552,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3408,(R Z7643 u24 24),Z3408,Z3408⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3756,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z906 u20 20),(R (R Z4788 u20 20) u84 84),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1829,Z5613,Z1829,Z1829⟩,⟨(R u113 Z2603 113),Z6849,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z3986 u20 20) u84 84),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1180,Z4975,Z1180,Z1180⟩,⟨(R u103 (R Z2027 u101 101) 103),(R (R Z6176 u16 16) u80 80),(R u103 (R Z2027 u101 101) 103),(R u103 (R Z2027 u101 101) 103)⟩,⟨Z2870,(R Z7277 u64 64),Z2870,Z2870⟩⟩,⟨⟨Z385,(R Z4196 u15 15),Z385,Z385⟩,⟨Z1370,Z5144,Z1370,Z1370⟩,⟨Z2231,Z6352,Z2231,Z2231⟩,⟨(R u124 (R Z3103 u92 92) 124),(R (R Z7450 u16 16) u80 80),(R u124 (R Z3103 u92 92) 124),(R u124 (R Z3103 u92 92) 124)⟩⟩,⟨⟨Z561,Z4432,Z561,Z561⟩,⟨(R u63 (R u29 Z1566 29) 63),(R (R Z5352 u20 20) u84 84),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨Z2473,Z6612,Z2473,Z2473⟩,⟨Z3495,(R Z7673 u24 24),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z88,Z3795,Z88,Z88⟩,⟨(R Z960 u20 20),Z4833,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1849,Z5779,Z1849,Z1849⟩,⟨(R (R Z2654 u20 20) u60 60),(R Z6877 u64 64),(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩⟩,⟨⟨Z281,(R (R Z4058 u20 20) u84 84),Z281,Z281⟩,⟨Z1235,Z5016,Z1235,Z1235⟩,⟨(R u103 Z2064 103),(R (R Z6236 u16 16) u80 80),(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨Z2886,(R Z7361 u64 64),Z2886,Z2886⟩⟩,⟨⟨(R u65 Z441 65),(R Z4238 u15 15),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1419,(R Z5209 u15 15),Z1419,Z1419⟩,⟨(R u42 Z2253 42),Z6424,(R u42 Z2253 42),(R u42 Z2253 42)⟩,⟨(R u63 (R Z3237 u61 61) 63),(R (R Z7468 u16 16) u80 80),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨(R Z587 u16 16),Z4515,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1641,Z5425,Z1641,Z1641⟩,⟨(R u113 Z2507 113),Z6696,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3575,(R Z7740 u64 64),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3832,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1082 93),Z4917,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1865,Z5996,Z1865,Z1865⟩,⟨(R u62 Z2749 62),Z7009,(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨Z306,Z4100,Z306,Z306⟩,⟨Z1278,(R (R Z5077 u20 20) u84 84),Z1278,Z1278⟩,⟨(R u109 Z2128 109),(R (R (R Z6301 u16 16) u24 24) u80 80),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u62 (R u42 Z2963 42) 62),(R (R Z7414 u16 16) u80 80),(R u62 (R u42 Z2963 42) 62),(R u62 (R u42 Z2963 42) 62)⟩⟩,⟨⟨Z497,(R (R Z4290 u20 20) u84 84),Z497,Z497⟩,⟨(R u93 Z1488 93),(R Z5243 u15 15),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R (R (R u45 Z2312 45) u46 46) u61 61),(R Z6496 u92 92),(R (R (R u45 Z2312 45) u46 46) u61 61),(R (R (R u45 Z2312 45) u46 46) u61 61)⟩,⟨Z3339,(R (R (R Z7488 u16 16) u64 64) u80 80),Z3339,Z3339⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4693,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1712,Z5469,Z1712,Z1712⟩,⟨(R u49 Z2524 49),Z6773,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3619,(R Z7781 u64 64),Z3619,Z3619⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3639,Z7797,(R u1 Z7 1)⟩,⟨(R (R Z694 u16 16) u46 46),(R (R Z4735 u20 20) u84 84),(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨(R u102 Z1757 102),Z5510,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u49 Z2529 49),(R (R (R Z6782 u16 16) u80 80) u92 92),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z139,Z3857,Z139,Z139⟩,⟨Z1114,(R Z4925 u15 15),Z1114,Z1114⟩,⟨Z1870,Z6016,Z1870,Z1870⟩,⟨(R u102 Z2770 102),(R (R (R Z7071 u16 16) u80 80) u92 92),(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨(R u103 Z330 103),(R Z4124 u15 15),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R u93 Z1293 93),Z5088,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u42 Z2156 42),(R (R (R Z6308 u16 16) u80 80) u92 92),(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨Z2999,(R (R (R Z7422 u16 16) u64 64) u80 80),Z2999,Z2999⟩⟩,⟨⟨(R Z508 u106 106),(R (R Z4296 u20 20) u84 84),(R Z508 u106 106),(R Z508 u106 106)⟩,⟨(R u93 Z1493 93),(R Z5254 u15 15),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2318 109),(R Z6516 u92 92),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3373,(R Z7538 u64 64),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3715,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4769 u15 15),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1818,Z5577,Z1818,Z1818⟩,⟨(R u49 Z2576 49),(R Z6830 u92 92),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z180,Z3885,Z180,Z180⟩,⟨Z1145,Z4953,Z1145,Z1145⟩,⟨(R u102 (R Z1975 u101 101) 102),(R (R Z6109 u16 16) u80 80),(R u102 (R Z1975 u101 101) 102),(R u102 (R Z1975 u101 101) 102)⟩,⟨(R u103 Z2829 103),(R (R Z7195 u16 16) u80 80),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z354,Z4165,Z354,Z354⟩,⟨(R Z1356 u92 92),Z5116,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2215,(R (R Z6332 u16 16) u80 80),Z2215,Z2215⟩,⟨(R u124 Z3083 124),(R (R (R Z7439 u16 16) u80 80) u92 92),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z547,Z4381,Z547,Z547⟩,⟨(R u93 Z1527 93),(R (R Z5328 u20 20) u84 84),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2421 109),Z6572,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3434,(R Z7654 u24 24),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3762,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z929,Z4799,Z929,Z929⟩,⟨Z1834,Z5658,Z1834,Z1834⟩,⟨(R u113 Z2614 113),Z6856,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z247,Z4010,Z247,Z247⟩,⟨Z1191,Z4986,Z1191,Z1191⟩,⟨Z2049,Z6196,Z2049,Z2049⟩,⟨Z2875,(R (R Z7300 u16 16) u80 80),Z2875,Z2875⟩⟩,⟨⟨Z398,(R Z4208 u15 15),Z398,Z398⟩,⟨Z1386,Z5179,Z1386,Z1386⟩,⟨Z2237,Z6368,Z2237,Z2237⟩,⟨(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64),(R (R Z7455 u16 16) u80 80),(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z567,Z4452,Z567,Z567⟩,⟨(R u93 Z1590 93),(R (R Z5367 u20 20) u84 84),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R Z2484 u80 80),Z6640,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3506,(R Z7689 u92 92),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3811,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z984 u84 84),Z4849,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1854,Z5960,Z1854,Z1854⟩,⟨(R u124 Z2671 124),(R (R Z6933 u16 16) u80 80),(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R u102 Z286 102),Z4071,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1243,(R (R (R Z5057 u15 15) u20 20) u84 84),Z1243,Z1243⟩,⟨(R u102 Z2069 102),Z6256,(R u102 Z2069 102),(R u102 Z2069 102)⟩,⟨Z2892,(R (R (R Z7400 u16 16) u80 80) u92 92),Z2892,Z2892⟩⟩,⟨⟨(R u42 Z463 42),(R (R Z4258 u20 20) u84 84),(R u42 Z463 42),(R u42 Z463 42)⟩,⟨(R (R Z1439 u20 20) u60 60),(R Z5217 u15 15),(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨Z2273,(R (R Z6452 u24 24) u92 92),Z2273,Z2273⟩,⟨(R (R Z3314 u126 126) u127 127),(R (R (R Z7473 u16 16) u64 64) u80 80),(R (R Z3314 u126 126) u127 127),(R (R Z3314 u126 126) u127 127)⟩⟩,⟨⟨Z606,Z4536,Z606,Z606⟩,⟨(R Z1656 u80 80),Z5438,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2512 113),(R (R Z6733 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3589,(R Z7753 u64 64),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3645,Z7806,(R u1 Z15 1)⟩,⟨(R Z718 u80 80),Z4740,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R Z1787 u39 39),Z5517,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2549 113),(R (R Z6786 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z152,Z3873,Z152,Z152⟩,⟨Z1122,(R Z4932 u15 15),Z1122,Z1122⟩,⟨(R u102 Z1963 102),Z6036,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u102 Z2779 102),(R (R Z7075 u16 16) u80 80),(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨Z334,Z4135,Z334,Z334⟩,⟨Z1311,Z5092,Z1311,Z1311⟩,⟨(R (R u42 Z2161 42) u46 46),(R (R Z6313 u16 16) u80 80),(R (R u42 Z2161 42) u46 46),(R (R u42 Z2161 42) u46 46)⟩,⟨(R u63 Z3017 63),(R (R (R Z7426 u16 16) u24 24) u80 80),(R u63 Z3017 63),(R u63 Z3017 63)⟩⟩,⟨⟨Z512,(R (R Z4300 u20 20) u84 84),Z512,Z512⟩,⟨(R u93 Z1498 93),(R Z5264 u15 15),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 (R Z2328 u101 101) 109),(R (R Z6532 u64 64) u92 92),(R u109 (R Z2328 u101 101) 109),(R u109 (R Z2328 u101 101) 109)⟩,⟨Z3384,(R (R Z7577 u24 24) u64 64),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3722,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4773 u15 15),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1822,Z5594,Z1822,Z1822⟩,⟨(R u49 Z2586 49),Z6839,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z189,Z3975,Z189,Z189⟩,⟨Z1160,Z4962,Z1160,Z1160⟩,⟨(R u103 Z2012 103),(R Z6128 u92 92),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨Z2841,(R Z7240 u92 92),Z2841,Z2841⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4172,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1360,Z5123,Z1360,Z1360⟩,⟨Z2220,(R (R Z6340 u16 16) u80 80),Z2220,Z2220⟩,⟨(R u124 Z3090 124),(R (R (R (R Z7443 u16 16) u64 64) u80 80) u92 92),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨Z554,Z4423,Z554,Z554⟩,⟨(R u93 Z1532 93),(R (R Z5335 u20 20) u84 84),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R (R (R Z2458 u16 16) u46 46) u64 64),Z6584,(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩,⟨Z3455,(R Z7662 u24 24),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3767,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z933 u84 84),Z4813,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1838,Z5668,Z1838,Z1838⟩,⟨Z2626,(R Z6862 u64 64),Z2626,Z2626⟩⟩,⟨⟨Z259,Z4028,Z259,Z259⟩,⟨Z1197,Z4997,Z1197,Z1197⟩,⟨(R u103 (R u102 Z2057 102) 103),Z6212,(R u103 (R u102 Z2057 102) 103),(R u103 (R u102 Z2057 102) 103)⟩,⟨Z2879,Z7323,Z2879,Z2879⟩⟩,⟨⟨(R Z403 u80 80),(R Z4215 u15 15),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R Z1407 u92 92),(R (R (R Z5195 u15 15) u20 20) u84 84),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨Z2241,Z6392,Z2241,Z2241⟩,⟨(R u62 (R (R Z3183 u46 46) u61 61) 62),(R (R Z7461 u16 16) u80 80),(R u62 (R (R Z3183 u46 46) u61 61) 62),(R u62 (R (R Z3183 u46 46) u61 61) 62)⟩⟩,⟨⟨Z574,Z4471,Z574,Z574⟩,⟨Z1606,(R (R Z5378 u20 20) u84 84),Z1606,Z1606⟩,⟨(R u49 Z2490 49),Z6656,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3531,(R Z7706 u92 92),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3820,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1042,Z4906,Z1042,Z1042⟩,⟨Z1858,(R (R Z5970 u16 16) u80 80),Z1858,Z1858⟩,⟨(R u49 Z2693 49),(R (R Z6939 u16 16) u80 80),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z290,Z4079,Z290,Z290⟩,⟨Z1251,(R Z5062 u15 15),Z1251,Z1251⟩,⟨Z2073,Z6272,Z2073,Z2073⟩,⟨(R u49 Z2908 49),(R (R Z7406 u16 16) u80 80),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u42 Z472 42),(R (R Z4266 u20 20) u84 84),(R u42 Z472 42),(R u42 Z472 42)⟩,⟨(R u29 Z1473 29),(R Z5229 u15 15),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u124 Z2278 124),(R Z6468 u24 24),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3324,(R (R Z7480 u16 16) u80 80),Z3324,Z3324⟩⟩,⟨⟨(R Z615 u92 92),Z4572,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5450,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2516 113),Z6756,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3596,Z7769,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3654,Z7818,(R u65 Z21 65)⟩,⟨Z722,Z4747,Z722,Z722⟩,⟨(R u103 Z1796 103),Z5532,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2553 113),(R (R Z6790 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z164 u20 20),Z3877,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1135,(R (R Z4939 u20 20) u84 84),Z1135,Z1135⟩,⟨(R u102 Z1967 102),(R Z6060 u92 92),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u63 Z2792 63),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u63 Z2792 63),(R u63 Z2792 63)⟩⟩,⟨⟨(R u103 Z341 103),Z4140,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1323,Z5102,Z1323,Z1323⟩,⟨Z2198,(R (R Z6318 u16 16) u80 80),Z2198,Z2198⟩,⟨(R u124 Z3029 124),(R (R (R Z7430 u16 16) u24 24) u80 80),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R Z538 u15 15),Z4328,(R Z538 u15 15),(R Z538 u15 15)⟩,⟨(R u29 Z1503 29),(R Z5299 u15 15),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2382,Z6541,Z2382,Z2382⟩,⟨Z3395,(R Z7617 u64 64),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3737,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z883,(R (R Z4785 u20 20) u84 84),Z883,Z883⟩,⟨Z1826,Z5604,Z1826,Z1826⟩,⟨(R u49 Z2590 49),Z6843,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z193 u84 84),(R Z3982 u15 15),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R Z1172 u24 24),Z4969,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u103 (R Z2024 u101 101) 103),Z6152,(R u103 (R Z2024 u101 101) 103),(R u103 (R Z2024 u101 101) 103)⟩,⟨(R (R Z2864 u24 24) u64 64),Z7259,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨Z380,(R (R (R Z4190 u15 15) u20 20) u84 84),Z380,Z380⟩,⟨Z1365,Z5138,Z1365,Z1365⟩,⟨Z2225,(R (R (R Z6345 u16 16) u64 64) u80 80),Z2225,Z2225⟩,⟨(R u124 (R Z3100 u92 92) 124),(R (R Z7447 u16 16) u80 80),(R u124 (R Z3100 u92 92) 124),(R u124 (R Z3100 u92 92) 124)⟩⟩,⟨⟨Z558,Z4427,Z558,Z558⟩,⟨(R u29 Z1555 29),(R (R Z5346 u20 20) u84 84),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2467,(R Z6597 u64 64),Z2467,Z2467⟩,⟨Z3489,(R Z7668 u24 24),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3774,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z954,Z4826,Z954,Z954⟩,⟨Z1846,Z5738,Z1846,Z1846⟩,⟨(R Z2651 u20 20),Z6869,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z275,Z4050,Z275,Z275⟩,⟨Z1229,Z5007,Z1229,Z1229⟩,⟨(R u103 Z2061 103),(R Z6232 u64 64),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2883,(R Z7345 u92 92),Z2883,Z2883⟩⟩,⟨⟨(R u1 Z414 1),(R Z4233 u15 15),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1411 u92 92),(R (R (R Z5202 u15 15) u20 20) u84 84),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u42 Z2246 42),Z6412,(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z7465 u16 16) u80 80),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z581,Z4495,Z581,Z581⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5418,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2497 49),Z6680,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3561,Z7733,Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3827,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u93 Z1070 93),Z4911,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1862,(R Z5984 u24 24),Z1862,Z1862⟩,⟨(R u62 Z2736 62),(R (R Z6944 u16 16) u80 80),(R u62 Z2736 62),(R u62 Z2736 62)⟩⟩,⟨⟨Z294,Z4084,Z294,Z294⟩,⟨(R u29 Z1255 29),(R Z5069 u15 15),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u45 (R u42 Z2090 42) 45),(R (R Z6296 u16 16) u80 80),(R u45 (R u42 Z2090 42) 45),(R u45 (R u42 Z2090 42) 45)⟩,⟨Z2942,(R (R (R Z7410 u16 16) u64 64) u80 80),Z2942,Z2942⟩⟩,⟨⟨Z488,(R (R Z4274 u20 20) u84 84),Z488,Z488⟩,⟨(R u93 Z1485 93),(R Z5237 u15 15),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2290 u106 106),(R Z6484 u24 24),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3333,(R (R (R Z7485 u16 16) u64 64) u80 80),Z3333,Z3333⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4675,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5460,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2521 113),Z6769,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3616,(R Z7775 u64 64),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3691,(R Z7847 u64 64),(R u65 Z25 65)⟩,⟨(R Z773 u80 80),Z4755,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u103 Z1808 103),Z5545,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2557 113),Z6809,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z172,Z3881,Z172,Z172⟩,⟨Z1140,(R (R Z4946 u20 20) u84 84),Z1140,Z1140⟩,⟨(R u102 (R Z1971 u101 101) 102),Z6076,(R u102 (R Z1971 u101 101) 102),(R u102 (R Z1971 u101 101) 102)⟩,⟨(R Z2810 u39 39),(R (R Z7188 u16 16) u80 80),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u103 Z345 103),Z4147,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1350,Z5109,Z1350,Z1350⟩,⟨Z2210,(R (R Z6324 u16 16) u80 80),Z2210,Z2210⟩,⟨(R Z3051 u127 127),(R (R (R Z7435 u16 16) u80 80) u92 92),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z543,Z4352,Z543,Z543⟩,⟨(R u62 (R u29 Z1507 29) 62),(R (R Z5317 u20 20) u84 84),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u109 Z2409 109),Z6556,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3422,(R Z7645 u24 24),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3758,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z907 u20 20),(R (R Z4789 u20 20) u84 84),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1830,Z5638,Z1830,Z1830⟩,⟨(R u113 Z2604 113),Z6850,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z3988 u20 20) u84 84),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1181,Z4979,Z1181,Z1181⟩,⟨(R u103 (R Z2029 u101 101) 103),Z6180,(R u103 (R Z2029 u101 101) 103),(R u103 (R Z2029 u101 101) 103)⟩,⟨Z2871,(R (R (R Z7295 u16 16) u24 24) u80 80),Z2871,Z2871⟩⟩,⟨⟨Z386,(R Z4198 u15 15),Z386,Z386⟩,⟨Z1374,Z5151,Z1374,Z1374⟩,⟨Z2232,(R Z6356 u24 24),Z2232,Z2232⟩,⟨(R u124 (R Z3104 u92 92) 124),(R (R Z7451 u16 16) u80 80),(R u124 (R Z3104 u92 92) 124),(R u124 (R Z3104 u92 92) 124)⟩⟩,⟨⟨Z562,Z4446,Z562,Z562⟩,⟨(R u63 (R u29 Z1568 29) 63),(R (R Z5353 u20 20) u84 84),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨Z2475,Z6620,Z2475,Z2475⟩,⟨Z3498,(R Z7674 u24 24),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3797,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z962,Z4834,Z962,Z962⟩,⟨Z1850,Z5874,Z1850,Z1850⟩,⟨(R u124 Z2659 124),(R Z6882 u64 64),(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨(R u102 Z282 102),Z4062,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1236,Z5017,Z1236,Z1236⟩,⟨(R u103 Z2065 103),Z6240,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨Z2887,Z7371,Z2887,Z2887⟩⟩,⟨⟨(R u65 Z446 65),(R Z4239 u15 15),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1425,(R Z5210 u15 15),Z1425,Z1425⟩,⟨(R u42 Z2255 42),Z6428,(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨(R u124 Z3307 124),(R (R Z7469 u16 16) u80 80),(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩,⟨⟨(R Z591 u16 16),Z4516,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1647,Z5426,Z1647,Z1647⟩,⟨(R u113 Z2508 113),(R Z6700 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3581,Z7741,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3850,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 Z1083 93),(R (R (R Z4921 u15 15) u20 20) u84 84),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1866,Z6000,Z1866,Z1866⟩,⟨(R u62 Z2752 62),(R (R Z7053 u16 16) u80 80),(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨(R (R Z322 u15 15) u39 39),Z4103,(R (R Z322 u15 15) u39 39),(R (R Z322 u15 15) u39 39)⟩,⟨(R u93 Z1281 93),(R (R Z5078 u20 20) u84 84),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2133 u106 106),(R (R (R Z6302 u16 16) u24 24) u80 80),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u62 (R u42 Z2965 42) 62),(R (R Z7415 u16 16) u80 80),(R u62 (R u42 Z2965 42) 62),(R u62 (R u42 Z2965 42) 62)⟩⟩,⟨⟨Z499,(R (R Z4292 u20 20) u84 84),Z499,Z499⟩,⟨(R u93 Z1489 93),(R Z5247 u15 15),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2313 109),(R Z6500 u92 92),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3351,(R Z7505 u24 24),Z3351,Z3351⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4694,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1735 u38 38),Z5494,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u49 Z2525 49),(R Z6778 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3620,Z7782,Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3641,Z7798,(R u1 Z10 1)⟩,⟨(R (R Z695 u16 16) u46 46),Z4737,(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨(R Z1762 u106 106),Z5511,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2530 49),(R (R Z6783 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z141,Z3861,Z141,Z141⟩,⟨(R Z1116 u24 24),(R Z4926 u15 15),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R (R Z1894 u38 38) u39 39),Z6020,(R (R Z1894 u38 38) u39 39),(R (R Z1894 u38 38) u39 39)⟩,⟨(R u102 Z2772 102),(R (R Z7072 u16 16) u80 80),(R u102 Z2772 102),(R u102 Z2772 102)⟩⟩,⟨⟨Z331,(R (R Z4126 u20 20) u84 84),Z331,Z331⟩,⟨Z1304,Z5089,Z1304,Z1304⟩,⟨(R (R u42 Z2157 42) u46 46),(R (R Z6309 u16 16) u80 80),(R (R u42 Z2157 42) u46 46),(R (R u42 Z2157 42) u46 46)⟩,⟨(R u63 Z3011 63),(R (R (R (R Z7423 u16 16) u24 24) u80 80) u92 92),(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨(R Z509 u106 106),(R (R Z4297 u20 20) u84 84),(R Z509 u106 106),(R Z509 u106 106)⟩,⟨(R u93 Z1494 93),(R Z5258 u15 15),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2320 109),(R Z6520 u92 92),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3375,(R Z7551 u64 64),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3716,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4770 u15 15),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1819,Z5587,Z1819,Z1819⟩,⟨(R u49 Z2577 49),(R Z6831 u92 92),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z182,Z3886,Z182,Z182⟩,⟨Z1146,Z4954,Z1146,Z1146⟩,⟨(R u103 Z2008 103),(R (R Z6110 u16 16) u80 80),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u103 Z2832 103),(R (R Z7199 u16 16) u80 80),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z357,Z4167,Z357,Z357⟩,⟨(R Z1357 u92 92),Z5117,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2217,(R (R Z6334 u16 16) u80 80),Z2217,Z2217⟩,⟨(R u124 Z3084 124),(R (R (R Z7440 u16 16) u80 80) u92 92),(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨Z548,Z4384,Z548,Z548⟩,⟨(R u93 Z1528 93),(R (R Z5329 u20 20) u84 84),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6573,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3451,(R (R Z7659 u24 24) u64 64),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3763,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z930 u84 84),Z4802,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1835,Z5659,Z1835,Z1835⟩,⟨(R u113 Z2615 113),Z6857,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z250,Z4012,Z250,Z250⟩,⟨Z1193,Z4987,Z1193,Z1193⟩,⟨Z2050,Z6200,Z2050,Z2050⟩,⟨Z2876,(R (R Z7301 u16 16) u80 80),Z2876,Z2876⟩⟩,⟨⟨(R Z400 u80 80),(R Z4210 u15 15),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1400,Z5183,Z1400,Z1400⟩,⟨Z2238,Z6376,Z2238,Z2238⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R Z7456 u16 16) u80 80),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨Z568,Z4454,Z568,Z568⟩,⟨(R u93 Z1591 93),(R (R Z5368 u20 20) u84 84),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R Z2485 u80 80),Z6644,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3525,(R Z7691 u92 92),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3813,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z985 u84 84),Z4855,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1855,Z5964,Z1855,Z1855⟩,⟨(R Z2677 u84 84),(R (R (R Z6934 u16 16) u24 24) u80 80),(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨Z287,Z4074,Z287,Z287⟩,⟨Z1247,(R Z5058 u15 15),Z1247,Z1247⟩,⟨(R u102 Z2070 102),Z6260,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨Z2893,(R (R Z7402 u16 16) u80 80),Z2893,Z2893⟩⟩,⟨⟨(R u42 Z466 42),(R (R Z4262 u20 20) u84 84),(R u42 Z466 42),(R u42 Z466 42)⟩,⟨(R u29 Z1468 29),(R Z5218 u15 15),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u124 Z2274 124),(R Z6456 u24 24),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3318,(R (R Z7475 u16 16) u80 80),Z3318,Z3318⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),Z4538,(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨(R (R Z1657 u80 80) u92 92),Z5439,(R (R Z1657 u80 80) u92 92),(R (R Z1657 u80 80) u92 92)⟩,⟨(R u113 Z2513 113),(R (R Z6749 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3591,(R Z7758 u64 64),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3647,(R Z7807 u64 64),(R u1 Z18 1)⟩,⟨(R Z719 u80 80),Z4741,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R Z1788 u39 39),Z5521,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2550 113),(R (R Z6787 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z159,Z3874,Z159,Z159⟩,⟨Z1124,(R Z4933 u15 15),Z1124,Z1124⟩,⟨(R u102 Z1964 102),(R (R Z6042 u16 16) u80 80),(R u102 Z1964 102),(R u102 Z1964 102)⟩,⟨(R Z2782 u126 126),(R (R Z7076 u16 16) u80 80),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u103 Z335 103),Z4136,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1316,Z5096,Z1316,Z1316⟩,⟨Z2189,(R (R Z6314 u16 16) u80 80),Z2189,Z2189⟩,⟨(R u63 Z3018 63),(R (R (R Z7427 u16 16) u24 24) u80 80),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z515,Z4318,Z515,Z515⟩,⟨(R u93 Z1499 93),(R Z5272 u15 15),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 (R u102 Z2357 102) 109),Z6533,(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,⟨Z3385,(R (R Z7587 u64 64) u92 92),Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z35,Z3729,Z35,Z35⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4774 u15 15),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1823,Z5598,Z1823,Z1823⟩,⟨(R u49 Z2587 49),Z6840,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z190 u84 84),Z3978,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1167,Z4966,Z1167,Z1167⟩,⟨(R u103 Z2013 103),Z6132,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2843,Z7248,Z2843,Z2843⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4173,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1362,Z5127,Z1362,Z1362⟩,⟨Z2222,(R (R Z6341 u16 16) u80 80),Z2222,Z2222⟩,⟨(R u124 Z3092 124),(R (R Z7444 u16 16) u80 80),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z555,Z4424,Z555,Z555⟩,⟨(R u93 Z1534 93),(R (R Z5340 u20 20) u84 84),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),Z6588,(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,⟨Z3456,(R Z7663 u24 24),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3769,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z934,Z4814,Z934,Z934⟩,⟨Z1840,Z5711,Z1840,Z1840⟩,⟨Z2628,Z6863,Z2628,Z2628⟩⟩,⟨⟨Z261,Z4031,Z261,Z261⟩,⟨Z1198,Z4998,Z1198,Z1198⟩,⟨(R u103 (R u102 Z2058 102) 103),Z6216,(R u103 (R u102 Z2058 102) 103),(R u103 (R u102 Z2058 102) 103)⟩,⟨Z2880,(R Z7336 u24 24),Z2880,Z2880⟩⟩,⟨⟨(R Z404 u80 80),(R Z4216 u15 15),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R Z1408 u92 92),(R (R (R Z5196 u15 15) u20 20) u84 84),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨Z2242,Z6396,Z2242,Z2242⟩,⟨(R u63 Z3228 63),(R (R Z7462 u16 16) u80 80),(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨Z575,Z4475,Z575,Z575⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R Z5403 u20 20) u84 84),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u49 Z2492 49),Z6660,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3536,(R (R Z7711 u64 64) u92 92),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3823,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u29 Z1044 29),Z4907,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1859,(R (R Z5972 u16 16) u80 80),Z1859,Z1859⟩,⟨(R u113 Z2708 113),(R (R Z6940 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u102 Z291 102),Z4080,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R Z1252 u84 84),(R Z5063 u15 15),(R Z1252 u84 84),(R Z1252 u84 84)⟩,⟨Z2075,Z6276,Z2075,Z2075⟩,⟨(R u113 Z2921 113),(R (R Z7407 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u42 Z475 42),(R (R Z4270 u20 20) u84 84),(R u42 Z475 42),(R u42 Z475 42)⟩,⟨(R u29 Z1475 29),(R Z5230 u15 15),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u124 Z2285 124),(R Z6472 u24 24),(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨Z3325,(R (R Z7481 u16 16) u80 80),Z3325,Z3325⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),Z4573,(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5454,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2517 113),Z6758,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3613,Z7770,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3656,(R Z7822 u64 64),(R u65 Z22 65)⟩,⟨Z767,(R Z4751 u15 15),Z767,Z767⟩,⟨(R u103 Z1797 103),Z5536,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2554 113),(R (R Z6791 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z165 u20 20),Z3878,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1136,(R (R Z4940 u20 20) u84 84),Z1136,Z1136⟩,⟨(R u102 Z1968 102),Z6064,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u63 Z2796 63),(R (R Z7117 u24 24) u64 64),(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R u103 Z342 103),Z4143,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1327,Z5103,Z1327,Z1327⟩,⟨Z2199,(R (R Z6320 u16 16) u80 80),Z2199,Z2199⟩,⟨(R u124 Z3033 124),(R (R (R Z7431 u16 16) u24 24) u80 80),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z539,Z4332,Z539,Z539⟩,⟨(R u62 (R u29 Z1504 29) 62),(R Z5303 u15 15),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u45 Z2383 45),Z6544,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3399,(R (R Z7636 u24 24) u92 92),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3739,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z904 u20 20),(R (R Z4786 u20 20) u84 84),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1827,Z5611,Z1827,Z1827⟩,⟨(R u49 Z2591 49),(R Z6847 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z194,(R Z3983 u15 15),Z194,Z194⟩,⟨(R Z1173 u24 24),Z4973,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u103 (R Z2025 u101 101) 103),(R Z6168 u64 64),(R u103 (R Z2025 u101 101) 103),(R u103 (R Z2025 u101 101) 103)⟩,⟨(R (R Z2865 u24 24) u64 64),Z7265,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨Z382,(R (R (R Z4192 u15 15) u20 20) u84 84),Z382,Z382⟩,⟨Z1368,Z5142,Z1368,Z1368⟩,⟨Z2229,(R (R (R Z6346 u16 16) u64 64) u80 80),Z2229,Z2229⟩,⟨(R u124 (R Z3101 u92 92) 124),(R (R Z7448 u16 16) u80 80),(R u124 (R Z3101 u92 92) 124),(R u124 (R Z3101 u92 92) 124)⟩⟩,⟨⟨Z559,Z4430,Z559,Z559⟩,⟨(R u63 (R u29 Z1557 29) 63),(R (R Z5347 u20 20) u84 84),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨Z2469,Z6604,Z2469,Z2469⟩,⟨Z3491,(R Z7670 u24 24),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3793,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z957 u20 20),Z4827,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1847,Z5739,Z1847,Z1847⟩,⟨(R (R Z2652 u20 20) u60 60),Z6872,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z276,Z4051,Z276,Z276⟩,⟨Z1230,Z5008,Z1230,Z1230⟩,⟨(R u103 Z2062 103),(R (R Z6233 u16 16) u80 80),(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2884,Z7354,Z2884,Z2884⟩⟩,⟨⟨Z429,(R Z4235 u15 15),Z429,Z429⟩,⟨Z1414,(R (R (R Z5203 u15 15) u20 20) u84 84),Z1414,Z1414⟩,⟨Z2247,Z6416,Z2247,Z2247⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z7466 u16 16) u80 80),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z585,Z4496,Z585,Z585⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5419,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2505 49),(R Z6688 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3566,Z7734,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3829,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u93 Z1076 93),Z4915,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1863,(R Z5988 u92 92),Z1863,Z1863⟩,⟨(R u62 Z2743 62),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨Z300,Z4098,Z300,Z300⟩,⟨(R u29 Z1266 29),(R (R Z5074 u20 20) u84 84),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u109 Z2121 109),(R (R Z6298 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2946,(R (R (R Z7411 u16 16) u24 24) u80 80),Z2946,Z2946⟩⟩,⟨⟨Z491,(R (R Z4275 u20 20) u84 84),Z491,Z491⟩,⟨(R u93 Z1486 93),(R Z5241 u15 15),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2302 45),(R Z6488 u24 24),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3335,(R (R Z7486 u16 16) u80 80),Z3335,Z3335⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4676,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5467,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2522,Z6770,Z2522,Z2522⟩,⟨Z3617,Z7776,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3707,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z774 u80 80),Z4757,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u103 Z1809 103),Z5546,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2558 113),(R Z6822 u24 24),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z174,Z3882,Z174,Z174⟩,⟨Z1142,(R (R Z4947 u20 20) u84 84),Z1142,Z1142⟩,⟨(R u102 (R Z1972 u101 101) 102),Z6092,(R u102 (R Z1972 u101 101) 102),(R u102 (R Z1972 u101 101) 102)⟩,⟨(R u103 Z2816 103),(R (R (R Z7191 u16 16) u80 80) u92 92),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u103 Z346 103),Z4148,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1353,Z5110,Z1353,Z1353⟩,⟨Z2211,(R (R Z6325 u16 16) u80 80),Z2211,Z2211⟩,⟨(R u124 Z3079 124),(R (R (R Z7436 u16 16) u80 80) u92 92),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z544,Z4374,Z544,Z544⟩,⟨(R u29 Z1508 29),(R (R Z5321 u20 20) u84 84),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6560,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3424,(R Z7646 u24 24),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3759,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z908,(R (R Z4793 u20 20) u84 84),Z908,Z908⟩,⟨Z1831,Z5639,Z1831,Z1831⟩,⟨(R u113 Z2605 113),Z6851,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3992,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1182,Z4980,Z1182,Z1182⟩,⟨Z2030,Z6184,Z2030,Z2030⟩,⟨Z2872,(R (R (R Z7296 u16 16) u80 80) u92 92),Z2872,Z2872⟩⟩,⟨⟨Z389,(R Z4200 u15 15),Z389,Z389⟩,⟨Z1375,Z5152,Z1375,Z1375⟩,⟨Z2234,(R Z6360 u92 92),Z2234,Z2234⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z563,Z4447,Z563,Z563⟩,⟨(R u93 Z1580 93),(R (R Z5358 u20 20) u84 84),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2478,Z6624,Z2478,Z2478⟩,⟨Z3500,(R Z7678 u24 24),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3799,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z979,Z4838,Z979,Z979⟩,⟨Z1851,Z5930,Z1851,Z1851⟩,⟨(R u124 Z2662 124),(R (R Z6886 u16 16) u80 80),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u102 Z283 102),Z4063,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1237,Z5042,Z1237,Z1237⟩,⟨(R u103 Z2066 103),Z6244,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨Z2889,(R Z7376 u64 64),Z2889,Z2889⟩⟩,⟨⟨(R u65 Z447 65),(R Z4240 u15 15),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1435 u20 20) u60 60),(R Z5211 u15 15),(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨(R u42 Z2257 42),Z6440,(R u42 Z2257 42),(R u42 Z2257 42)⟩,⟨(R u124 Z3308 124),(R (R Z7470 u16 16) u80 80),(R u124 Z3308 124),(R u124 Z3308 124)⟩⟩,⟨⟨Z593,Z4531,Z593,Z593⟩,⟨(R (R Z1653 u80 80) u92 92),Z5427,(R (R Z1653 u80 80) u92 92),(R (R Z1653 u80 80) u92 92)⟩,⟨(R u113 Z2509 113),Z6704,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3582,Z7742,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3852,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1095,(R Z4922 u15 15),Z1095,Z1095⟩,⟨Z1867,Z6004,Z1867,Z1867⟩,⟨(R Z2757 u38 38),(R (R Z7068 u16 16) u80 80),(R Z2757 u38 38),(R Z2757 u38 38)⟩⟩,⟨⟨(R Z323 u39 39),Z4104,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u93 Z1286 93),(R (R Z5082 u20 20) u84 84),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u42 Z2150 42),(R (R (R Z6304 u16 16) u24 24) u80 80),(R u42 Z2150 42),(R u42 Z2150 42)⟩,⟨(R u124 Z2976 124),(R (R Z7416 u16 16) u80 80),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z502,(R (R Z4293 u20 20) u84 84),Z502,Z502⟩,⟨(R u93 Z1490 93),(R Z5248 u15 15),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2314 109),(R Z6504 u92 92),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3352,(R (R Z7511 u24 24) u64 64),Z3352,Z3352⟩⟩,⟨⟨Z671,Z4696,Z671,Z671⟩,⟨(R u102 Z1750 102),Z5495,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u49 Z2526 49),(R (R Z6779 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3632,Z7785,Z3632,Z3632⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3642,(R Z7802 u64 64),(R u1 Z11 1)⟩,⟨Z714,Z4738,Z714,Z714⟩,⟨Z1765,Z5515,Z1765,Z1765⟩,⟨(R u49 Z2531 49),(R (R Z6784 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z146,Z3866,Z146,Z146⟩,⟨(R Z1117 u24 24),(R Z4927 u15 15),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u102 Z1961 102),Z6024,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨Z2773,(R (R Z7073 u16 16) u80 80),Z2773,Z2773⟩⟩,⟨⟨Z332,(R (R Z4128 u20 20) u84 84),Z332,Z332⟩,⟨Z1307,Z5090,Z1307,Z1307⟩,⟨(R (R u42 Z2158 42) u46 46),(R (R Z6310 u16 16) u80 80),(R (R u42 Z2158 42) u46 46),(R (R u42 Z2158 42) u46 46)⟩,⟨(R u63 Z3012 63),(R (R (R Z7424 u16 16) u24 24) u80 80),(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩,⟨⟨(R Z510 u106 106),(R (R Z4298 u20 20) u84 84),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u93 Z1495 93),(R Z5262 u15 15),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2321 109),(R Z6524 u92 92),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3378,(R Z7560 u64 64),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3718,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4771 u15 15),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1820,Z5588,Z1820,Z1820⟩,⟨(R u49 Z2578 49),(R Z6833 u92 92),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z185,Z3958,Z185,Z185⟩,⟨Z1147,Z4955,Z1147,Z1147⟩,⟨(R u103 Z2009 103),(R (R Z6112 u16 16) u80 80),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R Z2835 u127 127),(R (R Z7200 u16 16) u80 80),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z360,Z4168,Z360,Z360⟩,⟨Z1358,Z5121,Z1358,Z1358⟩,⟨Z2218,(R (R Z6336 u16 16) u80 80),Z2218,Z2218⟩,⟨(R u124 Z3086 124),(R (R (R Z7441 u16 16) u80 80) u92 92),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨Z550,Z4402,Z550,Z550⟩,⟨(R u93 Z1529 93),(R (R Z5330 u20 20) u84 84),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2435,Z6576,Z2435,Z2435⟩,⟨Z3452,(R Z7660 u24 24),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3764,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z931 u84 84),Z4808,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1836,Z5666,Z1836,Z1836⟩,⟨(R u113 Z2616 113),Z6858,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z255,Z4026,Z255,Z255⟩,⟨Z1195,Z4992,Z1195,Z1195⟩,⟨(R (R Z2053 u38 38) u39 39),Z6204,(R (R Z2053 u38 38) u39 39),(R (R Z2053 u38 38) u39 39)⟩,⟨Z2877,(R (R Z7305 u16 16) u80 80),Z2877,Z2877⟩⟩,⟨⟨(R Z401 u80 80),(R Z4211 u15 15),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1403,(R (R (R Z5193 u15 15) u20 20) u84 84),Z1403,Z1403⟩,⟨Z2239,Z6384,Z2239,Z2239⟩,⟨(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),(R (R Z7459 u16 16) u80 80),(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z569,Z4456,Z569,Z569⟩,⟨(R u93 Z1593 93),(R (R Z5376 u20 20) u84 84),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R Z2486 u80 80),Z6648,(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3527,(R (R Z7696 u64 64) u92 92),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3816,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z986 u84 84),(R Z4904 u15 15),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1856,Z5968,Z1856,Z1856⟩,⟨(R u49 Z2682 49),(R (R (R Z6935 u16 16) u80 80) u92 92),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u102 Z288 102),Z4075,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R Z1248 u84 84),(R Z5060 u15 15),(R Z1248 u84 84),(R Z1248 u84 84)⟩,⟨(R u102 Z2071 102),Z6264,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u49 Z2895 49),(R (R Z7403 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z470,(R (R Z4263 u20 20) u84 84),Z470,Z470⟩,⟨(R u29 Z1470 29),(R Z5224 u15 15),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u124 Z2276 124),(R Z6460 u24 24),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3319,(R (R Z7477 u16 16) u80 80),Z3319,Z3319⟩⟩,⟨⟨(R Z613 u80 80),Z4567,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R (R Z1658 u80 80) u92 92),Z5443,(R (R Z1658 u80 80) u92 92),(R (R Z1658 u80 80) u92 92)⟩,⟨(R u113 Z2514 113),Z6754,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3594,(R Z7762 u64 64),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3649,(R Z7816 u64 64),(R u65 Z19 65)⟩,⟨(R Z720 u80 80),Z4745,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1789,Z5527,Z1789,Z1789⟩,⟨(R u113 Z2551 113),(R (R Z6788 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z162 u20 20),Z3875,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1133,(R (R Z4937 u20 20) u84 84),Z1133,Z1133⟩,⟨(R u102 Z1965 102),(R (R Z6044 u16 16) u80 80),(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨Z2787,(R (R Z7078 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨(R u103 Z336 103),Z4138,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1321,Z5097,Z1321,Z1321⟩,⟨Z2191,(R (R Z6316 u16 16) u80 80),Z2191,Z2191⟩,⟨(R Z3023 u60 60),(R (R (R Z7428 u16 16) u24 24) u80 80),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z522,Z4319,Z522,Z522⟩,⟨(R u29 Z1501 29),(R Z5273 u15 15),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2359 109),Z6536,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3393,(R Z7596 u64 64),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3733,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4780 u15 15),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1824,Z5602,Z1824,Z1824⟩,⟨(R u49 Z2588 49),Z6841,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z191 u84 84),Z3979,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R Z1169 u24 24),Z4967,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u103 Z2021 103),Z6144,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2846,Z7249,Z2846,Z2846⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4175,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1363,Z5128,Z1363,Z1363⟩,⟨Z2223,(R (R Z6342 u16 16) u80 80),Z2223,Z2223⟩,⟨(R u124 Z3095 124),(R (R Z7445 u16 16) u80 80),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨Z556,Z4425,Z556,Z556⟩,⟨Z1553,(R (R Z5341 u20 20) u84 84),Z1553,Z1553⟩,⟨(R (R (R Z2461 u16 16) u46 46) u64 64),Z6592,(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R (R Z2461 u16 16) u46 46) u64 64)⟩,⟨Z3458,(R (R Z7666 u24 24) u64 64),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3771,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z936,Z4815,Z936,Z936⟩,⟨Z1843,Z5712,Z1843,Z1843⟩,⟨(R Z2649 u60 60),Z6864,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R Z269 u38 38),Z4032,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1199,Z5002,Z1199,Z1199⟩,⟨(R u103 (R u102 Z2059 102) 103),Z6224,(R u103 (R u102 Z2059 102) 103),(R u103 (R u102 Z2059 102) 103)⟩,⟨Z2881,(R (R Z7342 u24 24) u64 64),Z2881,Z2881⟩⟩,⟨⟨(R Z405 u80 80),(R Z4229 u15 15),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R Z1409 u92 92),(R (R (R Z5197 u15 15) u20 20) u84 84),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u42 Z2243 42),(R Z6401 u24 24),(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R u63 Z3229 63),(R (R Z7463 u16 16) u80 80),(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨Z579,Z4476,Z579,Z579⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R Z5404 u20 20) u84 84),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u49 Z2493 49),Z6664,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3540,(R (R Z7717 u64 64) u92 92),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3825,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u29 Z1051 29),Z4908,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1860,Z5976,Z1860,Z1860⟩,⟨(R Z2731 u101 101),(R (R Z6941 u16 16) u80 80),(R Z2731 u101 101),(R Z2731 u101 101)⟩⟩,⟨⟨(R u102 Z292 102),Z4082,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R Z1253 u84 84),(R Z5067 u15 15),(R Z1253 u84 84),(R Z1253 u84 84)⟩,⟨Z2083,Z6284,Z2083,Z2083⟩,⟨(R u113 Z2933 113),(R (R Z7408 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u42 Z478 42),(R (R Z4272 u20 20) u84 84),(R u42 Z478 42),(R u42 Z478 42)⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z5235 u15 15),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u124 Z2287 124),(R Z6476 u24 24),(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨Z3327,(R (R (R Z7482 u16 16) u64 64) u80 80),Z3327,Z3327⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),Z4575,(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5458,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2518 113),(R Z6763 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3614,Z7771,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3660,(R Z7826 u64 64),(R u65 Z23 65)⟩,⟨(R Z771 u80 80),(R (R Z4752 u20 20) u84 84),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u103 Z1798 103),Z5537,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2555 113),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z166 u20 20),Z3879,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1137,(R (R Z4941 u20 20) u84 84),Z1137,Z1137⟩,⟨(R u102 Z1969 102),Z6068,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u63 Z2802 63),(R (R Z7173 u16 16) u80 80),(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨Z343,Z4144,Z343,Z343⟩,⟨Z1330,Z5104,Z1330,Z1330⟩,⟨Z2203,(R (R Z6321 u16 16) u80 80),Z2203,Z2203⟩,⟨(R u124 Z3034 124),(R (R (R Z7432 u16 16) u24 24) u80 80),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z541,Z4346,Z541,Z541⟩,⟨(R u29 Z1505 29),(R (R Z5314 u20 20) u84 84),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6548,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3403,(R (R (R Z7642 u24 24) u64 64) u92 92),Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3741,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z905 u20 20),(R (R Z4787 u20 20) u84 84),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1828,Z5612,Z1828,Z1828⟩,⟨(R u113 Z2602 113),Z6848,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u1 Z195 1),(R Z3984 u15 15),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1179,Z4974,Z1179,Z1179⟩,⟨(R u103 (R Z2026 u101 101) 103),Z6172,(R u103 (R Z2026 u101 101) 103),(R u103 (R Z2026 u101 101) 103)⟩,⟨Z2868,Z7266,Z2868,Z2868⟩⟩,⟨⟨Z383,(R Z4194 u15 15),Z383,Z383⟩,⟨Z1369,Z5143,Z1369,Z1369⟩,⟨Z2230,(R (R (R Z6348 u16 16) u64 64) u80 80),Z2230,Z2230⟩,⟨(R u124 (R Z3102 u92 92) 124),(R (R Z7449 u16 16) u80 80),(R u124 (R Z3102 u92 92) 124),(R u124 (R Z3102 u92 92) 124)⟩⟩,⟨⟨Z560,Z4431,Z560,Z560⟩,⟨(R u29 Z1564 29),(R (R Z5348 u20 20) u84 84),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2472,Z6608,Z2472,Z2472⟩,⟨Z3493,(R (R Z7672 u24 24) u64 64),Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z87,Z3794,Z87,Z87⟩,⟨(R Z959 u20 20),Z4828,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1848,Z5775,Z1848,Z1848⟩,⟨(R (R Z2653 u20 20) u60 60),(R Z6873 u64 64),(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩⟩,⟨⟨(R u102 Z277 102),(R Z4055 u15 15),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1231,Z5015,Z1231,Z1231⟩,⟨(R u103 Z2063 103),(R (R Z6234 u16 16) u80 80),(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨Z2885,Z7356,Z2885,Z2885⟩⟩,⟨⟨(R u65 Z434 65),(R Z4237 u15 15),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1416,(R (R (R Z5204 u15 15) u20 20) u84 84),Z1416,Z1416⟩,⟨Z2249,Z6420,Z2249,Z2249⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R (R Z7467 u16 16) u64 64) u80 80),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z586 u16 16),Z4514,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5420,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2506 113),Z6692,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3570,Z7735,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3830,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u93 Z1077 93),Z4916,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1864,Z5992,Z1864,Z1864⟩,⟨(R u62 Z2745 62),(R (R Z6981 u24 24) u64 64),(R u62 Z2745 62),(R u62 Z2745 62)⟩⟩,⟨⟨Z303,Z4099,Z303,Z303⟩,⟨(R u29 Z1267 29),(R (R Z5075 u20 20) u84 84),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u109 Z2122 109),(R (R Z6300 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u62 (R u42 Z2952 42) 62),(R (R (R Z7412 u16 16) u80 80) u92 92),(R u62 (R u42 Z2952 42) 62),(R u62 (R u42 Z2952 42) 62)⟩⟩,⟨⟨Z496,(R (R Z4276 u20 20) u84 84),Z496,Z496⟩,⟨(R u93 Z1487 93),(R Z5242 u15 15),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2305 45),(R (R Z6492 u24 24) u64 64),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3337,(R (R (R Z7487 u16 16) u64 64) u80 80),Z3337,Z3337⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4680,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5468,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2523 49),Z6771,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3618,Z7777,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3708,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z776,Z4758,Z776,Z776⟩,⟨(R u103 Z1810 103),Z5572,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨Z2574,(R (R Z6828 u24 24) u64 64),Z2574,Z2574⟩⟩,⟨⟨Z176,Z3883,Z176,Z176⟩,⟨Z1143,(R (R Z4948 u20 20) u84 84),Z1143,Z1143⟩,⟨(R u102 (R Z1973 u101 101) 102),(R Z6100 u64 64),(R u102 (R Z1973 u101 101) 102),(R u102 (R Z1973 u101 101) 102)⟩,⟨(R u103 Z2819 103),(R (R Z7192 u16 16) u80 80),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z347,Z4151,Z347,Z347⟩,⟨(R Z1354 u92 92),Z5111,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z2212,(R (R Z6328 u16 16) u80 80),Z2212,Z2212⟩,⟨(R u124 Z3080 124),(R (R (R Z7437 u16 16) u80 80) u92 92),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z545,Z4378,Z545,Z545⟩,⟨(R u62 (R u29 Z1509 29) 62),(R (R Z5322 u20 20) u84 84),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u109 Z2412 109),Z6564,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3427,(R (R Z7651 u24 24) u64 64),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3760,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z926,(R (R Z4794 u20 20) u84 84),Z926,Z926⟩,⟨Z1832,Z5643,Z1832,Z1832⟩,⟨(R u113 Z2612 113),Z6854,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3998,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1183,Z4981,Z1183,Z1183⟩,⟨Z2047,(R Z6188 u24 24),Z2047,Z2047⟩,⟨Z2873,(R (R Z7298 u16 16) u80 80),Z2873,Z2873⟩⟩,⟨⟨Z391,(R Z4203 u15 15),Z391,Z391⟩,⟨Z1380,Z5153,Z1380,Z1380⟩,⟨Z2235,Z6364,Z2235,Z2235⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7453 u16 16) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z564,Z4448,Z564,Z564⟩,⟨(R u93 Z1581 93),(R (R Z5359 u20 20) u84 84),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2482,Z6632,Z2482,Z2482⟩,⟨Z3503,(R (R Z7681 u24 24) u64 64),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3800,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z980,Z4839,Z980,Z980⟩,⟨Z1852,Z5934,Z1852,Z1852⟩,⟨(R u124 Z2665 124),(R (R Z6902 u16 16) u80 80),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z284,Z4067,Z284,Z284⟩,⟨Z1241,Z5043,Z1241,Z1241⟩,⟨(R u102 Z2067 102),(R Z6248 u24 24),(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨Z2890,(R Z7382 u64 64),Z2890,Z2890⟩⟩,⟨⟨Z455,(R (R Z4254 u20 20) u84 84),Z455,Z455⟩,⟨(R (R Z1437 u20 20) u60 60),(R Z5212 u15 15),(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨Z2260,Z6444,Z2260,Z2260⟩,⟨(R u124 Z3309 124),(R (R Z7471 u16 16) u80 80),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨Z595,Z4534,Z595,Z595⟩,⟨(R Z1654 u92 92),Z5432,(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨(R u113 Z2510 113),(R Z6708 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3585,(R Z7747 u64 64),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3854,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1101,(R Z4923 u15 15),Z1101,Z1101⟩,⟨Z1868,Z6008,Z1868,Z1868⟩,⟨(R u102 Z2763 102),(R (R Z7069 u16 16) u80 80),(R u102 Z2763 102),(R u102 Z2763 102)⟩⟩,⟨⟨Z328,Z4107,Z328,Z328⟩,⟨(R u93 Z1287 93),(R (R Z5083 u20 20) u84 84),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u42 Z2151 42),(R (R (R Z6305 u16 16) u80 80) u92 92),(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u124 Z2987 124),(R (R Z7419 u16 16) u80 80),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z506,(R (R Z4294 u20 20) u84 84),Z506,Z506⟩,⟨(R u93 Z1491 93),(R Z5252 u15 15),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2316 109),(R Z6508 u92 92),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3357,(R (R Z7521 u64 64) u92 92),Z3357,Z3357⟩⟩,⟨⟨(R Z692 u16 16),Z4733,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u102 Z1751 102),Z5499,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u49 Z2527 49),(R (R Z6780 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3633,(R Z7786 u64 64),Z3633,Z3633⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34257 ok34257)
