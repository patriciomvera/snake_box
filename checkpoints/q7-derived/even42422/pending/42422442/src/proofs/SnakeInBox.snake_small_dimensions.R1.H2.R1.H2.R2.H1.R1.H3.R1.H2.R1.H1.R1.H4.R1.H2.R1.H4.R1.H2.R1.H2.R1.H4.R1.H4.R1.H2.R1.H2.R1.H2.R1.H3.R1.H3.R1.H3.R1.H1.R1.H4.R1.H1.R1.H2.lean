import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1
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
private def s31254 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178841) (lf 57349) (lf 57349)) (node (lf 860197) (lf 123156845821996) (lf 860197) (lf 860197)) (node (lf 14430036103) (lf 1130534357481406472) (lf 14430036103) (lf 14430036103)) (node (lf 15369543845) (lf 6493992585651732906004) (lf 15369543845) (lf 15369543845))) (node (node (lf 110511187370119) (lf 13087522846) (lf 110511187370119) (lf 110511187370119)) (node (lf 131403519221927) (lf 85772108431388) (lf 131403519221927) (lf 131403519221927)) (node (lf 8707854109071898083468) (lf 1130500273559961622) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 62129856946257) (lf 9002803831672416895012) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 117108257235091) (lf 878307491057238046) (lf 117108257235091) (lf 117108257235091)) (node (lf 135801968418967) (lf 774706004842872862) (lf 135801968418967) (lf 135801968418967)) (node (lf 103367511432038389123694614) (lf 1153018272033013808) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 17181884648) (lf 8707800048277673082928) (lf 17181884648) (lf 17181884648))) (node (node (lf 121506572181645) (lf 112163273179212) (lf 121506572181645) (lf 121506572181645)) (node (lf 8523341855) (lf 8265006136212335362102) (lf 8523341855) (lf 8523341855)) (node (lf 15101321431) (lf 9445525674049088651272) (lf 15101321431) (lf 15101321431)) (lf 3277077))) (node (node (node (lf 1204363) (lf 3178857) (lf 1204363) (lf 1204363)) (node (lf 1417261) (lf 112162266251316) (lf 1417261) (lf 1417261)) (node (lf 128106595147973) (lf 1130511268005314572) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577847527) (lf 8707745989688981749780) (lf 16577847527) (lf 16577847527))) (node (node (lf 42334217805837) (lf 13423370312) (lf 42334217805837) (lf 42334217805837)) (node (lf 7583703085) (lf 98966247964724) (lf 7583703085) (lf 7583703085)) (node (lf 1071978771065127054) (lf 891802896575283236) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 111225898279995991998988336) (lf 9076689887159191650340) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 7822230218758660702340) (lf 954857684640227372) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 499755) (lf 7379508371979579588652) (lf 499755) (lf 499755)) (node (lf 189122443133012) (lf 1130531063107223622) (lf 189122443133012) (lf 189122443133012)) (node (lf 14093889002892771967038) (lf 8781713136357328388164) (lf 14093889002892771967038) (lf 14093889002892771967038))) (node (node (lf 6510092319) (lf 139651063988336) (lf 6510092319) (lf 6510092319)) (node (lf 8657575985) (lf 7896161332227578953792) (lf 8657575985) (lf 8657575985)) (node (lf 141302345490641) (lf 9003074032256896827400) (lf 141302345490641) (lf 141302345490641)) (lf 3277089))) (node (node (node (lf 11074084997) (lf 3309941) (lf 11074084997) (lf 11074084997)) (node (lf 130304007577771) (lf 116561118134336) (lf 130304007577771) (lf 130304007577771)) (node (lf 15772262603) (lf 792718756098211854) (lf 15772262603) (lf 15772262603)) (node (lf 15906726091) (lf 9076536757075279380502) (lf 15906726091) (lf 15906726091))) (node (node (lf 1171471) (lf 17046986878) (lf 1171471) (lf 1171471)) (node (lf 8929043885775664726162) (lf 1008918476918358092) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14430150867) (lf 1130511269750145062) (lf 14430150867) (lf 14430150867)) (node (lf 16443662549) (lf 9445804912619148918820) (lf 16443662549) (lf 16443662549))) (node (node (lf 118208171548823) (lf 819754099167117364) (lf 118208171548823) (lf 118208171548823)) (node (lf 1466523) (lf 9371765740242601426990) (lf 1466523) (lf 1466523)) (node (lf 2056415) (lf 1130533264412213352) (lf 2056415) (lf 2056415)) (node (lf 8657969249) (lf 9076861042636729712710) (lf 8657969249) (lf 8657969249))) (node (node (lf 125906229502117) (lf 94568469331996) (lf 125906229502117) (lf 125906229502117)) (node (lf 1728707) (lf 8265096220299510841420) (lf 1728707) (lf 1728707)) (node (lf 1925349) (lf 9445471633052583362572) (lf 1925349) (lf 1925349)) (lf 3277113))) (node (node (node (lf 4764852231) (lf 3539325) (lf 4764852231) (lf 4764852231)) (node (lf 8707709976289488437388) (lf 117661971955796) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 100344827939107644646129676) (lf 882786895388696596) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 130307430383788) (lf 9076861016248450646038) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 1543675923) (lf 783715955829489692) (lf 1543675923) (lf 1543675923)) (node (lf 1098981675319574692) (lf 783712104586002460) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 134705007206597) (lf 891809493645049904) (lf 134705007206597) (lf 134705007206597)) (node (lf 17114783975) (lf 8707908129171172032550) (lf 17114783975) (lf 17114783975))) (node (node (lf 84122707067016) (lf 954868679756505152) (lf 84122707067016) (lf 84122707067016)) (node (lf 499741) (lf 864790092018352180) (lf 499741) (lf 499741)) (node (lf 6241755165) (lf 6125057697579801018376) (lf 6241755165) (lf 6241755165)) (lf 3350935)) (node (node (lf 1035927981061849222) (lf 105563719991326) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7822338331541218279556) (lf 1130493675550572552) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7852597349) (lf 7305649321597894688782) (lf 7852597349) (lf 7852597349)) (lf 3260743)))) (node (node (node (node (lf 548871) (lf 3293529) (lf 548871) (lf 548871)) (node (lf 7046832137) (lf 100067235512366) (lf 7046832137) (lf 7046832137)) (node (lf 40136939708425) (lf 1130538755527983112) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047274567) (lf 8560027921910960783380) (lf 7047274567) (lf 7047274567))) (node (node (lf 109960357789828) (lf 11678277678) (lf 109960357789828) (lf 109960357789828)) (node (lf 7010555477762724118670) (lf 864778000074801182) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14966988999) (lf 1130533258909286422) (lf 14966988999) (lf 14966988999)) (node (lf 70926084202577) (lf 7674728330355460833316) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 99516339658901) (lf 1008895937332641822) (lf 99516339658901) (lf 99516339658901)) (node (lf 855784546461073558) (lf 7822239229252087496734) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 135804116066455) (lf 1130517868833275972) (lf 135804116066455) (lf 135804116066455)) (node (lf 2056427) (lf 7674737355146901635140) (lf 2056427) (lf 2056427))) (node (node (lf 990895282651873420) (lf 116559172206676) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 17114341567) (lf 7822320307239519846454) (lf 17114341567) (lf 17114341567)) (node (lf 1827031) (lf 8707745983091911983112) (lf 1827031) (lf 1827031)) (lf 3326231))) (node (node (node (lf 1597587) (lf 3309929) (lf 1597587) (lf 1597587)) (node (lf 59926672416805) (lf 12080513076) (lf 59926672416805) (lf 59926672416805)) (node (lf 128106595147913) (lf 1130517865075179532) (lf 128106595147913) (lf 128106595147913)) (node (lf 16577781927) (lf 9076861015148939018260) (lf 16577781927) (lf 16577781927))) (node (node (lf 112710479093899) (lf 14227767363) (lf 112710479093899) (lf 112710479093899)) (node (lf 105564995961004) (lf 100065759592502) (lf 105564995961004) (lf 105564995961004)) (node (lf 62127843418185) (lf 1044925280483049499) (lf 62127843418185) (lf 62127843418185)) (node (lf 7986913395) (lf 8781587017975575740452) (lf 7986913395) (lf 7986913395))) (node (node (lf 47830836371475) (lf 94565516730412) (lf 47830836371475) (lf 47830836371475)) (node (lf 417835) (lf 8264952087519248678956) (lf 417835) (lf 417835)) (node (lf 761931) (lf 1130534361642156102) (lf 761931) (lf 761931)) (node (lf 9445881521099734106334) (lf 9003083072441500418116) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 158336117375004) (lf 11678187566) (lf 158336117375004) (lf 158336117375004)) (node (lf 1153027620231151792) (lf 963875880890449984) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 140752589668572) (lf 9445831918823750402056) (lf 140752589668572) (lf 140752589668572)) (lf 3162407))) (node (node (node (lf 13221601413) (lf 3277175) (lf 13221601413) (lf 13221601413)) (node (lf 97318390243469) (lf 139650862661696) (lf 97318390243469) (lf 97318390243469)) (node (lf 1679437) (lf 1130517865209397262) (lf 1679437) (lf 1679437)) (node (lf 7315742797) (lf 7305703369191469744150) (lf 7315742797) (lf 7315742797))) (node (node (lf 1215997190170861578) (lf 89620802109470) (lf 1215997190170861578) (lf 1215997190170861578)) (node (lf 29140480991253) (lf 116558434009172) (lf 29140480991253) (lf 29140480991253)) (node (lf 14430134419) (lf 1130517866820010022) (lf 14430134419) (lf 14430134419)) (node (lf 16443416757) (lf 9445525690541763067942) (lf 16443416757) (lf 16443416757))) (node (node (lf 100615985488019) (lf 1008905283517022260) (lf 100615985488019) (lf 100615985488019)) (node (lf 2056347) (lf 7822320302841473335342) (lf 2056347) (lf 2056347)) (node (lf 1728667) (lf 1130538761970434152) (lf 1728667) (lf 1728667)) (node (lf 17249067201) (lf 9445831952908610863174) (lf 17249067201) (lf 17249067201))) (node (node (lf 1026919682161262724) (lf 105563585773596) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 97926090784102505085681668) (lf 1008922872280514644) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1925351) (lf 8707745985290935238668) (lf 1925351) (lf 1925351)) (lf 3522875))) (node (node (node (lf 9597689991) (lf 3441023) (lf 9597689991) (lf 9597689991)) (node (lf 61026184060967) (lf 123159664394326) (lf 61026184060967) (lf 61026184060967)) (node (lf 130306155323589) (lf 1130531059751780372) (lf 130306155323589) (lf 130306155323589)) (node (lf 13503521126143666995246) (lf 7305658340891777351716) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 14161207443) (lf 918820090991370268) (lf 14161207443) (lf 14161207443)) (node (lf 1098981675319459988) (lf 810733702350274588) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 990909030104334484) (lf 1044931880975925296) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16577781943) (lf 9003083055948826001446) (lf 16577781943) (lf 16577781943))) (node (node (lf 10268885128) (lf 105564055928896) (lf 10268885128) (lf 10268885128)) (node (lf 12685058221) (lf 7822338320538517733428) (lf 12685058221) (lf 12685058221)) (node (lf 15101304989) (lf 8781388844198808289288) (lf 15101304989) (lf 15101304989)) (lf 3178761)) (node (node (lf 2617548809) (lf 117658348077086) (lf 2617548809) (lf 2617548809)) (node (lf 1630279) (lf 1130500272620437512) (lf 1630279) (lf 1630279)) (node (lf 7852564549) (lf 9076536752677232869390) (lf 7852564549) (lf 7852564549)) (lf 3391821)))) (node (node (node (node (lf 1138821) (lf 3440987) (lf 1138821) (lf 1138821)) (node (lf 3154485291) (lf 116559910174766) (lf 3154485291) (lf 3154485291)) (node (lf 4899528713) (lf 1130484879725854732) (lf 4899528713) (lf 4899528713)) (node (lf 7449927719) (lf 7305658332095684329492) (lf 7449927719) (lf 7449927719))) (node (node (lf 1138699) (lf 13087703092) (lf 1138699) (lf 1138699)) (node (lf 1450033) (lf 86871620059166) (lf 1450033) (lf 1450033)) (node (lf 13624729743) (lf 747687708499165220) (lf 13624729743) (lf 13624729743)) (node (lf 62129722695729) (lf 9002893903664964468772) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 117110136316053) (lf 1144001175226966046) (lf 117110136316053) (lf 117110136316053)) (node (lf 1107989974220062870) (lf 8265042151815214858270) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1108003719927611542) (lf 1130533261996294212) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1711438234930348092) (lf 9076689904751377694788) (lf 1711438234930348092) (lf 1711438234930348092))) (node (node (lf 86441664369572064459407374) (lf 117655261069379) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12819226783) (lf 9371846809433940754486) (lf 12819226783) (lf 12819226783)) (node (lf 1826975) (lf 8707754990291166740488) (lf 1826975) (lf 1826975)) (lf 3473693))) (node (node (node (lf 4630585349) (lf 3162479) (lf 4630585349) (lf 4630585349)) (node (lf 90671650296583557193433100) (lf 112162400469046) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 128107132035209) (lf 1130533258238197772) (lf 128107132035209) (lf 128107132035209)) (node (lf 7584161865) (lf 6493992586751244533782) (lf 7584161865) (lf 7584161865))) (node (node (lf 112711552835717) (lf 14362894422) (lf 112711552835717) (lf 112711552835717)) (node (lf 12886352044) (lf 105563317731392) (lf 12886352044) (lf 12886352044)) (node (lf 1513271052884082760) (lf 1130533259848810532) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 16577880275) (lf 8707908128071660404772) (lf 16577880275) (lf 16577880275))) (node (node (lf 10256777044239291965458) (lf 810743601377476654) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 1548459) (lf 8265042159511796252716) (lf 1548459) (lf 1548459)) (node (lf 12765570287955020955674) (lf 1130531063778312272) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 9408965512754617893054) (lf 8707800060372300988486) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1368227) (lf 13423018056) (lf 1368227) (lf 1368227)) (node (lf 140750441906352) (lf 7822338331533634011208) (lf 140750441906352) (lf 140750441906352)) (node (lf 876645) (lf 7305586270103599759372) (lf 876645) (lf 876645)) (lf 3375401))) (node (node (node (lf 7231862348606289805445) (lf 3187075) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 130304007577741) (lf 123158724870216) (lf 130304007577741) (lf 130304007577741)) (node (lf 51132727140421) (lf 1130533258372415502) (lf 51132727140421) (lf 51132727140421)) (node (lf 62129722466349) (lf 9076680872263355498518) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 10671480971) (lf 105563317362752) (lf 10671480971) (lf 10671480971)) (node (lf 7852171285) (lf 123155503775840) (lf 7852171285) (lf 7852171285)) (node (lf 7852433491) (lf 1130533259983028262) (lf 7852433491) (lf 7852433491)) (node (lf 69826975031351) (lf 9002893904764476096550) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 118209782210711) (lf 1144013269854871604) (lf 118209782210711) (lf 118209782210711)) (node (lf 4362575917) (lf 7822239241346715402292) (lf 4362575917) (lf 4362575917)) (node (lf 1810525) (lf 1130537662727225452) (lf 1810525) (lf 1810525)) (node (lf 3162371) (lf 9076861048134287851600) (lf 3162371) (lf 3162371))) (node (node (lf 3154436103) (lf 117658213859356) (lf 3154436103) (lf 3154436103)) (node (lf 117111747322053) (lf 698134917183275016) (lf 117111747322053) (lf 117111747322053)) (node (lf 1990891) (lf 8707908114877520871436) (lf 1990891) (lf 1990891)) (lf 3195205))) (node (node (node (lf 10134610055) (lf 1335448) (lf 10134610055) (lf 10134610055)) (node (lf 91276186993368266130636814) (lf 139653010145376) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 121509793800333) (lf 1130534358286712852) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040943791) (lf 9002758795676143108132) (lf 16040943791) (lf 16040943791))) (node (node (lf 29139004465157) (lf 85769423708188) (lf 29139004465157) (lf 29139004465157)) (node (lf 3691307031) (lf 7527172387765978988572) (lf 3691307031) (lf 3691307031)) (node (lf 1098999269653250196) (lf 1130533260654116912) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 17249001717) (lf 7674728336952530599984) (lf 17249001717) (lf 17249001717))) (node (node (lf 1286299) (lf 918844280247222339) (lf 1286299) (lf 1286299)) (node (lf 4362592311) (lf 9371900851529957670964) (lf 4362592311) (lf 4362592311)) (node (lf 1008927826794610844) (lf 7674593206973476683784) (lf 1008927826794610844) (lf 1008927826794610844)) (lf 3195149)) (node (node (lf 7046832167) (lf 95669054717996) (lf 7046832167) (lf 7046832167)) (node (lf 98531217821732469624815622) (lf 1130512367248523272) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16443580645) (lf 9445615749340171108366) (lf 16443580645) (lf 16443580645)) (lf 3211601)))) (node (node (node (node (lf 1138823) (lf 3514795) (lf 1138823) (lf 1138823)) (node (lf 11611234443) (lf 139649654702126) (lf 11611234443) (lf 11611234443)) (node (lf 4899512329) (lf 1130494775330652172) (lf 4899512329) (lf 4899512329)) (node (lf 16040927463) (lf 8707655917696434176020) (lf 16040927463) (lf 16040927463))) (node (node (lf 13624254603) (lf 12886237248) (lf 13624254603) (lf 13624254603)) (node (lf 4362477615) (lf 1008901984243941422) (lf 4362477615) (lf 4362477615)) (node (lf 1071978771065159878) (lf 1130500274499485732) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 62129454063665) (lf 8560181053094384680996) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 117110136283269) (lf 819749701120606252) (lf 117110136283269) (lf 117110136283269)) (node (lf 532535) (lf 8265105202209998159902) (lf 532535) (lf 532535)) (node (lf 5839167561) (lf 1130538759554515012) (lf 5839167561) (lf 5839167561)) (node (lf 70927023792239) (lf 9002947964452679057476) (lf 70927023792239) (lf 70927023792239))) (node (node (lf 999903581552459918) (lf 123158389456992) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1581121) (lf 1008906379606097974) (lf 1581121) (lf 1581121)) (node (lf 8657838175) (lf 8707800026287440527368) (lf 8657838175) (lf 8657838175)) (lf 3490079))) (node (node (node (lf 4630683653) (lf 3408241) (lf 4630683653) (lf 4630683653)) (node (lf 90673421238057828838834188) (lf 12214730806) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1044949476249747592) (lf 1130485979371716622) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 128108541542600) (lf 8560027923010472411158) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 918828891447050372) (lf 15033983072) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12148170899) (lf 1008916277895102536) (lf 12148170899) (lf 12148170899)) (node (lf 15101206729) (lf 1153059504323035172) (lf 15101206729) (lf 15101206729)) (node (lf 2007157) (lf 9003074047650059616292) (lf 2007157) (lf 2007157))) (node (node (lf 100615582834835) (lf 963865988708352046) (lf 100615582834835) (lf 100615582834835)) (node (lf 1564843) (lf 954857686519414828) (lf 1564843) (lf 1564843)) (node (lf 2056413) (lf 1130537660848177232) (lf 2056413) (lf 2056413)) (node (lf 8658083905) (lf 8707908146763358076998) (lf 8658083905) (lf 8658083905))) (node (node (lf 3557138469) (lf 15033630816) (lf 3557138469) (lf 3557138469)) (node (lf 680003) (lf 8265105225299742343240) (lf 680003) (lf 680003)) (node (lf 942187) (lf 7305649320498383061004) (lf 942187) (lf 942187)) (lf 3359023))) (node (node (node (lf 2617319431) (lf 3416479) (lf 2617319431) (lf 2617319431)) (node (lf 8707709976289488486564) (lf 117661435084876) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 59928551661581) (lf 1130493676355878932) (lf 59928551661581) (lf 59928551661581)) (node (lf 130307833233580) (lf 9002902903167637831702) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 11745222791) (lf 123158389784672) (lf 11745222791) (lf 11745222791)) (node (lf 134702322573477) (lf 7379472334386467536924) (lf 134702322573477) (lf 134702322573477)) (node (lf 64327135043605) (lf 1130538757541249062) (lf 64327135043605) (lf 64327135043605)) (node (lf 13798732086115580952630) (lf 9002902911963730853926) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 7896026202252887867526) (lf 1008906383028650038) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 4094074909) (lf 7379562419573154644020) (lf 4094074909) (lf 4094074909)) (node (lf 6241820749) (lf 1153059509154873452) (lf 6241820749) (lf 6241820749)) (node (lf 3260675) (lf 9076861061328427384936) (lf 3260675) (lf 3260675))) (node (node (lf 127005875364007) (lf 94568603549726) (lf 127005875364007) (lf 127005875364007)) (node (lf 125908377247941) (lf 1130484879457419272) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990819) (lf 6051207674188580175886) (lf 1990819) (lf 1990819)) (lf 3342661))) (node (node (node (lf 13355901063) (lf 10469531676) (lf 13355901063) (lf 13355901063)) (node (lf 91277957943850287122137102) (lf 819740904289386524) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8117504253868195217548) (lf 1130493676490096662) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 17114718383) (lf 7305703376888051138596) (lf 17114718383) (lf 17114718383))) (node (node (lf 10182981059645083369476) (lf 783715955963707422) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 65424633159703) (lf 9371900838335818137628) (lf 65424633159703) (lf 65424633159703)) (node (lf 7986667591) (lf 1098975076504469552) (lf 7986667591) (lf 7986667591)) (node (lf 140753999134952) (lf 8560181059691454447664) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 1286173) (lf 954875276826345507) (lf 1286173) (lf 1286173)) (node (lf 4228309039) (lf 7379562420672666271798) (lf 4228309039) (lf 4228309039)) (node (lf 6510338079) (lf 9445480638052814864392) (lf 6510338079) (lf 6510338079)) (lf 3162383)) (node (node (lf 401445) (lf 109962706092076) (lf 401445) (lf 401445)) (node (lf 13490512007) (lf 1130531058946473992) (lf 13490512007) (lf 13490512007)) (node (lf 15906676933) (lf 6051207677487115059220) (lf 15906676933) (lf 15906676933)) (lf 3375445))))) (node (node (node (node (node (lf 90117) (lf 3211609) (lf 90117) (lf 90117)) (node (lf 7046733833) (lf 11543642156) (lf 7046733833) (lf 7046733833)) (node (lf 8486466154191170060422) (lf 1098963530357309448) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1892455) (lf 7231862348601457147924) (lf 1892455) (lf 1892455))) (node (node (lf 110511187370117) (lf 11544059948) (lf 110511187370117) (lf 110511187370117)) (node (lf 131403519221903) (lf 774706007527227422) (lf 131403519221903) (lf 131403519221903)) (node (lf 14027415751) (lf 1130511268676403222) (lf 14027415751) (lf 14027415751)) (node (lf 62129856946225) (lf 9076590807967389319204) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 99516339626131) (lf 900806791725080606) (lf 99516339626131) (lf 99516339626131)) (node (lf 105015642742935) (lf 9371720695450234617886) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804116164807) (lf 891820488761327684) (lf 135804116164807) (lf 135804116164807)) (node (lf 17181868264) (lf 8781713125362212110384) (lf 17181868264) (lf 17181868264))) (node (node (lf 846763051944411276) (lf 1144026463994478659) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12953575607) (lf 864791191529979958) (lf 12953575607) (lf 12953575607)) (node (lf 1843423) (lf 7305793433487435923464) (lf 1843423) (lf 1843423)) (lf 3326229))) (node (node (node (lf 1335435) (lf 3211625) (lf 1335435) (lf 1335435)) (node (lf 26941055131661) (lf 116560312827956) (lf 26941055131661) (lf 26941055131661)) (node (lf 110514274869385) (lf 891797947766325260) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040911047) (lf 8560181044298291658772) (lf 16040911047) (lf 16040911047))) (node (node (lf 9887797112474035109892) (lf 13691543628) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 62126769446957) (lf 900819991233364022) (lf 62126769446957) (lf 62126769446957)) (node (lf 1071978770662473870) (lf 1130512369127571492) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 111225898279995991730552880) (lf 9445624768634053771300) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 7822230220957683957892) (lf 963864884029186092) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 499739) (lf 7527082324569524437036) (lf 499739) (lf 499739)) (node (lf 189121772027976) (lf 1062958374113345606) (lf 189121772027976) (lf 189121772027976)) (node (lf 14093884494345342271550) (lf 9003074065242245660740) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 6510092317) (lf 10470227996) (lf 6510092317) (lf 6510092317)) (node (lf 141300197744817) (lf 8265096213702441074752) (lf 141300197744817) (lf 141300197744817)) (node (lf 141302345474257) (lf 9076861008551869251592) (lf 141302345474257) (lf 141302345474257)) (lf 3178789))) (node (node (node (lf 13221568645) (lf 3342709) (lf 13221568645) (lf 13221568645)) (node (lf 95119232770189) (lf 117660629778496) (lf 95119232770189) (lf 95119232770189)) (node (lf 13758980235) (lf 1130500273023090702) (lf 13758980235) (lf 13758980235)) (node (lf 9224444023324234301610) (lf 9445471638550141501462) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9961448981879698046982) (lf 17046683715) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1482805) (lf 112160387498060) (lf 1482805) (lf 1482805)) (node (lf 16309199059) (lf 891803996086911014) (lf 16309199059) (lf 16309199059)) (node (lf 16443662517) (lf 9445831934216913190948) (lf 16443662517) (lf 16443662517))) (node (node (lf 100615582834823) (lf 864790095440904244) (lf 100615582834823) (lf 100615582834823)) (node (lf 2056371) (lf 7527136368864564609070) (lf 2056371) (lf 2056371)) (node (lf 1826971) (lf 1071984265065775208) (lf 1826971) (lf 1826971)) (node (lf 8657969217) (lf 9445795924111591833670) (lf 8657969217) (lf 8657969217))) (node (node (lf 810742502000967812) (lf 95667980976156) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1613893) (lf 954875278705459276) (lf 1613893) (lf 1613893)) (node (lf 1990885) (lf 8560036924712169029644) (lf 1990885) (lf 1990885)) (lf 3359035))) (node (node (node (lf 2617434119) (lf 3359103) (lf 2617434119) (lf 2617434119)) (node (lf 1433647) (lf 123159530176596) (lf 1433647) (lf 1433647)) (node (lf 100344827939109294114897932) (lf 1130512368053829652) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1957999) (lf 9076897045045469675542) (lf 1957999) (lf 1957999))) (node (node (lf 10134659219) (lf 864776894858919964) (lf 10134659219) (lf 10134659219)) (node (lf 1098981675319574676) (lf 9371729701549977747484) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 121510330671253) (lf 1130512369932877872) (lf 121510330671253) (lf 121510330671253)) (node (lf 17114783959) (lf 9003074048749571244070) (lf 17114783959) (lf 17114783959))) (node (node (lf 84122707067016) (lf 963875879145463872) (lf 84122707067016) (lf 84122707067016)) (node (lf 12953559221) (lf 7822320306140008218676) (lf 12953559221) (lf 12953559221)) (node (lf 761885) (lf 7674584199774221926408) (lf 761885) (lf 761885)) (lf 3416479)) (node (node (lf 8486322024707295297670) (lf 109961766567966) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8412634141899923931268) (lf 747682759421771784) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047258181) (lf 7674584203072756809742) (lf 7047258181) (lf 7047258181)) (lf 3293511)))) (node (node (node (node (lf 155659) (lf 3342681) (lf 155659) (lf 155659)) (node (lf 860169) (lf 105564793733166) (lf 860169) (lf 860169)) (node (lf 5436416071) (lf 1153006725885853704) (lf 5436416071) (lf 5436416071)) (node (lf 7047274535) (lf 8781388850795878055956) (lf 7047274535) (lf 7047274535))) (node (node (lf 900803497552822404) (lf 13087653934) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 8781505959783715651750) (lf 918821195603345438) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16040730823) (lf 1130534358420930582) (lf 16040730823) (lf 16040730823)) (node (lf 70926084202545) (lf 8560172045895129923620) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 117108525703317) (lf 1008913529518686238) (lf 117108525703317) (lf 117108525703317)) (node (lf 1107989974220161190) (lf 7896026205547059920926) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1108007568553951430) (lf 1044942876092203076) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8658002029) (lf 8560181070686570725444) (lf 8658002029) (lf 8658002029))) (node (node (lf 8117414155484147122316) (lf 116555749425219) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12819292335) (lf 7896107283534492270646) (lf 12819292335) (lf 12819292335)) (node (lf 17114587351) (lf 9002893888271801679880) (lf 17114587351) (lf 17114587351)) (lf 3375389))) (node (node (node (lf 7158066364012550996100) (lf 3195245) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 33538393350157) (lf 139650057355316) (lf 33538393350157) (lf 33538393350157)) (node (lf 128107132035269) (lf 1044920335097200652) (lf 128107132035269) (lf 128107132035269)) (node (lf 15503777959) (lf 9445795896623801139220) (lf 15503777959) (lf 15503777959))) (node (node (lf 112711552835723) (lf 14228676692) (lf 112711552835723) (lf 112711552835723)) (node (lf 11879694508) (lf 918839887301017664) (lf 11879694508) (lf 11879694508)) (node (lf 62128917192781) (lf 1044925283906158628) (lf 62128917192781) (lf 62128917192781)) (node (lf 16577896691) (lf 9002947946860493013028) (lf 16577896691) (lf 16577896691))) (node (node (lf 47832447049751) (lf 107213927350316) (lf 47832447049751) (lf 47832447049751)) (node (lf 11584834534455200006170) (lf 810742498443296812) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 778315) (lf 1130537660177088582) (lf 778315) (lf 778315)) (node (lf 9445881521099734106302) (lf 9445804930211334963268) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 303139) (lf 12080840756) (lf 303139) (lf 303139)) (node (lf 140750441922748) (lf 9371909865326282195008) (lf 140750441922748) (lf 140750441922748)) (node (lf 140752589668560) (lf 6051171644292049518604) (lf 140752589668560) (lf 140752589668560)) (lf 3260711))) (node (node (node (lf 11074183301) (lf 3309943) (lf 11074183301) (lf 11074183301)) (node (lf 130304007577765) (lf 112163608428616) (lf 130304007577765) (lf 130304007577765)) (node (lf 44535388921925) (lf 1044920335231418382) (lf 44535388921925) (lf 44535388921925)) (node (lf 7584194661) (lf 9076590800270807924758) (lf 7584194661) (lf 7584194661))) (node (node (lf 1215997190170861574) (lf 107212988153886) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 64324987412501) (lf 1008923974476496982) (lf 64324987412501) (lf 64324987412501)) (node (lf 8929188018558074372242) (lf 1044926383417786406) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1103514964915290292) (lf 7305793449980110340134) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 118208171532435) (lf 98966986162228) (lf 118208171532435) (lf 118208171532435)) (node (lf 9224227824150015983770) (lf 918829989012013102) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 2056395) (lf 1153059508886437992) (lf 2056395) (lf 2056395)) (node (lf 141304358772929) (lf 8707908152260916215888) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 8412526040113556504708) (lf 109961632350236) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97926681079912863791333380) (lf 1144030862041284692) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990887) (lf 9445615748240659480588) (lf 1990887) (lf 1990887)) (lf 3350935))) (node (node (node (lf 10134560903) (lf 3473791) (lf 10134560903) (lf 10134560903)) (node (lf 61026184060943) (lf 14362214486) (lf 61026184060943) (lf 61026184060943)) (node (lf 114912724033677) (lf 1062934734143586324) (lf 114912724033677) (lf 114912724033677)) (node (lf 13503584176538450182190) (lf 7674593222366639472676) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 7748434236364146507923) (lf 954848888547205148) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1499191) (lf 7379517370382741323804) (lf 1499191) (lf 1499191)) (node (lf 1098999269653364884) (lf 1130531061630828592) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16577650871) (lf 9445804913718660546598) (lf 16577650871) (lf 16577650871))) (node (node (lf 10268868744) (lf 105560633008192) (lf 10268868744) (lf 10268868744)) (node (lf 12685058205) (lf 918833287546896436) (lf 12685058205) (lf 12685058205)) (node (lf 14832804045) (lf 9002749773083725561864) (lf 14832804045) (lf 14832804045)) (lf 3211529)) (node (node (lf 7046750245) (lf 123155906297886) (lf 7046750245) (lf 7046750245)) (node (lf 12027736550504451858498) (lf 882790748243132424) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7852564517) (lf 9445471634152094990350) (lf 7852564517) (lf 7852564517)) (lf 3457357)))) (node (node (node (node (lf 1204357) (lf 3473755) (lf 1204357) (lf 1204357)) (node (lf 7181017131) (lf 117659421818926) (lf 7181017131) (lf 7181017131)) (node (lf 5436416069) (lf 738675560435449868) (lf 5436416069) (lf 5436416069)) (node (lf 7986798663) (lf 7674593213570546450452) (lf 7986798663) (lf 7986798663))) (node (node (lf 1006739467) (lf 12215148598) (lf 1006739467) (lf 1006739467)) (node (lf 3288719405) (lf 900814493675225132) (lf 3288719405) (lf 3288719405)) (node (lf 16040681615) (lf 1130494776941264932) (lf 16040681615) (lf 16040681615)) (node (lf 70926084186193) (lf 9076680879959936892964) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 99516339626117) (lf 783720904101576748) (lf 99516339626117) (lf 99516339626117)) (node (lf 9076653868811560468630) (lf 7822338308443889827870) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1108007568553853078) (lf 1071964473856475204) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1711438234393477180) (lf 9445624786226239815748) (lf 1711438234393477180) (lf 1711438234393477180))) (node (node (lf 855771350710796430) (lf 1144031961552699459) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 17114325167) (lf 954863184077553718) (lf 17114325167) (lf 17114325167)) (node (lf 17114587295) (lf 9002902895471056437256) (lf 17114587295) (lf 17114587295)) (lf 3490077))) (node (node (node (lf 1409392645) (lf 3285391) (lf 1409392645) (lf 1409392645)) (node (lf 90673421238059478307651620) (lf 116560447045686) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1044949476249747652) (lf 1130534357749841932) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 13282160193960349040712) (lf 7231862349700968775702) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 112711552966797) (lf 15033172003) (lf 112711552966797) (lf 112711552966797)) (node (lf 1466419) (lf 1144019868669952064) (lf 1466419) (lf 1466419)) (node (lf 1513271053890756680) (lf 1071946881670430756) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 16577880243) (lf 8781695104366632828964) (lf 16577880243) (lf 16577880243))) (node (node (lf 10256777044238822162438) (lf 819750800632234030) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1548443) (lf 900814490990870572) (lf 1548443) (lf 1548443)) (node (lf 1827037) (lf 1062963871671484496) (lf 1827037) (lf 1827037)) (node (lf 2105473) (lf 9002947965552190685254) (lf 2105473) (lf 2105473))) (node (node (lf 1400995) (lf 13691453516) (lf 1400995) (lf 1400995)) (node (lf 565315) (lf 918844282663174216) (lf 565315) (lf 565315)) (node (lf 942181) (lf 9076473701182937939980) (lf 942181) (lf 942181)) (lf 3375405))) (node (node (node (lf 1105927) (lf 3219847) (lf 1105927) (lf 1105927)) (node (lf 130303739076749) (lf 13422690376) (lf 130303739076749) (lf 130303739076749)) (node (lf 59928820162629) (lf 1071941932995690510) (lf 59928820162629) (lf 59928820162629)) (node (lf 7315497005) (lf 9445615753738217619478) (lf 7315497005) (lf 7315497005))) (node (node (lf 11745222795) (lf 107215269855296) (lf 11745222795) (lf 11745222795)) (node (lf 64324987297813) (lf 139648178307184) (lf 64324987297813) (lf 64324987297813)) (node (lf 7852433477) (lf 1071947981182058534) (lf 7852433477) (lf 7852433477)) (node (lf 13798732086116386390070) (lf 9445615762534310641702) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 6715326495144419672198) (lf 864791194952532022) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 4362575901) (lf 7896026217641687826484) (lf 4362575901) (lf 4362575901)) (node (lf 6510321749) (lf 1108015258624950299) (lf 6510321749) (lf 6510321749)) (node (lf 3187075) (lf 9445795929609149972560) (lf 3187075) (lf 3187075))) (node (node (lf 6912598055) (lf 123155772080156) (lf 6912598055) (lf 6912598055)) (node (lf 112713432342661) (lf 1130480481410842632) (lf 112713432342661) (lf 112713432342661)) (node (lf 1925315) (lf 9076861010750892507148) (lf 1925315) (lf 1925315)) (lf 3227973))) (node (node (node (lf 11208351879) (lf 1245251) (lf 11208351879) (lf 11208351879)) (node (lf 91277957943850287122169894) (lf 17046683760) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 130305886822541) (lf 1130537656821645332) (lf 130305886822541) (lf 130305886822541)) (node (lf 17114718439) (lf 9076545771971115532324) (lf 17114718439) (lf 17114718439))) (node (node (lf 46732801187861) (lf 1144000075715338268) (lf 46732801187861) (lf 46732801187861)) (node (lf 7986405415) (lf 7822320292945868685340) (lf 7986405415) (lf 7986405415)) (node (lf 1761367) (lf 1071953478740197424) (lf 1761367) (lf 1761367)) (node (lf 16577896681) (lf 8560172052492199690288) (lf 16577896681) (lf 16577896681))) (node (node (lf 1302683) (lf 918844288233209928) (lf 1302683) (lf 1302683)) (node (lf 4362592303) (lf 963869283820683316) (lf 4362592303) (lf 4362592303)) (node (lf 1826911) (lf 8560036922513145774088) (lf 1826911) (lf 1826911)) (lf 3244301)) (node (node (lf 319497) (lf 98967589650476) (lf 319497) (lf 319497)) (node (lf 12027736550504384708614) (lf 936833943771676680) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15638241477) (lf 8560181040999756775438) (lf 15638241477) (lf 15638241477)) (lf 3244369)))) (node (node (node (node (lf 1204359) (lf 3162467) (lf 1204359) (lf 1204359)) (node (lf 15772000427) (lf 100067638165556) (lf 15772000427) (lf 15772000427)) (node (lf 7047094345) (lf 792718755963994124) (lf 7047094345) (lf 7047094345)) (node (lf 16577798375) (lf 7305793440084505690132) (lf 16577798375) (lf 16577798375))) (node (node (lf 13624270987) (lf 12885450816) (lf 13624270987) (lf 13624270987)) (node (lf 7583703087) (lf 900818891721736244) (lf 7583703087) (lf 7583703087)) (node (lf 999913480043151502) (lf 882795697320525860) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 70926083956785) (lf 8707755005684329529380) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 6641530511650192507012) (lf 864785690951942188) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 532533) (lf 963857189192777758) (lf 532533) (lf 532533)) (node (lf 6510272585) (lf 1153059506470518852) (lf 6510272585) (lf 6510272585)) (node (lf 14093889002893308969054) (lf 9445669822222513602628) (lf 14093889002893308969054) (lf 14093889002893308969054))) (node (node (lf 8191210140077751713934) (lf 1144037461594194016) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 532529) (lf 900825486107148352) (lf 532529) (lf 532529)) (node (lf 8657838161) (lf 9445669789237164769288) (lf 8657838161) (lf 8657838161)) (lf 3178785))) (node (node (node (lf 4630814725) (lf 3457393) (lf 4630814725) (lf 4630814725)) (node (lf 90673421238059478307602444) (lf 139650191573046) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1044949476249731208) (lf 738675560569667598) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1925227) (lf 8707601875600417259542) (lf 1925227) (lf 1925227))) (node (node (lf 918828892453707914) (lf 1335408) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 16308936883) (lf 109961364242504) (lf 16308936883) (lf 16308936883)) (node (lf 123709085556937) (lf 792724804284579878) (lf 123709085556937) (lf 123709085556937)) (node (lf 7852679221) (lf 9076861023945032040484) (lf 7852679221) (lf 7852679221))) (node (node (lf 118207768879251) (lf 1008901984982138926) (lf 118207768879251) (lf 118207768879251)) (node (lf 1564827) (lf 7822230230848925761582) (lf 1564827) (lf 1564827)) (node (lf 1810587) (lf 1130538760359821392) (lf 1810587) (lf 1810587)) (node (lf 70927023743073) (lf 9003056051943247773766) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 55528894341157) (lf 1245296) (lf 55528894341157) (lf 55528894341157)) (node (lf 1614019) (lf 963880278936961096) (lf 1614019) (lf 1614019)) (node (lf 942115) (lf 7674584201973245181964) (lf 942115) (lf 942115)) (lf 3457327))) (node (node (node (lf 4764803079) (lf 3441021) (lf 4764803079) (lf 4764803079)) (node (lf 8707655931444491223180) (lf 123158993305676) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 100344827939109294114947140) (lf 1130494775867523092) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1067481769849749676) (lf 9076734915458884042774) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 11745353871) (lf 139648178307107) (lf 11745353871) (lf 11745353871)) (node (lf 103915996881045) (lf 7527046286976412385308) (lf 103915996881045) (lf 103915996881045)) (node (lf 102762974726246480931749908) (lf 1153059504457252902) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 17114783987) (lf 9445624769733565399078) (lf 17114783987) (lf 17114783987))) (node (node (lf 7896026205551489900678) (lf 100066497790006) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 499765) (lf 7822284277342989189172) (lf 499765) (lf 499765)) (node (lf 761941) (lf 1130537662861443182) (lf 761941) (lf 761941)) (node (lf 3285391) (lf 9076870070726705397868) (lf 3285391) (lf 3285391))) (node (node (lf 819750800901554310) (lf 95668115193886) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 117111747289221) (lf 698140414741495816) (lf 117111747289221) (lf 117111747289221)) (node (lf 8929278100447367282850) (lf 6125057700878335901710) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3162439))) (node (node (node (lf 13356032135) (lf 13087506460) (lf 13356032135) (lf 13356032135)) (node (lf 97318524510375) (lf 864776900563173404) (lf 97318524510375) (lf 97318524510375)) (node (lf 8707800064226900869260) (lf 747682760361295894) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1144045712696983726) (lf 7674638258362913259556) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 10182981059645553156100) (lf 810734798842003486) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 93696104730988573316399126) (lf 963856089681149980) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 5839052823) (lf 1130537658700693552) (lf 5839052823) (lf 5839052823)) (node (lf 140753999134952) (lf 8707755012281399296048) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 1946329101) (lf 954875276826345539) (lf 1946329101) (lf 1946329101)) (node (lf 8523341879) (lf 7527136373262611120182) (lf 8523341879) (lf 8523341879)) (node (lf 8523604055) (lf 8560081958509419560968) (lf 8523604055) (lf 8523604055)) (lf 3244303)) (node (node (lf 3288637449) (lf 112161729380396) (lf 3288637449) (lf 3288637449)) (node (lf 127008023060679) (lf 1062934733338279944) (lf 127008023060679) (lf 127008023060679)) (node (lf 15906676901) (lf 8707538824106122330132) (lf 15906676901) (lf 15906676901)) (lf 3424597))))) (node (node (node (node (node (lf 155653) (lf 3227993) (lf 155653) (lf 155653)) (node (lf 401417) (lf 139649520484396) (lf 401417) (lf 401417)) (node (lf 1646665) (lf 1130537656016338952) (lf 1646665) (lf 1646665)) (node (lf 7449944167) (lf 7305649324896429572116) (lf 7449944167) (lf 7449944167))) (node (node (lf 83572078723204) (lf 11543273516) (lf 83572078723204) (lf 83572078723204)) (node (lf 96218744414351) (lf 783713206781984798) (lf 96218744414351) (lf 96218744414351)) (node (lf 16040730827) (lf 1130531059885998102) (lf 16040730827) (lf 16040730827)) (node (lf 70926084202601) (lf 9445525689442251440164) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 117108525670547) (lf 918821190502998046) (lf 117108525670547) (lf 117108525670547)) (node (lf 135802505322663) (lf 7084333437505344225310) (lf 135802505322663) (lf 135802505322663)) (node (lf 118211661586583) (lf 1130512371275055172) (lf 118211661586583) (lf 118211661586583)) (node (lf 2089211) (lf 9076861030542101807152) (lf 2089211) (lf 2089211))) (node (node (lf 990878240020267148) (lf 963886874261880899) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12953575599) (lf 9371810780636921724982) (lf 12953575599) (lf 12953575599)) (node (lf 17114603743) (lf 7674728314962298044424) (lf 17114603743) (lf 17114603743)) (lf 3162391))) (node (node (node (lf 1597579) (lf 3228009) (lf 1597579) (lf 1597579)) (node (lf 24741897609229) (lf 117659824472116) (lf 24741897609229) (lf 24741897609229)) (node (lf 128107132035271) (lf 1130512367516958732) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040911015) (lf 8707908119275567382548) (lf 16040911015) (lf 16040911015))) (node (node (lf 9887797121270128132100) (lf 13690830915) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 7583834161) (lf 954863186761908278) (lf 7583834161) (lf 7583834161)) (node (lf 1712209) (lf 936838892849070116) (lf 1712209) (lf 1712209)) (node (lf 111225898279994892218925104) (lf 8560226089090658467876) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 7822230220957885309060) (lf 1008900885470511148) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 516147) (lf 7822230229749414133804) (lf 516147) (lf 516147)) (node (lf 189122443133000) (lf 1130533262130511942) (lf 189122443133000) (lf 189122443133000)) (node (lf 141304358953199) (lf 9076861041537218084932) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 158336117096476) (lf 10604445726) (lf 158336117096476) (lf 158336117096476)) (node (lf 141300197728433) (lf 954868681635692608) (lf 141300197728433) (lf 141300197728433)) (node (lf 1153045214564942032) (lf 9445795890026731372552) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3309861))) (node (node (node (lf 10000375941) (lf 3211639) (lf 10000375941) (lf 10000375941)) (node (lf 130303739125901) (lf 123158187999296) (lf 130303739125901) (lf 130303739125901)) (node (lf 1925323) (lf 882790748645785614) (lf 1925323) (lf 1925323)) (node (lf 1941613) (lf 8560036930209727168534) (lf 1941613) (lf 1941613))) (node (node (lf 1215988393071165446) (lf 17047249022) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 3557187621) (lf 1144026465739718732) (lf 3557187621) (lf 3557187621)) (node (lf 14295916691) (lf 1130512369261789222) (lf 14295916691) (lf 14295916691)) (node (lf 16443547861) (lf 8560081975002093977638) (lf 16443547861) (lf 16443547861))) (node (node (lf 118207768879239) (lf 864790088998453300) (lf 118207768879239) (lf 118207768879239)) (node (lf 1400987) (lf 864786793483468846) (lf 1400987) (lf 1400987)) (node (lf 1728715) (lf 1130534363923857512) (lf 1728715) (lf 1728715)) (node (lf 8657838145) (lf 9003083073541012045894) (lf 8657838145) (lf 8657838145))) (node (node (lf 1026919682631049378) (lf 98966515908636) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 46734412161093) (lf 1008918474234003532) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876163) (lf 8707655913298387664908) (lf 1876163) (lf 1876163)) (lf 3391803))) (node (node (node (lf 4764917767) (lf 3383707) (lf 4764917767) (lf 4764917767)) (node (lf 61026184060971) (lf 14227996756) (lf 61026184060971) (lf 61026184060971)) (node (lf 114912724082829) (lf 1130517865612050452) (lf 114912724082829) (lf 114912724082829)) (node (lf 69826572574767) (lf 6494001601647080685604) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 12013707411) (lf 878307490923020316) (lf 12013707411) (lf 12013707411)) (node (lf 1098977826827436180) (lf 7822230220953321111580) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 134704470204565) (lf 936845489918836784) (lf 134704470204565) (lf 134704470204565)) (node (lf 17114783927) (lf 9076861025044543668262) (lf 17114783927) (lf 17114783927))) (node (node (lf 10268885140) (lf 1008911880586788928) (lf 10268885140) (lf 10268885140)) (node (lf 12953559213) (lf 8265042163909842763828) (lf 12953559213) (lf 12953559213)) (node (lf 15101305045) (lf 8560027915313891016712) (lf 15101305045) (lf 15101305045)) (lf 3482023)) (node (node (lf 3288653861) (lf 112160789856286) (lf 3288653861) (lf 3288653861)) (node (lf 8412670170696942895236) (lf 1130494775062216712) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7852630117) (lf 8560027918612425900046) (lf 7852630117) (lf 7852630117)) (lf 3342663)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359067) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10920940892388130586632) (lf 109962840309806) (lf 10920940892388130586632) (lf 10920940892388130586632)) (node (lf 57729796874311) (lf 1153059502443986952) (lf 57729796874311) (lf 57729796874311)) (node (lf 7986864231) (lf 9002749779680795328532) (lf 7986864231) (lf 7986864231))) (node (node (lf 109961364447366) (lf 12080930868) (lf 109961364447366) (lf 109961364447366)) (node (lf 8781505959783715651726) (lf 963857191877132318) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14027382927) (lf 1130537656955863062) (lf 14027382927) (lf 14027382927)) (node (lf 62129856716849) (lf 8707745998485074772004) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 99516071190661) (lf 89620801781790) (lf 99516071190661) (lf 99516071190661)) (node (lf 1107989974220161174) (lf 819742001116659742) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 999917328870719638) (lf 1130531062973005892) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1711438234930479196) (lf 8707755023276515573828) (lf 1711438234930479196) (lf 1711438234930479196))) (node (node (lf 1302559) (lf 1144030862041055299) (lf 1302559) (lf 1302559)) (node (lf 12819292319) (lf 8265042165009354391606) (lf 12819292319) (lf 12819292319)) (node (lf 14967038111) (lf 9445615746041636225032) (lf 14967038111) (lf 14967038111)) (lf 3391773))) (node (node (node (lf 1089541) (lf 3244397) (lf 1089541) (lf 1089541)) (node (lf 59926672416781) (lf 105565330604086) (lf 59926672416781) (lf 59926672416781)) (node (lf 114912455598217) (lf 1130531059214909452) (lf 114912455598217) (lf 114912455598217)) (node (lf 9076870068535266164902) (lf 9445804903823055896596) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 95118293049477) (lf 14362001443) (lf 95118293049477) (lf 95118293049477)) (node (lf 105564995961004) (lf 954868684320047168) (lf 105564995961004) (lf 105564995961004)) (node (lf 62128917192777) (lf 1130531060825522212) (lf 62128917192777) (lf 62128917192777)) (node (lf 16443662547) (lf 9076734923155465437220) (lf 16443662547) (lf 16443662547))) (node (node (lf 10256632915856606773254) (lf 1144008874291871788) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1564861) (lf 7527172396562072010796) (lf 1564861) (lf 1564861)) (node (lf 778267) (lf 1153059506604736582) (lf 778267) (lf 778267)) (node (lf 9445881521099733975230) (lf 9445831951809099235396) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 319523) (lf 12215058486) (lf 319523) (lf 319523)) (node (lf 1153027620231151792) (lf 1008911877164236864) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 140752589652176) (lf 8707529812508821061644) (lf 140752589652176) (lf 140752589652176)) (lf 3309863))) (node (node (node (lf 13221666949) (lf 3342711) (lf 13221666949) (lf 13221666949)) (node (lf 103915728511117) (lf 116561655005256) (lf 103915728511117) (lf 103915728511117)) (node (lf 42336231399437) (lf 1130531059349127182) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584194637) (lf 7305793441184017317910) (lf 7584194637) (lf 7584194637))) (node (node (lf 9961448981879698046982) (lf 100066498117686) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 3557072917) (lf 117657945636950) (lf 3557072917) (lf 3557072917)) (node (lf 1744981) (lf 1130531060959739942) (lf 1744981) (lf 1744981)) (node (lf 2023543) (lf 8560172046994641551398) (lf 2023543) (lf 2023543))) (node (node (lf 100615985488007) (lf 98963563241524) (lf 100615985488007) (lf 100615985488007)) (node (lf 1548349) (lf 7896161322331974303790) (lf 1548349) (lf 1548349)) (node (lf 1663131) (lf 1130534364192292972) (lf 1663131) (lf 1663131)) (node (lf 17248821441) (lf 9445777915210640457808) (lf 17248821441) (lf 17248821441))) (node (node (lf 1368103) (lf 112160655638556) (lf 1368103) (lf 1368103)) (node (lf 97926681115941660810297348) (lf 1008923971792142422) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892547) (lf 8560181039900245147660) (lf 1892547) (lf 1892547)) (lf 3547567))) (node (node (node (lf 11208302727) (lf 3506559) (lf 11208302727) (lf 11208302727)) (node (lf 25841409253391) (lf 139652339056726) (lf 25841409253391) (lf 25841409253391)) (node (lf 130306155323533) (lf 1130533258775068692) (lf 130306155323533) (lf 130306155323533)) (node (lf 17114718443) (lf 8560036937906308562980) (lf 17114718443) (lf 17114718443))) (node (node (lf 1220629) (lf 954870333855924252) (lf 1220629) (lf 1220629)) (node (lf 3691405335) (lf 7822239228152575868956) (lf 3691405335) (lf 3691405335)) (node (lf 1098995421161226388) (lf 1062946276330831899) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 140204310192311) (lf 9445831935316424818726) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 237595) (lf 1144019866924638272) (lf 237595) (lf 237595)) (node (lf 12684992669) (lf 8265096207105371308084) (lf 12684992669) (lf 12684992669)) (node (lf 14832803997) (lf 9445471630853560107016) (lf 14832803997) (lf 14832803997)) (lf 3326217)) (node (node (lf 401447) (lf 10604118046) (lf 401447) (lf 401447)) (node (lf 12027664485213765386246) (lf 1130511267736879112) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 6778560549) (lf 7305793436785970806798) (lf 6778560549) (lf 6778560549)) (lf 3490125)))) (node (node (node (node (lf 1335429) (lf 3490139) (lf 1335429) (lf 1335429)) (node (lf 3154468875) (lf 123156980039726) (lf 3154468875) (lf 3154468875)) (node (lf 57729796874309) (lf 1130493675819008012) (lf 57729796874309) (lf 57729796874309)) (node (lf 7986798631) (lf 8560036929110215540756) (lf 7986798631) (lf 7986798631))) (node (node (lf 9597722763) (lf 12214362166) (lf 9597722763) (lf 9597722763)) (node (lf 35737416622125) (lf 864786796167823406) (lf 35737416622125) (lf 35737416622125)) (node (lf 14966907023) (lf 792723697592205339) (lf 14966907023) (lf 14966907023)) (node (lf 70926084186161) (lf 9445615761434799013924) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 117108525670533) (lf 878297596391964716) (lf 117108525670533) (lf 117108525670533)) (node (lf 4362526773) (lf 918821192918990878) (lf 4362526773) (lf 4362526773)) (node (lf 9076798001593970114710) (lf 1130534361507938372) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1711431637323710524) (lf 8560226106682844512324) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 999886538786652302) (lf 1144031966183538774) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 17114325151) (lf 9371900852629469298742) (lf 17114325151) (lf 17114325151)) (node (lf 1843297) (lf 9445624753240890982408) (lf 1843297) (lf 1843297)) (lf 3522845))) (node (node (node (lf 2483134469) (lf 3342703) (lf 2483134469) (lf 2483134469)) (node (lf 90673421184014633310388236) (lf 117659958689846) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 936859236700815496) (lf 1130537656284774412) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 15638257865) (lf 7305649325995941199894) (lf 15638257865) (lf 15638257865))) (node (node (lf 774704907278172292) (lf 15033720928) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 3691421747) (lf 954873082366558280) (lf 3691421747) (lf 3691421747)) (node (lf 14027432137) (lf 1130534359360454692) (lf 14027432137) (lf 14027432137)) (node (lf 16309182643) (lf 9003056033251550101540) (lf 16309182643) (lf 16309182643))) (node (node (lf 10256777044239291965446) (lf 864786796906020910) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 2056381) (lf 7822338316140471222316) (lf 2056381) (lf 2056381)) (node (lf 1810643) (lf 1130533262801600592) (lf 1810643) (lf 1810643)) (node (lf 8658083953) (lf 9076734941847163109446) (lf 8658083953) (lf 8658083953))) (node (node (lf 1466531) (lf 14228324436) (lf 1466531) (lf 1466531)) (node (lf 581699) (lf 7896161336625625464904) (lf 581699) (lf 581699)) (node (lf 942183) (lf 6125057699778824273932) (lf 942183) (lf 942183)) (lf 3391789))) (node (node (node (lf 1006706695) (lf 3375485) (lf 1006706695) (lf 1006706695)) (node (lf 130304812884109) (lf 139651399532616) (lf 130304812884109) (lf 130304812884109)) (node (lf 44535388872717) (lf 1130534357884059662) (lf 44535388872717) (lf 44535388872717)) (node (lf 110016382146554406048989228) (lf 7674737329858134196246) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 96217938911367) (lf 109961363914819) (lf 96217938911367) (lf 96217938911367)) (node (lf 93091568025196665124454420) (lf 6641539521041959993372) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 5704818709) (lf 1130534359494672422) (lf 5704818709) (lf 5704818709)) (node (lf 13798732086116386258998) (lf 8560181054193896308774) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 7895918115861830975622) (lf 900819985864613942) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 532541) (lf 8264961099116549947444) (lf 532541) (lf 532541)) (node (lf 794717) (lf 1108015261108060268) (lf 794717) (lf 794717)) (node (lf 3195139) (lf 9445831958406169002064) (lf 3195139) (lf 3195139))) (node (node (lf 88859811120685952352403462) (lf 10469900316) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 117111478853765) (lf 698136016694919176) (lf 117111478853765) (lf 117111478853765)) (node (lf 1925283) (lf 9445795892225754628108) (lf 1925283) (lf 1925283)) (lf 3260741))) (node (node (node (lf 13355835527) (lf 1597592) (lf 13355835527) (lf 13355835527)) (node (lf 91277957880799342247591950) (lf 774704908015599644) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 130306960629901) (lf 1153059503249293332) (lf 130306960629901) (lf 130306960629901)) (node (lf 140203773452463) (lf 9445480653445977653284) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10182981046450943836164) (lf 774708756708950046) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 7986405399) (lf 8265042150715703230492) (lf 7986405399) (lf 7986405399)) (node (lf 7986667603) (lf 1130534360165761072) (lf 7986667603) (lf 7986667603)) (node (lf 17249001705) (lf 9002893910262034235440) (lf 17249001705) (lf 17249001705))) (node (node (lf 1269907) (lf 109958679560259) (lf 1269907) (lf 1269907)) (node (lf 4362592287) (lf 1008905280094470196) (lf 4362592287) (lf 4362592287)) (node (lf 6510338135) (lf 8707610875103090622472) (lf 6510338135) (lf 6510338135)) (lf 3260685)) (node (node (lf 860199) (lf 100067101294636) (lf 860199) (lf 860199)) (node (lf 14430052551) (lf 1130517864806744072) (lf 14430052551) (lf 14430052551)) (node (lf 15638241445) (lf 8707908115977032499214) (lf 15638241445) (lf 15638241445)) (lf 3260753)))) (node (node (node (node (lf 1335431) (lf 3195235) (lf 1335431) (lf 1335431)) (node (lf 11745452171) (lf 105565196386356) (lf 11745452171) (lf 11745452171)) (node (lf 5436416009) (lf 1130500272888872972) (lf 5436416009) (lf 5436416009)) (node (lf 15638257863) (lf 7674728321559367811092) (lf 15638257863) (lf 15638257863))) (node (node (lf 7453250302387237781643) (lf 13087801408) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 62126769446959) (lf 918833290231250996) (lf 62126769446959) (lf 62126769446959)) (node (lf 1071971074081079438) (lf 1130511269615927332) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 111225898279995991999184976) (lf 8781541981979301953572) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 7822122132367603810436) (lf 918828892922937388) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 171528109342772) (lf 1144001175227334686) (lf 171528109342772) (lf 171528109342772)) (node (lf 6510256201) (lf 1130517868967493702) (lf 6510256201) (lf 6510256201)) (node (lf 14093889002893308969022) (lf 8707908145663846449220) (lf 14093889002893308969022) (lf 14093889002893308969022))) (node (node (lf 4362330141) (lf 1144037463741677664) (lf 4362330141) (lf 4362330141)) (node (lf 8657575985) (lf 9371846814931498893376) (lf 8657575985) (lf 8657575985)) (node (lf 794705) (lf 8707908112678497615880) (lf 794705) (lf 794705)) (lf 3211553))) (node (node (node (lf 9463472261) (lf 3482023) (lf 9463472261) (lf 9463472261)) (node (lf 97318390292645) (lf 109964048269376) (lf 97318390292645) (lf 97318390292645)) (node (lf 1663051) (lf 747682759824424974) (lf 1663051) (lf 1663051)) (node (lf 7449976939) (lf 8781388851895389683734) (lf 7449976939) (lf 7449976939))) (node (node (lf 7527046286980775231620) (lf 917571) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12282388627) (lf 1144024266716463176) (lf 12282388627) (lf 12282388627)) (node (lf 123159329734856) (lf 1130500274633703462) (lf 123159329734856) (lf 123159329734856)) (node (lf 7852433461) (lf 9445795905419894161444) (lf 7852433461) (lf 7852433461))) (node (node (lf 87421443301511) (lf 95668451278894) (lf 87421443301511) (lf 87421443301511)) (node (lf 2056383) (lf 7084369475098456277038) (lf 2056383) (lf 2056383)) (node (lf 1827027) (lf 1153059507275825232) (lf 1827027) (lf 1827027)) (node (lf 70927023743041) (lf 9076843028238220197958) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 88255274414894044026257412) (lf 17046896766) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1630403) (lf 1008916275210747976) (lf 1630403) (lf 1630403)) (node (lf 106994141370981130044981282) (lf 8560027917512914272268) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3424565))) (node (node (node (lf 1543626759) (lf 3473789) (lf 1543626759) (lf 1543626759)) (node (lf 8707709976289488486540) (lf 13691125836) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 100344237589254090412032012) (lf 792718756500865044) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 130307833036972) (lf 8707908120375079010326) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 783713206178758790) (lf 878288799225069596) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 134702322458773) (lf 6715398554930970476572) (lf 134702322458773) (lf 134702322458773)) (node (lf 134704470319301) (lf 882802294390292528) (lf 134704470319301) (lf 134704470319301)) (node (lf 16577880279) (lf 8707800042780114944038) (lf 16577880279) (lf 16577880279))) (node (node (lf 7896026205551422750854) (lf 1144014371850010678) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4094009373) (lf 7896071253637961613364) (lf 4094009373) (lf 4094009373)) (node (lf 6241820701) (lf 1108016360619688046) (lf 6241820701) (lf 6241820701)) (node (lf 3318163) (lf 9076897092324469669996) (lf 3318163) (lf 3318163))) (node (node (lf 1035927981531652258) (lf 98966650126366) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 125908377182341) (lf 1130485978969063432) (lf 125908377182341) (lf 125908377182341)) (node (lf 1876069) (lf 6493992582353198022670) (lf 1876069) (lf 1876069)) (lf 3211591))) (node (node (node (lf 1122313) (lf 10940039198) (lf 1122313) (lf 1122313)) (node (lf 105015240155303) (lf 900805697582202908) (lf 105015240155303) (lf 105015240155303)) (node (lf 8707854109071898132620) (lf 1130494776001740822) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 62129856946281) (lf 8560081973902582349860) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 86321931657363) (lf 864780749256523806) (lf 86321931657363) (lf 86321931657363)) (node (lf 100617327796375) (lf 6715389548831227346974) (lf 100617327796375) (lf 100617327796375)) (node (lf 7986667543) (lf 1107982275759226928) (lf 7986667543) (lf 7986667543)) (node (lf 17181884660) (lf 9002902917461288992816) (lf 17181884660) (lf 17181884660))) (node (node (lf 85837127663780156267462668) (lf 963882476215304259) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4228243487) (lf 7822284278442500816950) (lf 4228243487) (lf 4228243487)) (node (lf 6376054815) (lf 8707655911099364409352) (lf 6376054815) (lf 6376054815)) (lf 3260687)) (node (node (lf 7046832165) (lf 116559775957036) (lf 7046832165) (lf 7046832165)) (node (lf 118210990497927) (lf 1130533257969762312) (lf 118210990497927) (lf 118210990497927)) (node (lf 16443547845) (lf 9002686729286012026900) (lf 16443547845) (lf 16443547845)) (lf 3408215))))) (node (node (node (node (node (lf 155655) (lf 3277145) (lf 155655) (lf 155655)) (node (lf 860209) (lf 98967723868206) (lf 860209) (lf 860209)) (node (lf 4899528773) (lf 1107970729612066824) (lf 4899528773) (lf 4899528773)) (node (lf 7986815079) (lf 7674584206371291693076) (lf 7986815079) (lf 7986815079))) (node (node (lf 900803497552822404) (lf 13087637548) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 131403384938639) (lf 810734804546256926) (lf 131403384938639) (lf 131403384938639)) (node (lf 14027415695) (lf 1062934734277804054) (lf 14027415695) (lf 14027415695)) (node (lf 62129856913489) (lf 7305793448880598712356) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 86321931657349) (lf 954849988058832926) (lf 86321931657349) (lf 86321931657349)) (node (lf 135801968320663) (lf 7084369466302363254814) (lf 135801968320663) (lf 135801968320663)) (node (lf 122609976533143) (lf 936856485035114564) (lf 122609976533143) (lf 122609976533143)) (node (lf 2056435) (lf 9445795912016963928112) (lf 2056435) (lf 2056435))) (node (node (lf 990895282651873428) (lf 963886881576763476) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12953575583) (lf 7527172402059630149686) (lf 12953575583) (lf 12953575583)) (node (lf 15101321375) (lf 8560172030501967134728) (lf 15101321375) (lf 15101321375)) (lf 3277079))) (node (node (node (lf 1335443) (lf 3260777) (lf 1335443) (lf 1335443)) (node (lf 26941055082509) (lf 123157382692916) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912455614601) (lf 936833944040112140) (lf 114912455614601) (lf 114912455614601)) (node (lf 16577781959) (lf 9003074038853966594068) (lf 16577781959) (lf 16577781959))) (node (node (lf 95118293049483) (lf 13691805772) (lf 95118293049483) (lf 95118293049483)) (node (lf 106114751783085) (lf 963870386016665654) (lf 106114751783085) (lf 106114751783085)) (node (lf 53331750395977) (lf 1130517866685792292) (lf 53331750395977) (lf 53331750395977)) (node (lf 1990771) (lf 8707800041680603316260) (lf 1990771) (lf 1990771))) (node (node (lf 1237015) (lf 94568939651116) (lf 1237015) (lf 1237015)) (node (lf 516139) (lf 7896017206044386557996) (lf 516139) (lf 516139)) (node (lf 189122443116616) (lf 1071965573368102982) (lf 189122443116616) (lf 189122443116616)) (node (lf 141304358887615) (lf 9445795923012080205892) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 158336117375006) (lf 11543969836) (lf 158336117375006) (lf 158336117375006)) (node (lf 106115624304816) (lf 9371900858127027437632) (lf 106115624304816) (lf 106115624304816)) (node (lf 123709958095056) (lf 9003083039456151584776) (lf 123709958095056) (lf 123709958095056)) (lf 3326245))) (node (node (node (lf 11074117765) (lf 3252619) (lf 11074117765) (lf 11074117765)) (node (lf 103915728511141) (lf 12885819456) (lf 103915728511141) (lf 103915728511141)) (node (lf 1663115) (lf 1130511268139532302) (lf 1663115) (lf 1663115)) (node (lf 7584194667) (lf 8781397859094644441110) (lf 7584194667) (lf 7584194667))) (node (node (lf 1215997189164187654) (lf 107212853936156) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 7852171315) (lf 1008922874964869204) (lf 7852171315) (lf 7852171315)) (node (lf 16309215443) (lf 936839992360697894) (lf 16309215443) (lf 16309215443)) (node (lf 16443547829) (lf 9002803832771928522790) (lf 16443547829) (lf 16443547829))) (node (node (lf 118209782161559) (lf 963869282075697204) (lf 118209782161559) (lf 118209782161559)) (node (lf 2056363) (lf 9371810776238875213870) (lf 2056363) (lf 2056363)) (node (lf 2056403) (lf 1130537662458789992) (lf 2056403) (lf 2056403)) (node (lf 17249067233) (lf 9076897071433748742214) (lf 17249067233) (lf 17249067233))) (node (node (lf 1026915284114751620) (lf 100066027552796) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 97926681115943860034904130) (lf 963886876006727764) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1876131) (lf 8560172032700990390284) (lf 1876131) (lf 1876131)) (lf 3473723))) (node (node (node (lf 4765048839) (lf 3408255) (lf 4765048839) (lf 4765048839)) (node (lf 26941189316623) (lf 139652204838996) (lf 26941189316623) (lf 26941189316623)) (node (lf 112713566560397) (lf 1044920335634071572) (lf 112713566560397) (lf 112713566560397)) (node (lf 110621361578709332567834670) (lf 7231871364596804927524) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 14161191059) (lf 900805692213452828) (lf 14161191059) (lf 14161191059)) (node (lf 9002857884217955877012) (lf 8264952078723155656732) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1098999269653364932) (lf 1130517867491098672) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16577781975) (lf 9445795906519405789222) (lf 16577781975) (lf 16577781975))) (node (node (lf 84122707067016) (lf 1008913531800387648) (lf 84122707067016) (lf 84122707067016)) (node (lf 12953559197) (lf 900818889037381684) (lf 12953559197) (lf 12953559197)) (node (lf 15101305037) (lf 8707601867903835865096) (lf 15101305037) (lf 15101305037)) (lf 3514795)) (node (node (lf 319525) (lf 116558836432926) (lf 319525) (lf 319525)) (node (lf 8412670172895966150788) (lf 792718755695558664) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7315693637) (lf 8781388847497343172622) (lf 7315693637) (lf 7315693637)) (lf 3375437)))) (node (node (node (node (lf 1106053) (lf 3391835) (lf 1106053) (lf 1106053)) (node (lf 1400875) (lf 112161863598126) (lf 1400875) (lf 1400875)) (node (lf 7047028807) (lf 1130481581190922252) (lf 7047028807) (lf 7047028807)) (node (lf 7449927751) (lf 9076536755975767752724) (lf 7449927751) (lf 7449927751))) (node (node (lf 109961364447364) (lf 12080144436) (lf 109961364447364) (lf 109961364447364)) (node (lf 8781505959233624260750) (lf 1008893188150919198) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16040730767) (lf 747687700647411739) (lf 16040730767) (lf 16040730767)) (node (lf 62129722695761) (lf 8781532974780047196196) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 117108257235077) (lf 1144003926154002462) (lf 117108257235077) (lf 117108257235077)) (node (lf 1107986125593821334) (lf 9371765731446508404766) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1108007568553951382) (lf 1062957274601717828) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1711438234930479164) (lf 9002902928456405270596) (lf 1711438234930479164) (lf 1711438234930479164))) (node (node (lf 2080563215) (lf 117658683834454) (lf 2080563215) (lf 2080563215)) (node (lf 17114325175) (lf 900819988549009462) (lf 17114325175) (lf 17114325175)) (node (lf 2089183) (lf 8560181037701221892104) (lf 2089183) (lf 2089183)) (lf 3440925))) (node (node (node (lf 872488965) (lf 3309933) (lf 872488965) (lf 872488965)) (node (lf 59926403915789) (lf 109963377180726) (lf 59926403915789) (lf 59926403915789)) (node (lf 128106595131529) (lf 1062934733606715404) (lf 128106595131529) (lf 128106595131529)) (node (lf 1908841) (lf 6125057705276382412822) (lf 1908841) (lf 1908841))) (node (node (lf 112710479093893) (lf 14362001475) (lf 112710479093893) (lf 112710479093893)) (node (lf 12886352046) (lf 963875883574804544) (lf 12886352046) (lf 12886352046)) (node (lf 1513262256791060552) (lf 1062939682415673380) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 16443662515) (lf 9445669804630327558180) (lf 16443662515) (lf 16443662515))) (node (node (lf 10256777031044682629126) (lf 1144008871808360492) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1548467) (lf 7822320301741961707564) (lf 1548467) (lf 1548467)) (node (lf 680011) (lf 1044949473161969744) (lf 680011) (lf 680011)) (node (lf 9445881521099197104318) (lf 8560226107782356140102) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1351843) (lf 12886147136) (lf 1351843) (lf 1351843)) (node (lf 140750441922736) (lf 9371954901322555981888) (lf 140750441922736) (lf 140750441922736)) (node (lf 843877) (lf 6051207673089068548108) (lf 843877) (lf 843877)) (lf 3326247))) (node (node (node (lf 13221798021) (lf 3449251) (lf 13221798021) (lf 13221798021)) (node (lf 130304812916909) (lf 117661166649416) (lf 130304812916909) (lf 130304812916909)) (node (lf 59928551710733) (lf 1062934733740933134) (lf 59928551710733) (lf 59928551710733)) (node (lf 7584194605) (lf 8707745990788493377558) (lf 7584194605) (lf 7584194605))) (node (node (lf 96217938911371) (lf 105564056256576) (lf 96217938911371) (lf 96217938911371)) (node (lf 7852171301) (lf 1144031963297857622) (lf 7852171301) (lf 7852171301)) (node (lf 5704933445) (lf 1062940781927301158) (lf 5704933445) (lf 5704933445)) (node (lf 69826975260727) (lf 8707745999584586399782) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 118208171532423) (lf 1144013272338382900) (lf 118208171532423) (lf 118208171532423)) (node (lf 4362575925) (lf 7379517383576880857140) (lf 4362575925) (lf 4362575925)) (node (lf 9224371956932425629850) (lf 1099008061853302892) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 141304291655872) (lf 9003074071839315427408) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 3691372583) (lf 116558702215196) (lf 3691372583) (lf 3691372583)) (node (lf 97926681115943859833552900) (lf 1144037459111051360) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892515) (lf 9076689873965052117004) (lf 1892515) (lf 1892515)) (lf 3178821))) (node (node (node (lf 13355786375) (lf 3539327) (lf 13355786375) (lf 13355786375)) (node (lf 61026049777679) (lf 15033303136) (lf 61026049777679) (lf 61026049777679)) (node (lf 130306960629957) (lf 1071941933398343700) (lf 130306960629957) (lf 130306960629957)) (node (lf 140203773485231) (lf 8707610890496253411364) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 29139004465171) (lf 1008913529384468508) (lf 29139004465171) (lf 29139004465171)) (node (lf 7986405427) (lf 819740901605031964) (lf 7986405427) (lf 7986405427)) (node (lf 9003002017000365523092) (lf 1062946279485440048) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9372058511608756486326) (lf 7305793455477668479024) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 253979) (lf 918844286085726280) (lf 253979) (lf 253979)) (node (lf 1564735) (lf 954862084565925940) (lf 1564735) (lf 1564735)) (node (lf 14832738461) (lf 6494001586253917896712) (lf 14832738461) (lf 14832738461)) (lf 3178765)) (node (node (lf 3288653833) (lf 139648580960286) (lf 3288653833) (lf 3288653833)) (node (lf 12027736542807803314182) (lf 891797947497889800) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15906709733) (lf 8560172033800502018062) (lf 15906709733) (lf 15906709733)) (lf 3178833)))) (node (node (node (node (lf 1597573) (lf 3318163) (lf 1597573) (lf 1597573)) (node (lf 11745468587) (lf 11677859886) (lf 11745468587) (lf 11745468587)) (node (lf 7047028805) (lf 747682759690207244) (lf 7047028805) (lf 7047028805)) (node (lf 6912794663) (lf 7674638249566820237332) (lf 6912794663) (lf 6912794663))) (node (node (lf 11476770955) (lf 13087719478) (lf 11476770955) (lf 11476770955)) (node (lf 62125695688749) (lf 918829991696367662) (lf 62125695688749) (lf 62125695688749)) (node (lf 16040648847) (lf 792723704772952100) (lf 16040648847) (lf 16040648847)) (node (lf 62129722499121) (lf 7674737337554715590692) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 117110136348821) (lf 810742501865848876) (lf 117110136348821) (lf 117110136348821)) (node (lf 450613) (lf 9371900839435329765406) (lf 450613) (lf 450613)) (node (lf 6510272597) (lf 1130537660042870852) (lf 6510272597) (lf 6510272597)) (node (lf 2089087) (lf 8707800059272789360708) (lf 2089087) (lf 2089087))) (node (node (lf 999903581552459926) (lf 123156241973344) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 9371810785588483047582) (lf 963870383332311094) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 794719) (lf 8560226073697495678984) (lf 794719) (lf 794719)) (lf 3359007))) (node (node (node (lf 4630618117) (lf 3375473) (lf 4630618117) (lf 4630618117)) (node (lf 90673421238059478307651596) (lf 123157516910646) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1044945627757707400) (lf 1153059502712422412) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 15638241481) (lf 7674584207470803320854) (lf 15638241481) (lf 15638241481))) (node (node (lf 918820095354028164) (lf 15033172035) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 12282405043) (lf 963880281621315656) (lf 12282405043) (lf 12282405043)) (node (lf 15101206733) (lf 1130537657895387172) (lf 15101206733) (lf 15101206733)) (node (lf 9224480056519836713138) (lf 9076843009546522525732) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 87421443301523) (lf 954858789453594670) (lf 87421443301523) (lf 87421443301523)) (node (lf 1564851) (lf 918828889500385324) (lf 1564851) (lf 1564851)) (node (lf 1810635) (lf 1130534362313244752) (lf 1810635) (lf 1810635)) (node (lf 8658083937) (lf 9445669823322025230406) (lf 8658083937) (lf 8658083937))) (node (node (lf 1351717) (lf 14362542166) (lf 1351717) (lf 1351717)) (node (lf 614467) (lf 8265096218100487585864) (lf 614467) (lf 614467)) (node (lf 843811) (lf 7231862344203410636812) (lf 843811) (lf 843811)) (lf 3457325))) (node (node (node (lf 1543577607) (lf 3391869) (lf 1543577607) (lf 1543577607)) (node (lf 6936768500368374268044) (lf 116561923440716) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 59928820162573) (lf 738675560972320788) (lf 59928820162573) (lf 59928820162573)) (node (lf 130307833233612) (lf 8560181045397803286550) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 10671480967) (lf 123156242301024) (lf 10671480967) (lf 10671480967)) (node (lf 99517816152213) (lf 6641602571436743295004) (lf 99517816152213) (lf 99517816152213)) (node (lf 7852433429) (lf 1130537658029604902) (lf 7852433429) (lf 7852433429)) (node (lf 13798700558169410289718) (lf 8707755006783841157158) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 7896026205551489900690) (lf 954863187500105782) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 4094074925) (lf 819754095744565300) (lf 4094074925) (lf 4094074925)) (node (lf 6510321693) (lf 1130538762238869612) (lf 6510321693) (lf 6510321693)) (node (lf 3219847) (lf 9003074085033454960744) (lf 3219847) (lf 3219847))) (node (node (lf 100617059360903) (lf 139648446742556) (lf 100617059360903) (lf 100617059360903)) (node (lf 125907571875973) (lf 698139315229851656) (lf 125907571875973) (lf 125907571875973)) (node (lf 1990851) (lf 6051198666989325418510) (lf 1990851) (lf 1990851)) (lf 3293509))) (node (node (node (lf 11208417415) (lf 10940022812) (lf 11208417415) (lf 11208417415)) (node (lf 91277957943850287122169870) (lf 810733705034629148) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8707854109071898132676) (lf 738675561106538518) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040911023) (lf 7231916400593078714404) (lf 16040911023) (lf 16040911023))) (node (node (lf 10182981059645553156114) (lf 774706001822973982) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 65424633258023) (lf 900805694897848348) (lf 65424633258023) (lf 65424633258023)) (node (lf 6376054807) (lf 1098975073886666779) (lf 6376054807) (lf 6376054807)) (node (lf 17248985321) (lf 9445615768031868780592) (lf 17248985321) (lf 17248985321))) (node (node (lf 1269899) (lf 1144024264971190339) (lf 1269899) (lf 1269899)) (node (lf 8523358271) (lf 9371954894725486215220) (lf 8523358271) (lf 8523358271)) (node (lf 8523620447) (lf 9002758780282980319240) (lf 8523620447) (lf 8523620447)) (lf 3326221)) (node (node (lf 7046750217) (lf 105564659515436) (lf 7046750217) (lf 7046750217)) (node (lf 15503794375) (lf 1044920334828765192) (lf 15503794375) (lf 15503794375)) (node (lf 16443613413) (lf 9076861011850404134926) (lf 16443613413) (lf 16443613413)) (lf 3342673)))) (node (node (node (node (lf 1597575) (lf 3342691) (lf 1597575) (lf 1597575)) (node (lf 15772016811) (lf 109963242962996) (lf 15772016811) (lf 15772016811)) (node (lf 7047028745) (lf 882790748511567884) (lf 7047028745) (lf 7047028745)) (node (lf 15638257831) (lf 8560172037099036901396) (lf 15638257831) (lf 15638257831))) (node (node (lf 1155085) (lf 13422362691) (lf 1155085) (lf 1155085)) (node (lf 4362477613) (lf 954862087250280500) (lf 4362477613) (lf 4362477613)) (node (lf 1071978771065159822) (lf 891802890870751259) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 111225898279995991999184944) (lf 9002902910864219226148) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 7822230220957885309074) (lf 918841537910636588) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 499763) (lf 783720900679024684) (lf 499763) (lf 499763)) (node (lf 1549291054145634376) (lf 1044943975603830854) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 14093889002893308837950) (lf 9076843027138708570180) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 6509813789) (lf 139648916504688) (lf 6509813789) (lf 6509813789)) (node (lf 1056833) (lf 9371864829330008408128) (lf 1056833) (lf 1056833)) (node (lf 1056865) (lf 9445777875628221857800) (lf 1056865) (lf 1056865)) (lf 3244321))) (node (node (node (lf 10000343173) (lf 3195253) (lf 10000343173) (lf 10000343173)) (node (lf 97318390292621) (lf 112163071557696) (lf 97318390292621) (lf 97318390292621)) (node (lf 1679563) (lf 1130494775464869902) (lf 1679563) (lf 1679563)) (node (lf 16040960235) (lf 9002749780780306956310) (lf 16040960235) (lf 16040960235))) (node (node (lf 918828892453707908) (lf 1597552) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 16308953267) (lf 954875281389813836) (lf 16308953267) (lf 16308953267)) (node (lf 5839167571) (lf 882796796832153638) (lf 5839167571) (lf 5839167571)) (node (lf 13724904574675183108148) (lf 9076870031144286797860) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 100615985504407) (lf 1144009973803499566) (lf 100615985504407) (lf 100615985504407)) (node (lf 1466539) (lf 7822239238048180518958) (lf 1466539) (lf 1466539)) (node (lf 1827019) (lf 1062977065811017832) (lf 1827019) (lf 1827019)) (node (lf 70927023611969) (lf 9003074066341757288518) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 99517413499013) (lf 86871887822876) (lf 99517413499013) (lf 99517413499013)) (node (lf 1663171) (lf 1144024264971518024) (lf 1663171) (lf 1663171)) (node (lf 1892581) (lf 8781388846397831544844) (lf 1892581) (lf 1892581)) (lf 3424567))) (node (node (node (lf 2617368583) (lf 3506557) (lf 2617368583) (lf 2617368583)) (node (lf 8707709974640019669132) (lf 139651667968076) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100344827885064449117683724) (lf 1130500273425743892) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1067481769849749676) (lf 9076843001849941131286) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1204243) (lf 878296495806578716) (lf 1204243) (lf 1204243)) (node (lf 846776247694688404) (lf 7527055294175667142684) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 117112149942421) (lf 1130511270421233712) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577880247) (lf 9002947947960004640806) (lf 16577880247) (lf 16577880247))) (node (node (lf 84122774184073) (lf 918839882200670272) (lf 84122774184073) (lf 84122774184073)) (node (lf 499757) (lf 8265006135112823734324) (lf 499757) (lf 499757)) (node (lf 761933) (lf 1130538762775740532) (lf 761933) (lf 761933)) (node (lf 3326211) (lf 9445831973799331790956) (lf 3326211) (lf 3326211))) (node (node (lf 1035923583015338118) (lf 100066161770526) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8412670172896167502018) (lf 738675560167014408) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7315726437) (lf 7231862345302922264590) (lf 7315726437) (lf 7315726437)) (lf 3227975))) (node (node (node (lf 1188989884648439812) (lf 10603749406) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 97318524477583) (lf 918820096091717660) (lf 97318524477583) (lf 97318524477583)) (node (lf 8707854107422429315212) (lf 792718756635082774) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 70926084202605) (lf 8707655926492527198244) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 99516071190675) (lf 864777994370547742) (lf 99516071190675) (lf 99516071190675)) (node (lf 135801968418983) (lf 7527046288075924013086) (lf 135801968418983) (lf 135801968418983)) (node (lf 65426780905495) (lf 1130538758212337712) (lf 65426780905495) (lf 65426780905495)) (node (lf 16510779624) (lf 9076689893756261417008) (lf 16510779624) (lf 16510779624))) (node (node (lf 103914386137229) (lf 112161125695564) (lf 103914386137229) (lf 103914386137229)) (node (lf 8523341871) (lf 7896071254737473241142) (lf 8523341871) (lf 8523341871)) (node (lf 8523603999) (lf 9002803816279254106120) (lf 8523603999) (lf 8523603999)) (lf 3195157)) (node (node (lf 303113) (lf 117659287601196) (lf 303113) (lf 303113)) (node (lf 15503909063) (lf 1071941932593037320) (lf 15503909063) (lf 15503909063)) (node (lf 16443547813) (lf 6125057704176870785044) (lf 16443547813) (lf 16443547813)) (lf 3424599))))))
set_option maxRecDepth 524288 in
private def p31254 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1da43c390b8a1771f7481d50b980fe001409950b78a1238da85ac21f069542ce2228642a06340c43e846d982fe048a36ac6d90b6a1b52858c61d077a1bac37984031d56108474490af806240a2856c18f1bc542ae1da861309f20fc2854c2811fed429e73d828103bd09361ca859308c508fe126823f069542967de87dca0530ecc2f484d30799144e1de842320511446288853d0a25428e03d8423213d4286260850ea13f010c044509d8016031284dc4d50799426684c909b02653dfe1dd8f7e825f0ed41f8812f213742343f050998c2613fc1f843118c4e01bc201430f861e0cdc1885097807a416a84ac05d031e04ba849c05d01260032848c8470ef5423e0078154a11b20cc3c342e98dc61b940ab42e585d20cbc172508b8b120fd428550898aca421e2c085a69f7701ec7dd5085828216342875083821615b42754fc587263f120adc03d010a006405c415782b6006c0ab472b8dca1caa840c1af008e070a83fc43f0935046e071811a9f0f15942d34661804202a47c3465d8cc2170432e507d846e41ee42e87b7907a1eda83cc4a10932026c06e507789be153a83ac63f0cf541ce199832d0b0e0662838c5ad201141be068802a83c70e341c881e2a0db193c7b8506b87160c22834c0e302a9419e2df85c10cf541963a685aaa0c717e42398660a0b3150424d4f7d9efa09da3dad0590f69418608b82e2a0bf025406e505d8b12153a82dc0950171408e195902310a9416642c88669f2b05cc7ca854ea0af18a40f150558b06169c29b84988b5b0eec2b2856707cd065e2c881968b5716b429985aaa0a715a4804486f90de1f2619587cd0f91414643487bf909e1efa827c7470cf63f261c88fc8831305c40c447278e4e41361c2867aa097161c2d35049812a02da823c17702e202da822c7dd107f214c41f5043836608640155041934a268c0cf89b8a07f0e141d3503d803a176a81dc61720730ed41f75037856e0d2a3d6c1b10c4a176a3aec7ad0eba1f8c1f950358b06126a819c62500da077a818c8530ed540be3ed88510ed131ce1668c72a05b01a424d502b90b61fee42787faa053010c1f25027948e27540ce89ec8d63176c38386b10a9d40964288750a04721943e14fb183563ec40de50218aaa1c321e5c3b30795407e1da83eaa03b21443ed4a85833e2a1280dc53b0a9a11e280cc9a5033a26ba80bc9b7135a04ac4d2501580e64042809c35b0e1d404603d849a8d5b1c1c356500f8766178c20a83ca958f1354563500d887e11e2805c241069540262c185a68d5b1ab42a7500781c6047205fc593072a1cba05dc0bb002202fa7c0c38d1f013f762b583d108f12f3e1c487050db61d24396452986be194c389446382e6065a1d8c5850761117e22f852908c52ebe2af864d1ee10ec6382874b075f0e243974125824a2ebc39a8bac824b1d0c39c8bce823f047c0098124811f0ec419683ae811b023c007808c9f3f01ac0464757809a0f823aac00d0eae1d52232c09908ca02e2004c2a71f3d000600480011fb940161c98730a00717cc1ef50018bea18e27ffc1b103bd3ff613f8ffb836218ac0ef472b871e1caa7fcc4dd09c2153a7fbc1b10c3e077a7fac2bf06953fce2b5847c9fe31b2437f4fef877a109430e8402900f0adc1854121809a04823adc75b100e148a7ecc1711fb11cc638287308f8320cc3e04fed8362076a7f3c3bb1fcd3fae1dd81af009e00aa7f4c4c10a9d3f9e1f384b507c911be2fc846f07cd3eae2b5854e98ab001c0008faa8eff214c3bf483190a220c2420c75d1081122624184890a0a153a629cc5518a6153a7f2c601009e0f8a7f1c8170fad3eae07c8fab0a451e9e26a8ab48ec31d843d340f5901603d43b087829fc305dc04e4fdf84fa09ec1a54fdd8a463eb41e64827904e3f6e41988069fb3153c19a818a9faf159c21f84b708f13f56246848b05193f4e31481e09fa306c40f14fcf8976169a3c9c5690f2504561b68186820b0454082802a9f9b0404087802a9f97085c14641878ada061a7e4c59102e6036c0cc4fc782e23ed27e2c7050b1e19e43974fc3836218ac0f14fc18fa61dce42387729f7f15b408584f09f6705c47d9478190661e02416c84710593eae7d5877e9f7b214c3e84fbb8c5607827dcc82d108e1f4a7dbc8590f693ed62b78fb386ce06227d8c7d7102e1e927d7c5231f5b1f447d5c85310053d8e2b78f628e571c143954fa98fa2214c4114fa78c7e19627d2c8630d413e8e10b828a90af1d9c42f476390ae193c3b188390d49218e4318865106d046608c83db09e120ee35087658eca20ea7c7c35d1f1d3e867b388549f3f0d941d34f9d867e0a3a7cdc0af03113e660d981b506953e5e10b825c8f531ea442887ce8f1b21643c64f9581d2065a7c9c3bf0782153a7b6cf6d0d493e4632782369f1f158c32787129f1b0adc7c5c21706d20d2a7c4c36b02123d827c3c189030a0dac0904f858ac61c427c1c11102d53e060b9813f032d3dfe2fe83e4903721443d447538ea6206c2de4f7d9ef21c827bdc14302d13de643587bb907a1eea3dcc8650f713dde071802a9eeb05cc0cc4f73898213aa7b8c6a11edf1c4c7b6c8391ed7216442b479790ca1e5a7b4c86d0f3320643cc4f6790ca218a7b2c363074d3d8e0b880b30f270db40c447678ece1e4a0c3c1710216061a7b0c171030d) (ReplayFast.packedGroup 6 0x98c06350ef8b22439e21f84988cc315bc33050e1a1c2078284dc3b30bc6426a408d0e71cd51ab61da881081d31ab42a780e90995418e1289062a1d30084091507781ce153a271c4e320ed0f361d983cca1c3076c312827f0939415e03b81b1060e415a85ec609207142de069802a9d4b42f43b4481189f60fc23ffc5310ffe213c40848458bee207631f86568f0719e4802475d81c204ca24ac4950a9d19261de80790a12100a02bcea50eba18741de8057080a1e0c73581ad21d201bc20184f3216e43842ee85f30be217bc7448eab1d4e0ecc26990ef1d5a1aa487886150dae2114429881d0fa216f432483cea1e300b404450ef8f0639ac75290e10be23aac2f98e8909a61d7402b84050c3a0ef4874806f080642dc37590df214543762b584eaa1473aac70382e509da0b445a847839d4a1d7430e83bd00ae10140d8807b080643a40f086eb1d5a43bc75586a921e2381c17282d12146381c7558e8909a613b486e8a9f1086051c3e58e370f06202a878c07b21bd43be752875d0c3a015c20285f10c7143a68748d62a1db1bac87250e99d4a015c20c8e890be64382873c2eb21c94386752875d0c3a015c20286388ebb3a5c87090e71ac601b47358617035a01a46f1806b1c6e014c1da8ea505e243a430c861b1d523ab413784ff0eb943a674b8057080a3a942038e890be618e2873ce970822015a415c853105543868708e968ebb1d740ea50e180ae101c74484050822427c6b144a1887e153a24ec49d0a7e128286ec5e909b21afa86dc18d02a942f6063909d90a21de284cc22d0bce11648625095831e032a3e1c00b02590fbe43287c30655015e02b83ef00f639ac03781f31ac50fbe02b83ef1d49202e070878989aa00e407c43ef9d2e0ed402983ef00d601b40348e371cd6378c178861709f60fc43f088330f0e063c09a43ef9ac642f4029807700e638dc6f18e9709f6358c1f78ead0dea3abc4058005212a167c3c490e10a49202e27d807f0eda1f2c40586d2957317bc55ac63f0cb520262d7903887db0ed41f646d589fe0bd484c45b3a13a04b21f7c2f507dd0fae1d985b280af015c6b18ea507d618741de8429080613cc86d85090a0a3ab4873808b008600fc7448e0709aa2ad429190dd09d21b2440486f70aca2a6c40b8eaf15720c5c42587370da9439e30e83bd0852100c86d814721ca39ac85b8a2ea1cb06c47dd50db8c3a0ef421484030b12184c0458043007e3a2470390dd0de6143c26a84c11569184e86f816489e3057c04543eb80ae358c7528e9721b6439431a842f07d639ac87390e31d12381c26a86131d5a1bcc75582e505a22a7c276c4ed0a6a13c2309c617076a13e417985b287d706c40f083071d5a13e430982eb076a0faa2d9c4d50072148c401880910a6205c3e8884b079a16cc36b50e59d2e436c87390e91cd6022c01f90dd0de6439475650eb8dbe176a874ce970362187c0f0808b060e010c01f8ead1d12381c27c84d5156a2adc26084e90a66142a420c02d008600fc7448e070bd20b4426c83cd10821afa873c15f1c0e439c73590e51d5a1bd43798eaf0b563aac172859f05a2289a872c61700ce13e417990e52155439e1da81b10c3e078417583071d5a184c27c83eb87d643963f187db102e214442588010dae1b4c35490e4a1c700fc04250db9d2e38dc86d84fb085e3a2403283b521c639ac30b83f10fb6214440085230a4a134c2cf90e59d561bdc75750e3a1b63a5c71b84fb0c6a32940d881e103be43641c58a6b21c639ec85c8de30326063c4f450e387360a84521800913fd43863e5880aa1b738dc74b90db1cd60bc430b8065076a13ec1f887e110661e1c09980e11c0e437e01f8088a1bb381c75582e505a22a6a86dc61f0362078471b8e9709f6293c86cc6eb0a21030e03083b509f6063c1f8812f0fbe002c423877b01850f961dd83e4a1af40e486ac0c721221f7a869c56d030943462a2853f0a1542ee3e8885300ce42ea867c03909aa03841e681330f9e43364288784a1971514285484d8776012442650c9887e127a85bc2f305e242dc75650c78fa2135442988030a4d431631e8654832f065c82f50b984fe3fda858c5cd0b9e00aa426c47307c511c623884670a9d20d630790388da7167c292466b828e05a2333c2eb03c10c1602d90aa85ff0bfc182834a80af3a9402b86668b73108431c43ef8c2642e202bc0571d5a17bc0f982051cd639ec0d8861f03c2077c85482eb04c609fc75486391bc6183402a83ef1d2e1084744803100fe1dac3b688530f961f4441a884d20523aac37b8eaf0e321b4c2dc866a80af17bc30d81f307de39ac74b81b103c20c1c8588e370c721f4402b842110a63a243b5803100fd42fe429881d0b7942ce0d881e08ccf199c85e484190821f5a333d0bf21663a9c30e81b103be098c75682051cf642a413f8ea91bc601543338e89218710842f990c08ccf183431e803100fe1dac3b688530f961f4441a90291d561bdc757867f0e32199a860c61d0c7142ce30e83bd194e07cc1028e6b1cf606c40f081df21521bac36f827b080618dc85985daa06340a4818807ea17f3a5c1f7861f217b07cc73543ef80b60ed40f982051cd639ec0d881df2152098c13f8ea91bc6183c1f787db0fbe214442387690ef601fc00180c6a173016c1da84fb07e21f6c3f088511066)) (q (ReplayFast.packedGroup 6 0x43ca409c35f1f2106661dd8198902300f4042480f8c3218e2406c683213104662b581188fdb15bc7cd41bd835606f20bec16d02f90f1e1d983c687930ecc1e443cf87660f3a0c8c16f032107560d681d487e30ed41f843f3876a0fca3e6c41721c11e563e687948f8f20643e347cb90321fb23afc7cb0ebd1dde3e587768edb1f2c3b647e3902e1f8a3f5c83d0fd51ef642787bc8f8b21643e2475990b21d623f4c8590fd11f4643287d08fe720cc42447a190661e823ebc8470fe51e7e423879e8ee3214c3b8475190a21d422dec81f0b7914c640985308fa3203429847c7902a14c23e2c80f0a610cae3e3832a8eb31f14195400d8eb200323a8c75100191d7e3af800c8f8705c4869479380c220d23c3c56920950c461de8310860b10441824785836240ca3c1c06720751d5e1dd875680130e1400443af8e0a0eba237c3bb08dd1cbe1dd90028e5b187c800472982e21e4a075c17501d51ade38386b68dab1c1439446858e0a1cb2333c7050e5d07760d881dc830705c40c1418582e206120c5c1710315072e0d781ca839306bc0e441c5835e07120e3c1af038d0f861dd83e087cf0eec1f346438e12190a201c3bd08050b060da82c089970f0426541c3835e070a0cac1730329066e0b9819a832705cc0c9464986c23e121f1c3bb07c50f7e1dd83de8c0f01dc7e945078b1e1e0a250c6270c9111ce03990b8817f1c1405f430780f63f0a0efc3bb1fc9076e03080671bb5066623583e2819b0cfc19c830a813b00ac2e681de80af076c04e81991ac6033403580570c5e1b5421941e18982142a0edc1e1013b066474b809d00ce39ac0d880611bc6358c066806b194a015c0af8e07040e3f4c73d8ead09c209fc27c862503b6051c09f907920be14cc6dd818502f6274211fc1370055078e84e87ce8333358c02b86670c561e1406681991ac601ac1de86670c56100c28381b1194a015c65382070c0e3eec73d849f05fa051c1818537087e078c045823f1d1200fc6dd8185082e381c0bd8a7c83c70664066862b0c92358c03583bd0806141c02b862f194a329c25086fe83330ef46b180cd00d632942398e6b036218ac183803f01c6057c01583f520d2078c2c880d10331181e0d88d63019a01ac02b8207214d0c1e6b184731cd618ac3c3805708463a242028e0709aa43843e888531006148c27986851d12381c26a80cd00ae181c3028ead1d52415c183867921461aac377468580ae43843eb8817105218ac0d885e31ac603340358ca5194e18cc7dd81df05fa081c73d82811fbe1a14754478788e62042066c0571ac638dc06680651d2e199c02e8de30c561e1627082071cf5138603681b104fe077a130c4470a9d096e12d833104c1137629b849e8943010c1de85fd0a260f8c27084dd094103366b180cd00ae105c74480430cce101487a477981da05922ddd0291f5a149a17fc67d0c6509f620b909a83c302346b140cd80ae43e46b1809d00de0ef40d8862b03c23eec0ef828104fe03342018589093e1514375850e819b16ec0f081b1013a18ac6b1806f03be09fc6f1827d04c63eec1758e37077a020c2118e8905fe3ab418684fd057a00ac048818f026a1e1c419877d01990bfe02b85e3036202743158d6300de077c1408ea90c0a09fc6f1827b04c63eec1758e37194e329417f86850c662084428818f0ef11a1602b867d0d0a3a9c757824f074a0ac23bcc7790f0a1f0c06645bb9ac6027403785bb1d12010c211808a8b7707840d8809d0c56358c03781df04fe378c7dd808500ae178c1d982eb1c6e358c016803f204a381c2dd90cf09aa426c42084fd0fa23aac75688530de21b944018eaf11b61cdc29350258766358c02b802d007e00f47038dbb01c2426c84990250f9d43ee12a834aa1c300e484d50ad804202d27dac5331f1b14dc24d484d8bf22132425c38b1f191f6e0c780c48f5f1f2c3d7409d80ae43e404e81e1a1c239ea04ecd6300da06c402b8e970c120ed4207809d1096057c71b84fb07e21f8441987870fb618a40f081df05d609fc85681348fb7358c03681b100ae3a5c207809d1096057c71b84fb0c120ed41f887db10a2200429184cd0a4a1f844198787007e18bc6528ead0a220bd409a818d031e067c6f1827f03be0abc82f8089116227442df8fb507ce10ca870c20700ad401629a850a909711cc7358d6300da438c04e477b908e1dec062475d82f6028a36ac04301091b4e21f847c8d4f162c802409d813a199e735847383ea015a04ece9700ae103c7038609076a358c0d8806d013a38dc07084fb0daa0fc475687e10c52199a04ecd6300da06c474b875d00ae103c7038609194e32941038fd31cf63ab427c90ab0fc61f6c40b88511096200429186d3099a135c26a8eaf1d563a242fe83bb00860f9c87082eb06060bf409c86d700561a9c04e82af05560e94821834a813b110c1dd81b103b20a0413d827f0bb602742398642a1c3358c02b82071cf601b40d890e08ebb015c3ae90f983ea39aa3aec057081e381c30483b51ac606c403690f91d5a18a487d8e3709f60fc43f0866790661e1c333875ca1f7381c87c8ead1ac601b47e950f980ae103c27c90ab0fb62144400852309aa3a246b1804321ef01b404250f580da022211fc23f02b53f4e0d883071fa51b561da86d4a1e706c40f181929ac7015c1058d62a1e3) (ReplayFast.packedGroup 6 0xf2227bc05705f210143c187df0fae1f847ed85b31b5e3ad4257844908a61ddc17c842f085213dc0ad8251193e38ea6d7c4051b5d1d7601c809308aa1d726d7c7830fc23f6c706815f1b5e13ec81d4daf8b3a149c29284d317721bcc71f44f7880a015c6d784fb0a4a3ed480684f69b5f36bc2ce8455095d38362ce85270a4a134c26a84f91c1a1bcc70745b3885e10142ce85b30eee38cc64fc4fb136d1dde03587768b67149c29284fb09f238cc749815f1c06135c3798e9081470be40968429085e3a1c20280570b66028a3edc5670b4916ce2ce85b31f8220422d9c09f193e017c3ed80ed02be38d417881a5831e069484e90cd0b651f6e702803909aa149c4018fbd079a0f242f38449220e3a6a051c2f9025a10a42178e87080a015c6dc84550126167405187db007e02147e0c06b1c6a063c7eb47db9b72115401b805f0fb5028e6dc80371c0a429c26a80a31f820f223edcdb901261dbc25790a70fde057c84e87db1c69133e1c7834a83c7024c0f18ea6825b04b42678ddaa00f3f6c3f04c8fa1560c4627c8310825b0be40968433080a015c6478e6d1cd2018430490390fbe1f8480e87d71fb620843a88e6f0bf2010c2ce84af08920f9c26685269faf26e485c89a49f7738d40c78fe5102e2a3a75ac59d00ad323e09682f90866101402b81f51d321e0c3ef87e10fae3f6c64780430b3a12bc2928527089213ec2668e3907ce01ac2fc88111d62115c6de4c8f8f061f847ed87df0fae010c2ce84af0a4a149c22484fb099a38e41f3815f0bfa382426b8eb48ea3177c347863289ef29ac2558a58825b0be4202805700de108c27b8e6d025a20442ce8750825b0be42118e6700ae376c64784050fee37fc0af8fd31c5e167402e8751013e069484e90cd018a002c0968fe513d60c643cdd06513c11d467338db51f0a433a27bc751099f07d46f241a58b3a1e6c3f78801034e069425785270a4a0d4c2b0817d0896133c27b910a95171f4c3eb859d095d1fde2ce90c68eef3eec042476f895e028c3bb87f681eb03d4293475180be06b417c842300de101402b9105221207d44088dbd08aa1d4484d8fe50b3a2a3c7eb8a8a8ea3115401b80930766436c3a884cd09aa1dbc70480a3007e05e480350db8766024c22a875121b5442617c8423220a015c202910903ea32b46558e3905e2426c2ce8fe513d6277c83282af05622784425910d86362772885c7d10f1544260af81f51c12167401c84d50a4e200c7de83cd0792179c22484551d6236f4883c2510cb9431e86387cca20b07d474550db8f9e0f223a8d09d0ea2031406f90da8eab1594274412982521d52881c5931ee944062b38476a1ff1df47ed85269d4f00dc75350a58bd20f3284dd00303ea3f4a83cc043204b17cc1f14fdf8c16185c74c4f8d8722064a17cc2f901193abe0c9838d07223fb2756c3671ec13aae1c38192977313e472043118fc23f6c29242f985f20c4475680568133026405b484f857203aa17cc2f900de20ce01e80888623015c188884e88cf0bc44ef431180ae0c4484d806f10323aaa188c31100ae41e4419431185f200f47c6805700de0c4440c8eaf08063f942df83e308ce127c2c18fdf031e106c75b859d09fa2c62588c56f03090be68128f8d00ae213c5888dab1bbe376417c8de100ca13ec8528de500ae213c5dc50a5806e182475390a507e143f626a8bb0a1f314fc2d34b1180ae2c44812884f1d5943ce27d84fd1d4143861408784a1a71154867c0371d4e12bc759c7d70fa52c4602b9025109e3e340378311103e3abc02b88651fca0c3c5888e411c5e16741798b8c9623063c2ce8b10909f213c03788191d652ee67c68dd92132378427d80570b3a205c5dc503b8b3a149217ccdd900de0c4440f8de91bb60be427e830f17154096812903b00ae4264756c8171d59428e1f183e10bfa13aa812d025102e428a85cc5870329429e6dc817b1c09428e02b903b1d593dfe2728f7ea04b3e340378311080616fc021902507c9426e2058de0a13301bc40c503ba13e01bc83c903aa127164c0cd50798be6203c24e503b80ae427c03788328887110c7f050339942328c2a7400da11a0032812c16509ca1bfa801c18f1c713f962c881949fbf106c71c4fd3831e38ba7c8c2f105e639027c6cfd300d63e3440c8ca7007e010c7c84fd380d63e3440c8ca70086213c02b4fc39cd207b473c4fbb802605520f1c1e301893e6e74c8e6903e239e27c6cf8d00ae329c0218eb3007e3e465278fb51d06205c2748a510a2e29327c6c06b1d5e015c65380431d6621947564f859b6a11547334eb38836104c7454eaf8c46100a756c59d14a13aae20d8de49d531a643468eb29d4f115480746ab8e061aac3804e978bf20f8a744c0e302a93a0e29e8545093539ee1c5830a9cd71d340474e3790ce3dac7c74e0781c641a40ac838d1bc7161c7ba4775812605ec01980a303521e843ba4dbb8e8e16aa6b1c5690309329e0358088994b13e474148db91b639f40f68e6c91b707d41038e6490cb40242c184dc90b31274429c28110a318947ff484f8826102c74348499bfe05ec6da415785d6055a423c591072a3dd2420c781001905560aa8159071a20f62c88f74906b1bdc04748338836102c74c481f8c56100a40cc61d0805205e80485831f1903a67c980e8825f0194097481582e6))) (q (q (ReplayFast.packedGroup 6 0x3246f442f9800601b431582f91ffe098c04884291bca101418890e1040e3772188c0570b3a112c6f3425580c21e4c13590d4848b0adc16f41e3843e176a0d2c8230c6505562a1854d093503d62f7881c819701b442c40a389ca0f9a048c00300da0be405183e900ae02441e184330c3e3ffc13190b3036210142ce81550196127440b8671117218dc87540cb81ea032c720415589f605540f140f580c2032c27b8e0f02be3a22065c061191d024617c80030146015c048806100da10142ce80f50c3e10bc7ff8263191e3a4c30387a11c66032c27d81558efa3f6c81d40f580ae167403083e901ea323c75b86071c72400c40a84fb102e2c6207ac6030c5240e41888eb68123028c02b83e900060be4202862f0866010c1dd80610c1240e43ef87d701221a643fa40918c12018481c87df0fae024406fc6870fe9030e2e486568123018481c87e11fb61f7c848806d0362037c7ff82630196031c0488093005603d43d78853018638c207ac06d01be42cc303813901ea329481d40f580da214c4088dbe81bf18943148ebf0b3a13e429240c989f216746da40a381be000c03681a50146015c2ce80c91d32187c7ff826301ea38d440a818f151a206c87986f50b5503d605181a500ae0be42ce80c901be000c74c861f00da3ffc131842f151d037e00181a50146015c17c859d01923a6430f806d21663ffc1c5842f1d0e0e6c036840500ae037c71a8815031e114206fcca31942057c17e8e0509aa00e42938daf100a112422a84530f3e36e474d81a902f2091405d40c980ae000c03682f90852108c3158e8b21ca3ffc131838b1f920954064803d080a015c1cd80df2006206c8328a8881bf32ac65682fd20d20554704802101be135401c80f51b5e05e42248453017a3ac4122c24521f50956001806d0c563ffc87282f90852108c74583bd01063f2402b840504aa400c1cd845084ab0e2c03681b102be04e4704802b09aa00e4223821d1b5e114c12a8eb088a31e6c4f54255995632b403681b102be0bf409c8e09069600ac26a80391fc236bc12a84490cb908368798e3483c7017484a41a5840e028e02b82f9000601b420280a31cf210a421190e505d638fc8718e771cfa167464a8e3f218e057c718805d031e078c0d240a380ae0be4001806d01462044106859d01923a642178ff71f76098c54740c980da101421484230c5636f47458fff012600dc22a82631f9212bc3b787ef02f6427470480c920d2400a106c00300da2044429849d00ae0be4001806d10a6167420284230c563ffc131820d0897181434384b30fde1f5c41888250cd216c4319420d9d1e434c6df41a79d4e115440440a3800601b402b88530146167424e82f9000601b442981cd080a01f402b8429084618ac6548e8b1ffe3f2443289eb14d2400c2be820d02be181c3d88e091d6e135401c84f51b5e114422587d08147015c001806d10a6028c2ce886514dd055e3e68fa90c65028e17c800300da101402b86871d3a108c315859d1d1e3ffc7e4886513d61ebc0af87f71c15000e0018ddb014607b46ee412d82ae2092001c1a700c2015c3bb80a305f210140968e65100239b42178e670b3a1a6c25987f10fde3ef484e901d20720fb42d784fb1c5e01ac0308a99031a031400183cd09aa3a246ff4a99a0d213dc6ff469b80ae16741f4869b1cea1bd473984f9102e2b2a400c061080a182434c90390fbe055e3eb87f4825b015c05181a70eee0be42028157085e07b409647f58b3a12ca3d7c18f1c791e860c78e32825b39dc2ce87a11c6213ec0c7812c8f4301840358e8909ee38020abc2f9080a069c3c187e50f5e1f7c848861700c21ddc3d082670196055c0f8900282af055c06547a1814607d473e41a78eee028c17c840500ae20047328e690b3a10a403784231cda399c34c84b30fe21fbc3fa8fbd213a1e843e68dff1d1238bc7e9805d01960a640d34a8f80ae16745478e0720d23f2454c4a8f9d0e015c2ce8e05102e377c563480185f2028c706880090372a3c7c68a9890031ddc05182f9080a3e6c03784231002015c871859d00be38fc13381f120063a2c70480cb09aa43fa400c05701460be4202877700d6108c744859d00be38fc13381f11d16382426a80390a4e200c4008fbd213a206c1e680cb0b5e055e0c6815703a938fe73b8e7d0fee38023bbc05701460be471f8eb311b610bc733859d0eed3ace17c80a31c7e3acc2178eb500c207b41f482f9080a015c2ce8db509ee13ec700815f1c613ad60f68e769d67028c46d4e3f85f2028c46d8e0d88523f0a6efcfb51d0613a26dac81714d136ae7f2881713d52b06229900e91b3403c404ceb30961076e43289ea825b3f9454640a385f204b421480a31bb637840ed861705f210a46f0840500ae20246ec84fb2076401c1f8480980ae0be42ce842f1bbe10a46f0840500d620244088dab006e11540358c3b1b5e133426a8dd7007e381c071811d11ae23645608661005536be2938fad079120260af84f71bad028e17c812d0852028c734806100ae10144048e2f09f60fb4424d0072075202617c80a3025a10a4734842f1cce015c2ce8777080a01ac4088db51f0a024c01b8e8910921dba3bbc061080a13dc6ff815f1c5e3f4c27d8fe513d113de01c84d50a4e200c4008fbd203a20241e640a3825a13dc05145b389aa) (ReplayFast.packedGroup 6 0x2c6d181f704123b947fe8f048fbf002c3d78da2845708ac78284730f6307cc772422b8016368c6ab8d5503de07ec7728ebb00e608aa3d7c60f00b600bc3d0c77720711e7e0058da30efa1e6e0ff8eba8ef301543bc477d8016368c102820b1e0a3d6412483c88ef31e4c3bbd02f00fd1dbe3eb84b08d3717fc0e445b3856e0e2c18644f58a66143a23dc3691f2d0fc609d80ea879317d40e3427d89824172006c53d0b4d002e005800c819705ec4e0406589aa0f32005c06b00163c146ab8d5503f23aec020820703da09f2006c00d1ba600f40328f4100de032c2938f5885db3e84390406580ca00346e9803d05da0f2487a8ee48793002c0f68f0485db002c78283c91eb20bb40f88ee485db01b417643c99cc237dc21884f51ea101960058f0500ca07b4772406580d200346e9803d012a06c40328f41077a18ac872802b1ffe0e2c142c2bd0619019603482871eb600346e9803d0112101404a8e610016355c6aa806509f6183c1f887dd1f7a032c7ac842f0456187c7928ebb1ffe17b401d83cb050a112405c904906da0962006c00d1bee0f24034809f00163c14044804300823c9475d825b044e11ec4fc43c9813e002c78283c91e82108c21484271e4a3d647a884510d3212ce22a8a5c879339841f484fb0a220f240658f588793027c21784311e4a3d44228845514b1032e00582071e09003600680cb01060204176c00b1e0a355c6aa81f9040e07b475d827d9eb23b94115c61f0bea42cc7ff81c91096071a065c00d1cc2032c7a08511193d088e30081c88197027c21184271e4a3d44228845513650036046800b1e0a030404f8e610ef238a401f839b031e032c4f0808f0e66003406fc365074e017e19c825c801b002c7828e61031e0e6c4f0805f1d7603046a9800d0456088c06f8f650385037e1b7838507060e244ed89df13de09ac176886f0e39032e0c9819521720e1c2c68a3d148a146c521405f8182027c0db822704b600364fb8eab13b1002e2598df7001638a402f8ee500da003420280cb026602240468f25008200f475d8dd30356024c2038f4121ca207c0a38e6100ba0b3434d40cb9ea216cc006c05f1dca43847ad806d096637dc0068f4100c21e4c3ef90910fae032c6e9809304fa3d4406382631fee037c7ac427d80be3b9403681331e4a002c71480cb1ba600cc2598df721c23d6c0068f410f261f747de84d504fa0f347ac85dd0c3e055e21886388267010c2168088819712cc6fb805f1dca43847ad800d1e821e4c3ee8fbd00da002c714803d0112032c218842d1eb21f34792412f8c02071a065c00d0966017c0658ee4801b017c77290e11eb601b40058e29001a374c01e8089084610a42138f251eb23d4430286870bc6055a006c05f1dca4394175806d001638a42598df7012600cc0978427103e022404684f3008601040a38f251d7639841d981ab00ba03840068132825f3d442ce800b1c5205ec2598df71ea2017c77280330126027c036876f08921154792804308460f8440f87c321122bd202fc05f001638a40fa8f59025e01ac27b8f25007213543bb843108523d447a087830fba3ef41e683c90bba17b422a8ebb1ba601043bdc249038d1dde097806b0eed04be0fa8f591cc204bc7a0806f08521dde044804103ce3aea097c00b1c52038402f84b31bee185c27d818f025d1d6e06484fb0daf1d6c3f046ad8082070a02fc40500be3d6420784171e823c94037909e80bf10140058e2900be3c9420384d51e8201bc30e80890c7201042f88ebb1eba13b416982e514451a6e01c83b301c22104405405f8b663d4420284b31bee017c0d6800b1c52010c2f984f7033218e4037806b1ba6180c7a08e61012600cc1da80e109f61d7c3f283f28b67101425984a50836102c2098f591e823c9403788190be641e440785892191002e01f800b1cc21396035815f0109076e2c4850a8017049c01f84b31bee063c0ed8f5109ca3d0428884fb00163d6421890f51dca0c3c1788fe51615002e2728f4109f612cc6fb818f00ba103c30480c9025e1f7c005877a89cb076c7a8803f00de13920edc03f096637dc0ed8f5909ea3d042d7c06f0a4f10a404441db8b3a12cc6fb84a5031e049c27a8f4100de12cc0fa8ee521c23abc0ed44f58b3a12940c7812707d236aa259c0690b5e3c9402184f7011202147ac8405085a108c27a8f511e8212cc714815f1cc213ec42480c8896703b403485af1e4a13dc7ac84b31ba6010c044842d1ea2149c2ce817b1d7618040e38247030641c44e945b18b22118a2d7c0691aae35542938ebb008216bc7ac81f51dca138413f85bf1fda071c0e482b7048e08f41a58383055d16be0348041010a16bc20283c3085210c42fa8f411ea2071c0e482490586374c22884550b6238a40af8e610a2213ec52c45b1806e135422585258a4a1f522d7c0690112010475d85278402079c7ac84731dc911ee209840708f63d42292c78102f603ea27bc043085e022227ac6030c16138477244e5884e0222259c095007a01a410080851d76092484080b9016a12be084836b090315bc7b0447b891a3d02228c47b0a6e1202225c0390b650a1e1438850862313ec5dc42f98056052406e40c980ca1ab2048c6a920521b5c3f987d4800702440018dd905f2378402b859d09f636d2001c09105f2378400180570c0e)) (q (ReplayFast.packedGroup 6 0x1a12838c10905c93ff61a882951ff941ae6b38eb103ee39ba82ec5f70cb241462e886ca839717fc0e5503b86520b52817c5890802128a1c9c393201f1b8c2c58684a00f162409d850ea007042c3e14f6d86d63db2283c6e30a0d3ff610882369f7720ec51e89e310763ff47dd4e359c6a1c4a7fecfc10636287a7fbc38b061e03341478fd7824e03040c84fd3821613a27e1c14502d13f062b48f889f77272c0ce8a3c9f5f0e243a58f5a907720ec5294fa58f7209c26f4c62903b9293626480ea907726c44f1883b149a37a41b3816f14a227e43a085550c9e0d7c389885510ba1edc7d28a0d06fa0a5c1088e9307de08cc04f818302120b1450f4fa594a215544fc835f0c9e1d04389885d0f6e21547b38de906ce0e141d583a70e920a4452a8f7f0cc63e9411d809f03063f1c0838109097a292c0e184ab00ad3e964fc81b9143e04240c18f610a6614dc2b784bd02d6425c24f4a4d907627e47d283890e963acc7ad858510b23a242b389cb149a287c3ca8a4a9f4b3e9452a4fad87063e5a7d4c74d151d3e9641d89f90c9e1cd47d28db49f370e147cd4fa58ad2159c05d865d1396292c3a680a11ba93e6e1b38f978e9a0eaa7a8c57f07021b447a84eb38ad23aca7c6c0731fd93e163328f7f870215fc3904f77888e3f827b6c10903053a3e3268dab895636aa546c5fb038d1e561ae8a8d0d7a1e544308e8e9ed3157c38947f384221fca7aec2971bb93d6e1b183aa9eb341443914f5182561c8c7b481909e83027c75247b387de1ecc1194f25811e0eac1c282aa9e0b17ec0e24ee58dca1a1275fc36710090b26164817c90af3a3c42b817c9d7715945474eb58e923f12759c74b1d5f16142d44ea581da060a74ec36707553a4e1088297046d3a3e329855f0e293a262c287470b5114a62af85289cfb10fc23b4e7983ae41aa73bc6b90c9139ce1bb871e9cc30e0c1d34e4186b61af4388483b9076278a71fc665175d38c60b2803d194d20ee41d8a3d033a38c44e54e3d8cca1c8271cc2b705c538d63e3885e9c6338cc4d8831b1c6138ce0d08a509c630db42b48f610212287a717c7cb08b538a6828871e9c1f0444275469d90c61a72705c5691c153836326845a9c171ca47b08045014e03f40154e07898a03aa6ffcdf704ad20ee41d8dfe9c0315a46d74dff94aa2bc61c4874915e137867b6870c95e30d941d5483b93623784529800915e20a4441d4de994a2067c4e5483b94a215fc1c0819f0e7628344e586651ec61c84525886b0956193441d4af18012283404787330afe0e04332872110ce3dac528819f1bd22bc46ff864d149537fe5288365074e0cdc04787330aaa408438986b906b6379c50f4df78bf60722578c66515e212ac326829b1b5537a60cf8f631395379e08482e296330d941538b189bcb13042864de194a61d346df808f00120a4450689cb0cca16ac252873506c22ebc25b8a4a9bbf04441714ddd8cca36aa6edc07702d1376620081450a21374e26581809093170c4244dbf8ad236d63a68daf8b0616a26d5cfa50e41368e2c38f809aaf41ec1194d538f7609ca5dcc6d1056a2ee2654c4c109cd329619c825899433e843244c9f822e3d8264acfa10e21323e3e3886c977321bc3914b19870a0eb2585c38505192bd62b48eac95971b4438f4ac78e9a216254cc2b507dd2a3e2c085a8892b125422d4a8d86ae15640508a8981e605f242cc5650b511f2e3e5885e90a3013474b48498ba2195a40dc04b0385205e1c081910e3e049c366830c902b17d40e248118ad23eca405c569031120161c183aa879b135401c8faf079920062fa87f78082071a3fac42921310606022812302e206042a7432b80e23dda072c0e50581031e1bc82770f760caa017c4d92149002e01780c700160a1e03982868fe70fbc3d9823680173b9400581f31b451fc602381c68fbf0fbc42a870e8f6317fc0e2477d87460d2a017c00b1b4600bc3d845b98be616e236cc6010fbd1abe2c68f748b6f1abc16043ed808a1b62115c04b0bfe0b740e4412980920f82062c601009e0f9a017c02f1e0a002c1028da2805f37dc06382810c4a3ffc03b807b001e002c6d187f11e820ed4730800b1b46015411581ff1d761df46e9802f012601fc3b58769203a427481c83ed018a16dc094422b8016368c2028409045618e23f7c27f05551f7e02783e48f433ea41e541998be610ac0cc479f809a3dfa0ccc049033112563f585308923124424a479b8bda0f2a3b8c42b0c71112e15b830c845717cc79240c79eb6002c6d1822b0ee23d643ef80c71ba6011c3cd40c78016368c06382051e09031e3b88f59005a003c0058da30f3e3b940f48ebb009e012c7928e290f3e3b940638f410c22002c6d180590f41031e0058da300b201fc3b587691f7a42740638df7091a3d4422a844a818f002c6d18059012609bc063479f8016368c2398ff71bee098c02a80931d4a01fa115cf5b0016368c3cf8dd304561fc43efc7df1d7610140058da303e61cb477247df801607fc6d147718016082c6d1422b8016368c01787df1e8208ac6fb805500fe1dac3b48771213a1fbc3f8c20b1eb11fbe0058da3012601543f78ebb03d23b9403d90f11fed1fbe30e800b1b4600bc2fa81c70442029422487e11e4a11547a887e5884a18e23f0c42107c508ae0058da30fc208ac7ac47e180ea) (ReplayFast.packedGroup 6 0x187c30e861b07a62f8c145804b04d22f5c6038bef17d6150c29d85490a1613a426a84f9169933ce2f780c30c713396102805899c3135436b4cdd8a9a150c2514c5d98ba33744fb8297148d337614a829d140531764f88a170546282a344c9150bde197432c85c90d112f161998341102a43ac02582e291a7245431f88d3178a306e2f78658978b18ec59ac05911db08145fb41cb8096072a469c9150c760d14199825711da17ec469817702ea3fac0b9848b086e20ea56dc09321ad24764588517115523b630c89150c7e0ccc1a282570bf61a2432b48d382ee05d47f584050916234c4078bf691a710144698409101e347a469c405101e342a465c54d0a86126212ac09304a9231e0fe8bde8237013408d463b840e016208ec17502e2012c08e405980b233a431d820b17cd18ee02c8ce90c7606bc465463b80b233a460d863b06660cec1d388c68c7701646748915219e105c31d891c918f05d40bb88ed118e00ac02088cb8402325a463c17102e6231c465819d11a523b60ba81710a7615240bb808300560eec2e28cdd0402325c0e48adb18ba13a40bd84d511d92b6e1de8ce1077633742a1815f0456044463f90c919f213ec269898692f3325c0f58cba923b101420b841b19ba33943bbc5f908d118ee0218cdc88d311a41f14059922a15340ba853b02ee016431d802b07761ddc23c85d30f5f17bc32b4777983605dc0ba80590c7600ac1e989150bde18e41de8ce108622f9c02d83bb19ba101c01b891c8c7706c465d81af03ce325a1e9c17502ee42c202cc915005a0f4c66e87af17ce106431d89790c3e187430d8cbb19c233f402c8777060925e65f38cdd083217bc31c842519c2016c48ec07f08321dac3b48fbd203a42bc1828cf90de633f2344c4b50c7118ee1e98cdd0f5e2f9c20c802d002a005c48a85ef1836339480d8455123a207466e83b30bde14ec1a0854919e61a2437b86f519f2139c35b8cfd0bd2134c81486a90bb618344bc87cf0c761d4a344cce50a8614ec68085a50b361a245e24ab58bde18e248ec54d0a86186430e84988f5f0f4c48a8cdd007e317460d853b0a92135427487af19ca406c22a8a568f5f17bc2a18549086218e430e861b19c233f4285840709f22ed21e9c91518360d14199804f04ae24740218be70bde10141e9842119c21ebc55a8cf2923b010c5f3891d08d2197248ecce5083a433a48ac915123a2b6c66e804317ce013c8834adb923a306c67789150a9a14ec2a483c308b211fc56d822f192e012c62e84e909aa295a56dc53b0a9a0f0c23f891d183633bc22c891506660d1412e8adb009631741e18b3495b714ec2a683c308fe247460d8cef08b22454199834504ba2b6c5f3910783fe325a56dc17115b600fc0bd8c5ca1ff11544fd50cf82e620ea48ec91d122a08145fd804103f232ba052c0930149341e0b88d06966b14ec2a484e909aa2cd2595c64d16552476102891c905f20bc7f183ca923b245448e83c321fd24768678bd1045a0ccc1a2825d0a9a14ec23f891d17d5433e48a90cf21ff07e487d50cf868a245402090cf0a761534021847f066609740fc891d182543ee87d804f00862f7a87dcbeb0082326a683c17b15b5247622c89fa922b0ccc1a2825d21d6341c199834504ba05d419d8177123a245414581b10056433c4434915a19e245204ec1b10139245648a90cd0a9a05d42a1817721f606c401583bd0945433e87f90cf185d43fe113822d195d43ee87d826b04ce334a87dc54d0a8614ec2a48c3d04d2314a866c17702e6037248ecd0706660d1412e854d02ea0cec29d817702e633bc60d8cf3192e2474117847f077600ac0d8828b1976245413780dd1881341e199834504ba15340ba853b02ee341c6778c1b219a325c48e847d08fe0eec01581b11976173c2e381eb0ee233a248ecc97045e05d40bb891d08ae11646728cdd077600ac0d885c719760f8c21690d383d22f9a866c333068a09748754d0786660d1412e90cd1a0e0cec869828921a605d40bb90fb045a245414d892b124e00aa875c17502ee43aa683d0cd06660d1412e90d30a9a14ec247847d1a0e43ee60b81e503e2304c1e48c2a9a0f05d40bb822d123a341c22b8feb198e079402b50eb838e06bc2e2802a923b05d40bb891d123e00aa683cd0708ae114c60f4d07984e116468350e3a1c607940fd8be2a1c732440f78bdea1ab43540fe81f11921435665581e519954336199834504ba434c0ba8177199e433401581af21a94336199834504ba434c66790cd21ab079465750d38a9a05d429d8177036200ac1dd85c508fe434c61790d5038e32ba86ac3bb1a1e17143128227123e115469981fd1a7e07ec31c843117f5434e29d854d077611fc86a90d2a1b707f461550d58a7615341dd847f0452247c326892aa1a717141dd90d3045a247c22c81c71935434e0e38c12922b05d40bb8915122600aa867c229182543362e281c68daf13e436b90aaa1930f041de850ca17317e42fb84e6a14f06cc0d88288813715b404d80950a9e0cd40c450a58346268a0e5c2dd0395427e1c6858d02a2118a84dc38d027e064a84cc58d02820652190c58d0282118a11dc5450a7e143a11ac23b064208d284ac9c9033e27827ddc43f08fd20ee41d89b09c6b1d0c71a4e33852e1994781483b9076278c7dd8e3314794246372838f0b1e)))) (q (q (q (ReplayFast.packedGroup 6 0x333a3aec477208d02f60378bfb0a4e333c20a8c2f094a02f412481ef19dd149e252854d0a86405429340bd808e15340b8853b02ee02f409784768a4f10546178047035e12942a681750a8605dc01583bd093610546178177008e12942a68175035e00ac1de8543050e126220ac4a5013e105462785270eba333a293c52703e62fea3aec073122a09fc03988530eb92a2e0f48bfa91db07a46674527882a313c252854d0a76027c23e854300d223b448a828304fe333c24c83bd169a343c22a88d3195e07ac69f84130a4e2d34687853b0a9200fc6358a8b09d243f2545c42912df07ac69f48d382ea05dc4694415882a12942a6853b013e11f456d8bfb0a86030424d8b4d1a1e115420284291a7e2a2c7534415894a153429d809f08fa2b6c5fd85430182126c5a68d0f08aa01bc1de849f166a333c0ba8333068215240bb8415005600fc0208c6b195e07ac69f880f0be2353c17384ef05a613645b444158b8e25bc40784151a7d2d360378043182e108c2e383e2966b2b6c5fd80c1094a153404f854300da2454870849e95b70304252854d013e150c56d8b352022016259acadb018212942a68543093e0304252854d0a860a04420849a95b707cc6674ab9999e07dc69f48ed82ee05cc03480dc8ebb15342a188410931069e0b881730eba05c40b981a69197158c1b08712908301ec7fd475d8eba26fc0d089d28ebb068c0ce89ea896701642598bd500e62f8c0f68be681f3210407c44b380b212cc5f7807917b62f9c03d8be304ce0cec0608345051205cc0c789da89672f9c02c84b300ee07b45f144b387d2150c2a4817317b614340c784fb13d111a631f833b068217bc3d686df06190e76371850a83fb05c40b9887b1102067444e41a7a12a29120aac1a7082e05520d3cd03081e342a0aac4071a3d032e2e285c7005502462fc8043085a11a202cc1a700b20e7404884b3007e0104065805903fa304c62b817b02a912ce0d3805902ea05dc259802a8c7713ec4c344b382e622040b8887b0b8a067444e83d306660cec7b28e61039242cc86a40cb8196069c02c839d835e06c486a4155812201641a28175066605c40bb89d510f60a8401589c10082095a065c155012205d40b8817702e6032c01580890972095643d8881033e22e2065c091034e30ac02c83450666010401f82571956319c11381710195069e0aa8091122a15341a28543067617bc21886390c32187c30e828b219a128a0aac91504aa0e740aa863b0d1234ba0aac09104aa06c460b81550eba069c20684151a05069e3ae815504aa0e743128fff04c6232c33180910362305c0e681a71a0612cc304869980c22b6a0d3c17702ea09540d881a70056232c2a6853b0122305c23c88ec834f01640aa8699122a095404881b1182e0e7434488cb034e2ae23aec05902aa245412a80910362305c1ce8689050e232c0ba8177077a00ac020803f15723a9c3e9877303fa30ec3ae8c56957301045a64155922a09542a6853b012206c460b8479073a1a24143805911960d140ba833302ee342c22a8155077a00ac020803f04ae32ac63382271a0d1a26143854d0a861a22465c255073a24542a68543050e232c61586898d12126a465c05904aa0e741438091036215340ba854302ee232c020802b077a126a465c1fd18250e7655c809104aa06c402c817502ee0e7469788cb077a00ac02081fd00ad0e760488255036215340ba854302ee0e740208b34873b0164048825515720e742a6853b0362305c23c83450666095c5f990ff169b342c0fe8c9a966b00ac46cc3bd09310e76110868d169a06c460b8b35073a1054615822719550e760d88c17166a05d40bb839d18460ef4015802d17e6089c22a8cab1d5223625f9d0db18252ae62a6809104aa150c30f90b3157212625a6cc27044e015a59acb4d183d2ae619d83410fea10a4046868b828e1a2a3f2c03f02c909561a2833b02ee05cc55c82550516037212acab917fe0ccc1a28b3504ae095402c87e51846280c5f986991a3d308e2a685430a761524611822720652ae61a28333166a095c48a8ab90b8e175432c4ab981222ae460bc17502ee0eec021802a957301641a28333166a095c48a854d0a8614ec23c90d51572127a5ffc3e9166a016446590d517e7245431f8333068a2cd412b8c1a969b089c64d4b3584aa05dc0ba8feb0a9a14ec23c809100b22cd40f68c16966b05dc0ba81af008200ac7f588ed03da32fa476c455114d234e0d7804100551f961a2833b02ee05cc06e84970515095612a8cc68d1b0104875439d87d2232a048c91500b218ec048839d11da17bc2a681750a7605dc672868d17be3fac23c881d11951a361ce80910a9a150c24c8333068a06dc12b8059122a18ec47685ef1f4d12ce6898c45050e32fa1cec0590c7623b41ce8091122a12cc344c5ef0c7e18ac2a6853b0b7211e432b44b380b208142a680910a761a2423c805917a22fcc5ff8beb0d1a12ca345c6eb06191a261ce862b0b710e766728be304ab07b402c40918c762cd44698059122a0d1419985ef0d12095c6728bd1169a1f945f78bff0c1e05dc0ba8feb17d600dc1a28333067618e4202825517aa433414590b305d6024460386070dea1bac5ed8c0b075213ec345839d1751024631c840509f20244601822b07d62f5a5a6cbff02ee05d47f583450676) (ReplayFast.packedGroup 6 0x149631d83eb809600e20fec0bd03fa18ec128c04f007107f605e8bd717d607f4128863b0072003c3798be302ea0cec1a081730616301c0ae82f30c2a13cc1f54251817a0ccc1a0863b05c6092c40a41fd817a1014203846717dd047608e802e82ab094423680ba823b02f40fe811d02aa2fda0fec0bd03fa06dc2fd80390496012c023800f005a013c0e2885305861fbc34690fb17ae2f445fb87cd09aa1492346c0bd03fa1a343b58055041630ac6858419012601fc3bc87691a3e4274878884083fb07f45fb81f517c51dae1058d428d1b082c625463b8c762f7c0f38be28c7707fc0f98c90823b082c08e41fd841607cc66541558402082c5ef411d97ee07fc65540bd817a07f408e8173107613dc0d8806d182e05541de90e50c7623b401f808d0b73051c0b244f78c3e2ad20fec173023a20ec05e85b912de25e423381fd1986102c2038cc7012232fa0fec543017a16e44b78979023a119c0b9883b0a9a14ec2a481e72066102c20380570122326a08ec0bd0b7205d42a1853b02ee07f44b789790862169c27b81e700ae167408e44f78a76150c2d38cc70b3a05d40bb811d916a04740408083117200aa0fec5430a7607f41de842711da169c041811c83fb02f4870806d09ee337205ec0bd06820cec3b5806d061201a419983a7151607f40b9818f13c20c644ef41fd987a07b462041a78bf6094c0e340bd80b200f4346833b06660e9c0ba817703fa00ac0d881a7017907f619d8333074e07f23b8c771033a0684477477191ca067c4b3476b82ea05dc0358059007a1a3448080bd0362305c01583bd0ed61dc4219490180d6016401e833b06660e9c0d3c1a70111237648088dd0346242a0d3c5430a7610c42d381a6951731ec0f681e718fe16e463b49799956079c665496f840207d46484915886602223b8c46d208d1dae0b980891076010c0aa468d84a61a3231dd0e10a9a150c7fd881f04fe109c24f45b9808200e2233c5ef21810b9e80c89a2823b05cc0b89040819705d40bb80ca817b43544bc8ce880cb172432c403984962a32017c0bd1a660b9c0178caf00722fec21882011a7d00e601781ff195d00be2338d0f05ce101405e8d330072003c01680470082012c48a8bfb18d600bc69184251a7e1f343ec876d03ee01fc66780551ff609fc627402f807201045fd805b005a0b9c202807f00720b9c02083e908ce10dc687804b18d613545fd805b005a10143b58fbd005e04746a7403980ca08ac1738405007234fc05e8d33084a348c2188bfb00b6019463584671a1e135408ec6f30dae002a032c0391a7e0b9c05e8d33084a348c2188bfb080a119c6878d4f215e1f3c80e83051aaa1f547ed84d303e6148c66784fb0ee100e60d784671a1e0b9c05e8d3302ea150c29d854902ee16e45fd84271a4625bc6a784e709a600e408e808102be00ac64390c90c7500e605e8d3305ce16e45fd896f08ce343c2138d230c12178c0d7840502ea0ccc1a0817718d600e403287cf203a0324643806b0056171417181c892df0b9c05e8d330b722fec2138d2308ce343c2f18405045631ac1e681f509f213ec6678d550ee3181c64345b98c5e16e469183bd11da2ae22dcc46700fa18bc17383e9086d149e03984f784fe4332233c0bd1a660b9c2168bfb0856082c69f42e785ce433c2338c4f00ea01a427b4467a19e0b9c2338c8700d601e427b4467824e149c667833b068205cc0c7830908cd149e86782e700f601b427bc7711a4513be40784a285cf0b9c69f84ef1a1e105c86744ef85ce34fc0bb81751fd632bc1dd84ef005606c40f58cce89df05dc0ba8feb195e0b9c69f804304062fea26cc9f30142288220ac345066605c40bb80b70176011c12c42e7882a0b9c4198bfa85cf10541738ccf03de07a46778caf008e092487542e7817a34cc20a81991a1e0ccc29d83410a92187c27b83bd11da011c0228639195e31ac2f88d4f05ce13bc16984d9144513de05e8d33082a066468781730a4e348a20ac4f71a4602f4699848d077a10545fd861d02e616e468784191075105648a834506660cec469841504be12f47cb82b089ef05cc41d84f70ee310445fd44f789ee101c687475d8a9a150c23990a90945149e204883a882b15341a2817506660cec29d817708fe3fac2f9877104be186430f83d3851e0aaa05ec54d0a8612941e9849b0eba149c20a8c2f009202f4211817702ea0eec037802b0b8e12941e985430a9a127c407841b1a7d1d7629380bd0846433a05ec75d017a2fea3aec3d30eb923b60ba8177036201ec015475d8a861534252849a817b0f4c05e8caf094a15342a181fb03d233bc667807b0eb9149e252853b0a9a11dc1e980bd195e105461783450666150c293904704b2003c01e8bfb03d2333c3aec853093d0f4e05e8caf082a30bc252854d0a7605dc0b9875d19de23b403a83d301ba11dc13f9047199e00f454548ed8eba33bc05e8caf094a25bc0348bfb00e623b24b7c54d0a8605dc0b980dd050612621e9c415185e01243ae8cef017a32bc0bb817300ea03741e9827f199e16e44b7475d817a105461784a5068a0ccc14882590a4f15340b8853b02ee02ec05a804908ed02f620a8c2f094a15340ba853b02ee011c05e8feb0eb902f605e84a50a9a150c24d8415185e011c0b881770a4e33bc12480b48a4f01a45fd852703de)) (q (ReplayFast.packedGroup 6 0x10fc2515015997a07cc5f4501187ea401e2c48498810f00f40434ffb9a96080465c4fef90ce259a7dcc0690112004406e46678996153a019c4d7006518562c786e10c2a199a7d3c2d706953e2e6bc81ff1ce9342e2c884631a163dd27b4c2b70dca0c2a7aec06b02b13aa61c483aa9d071ccc1d54e4180260562144c28d0512189471ec06d2165383e36686630e39382e37287789bcf15ec47741178ada045a476c4c111d93576741850c9aab37a41838fed00ee14426a7c743132d350e0ac82b901c60b7a69fc3550e2134ce37687309a5f0cdc15c8d2799963dd2691c14102c9347e36482e49a271b2408882e49a1f18843774bfb86d22fec16f4d0b826e332a670c39519c11b4e21f847f0da61b6210fc21f0c85341e1fa84349a071ae46554d018672097a1fec06900e2058a07dc14507fa144207bc3c508bd001607d800501ed33f60a08ab899f30c3c42090d884371c2410d834a83830da40e086c705c103e607c8272847f04f411f4cef836e1ae41724ce980d20222672c64f042208ca670cccb220533760e086c705c9333e3728c229997035c8374ca782d6329c0b24cc78982420a661cf6b0e2532fe06c90b6997705d415c8f8a995f09c419482fa81ab18dc36386fe819f03540674cab837e04341724c9f836e0b7a64dc1bf2091325e82f800f20b532462c98f80990f3ee432a4c7f8206044c0154c7b827e2ae2613c56b184d31de04f8ffc98df189403b8ffe868b0cfc198834503c531ae19f833105c1033e067802a98cf171c2e2833f0662087417182e10096315e07f802a8d6f0aec35b499985c20b8c02581c6932f265c4cc85da8d4f1b8c3534643888a190a629c2b90055302e2b583d11816139a627c1110939312e081802a98833d84620818883c73e640f1834a988b011c1e44c41808a02e261ec1891ec2011482d4c3b86963e6410d85da91b30efc46c4c2f80420562615c06d1fd9309e1e884769847164c1ca8730822f045c0c54c1f8cea176a545c56d1515305e25a8fdc8da712d43694c138f6e3ff23bdc0470ef52cd61b58b349817151423b4c078c9a3da2601c11109d92ffe09781c7008210ea24ec3d109d90fe61fc849c83b3176c5f981d906152fee19f825e97ef096c12f8217055d2fce36f86e90bb52fbe1b58f6097d7162424f4be787ea14425f1c37f1eb92f7e21890f48f4f10643d3409b82e2026a5edc417218d1986008866092f31b244bc48ef86fe38f2476c56d11dd0bfe30282fe884323b42104bd78992401a5eac4c11fa52f461b58de692df15fc4b7496786f6259a296c5830a591b862c786e08d1b159c346452780de149a3cdc03b0f352f162ad8e40969b10648574b358ada327a56dc3871bc51fb60b887ec95970d9c0c34ab98b222402051c5fd014523b61de88ec825f013c0974aa5885e41e240fc07b103d2a7e1c38320951b161c2d44a8b9ec2062404a810492f30adc830496f87021c7a4b3c57b1595242e2c2838f0d0924061c880db033523be08b88e58d9213aa463c36d1c151fbe1c682b7027e1f86372830c8a5b159c17bc4b70b4903e67b387210e3a14b417b83ee812720ec1ca875c8067024c01980f88ef3164c1ca86848eef14cc29e876b8d92383a3b4c13f071a0c223aecf7510751b8633986e10da91a3621f84b708f91a2637186fc8c771b8c36a46158cda176a2a6c3952125150e19185308a4f109c41940a3809a028a17fc5df05fd10862f984210fc201ec1f288190a4b15ac21f827c896712d483f446980e205720fec15d02c9077600f903c823b10ac3bb4073935603cc4d14039805e00e408e8073017a12cc5f38bf7034e231a08ec073041608146744073817a15342a185ef023a069c02c84b303ba186c0fe807b00e611a431f8ab50cae12d424d4469823a069c02c80bd096607f4039807b19b907760ee80bd023a069c259805900ee07f20eec1dd023a069c05e84b30c3e07f20eec5ef023a069c02c800f0392007c05e84b3035e0d1419d83410a920c340fe807303ba0a3431f85db0d861ada0fec1f3040a32ea0d3c047034d047605e811d17ce07e45ef411d83fe081464b4065a1c632ec8698c96807300bc08e81fd007202f431d40398bde092c032824b007209440238ab50cba12d480d41fd8a9a150c29384f708d207f4212868883fb11a430a81fd0de6149401c824b001e2f12344c61508d207f4344852488d3187c4298281003e01dc23481dc8d1313dc20285270a9a150c29d85490072012c128800f2152314c6938d5d18de344c02a8ce08c2b150c33184f70a4e153430a8425884a127a30ac5270a9a150c33184a28a4b07fc65941fd83fa13dc05e85270a9214945ed80770c0e422c854875d0a9a150c7f7849e8a4b07f430f85270a9a150c29282eb0d1114960fe861f017a149c2a685430a4a1854344d0e503ba0a042514615817a0fac5ef812702ea0ccc0b8833b06820c3437986f50dca300c1708c0b059e1854091804d17d6134c5b8873516dd18560fe84f70a9a150c29d854909ce108421590630d121262292c12706660cec29d83410a922f5c0b38525061a1bcc60184eb05c6135c1688a9e8a4b049c2a1854921ca2fbc28684fb154d07f605e833b0a760d042a48be303fa2f6c2928bd70c760c240b381e705e200e412890fb09d213545524525817a14920fec0bd03fa) (ReplayFast.packedGroup 6 0x5c4330497986d625e2338c0d3221d087e338821e902f15fc40b4e3586aa38d25dcc37b17710be603882f8a34f0dec59e4b4186ee0dcc1b88b40a34b17142e9865ea3470d7c38851a18342233a86cc14721b10fc607f83f0a33f17f41f3519d8aee15e44f7519b8a82152c24f51998b1214328b8c53d22e101e603c8402a32f006400780b48c5718ac2ed519580920f8a8c2d1851361461e8c389b0a327181c2855191866e0cb417050cba196128a010c021002602e28c5c1af2315326e1b4825919360972819d095095e45ca80dd0332035463e2a0854b093140fe1b1903e822f0dac08b518d914e129c4505033840a40ca6b7cc7f1ec1199e3338d6ea31706cc12c51898bf6197a8c3c51d1369461628d89b6a307191401c43f189920fc28c0c1df07be1d5c2fe82e49c5317cc1f24aaf86f638a417d4aad955a145c557517f940a286414a8a489ae726940cf89a28ccf081c10281ed1ae50ae615c83430576199a8bec56f08ed415e82b850aa2f7194c10882368fef17ec3fb43f185720fc216ec12f09d20b742734c57947a068c4e54c3b86d230ea20ac03f18ae022a02cc41500b142960378041011135960208ce8899f1c1415b84ce9ac3359410581f51ac135966b281e703fe35826b2ce6d03e63592762c10d01fe332a6bdd0a5135d35be6bd8ec5041635ba6bdc1f303ea35ea8bcc0ff021a32fa8bbc1410a19425684a81a3034226fa8baca0f052a27ea629cf9918a60d2a8b9c9a5034226ba8b8c545094530be00c8c2ea257006c00781228d831b0489550fd893e153c26190fc8f6b3a4c3da88ee9dcb0cb434245c98b92163c5138ee522e1172651385c922e30c5c51b4ebf8e6a23ba2e4cebf0b9145661ad916c9fbb3f340b546fb83720a8474245c994e2289c4e9917313d60c5c51b808f0afe0e041489171054e17222e8c651014208d22e4ca27140206e453787350c9e3e3c42a885d1ece1edc38f82350d9a027c05086fb14b63af421f91590cb217442e48701156a12d437e8fdd0d9545ce5138591062e28dc7c089b8a2e34284155516f91de45b67d08c06a2d73e8438951698bee41468288656a2cf0ad489051658286075c18746fb8f62205437d5163a102206c0c151598bde17dc37d4bd58ada2f5287dc56d03113aa61b38ea88d6743ec35985da88d345642344153a2b2054a8b0c03d02d5457e2b684e8a2bb02b40838182a25b0d9c8574f5da25a3d728adc04101094566010801b01b91ace0ee802501b90b0635982c0a2af44ec04751558422031a544c3591511454e7e482ac951315745444e2d81e638b28a8c5f70d95451e2b78107228d3de67bc8274a29f1b246ef40f1842203c28a6c14500d205a28a5cfc9055545261c385b0826b0dec09a50a186ca20123efc58d214108961ab8225059e0b143ef5147815e06128a2c3550e25131e36e84c70a1504f6665813d00551ac631386b0a24308441ab87588e2b0d6c38a4beb8b1244845f54d278b2205c47cc856f0fda10fc7ca8d26a28717ec32b50fb8046007406e427186520acc87d827095330de454c514182860c2235ac6b509920b0226ec53309b93d661bd8f5905f5429e1c880db214d43fe0108013016d04d62bd90fe826304d40038130a1d743ac3245133a266192289fc35b180d44f61c383a6a03300f405b4c4b887e0a0480c8c4b093d44ee05f8283108d34ce1c78d32a15b18742ed43ed808a42b41f65139871e1b943a486848ebf0a0c15640f186f219942bd8bb881df03bc078875ea26f095c2fd8278a26b17d40e440cd84f60332899c6cd226509e602081c884eb09e4193827499f31bac0a38cf8a2671ae437e51318d8a1c0a897c13705812e0630d86ee8447013c1114b5f96be2d5418d8b8096bf0c5c18c8b5ea25b004c00d8084a2571b142ed5129884e1432893c3c10776139a892c047008a0b7a891c3510465307e3378c1e9c83447472080b8a243128c1fa84bca23f1904251404b85c6012c170511d8032003c05c511b804a005c05a5119807a43d288bc36b0fe14456884804105bd1fc608487f11ed91f2e22f87cb0a5142c6858828ea22730143858bfca22317d42f882e49abb16246ae510f843a3dda885c44504f91c3e83d870ea2130b7c87881c6a20f41ec11c51038bf6196287fc6d10e45076615b86c70d86076285ac709216943f633886770bb53fa6260856b07a2139a7c9c56b1fd1349e2c88f931a4d43ee0e68308989712d440f4bef966a0dac0b8856f095e1fb43308c4b17dd1fc687887f105bd3b961c78ee4a1e30b7c2ff82e2a1d71ae43814d2f8b2234ba871c36b02260b940238182846f0d7c11b90dba0f61c5286bc2e1069606dc10782329f4b3e9442a40f986fe1ee407c415380e2054a705c7491c1543561bc83eea1a71d247ad50cf870e3dd2866c5911f0120f6060883ca19308047624d619ac208046b950c78a8e14e427447a188b21e8285bd05f001e4122858d0e5094504f609e8fe49cf320b44124ca5828639e21d4cca5075142be1c383aaa153189433d4425884a128a84ec53f2127029c7f050798d923f9a35bc4c70dba1b0c35b506f821a02226c0c2b7061135f66bf8d810e1635f2831c59120c3118c0388f74a08f0da408980ad030540f642a8f6712cd1c36815870ca067406c1038bf8a05314cc29b84a2a0372fa41058ceaa033))) (q (q (ReplayFast.packedGroup 6 0x1fc3498ca9011a2ccc28e83ed14dd2cce349879b0dea1bcc31b85f50be600b403f8ca916662eec1e28a5c9777023474881e7237a3b42599c6f50de617d40168693236a1af4514479b8dea186c37985c30b8218dc2fa85ef0be600b403f8693236a2d9c3cd8a6f0a2e2eec3758317171d1e6e654808d16660fb61f6879b1cd532a65cc84d31ae2362c6d48de9195235e26f4c1ff1d8536a65ca81e71aee181c0b48aba9953145c39b8ca89b1714746bcc52d14dd35c65cc84d316660f1420384191586364c2508168973335c43858d8b03fe3a42599cbb30ca6474c599469380fe00b42f985f50c6e1bcc37a8693173135c67108d8c973329945cc8a5299532efc3718bba973326ec8d88a6f02d212843038b990fb22e5426084e70ad612f425381e71ae12e6620c841103fe3a1a3ecc7d903ce2e566b6870b1ad51f663ec870b1f16363440f84071b291f666c58d77080e207c6c947c186ce43ea3b6cb390ca62f0a349c02d14ca18dc046807f005a17cc2f786f30eda0d948cb8a5d0ca6280a0d6d0af011e0d94155407f805a06b41b2807f0eda1a4c532479b854e0d942968f9720ca0e248d985370ad242da3b6c637011a17cc2e186f30c361bd4276810f02be16bc3b68de5098214cc273469380fe1bcc31b85f50bde17cc3498eb91c4e3c8a3b6c3ab100a0e2437746938dea1bcc2fa91b50d7a1a4a03fc6f50bea17bc04781ad054e0d9403f88051bd106b60d686f30bea1bd48da459b9e9e134c78b44a794a6129c52e431da3763d7a0d6c6f50de618dc2fa85ef005a023c349831d011e0aac1c28e9d035a02342cd8753a256437a2cdc1650c0e0ea435e8a6487533b8c75c41ad835a26ea18ec5f30de61bd48d885f30de613b415583850bde17d431b85c70b8a1bd418e8a6f075215ac7dd84e7008a14f426284c1197e312c03f43a9897a280c0dc859b1d790c762f986f309da17bc2fa86370dea02340af803f232e43d41d584bd1dce0cbc1848317063a0ea45cc4693805a28a22cdc59b00ad0ea62cf8ebc863b3b8c0f382cf1dba166c5ba41ad82d2181c03fc07f1ace079c6ba407f83fe07cc737402d8be617bc2fa86370de61bd401691c52386023437a808f0dea1bcc2fa86370bde17cc01691c5238646d430d8b950b864704773874100fe0a9c1f685c880ff14b48e6402d972a17cc2f785f50c6e170c379861b0dea3dbc65483a9054e14b401687410e6a1c2c33f869314a2285453886e5146e37a40e78ed11dbe3ba4203848b1db100b637a85f50bde186c37985dd0b8618dc2f98b951ede193c65483a9054e11241cc91d1005a35e403f87a50f3607fc6f487d51b520bac3e082cf063901fe6b68ec3169a00c40f987d91cea1db47ff805300fd00b65ca86f50c361bcc2ee85c30c6e17d42f785f31ede193c65483a923a20ecc15383650c8e11248da91c10f4a39d476184d3035a0f1c1e78ea3005a16ba0d6c1ad07321f3c3ea87c11dda1aec18b91d90ea53bb650381cf06391e9601d81e723ae3bb43d284d31fc60f3a8ecc1d3100a28228ebc1bd03ce0b3c7764edb9d46079c76d51d599d2128a8e9c365239147462f985f50dea3a540f381ff1da647046c651c9a15e20ea654c64f07da27e43278a010a36147465451978ad613b4565810f1f76465c0444ca993fa32a44ff51858ad6139a7b7c64f1ede269a7d8c03b09a60b3c7d84da78e1619fc6b58da703ce0a046bb4f6f87523dbc2968a51230e32a48c24f6f854e02342968d790e8226e26bccd79083238860ff8e94972b17cc2f785f50c6e17042ee86f30c361bd45ca8e210c9a26ca6bccd8d1ada101c0f38d95108235e2710c64f0c9a388425e8a5b0e82471c7aac0571e363d547b7803b09a63ec67d883cea38f12b45254f6f80ae0b3c7aa4e21a36246d47358daf0a6a14cc29b85390ad238848328e6b055642dc1b2816b02d23e5c07183390302097a710c2a713f52e562f985ef0bea18dc2e086f30c361bd431791c52386471c25284bd0b0639ac14885a90a6e15442b490b7070a3e5c1a68b950e6a3dbc3524b958b061bd442c86f30bea18dc2f785f3238a470c8da8b952392389c7918ecf09ae43d401f8e209c4f134c26a8ee31c4e473e01f90f49dc7079c7714ecf83ce3b3a85bce6b0b060aac1b28f9706720e241c3825f0cf642dc29384a2972b160c42c8e6b1d1a3ae426991c905560d947cb880507122e5418b8b70a3933f1453351c78dea1bcc2fa86370bde17cc8e391b520ca472437a85f50bde1bcc31b85f3238a46f48e151cda392472e0368ffea3934724773cebd03ce3b9a8e4c7410b91471e8e2808d238547160ff8ebd1d1a3ae43a08419006216ea8e1cda51b4236246b387410076079c6ba85bb080e3644876881e8b77134c2dd51c18c3601b485986eb0fea17cc2f7863708e6438488c90291f7546f630387e58fca43d21f6c5671cd60aac8d891b5151e16a41c291bd0a7e3a7423f919707da46fe419816a87530d941d451b3870646ca8dece89100a1bba8ddc4d31e4d46e637791b79b4620ea8dad1911eb546c62b291b0a3672a3c37751b189ce14f42d44ca98ad632a2751cea3080e3a528d7c5651ee546b6008800f01063f728d5c4b92011377e15b8ddea35316447c089c690df084443788eea21f0e040c841c58386071400785bf21653f4e2b68fd28cc3) (ReplayFast.packedGroup 6 0x2a8c029841f081e2fc2277c05315461e92189cd7b1371075656881de826333040f88cde80a72ba40348541003e2a8c384854b0e0e06bc02981311a4217d457585da82632ba4551806d03ea3312029c40f15d201a4035806d00a62a8c2778c4d199a321418982630c2e0bc40ea87ab211a063c0984313990a333419e85410e121c141a1854715de19ec31083131a92145427f82f314692bbe2a0854b094513be5748069154610142a585410bea13ba575c61909452ba6020840501112aee20d840b1a412a8e2028aa3214a2aea56ccaa1035e18043158ccd03de33aa568c54b0a7209440de847c9547107c5508aa31a1a06bc3008acd8c562b260f98ccc958318f433e8654957b1f6466f4abb835e2a8c5f686010c562f9455081f517f12ade5f281f117d12a8e20b8aa29553444c6064aa39542101420c90a517f12a860d785f514f92a6e0188ac08c571c2438383bd0c552a4e27c901e94fb1c2438383bd215920be023824920b520360fa8cd08fff11641e547d98e12092c88147a9891630023d2c7a517da104468247a5880e10645f847a3a12a27ac522819d13a51e6e373850a80cf33240338d1c8d2b1c2438381af077618042ed45e58bca134c22983c68d27178c2f08d168cff1cfc73946118c9e194c52e45c186ce060a16bc4d30bd21afa072c2d701c916d6231883a8a4f0e5486945238b0e0e1c2314503887e3eaa098c4fb026110563ad84fb0b6a148c35f883f10050fce035803f09e10fb6016861b0c710f3e7c581f303ce35b21d4c1e71d9106f6124812e824b13ec291409384923112031c7ff0a010176016861b02ad00d622c8037105e2032016c09307da17cc2f785f50c6e1bcc30d86f5005a2ba420c840723861f645ca86eb03f2079c6be80351f16365403d90b2806b1c2c6d38d551aed00b61f685f30bde17d431b85dd0de6186c37a802d024a193c0318f2d1d2a32a40fc81e71dee3b4c239911921c2181c71e8df11b963cac72986eb00ba00d43fa81bd1e261e8c27d860f203a0fca031c3ed024a193c326802d012617cc2fa86370bba1bcc30d86f50826101c7aa83a90dd638f476d87a51cea1284293848d091610546e08deb1c86018c760803705e209bc30883cf0f5207521d4c4070bba1fd45dd8fb11e91049601680930be617bc2fa861b0dea3c9c773840700da42cc7a186eb0fe900b61f6802d0be617bc2fa86f30c361cd43a1812507523a34767860700da42cc72786eb0dca2eac3fa84fb1e190ea6385867f0d2a3a4477a8f2903ce4384768412587da1d0c39a8741012617d4379840707521934385867f0d2a049474f8efd1e8a079c8708ed8824b00b437a87f50dc604942968b9e8753024c20385ef0bea1bcc2818f3f0d260ea2281c093080e0fb43a187350e8200b42f985ef0bea18dc37984d30a063a6c0fc81e7059e3bec76b90f5011a0ac401f8cab09da2d6a281c02d0be61bcc3fa86e30a0604942e08ba68edb00ec0de4693a1da1fd220ace9509a63b0a049c3ed005a17cc2f785f50c6e1bcc30d86f5012628f420a869306322d3a349c637005a0c6c51e44158dea186c37986370bea17bc2f9802d07da024c51e84150636433454d44158c6e20ea049ca3d0d9a1d0c049831915461bac37282b7156e2af40e082e106ee15ec549836b0e3e193c53e831d90ce3dac465409385ca46442e385c50b8603fc838810d1a26024c175883b0642338437740938e86024c20a831d0c9e068c56c8aeb056e070218ec31d03462bca20acb8d176e0adc18e81c10c9e2cc2049c74301261bac5c4831d0c9a14b45c340938b8e171420a85851076332c04944158b8646e21f6c02d0bea18dc379879b07da2e6c18c8abb171e41c457b81a3236e2ef21f6c79b0dea1bcc2fa85f3005a1054550831915522b3428d83ed159246c456843ed8dea1bcc2f785f30bea00b4349879b082a2ba4550831915522b3428d82e51a26057c5c98bc907da1b9415b8bcb03821ce43b68f26959b2f1c6898acc9553147428c8bcd159a2e5c8388da315f6067458d4aa196662a8220ac6f50de617d42f9802d0c6e17bc3cd869315d231ac17285c70b8a1bac5548aa10a3a2eb4558858102be16a42d585350a6e1434037848d0a4e3f8420a4aa9a3220c64554907115de0c840ce8b0c95d32e6474681ff1b111a4e2fa86f30f360b9437a86370bde17cc34984070832134c5748d931b4235ac3ec81e70dd643946bb4ae9a1be01b40378ed903ce3a7a1f6c6f30bea464431b85c30c361bd42b38e89151e0fb46c086ee8d27101c20c85f5005a1e6c55083190d262e4c6898aa88d271bd437986370bea00b43cd8aa105ca1bac37282b705c21a4c57487391796344c5694ae98be617d476d91cf1b292a865d28d1315611e6e37a86f30be600b43cd8b6116ae13b4550810b15d2068c8d88b74970715ac23f4b578f362dbc31b879b16ce00b45b0831916ae1bac28c8b728f3718dc016879b06362e6a3cdc6f50de617cc016879b06362e0a654c2cf1d2a1c2c7464b83862e2e0c3758ba90a3646c45d64bbb8be617bc2fa8e951d463af420c87f517292cce28c8ba88f3700b43cd831b17491e6e28c831b062e2ea43758b828d270cb419784a1103e0c222e0c56509cd0fb630387e502d101fe22c822f164500b63cd86f50c361bcc2e185c10c6e17d42f785f3005a)) (q (ReplayFast.packedGroup 6 0x3243e984150ee633240fb8bf50bd202946244287800e0fa48c784e1000e0fa438486190a961504382867b09360a1c1418cc903da339a270c061000e11dc1f487090a961c1c2a08705035e185c27085f50c32176c277867b09360a1c141860719e207b4668460788a6229a270c61700c213842298455000e11dc1f4854b0a8207746a08c310eb61e02270c61700c2001c23b83e900a607742708d410c1e33ac34b86068c1f07746a085e700a613fc666860f105e1a6c61644e1800e11dc1f4805309c2181e2198bb289c3185c27084ff000e11dc0ee83e90a9615043478cd103ee2ff42f4849a89c3001c23b81dd0c2e01841f480530c0e0a1c2708ea70f9e1f4c80e87d70f0612c43478cd08f03001c1f4854b0a82126c270c00707d20a1c3c080470f1232f410484e117c91e26023800707d207dc0f884e117d11e0660e81f118311d6e023824920b6126a34dd0bb01911a4e6268c4303e230fa348c54b0a82105232fc249024a070c7c480ba83bb1c248a14061800e11dc38480611a1a17d40ee86571a2107760308d0d000e34241f487090a96150438281dd0d021a5c68a8cdf0cab186433d8283093507760ee861787d2001c8c741dd8c2e19140308d0d0bea001c68484770e121c1c0d786190bb607746108457130107760308d0d0bea06bc38387090c32176c00b81c9038e0a1c66081dd000e11dc1a385390ef6337c0f78bed22b63e2464d4617800e183e1f486078a964162030c0071a1211dc02986090c0e311c03087e31052081c66f824b0ea23442125c7090bf6092c32f46078c5e001c1f485e917da07dc6608287231d17a602084e180d22452030c06121791056143849a860b18648c7415b8f5a463a092c24902b5036e08480ba819300dc3ff400781b60fa40298007086e03246868bf900b6049411590c718d21e9c26a81670dae10546a4412581b60324686800717f2014c6a384d3169a1f3c3ea901d1fb60c140928d49190a10563038ac88193182406d83e9000e10dc029854b0a72082c0fa820720362fb45f284250fb203242ff822b0ef6431c5ec847f17a6135422c8bb081932fb460284d30eb62f7430386fe800f036c0298041082a17fc115869b038e0b0c27080c90bc6001c0fa820718b6317c3ec90e1049231b46388c1105fe00dc3d040c980a6036c020841504561a6c16184e10c12261c0fa82071982337c8708d1505fe208480e80c91906181c5498d18800f014c06d8041082a08ac34d82c309c21f343e7901d0faa1e043c48007217913868638d0d18d213542f48d490de213822f4c4f918aa1b5a270c3350a820cf429c8d4b075616a42cf839f1745105606d8053066a14e41a1854709ce13846868d4709a6105464285e905c631a41688a228bd301ac0af915a882b134c2f483e9066a150419e8547024e13ec3ad850d0c2e183c20a8ccd1a8a0c6c87083a71741138632a80530c121a440648c8d008207d41038cd719f6181c3ec90e11aa243dc2708d5a8d23014c3f1882903ea081c66b8cfb0fb243846a882ff1ab5195632a869100a618240fa8aa319811a4632a85470a72139c020833506861a44349806b03ea081c65e808502be0b8c7b08c5b03860b441248ae502f63062349c1f518f91a462698698800313e400086d68cab1a4c34880db0dfd1386349804100a60cd41a182ff0cfa1e4c31e8823105623940af82e30392070c2df82210492138432a8c0f08b2311a472c33d06860c3461c827f18551a4630480530c52181c34880c9040e320487084e119161e4c61c46918c12014c3f188290c66239434889871547134c3ad49879a22081c55e46918c1219f4348875b09a634548708cde91cb181c10388e5190219f48708c8a91cb32043ec8c88916318a456447dd90460bfa34cc1f5198113fe3848705050242a2212cbfd0fb22fa21e6c20b17f9036e06d83cd0bea1c2438381af0c6a176c2a083e90a8e1b3428584f911610f3621280db079a17d402987090e0e06bc31a85db002e44d427f820519bd13fe161807d09fe1bcc34c8607040a405234cc20519f632042f484d3082913fe1028cfe884b024c3ec80db079a17d402987090e0e06bc31a85db03ba005c0e38249117e109430187090e0a35346188853091e19ec6688c5104c6185c34c44258cc6152c2a0842508e613fc301c64d114d13fe0f98cd081b717d41f480530a96150440784ff0c06024c25184bd066a0cf43ee80db10751f767cb82ae8c0717d44078053068e0cf4396828b141a1c1452a866514a513fe1e685f5101e3454018805b00a606bc41d84ff19ea1f648008d4d0c06179c7e4903905561f741248fbd0ffe30ca27fc7090e0e22840f785db0c3e33521e6c4ff0bea0f3427787d9096a2fa439681ed17c90f3627f83cd17f913fe2fa83e90a961504218880f1aca128a1e6cbed0bce0f3427f8c090dea2aa227fcc0517da17d41f480530e121c1c2a085390a8e06bc36684e70a16134c27c8bb5130e18d42ed43cd97da014c1158bd90de6302427c83cc89df1c2432b405389fe13bc34a861b0c3e088c20286d900a62a8c2a0833d0686151c3d581110616142c4728aa708223022553c41117ca13e41798aa691cb2fc423cc1f31989024e2a585390fb2024c23f44778a9614e423c81a708ed1eae29c854711c913fe27f805315462fe42088d2089ff) (q (ReplayFast.packedGroup 6 0xdc2528477000e00c469080611a4a092c1044061800e34140188d21006e129401a80530a96150454d8fbd03ee208c662841505fe34a2018c035000e3414018807d006e129423b80530e121c1c0d785f500c234942f3845307961f4c41680930442032469486190bb610d44b940c98d024312049c007006a17d43848707035e0f2400b83c70bb500d601b84a508ee001c0d780350bea2a8468280c900c23494229918f0e121c1c04940c9800e00d455080c919c600dc25284770d2e077469240c9806a001c5508bf11002088468285f5006e129423b80530e12152c2a08705035e092c3bd8d25184a179c22980c90fa620b409886810caa34a2098c7090e0e431469480938c3226042ed4035806e001c02980351a0a2fc469080611a4a114c3478093184a202475340938126010401b84a508ee14e432f4093800e348467184ef006e12948c78037094a1a42030c037094a11dc0ee4035806e129423b81af006a01840498bfd0bf6092c3158ab6825b07c45f24093812604b4098820719e104c6049812d1a9a01bc429880c825b0ef401b84a508ee1c2438381af0bf6092c31585db0c4633d40f88cd4812700dc2528477035e024c68885fb049618ac098409380a6181401b86870bc604b43194061806a0ef401b84a508ee1c241a38707067a06bc6a08d0d034e17ec1258c2d0c56176c6758455199a188c6a2828b04d2283a01ac3bd006e129423b87090e0e14e42a381af006a01840498d0d1a8a114c31185db0bfe351c27384d3094a150429c85a70349024e0498d150d3243841038cde824b214c13f919a812700dc2298037094a11dc2a085390b4e167452d4061806a00dc0298bf918022fb4347845300c21d443b7882480c32fe43058be500f6214c80d4035806e014c01a8bf917da18140308be901262f4c23c8ea6812700dc33184a508ee20bc8cd4061806a0a4480d4035806e1a041de84a508ee014c19a8539035e010403780610bbe024c0928453006a09ac13784250bfe138461a426b8522198c1a3833d051a21045a5826b0d250496148806f0d02198c1de8347066a0cf429c812504de0a3442081f1198109be04a9049010a00ac07e8f60824b0a443228347066a09746108457045a2cda049c0610c0a00dc340863d094a11dc02984590bfe024c09282ff1042209441887d704de311c4178c2108ae12c2137c66904c609bc4208cc0824b014c01b84a508ee11642ff809300c2181416e8053006e138422985df00821a042528477068620ac7de90c51d4e088461a81c3024a2f4405d44e18bd2179223ccfbd05b9024e34085390a8e337c67d8453012511660308041006e1a041de84a508ee014c3848707035e176c0e384250492337c22983f71765109602081c70442177c01b8053084a308422b82ff1cf22b02212c041038e088430285df006e014c2298ac110560b76411875080c3010401b86810c7a014c68685e708a6018467582dd038e1dec110860f18590b762ff8d47006e34342298681094a11dc29c8547012506962ce8bc080c3343401b84a508ee14e42a380610bfe351c049c4e709a62f0a030c053006e129423b8bb30522198c19e81af0c562ffc6668fa304d22d2a01bc007006e06940308093084a3482049c5f515422fc4218880f09c234a2030c1a5006e001c16e8d21000e11e431a8061035e1c1c38485f50bb6001c682820519c6024c3bd8c2508b2229a23cd001078f187c23c42dd834a2a8468682dd03e63334550884104fe313402a81af0c5617fc6a3803100a640c216ec1a5006e2a8467581ef01b633320d2c1a5006e082c00383c71a52081c0fa82dc878f0a1c3d442dd99c613fc66241a5806e18bc10382dd203600dc03082070cfa181416e820b00c2177c02981a517da01842ef80530a72151c7de80c917a609243bd85ff180a134c27383c685bb018433e85df000e014c29c8547050e341467182ff10463ef406487cd184a318c124822b21020b7469584d3078f0f1c3298b388bd33ef43ee44e18082198c2a5854123a9018600380611a4a1f6467184e1040e3482277c1f1198908261048ce289c31f6467185fb09de13845f881ef198a12d439644e199c601045ef81ed198901860d78aa100c235042fd87d90c5633ac66681ef084b0a1c5fc406180c21f6414383cc80c30d1c19e806109c232f40fb8287084913860f8820917ca0a1e21390a481b70d1c19e80619faa210201bc007035e11dc68e8aa11a6200dc69a85fb049618ac67381f1199100de01b8d09000e34745508d310bc6014c0308d3705fe208c7de80c90c0d01860038d1d1542036c6984037800e34745508d3108ee014c01b8c2900c234d468485e301923ef441182ff1a6e036e103820b03ea339c5fa90e1199101863849188806f001c68e8aa11a6211dc06d4007800e11dc27082871a6217a401b80611852036e02381c721020cd41a190f10416081c5fa8ce701b60492030c00708ee018427082871a620fa42f48d350bc6014c2a5854101923ef441181f519920bfc20a8d368bd3092c05240378442018400384e1050e34c42f180531a6a00dc69b863d0cfa17a461484590c1f321c06445e989c2001c14385e91a6100de2708007050e34c401b8607985217a612480a5840e339a01bc4e1000e34d41108061050e34c42f183e900a6152c2a0803708b2) (ReplayFast.packedGroup 6 0x7c00b83bb03ba46947988f17011222842048d9880030eec1de84330ba6171432d849b080a01f41de83bb086a200402b81dd025a3cc478b86f70dea17b42cd8001001504b62e985c50cb604b2270c8a7118a221c45f888b0aee12c63288be2825b22e40ee8f53006e04b2253c07d11723ecc215449b80fa016c45c447b800e32742698cb687830d1c1e0447986ca44f223bd16b1efd11661df83bb1705114e0d1889c8873174c2e283bf0776116422943c1800e0962064c07d044604b411188c500fa22e421c887507820eec7e980c912390f361e6889c819301f445c85770cc6174c2e6822301921b3438d88671ed619ec7e483cd117e22740278009110d116632c917c88a7174c2e283bb223619642284439844601f445c85d30b9a19ec7e4842a80b7016c45f442b90f6067c440441586ce0e9a111c07d006e22e202dc4ab114d00de43a805b079a00dc0d2889c80b7164c7c0805b0e92227418c889680b7016c111889d034621ec17f891c8447023c89d81ac834b0e2420a40378e2e16540d280370e92088c4404425894e12ac8e344158e923a72111c19f044622721fbc7451a7d0f360d0888087970e5480743c9895e02e47b643c786be193c3328f70873b1b2460142ff82160bfa182c3bd0782096a17fc3bb0782457a16ec3631c7109be1ca832084d7301c326885d0fd6117a12ec2b7071e1f820f7ce811ce207bc6b5425b8b1a45da128c2b704970e0c184422390f63aa446242099ed62f120fbc38f1ed1024e2bb867e80fb024c03e88a081bb159c25b900880fb160c2e985c5077a007c00b83bf004a12e48d5849b00fa16ac2b485670cc61ccc32b80b703ee037414186790446082445342238b8a005c12d847b039108260ee820910aa3d9c4408f7f11890826465852911bd07de2e984b90b5601f42e6904e83e3123c2d541ed8d961c0a0eec1dd1302194c49541dd8c9a193c48f41d58b0214320dec3870d5d069643d819d1101066e2c385690b5104962998f608127024c202801f002e0222049c3bb077a024c0ad84050249056e208841f08323c2a098c407081e361a096c5d30b9a17142eb8117132e1cd44ce41258b8a173431c41178e821cdc4d040938b8a173420283bd022e101c049411787760ef420285cd0b8a360c20786391b0d03261de83c103b5016e2c5805a814b105c6c74093882e18e46c7408b917e193c443407d8b062362033c5631c5e232a02dc3bd07820e72029c19f1501013e1af864f0aaa1c4a01bc77111b900d621785f3101d00c614d8ddc800f001c018804f006a13340628ad119ce016c1038d30806b013c01880070d2a014c01a8d311542186c30f8036806b013c01880070d2a014c01a8d370c46189431080379a3a019c36b8d3a806b00c402780a50062013c01a822b18ca001c11182c300a606f41288c291a6a0bfc411877f000b05ec0024035809e00c4003869504460b0c0298d390bc200dc69b807d05fe081c01a8d3480fb00c402780070d2a088c1618d390bc2208c41f86bf0d5234ec31481f5199100de31186250c42347403380371a75016e0278093000d013e003822300b61804027907880b7001c02d8061809e18047f3405b800e016c215842d0d2a0184314807d0416022a03ec0070d2a18a45648bf880c3001c02d842b00c1016e0038223066a0d0c17181110d2a023402d807d1fe2023410580070d2a18a4045c1f517c9016e0038223066a0d0c1718111011a133434a805315420d0c19e861b0c3e0c2c02d85410a8e142c5f28c0917e20bcc27c8b8a80b7187c30d83c703e6016c36b8cd880fb2fe44588ff0806b09446734031800e1a540188627094a01f2018c035006218bc00380619fe2088a01ac035094a001c30083bb0e121c1c289815b00c101ee67184f919fd018600384a5018a2b44018820703ea32f201bc6a92156411435f4031806a001c01b842f006235041288ceb022e129430083bb0e121c1c0f6815b199900de01a8117000e088c02786d9094a152c2a087ab022240b40454035806e001c30081af00c200d45f88aa10249018601b8031000e18040d782511a4a2a84315880d1a8100de01880070d2a00dc1288bfd079a07cc6a0861f19a100de1f484a50e12001c1dd87070c02056c80a80070d2a00dc10283e9094a0c145fc40378c5e018455b4031894a001c34a86010a9615040d7803700f603240188bf917d2049424c8625025904965f48bf90c5604b2018c007025e19141a3833500f609742528031022e001c34a8223009e0eec2a585410686151c0d7849b0cee01a404a80dd010a3fac762823f01d500c60188117800e108c85240c9800e1294049c0930d2901ee25280070d2a01ec049caa1060901ee25285410a72169c03d8007044606f42528ad1018a045c0ea8695066a150419e83430872453c7f886e90dce456c7ae80690336410203ec621231d01ee00384a515a20314111860107761c242a583490a8214e40d786b11fe100de03e8035894a001c34a803500f62b640498439006d01ee00384a503aa00d434a8601035e01ec55080938c3200c203dc07d159a10e201ac07d094a18bc01a8037800e075480d40358c5e01f425280070d2a0fdc21c4031894a463a003c037094a001c018884100f604940038aa1006a018603e901a8063001c55080351592082c01a4007806a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x139c1138b6316de2dc45a8837b016619142f7865904aa0c645ad42558e9a2db4256857700620a9c59d40b38a8e14e4273800706860cd4170854b0166088a113c47b044e134c0f38cd6844f079c66040b396de19343278b69164a11fc046883301661d4c03581648447001c65881e719a108160038343066a0b841a3854b0a820cf429c85470c3e446471e84f70c72097c18685f307e6139c23f82ff1fb2039c6888c31040a134c6a84205964a2b940508b6881cf039c5958b2281cf194c3278b6a80f708a403f8007066a14e41a1854700f62f841f686f718120b8460282cf040a187c27b863917fa17cc2738bed09a6039a102c00717c2079c5f2407b845200ec00381ff00f610642088c9d2186328a03dc0070a820cf43ae847303e6324a01dc229007601ea0eec2cf1a71036e1678d1680f701fc03d86f70a72151c06d85f309ce045c67d830917d2337c269841916c5045e00381dc81b7001c06d811703bb07e41028be0822f06c480a40db80021c1c384880f14fa176c30f80db05ae306c80a82d7068e0cf430f828b040a09a206dc347101e01ec37b80070e12152c19a85410f4a036c32b865904ae11b424c40db868e0cf41458007066a096406d830904aa088c08b40db96ce2c84150901480f7001c19a834300f500ee114807f000e0cd41a1803b00f71bdc170403b80fe08a403d806b0dee14e42a3803b0be6010c1f284f109d500ee19e8335074e1bd437b81dd0e0a1d3c113839b0a7215042d38595000e326467d8cdf007616ec0f38407197a036c67142278a8e14e4273833d066a0e9c5ad822719f6134c66f4227867a0cd41d38b59128615042a382270a1614645ae42278a7215042d38007068e0cd419e848d091629f414685ef04b2317203dc07f0dee077419e8335074e150429c87050a8e1bd4287874f0b4e089c273830500f62d645ae851916b501ee3fa807b05e10c162a385410a1e0d0c19e830d19020c1467f42f196e6001c1a38335096e0a8c1788259164d01ee2a386f70a72139c0038347066a01ec25b82f104b20ef41518a28877b2c8428c8b2485e31c243d7422783320b5c048822713e5077637b82ff007e1bd40ee86f7067a15041a18547061a143c3fa822d0a8e15042878343067a0c341848335074e001c1788c79192643cc1cd8f9116fd0bc62a385410a1e0b3c6468cd71abe0e6c17884fd16fd0c260038c99059e33ea182c2f509fa2d4a17fc00705fe32dc1688c5885ff0b3c6394227800e089c64c8c1d045e33c2116c61f1c7908a60038cad045207fc5fc4229811a08a46988007195a0cd42a0833d0a720d0c116815f05be31a47b085a7059a16745b28ae7157605ec2508c2d1a924464666830b05e62d52116c33d0a8216d41148d31000e32b419a8539068608b468685a702ca16743cf82e11a8e0b3c513422d882634c2114c007066a0d0c116806f05fe08a483782de85ff01bc0038cad059a437c6344229866a14e42a3861302be31a47b082291a1a13a426a8a22845b34840038cad066a14e41a18547045a057c16f8c691ec20b341148d0d09d2101c26a8b62845331a40038cad068e0cd40218091045235042358c2d04be05ec1178ad6845b34840038cad066a150419e83430a8e321428681650b6a13ec01f840721ea34341848ccd0f3e0bc41708d47059e2d4a114c5390a8e428a113c007044e08b465842278452089c61842d7800e0d1c19a8257109a0f02116c22d182909a60038be517c230045fe82690d0608a458f42238446151c29c84e7000e324c23d8269169109562a3853909ce2cbc23d822383ca07ec5f24117800e32d41148d4c81cf1aa42f582d710861d845b7864f0ed901fe0038cb900fe07fc606407f81ce001c65c83470a960cd429c8343022e3fec0f38c7505be336c166911900da13dc61b81331ab2097c23f807f1a35077603584f081cf001c7fd81dd000e32e407381e719b5039e88c84f701cd077669e81dd0826346a0eecd3d03ba010c20585af1a59077620d8d4a822f001c65c81ff03ce30348e78cda81cf356469e800719720d1c2a583350a7211f461b825f08ae08bc59640c981ce3e541968f6080fb0d84050885680b700b431c4037837208d2014c013211d005e541819f14e9000603e88b90052005c00083cd10ea0c1448e4029800201f445c845310f5005e17f8874800301f445c8001006e2312000c029002e000444588bf0c0601f445c811700b615dc04ec37f006100060048000802f00a445f800100fa22e40648f6310f621d401b8017153e231411181dd0e76222c47788671ed624742b58e77224d00a603e88b9085600a4000856f0166129a014c00100fa22e406485d30b9a17141df85d7005221d408a801704461acc5f5891c80b701f445c80c9077a1294877805a805301f412a40258706112a00fc57711dd005e00080090052007c00b80250139088e1c282a71f45071e39b8528822f00dc08b4001800221d2045c8db03f2079c86440018116088c00084a500fa22e42e985c5038e0bfc88d81170cb211647e484e0838f01f445c808b153e2472045c07d117210ac1e4807d117210ac56588870b8a175c3658017038e174c455889103721af432c808b1d710f2600b802507910eee1bf886e83bb15dc2ba8994800310e4000412d86ce3982000c07d117200048c68001077a) (ReplayFast.packedGroup 6 0xd061b583be85730d0415c45e984fe312a1a3c35f19c908a60da822883bb0d1c0ee45e7824e11b22f2c3890e92403a2f1cd13025e0e722f0c4f71131177e1c5889285ef0bdc44182910b6a177c00488888bbf177c85384748bbf238449a81a3067624ea17bc2f7110513de43b81a3067622d217bc2f70532226223ac59b09ee0cec47e42f786ca0a448c586450072177c0d981af04ae17542e386570b6a11d443b88cb10aa3d9c45d88c1003e22d43a682f68bbf06cc0da870507120d2a2edc5d50b9e0e248264181830205aa0fdc1fb00c913fe27f8943063225022d2c3a30b3721f445a81a1113113be39b896687ef06c40da876887531d1c05f81f1108d0cee4388877033a21f46d1831911250c462aa83f6816b05cc05a42938b021692132c5770e4102d638283951f31019603280b5065a06c40da81af05c220d404541ef836206bc1d48e84816b02d4032838507120e1c1b78027067607bc496891711ea244c492835b056a05bc2bf85550e6e073c388831110aa3d9c1f782650e4107be19d8065070a0e24149894f03de24fa149c33b00ca0e14149831712610a4e19d8027039e07bc4a4873705260c4605a81b11d923b1c0d881af06210cee01380b500ca0e141c18389036206bc48c895d128224cc4ac829303721cdc7428e8106231bdc04541ef836206bc14981cf0372399205ac08f00ca0e141c483870baa173c2e387270cb202d447a890d121e23e414b859a816b220c2ea85c70cb2173c0328727016a0e141c481ef129e24c42778e33129507be1af857902de1ccc35c8065070a0e0c1c4836f0d7a0c440f7893712ae262415a83ba86230d7c4ae899f127e0ad40278211204507be2ea85c70cb2173c0328727070a0e0c188895b03de38cc49943118af205bc0328733070a0dbc2e785c7062224f402788551ece1c7c4b386cd1272130484586390dfd0c4615a835f06de0cf419d821122420eec1f7886710aa259c1888525131d02d60138065070a0e0c1c483870baa173c2e385d9124a266c4848959127625240b7857f056a0d6c04787330776265a032c065066a0e9a032c88300ca0e9c1b385db035e06c404586450b9e171c00a80230c7210bc21885df016a11422efc6530c9e25fa0f7c64f12b5019604785db036206cc0da81af03de01941a541ef86c606c40da81af01161bd418581ef122e0c5c48c41ef8c9e252c18b895a83cb07bc0f28ec703d235fa2edc0391f320d8c0d881b5035e023c446808b062e224c2ebc6f5061507ee0d981b506ca462c8c1834a83cb07ec0f28d768ba712e483245cd8b062b1a2e2c3c504d5009e01388708b7715a48d545b58baa171c7b1836d0cae462a2cdc6650c9e3c0a289c4892195126e0d881b51cf5055e2c18858804f144c2ea85cf0b8e06c400a801d0bb206bc44c874d20ca009c044815709761c0c45d88a30cae126c32685851dce1cd446040278b9e171c0d881af02d6358401391ab0c71009e00a80270aca15a4091451386362232287c5651d110c46493852912fd092e0d881b504950836188820c89ff0c5c18d895289ef22640ce887689e3108c2854481802a008c05a8481017113be327894a89cf18444fd864d140513860988d82816f006400780b6896716241fa84b2894f0e740ef8d1289372b1c36544598ab61f1221cc7470b0a1b8c21c8e890b5614d422c44998ad23a2217bc58305ed11ce1b38569101611cc7b0447d8b2206667ba9061033111ee264814b0a1d11ce291804515b511b61fa919881a7085c05380d31eed1166245850a88af16143a583890d09046e275811b09cd114e1e2845a8873162c36a4435897216aa215c5691d5d1026339866d00750f4e2c78bce879b020c040802a808b0254022800087933dd4196818886871b94485432b86860cd400382df0d950006000832a878300048d643bf800235ba1dec00118750d160008ec4861300048bc430580023f7217fc00118a50be60008c7e85e3000487e42d780021b0209ec001027908fe000823e83b300040ec428b8002307a134c00117dd0966000861484ab00046854229800234ba113c001197d08160008cca819f000406741e38002078a0eec001068906660008a8a823b0004463410580022fca06dc00111a502ce0008fcc81230004082407f80020be203dc001208500ee00085da8057000401540358b1618ea001c03b006a000c10080070a820cf41038c990b6a20ec3ae820b04fe2f847cf8f81185500ee0018035000e103c03d841f000e00ec1008be080f70804651403b903e439404681470fc900d60018007040207d4649400380fe150419e8547045200ec03d86f70dea081400182ff07e6143c3fa8091016616d4205840701b600d40ee40b3859e34aa048c0070a820cf465185b50816101c02b8c9d006b024401a4003845200ec03f807b0dee1bd4102800706860cd417085410a72151c05985f30086430c1f2850b09d60fcc08e8035044e33a40014035808600d40038347066a0cf40cc8ce904be0f4a113c541067a151c2858343061614e42d38226823b150419e85390dee151c2f9804307ca13ac1f986f52186142c1a182050616001c19a82e1023a169c6748003044f089c5aa8b4f0a362d4a113c1e719b20bd463e40b3868608a403f803b00f61bd419e86f7040a0c2c003833505c21c2429c87050a8e)) (q (ReplayFast.packedGroup 6 0x61c8018067065a41cc04a895f08c6451c0d8459b8e9a38042b985cd11d515ce1e684090b3615cc2bd8ac71309166e2cd84090b9a241c1c0874d0b4a1cd44c545a582da0ee41db85630f8a1f1c433885f22661c7a2cdc4090b0e2b1c454449587660ee41db855f0929019e32680670a02238c08a891a8883110401343cd8b020f342b485a90a631d34204450187660edc2af8e2f0a510f36271889b079a179446143cd879a22f2204c4e311350f3606e83cd09c6140444d840910fe2a7c439440981ba096c1d983b9076e15fc29887eb114a102470644958c9a1252280c16d10f113de001854e89c7138c27b44ff872a033a27bc0dd1149138e27188bc89cb03f409e44e384b60ecc1db864d0e86157c1aa8c0710ba1fac204845a89030ee41db857b191e259a204c4a9113d019e1d983b700cd096e25c825a87bb14d48cc425b90e60f7443f878710f205b46dd88c30b0e120482584450a6a10242bd88af07ea096a24dc53508d912062e9889a88c314a4329885d0fd6118223ec6b90e261914605447587720ed4368850088e70fd4868901088130ee41db847287ef1b8c84543dd87ee03741ee84b9235616ac29a85370aa215a423a857f0afa230c25c874b0812258a23ac16f07720edc3e8885508ea21e41b08c07117911d6832895e88e722f4452855f0c9a38d2222c5671f9d1026808872521150fde0ce84b902de0ee41db91ab01ba16ac2a8856911d21d1c47888f30c9a15fc71a43dd89721ccc2d543cd8ac6157c47443c18c9a232a033c64d00cd0e862b291aa868b0d8c81b4085856e43c4042844a86831ae48d140b9848602e200ac61b0ada05c41fa8014867b186c2c4856d02e21304285908b002b1004001827d088a111c00a4325876e0ee43e2430b8d46218c7bf430980ea2062182c5770af22c5a064c591087e15bc05980c9067a0cd423180011ec103260b880c90a9d0be61b6818885ef0cdc7ce42f1837e022216bc583096e439a14fc63f223d021e01e8069209200ec043428b8bee19040134015802a0f72134c01508f9011600a804484b300541e64255802a10220ccc0150331092e00a847280030054000423f802a0f02113c01514f9081600a834083f700541a241eb802a0c220f1c0150609076600a82f8836b005417841b3802a0b5a09ec015027906c600a823e835f00540ec411d802a0a2a08bc01504d1041600a8258819f005412a40b5802a089a059c0150409024600a80ce810b0054082407f802a02ca032c015012100ee00a811c8057005403f4027802a00ea011c0150055007651f89cd033a279200ac1eb016a008c0d88015003a06d4013830b036607ec0428116804f008c0d881af0116078c37b80b52322009c03281b3071a092a032c023036206bc04581e30dee464401380b500ca0e1c2da904083d7008c0d881af01161bd40f140b5853e02d419681eb0732008c0d881af0116078c0da83a0853f02d40f58369053d02d60f181eb064a0e6405a41eb83d60bdc44c43a18bae13fa17bc0230b6a01920f5c02305ee22641b28e6b227a07aa17bc02300ca226214fc48109ed06160c18185065a07be299846283c7008c047889903c60a7c1d082f683c7008c0d881af011607bc2e785c703c610d431c41b38366233a19dc6e31845080e1bf8f7c83d7186445a41e9a0d607ac77081e91b3907ae10181eb1ae9092e12589092342235a192c0271f820cea0f1c5d50b9e171c2ec81e31a9e2592125d1a1119108be7b38f848447194c83e852883c71d143a0896883670c6446640b58e9e02d42cd402380460ac40d9836d0bc106ce01181b3055e22ec44c87430446078c1258f990e0a1d3c27185e083c7173c2e385d9036a08bc0f183190bbd088e01181b3055e0ac445d88990e86088a125c3910b4a138c19d4223836206d40d7831b0632079c446889305c2126c42586f119b506ce0b9817108e9008e45d83f7074a0e8c011888d03660a9c44482230e922302111c5d50b9e06c40d787170cf619941118f9919a6079c6594223864a079c66a41b3917617542e386591106193c0dc802f0bf63e62011c3a3074a22ec2ea85c7036200540d9801d0046092c32c88830c9e00bc11182fe84970e8c1d282a70e92230444481b5035e0b7c45d85d50b9e1c5c332867b0bb6073c0f381f3112635a4272824a8bb706c400a81b3003a008c6698cd505fd0fde45d81b107ee0d8c1d585db07060e241c288931182222439a8665039e3baa1fbc88d1176009c45a87410362005400e81af079e0c5c0428893100a0fdc1b3861990fa067c43b448186d604242408f6c89c7009c7e0887087bb0b5c30c40cb89c60f74065461b898216241ff879a8c3315b40488f728c2f43948c9461586060bf41a54125824a118a2fac5f50c3a10a431c430d808601bc2118088857f1b7c15f830c8987130c281460f805a44c2305c6530f9511c60b8858b098211c45ea41598026003c0ac432b8e0e0caa03ec56100f9181e1b190ae826310440984117822e40521a3c297068d0a4e2b28292803f1cec00f44e5807e139223dc58d08f518161c188068c0715fc88741dd867207721a1c747068509e62fa82788bf7001c6584325800e32d2117c0071971013e3a0804e844b08bc1124271864a09c22f6c379195d03c61ab80f08bd730bc72041d9871607621dfc57b1771) (ReplayFast.packedGroup 6 0x150e4e889b7044611e4521819d13d2148e6d18319146911e6735822394d211e42918a43034227a44db85931f0228d47e48a13034627443a283550a8627fc1088295044615322a1c5931f0228d412688470a86153618a8a248a87411c7b680950361148e23c8749011d11e653484791426150c52181a10a45150e23c8a1314d20e1420a89d1033e148e7e489e888f329a4536847914861cfc0d081a313d227444db83550a6227fc10882950a46088e7b684af013e088c52c4531936e068c4e881a113d207bc291ca25219a0c5451a41efa08e3e247b681090a6a029c0d881ef066e03ac09e447994da0dfc534857708f22744535873b003e219c7b5804f13fe3d8c52c80318c9a12ac01844798aee05b40cf89b713d20e1c7b28a2506b229ac39d852308f227fa291c66504220a5c1dd8203056a030484d8a348a2b163c34286db020914063a6852c89c70d0c51a4497803e125a262c0a90361125e7e48a1289031d1c7e244758a5a29620f8c2a7207d066e1aa8743053a2eba033c5fd07bd018e033819b0346067c44d887310fe2a7c457857503e21d241268779024e018a0f8c06702da066c2ab81a31136067c43f8873153e22bc0f888c30902433444a40638d9a018a0f8c19b03e2019c0cd819f10fe093409387330ef21b340cd80670346067c23a859903361d04031899087a7163c1e981050c1e1a1223ac5e5079623fa1dcc6e70dba009a1dbc43f182d0ed661184c10b2611d42a6406380ce158c0b683b9076a0edc031449587ea10fc25a900688e316241ff879b0a223f5c8b84045870e163402281bc84b713f4788406780ce096c45b43cd896a309a1d9c387047e033a12dc25b10f10cd605480af00450c8e200919884b721cc1e6855507720edc2cb832310aa1f4412d88a90a2e22bc24b826f1185096e1e6825b030e400c46188a5066a11c426243238646042c2aa859f030e0d3438886b9198e096c29888a5009e127428a88ae8647096c2cf84e303420c8c25788a9178a254428b8bc5128e09bc47d4323930624144bd826f0a2e25f212dc59d0b3e165c2aa83b307720edc291864d0ae6096c3e887e708ba027c8018f6d0b49096e28085970b3e16742b985550a4619343228495089205bc29885430b8e05bc29880c50b3e166c02480a70646096c48343238aaa167c19187110d722f14838894c8a87248449788f70a2e09bc49145018b2e167c2ce85730aaa148c32683b307720edc280809f08ba1f9c3f587d10a861c4435c8fbf0b69171e4c689110a2e2f144c9842b12a116d61d985a50212318426b898a8b4b262c5e2894c8a03165c2cf859d0ae63db42809003115115ce2aa85230c9a12541d983b710ba1fac22e809f20063db44c58555129a15cc076818306da24a22cdd003018a3db40b785550b36169447b88fb06da3a942b945a58a2e0e5419089908b37400c490890706da097c12681830432041c0d8457387660ee435e8bc50aa340ac26d44e389c6154413785730af2179447f457384de162c2aa83b307720edc2f2896112be23fc2b78f63095e05bc48d89450fa21b8c1af86bd0ff2215426d871101da1ccc7728f608aa3138c4c1896d131a15bc8a38fc70a3a3ab4054897701fa14f612c8fc30045138e27181a51326145c4c645158a3625d21e6c3cd098a21cc39b859d114a125428a8531822a2212262c8af0a361454439889f07a22b2c0c3914720063f4c44d832d015214f426281a10046418443f45258d7a136a291c3b307720edc22d87eb10ba150c3894515915e145c45444e392c6145c4b043cd90e61cdc2bb855502e20ee41db84e31596061c08a9003198e0cb41a68335013e1ae4190871110aa1f440b785250799138e43988a90a3a138c0a0832106de10ac28a83f5113d145639b85770a221b3438f88671ed614065e2888e87fb02540b183fd007a008a271c5770aaa0ecc1dc83b709c612bc7b6809f10fe05bc3e8859d0fce117445244e38e6e15dc2aa83b9076e223c5e288550fa2125e0b7887e88e71c7c39086cd0cc611ca24ac6530a01032606880c888eb125c28a4045808a118a230d0470165026e04d806488570504204c10902c9040e264814b0206213a1e6c3b3076e23fc47b89050e8a1182192c387019d064e1c880910325096e0d8824c83e31cdc461406580ca1f0a0cdc8b700cf07c40cd853100ce096c2b9851912ee10ac47341f1833614c42048067079a07c44c98585071216a47d78f970ace251c1b2897d0f2a248a0f8c1f1031a019c12d8519107507c60cd85310812096c24a897712060ec40f88ada8337019c2b9819b02da157427185190af60c943fe840904b6240c291812708ea25546d188d489c7096c0c6883b0ae6125628c8066833714c4296857300ce096c0cd851912e1066e2b9840900ce096c0cd816f092a092c28c8902892b019c12d851911cd066e2a885730af6138c20483b3076e066c24a87e708ba027c40888f08aa314c42a88dae8ae70f3445744e388121d3425285aa83370ee41db857b0fa1019e0cd84e300ce25b4287896083371734033898d1b7e23ac3a583b10b0a05b41e6898520ca12942d48567131625ec24a857d120e123c56d40678ae6138c2cd896111c6138c03388ff0b0605bc1e684e312c615ec7c384a512d6125425b895e80cf138c2c3819b0f0e1ccc252896b11a2))) (q (q (ReplayFast.packedGroup 6 0x20ec22c817d0a7a10f404f8fe0832b040c2ca80310f4626fc4f6855509823fa486e883b01da12b40be809f01be0a4431886a2812713042b5876a8063040c0498031001245ca049c03101261ccc58c8745032a0e4c5244093806200241b681870b7a00c430680930342290450e8bc510aa14747b38a3d069e141c524434f869e25ba049c10313c2040c30689dd06da061c4f38031178a141c42a8f6706da061c08189e70b7a00c44f7851d012620ec1a7c6cd01a62f5c30f42578802144209dc13b004506f60538256806300c41a785e50b19064e39b8741163900c61a781931352040c7b189b30bca46744de837f006226ea0c9c34f0a9a064c1a78acb1ec617942ed81bd14cd176e081834f159617942cd919d0bb6281c50c8bc50702179c42f45db869e040c56585e50b3646742a6837d0bb6179c436885f1f0a2f1451545e78c460d3c2a681030f32147441d85e7014e14f2311c13b01fa05922f3c54d0b820be407e85350a6e14f410c8fe10182179c0c845db86fa040c8ce8a2914e62f1442a8f6712de1c84366866317ae176c310c51d1075176e84583f50a7a14d42ed91708b37279c4ed89dd13de166c4f6461980f60d2a1a7c34f0e8a0d3c3a08a46869f040c8b985bd0326040c7b1834f0b1618640d089e513b627744f684ab03360c543318d3313bd1866081836d22e6061c520834f0dc616f428e8a3d01f60fdc5eb85350046029c17c434f82063d8c30c81a113ca27bc4ed89dd13da0d3c14e84ab1c7d187e07d80228c33040c8b9836d030e282c5208a1d13c2292452385991f0918362de81939f120fc47b68535014e008c0a7c1450645040e0c98103029d163639b874114e506f65088a57144629941ad916d003d040e0de8a9f213e26b40818317135511ee39b874115a5065638b85de829f11ec0c989af0c1a427c4d6858d1eea065419c814b029e148c01190470c1f0c544d5460d820626ac2f0d09f08c30c544d64103820611822efc7450e6e292223dc1930b7a176203ac5bd21320504288847b210a01d429a80230bb7025417c45d986420cdc84c814101a204f42728a4c83273f240c98d7b213e4264060826f0362064c6bd9099018209bc84f81a3145a282c52481cf024a291a1c8c165007e33a20c9d09f153e06f406085e5137a26b44d48193137506c64e189c713ae27540c9c1cf024b0a6c3328f79003d02b6056802281230e4410b836d0b7a04940c98091036242747ba4125826e03f409245d786c63e5a082c6c5020a12ee12a84ba8bab1bf41f6870281f3199410880f910a9173e56d848f20c9171e2b485bd06da00ec7b0801909c916f61b6915c8b6b41ec40945a5866a3f1a2cdc01f0b333e845e240eb814e14d409e81b101d513162c891470ade03247f284c5079102161b48173056e04fc1c6909b043607ec042458f8e9206b2123c23d048e0d2a2b9c5331879153608380ad0b8103be3838ff480c7018c077403380c600ca2a1c0630b7914c62ad86bd0e2909a61b682688a47111c84944bb8de2308a24bc745175111f61bf9166822f418c08b422388fa1c420ddc3890e920eaa066c1bb14d2088c52180cd0a4626da0ddc223148614c40dd4223837603341118365070e3e5a111c49704461d245364223844629a40dd8a6b0e820a9c50980cd0522007c332837f10ce11d47b58a591ec6274432489b70d7212ec51290cd062e28d2271c1271d5512ee06683871956033a24bc1bb06ca42bc06644758aee1d0474741bb819a088c8a989ff019a06ec534858704961d3456389d10c0e2984512879508e906ee4ff835f019a088c24b89d102da26dc535804f10aa3d9c0dd8a6d19221d242938a352276289415a8a130422435224bc9ff019a29ac02788551ece06ec53684798e9244b20ddc497019906a67c68fed00ee3aaa066c9b713d2033453681a9148606840ce8a6913a23f0423c8a24835306a40668a6d13d20d941098a69033e06ea109c3891f2d06a60668a6d13d206a452181a1033a29a424c89d0835327fc0668a6d071227a40d2874913a23d6c0cf81a9144906ee0d289d0835329a42c28ac71d1229842b3879514b103364db89e90976033452181a114d23f0418d8a24819b138c25d89b713d2088c5658a61019a29a47e08a25178a21547b381a913fe0a9c2a18a6a8353018c4f484e3136e12ec5658a61019a29a47e08a25178a21547b38f7f12de183442d87bd10c21af41ad8af501da05e41cc81a90f3a0d9c1c0816f115a3eb451a82b50d9e1f2416a8213037642fa066c4e3097627a41c0857f04460a4406682a71ec629ac5098a59068b199474740cd93fe033451a89b70976138c4f48a6b009e21547b3801f1efe284c3318345062e28921a2c38506ce3e2425781091eda1fc4299853702d60cfc84b90b0819b29ac4db835f09762b2c53084e313d2088c148804f0c9e215442d885d1ece1ef43db801f12de284c36680cd068a28940dc86bd006e08cc04f83290b8203b416a4345870605c47c485390689150e7c28a12897727a44e8819d1486067c53484e306c2088c1489065094a150c0048a6b142619941858baf0c62296425d8a4e8a8727a44e8819d1486067c5349065094a138c111829113fe29ac7c7864f10ba1d9425c86a50c6220ea271c73514d511e618a84e2844726dc11185431f82289423c831b1485) (ReplayFast.packedGroup 6 0x1c72163c7b3058e1c3e3878232888311447f983d908811b76009800f02b9082e105820103ce3b82105ceb103ea39ba0f9c1f303ea082c6ba41f39dc207cc6ce41ff8dba07fc1008d9c8dbb3ac41058d668cb31cc432c86dc8e63104c20d841d1b0d0af602683e282030af40808e068e4f11f4433471d852e1fca2e7cd5310d5114e2548452826b15fc1bf812b0da204d47ac886b0652354a22bd0e522e2162430b845888970e6c783438f856e445a174c09f1ed909ae1c78807089631bc39840f7895203da08fc0ff021a008a039c9b904d6173c039845715860ba4562824b14fe2b6c2c08fc9152e199439a874d158e181c2d58abf153a047c2478e2c88af01cc2e7845715b6427c1258fc90b0226ec4d18619135219342b083610e6a199438988551ece1c74366874d151e16ac29a848d0a15173e4d989bb0e761cd439d89a50afe1c9c3a689bb0c9a173a39dc0730bca26f2396c5691f511c9e2b48fa900e726cc2e689bb019a01cc2bd874d1b7e193439a85cf8e4e2c644d186a9135101ce0398457937a0ba62e783b080e71d346df89bd0712161422b91390376193417489b50a2a047c80b89ab00e637ec35e85f71bf91c9e32e80bb0dae37521dfc211077d1b6e1b084768d9f0d6c1b08a768d0306fc01142e78ca60b9c29443cba07a14a2173cc1310b909ae4d989af137226ec1358fc9135209ac1d4858706e61b3c173866506aa157c32d83cb033615ec42a86db019a3d9c8d583f50e3a14d434042e7875226f2135c9af13660b9c2b489bb0c9a46ac41d86db04d626d459a831b135514963a380be84d7157c1e5885d0fd6216c3fd874306aa15a41e2845b04d614bc04f81891ac60dac076852513551c9633284768e2b15fc32d449f8612127a376c587158d0876198821d18811b7e15189a68dbb3c5420c8d968db712a44d844e182b6138236cc9a9053a26ba36bc9a30142269a36ac4b908e51b3e3678ab30e862b4a367c7350e722ac2360c55f079518d62c98395049a41846a14605813e141e327804f20f600da26ecfa1009d09761b1880483ef1b9412e81f718de308a134c21d0d6901de19f833105c500a61c68268804b0094302802900ee41a48844037854200da19ec66309b9005600a8fc9067a269223dd08b22e214d461e43938c3606ca19ec01503420cf4399847b15621cec1c98ab288f700541c28733201e11ea19ec0150a0e45cc2ca8031134e35cc4dd89bd06ce013c42a8f671efe25bc33186cd067a461c84585350a8a18d235fc2a1037239fa35ac38b206d1ac64df80a113b1005600a85e50d6226ca359c29704051ac64d489bd0e6e15dc01889a70d3626ea357c0c10c051aa61b0865a8d3712ac2584699813e170234bca77033e2a1a34ac52916011a4e4eb80a114091a4625589ba8cb71cd48b7462780f6196a043c087212d139608384e487971d0c1e542db85b6189a2cdc5410b35130e38384c286e30dd41b841bb86c606ea289c5890a251a1601889fa879719348a2421b8dd6086a00ad173135226bc01889a713661d142948855002a3d9c4de801f1375005684f80150795044e1b58113030518d661e8bea89a3297452f8665141d0f260a9919085533dd419c84d10791054e35b86c7004d00562c480150552131c2ca874f0dc60fdc5f384c902a6211c8b942a9855200c42ca84bd084a18d200ac3f50e66461c00a8d7a8c6b197462e83b589ce3c02154c031055105460a886ed07690c1e1838691233118661bd861887cf010c1f343fb87f618d4342461986fe2822160c2c10c311a4618390568d0f1c2488546858dce18b2341ca730956297a236c13b08d91a06366850a8cff010c01f84e88cfb01ac0378de48cf70fd47da44eb8de213aa339c16b014610da02dc6e700b5197e021919e818716fc06145498a92197a2e5c5cb0c71153e833880e83db1aac0f64485890a153a038d05f00e2095a336c06f0a1919a61ff86388cbf151c35a834a8cb7008c0568fe08a470864291421b87720b0410d423d800e0d9411e877c8bdb073c2f64659883e105c6c2465596fa2dec1e28b788c83050484c81fb02c90dc61bb8371161d179e3ef86e70bcd176e0218e9687af176c055802282a7054c61180b3091e19b412a83d70c3e10ca039c073136918fe1b680ad00f6041c0c5463d863618ee18c8a1a8c6f278c28e89e68c570fd486c44f58a6a13d2314c4c12331176e2ed80228c4f001c7d3462586ee0dfc8d3461f8c6a18dc013460d8dea14422f3c4c103660ee41ec91848bb701ec221459b8a8e142a268c5371fc112b62008d5c88b345c48cc443d814e04ea1a7c1470b6504ee0a2813a815b029c0564195828a1434037816282071b3412b40318b2a040c01887a3032a17940c9819f0363275c39d89d4832b040c2ca80310f4617942ca810300621e8c0048103006206540cf834f138a067c4eb89c313aa19941c08595208233e40d880c1053611d44e68093096618844e7434f832a00c408185952082067c67c8317138d0656081859500621e8c2f2810313de165401887a3208226fc4f6800913b6007c435876510ce3dac3c6866506c219244658c070d7219144f2819513ce166c1f88cab13de276c00f8867137e21ac3dd866506fe1654820919d0aaa33e44ef829b039e049413980c1041e3dac32483610f1a05b428e84d109ae)) (q (ReplayFast.packedGroup 6 0x4c600382e0814b13840ad81310149064e85a81ae83171adc1fd8026813b1a444d94093806a012c6b98b350a2e26d201ac0cd006a04b402580930326067c1be816f089200541b180310bca06c40848f6d0b1a027c04e818b140502762c680310892139c2bc84ab03ee027450241b1836227544e0811713ad062e108818a832700c42f2819313da12ac8ce89d9096227ba0c5c52906be194c0c5423993b207dc4f64093806a04b40498239033e179414e84af033e00c4135429d94ba273434282e903ed09ae22189d6847300d4096804b006200542ca9041137608e44d34093806a04b4025809304d50a563b1804e812727942f28093046327b40c98637006212cc24a80c10cc627648ce823113dd09ae01a812d009600542ca8031208227b44ec82399f8e027c0fbc211052e16d4027418b90aa21741f787b70566327c11c403583161d0424b87330d6e177c01a81f70d11062e066804b0316291c0d089ec831704b4025826b2066068484a8015053a1654476810900620ab432e82bb03161d3c14a42bb8cba165425e842523023c0470b8ef10c9a1354589418b8dc60dac35b83f701aa14d42a282550316325c5f5426b809609ac00a8031212a27dc51f84e7055a317432e88ed1eda04242558e191482027c26a860a84d7012c81942298c9e0d7c392412d940e04464d4804b0222025c5658a110226044404b81090b82276c5658a11095e06ec50c87371f1215544f884e7192e0d7c23b851d0cc6145c41d902907ea0332088c9db0342282a071c0c1067902e67c48539021205c41b18383056e04b41238244812f276c0cf89c2810b449404b80b880970aec02580e3140e04445058a9f019a149c114808505fe285c50c8a09141e13bc7d0826a85ff07bc11480850a4e0e1c7ad8733153e033456f8ae115ba2b8c32684ef10ce3dac8108d03064904465058a9f019a044418842bb809626a215cc967141109ae3a083c084871994118c2110d65012e02580e3048628741b28277009609ac12180e3143a00c40668a2b145208c414d886910d61efc3dd83870b2243342318f751436049c06086d10bd90a2e1b282778e9242ba121c04b04861d04514424384d6012c0718a1d13e6084451482430516164c6488847143603041bc804f10aa1ee413b86630e920eba145c04b1452090c13580e3143a2a7c0668575070e27cc1088a2b0cca20f4101426b809626aa121c29713e508c6515801f145103262c883670fda032486741d981161ab4333404b8462012c25d81d88463012c29381d90096038c62e87ef108e03044fb8a2d148e08441bc81cf1f4a013a0fbc6c704a9076602581bb0096164c1ca870502e635ec423824d20c20dac69380d1002a07640c1823103ee411c17f82430c6908c62c9826b0bd506fe13a83290182138c7ac4117852e10aa025c0e30096045c0df8a9f019a08c4114832519561b2428b8a6684630e1c7ad8a9f019a1ccc114832519561ae436482311942007a118c51714c906fe02580e3149206fc01880cd06d216543a782bb023106fe2ef811713ee291c71b801e8233145c5204117822e0e1c54f80cd1eca07bc08c82ab064a32ac364851715f104660f783871eb62a7c1b181730b2a08a404281a902320c942c880110026043465581bf1eea337436186c90de21bdc16f816b0656132c2b89019057212445fd84930c5a0a2a08cca9f070e3d6c39980850462219c7b58325021a32ac0df80b10d722fec322902082230e1c08886c90eee3e0c24e811920c20222114c38705563d920f7cf89095e04247b681ef0a661b948674117939204247b6811722c208a208bc36b03de1fc2025c0e3009626bc1b189a309ba045c1c3841506c61644867846320c203440ec85c1105e09146a14117870e045a26ec0450029110e4ea89c109ba007a092c9d5009e2702022c56f1d5a01140c4404b82f216446bd89bd13760e1c1b18f7508c603040688125039e07344d682b7100e00ac1d586f1009510ae2bb86650ca236aa118c01f1472259c57d42198432110a071c1a301c608c450389c308562cd406683118a2e2842118c0e304620c44866863a862307bc18844bb908e0e5427f80cf03f632ac66e86c309750c460d180850a2908c60d180e306aa08c44e283111456324431e43118aee131411bca210cb628a2118c0e3073208c411b84af02123db47c485550a660c44320c6e51ee90c467b6809f095e0cdc1ca8bd1140a45fc52f86b922f508de0d189d70fde1452118c0e30eba1904066875b02123db47c4809f0a663e0411b8230852b139c78342379eda027c1b58187019a155418886b90a2e27f43298211052a08da188cbd121c608a2118c35522ea27ec518821109de219c7db8f6b046233bc188475d895e1d6e0d187518b223e0428ac319138d0aee364914f1bbe1c0c37e82bb170113fe1ca851519ba043427f474b94ce259c51946e5a12e05aa071c9bb135626a41cc8d7b166a26d407189a7022700c43a240e386d6013c327885510ba3d9c3db801f1ffa26f404f824d108e044c0c180e3016509ae372826a8e8b145c06646738ce61bfa39fc37d05891cee2bf812b0da22aba164c56306ae028439d852910aa217c1f7876705911cee32980a1220e14a2398d0db04651c761ac82111f1e06e43278d56850b04e414242c58422193c16382c5044a) (q (ReplayFast.packedGroup 6 0xd405f80510216211c372900280a3041405d80bf038e10940128035072a211c06b80d100fe033c0418050838f02fc01a81051f920ab462e81c680a30f5427687b100a1071e32e8595076a0e54067823f0979041605f803502e6164c2618395020a0e540a980ce830b04fc8974035817e00d406684c102820c8c84c80d100fe059208bc10b0ada420c27486c5232901de8668a2c806b00d405f9003013e2b2c03b8117030a29745018a4705ce3f2450b4185817e061c1a68575030a27ec32d8fc913e1061605f84e72006027c0c3834d159615d43da8fc9219a012c50583151411045e05f9003013e29cc50281f71f92286201ac59100ee15d47e48f81009607f40b68359030a081408b8a03142e00d451c41179f92012c1ac8575017e045c32d89f0822f12ac7e485911f02186408b86510346282c1d981c6840b27ec2688a0f077e28c20c2ca73140a06140fb8a1883fb275c4ea89c1139a1a6c4e141858d26297a03bc4c500ee15d40c283870b223f248668f75147603044fa8a39048628220e3c57517c6146c5064185830a01dc2c88f81034628b20c2d1a900ef3f24025807705d602fc0128185034605b406a8a4713ee03c450541ad85560eb20d4ce5b09f63cd203bc2eb017e00947e48077030b0c940a982ab035a06a437b81d880ef01dc06a4153821e0f6c27640bf817e054c6488185031611e451983151481054e0a98fc90096061453389fd14ae28442bb83570cb629920c2c517019a02fc009d09902821764009810707fa06120a9c4c5017d04463a49156817f02fc0e38c9102a627f47e4804b03fa05b452b8a33022228420fec9cf02a7054c0e3c02503fa27f44e7816d0346288c5208a9f019a3f240e341fd83fa081428b89c9153e0332102c025138a43340aec315138d04461088379059102fe012811102da068c0ae8c91040a27f45118a4114660d7415a8c911466211c0608749011e02fc148913b0cc64554508420582a6057608881a303fa27f45208a67004a288c0b6815c83fb165c0d1816d004a145c066909f153e33f451680d513ee287450582b506ba0eec52341c7942243345338a330e4e1d2a0aeca65153e03347e490cd142203c45194111939e04440a9c26f0e8904464e78111219a275c7e4804b153e03345e288551ece259c4e3411182220334190836f01aa049442a8f6704ca198c24a851d18ad044606a90cd0222259c4338f6b1f922f14025407792ce219c7b58124806b11f47f740258aaa0b0c012803500ed04c6161807781263f248b94035806a0b0c0c54035826212bc1618077006a3db488e802102120e3c27981fc80ef04c419e810902ca0aec7b684af004205ac84b8f890a6e00942ca865d17d6087c33b815300ed056e086808302d504c601282c303164252088ca2d0346271a06ac9d703462922012c2c30222024c7e482c30222024c1c2836301aa27646b98171037640fc1d589ef13da0a441af864f009e215442e8f670f6e056c06684ef13be009415b86f10262435a0adc04f10ba1edc42a8f671ae600547e3809f10260c9c1328663166a0b0c0498015040a10fc06c902e82230b0c0c580d50586056c08485c1013e057411c811082bb056c0dd84af0212170488e8f890a6614d41b180d5070a40fc19e815d0fe20a440b58165067e425c01e80890c2e0a3c33181c706fa0a2458e8a39069e15dc1bd82ec85130d7c83641c796062bf45808aff06f611d20adc0d5037646744ec82c313da013c42a8f6702b6044475f89ee82b703544ec89ed009e21547b3864f03760d7c1b18385207e178c148803902b6167414a8f710c5e18c4331883b038e033428b8b1712ce2c220e3d19d07e227bc4ef837b0e3e12541fa82890d9a19ca0adc2b7194a42d40d7899918ce056a0c5cfc9009503560c6819f0342071c06a8a7b20662cd400a8aac81ab071c0d0818b166a29040c5818d01aa3e2429a81090a3a20ec1fb8165071e0aea0c5c18b038f06ec06ac1a101aa26bc19580d506823e2429a8b35031a40cc0d08a41147e27dc0e388551ece25bc28e86cd1076145c84580cc86830684524432b81aa062e0c6909481ab063416180d5166a062c04989bb137a269c4da835f0c9e147423b883b0cc60bfc10284b501b20fe217fc0150e89062e06a818d0586062c01a81dd89e605720c5c0d50212170425784e7013e3e24299853506c606341c2903f067a05743f8829102d6059419f90970c2e0a3c331818b07023dfc4338fb71ed6077411a81b706820b920eec68508ea280a0c5ca73140a1a0c52f835f175d03560c68d73033e15e40c682c313ae049413589c113aa0e041af88550222193c3cb8f67207e11dc4b785e30cc61b344e7851d107603543a286b7065606c45f382ff08e219740c581dd0c850df6252867a869f1a5458a433d82120dac0b882b70716064c71c415d82121704257911d00420e3c0ae8408823b1adc37186a70cea19bc08e815322221bfa195c6eb069d0a2604182590ce202d425980ba80ef0cac084836b222a41c403b8337008202d41588288865704241b582b722290c46170800705d1088e25a822285ff1624872827f22e2185a174c2b7194a047c134c17704d10aee7b684af004244740ae4025856e0d8c012429d887e0f32141c2a5054227da102c56f0cc208120d8c4b3050612520adc2b70d6a) (ReplayFast.packedGroup 6 0x2c62cf80090069026e21f856b06ca0e1c0b98591064a130c231810f01620f6c0c2847f218e402a012c9bd002f026c2cf8121004a0da400b859500621e8c0a580cd040a16543d1859f004a00c4066836902960462090c1210137026c0c541218136005c50e81a113b902761b4826905d20adc1228ca50d01026e04d80171af6048404e8c910136068c0ae4121802e027413780cd0136145c5208395019e146c11f8c56813b026c00b90948137026c2cf81210b260e540e4824d20c226ec2aa81f7136a06641b689a7035a0c544d68ccf02a2052406686630a360a244d881c7013907de28b85e10199048600b859f024245cc08a80348297061c8b94121802e167c0908031006a45ca090c0cd040a026e00b859f03ee162c0188015006a15bc8b98395049a211c830833b02960cd458881210982026a090c59f006a0b0c090848f201907de00b80cd03ee07244d741f7802e167c8b98035022a04620e4c59f01d600d20d6c6df137500562cf8015006200d200bceb5002d03ee2cf8035004a26aa027c59f006a269a00bcaf1002e11e42cf80351352005c02580fb0b3e00d401286cf134e07dc36b81f7013e013c42a8211134626cc0b68a99135a427c06685170a3626d41db89b081f7167c01a89ba80a7167c01a89a7137607dc04f8fc70f820bfc4da40178e920e24848801706ce06b200bc59f006a009434b801700a603ec150871d150903ae07580fd09ca072400c80ac81d716f4067833706da060c0758f608393164408380fd09ca02cc15441b38aea15dc567411b82e615ac343861b0982179c0d9811a81f70c5c53c40e586da05c412480fb0392060c2e180e484b3024c123819f14ed091e049804b150d090e7b5878d06c2232c0be8645013e037a114c1ed0b961b2a10fc369229d08663128b4706f22e120d8c4c908d904967b586c082471cd4114405380a62a4208bc55908a5027604e807281f7001c123404586ce0112049c2c3012502ae055821881531b9c238403581f602a408b80351596090c4ec40fb81f6067c08b80a902460e243a483d2824702a408b8acb024a21547b389d5004a271409180fb04d6275c4e1896f0d9a06c405d8671047e01444e38967019a130423641b18c0a0eda091c0351076045c0548acb006a0994150812281f7045c0548acb006a0994027885d0f6e03ec0dc8347036208fc18b89df020208c410f89da846309647bd8022843f00d408b80a9159603ec164809f0ce106c613282a11076048e2ce812281f7009401a811701522b2c0ba40a9815227f40548a03015208c41468117034a0a54502838106ce15e40128bc510aa1e5c7b38ebf12de3dfc4f886cd0cc60e1420a91630a3a145c4fc80cd036216241fa847101f6197427390d9098e42cc10f861f04150a5601289f2851b08c40548243833e2702118c0a9006a2762054c0350152045c11881a5060a00944f38a230aaa29940d28a6707020d5c1b3864f009e08a423b885510ba28443318f670f6e0e1438f84150d9a0a440dc85070466027c1078fb3030619c4299853701fa041c05a8051216108c6054803513ce067c4e740a9848608c4146811706ce009416280a90a2e03348b181b9062e28e42ce866b21b2109c02b40a9822e145c06686230152197408b82c50a2e033431180a90c9e0d9c012916305da12ac14a82ab0d7d0a563118385082a0a4414a862f0c9e141c0ff809f0ce20962176c3170c5628c2162c35f022e06941b38553004a28a4515864f0452013c23b812d10aa198c1c28f67082a25bc3668517019a0fd40d8847a848708c41218035058a045a054d1471f8e02a429e42c5834a0d9c4f6919d13de1af45e2864f10aa216c7b387bd11de276c16280ed0d32141a118c117046217943a24231804a00d4146823102ea0d5c2bc85530b2a09940cf8bc50c9e275c42a838108ee1e5c7b3866312de1b34176865d0ae200bc3a283f508e62f9c2cd81270d5e144a176c2650c9e0d5c2a984770cc612543a24231822e00d401282308593141c13242318aa627b44df89dd06be1af43ca864f009e05b407989e510b6217c28b87bd0ece03340be85e513de08c44ed8385058a0cbc34589df06f60ad411282d4858b0e141af83a7052206e481d870e851b00d4310426593da067c4ea417582ea27720e1c81b0d5a05aa0bac19f1389045e13289f7006a05d40e18265051a045c0128a1d07ea436415dc3171459045e41d81170a3a2902146c26502ea00943a28a4102161f0c04f8a1d0a0e291a132c1a10636090e01a802513b9045e08584c1022e1f0a11cc52b08b508160d081fd8a2e279a0e3c335076d070e01a81c313ee06844ec41c3804a071c102816f148e28741ab81c318ba1cfc50541c3838e291c027885d0f6e193c0128a1d02ea16548a382b103861bec01b874f013e19e40fe4205838e00d44f041fda28e15bc588818901fa0cb419880b505620a320e3c175006a00940d0835113ba27b415181c7055a276c1b98211009e193c0fb885d013e1edc1629003224633b4167905d19ed071e01a81a113da013c42e87b70c9e00d401281a113ba05d40e3809f006d071e8a3856f1622062433880fd065e0c540118ca513bd05d601a9094824718c414a410182720402082c4fd019902fe091817520ed01468b2838b050a008a01ac0511f92163c01a4051820a))))) (q (q (q (ReplayFast.packedGroup 6 0x5ac083817f08ca03bc6e940978b060e2c2b4817106da085c01d80ef0696006c0eb80d90996121417b408780460cbc6524035802a289c00b8035070a2b2c04b8e9d082a0a440434097802e002401a4087802a1ccc1b38a6f14c628040dc83570d7a156c5e2864f0e62216c42e83290f7a1edc16a8f41046902163a1804f802a29ba01ac31b0051005e01a8fc1002e281c01a8dbf009e15ec01a8fc1002e28741aa80dd046d013e01a84991f82005c5154035802a285400a8017006a013c56581a5010a44b40f7873316aa2db45bb8b7501d6156c4b38b2910ce0d7c3278cc2810b069401584af002a27ac51b8a7114b629bc2be812b0da2196c332831f039e3d62029d03d0e21013e00a8035146e011e00a8319148900d600b8035005602e41c74035a19a005c015836b021225e471c86b9006a00544f58a4514e2298c2be83550e72156c38888551ece3afc537403586d6042415b824502e2133c7b684af010900ae00a8a26802f005c027824b0b8e15a45468733093200d40158da3098a011c0298187200641cc88e8095212e078a029c315167d011e5a2804722b22d0a023cb3d12ce2d1a01ac04f006a00ae02780170932014c02384c50b76021c1ad8a670af600aa023c047002e013c24c85691b4616ec5468733178a0c5442a8a390a323d9c6f38b90808f014c00b804f008e092c26285bb1482021e085900300cb44748df4047809e15a400b8a8d0e662f1442d87fb10aa3d9c2ad86bd097e133402984f30932092c6d184c50b76011c07684db0a3219544b38b9c808f15a454687330b76000c262824b055a1e1c6d1858702e2358c7b0911d065a41cc0cb80cf010e121c02380e91f1a0792027c015142a005c027806481272f14531406580ca00545378a4514e21cd46f38acb10ce08245314065802a0694522405381d6005a027c015062a433451b404b802a27aa01ac5bb0a32283200bc31b002d00c62ad86bd089a113c2a88530802f00c400b89e113b627b45658eb313ce27bc2bd8ebf0e6a166200bc031002e285c505836715963acc5088a190e6a2f143a68855100a3d9c15c40178afa00c46df801680572994533865b14ad005e018835b002e291c32d802b147d00c600a835b148a28544f58a6f159615f40d28a6314e21af42ad8ebf0e6a3252015c0dd005300545224025802a172200fc01514e1005e24c8a48802b005c00a81a10732269400f80cd213e04c430789ac803f005400b81a1134a3f2400a80170342091c00f89a7062a26b428b89b5002a068400b89a5071a26a41cc8d7b0b3e16447ba906108c60344032802b013e02bc17389b2803f00541cc80171af6068412389a50a2e26d40148460802f007c00a81a30ea2005a00fc1c9002f00542cf8035006203340d083990b2a1e8c08a81fc802b012c01281791ae63f240128179009635cc1b0816d0b3e024c12c89a9002e033400a8031213e269c4d68211153221545e2811b1369005e012804b0b3e145c4da89a90126005c4de857706c2155c4dd8053003e146c43380971361012e0278fc9009e02c42cf80d5006a0d9489e8031019a012c28b82c301f6026c18b8a3281f7433402740d58162167c01a804f0062033428b80d51422146c1d98a0c81ab013c02580d5219a036e18b8a3881ab0354058804f0b3e00d40128031019a145c2ba83610cb6146c52b83b31495035600b859f006a00c4066804f0a2e299c058851b07662952058c59f004a00d401880cd0a2e15d41b0855702f2005c06a8a0b148e290400f865b0a36219c51f8c57012f3dac111404f8b3e00d401281790b2a1e8c0278009012d013e01281790b3e099400b819f13de00d401880cd0aea0d8400f865b10ce27947b586490d72146c41d804f13be0c5c0ba8c4f03f9013e012859f033e05e413280350062033400b89ef0a3620ec2ca87a3003e219c7b586490d72232c322857506c2196c4f283651cc2201414e89e7178a05d465580db056e03fc170823102ee08f2012c0b1134602c40128113137603ec08c8f631f8e181402740fb81f607c44d54119937600540668517136a1f0404f85070012013a089c0251f92044a012c11901620092029c9bb024226ca012c9bb0126005c4d4805300623d8c0d989b3004a048632d835b135504662ce8a0b0226012c1ad811902423d8c62e85550b3e291c1e389f6824315dc0588aab152a196c5584119802e2922089d1730163046405881131f920464058811300960d6c161859f006a0d942aa812110ce3dac5e28713139e44f44ea864d01362732090c59f002e275c08980350062033427791a88227167c01a80090226025a06dc2b706ca2014730824502ca05ac11e814301b5044e2cf801713ae044c4e68035006203342ba855504ca3afc4338f6b0a2e146c4e789cb07a20e744e2835b0445044e2cf803506ca00c4066801713ae044c73089c709de145c43389cf1ed6167c01a8365074e099419b913f043e05d2089c37f006203342ba859f05220d1413240b183920464058859d0b3e00d47b1811500620334089851714ad044e2cf8035022a046401880cd0aea005c090812d0226299453389e71446193432d866506fe02e46ee831f14661cec1338f508227167c08980348243167c01a8031019a15d400b835b0a2e2994533865b142104664e4859f006a045401881190199) (ReplayFast.packedGroup 6 0x201406d4107809e36d407ec18d204e291c4dd80ed058601ea076ca29031a013c07689bb1f82409a076c9bb009e1d341b180ed07560ce419b808f1f8241948a7816902ca00fc07f80fd0b022a3c29a853709ea1434373848d050e122c03783c90046190c0aa8fe081fb299407e804e81db013c3a6836313763d6c8328337229e299407680fd819a12e428c8a5281db013c3a689bb1eb60cdc832836301da05ac16f80410972329a076c04f0e9a26ec547856714ba0d8c4028f5b070a160429a8307028a0cdc8a78a651f8227542b183611f5e29cc2bf9065094a0dbc19c8e6b024e03b4086815f023e03f40be878b0f221e3c3cb87eb0ff6064406084b91eee294c05d83c50492117422f83cf0a5e1c2c26d40fd809e1d34547856714ba14dc29a858106c63d6c19b914f1f82275419c9065013e02847f08a03091a070425c8fe70a160fb40528a5281931d343034037856e0c4471c40259c7a376c859400781d6001c02780c9054e03641af80250e6604a401c812101a603f401b8fc9009503f601a8f8f1596035201bc0eb004a1ccc00380c90072013c15380d906be04a4090802b052205bc0dc8749003e0e041638329041e15fc06983a5070a0e6442a885b10ba1e5c7b387bd0f6e25bc7bf80370d9a198c04f828522ca19c4011812b04fe04b407e810f01aa041c2e0410f831e05ec0878dd681fb034c06c835f0c0638ec32e844901fa37e4087c2d5021e1af406f412d8c2a051c2a085fb0bd21972095c28f1fae0c3a094c38501de0c5c01580d30376344c00f80df06f6156c38988550f2e3d9c4b380cd19fa012c0b7847712de198c17a82ef0c060fbc060820f08ae0a3a012c3851eb60092090c38506c60adc0c982e081930a9c0644007854e048435688151e0a013c06481f3000e0a040e287330e6a1cac00f40c981920362003c12100560a9c3d886ad10362054782800703e6071413d81291c560b447af4129805e0e9430a816101a504860db82a7070a0a44090804f01b2193c1af802f025203540958b3501be156c389885d0f6e08d4119809f041e0b6c2e0412b86c60e147414129809e0a9c06c812106c604bc0db838505223a0c32788cb10ba1edc3b282350ba2027c0748451094a1a9431884b5019d0486153836307d6069c0c18fc90fee05ac82040a7814e04ec0b2411b8ace39f208cc0ef022b0c5c01540c98c9e013a022c749004900060008a9f008a0052000c0cd002e04548a48c2f023604641b380c90b2217ac00081828237033400b8f630029046608a80cd002e0e1c1b381590fda3aac2b98462822b0e1c2d880cd002e05240a685a50029044e027864d01d100061c390cf0002118a042c085005101ce217804307c9017e19c913700bd005600a8072821700545ed40fd802a1dd207dc015116503be00a8a3681d7005450a40e9802a296a073c0150a3d039600a852081bf005453140d9802a280206ac01513a5034e00a89b8819f0054528406580ca3dca065c36106b6271205ccfdf0c1239a205bcb9b0e722efa04ac095203102c605b8832815f006422380ca804f1c1c3848026815b15fc354409b85360a64523405f865a017a049c06f080502462b1816d01e612fc5e2885510be1f443b38031151101ee038863d002e03342dd86eb0cd616e46ec8107011101c600a831b144d01963438392807711ac0944021802e033400d872d002a006c2e48017019a006c0048cf90c4615347b1836d02e21ccc01083a301ca00ec00184bd01223ecc29a853300ca0514336816880cb01ec160834b04be142c2db84670dfd00ee00b80cd0036002467c86230a9a14f400c80a700ca3ecc84585390075008600d8017019a15347b1836d082a0ce403884bd0042024631180a7015a04ec8a684ac80e3188c2a6853d00e2029c6fb80de80e315341b68623082a14f419c81bc80770db40b886230a7a006416040219bfe037a00dc0910076005c06685810ad216a42de802120123d8c00c801b0a7a0db403887330e52027c25281870c7a28745208a3f148e28f41ad85c48123008400b80cd01261b8c1b6818701221b3400a8a27148a29c44f58a630e7216644b74093802e033401085bd0125025e2de836d1ec2060c21e84f48127034c5eb80758276095c01140718b7a0db4375814700a213d40538188804303ac00b80cd00421bac3718397002e033401086eb0dc60db40b880870076006c10d9067028a162420083230a8a45342514021802e033403a802100e20be427a81470e52021a010c017019a16f41b685230276144411d84f51ec210040104087802a2d7a032c36d0a6a132431f8548806b00540498a268043041c07e8626802f005c0108109006a0e142578f8903e217042998641002e008401a81f103b900d600a80211f82005c522833d063228da010c017006a3e6c01a80dd00ca008404b80e7006a12642b480171456288451489f30e720a8c36083cb10ba286c3b285bb2012021c50f84a5013e182c20b86a4812f00d40108729013e04545108a2914461b04326885d0fd616ec07b8a1e80cb2874010c035002e3e6c010863d0576008601a8e01006a1ccc00b85bb01ba000c0438021021604540324021802e00d404380dd0ad240242c185bb09e6025c01040879ac6202c338810701fa021a010c0350ad2005c10e838b09e605c4010911d1066)) (q (ReplayFast.packedGroup 6 0x40e31880868203105c04340ff883a021a07dc519010d03e6208808681ef103c04340f1881a021a077c40b010d03ae203808681d3107c04340df8836021a05bc10d016d02e631780b881b32d0410c40738be601ca06bc04d07c60f9426f850300061ccc06ac52d000d009e01383bc81a717cc15e40a78826021a04fc439000d02164e7819d148101d64eb819d149100c6069808713c227bc4d287a301ba007401880cd0a32279c253910c80631b0442e87eb0c9a26940438743137e0d4c03a89e7022e00c4295865b13b501d600185650982053c01c827d00ca111c03f40318d8221743f588551ece19344d280dd0e8626fc26680f7022e0f1404f817b010a14ac2978671014e00c473986b913ba1b3465583f100e9034e4f089ef06ee1d0c3d18583134a26fc22291ab0972007429a85370d8221547b380d3019a422c707901081a71b0442a8f67235615944f384b906ee1d0c2bd8de712ce0244739872113b6277c4ee86cd0cc60e2c0ad8285016a2192068c4fb09f2392a067cf471cb2144408240c79c9213f477f40b79cae13f479e40a793ce156c38684da814b160409040978a020052038c5ad210d012e0b48014808f05ac00a404582c6005201ac6590876021a014c4a9010d007e052808680130f14043400781a6007c00380090282029a00fc01f006a033200fc007003e00242f286e30052034c084811d009e03ac02280e902261b0442e87b7012e3db463b80d8808b001c06984af001100d6004801701a500ae39a804e803f007c0038009008e00040258b3501be156c015804f0246036402280d28057052c003c00700e200a2003c0090002012c08c83670056398440280070e661d24027801f06b600d47c287150f82219c074809f1f6e3d8c06c864f1d2500d60048001009604641b38e61100a001c3998035009e08bc42a40a78012027600b80cc811f32ec04e4087810e28f441d80a7011e47241b2914a814f1d340674087907604c44d880cf019a029c399808714aa20ec6d18a2f12ce219c7b5804f0d82037452540a7810e295406680cf107626c46d18a8d145e029c2b3896710ce013c0928a4a815714b400a40a787321cf405b4087819e0ea441d40858d622792031c53f0b51006e7e0801a808b00242a68021002e04247b680a7019900260048045010a03bc069808706ca2a7c8578277227a0334399801f0522001c3688967009e073c0a4866510d6018c3dd81be810f0214023c04701dd021600490cd01a50116022804f01b2002406a808701d60214705801f02921cd471b88ee810b013c14b82110c9e03542b1838d06ba05b40148085015645141b980c110aa0fbc3dc8313027e09c2055d09b0625021e022800918f6034a022c0d501b200240b680ab008a021a056c211052e031a022c02b01de013c0688045019a007c07880f8810f021c055c0ef01b2002406a8047009e0d741c381bb1eca007c2b1829101ae001a031c37f0b9e1c8a004c0d500c602ac3d18009017603a400480d9003e1584025804f015a03fc07d80ea81ff03a406c80a1009e194413180070cba0a846e240ad8246052a004c01f01d2012c00480eb015a013a07dc04f00560d6438a406380c602ae05581bb0f4502ae02287a280c7012c00f857f070203543d1856306c2018c13183850012001c06c808f074e1ccc027832f06623e3c327885508ee1e5c7b386630e3e2c2c0608603102e0bd4077406381aa012c82087a3003e15fc1c080eb029a013c39a811f10ce21ac7b587bb0c921ae407f832900c603bc08a866519560a6c0e780ab026a0fc406640ab823e21ac3dd88690f7e19941c0829b039e04d413a80cd0182063c05583d705f604ec081406381aa410400f804b070215fc3d180eb029a013c08f886710d61eec07f820f0e6a3dac32486b90cca0d842b184770c8a0d941c18e6100c600d415b82dd05c20b6c124853b0da5018e06a804b2082007c3d1814d06ca3984148838301d60e042bf804f023e219c43587bb01fe085439a8f6b0c921ae443687990eca1e3433283610ac611dc323864b0c8a03ec6ef8153020200ac35d814304ea180c0e681d303a2049c1878543057e1ba4031817d013e07d422084a50d45050e075801f0cca03040c7826d01560f5c1188143019e05a4318806d1c8a153c72340ff809e1cd47b586490d7219941b0856302da1d6415980ff005600d415a82cb02a603bc121838302020a441018273018207348a083d681ff19941b28cab05c603fc14d820304e603040e681cf07ae03bc0a18250829b03ac2b180d90246013a0a5c0eb000e40fa0a4c57b01a203320a0c1090b7104f626491988263004c4d8412f809e04b63a18735149104ae2b2827c8253034400982d70029048680285a881f33f2407540d78c9e1cd407c871281a3034c009d099028205a40b2803f01a204f40d881fb01ae01fc0098752823f15fc75f400d8a6a0032087ce1502f6370a086c4f909f6397a083c32d1a0103f629b90f881db13d480440db873e112a027c04f01b627b40768a471376368c18c8a3881db036c4f6804f070e03b42eb8a2881db036c4f6800113aa0e1c027874d1f2e1bb4546836514ca159c501879514b9036e02789bb01fa036c4ea80170e5a033206dc04f01fa03b408681070ace159452e8a650f2a280c1b280da821b03f43a6804e81b7) (ReplayFast.packedGroup 6 0x6840a781a300fa10cc28486ff01e64142026c04d08dd00b62f8802d0df9046e0fc82070229001e08d8006804300840034187830e001a0c2c185000d044e0898006826b04d400341cd9c02001a09fc13f000d05060a0800683971d54003415182a2001a04cc099000d072621a8006838f440400340a5814a001a0e2d055000d006e00d80068387414c003412b8256001a0e0cdbb000d03b6076800680e301c4003400d801a001a07ec0fd000d06fe36a8006837b120400341bb888a001a0dcc343000d06de8328006836b3e5c00341b3951e001a0d8cebb000d06be42c8006835b3a2400341a99b5e001a0d3c865000d06966b180068347422400341a1a012001a0cfcf87000d06662c08006832f160c00341938aca001a0c8c587000d063625b800683031d1c00341798e9a001a0bac5a9000d05c62d3800682df168c003416d8b42001a0abc569000d053e2b38006829b001c21f85830ace0f640da414b8aba1b6a01bc37f06f62c1401b8b068223001c2a385390a820d242a581108253120c86841118b5246ac0c340f38bde17dc37f40d18a12007a065c14b000d03260148000803f10dc00f40a3a356001a050c819001e4092047c15f225101f62fc83e680f70da404780370e1206ba014c029009d018e33590d90802437c2dc401d800e173400e806300f6286c519804f000e1d340008e6b000e19343ca853113ea21541b282a71ece084c8578a091476047c4ef407b80c6013c003874d068601ec850905d09ce01f40508a2b01e6299a050c179017605ec39a8dd480fb001c3a690a109ce018c03d905d0d7239ac1489065094a0d0c02780010ac205e4050807d03961cd46f082011d7902860038343009e1d34000880506ca02ec273865d1b5a38ac39a869280c705c400380c9009e00743a6800113be0d840038faf1eb628ec1c2871514110076003874d02ae018c00e8a670146279c02780070e9a0004050836307560e141b08715142102860318a2306b2028c4f3801d14ce013c003874d0002158438a864d0e6a28446038b1910ba217c73589fd0f6e1d9c14880a10299028e031801d000e1d340bc800115b61bb40648a670196013c39a8c0710aa3d9c4b380d080c7001c3a680a30192018c00a40d1819a16ac247848d0251028e00a80d106c6007417580070e9a05e48328f9700f6028c19c83850d8e1b0c06d8daf0a6a044440e848b0292203c380801f1a1e02c40a782f1020d0446003874d1b5e14cc29a807b022203ec0664111829e05b4088816521be05a20b6c6f30cd2142a03ec07d1409044638083b90a12190c14f8fb9003d036e2e9800681a30054003874d00c710d403140ad83da082c0ff85bf1c79018e03d80070e9a018c2668179000200246d785350a6614e403380ad06ca3e5c11483390bee17fc12f80b121fe0602056c1790176139c32e8dc9062e136203dc0070e9a174c2ea40538a1e001a00ec1bb003a001c2c28ac7062e288a00ec09f019a001c3a6801c8057001c00ec43501f500060298a21003a28fc00081bb14bd00060298a21003a28fc06889cd06c600044f280070afe00ac3a68e6b07560a44027838520ca283c2528ebf0cca219c1858f6b0c5e43aa00ec39900a628840008007003a3f0400a4053802a014c51f800113ca001c03d819d1399014e0568a5f000e1d3406d90a100a5036e0278735000e380400089e507020b0c0b789fb0176139c32e8dd5044a070c75e40ad800e0d0c029c3171461000600a800701b628fc00080c9144100060038da31462036c51f80ad14be2a7c0668001139a158c1b08587158e295c029804e81b7001c00a8da3063228c2062c3a9000d02b6056828b13f502b60038395064202744e6816d06c2368c5188de30182031451f83b11f5e198c51082b50222283c056804e818b088400383951bc60e64308865d0a4a1d1c3af80da80f73f0403d401980320222010cfc10041028e062800702ea028c172865f008d05d6062800702ea028e051874d236905d668f80c583be001c1d080c482e305c400340d19b7e001a063c0d1018d04164138104821b04340ba80f71e1906260c4804e8317122403c41898c9a00720c3c7330b4613da0c1c18301ee03a46c841858b02439430b81d48307367407c8f3882ff05fc6c481011b3905fe04380e91e3905f60be8d9101d636220bec08701f23c320bac10d1e3905ce0b98f1b01fe36320b9c0a7010e366a0b8c74d04b9043608080eb1e71025e04b8006815726f400387470155042608681010211058e0d484fd09f239520b0c1611bda04046f9416181d603dc6f740998b0641fc04c903482bb001c14985810fb61cba0acc4b9000d0556346800682a716ac00341518b023e4a0a6c357046a0b340be40538d7a1cd402941138b0215942d484c1235e13a42fe86f1008e13c40a640cf8226033a0a6c3e30f3e19fc023414b89720fd4219414986c63c92047c38b011d050e01481030d49043e0f3810e8283144421380ec827f126c8d541358b0204cc211800d0a1904c600e8009010b02144f341239c3e05ec6e34121816e0476081804e823313f46d84117822e03bc0758f18822f3c3c0538f32822b3a640758e8a80c714dc03140dd81ba001a089c4fb09f2398a086cef301d63be2084c0f71ddd026e04d8a0a820b101431940e7880a039a043c419010d))) (q (q (ReplayFast.packedGroup 6 0xbc01b8483008a00d401d83ff025600cc3978027031605bc37c403b83be207c05081e8806700bc01a81df091a120c095803b0eae1cbc6e88e251d6237d47ab8e5d01c206ac02a82d30065011601b811d1e3a187400a816909163c84017818b00f212840ab816f013e002c7938719025e00744eb4037806e003c07f8f16806f003c08e802f006e0114095872f007900de007811d006e0116050803c806f14dc007811d005e00dc01ec0ff1e9500de39780d300c9003e08e802f1b1236745fe85f3006e0f7c1f18193001e206413e8483034100de2f98bfd005e065c0c6843f02aa01241f28151101e127a01ac067032e120c7fc4027831a120c250812b0eae0112012c0251b2a03bc6cd402581fe03e479b401f863a25ba008c01f004a00d400883911fc9004601380251092030c0c0803d002203343778cf30241006600c84f909f6394200cc25b1c9900460bc865d006a008400f8019004e0094000818100ea00f40b7816d0192191439980030a2246646f286cd0de205942a28085007e00242ac80bf06d2004402b8371070200da008c13d009e01d406480c30c8a016405a84590cc61a841cd801080b341d47dc845880af20dc41c8f670fd208e438f403d806a018c0668019004a059432e8021004e05bc0b6801f02f2060439980750af6013c01f80c90c8a437c674806d007a040c18786630d9a1a7438d403d853e45c432b90b9007303ec0424025803e0234012801f00d6009c00c816d1092030c0bc818100723f2409b8f811fa21bbc0798657053e02cc0208cf3055e022a01cc025003e009c00c816d02f20604399865d00420fcc2ed80c3000633cc0588ca7007a010403a804f000202f408181150072472c17e8303042e0d2c127811b021100e60818cf3024e197432280030116043c1488241049e0abc0a18245071620dc41c834b0f2e3dac18080f30dfe195c35c829f0182180c8098ad4804b007c1f985db018619740bc8113006a348c010806319e6329c0128041009e0004042800902063a2c0f38ecc806b023400f4027803e030c1f48093000a023200cc01f0032030c04980270119006600f85db0031007e0238851003e33cc01a401f82de05b402388510e66000c025801f091a015a00fc04710a2030c3228039003e0a7c3d7405799e6007a01cc03903150136196805e8033006407a81c48087013c3268000807b01ac36e8088802327840a589c8801b05dc130400580860134002800d020100160268043000a003631780ca800b0134317803d000a03f40218027038e054c00681c300c2018c008808921be004c0c29019008206dc04280c91c3a015c03f86f109ae3c62026c03d000a03f40218027038e013402c8f150196032202cc03d000a03f40218027038e054c0e1806100b210a486f8013036e1bdc0648e1d1e32135c0424059833200f40028153001a0162026c199007a00140218153001a0134065842900b31bd4285404d807a0014021808921be01040e180fd004e071c0068063030a004c03081b70192015c0f3804d1c2500f60218061033201ac8a6806f010201b42889199213214d40ba803d0c1a058472b8f0b031e279c26986f11e7500f608081f51d950016038803f02ca348c01e81a50106018c020804300c2001428290e50a120164039807d00fe1354042808f82f21c0203fc201034a3c7c0918ecd05e6271a03ec20103ce3852039c1a500fe01cc70181011c1101ce03e817b00e501fe6de81011b6d01f6733810b1cd901ce882810109aa3adc1798aec80b3066430e812901ba2ad431c802d030e05e4199805917ee0ac2002c03f007a069404180630082010c0308005045a01cc03e8e051b7239a426a817b15da0bcc02d8ea080fb020c01f8063000a08b403e81e71c2101f60218061010600f4020803f00c6348c002822d00e6069426a805d010a05e405240739d0e079c7654005807e00f40418041008613cc002810104023a1a002cf0b022a388c6e682cd09aa00143bf880301c901c602180890862032a030c1990326068c260867d0cfe072c04780888087066402181a30cfa04ca021c04300e61804030807080e701cc186804300fe3a6403e808900da07d4734407d83320c34039807f1d32010c2798081085a06ec09a8027001a01c402b865f02be051c74d86170bba1a3c74f8e05017201f203fc073061a010c10080af011201b403f40af840201cc0cc830d010210b409a800d028e185c03fc1e71da901f626b810501cd006600c80df00f9006600c80ef014e3c2a00cc07f1e290046008801880ff03ac797407d81ee0404784404d89aa0212014c0af00fd009e0d081a3004e01340068199005200d40af850d00de032c86f407580ea27ba014c1530dea03b4013815f0342053c0d1804d1a0e33ca013c153022e1bdc01381a302d606840a7807d036e070c0d18d23010a06840a78001019600a4004805704023c52013c1170bee03c40b581651a4616e40d0814f0a76010416c813b036e070435b865d0186009c1298671072d045e078816b02ca06840a781a300fa0664006819502a60b9408b80410dfe142448a411783321bd42fa850a81e305ac0d0814f0332054c00680f10dea142c2148cf281e3068c0d0814f22d206dc0b58d2302ca01f40e181cf010a1bfc250811709ae134c70d8e1d01e2387a0e7c16b02ca) (ReplayFast.packedGroup 5 0x57406a80a08043003404b4019831a012a007c00d0506013a005c15f000500160b480038006020c002800b086210bc2d786f5038605040668163003203740008455001e009a005c0dd0015007e0ac81a6803b003403a801f009d002e002800b0d9a060400e8733001a0084066809d009e01d42bd8029003f0624018801f139100a60008e73024a219a010c13f0005002e00181650106007400681410dfe033404e822b0016109c01080dd0052022c1578189041621148b481eb034d00a642090e500a216cc87440218066000a005c0b704020832001c00300de184a001c00500061bd4001800502ca00fc87a80dd154a004400e800d0a220c3c066809d003204c401a8279041a060437b804300ea033c00582cf0da2286a001c16501ba00140088733000600fc01481df004201b4021820a80530374002801100860432010c19707c200a41f1401d81ba3f940c88463065a00740ab8021187900768668191120230ac00682af02ca3f9404a8463002607ec02681d9019a00143fa86f50039001601b8ab902a605640cb800d000a03340e681af007100de01d81a902a6059401e800d02ca054c1578005019a1e14245801d00ba00da01ec15921be3ee4037902880773f9403490cd18560034157815302ca437c21880378e0608ac045401d801a0abc063839b0135001600281b307d20f72006c179001a033404e819701ba07240d7801d01f6273a006c00d01b605e401690c1001a05e40d9853501b6016c0ed400d81b6003400283e902f206cc29a919902be051401b87030d560224419804100760d940da8337020e0b7c8a8403b801a037401b8179000a0fa40d9853523320514044804121b219740a484e7015900de00283e90332064c26081b103c218a40af84ea801b05a40b580dd001a036c047875701a100360b48145006e06640c984c1001a078a01bc5390222068201ac1930146037425340338326028a013c02709f20462013cdb309f6373a007d049013100264eb86d1138d001e00780f9001e001c00480ff1e61003e00380091b2203bc6cc4009800e060c0be818d01a6011a003c00700120f0c0bf40098066001c004861d004e0f0c007802f0e66000c0c5804a806706a4004c007010e009c0b7819302ae001c1e1800f1b4a00040278009139e00743a18a40804f001c01380a71b31009e0438006801f053c0c68e7c800f00bc08e800f0066009c0a78197031a10fc0aa800700920354399803d0be61874714842101ae09f42618309093e01e4066814d0cc609540b386f5009e025c055830f0db21a7c06c857b10c61c82013c11d004e00ce6a08d110be6089a013c00f023a)) (q (ReplayFast.packedGroup 4 0x743cb86630d9a02a400281270c0603040068701005a18e2006c15902de004401785128017065c004800301ba0004027815302e2070c2af8733139219341e0836110aa1e5c00580cd000a004c09389e108ee038c301400b832e054c39980030386272406e8001009e00241e088551ece067c520857b1bce259c0488a0b145a287403d82b7000a02ec65281390ce2008c0ad80fa8013000c0108a490042000c0298a41013e03340c0802a8007037400a80030026013c06e80010d8221547b38743002a000c86680cd1f92002418c8a3b1bce2822004c0c50007037400a80070006002404f8181019a014c01589ce8013000c4eb804f01ba000436088551ece26fc2bf874306ea25bc00a864d0f2e21743b283550abe11dc331811f1386002c00480cd037e013c06e80010d8221743b287430c9a0a940a1400b92de1b34027857f06ea0374000838b1fee001417e8817054a050c060801e80070e64027819d006206740c0809f0372013c06e80010e86005400281ad038212940de89db08d2066c33181c9000640a2003c00d0036073406e81570146001c0058e310349006600c838106ea292200cc9e106ee27ba001c1810dc201e400140078022139c00340038032000c0464019803200940b9802700523d3407f8d9e805303a406f8d9a804f) (q (ReplayFast.packedGroup 2 0x19341e0836110aa217432d81590f2e3d9c3b28a0b0e3e1c844b38fc90d9a198c51689e107163fdc00282fd102e03040a182911f96003a008c0090e2e000c1bd8077003100360048717025d001e06680090006004c4f0857f01ba000400389c90ac2002c0ac871700320444027812d0c9a0f041b0885508ee) (ReplayFast.packedGroup 0 0x1080dd002a0034004800301ba0004027800b000e15ec00b89c90022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31254 : (runProg 6 (evenMask 217) (s31254,get4 s31254 0) p31254).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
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
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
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
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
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
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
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
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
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
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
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
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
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
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [12] 0 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [12] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [12] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [12] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 51] [12] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 53] [12] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 57] [12] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h20 h28 h44 h62 h72 h80 h84 h92 h103 h108 h120 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u44 (R u28 (R u16 Z584 16) 28) 44)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s31254 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3725,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u28 (R u20 Z1004 20) 28),(R (R Z4808 u8 8) u72 72),(R u28 (R u20 Z1004 20) 28),(R u28 (R u20 Z1004 20) 28)⟩,⟨(R u103 Z1809 103),Z6016,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2558 113),Z7203,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z176,(R (R Z3984 u8 8) u72 72),Z176,Z176⟩,⟨Z1181,(R (R Z4917 u12 12) u120 120),Z1181,Z1181⟩,⟨Z1976,Z6248,Z1976,Z1976⟩,⟨Z2843,Z7509,Z2843,Z2843⟩⟩,⟨⟨Z489,Z4212,Z489,Z489⟩,⟨Z1402,(R Z5218 u120 120),Z1402,Z1402⟩,⟨Z2215,Z6490,Z2215,Z2215⟩,⟨(R u124 (R (R Z3103 u92 92) u108 108) 124),Z7662,(R u124 (R (R Z3103 u92 92) u108 108) 124),(R u124 (R (R Z3103 u92 92) u108 108) 124)⟩⟩,⟨⟨Z715,(R Z4608 u120 120),Z715,Z715⟩,⟨(R u29 Z1569 29),Z5658,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2409 109),Z6828,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3793,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1095,(R (R Z4829 u8 8) u72 72),Z1095,Z1095⟩,⟨Z1847,Z6064,Z1847,Z1847⟩,⟨(R u113 Z2612 113),Z7252,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z267,(R (R Z4012 u8 8) u72 72),Z267,Z267⟩,⟨(R u20 Z1214 20),(R (R Z4987 u12 12) u120 120),(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨(R u103 Z2028 103),Z6366,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z2864,Z7537,Z2864,Z2864⟩⟩,⟨⟨Z509,Z4343,Z509,Z509⟩,⟨(R u29 Z1470 29),Z5433,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R (R u44 (R Z2265 u12 12) 44) u60 60),Z6580,(R (R u44 (R Z2265 u12 12) 44) u60 60),(R (R u44 (R Z2265 u12 12) 44) u60 60)⟩,⟨(R Z3235 u61 61),Z7759,(R Z3235 u61 61),(R Z3235 u61 61)⟩⟩,⟨⟨(R u16 Z787 16),(R Z4720 u120 120),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u16 Z1626 16),Z5732,(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨Z2469,Z6875,Z2469,Z2469⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3848,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1125,(R (R Z4852 u8 8) u72 72),Z1125,Z1125⟩,⟨(R u109 Z1905 109),Z6122,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2713 113),Z7318,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z300,(R (R Z4046 u8 8) u72 72),Z300,Z300⟩,⟨Z1304,(R Z5024 u12 12),Z1304,Z1304⟩,⟨(R u109 Z2110 109),Z6412,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z2975 124),Z7563,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z545,Z4422,Z545,Z545⟩,⟨(R u93 Z1494 93),Z5531,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2320 109),Z6656,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u62 Z3278 62),Z7789,(R u62 Z3278 62),(R u62 Z3278 62)⟩⟩,⟨⟨Z927,(R (R Z4753 u8 8) u72 72),Z927,Z927⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5797,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2507 113),Z6958,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3585⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3879,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1147,(R (R Z4883 u8 8) u72 72),Z1147,Z1147⟩,⟨Z1949,Z6193,Z1949,Z1949⟩,⟨(R (R Z2786 u120 120) u126 126),Z7390,(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨(R u1 Z408 1),Z4134,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1355 u92 92),(R Z5111 u120 120),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2179,Z6458,Z2179,Z2179⟩,⟨(R u124 Z3030 124),Z7618,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),Z4527,(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨(R u62 (R u29 Z1510 29) 62),(R Z5604 u120 120),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u45 Z2338 45),Z6793,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3328⟩,⟨⟨(R Z986 u84 84),(R (R Z4773 u8 8) u72 72),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1760,Z5976,Z1760,Z1760⟩,⟨(R u49 Z2524 49),Z7086,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3730,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u20 Z1008 20),(R (R Z4814 u8 8) u72 72),(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1822,Z6024,Z1822,Z1822⟩,⟨(R u49 Z2578 49),Z7209,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),(R (R Z3994 u8 8) u72 72),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1195,(R Z4926 u12 12),Z1195,Z1195⟩,⟨(R u103 Z2008 103),Z6276,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z2848,Z7523,Z2848,Z2848⟩⟩,⟨⟨Z497,Z4234,Z497,Z497⟩,⟨(R Z1407 u92 92),Z5251,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨Z2235,Z6540,Z2235,Z2235⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7733,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z721 u80 80),(R Z4658 u120 120),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1583 93),Z5665,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6843,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3430⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3799,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1108,(R (R (R Z4834 u8 8) u72 72) u120 120),Z1108,Z1108⟩,⟨Z1854,Z6072,Z1854,Z1854⟩,⟨(R u113 Z2616 113),Z7285,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z282,(R (R Z4023 u8 8) u72 72),Z282,Z282⟩,⟨(R (R Z1248 u72 72) u84 84),(R (R Z4998 u12 12) u120 120),(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨Z2042,Z6377,Z2042,Z2042⟩,⟨(R u49 Z2895 49),Z7542,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z525,(R Z4355 u120 120),Z525,Z525⟩,⟨(R u29 Z1477 29),Z5438,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2299 45),Z6588,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3258,Z7763,Z3258,Z3258⟩⟩,⟨⟨(R u16 (R (R Z803 u8 8) u12 12) 16),(R (R (R Z4737 u8 8) u12 12) u72 72),(R u16 (R (R Z803 u8 8) u12 12) 16),(R u16 (R (R Z803 u8 8) u12 12) 16)⟩,⟨(R Z1654 u92 92),(R Z5739 u120 120),(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨(R (R Z2484 u80 80) u108 108),Z6882,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3855,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1133,(R (R Z4858 u8 8) u72 72),Z1133,Z1133⟩,⟨Z1924,Z6140,Z1924,Z1924⟩,⟨(R u62 Z2742 62),Z7334,(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨(R (R Z324 u8 8) u39 39),(R Z4054 u12 12),(R (R Z324 u8 8) u39 39),(R (R Z324 u8 8) u39 39)⟩,⟨Z1315,(R (R Z5038 u12 12) u120 120),Z1315,Z1315⟩,⟨(R u109 Z2122 109),Z6420,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z2988 124),Z7577,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z550,Z4450,Z550,Z550⟩,⟨(R u93 Z1498 93),Z5544,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2324 109),Z6668,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u124 Z3297 124),Z7795,(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨(R Z933 u84 84),(R (R Z4757 u8 8) u72 72),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1734,(R Z5843 u120 120),Z1734,Z1734⟩,⟨(R u113 Z2511 113),Z6996,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3883,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1155,(R (R Z4889 u8 8) u72 72),Z1155,Z1155⟩,⟨Z1962,Z6212,Z1962,Z1962⟩,⟨(R Z2810 u39 39),Z7492,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u65 Z447 65),Z4155,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1359 u92 92),(R Z5123 u120 120),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R Z2184 u108 108),Z6470,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u124 Z3034 124),Z7627,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R (R (R Z616 u80 80) u92 92) u108 108),(R Z4538 u120 120),(R (R (R Z616 u80 80) u92 92) u108 108),(R (R (R Z616 u80 80) u92 92) u108 108)⟩,⟨(R u93 Z1531 93),Z5618,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2359 109),Z6802,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3351⟩,⟨⟨(R u20 Z992 20),(R (R Z4778 u8 8) u72 72),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1765,Z5984,Z1765,Z1765⟩,⟨(R u49 Z2530 49),Z7093,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3737,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u29 Z1044 29),(R (R Z4819 u8 8) u72 72),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u44 Z1827 44),Z6036,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u49 Z2588 49),Z7218,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z194,(R (R Z4000 u8 8) u72 72),Z194,Z194⟩,⟨Z1201,(R (R Z4933 u12 12) u120 120),Z1201,Z1201⟩,⟨(R u103 Z2016 103),Z6350,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2853,Z7528,Z2853,Z2853⟩⟩,⟨⟨Z501,Z4251,Z501,Z501⟩,⟨(R Z1411 u92 92),Z5272,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R Z2239 u108 108),Z6552,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u62 (R Z3181 u61 61) 62),Z7739,(R u62 (R Z3181 u61 61) 62),(R u62 (R Z3181 u61 61) 62)⟩⟩,⟨⟨Z750,(R Z4679 u120 120),Z750,Z750⟩,⟨(R u93 Z1593 93),Z5671,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6851,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3455⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3818,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1116,(R (R Z4840 u8 8) u72 72),Z1116,Z1116⟩,⟨Z1863,Z6084,Z1863,Z1863⟩,⟨(R u20 Z2647 20),Z7308,(R u20 Z2647 20),(R u20 Z2647 20)⟩⟩,⟨⟨Z292,(R (R Z4028 u8 8) u72 72),Z292,Z292⟩,⟨(R (R (R Z1253 u72 72) u84 84) u120 120),(R (R Z5008 u12 12) u120 120),(R (R (R Z1253 u72 72) u84 84) u120 120),(R (R (R Z1253 u72 72) u84 84) u120 120)⟩,⟨(R (R Z2053 u8 8) u39 39),Z6384,(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨(R u113 Z2933 113),Z7552,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z535 u12 12),Z4370,(R Z535 u12 12),(R Z535 u12 12)⟩,⟨(R u93 Z1486 93),Z5468,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R u45 Z2312 45) u61 61),Z6608,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3263,Z7771,Z3263,Z3263⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z4741 u8 8) u12 12) u72 72),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1658 u80 80) u92 92),Z5754,(R (R Z1658 u80 80) u92 92),(R (R Z1658 u80 80) u92 92)⟩,⟨(R u49 Z2491 49),Z6923,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3508⟩⟩,⟨⟨⟨Z87,Z3866,Z87,Z87⟩,⟨Z1137,(R (R Z4863 u8 8) u72 72),Z1137,Z1137⟩,⟨Z1935,Z6152,Z1935,Z1935⟩,⟨Z2750,Z7360,Z2750,Z2750⟩⟩,⟨⟨(R u103 Z341 103),(R Z4079 u12 12),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u28 Z1323 28),(R (R Z5047 u12 12) u120 120),(R u28 Z1323 28),(R u28 Z1323 28)⟩,⟨(R u44 Z2139 44),Z6432,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨Z3018,Z7594,Z3018,Z3018⟩⟩,⟨⟨Z557,Z4467,Z557,Z557⟩,⟨(R u29 Z1502 29),Z5591,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2329,Z6680,Z2329,Z2329⟩,⟨Z3317,Z7810,Z3317,Z3317⟩⟩,⟨⟨(R u20 Z942 20),(R (R Z4762 u8 8) u72 72),(R u20 Z942 20),(R u20 Z942 20)⟩,⟨Z1749,Z5954,Z1749,Z1749⟩,⟨(R u113 Z2515 113),Z7022,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R (R Z3974 u8 8) u12 12) u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1169,(R (R Z4897 u8 8) u72 72),Z1169,Z1169⟩,⟨Z1968,Z6220,Z1968,Z1968⟩,⟨(R u103 Z2829 103),Z7498,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z476,(R Z4175 u120 120),Z476,Z476⟩,⟨(R u28 Z1368 28),Z5148,(R u28 Z1368 28),(R u28 Z1368 28)⟩,⟨(R Z2188 u108 108),Z6476,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u124 Z3079 124),Z7644,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4555,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1554 29),Z5637,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R Z2381 u126 126),Z6810,(R Z2381 u126 126),(R Z2381 u126 126)⟩,Z3373⟩,⟨⟨(R u20 Z996 20),(R (R Z4799 u8 8) u72 72),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1789,Z5996,Z1789,Z1789⟩,⟨(R u113 Z2550 113),Z7136,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3763,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u93 Z1076 93),(R (R Z4825 u8 8) u72 72),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u44 Z1833 44),Z6052,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u113 Z2602 113),Z7233,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4006 u8 8) u72 72),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u20 Z1206 20),(R Z4974 u12 12),(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨(R u103 Z2024 103),Z6356,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2859,Z7533,Z2859,Z2859⟩⟩,⟨⟨Z505,Z4322,Z505,Z505⟩,⟨(R u28 (R u20 Z1418 20) 28),Z5298,(R u28 (R u20 Z1418 20) 28),(R u28 (R u20 Z1418 20) 28)⟩,⟨(R u44 Z2244 44),Z6564,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3216,Z7745,Z3216,Z3216⟩⟩,⟨⟨(R Z774 u80 80),(R Z4696 u120 120),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1606,(R Z5698 u120 120),Z1606,Z1606⟩,⟨(R u16 Z2445 16),Z6858,(R u16 Z2445 16),(R u16 Z2445 16)⟩,Z3465⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3827,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1120,(R (R (R Z4845 u8 8) u72 72) u120 120),Z1120,Z1120⟩,⟨(R Z1869 u108 108),Z6108,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R (R Z2677 u84 84) u120 120),Z7314,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨(R Z296 u72 72),(R (R Z4032 u8 8) u72 72),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u93 Z1286 93),(R Z5016 u12 12),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u103 Z2061 103),Z6400,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2946,Z7558,Z2946,Z2946⟩⟩,⟨⟨Z541,Z4398,Z541,Z541⟩,⟨(R u93 Z1490 93),(R Z5490 u120 120),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2316 109),Z6620,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u62 Z3268 62),Z7782,(R u62 Z3268 62),(R u62 Z3268 62)⟩⟩,⟨⟨(R u20 Z894 20),(R (R (R Z4746 u8 8) u12 12) u72 72),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5774,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2499 49),Z6950,(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3536⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3875,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1143,(R (R Z4870 u8 8) u72 72),Z1143,Z1143⟩,⟨Z1943,Z6180,Z1943,Z1943⟩,⟨(R (R Z2782 u120 120) u126 126),Z7367,(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨(R u103 Z345 103),(R Z4104 u12 12),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1342,Z5092,Z1342,Z1342⟩,⟨Z2156,Z6444,Z2156,Z2156⟩,⟨(R Z3024 u60 60),Z7602,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨Z562,Z4494,Z562,Z562⟩,⟨(R u29 Z1506 29),Z5598,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2334 45),Z6688,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3323,Z7835,Z3323,Z3323⟩⟩,⟨⟨Z980,(R (R Z4769 u8 8) u72 72),Z980,Z980⟩,⟨Z1755,Z5964,Z1755,Z1755⟩,⟨(R u113 Z2519 113),Z7054,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z3979 u8 8) u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1173,(R Z4909 u12 12),Z1173,Z1173⟩,⟨Z1972,Z6240,Z1972,Z1972⟩,⟨(R u103 Z2833 103),Z7503,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R Z483 u12 12),Z4198,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1380,Z5177,Z1380,Z1380⟩,⟨(R u44 Z2197 44),Z6482,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u124 (R Z3099 u108 108) 124),Z7654,(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨Z671,Z4593,Z671,Z671⟩,⟨(R u29 Z1564 29),Z5653,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2386 45),Z6817,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3382⟩,⟨⟨(R u28 (R u20 Z1000 20) 28),(R (R Z4803 u8 8) u72 72),(R u28 (R u20 Z1000 20) 28),(R u28 (R u20 Z1000 20) 28)⟩,⟨(R u103 Z1798 103),Z6008,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2554 113),Z7174,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3726,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u20 Z1005 20),(R (R (R Z4809 u8 8) u72 72) u120 120),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1815,Z6018,Z1815,Z1815⟩,⟨Z2575,Z7205,Z2575,Z2575⟩⟩,⟨⟨Z182,(R (R Z3990 u8 8) u72 72),Z182,Z182⟩,⟨Z1184,(R Z4922 u12 12),Z1184,Z1184⟩,⟨(R u103 Z2004 103),Z6256,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2844,Z7510,Z2844,Z2844⟩⟩,⟨⟨Z491,Z4215,Z491,Z491⟩,⟨Z1403,Z5221,Z1403,Z1403⟩,⟨Z2229,Z6534,Z2229,Z2229⟩,⟨(R u124 (R (R Z3104 u92 92) u108 108) 124),Z7678,(R u124 (R (R Z3104 u92 92) u108 108) 124),(R u124 (R (R Z3104 u92 92) u108 108) 124)⟩⟩,⟨⟨(R Z718 u80 80),Z4619,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1580 93),(R Z5659 u120 120),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6839,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3420⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3794,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1098,(R (R Z4831 u8 8) u72 72),Z1098,Z1098⟩,⟨Z1848,Z6066,Z1848,Z1848⟩,⟨(R u113 Z2613 113),Z7259,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z269 u8 8),(R (R Z4014 u8 8) u72 72),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1216,(R Z4992 u12 12),Z1216,Z1216⟩,⟨(R u103 Z2029 103),Z6368,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2865,Z7538,Z2865,Z2865⟩⟩,⟨⟨Z510,Z4347,Z510,Z510⟩,⟨(R u29 Z1471 29),Z5434,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R (R u44 (R Z2266 u12 12) 44) u60 60),Z6582,(R (R u44 (R Z2266 u12 12) 44) u60 60),(R (R u44 (R Z2266 u12 12) 44) u60 60)⟩,⟨(R Z3237 u61 61),Z7760,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R u16 Z793 16),(R (R (R Z4733 u8 8) u12 12) u72 72),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨Z1641,Z5733,Z1641,Z1641⟩,⟨Z2475,Z6876,Z2475,Z2475⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3849,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1127,(R (R Z4853 u8 8) u72 72),Z1127,Z1127⟩,⟨(R u109 Z1906 109),Z6124,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2731,Z7319,Z2731,Z2731⟩⟩,⟨⟨(R Z321 u8 8),(R (R Z4047 u8 8) u72 72),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1307,(R (R Z5025 u12 12) u120 120),Z1307,Z1307⟩,⟨(R u109 Z2115 109),Z6414,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 Z2976 124),Z7565,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z546,Z4426,Z546,Z546⟩,⟨(R u93 Z1495 93),Z5533,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2321 109),Z6658,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u62 Z3279 62),Z7790,(R u62 Z3279 62),(R u62 Z3279 62)⟩⟩,⟨⟨(R Z930 u84 84),(R (R Z4754 u8 8) u72 72),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1712,(R Z5798 u120 120),Z1712,Z1712⟩,⟨(R u113 Z2508 113),Z6965,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3880,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1148,(R (R Z4884 u8 8) u72 72),Z1148,Z1148⟩,⟨Z1950,Z6200,Z1950,Z1950⟩,⟨Z2787,Z7395,Z2787,Z2787⟩⟩,⟨⟨(R u65 Z434 65),Z4147,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1356 u92 92),Z5114,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2180,Z6460,Z2180,Z2180⟩,⟨(R u124 Z3031 124),Z7624,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4531,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u93 Z1527 93),Z5610,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u62 (R u45 Z2339 45) 62),Z6798,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,Z3331⟩,⟨⟨Z988,(R (R Z4774 u8 8) u72 72),Z988,Z988⟩,⟨Z1761,Z5978,Z1761,Z1761⟩,⟨(R u49 Z2525 49),Z7087,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3732,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u28 (R u20 Z1009 20) 28),(R (R Z4815 u8 8) u72 72),(R u28 (R u20 Z1009 20) 28),(R u28 (R u20 Z1009 20) 28)⟩,⟨(R u44 Z1823 44),Z6026,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u49 Z2579 49),Z7211,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z191 u84 84),(R (R Z3996 u8 8) u72 72),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1196,(R Z4928 u12 12),Z1196,Z1196⟩,⟨(R u103 Z2009 103),Z6280,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2849,Z7525,Z2849,Z2849⟩⟩,⟨⟨Z498,Z4236,Z498,Z498⟩,⟨(R Z1408 u92 92),Z5252,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R Z2236 u108 108),Z6546,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u62 Z3169 62),Z7735,(R u62 Z3169 62),(R u62 Z3169 62)⟩⟩,⟨⟨Z722,(R Z4659 u120 120),Z722,Z722⟩,⟨(R u93 Z1590 93),Z5666,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2420 109),Z6845,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3811,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1109,(R (R Z4837 u8 8) u72 72),Z1109,Z1109⟩,⟨Z1856,Z6078,Z1856,Z1856⟩,⟨(R u113 Z2617 113),Z7286,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z283,(R (R Z4024 u8 8) u72 72),Z283,Z283⟩,⟨(R (R (R Z1250 u72 72) u84 84) u120 120),(R Z5003 u12 12),(R (R (R Z1250 u72 72) u84 84) u120 120),(R (R (R Z1250 u72 72) u84 84) u120 120)⟩,⟨Z2044,Z6378,Z2044,Z2044⟩,⟨(R u113 Z2921 113),Z7543,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z531,(R Z4356 u120 120),Z531,Z531⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z5439 u120 120),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u45 Z2303 45),Z6592,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3259,Z7765,Z3259,Z3259⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z4738 u8 8) u12 12) u72 72),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1655 u80 80) u92 92),Z5742,(R (R Z1655 u80 80) u92 92),(R (R Z1655 u80 80) u92 92)⟩,⟨(R (R Z2486 u80 80) u108 108),Z6887,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3856,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1134,(R (R Z4859 u8 8) u72 72),Z1134,Z1134⟩,⟨Z1925,Z6146,Z1925,Z1925⟩,⟨(R u62 Z2745 62),Z7341,(R u62 Z2745 62),(R u62 Z2745 62)⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),(R Z4056 u12 12),(R (R Z325 u8 8) u39 39),(R (R Z325 u8 8) u39 39)⟩,⟨Z1317,(R Z5042 u12 12),Z1317,Z1317⟩,⟨Z2133,Z6426,Z2133,Z2133⟩,⟨(R Z2997 u126 126),Z7588,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z551,(R Z4454 u120 120),Z551,Z551⟩,⟨(R u93 Z1499 93),(R Z5555 u120 120),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2325 109),Z6672,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3300,Z7803,Z3300,Z3300⟩⟩,⟨⟨Z934,(R (R Z4758 u8 8) u72 72),Z934,Z934⟩,⟨Z1735,(R Z5849 u120 120),Z1735,Z1735⟩,⟨(R u113 Z2512 113),Z7000,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3884,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1158,(R (R (R Z4890 u8 8) u72 72) u120 120),Z1158,Z1158⟩,⟨Z1963,Z6214,Z1963,Z1963⟩,⟨(R Z2813 u39 39),Z7493,(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨Z455,Z4163,Z455,Z455⟩,⟨Z1360,Z5128,Z1360,Z1360⟩,⟨(R Z2185 u108 108),Z6472,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u124 Z3035 124),Z7629,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R (R (R Z617 u80 80) u92 92) u108 108),(R Z4539 u120 120),(R (R (R Z617 u80 80) u92 92) u108 108),(R (R (R Z617 u80 80) u92 92) u108 108)⟩,⟨(R u93 Z1532 93),(R Z5621 u120 120),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2360 109),Z6803,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3352⟩,⟨⟨(R u20 Z993 20),(R (R Z4779 u8 8) u72 72),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R Z1786 u39 39),Z5990,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2531 49),Z7094,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3738,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u29 Z1051 29),(R (R Z4820 u8 8) u72 72),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u44 Z1829 44),Z6046,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u49 Z2589 49),Z7219,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4002 u8 8) u72 72),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u20 Z1202 20),(R Z4956 u12 12),(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R u103 Z2019 103),Z6352,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2854,Z7529,Z2854,Z2854⟩⟩,⟨⟨Z502,Z4314,Z502,Z502⟩,⟨Z1412,Z5278,Z1412,Z1412⟩,⟨(R Z2240 u108 108),Z6554,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u62 (R Z3182 u61 61) 62),Z7740,(R u62 (R Z3182 u61 61) 62),(R u62 (R Z3182 u61 61) 62)⟩⟩,⟨⟨(R Z771 u80 80),Z4691,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1594 93),(R Z5689 u120 120),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2424 109),Z6853,(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3456⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3823,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1117,(R (R Z4842 u8 8) u72 72),Z1117,Z1117⟩,⟨(R Z1865 u108 108),Z6088,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R Z2649 u60 60),Z7310,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z293,(R (R Z4029 u8 8) u72 72),Z293,Z293⟩,⟨Z1254,(R Z5011 u12 12),Z1254,Z1254⟩,⟨(R (R Z2055 u8 8) u39 39),Z6386,(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨(R u113 Z2934 113),Z7553,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z536 u12 12),Z4374,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1487 93),(R Z5469 u120 120),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2313 109),Z6610,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3264,Z7773,Z3264,Z3264⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z4742 u8 8) u12 12) u72 72),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5757 u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2492 49),Z6930,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3527⟩⟩,⟨⟨⟨Z88,Z3868,Z88,Z88⟩,⟨Z1140,(R (R (R Z4864 u8 8) u72 72) u120 120),Z1140,Z1140⟩,⟨Z1936,Z6154,Z1936,Z1936⟩,⟨(R u62 Z2754 62),Z7361,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R u103 Z342 103),(R Z4080 u12 12),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1327,(R (R Z5053 u12 12) u120 120),Z1327,Z1327⟩,⟨(R u44 Z2150 44),Z6434,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R Z3021 u60 60),Z7596,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨Z559,Z4470,Z559,Z559⟩,⟨(R u29 Z1503 29),Z5592,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2330 45),Z6681,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3318,Z7811,Z3318,Z3318⟩⟩,⟨⟨(R u20 Z943 20),(R (R Z4763 u8 8) u72 72),(R u20 Z943 20),(R u20 Z943 20)⟩,⟨Z1751,Z5956,Z1751,Z1751⟩,⟨(R u113 Z2516 113),Z7029,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z3975 u8 8) u12 12) u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1170,(R (R (R Z4900 u8 8) u72 72) u120 120),Z1170,Z1170⟩,⟨Z1969,Z6224,Z1969,Z1969⟩,⟨(R u103 Z2830 103),Z7499,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z478,Z4187,Z478,Z478⟩,⟨(R u28 Z1369 28),Z5150,(R u28 Z1369 28),(R u28 Z1369 28)⟩,⟨Z2189,Z6478,Z2189,Z2189⟩,⟨(R u124 Z3080 124),Z7646,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4556,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1555 29),(R Z5639 u120 120),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2382,Z6812,Z2382,Z2382⟩,Z3375⟩,⟨⟨(R u28 (R u20 Z997 20) 28),(R (R Z4800 u8 8) u72 72),(R u28 (R u20 Z997 20) 28),(R u28 (R u20 Z997 20) 28)⟩,⟨(R Z1791 u39 39),Z5998,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2551 113),Z7139,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3765,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u93 Z1077 93),(R (R Z4826 u8 8) u72 72),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u44 Z1835 44),Z6054,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u113 Z2603 113),Z7248,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4007 u8 8) u72 72),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u20 Z1208 20),(R Z4981 u12 12),(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨(R u103 Z2025 103),Z6362,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨Z2860,Z7534,Z2860,Z2860⟩⟩,⟨⟨Z506,Z4327,Z506,Z506⟩,⟨(R u28 (R u20 Z1424 20) 28),(R Z5299 u120 120),(R u28 (R u20 Z1424 20) 28),(R u28 (R u20 Z1424 20) 28)⟩,⟨(R u44 Z2247 44),Z6568,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R Z3232 u61 61),Z7747,(R Z3232 u61 61),(R Z3232 u61 61)⟩⟩,⟨⟨Z776,Z4706,Z776,Z776⟩,⟨(R u28 (R u16 Z1623 16) 28),(R Z5713 u120 120),(R u28 (R u16 Z1623 16) 28),(R u28 (R u16 Z1623 16) 28)⟩,⟨(R u44 Z2452 44),Z6862,(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3469⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3829,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1121,(R (R Z4848 u8 8) u72 72),Z1121,Z1121⟩,⟨(R Z1870 u108 108),Z6114,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2681,Z7315,Z2681,Z2681⟩⟩,⟨⟨(R Z297 u72 72),(R (R (R Z4034 u8 8) u72 72) u120 120),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u93 Z1287 93),(R (R Z5017 u12 12) u120 120),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2067,Z6402,Z2067,Z2067⟩,⟨(R u62 Z2953 62),Z7559,(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨Z542,Z4402,Z542,Z542⟩,⟨(R u93 Z1491 93),Z5514,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2317 109),Z6624,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3272,Z7784,Z3272,Z3272⟩⟩,⟨⟨Z901,(R (R (R (R Z4747 u8 8) u12 12) u72 72) u120 120),Z901,Z901⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5775 u120 120),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2503 49),Z6951,(R u49 Z2503 49),(R u49 Z2503 49)⟩,Z3540⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3876,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1144,(R (R Z4871 u8 8) u72 72),Z1144,Z1144⟩,⟨Z1945,Z6184,Z1945,Z1945⟩,⟨(R Z2783 u120 120),Z7375,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u103 Z346 103),(R Z4117 u12 12),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1350,Z5093,Z1350,Z1350⟩,⟨Z2161,Z6448,Z2161,Z2161⟩,⟨(R u124 Z3026 124),Z7604,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z563,(R Z4498 u120 120),Z563,Z563⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5601,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6692,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3324,Z7844,Z3324,Z3324⟩⟩,⟨⟨(R Z983 u84 84),(R (R Z4770 u8 8) u72 72),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1756,Z5966,Z1756,Z1756⟩,⟨(R u113 Z2521 113),Z7082,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z3980 u8 8) u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1175,(R Z4910 u12 12),Z1175,Z1175⟩,⟨Z1973,Z6242,Z1973,Z1973⟩,⟨(R Z2835 u120 120),Z7504,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R Z485 u12 12),Z4203,(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1386,(R Z5179 u120 120),Z1386,Z1386⟩,⟨(R u44 Z2198 44),Z6484,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u124 (R Z3100 u92 92) 124),Z7655,(R u124 (R Z3100 u92 92) 124),(R u124 (R Z3100 u92 92) 124)⟩⟩,⟨⟨(R u16 Z682 16),Z4595,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u29 Z1566 29),Z5654,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2394 45),Z6823,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3385⟩,⟨⟨(R u20 Z1001 20),(R (R Z4804 u8 8) u72 72),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1799,Z6010,Z1799,Z1799⟩,⟨(R u113 Z2555 113),Z7183,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3727,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u28 (R u20 Z1006 20) 28),(R (R Z4812 u8 8) u72 72),(R u28 (R u20 Z1006 20) 28),(R u28 (R u20 Z1006 20) 28)⟩,⟨Z1818,Z6020,Z1818,Z1818⟩,⟨(R u49 Z2576 49),Z7206,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R (R Z188 u72 72) u84 84),(R (R Z3991 u8 8) u72 72),(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨Z1186,(R Z4923 u12 12),Z1186,Z1186⟩,⟨(R u103 Z2006 103),Z6272,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨Z2845,Z7511,Z2845,Z2845⟩⟩,⟨⟨Z492,Z4219,Z492,Z492⟩,⟨Z1404,Z5224,Z1404,Z1404⟩,⟨Z2230,Z6536,Z2230,Z2230⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7680,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R Z719 u80 80),Z4651,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1581 93),Z5662,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2411 109),Z6840,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3422⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3795,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1101,(R (R Z4832 u8 8) u72 72),Z1101,Z1101⟩,⟨Z1850,Z6068,Z1850,Z1850⟩,⟨(R u113 Z2614 113),Z7278,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z270 u8 8),(R (R Z4015 u8 8) u72 72),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u20 Z1219 20),(R Z4995 u12 12),(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨Z2030,Z6370,Z2030,Z2030⟩,⟨Z2866,Z7540,Z2866,Z2866⟩⟩,⟨⟨Z511,Z4350,Z511,Z511⟩,⟨(R u29 Z1473 29),Z5436,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R (R u44 (R Z2267 u12 12) 44) u60 60),Z6584,(R (R u44 (R Z2267 u12 12) 44) u60 60),(R (R u44 (R Z2267 u12 12) 44) u60 60)⟩,⟨Z3242,Z7761,Z3242,Z3242⟩⟩,⟨⟨(R u16 (R (R Z799 u8 8) u12 12) 16),(R (R (R Z4734 u8 8) u12 12) u72 72),(R u16 (R (R Z799 u8 8) u12 12) 16),(R u16 (R (R Z799 u8 8) u12 12) 16)⟩,⟨Z1647,(R Z5734 u120 120),Z1647,Z1647⟩,⟨(R Z2482 u108 108),Z6877,(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3852,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1131,(R (R Z4854 u8 8) u72 72),Z1131,Z1131⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6130,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2734,Z7326,Z2734,Z2734⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),(R (R Z4048 u8 8) u72 72),(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨(R u28 Z1309 28),(R Z5028 u12 12),(R u28 Z1309 28),(R u28 Z1309 28)⟩,⟨(R u109 Z2116 109),Z6416,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z2986 124),Z7572,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z547,Z4427,Z547,Z547⟩,⟨(R u93 Z1496 93),(R Z5538 u120 120),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2322 109),Z6660,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u62 Z3280 62),Z7791,(R u62 Z3280 62),(R u62 Z3280 62)⟩⟩,⟨⟨(R Z931 u84 84),(R (R Z4755 u8 8) u72 72),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1723,(R Z5807 u120 120),Z1723,Z1723⟩,⟨(R u113 Z2509 113),Z6977,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3881,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1152,(R (R (R Z4885 u8 8) u72 72) u120 120),Z1152,Z1152⟩,⟨Z1954,Z6204,Z1954,Z1954⟩,⟨Z2796,Z7489,Z2796,Z2796⟩⟩,⟨⟨(R u65 Z440 65),Z4148,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1357 u92 92),Z5120,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2182,Z6462,Z2182,Z2182⟩,⟨(R u124 Z3032 124),Z7625,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R (R (R Z614 u80 80) u92 92) u108 108),Z4534,(R (R (R Z614 u80 80) u92 92) u108 108),(R (R (R Z614 u80 80) u92 92) u108 108)⟩,⟨(R u93 Z1528 93),Z5612,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2356 109),Z6800,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3335⟩,⟨⟨(R u20 Z990 20),(R (R Z4775 u8 8) u72 72),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1762,Z5980,Z1762,Z1762⟩,⟨(R u49 Z2527 49),Z7089,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3733,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u20 Z1012 20),(R (R Z4816 u8 8) u72 72),(R u20 Z1012 20),(R u20 Z1012 20)⟩,⟨Z1824,Z6028,Z1824,Z1824⟩,⟨(R u49 Z2586 49),Z7212,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),(R (R Z3998 u8 8) u72 72),(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,⟨Z1198,(R Z4931 u12 12),Z1198,Z1198⟩,⟨(R u103 Z2010 103),Z6284,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2850,Z7526,Z2850,Z2850⟩⟩,⟨⟨Z499,(R Z4238 u120 120),Z499,Z499⟩,⟨(R Z1409 u92 92),(R Z5254 u120 120),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R Z2237 u108 108),Z6548,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u62 (R Z3179 u61 61) 62),Z7736,(R u62 (R Z3179 u61 61) 62),(R u62 (R Z3179 u61 61) 62)⟩⟩,⟨⟨Z724,Z4671,Z724,Z724⟩,⟨(R u93 Z1591 93),Z5667,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2421 109),Z6847,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3452⟩⟩,⟨⟨⟨Z35,Z3813,Z35,Z35⟩,⟨Z1111,(R (R Z4838 u8 8) u72 72),Z1111,Z1111⟩,⟨Z1857,Z6080,Z1857,Z1857⟩,⟨Z2626,Z7289,Z2626,Z2626⟩⟩,⟨⟨Z290,(R (R Z4025 u8 8) u72 72),Z290,Z290⟩,⟨(R (R Z1251 u72 72) u120 120),(R Z5005 u12 12),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z2047,Z6380,Z2047,Z2047⟩,⟨(R u113 Z2927 113),Z7544,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z533 u12 12),Z4366,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u93 Z1484 93),Z5464,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2305 45),Z6600,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3260,Z7767,Z3260,Z3260⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z4739 u8 8) u12 12) u72 72),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1656 u80 80),(R Z5743 u120 120),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R (R Z2487 u80 80) u108 108),Z6912,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3857,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1135,(R (R Z4861 u8 8) u72 72),Z1135,Z1135⟩,⟨Z1931,Z6148,Z1931,Z1931⟩,⟨(R u62 Z2748 62),Z7353,(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨(R Z326 u39 39),(R Z4074 u12 12),(R Z326 u39 39),(R Z326 u39 39)⟩,⟨(R u28 Z1321 28),(R (R Z5043 u12 12) u120 120),(R u28 Z1321 28),(R u28 Z1321 28)⟩,⟨Z2136,Z6428,Z2136,Z2136⟩,⟨Z2999,Z7591,Z2999,Z2999⟩⟩,⟨⟨Z555,(R Z4455 u120 120),Z555,Z555⟩,⟨Z1500,Z5566,Z1500,Z1500⟩,⟨(R u109 Z2326 109),Z6676,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u124 Z3309 124),Z7807,(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨Z936,(R (R Z4759 u8 8) u72 72),Z936,Z936⟩,⟨Z1736,(R Z5853 u120 120),Z1736,Z1736⟩,⟨(R u113 Z2513 113),Z7003,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3885,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1160,(R (R Z4893 u8 8) u72 72),Z1160,Z1160⟩,⟨Z1966,Z6216,Z1966,Z1966⟩,⟨(R u103 Z2827 103),Z7495,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z459,Z4164,Z459,Z459⟩,⟨(R u28 Z1363 28),Z5131,(R u28 Z1363 28),(R u28 Z1363 28)⟩,⟨(R Z2186 u108 108),Z6473,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3044,Z7631,Z3044,Z3044⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4551,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1534 93),Z5633,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2362 109),Z6805,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3359⟩,⟨⟨(R u28 (R u20 Z994 20) 28),(R (R (R Z4780 u8 8) u72 72) u120 120),(R u28 (R u20 Z994 20) 28),(R u28 (R u20 Z994 20) 28)⟩,⟨(R Z1787 u39 39),Z5992,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2532 49),Z7128,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3739,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u29 Z1056 29),(R (R Z4821 u8 8) u72 72),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1830,Z6048,Z1830,Z1830⟩,⟨(R u49 Z2590 49),Z7221,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4003 u8 8) u72 72),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1203,(R Z4968 u12 12),Z1203,Z1203⟩,⟨(R u103 Z2021 103),Z6353,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2855,Z7530,Z2855,Z2855⟩⟩,⟨⟨Z503,Z4316,Z503,Z503⟩,⟨(R u28 Z1414 28),(R Z5281 u120 120),(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨Z2241,Z6556,Z2241,Z2241⟩,⟨(R u62 (R Z3183 u61 61) 62),Z7742,(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨(R Z772 u80 80),Z4692,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1595 93),Z5692,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2435,Z6855,Z2435,Z2435⟩,Z3458⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3825,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1118,(R (R Z4843 u8 8) u72 72),Z1118,Z1118⟩,⟨(R Z1866 u108 108),Z6092,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u124 Z2662 124),Z7311,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R Z294 u72 72),(R (R Z4030 u8 8) u72 72),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u29 Z1255 29),(R Z5014 u12 12),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u103 Z2057 103),Z6388,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u113 Z2939 113),Z7554,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z537 u12 12),Z4378,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u93 Z1488 93),Z5474,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2314 109),Z6612,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u62 Z3266 62),Z7774,(R u62 Z3266 62),(R u62 Z3266 62)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z4744 u8 8) u12 12) u72 72),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5768,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2496 49),Z6946,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3528⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3873,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1141,(R (R Z4867 u8 8) u72 72),Z1141,Z1141⟩,⟨Z1937,Z6156,Z1937,Z1937⟩,⟨Z2757,Z7362,Z2757,Z2757⟩⟩,⟨⟨Z343,(R Z4083 u12 12),Z343,Z343⟩,⟨Z1332,Z5060,Z1332,Z1332⟩,⟨(R u44 Z2151 44),Z6436,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R Z3022 u60 60),Z7599,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨Z560,Z4475,Z560,Z560⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5593,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6682,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3319,Z7816,Z3319,Z3319⟩⟩,⟨⟨Z962,(R (R (R Z4764 u8 8) u72 72) u120 120),Z962,Z962⟩,⟨Z1753,Z5958,Z1753,Z1753⟩,⟨(R u113 Z2517 113),Z7030,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z3976 u8 8) u12 12) u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1171,(R Z4906 u12 12),Z1171,Z1171⟩,⟨Z1970,Z6232,Z1970,Z1970⟩,⟨Z2831,Z7500,Z2831,Z2831⟩⟩,⟨⟨(R Z481 u12 12),Z4194,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u28 Z1370 28),Z5152,(R u28 Z1370 28),(R u28 Z1370 28)⟩,⟨(R u44 Z2192 44),Z6480,(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨(R u124 Z3083 124),Z7649,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4575 u120 120),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1556 29),(R Z5643 u120 120),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2383 45),Z6813,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3376⟩,⟨⟨(R u28 (R u20 Z998 20) 28),(R (R Z4801 u8 8) u72 72),(R u28 (R u20 Z998 20) 28),(R u28 (R u20 Z998 20) 28)⟩,⟨(R u103 Z1796 103),Z6000,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2552 113),Z7158,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3692⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3767,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u93 Z1082 93),(R (R Z4827 u8 8) u72 72),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u44 Z1836 44),Z6056,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u113 Z2604 113),Z7249,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z244,(R (R Z4008 u8 8) u72 72),Z244,Z244⟩,⟨Z1210,(R Z4982 u12 12),Z1210,Z1210⟩,⟨(R u103 Z2026 103),Z6364,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2861,Z7535,Z2861,Z2861⟩⟩,⟨⟨Z507,Z4334,Z507,Z507⟩,⟨(R (R u28 (R Z1436 u12 12) 28) u60 60),(R Z5309 u120 120),(R (R u28 (R Z1436 u12 12) 28) u60 60),(R (R u28 (R Z1436 u12 12) 28) u60 60)⟩,⟨(R u44 Z2253 44),Z6572,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R Z3233 u61 61),Z7754,(R Z3233 u61 61),(R Z3233 u61 61)⟩⟩,⟨⟨(R u16 Z780 16),Z4708,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u28 Z1624 28),Z5716,(R u28 Z1624 28),(R u28 Z1624 28)⟩,⟨(R u44 (R u16 Z2453 16) 44),Z6869,(R u44 (R u16 Z2453 16) 44),(R u44 (R u16 Z2453 16) 44)⟩,Z3470⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3830,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1122,(R (R Z4849 u8 8) u72 72),Z1122,Z1122⟩,⟨Z1871,Z6118,Z1871,Z1871⟩,⟨(R u49 Z2682 49),Z7316,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z298,(R (R (R Z4035 u8 8) u72 72) u120 120),Z298,Z298⟩,⟨(R u93 Z1292 93),(R Z5020 u12 12),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R Z2082 u72 72) u120 120),Z6404,(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨(R u62 Z2965 62),Z7560,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z543,(R Z4406 u120 120),Z543,Z543⟩,⟨(R u93 Z1492 93),Z5521,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2318 109),Z6628,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3273,Z7785,Z3273,Z3273⟩⟩,⟨⟨Z908,(R (R (R Z4750 u8 8) u12 12) u72 72),Z908,Z908⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5779 u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2505 49),Z6953,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3566⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3877,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1145,(R (R (R Z4872 u8 8) u72 72) u120 120),Z1145,Z1145⟩,⟨Z1946,Z6186,Z1946,Z1946⟩,⟨(R (R Z2784 u120 120) u126 126),Z7383,(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨(R Z347 u72 72),Z4124,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1353,Z5103,Z1353,Z1353⟩,⟨Z2170,Z6454,Z2170,Z2170⟩,⟨(R u124 Z3028 124),Z7607,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z564,Z4510,Z564,Z564⟩,⟨(R u29 Z1508 29),Z5602,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2336 45),Z6694,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3326,Z7846,Z3326,Z3326⟩⟩,⟨⟨(R Z984 u84 84),(R (R Z4771 u8 8) u72 72),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1758,Z5968,Z1758,Z1758⟩,⟨Z2522,Z7083,Z2522,Z2522⟩,Z3644⟩⟩,⟨⟨⟨Z141,(R (R Z3982 u8 8) u72 72),Z141,Z141⟩,⟨Z1179,(R Z4911 u12 12),Z1179,Z1179⟩,⟨Z1974,Z6244,Z1974,Z1974⟩,⟨Z2841,Z7506,Z2841,Z2841⟩⟩,⟨⟨Z486,Z4210,Z486,Z486⟩,⟨Z1400,Z5210,Z1400,Z1400⟩,⟨(R u44 Z2199 44),Z6486,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R u124 (R (R Z3101 u92 92) u108 108) 124),Z7657,(R u124 (R (R Z3101 u92 92) u108 108) 124),(R u124 (R (R Z3101 u92 92) u108 108) 124)⟩⟩,⟨⟨Z696,Z4599,Z696,Z696⟩,⟨(R u29 Z1567 29),Z5656,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2395 45),Z6824,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3386⟩,⟨⟨(R u20 Z1002 20),(R (R Z4806 u8 8) u72 72),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1800,Z6012,Z1800,Z1800⟩,⟨(R u113 Z2556 113),Z7185,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3729,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u28 (R u20 Z1007 20) 28),(R (R Z4813 u8 8) u72 72),(R u28 (R u20 Z1007 20) 28),(R u28 (R u20 Z1007 20) 28)⟩,⟨(R u44 Z1820 44),Z6022,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u49 Z2577 49),Z7207,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z189 u72 72),(R (R Z3992 u8 8) u72 72),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1193,(R Z4924 u12 12),Z1193,Z1193⟩,⟨(R u103 Z2007 103),Z6274,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2846,Z7522,Z2846,Z2846⟩⟩,⟨⟨Z496,Z4227,Z496,Z496⟩,⟨Z1406,Z5247,Z1406,Z1406⟩,⟨Z2233,Z6538,Z2233,Z2233⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7681,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z720 u80 80),Z4652,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1582 93),Z5663,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2412 109),Z6842,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3427⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3797,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1107,(R (R Z4833 u8 8) u72 72),Z1107,Z1107⟩,⟨Z1851,Z6070,Z1851,Z1851⟩,⟨(R u113 Z2615 113),Z7284,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z281,(R (R Z4016 u8 8) u72 72),Z281,Z281⟩,⟨Z1229,(R Z4996 u12 12),Z1229,Z1229⟩,⟨Z2041,Z6372,Z2041,Z2041⟩,⟨Z2893,Z7541,Z2893,Z2893⟩⟩,⟨⟨Z512,(R Z4354 u120 120),Z512,Z512⟩,⟨(R u29 Z1474 29),Z5437,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R (R u44 (R Z2268 u12 12) 44) u60 60),Z6586,(R (R u44 (R Z2268 u12 12) 44) u60 60),(R (R u44 (R Z2268 u12 12) 44) u60 60)⟩,⟨Z3246,Z7762,Z3246,Z3246⟩⟩,⟨⟨(R u16 (R (R Z802 u8 8) u12 12) 16),(R (R (R Z4736 u8 8) u12 12) u72 72),(R u16 (R (R Z802 u8 8) u12 12) 16),(R u16 (R (R Z802 u8 8) u12 12) 16)⟩,⟨(R (R Z1653 u80 80) u92 92),Z5737,(R (R Z1653 u80 80) u92 92),(R (R Z1653 u80 80) u92 92)⟩,⟨(R (R Z2483 u80 80) u108 108),Z6878,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3854,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1132,(R (R (R Z4855 u8 8) u72 72) u120 120),Z1132,Z1132⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6132,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u62 Z2736 62),Z7328,(R u62 Z2736 62),(R u62 Z2736 62)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R Z4052 u12 12),(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨(R u28 Z1311 28),(R Z5037 u12 12),(R u28 Z1311 28),(R u28 Z1311 28)⟩,⟨(R u109 Z2121 109),Z6418,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z2987 124),Z7575,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z548,Z4447,Z548,Z548⟩,⟨(R u93 Z1497 93),Z5541,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2323 109),Z6664,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u124 Z3296 124),Z7794,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨(R Z932 u84 84),(R (R Z4756 u8 8) u72 72),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1733,(R Z5839 u120 120),Z1733,Z1733⟩,⟨(R u113 Z2510 113),Z6995,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3594⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3882,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1154,(R (R Z4888 u8 8) u72 72),Z1154,Z1154⟩,⟨Z1957,Z6210,Z1957,Z1957⟩,⟨Z2809,Z7491,Z2809,Z2809⟩⟩,⟨⟨(R u65 Z441 65),Z4151,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1358,Z5122,Z1358,Z1358⟩,⟨(R Z2183 u108 108),Z6464,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u124 Z3033 124),Z7626,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R (R Z615 u92 92) u108 108),Z4536,(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,⟨(R u93 Z1529 93),(R Z5613 u120 120),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2357 109),Z6801,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3337⟩,⟨⟨(R u28 (R u20 Z991 20) 28),(R (R Z4777 u8 8) u72 72),(R u28 (R u20 Z991 20) 28),(R u28 (R u20 Z991 20) 28)⟩,⟨Z1763,Z5982,Z1763,Z1763⟩,⟨(R u49 Z2528 49),Z7091,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3735,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1042,(R (R Z4817 u8 8) u72 72),Z1042,Z1042⟩,⟨(R u44 Z1826 44),Z6032,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u49 Z2587 49),Z7213,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R (R Z193 u72 72) u84 84),(R (R Z3999 u8 8) u72 72),(R (R Z193 u72 72) u84 84),(R (R Z193 u72 72) u84 84)⟩,⟨Z1200,(R Z4932 u12 12),Z1200,Z1200⟩,⟨(R u103 Z2013 103),Z6349,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2852,Z7527,Z2852,Z2852⟩⟩,⟨⟨Z500,Z4250,Z500,Z500⟩,⟨(R Z1410 u92 92),Z5257,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R Z2238 u108 108),Z6550,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u62 (R Z3180 u61 61) 62),Z7738,(R u62 (R Z3180 u61 61) 62),(R u62 (R Z3180 u61 61) 62)⟩⟩,⟨⟨(R u16 Z729 16),(R Z4678 u120 120),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u93 Z1592 93),(R Z5668 u120 120),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6850,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3454⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3816,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1114,(R (R Z4839 u8 8) u72 72),Z1114,Z1114⟩,⟨Z1860,Z6082,Z1860,Z1860⟩,⟨Z2628,Z7307,Z2628,Z2628⟩⟩,⟨⟨Z291,(R (R Z4027 u8 8) u72 72),Z291,Z291⟩,⟨(R (R (R Z1252 u72 72) u84 84) u120 120),(R Z5006 u12 12),(R (R (R Z1252 u72 72) u84 84) u120 120),(R (R (R Z1252 u72 72) u84 84) u120 120)⟩,⟨(R (R Z2052 u8 8) u39 39),Z6382,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨(R u113 Z2928 113),Z7545,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z534 u12 12),Z4367,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u93 Z1485 93),Z5466,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2306 45),Z6606,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3261,Z7770,Z3261,Z3261⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z4740 u8 8) u12 12) u72 72),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1657 u80 80) u92 92),Z5746,(R (R Z1657 u80 80) u92 92),(R (R Z1657 u80 80) u92 92)⟩,⟨(R u49 Z2490 49),Z6918,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3861,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1136,(R (R Z4862 u8 8) u72 72),Z1136,Z1136⟩,⟨Z1934,Z6150,Z1934,Z1934⟩,⟨(R u62 Z2749 62),Z7357,(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨Z340,(R Z4078 u12 12),Z340,Z340⟩,⟨(R u28 Z1322 28),(R Z5046 u12 12),(R u28 Z1322 28),(R u28 Z1322 28)⟩,⟨(R u44 Z2138 44),Z6430,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z3012,Z7592,Z3012,Z3012⟩⟩,⟨⟨Z556,Z4466,Z556,Z556⟩,⟨(R u29 Z1501 29),Z5588,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2328 109),Z6678,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R (R Z3314 u120 120) u126 126),Z7809,(R (R Z3314 u120 120) u126 126),(R (R Z3314 u120 120) u126 126)⟩⟩,⟨⟨(R u20 Z941 20),(R (R Z4761 u8 8) u72 72),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1737,(R Z5865 u120 120),Z1737,Z1737⟩,⟨(R u113 Z2514 113),Z7007,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3886,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1167,(R (R (R Z4894 u8 8) u72 72) u120 120),Z1167,Z1167⟩,⟨Z1967,Z6218,Z1967,Z1967⟩,⟨Z2828,Z7496,Z2828,Z2828⟩⟩,⟨⟨Z465,Z4172,Z465,Z465⟩,⟨(R u28 Z1364 28),(R Z5134 u120 120),(R u28 Z1364 28),(R u28 Z1364 28)⟩,⟨Z2187,Z6474,Z2187,Z2187⟩,⟨Z3051,Z7643,Z3051,Z3051⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4554,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1553,(R Z5634 u120 120),Z1553,Z1553⟩,⟨(R u109 Z2364 109),Z6806,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3372⟩,⟨⟨(R u20 Z995 20),(R (R Z4783 u8 8) u72 72),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R Z1788 u39 39),Z5994,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2549 113),Z7131,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3756,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u93 Z1070 93),(R (R (R Z4822 u8 8) u72 72) u120 120),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u44 Z1832 44),Z6050,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u49 Z2591 49),Z7230,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4004 u8 8) u72 72),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1205,(R Z4970 u12 12),Z1205,Z1205⟩,⟨(R u103 Z2022 103),Z6354,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2856,Z7531,Z2856,Z2856⟩⟩,⟨⟨Z504,Z4318,Z504,Z504⟩,⟨(R u28 (R u20 Z1415 20) 28),Z5297,(R u28 (R u20 Z1415 20) 28),(R u28 (R u20 Z1415 20) 28)⟩,⟨(R u44 Z2243 44),Z6560,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3211,Z7743,Z3211,Z3211⟩⟩,⟨⟨(R Z773 u80 80),(R Z4694 u120 120),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1604,(R Z5694 u120 120),Z1604,Z1604⟩,⟨(R u44 (R u16 Z2442 16) 44),Z6857,(R u44 (R u16 Z2442 16) 44),(R u44 (R u16 Z2442 16) 44)⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3826,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1119,(R (R Z4844 u8 8) u72 72),Z1119,Z1119⟩,⟨(R Z1868 u108 108),Z6100,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u124 Z2668 124),Z7312,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R Z295 u72 72),(R (R Z4031 u8 8) u72 72),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u93 Z1281 93),(R Z5015 u12 12),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u103 Z2058 103),Z6392,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z2942,Z7555,Z2942,Z2942⟩⟩,⟨⟨Z539,Z4394,Z539,Z539⟩,⟨(R u93 Z1489 93),(R Z5477 u120 120),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2315 109),Z6616,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u62 Z3267 62),Z7775,(R u62 Z3267 62),(R u62 Z3267 62)⟩⟩,⟨⟨Z883,(R (R (R Z4745 u8 8) u12 12) u72 72),Z883,Z883⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5769,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2498 49),Z6949,(R u49 Z2498 49),(R u49 Z2498 49)⟩,Z3531⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3874,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1142,(R (R Z4869 u8 8) u72 72),Z1142,Z1142⟩,⟨Z1940,Z6178,Z1940,Z1940⟩,⟨(R (R Z2781 u120 120) u126 126),Z7364,(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨(R u103 Z344 103),(R Z4102 u12 12),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1341,Z5089,Z1341,Z1341⟩,⟨(R u44 Z2152 44),Z6440,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R Z3023 u60 60),Z7600,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z561,Z4486,Z561,Z561⟩,⟨(R u29 Z1505 29),(R Z5594 u120 120),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2333 45),Z6684,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3320,Z7834,Z3320,Z3320⟩⟩,⟨⟨Z979,(R (R Z4767 u8 8) u72 72),Z979,Z979⟩,⟨Z1754,Z5962,Z1754,Z1754⟩,⟨(R u113 Z2518 113),Z7039,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z3978 u8 8) u72 72),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1172,(R Z4908 u12 12),Z1172,Z1172⟩,⟨Z1971,Z6238,Z1971,Z1971⟩,⟨(R u103 Z2832 103),Z7502,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R Z482 u12 12),Z4195,(R Z482 u12 12),(R Z482 u12 12)⟩,⟨Z1375,(R Z5153 u120 120),Z1375,Z1375⟩,⟨(R u44 Z2196 44),Z6481,(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨(R u124 Z3089 124),Z7651,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4587,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1557 29),Z5646,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2385 45),Z6815,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3380⟩,⟨⟨(R u20 Z999 20),(R (R Z4802 u8 8) u72 72),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R u103 Z1797 103),Z6006,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2553 113),Z7165,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3774,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u93 Z1083 93),(R (R Z4828 u8 8) u72 72),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u44 Z1838 44),Z6062,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u113 Z2605 113),Z7251,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z247,(R (R Z4011 u8 8) u72 72),Z247,Z247⟩,⟨(R u20 Z1212 20),(R Z4984 u12 12),(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨(R u103 Z2027 103),Z6365,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2862,Z7536,Z2862,Z2862⟩⟩,⟨⟨Z508,Z4336,Z508,Z508⟩,⟨(R u29 Z1469 29),(R Z5427 u120 120),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u44 (R Z2264 u12 12) 44),Z6578,(R u44 (R Z2264 u12 12) 44),(R u44 (R Z2264 u12 12) 44)⟩,⟨(R Z3234 u61 61),Z7757,(R Z3234 u61 61),(R Z3234 u61 61)⟩⟩,⟨⟨(R u16 Z781 16),(R Z4718 u120 120),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u28 (R u16 Z1625 16) 28),Z5724,(R u28 (R u16 Z1625 16) 28),(R u28 (R u16 Z1625 16) 28)⟩,⟨(R u44 (R u16 Z2454 16) 44),Z6873,(R u44 (R u16 Z2454 16) 44),(R u44 (R u16 Z2454 16) 44)⟩,Z3471⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3843,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1124,(R (R Z4850 u8 8) u72 72),Z1124,Z1124⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6120,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u113 Z2708 113),Z7317,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z299 u72 72),(R (R (R Z4036 u8 8) u72 72) u120 120),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R u93 Z1293 93),(R Z5022 u12 12),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u45 Z2084 45),Z6410,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2970 u60 60),Z7562,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z544,Z4418,Z544,Z544⟩,⟨(R u93 Z1493 93),Z5525,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2319 109),Z6654,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3274,Z7788,Z3274,Z3274⟩⟩,⟨⟨Z926,(R (R Z4751 u8 8) u72 72),Z926,Z926⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5785 u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2506 113),Z6955,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3878,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1146,(R (R Z4875 u8 8) u72 72),Z1146,Z1146⟩,⟨Z1947,Z6188,Z1947,Z1947⟩,⟨(R Z2785 u126 126),Z7386,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z406,Z4132,Z406,Z406⟩,⟨(R Z1354 u92 92),Z5106,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z2171,Z6456,Z2171,Z2171⟩,⟨(R u124 Z3029 124),Z7609,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z593,Z4519,Z593,Z593⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5603,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u62 (R u45 Z2337 45) 62),Z6704,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3327,Z7847,Z3327,Z3327⟩⟩,⟨⟨(R Z985 u84 84),(R (R Z4772 u8 8) u72 72),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1759,Z5974,Z1759,Z1759⟩,⟨(R u49 Z2523 49),Z7085,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3645⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),(R (R Z3983 u8 8) u72 72),(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨Z1180,(R Z4912 u12 12),Z1180,Z1180⟩,⟨Z1975,Z6246,Z1975,Z1975⟩,⟨Z2842,Z7507,Z2842,Z2842⟩⟩,⟨⟨Z488,Z4211,Z488,Z488⟩,⟨Z1401,Z5213,Z1401,Z1401⟩,⟨Z2209,Z6488,Z2209,Z2209⟩,⟨(R u124 (R (R Z3102 u92 92) u108 108) 124),Z7658,(R u124 (R (R Z3102 u92 92) u108 108) 124),(R u124 (R (R Z3102 u92 92) u108 108) 124)⟩⟩,⟨⟨Z714,(R Z4606 u120 120),Z714,Z714⟩,⟨(R u29 Z1568 29),Z5657,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2398 45),Z6826,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3413⟩,⟨⟨(R u28 (R u20 Z1003 20) 28),(R (R Z4807 u8 8) u72 72),(R u28 (R u20 Z1003 20) 28),(R u28 (R u20 Z1003 20) 28)⟩,⟨(R u103 Z1808 103),Z6014,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2557 113),Z7202,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3719⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31254 ok31254)
