import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s35648 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195205) (lf 7231799291609604079624) (lf 57349)) (node (lf 26941189316623) (lf 139651063988302) (lf 127555697705008) (lf 26941189316623)) (node (lf 130306960629957) (lf 1135039059036438572) (lf 130306960629957) (lf 130306960629957)) (node (lf 9298240007368016167116) (lf 1117024663345496150) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 110512261111943) (lf 3449251) (lf 1044912086343532556) (lf 110512261111943)) (node (lf 135802505339063) (lf 8264916051025648255006) (lf 135802505339063) (lf 135802505339063)) (node (lf 999917328870719638) (lf 9372080992216517935150) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 139104933028021) (lf 1130531059214909452) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 172051) (lf 783720896249823267) (lf 1044916484390043668) (lf 172051)) (node (lf 4362592287) (lf 9298275992726942973982) (lf 4362592287) (lf 4362592287)) (node (lf 17114603743) (lf 9298276005921082507318) (lf 17114603743) (lf 17114603743)) (node (lf 1007723) (lf 108859906113572) (lf 1007723) (lf 1007723))) (node (node (lf 352291) (lf 105558753960000) (lf 134148203528228) (lf 352291)) (node (lf 118210990497927) (lf 9372062974519473537064) (lf 118210990497927) (lf 118210990497927)) (node (lf 16577798375) (lf 9372081006510169096264) (lf 16577798375) (lf 16577798375)) (node (lf 3178761) (lf 936856485035114564) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1597575) (lf 3178833) (lf 1044909887320277000) (lf 1597575)) (node (lf 26941189365801) (lf 139646433132579) (lf 1062963868517138480) (lf 26941189365801)) (node (lf 61028197556239) (lf 8264961095818015064110) (lf 61028197556239) (lf 61028197556239)) (node (lf 132507192058031) (lf 10402881572) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 5167751181) (lf 3539327) (lf 666610812592488462) (lf 5167751181)) (node (lf 136902151184565) (lf 1080962877219045406) (lf 136902151184565) (lf 136902151184565)) (node (lf 991317) (lf 963869282075836468) (lf 991317) (lf 991317)) (node (lf 69826975260759) (lf 882790748645785614) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 5838921751) (lf 131954482970668) (lf 8560172037099036901396) (lf 5838921751)) (node (lf 17114325167) (lf 783718699374067752) (lf 17114325167) (lf 17114325167)) (node (lf 843843) (lf 105558754050112) (lf 843843) (lf 843843)) (node (lf 14093884496544902529118) (lf 107762541953062) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 88859811120682653817520134) (lf 1144019866924638272) (lf 936856480001851428) (lf 88859811120682653817520134)) (node (lf 4899528713) (lf 8264961094718503436332) (lf 4899528713) (lf 4899528713)) (node (lf 136904835915977) (lf 9150593979034708475980) (lf 136904835915977) (lf 136904835915977)) (node (lf 3440925) (lf 1098987171132375110) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4630683653) (lf 3318163) (lf 1071957875511640072) (lf 4630683653)) (node (lf 16308953267) (lf 1135030262339436640) (lf 1071971072872398928) (lf 16308953267)) (node (lf 14027432137) (lf 1080973873409228846) (lf 14027432137) (lf 14027432137)) (node (lf 16175177961) (lf 138001058430984) (lf 16175177961) (lf 16175177961))) (node (node (lf 9961593097067773902854) (lf 89620801552414) (lf 78068547108878) (lf 9961593097067773902854)) (node (lf 1548443) (lf 8265042151815214858270) (lf 1548443) (lf 1548443)) (node (lf 1728715) (lf 7379562420672666271798) (lf 1728715) (lf 1728715)) (node (lf 140204310421719) (lf 101165002874900) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 963870386419851398) (lf 131954482987054) (lf 101165136396310) (lf 963870386419851398)) (node (lf 565315) (lf 864783492666884136) (lf 565315) (lf 565315)) (node (lf 1990819) (lf 9371909865326282195008) (lf 1990819) (lf 1990819)) (node (lf 17114734785) (lf 16845832240) (lf 17114734785) (lf 17114734785))) (node (node (lf 15570641032) (lf 1135017070347386952) (lf 1099005860212703268) (lf 15570641032)) (node (lf 128106595147913) (lf 900814488709169196) (lf 128106595147913) (lf 128106595147913)) (node (lf 9150634525732254580904) (lf 131955757334606) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3211559) (lf 1130537662458789992) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4764852231) (lf 3244397) (lf 7674485122781442850828) (lf 4764852231)) (node (lf 1098979476296319124) (lf 1144052856904466556) (lf 8560226107782356140102) (lf 1098979476296319124)) (node (lf 64327135043605) (lf 131953072963630) (lf 64327135043605) (lf 64327135043605)) (node (lf 9224480056519836713138) (lf 698139315498287116) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14026907785) (lf 783718705078321192) (lf 8560226076996030562318) (lf 14026907785)) (node (lf 8389140541) (lf 1008893184392724510) (lf 8389140541) (lf 8389140541)) (node (lf 15101305037) (lf 1008906378532208694) (lf 15101305037) (lf 15101305037)) (node (lf 8121147497) (lf 891797948437413910) (lf 8121147497) (lf 8121147497))) (node (node (lf 1302559) (lf 1144013269854871604) (lf 8781532967083465801750) (lf 1302559)) (node (lf 112713432342661) (lf 8265060171711282511912) (lf 112713432342661) (lf 112713432342661)) (node (lf 16443613413) (lf 963880277192114248) (lf 16443613413) (lf 16443613413)) (node (lf 1144050660901912768) (lf 135250333057072) (lf 1144050660901912768) (lf 1144050660901912768))) (node (node (lf 26941055131685) (lf 10939433038) (lf 891820483057057830) (lf 26941055131685)) (node (lf 15772246155) (lf 131952938696748) (lf 15772246155) (lf 15772246155)) (node (lf 68726792233005) (lf 1135024762163740756) (lf 68726792233005) (lf 68726792233005)) (node (lf 3424565) (lf 7674476113383164837896) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 90119) (lf 3342661) (lf 74770012209160) (lf 90119)) (node (lf 61026049810471) (lf 123151745450051) (lf 135252279214128) (lf 61026049810471)) (node (lf 8117504253868195217548) (lf 9372080991117006307372) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9298226494919463764140) (lf 9372062999808240975958) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 900812293645844612) (lf 3391869) (lf 1044912086343614476) (lf 900812293645844612)) (node (lf 1107989974287311026) (lf 7084333437505344225310) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 9076798001593970114710) (lf 8265006135112823734324) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9298276040563618513076) (lf 1130534357749841932) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 5704687637) (lf 819749701120606252) (lf 936830091722620948) (lf 5704687637)) (node (lf 8523341879) (lf 6641602578033813061672) (lf 8523341879) (lf 8523341879)) (node (lf 17114587295) (lf 8265042170506912530496) (lf 17114587295) (lf 17114587295)) (node (lf 2056427) (lf 129752774836260) (lf 2056427) (lf 2056427))) (node (node (lf 29140078370853) (lf 1008911880586788928) (lf 108856349163556) (lf 29140078370853)) (node (lf 1035937878814244998) (lf 7895990184446622285868) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16577781959) (lf 1117004865827618892) (lf 16577781959) (lf 16577781959)) (node (lf 3326217) (lf 1062957274601717828) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1335443) (lf 3293521) (lf 101164196954120) (lf 1335443)) (node (lf 11215908654132681343016) (lf 131955757965398) (lf 1062977062656868400) (lf 11215908654132681343016)) (node (lf 100949364644899552838074382) (lf 9371765740242601426990) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1144046262788374758) (lf 1130480481410842632) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 11610988677) (lf 774708756708950046) (lf 7674521152677973508110) (lf 11610988677)) (node (lf 1116998273120780468) (lf 7379517371482252951582) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 12691900407449786155080) (lf 1144013269855010868) (lf 12691900407449786155080) (lf 12691900407449786155080)) (node (lf 69826975162423) (lf 1130517865209397262) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 84023517546408279781031942) (lf 864786790262095907) (lf 9002902902068126203924) (lf 84023517546408279781031942)) (node (lf 1441187619047702576) (lf 1080959579355201576) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1925349) (lf 1116998268757852224) (lf 1925349) (lf 1925349)) (node (lf 115457101795695841518534718) (lf 114359611818022) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 22542605918217) (lf 109956397858883) (lf 1044943972181000228) (lf 22542605918217)) (node (lf 44535120437257) (lf 9371765739143089799212) (lf 44535120437257) (lf 44535120437257)) (node (lf 132506789388489) (lf 1135039061183922252) (lf 132506789388489) (lf 132506789388489)) (node (lf 3359007) (lf 1130531063778312272) (lf 3359007) (lf 3359007)))) (node (node (node (lf 10000343173) (lf 3514795) (lf 9002893888271801679880) (lf 10000343173)) (node (lf 64324987412517) (lf 1144037459110920259) (lf 1108013064030961768) (lf 64324987412517)) (node (lf 16174948553) (lf 1080976072432517166) (lf 16174948553) (lf 16174948553)) (node (lf 1085498367919587536) (lf 1130512367248523272) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 11745222795) (lf 1008893184392585246) (lf 101164599607310) (lf 11745222795)) (node (lf 1564827) (lf 9371846796239801221150) (lf 1564827) (lf 1564827)) (node (lf 1663131) (lf 1080969475899523126) (lf 1663131) (lf 1663131)) (node (lf 140204310323383) (lf 891797948303196180) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 172041) (lf 819754099167117364) (lf 101165136478230) (lf 172041)) (node (lf 1614019) (lf 9150449844055423057960) (lf 1614019) (lf 1614019)) (node (lf 7852597349) (lf 9371954901322555981888) (lf 7852597349) (lf 7852597349)) (node (lf 16980582593) (lf 138001997414448) (lf 16980582593) (lf 16980582593))) (node (node (lf 1400875) (lf 112161125466188) (lf 108856349163558) (lf 1400875)) (node (lf 128107132035209) (lf 1080973873275011116) (lf 128107132035209) (lf 128107132035209)) (node (lf 7449976939) (lf 1117015860944044110) (lf 7449976939) (lf 7449976939)) (node (lf 3326247) (lf 1130534364192292972) (lf 3326247) (lf 3326247)))) (node (node (node (lf 9597689991) (lf 3285391) (lf 7231790286609372577804) (lf 9597689991)) (node (lf 30239992635415) (lf 7379454321087469649950) (lf 8781695123058330501190) (lf 30239992635415)) (node (lf 5839052823) (lf 1080981569990737966) (lf 5839052823) (lf 5839052823)) (node (lf 68727597867109) (lf 85221546704908) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1204243) (lf 864783498371137576) (lf 828744804740546580) (lf 1204243)) (node (lf 499757) (lf 1144001175227105310) (lf 499757) (lf 499757)) (node (lf 1826911) (lf 1144014369366589494) (lf 1826911) (lf 1826911)) (node (lf 136905775554745) (lf 1062934734277804054) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1288081174635470862) (lf 100066497560630) (lf 8707800033984021921814) (lf 1288081174635470862)) (node (lf 8412634141899923931268) (lf 1116985074618368040) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892455) (lf 1135017065582329928) (lf 1892455) (lf 1892455)) (node (lf 3195139) (lf 138001998348358) (lf 3195139) (lf 3195139))) (node (node (lf 26941055082509) (lf 117660831105102) (lf 1044943972181000230) (lf 26941055082509)) (node (lf 59928820162629) (lf 1008900880974118956) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104127639757) (lf 1135030259721961556) (lf 139104127639757) (lf 139104127639757)) (node (lf 3359035) (lf 7231763262812585050120) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1106053) (lf 3260743) (lf 936823494652755976) (lf 1106053)) (node (lf 91276186993368266130636814) (lf 16106815555) (lf 1071964470836232240) (lf 91276186993368266130636814)) (node (lf 8707854109071898083468) (lf 8264952088618760306734) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 69826438324271) (lf 9298276029010826690656) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 11476770955) (lf 3506557) (lf 1062950676525318156) (lf 11476770955)) (node (lf 1107989974220161174) (lf 1080959578684112926) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 8120967255) (lf 918833285265195060) (lf 8120967255) (lf 8120967255)) (node (lf 1135043461982748852) (lf 698140415144149006) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 12080816274) (lf 918841537910636588) (lf 1098959680723877908) (lf 12080816274)) (node (lf 12953575607) (lf 774711500521963560) (lf 12953575607) (lf 12953575607)) (node (lf 1843423) (lf 9371846814931498893376) (lf 1843423) (lf 1843423)) (node (lf 114852565098911132447113276) (lf 134150821412900) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 88255274414891845003001860) (lf 131954280783936) (lf 130849266073636) (lf 88255274414891845003001860)) (node (lf 44535120453701) (lf 9371729710346070769708) (lf 44535120453701) (lf 44535120453701)) (node (lf 13282196222757368004648) (lf 1008918473160163404) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3211535) (lf 936857584546742342) (lf 3211535) (lf 3211535)))) (node (node (node (lf 872488965) (lf 3342675) (lf 1044909887320358920) (lf 872488965)) (node (lf 3691421747) (lf 1135024766928781398) (lf 936856486981271620) (lf 3691421747)) (node (lf 53331750412361) (lf 1080969475362652206) (lf 53331750412361) (lf 53331750412361)) (node (lf 1144046262788341934) (lf 698140414741495816) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 918828891447050372) (lf 819744752982736926) (lf 882783596853886990) (lf 918828891447050372)) (node (lf 516157) (lf 1080963976730689566) (lf 516157) (lf 516157)) (node (lf 1810643) (lf 1080987067951611956) (lf 1810643) (lf 1810643)) (node (lf 140204444672243) (lf 1130534357884059662) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 100615985488007) (lf 900815587818102830) (lf 82465922514966) (lf 100615985488007)) (node (lf 175926223028272) (lf 7379508369780556333096) (lf 175926223028272) (lf 175926223028272)) (node (lf 1925351) (lf 131954280923200) (lf 1925351) (lf 1925351)) (node (lf 17114833145) (lf 129752774836262) (lf 17114833145) (lf 17114833145))) (node (node (lf 57727112241161) (lf 963880277192015907) (lf 1107994367903711268) (lf 57727112241161)) (node (lf 7047094345) (lf 864785692092792876) (lf 7047094345) (lf 7047094345)) (node (lf 128108474212521) (lf 9372081008709192351820) (lf 128108474212521) (lf 128108474212521)) (node (lf 3490079) (lf 1130534362313244752) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13221666949) (lf 3260771) (lf 8781541966586139164680) (lf 13221666949)) (node (lf 11363716799950764670996) (lf 138554572824700) (lf 7674737355146901635140) (lf 11363716799950764670996)) (node (lf 16309215443) (lf 95663149400110) (lf 16309215443) (lf 16309215443)) (node (lf 7852679219) (lf 1130531058946473992) (lf 7852679219) (lf 7852679219))) (node (node (lf 783713206178758790) (lf 1116979577060089886) (lf 891813890819145742) (lf 783713206178758790)) (node (lf 2056371) (lf 9150503881753393463326) (lf 2056371) (lf 2056371)) (node (lf 8389402717) (lf 8265042165009354391606) (lf 8389402717) (lf 8389402717)) (node (lf 9372063017957968363702) (lf 1071941933398343700) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 1269899) (lf 963869282075574307) (lf 1044917583901753366) (lf 1269899)) (node (lf 1613893) (lf 7896107275837910876200) (lf 1613893) (lf 1613893)) (node (lf 7315693637) (lf 9298276011418640646208) (lf 7315693637) (lf 7315693637)) (node (lf 16712081633) (lf 127553751547952) (lf 16712081633) (lf 16712081633))) (node (node (lf 11745468587) (lf 1008918479804039244) (lf 130849266073638) (lf 11745468587)) (node (lf 1044949476249747592) (lf 918828887621337132) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16040943819) (lf 138554572243022) (lf 16040943819) (lf 16040943819)) (node (lf 3359023) (lf 1130537662861443182) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13355835527) (lf 3228021) (lf 76968364376076) (lf 13355835527)) (node (lf 65424633159703) (lf 1080956280149180446) (lf 9076843033735778336848) (lf 65424633159703)) (node (lf 65426780905495) (lf 9150593962542034059310) (lf 65426780905495) (lf 65426780905495)) (node (lf 68727329300533) (lf 101165472776204) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 10134659219) (lf 92369916117032) (lf 81367081975828) (lf 10134659219)) (node (lf 12953559213) (lf 9371909846634584522782) (lf 12953559213) (lf 12953559213)) (node (lf 6510338079) (lf 1144014369366638646) (lf 6510338079) (lf 6510338079)) (node (lf 16712114409) (lf 16844636196) (lf 16712114409) (lf 16712114409))) (node (node (lf 8191210140077751713934) (lf 1116992774085738550) (lf 3221536804) (lf 8191210140077751713934)) (node (lf 47834058006599) (lf 9298122875837170237480) (lf 47834058006599) (lf 47834058006599)) (node (lf 7047274535) (lf 9150548940839411433544) (lf 7047274535) (lf 7047274535)) (node (lf 3293443) (lf 138004548485228) (lf 3293443) (lf 3293443))) (node (node (lf 59926403915789) (lf 16107724878) (lf 1098992666072973350) (lf 59926403915789)) (node (lf 100344827939109294114947140) (lf 1144008871808499756) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132507057823917) (lf 139654083887188) (lf 132507057823917) (lf 132507057823917)) (node (lf 3350935) (lf 666607514862911496) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1597573) (lf 3457357) (lf 101164196872200) (lf 1597573)) (node (lf 130854635823274) (lf 136347495596099) (lf 1062958370958917680) (lf 130854635823274)) (node (lf 44535523106831) (lf 7527091332868290822190) (lf 44535523106831) (lf 44535523106831)) (node (lf 13503584176538450182190) (lf 1144050660901109880) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 3020005387) (lf 3408255) (lf 8707754992490189996044) (lf 3020005387)) (node (lf 106115288719529) (lf 7527082316872943042590) (lf 106115288719529) (lf 106115288719529)) (node (lf 6510256201) (lf 963869282075787316) (lf 6510256201) (lf 6510256201)) (node (lf 69827109511271) (lf 85221681004558) (lf 69827109511271) (lf 69827109511271))) (node (node (lf 2080563219) (lf 963864889196724268) (lf 936849887495585812) (lf 2080563219)) (node (lf 12819292335) (lf 6715398561528040243240) (lf 12819292335) (lf 12819292335)) (node (lf 843877) (lf 1080976073640476736) (lf 843877) (lf 843877)) (node (lf 16980484317) (lf 10402267174) (lf 16980484317) (lf 16980484317))) (node (node (lf 56628540203047) (lf 1135012670153392192) (lf 114361557975076) (lf 56628540203047)) (node (lf 5436416071) (lf 8264952087519248678956) (lf 5436416071) (lf 5436416071)) (node (lf 13282196222757233557544) (lf 1144026463994544204) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3408153) (lf 1062958374113345606) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1409392645) (lf 3391835) (lf 891813890416492552) (lf 1409392645)) (node (lf 12282405043) (lf 131956429316192) (lf 1071965575314260038) (lf 12282405043)) (node (lf 1513262256791076936) (lf 7527172397661583638574) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 132507192107217) (lf 137997836402696) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 25840603750407) (lf 900827138461597726) (lf 1062927584633061390) (lf 25840603750407)) (node (lf 11585104751533025017898) (lf 7896071241543333707806) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 1827027) (lf 1117024661063794740) (lf 1827027) (lf 1827027)) (node (lf 140204444672183) (lf 85222083575828) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 819742003734659206) (lf 107214061289518) (lf 936831191234150422) (lf 819742003734659206)) (node (lf 12953559225) (lf 7379517376979811090472) (lf 12953559225) (lf 12953559225)) (node (lf 1990891) (lf 8265105220901695832128) (lf 1990891) (lf 1990891)) (node (lf 17114800369) (lf 134150821412902) (lf 17114800369) (lf 17114800369))) (node (node (lf 57727649128457) (lf 131954818441288) (lf 1098992666072973348) (lf 57727649128457)) (node (lf 114912455614661) (lf 9150449846254446313516) (lf 114912455614661) (lf 114912455614661)) (node (lf 136904835670185) (lf 136347495596110) (lf 136904835670185) (lf 136904835670185)) (node (lf 3227941) (lf 1062977065811017832) (lf 3227941) (lf 3227941)))) (node (node (node (lf 2617319431) (lf 3211625) (lf 9002947931467330224136) (lf 2617319431)) (node (lf 134702591025301) (lf 1144050655733727352) (lf 9002947964452679057476) (lf 134702591025301)) (node (lf 64327135158293) (lf 1135002771931119662) (lf 64327135158293) (lf 64327135158293)) (node (lf 16443662547) (lf 1130534357481406472) (lf 16443662547) (lf 16443662547))) (node (node (lf 1171593) (lf 1144001175226966046) (lf 7674728318260832927758) (lf 1171593)) (node (lf 1548349) (lf 1008893184392675358) (lf 1548349) (lf 1548349)) (node (lf 761941) (lf 9150503894947532996662) (lf 761941) (lf 761941)) (node (lf 9372058511608756486326) (lf 85222217875478) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 156136825323532) (lf 131953476263988) (lf 1107986673470193686) (lf 156136825323532)) (node (lf 97926681079912863791333380) (lf 9298059825442386935848) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6778560549) (lf 1080976074177347656) (lf 6778560549) (lf 6778560549)) (node (lf 1144052860462170336) (lf 130852286480432) (lf 1144052860462170336) (lf 1144052860462170336))) (node (node (lf 15772016811) (lf 1117004870861127756) (lf 108863999754278) (lf 15772016811)) (node (lf 7181295691) (lf 9298077842039919706156) (lf 7181295691) (lf 7181295691)) (node (lf 68726792478797) (lf 1144052852273938510) (lf 68726792478797) (lf 68726792478797)) (node (lf 3244337) (lf 5460866824533992112136) (lf 3244337) (lf 3244337)))) (node (node (node (lf 2751537159) (lf 3252619) (lf 891789696731217932) (lf 2751537159)) (node (lf 11437512780695877238806) (lf 6420241643651337650206) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 135804653068487) (lf 1135039059170656302) (lf 135804653068487) (lf 135804653068487)) (node (lf 139104933028083) (lf 1130512367516958732) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 14161207443) (lf 131952670957608) (lf 81367081992212) (lf 14161207443)) (node (lf 1135012671898681516) (lf 9371954882630858309662) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 8523604047) (lf 9150593966940080570422) (lf 8523604047) (lf 8523604047)) (node (lf 2056315) (lf 16845832228) (lf 2056315) (lf 2056315))) (node (node (lf 15033958558) (lf 900825489529700416) (lf 114354578309156) (lf 15033958558)) (node (lf 98531217785703672605851654) (lf 9371954888128416448552) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7986798663) (lf 9371954905720602493000) (lf 7986798663) (lf 7986798663)) (node (lf 3457285) (lf 135252279517302) (lf 3457285) (lf 3457285))) (node (node (lf 129753983303820) (lf 136352529055822) (lf 1108013059601661990) (lf 129753983303820)) (node (lf 130306155323589) (lf 9150593961442522431532) (lf 130306155323589) (lf 130306155323589)) (node (lf 139104127590605) (lf 1080987070233313366) (lf 139104127590605) (lf 139104127590605)) (node (lf 3506497) (lf 7674512142180183867400) (lf 3506497) (lf 3506497)))))) (node (node (node (node (node (lf 90117) (lf 3227973) (lf 7305586267904576503816) (lf 90117)) (node (lf 61026184060967) (lf 117653516222499) (lf 129754720993328) (lf 61026184060967)) (node (lf 121509793800333) (lf 1144046258291195948) (lf 121509793800333) (lf 121509793800333)) (node (lf 9298240007368016167084) (lf 1135039061855010902) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 11342520453) (lf 3187075) (lf 101164465389580) (lf 11342520453)) (node (lf 135802102669463) (lf 1080958479172468766) (lf 135802102669463) (lf 135802102669463)) (node (lf 1108007568553951382) (lf 8264961099116549947444) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 136905641205941) (lf 1062934733606715404) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 172037) (lf 783720904101576748) (lf 101165002260500) (lf 172037)) (node (lf 8523358271) (lf 9372062969021915398174) (lf 8523358271) (lf 8523358271)) (node (lf 15101321375) (lf 9372062982216054931510) (lf 15101321375) (lf 15101321375)) (node (lf 2072827) (lf 138001997414436) (lf 2072827) (lf 2072827))) (node (node (lf 417827) (lf 107215269298240) (lf 135247849373732) (lf 417827)) (node (lf 127007083520135) (lf 7379481350381815316524) (lf 127007083520135) (lf 127007083520135)) (node (lf 15638257863) (lf 112155823816780) (lf 15638257863) (lf 15638257863)) (node (lf 3211529) (lf 1130517868833275972) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1204363) (lf 3211601) (lf 1062924286098194440) (lf 1204363)) (node (lf 35737416622125) (lf 139648916504660) (lf 1071971067906097200) (lf 35737416622125)) (node (lf 61028197523471) (lf 1080963977804431406) (lf 61028197523471) (lf 61028197523471)) (node (lf 140203907735727) (lf 107762542403652) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 9887797121270128132100) (lf 13086916643) (lf 828743704826249230) (lf 9887797121270128132100)) (node (lf 136901614280873) (lf 9150395795362336374814) (lf 136901614280873) (lf 136901614280873)) (node (lf 794697) (lf 1008905279020630068) (lf 794697) (lf 794697)) (node (lf 69826975260727) (lf 1130511268139532302) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 30238650327059) (lf 1116987276527599660) (lf 8707745989688981749780) (lf 30238650327059)) (node (lf 17114325151) (lf 783718699776720936) (lf 17114325151) (lf 17114325151)) (node (lf 843811) (lf 963875879145553984) (lf 843811) (lf 843811)) (node (lf 14093884496544902529086) (lf 138001863180326) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 88859811120685952352403462) (lf 918844286085726280) (lf 1044942872669356068) (lf 88859811120685952352403462)) (node (lf 57729259986953) (lf 1080963977670213676) (lf 57729259986953) (lf 57729259986953)) (node (lf 136904835915945) (lf 9298167931624653324364) (lf 136904835915945) (lf 136904835915945)) (node (lf 3473693) (lf 1107994370387132486) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4630814725) (lf 3375457) (lf 7305793433487435923464) (lf 4630814725)) (node (lf 16308920467) (lf 1135030259721961539) (lf 1098992670636671056) (lf 16308920467)) (node (lf 15101206733) (lf 918829986730311726) (lf 15101206733) (lf 15101206733)) (node (lf 132507057856721) (lf 882790748243132424) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 9961593105863866925062) (lf 86867056287774) (lf 936826793187655694) (lf 9961593105863866925062)) (node (lf 2056381) (lf 1080973872335487006) (lf 2056381) (lf 2056381)) (node (lf 2056403) (lf 864791189650931766) (lf 2056403) (lf 2056403)) (node (lf 140204310421687) (lf 138001058529300) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 7896026205551422750854) (lf 1116988376039227438) (lf 882787994900414486) (lf 7896026205551422750854)) (node (lf 581699) (lf 864783493069537320) (lf 581699) (lf 581699)) (node (lf 8929278100447367282850) (lf 1080987068756918336) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 17114603713) (lf 107762541953072) (lf 17114603713) (lf 17114603713))) (node (node (lf 127555698237576) (lf 1144024267454660680) (lf 1108016358136594468) (lf 127555698237576)) (node (lf 128107132035269) (lf 900814489111822380) (lf 128107132035269) (lf 128107132035269)) (node (lf 9150666052579047833768) (lf 1117010363385823310) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3227943) (lf 1108013062084804712) (lf 3227943) (lf 3227943)))) (node (node (node (lf 2617434119) (lf 3309933) (lf 5534689831825006821388) (lf 2617434119)) (node (lf 1098981675319574676) (lf 6346436652957855711262) (lf 8781587036667273412678) (lf 1098981675319574676)) (node (lf 1761367) (lf 1116988373153251374) (lf 1761367) (lf 1761367)) (node (lf 2007157) (lf 698140415009931276) (lf 2007157) (lf 2007157))) (node (node (lf 1712269) (lf 783718698635870248) (lf 8781587005880947834894) (lf 1712269)) (node (lf 4094074925) (lf 131951999221790) (lf 4094074925) (lf 4094074925)) (node (lf 16980386013) (lf 131953609785398) (lf 16980386013) (lf 16980386013)) (node (lf 8121131113) (lf 936833944711200790) (lf 8121131113) (lf 8121131113))) (node (node (lf 1288063580368977934) (lf 864791194952532022) (lf 9076680872263355498518) (lf 1288063580368977934)) (node (lf 125907840311429) (lf 131952670261288) (lf 125907840311429) (lf 125907840311429)) (node (lf 15906676933) (lf 1008916274136907848) (lf 15906676933) (lf 15906676933)) (node (lf 1135043461647171776) (lf 138005219033136) (lf 1135043461647171776) (lf 1135043461647171776))) (node (node (lf 24741897609229) (lf 5637783619) (lf 936856480001851430) (lf 24741897609229)) (node (lf 1053954476615417994) (lf 1116987273641574444) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 13429720636300764741676) (lf 1144031961552699476) (lf 13429720636300764741676) (lf 13429720636300764741676)) (node (lf 3359031) (lf 8559919828922833928200) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 548871) (lf 3162439) (lf 101164196855816) (lf 548871)) (node (lf 61026049810447) (lf 123158389325908) (lf 891820483057057840) (lf 61026049810447)) (node (lf 8707800064226900869260) (lf 7527082325669036064814) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 9298240007367613317292) (lf 1117024664016584800) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1138699) (lf 3416479) (lf 1107962482066325516) (lf 1138699)) (node (lf 9076653869361651925142) (lf 783713202218582046) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510272597) (lf 1080969475765305396) (lf 6510272597) (lf 6510272597)) (node (lf 1135043461982863540) (lf 1098963530625744908) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 5704687637) (lf 864785697394393132) (lf 1044916484390125588) (lf 5704687637)) (node (lf 4228243487) (lf 7379472340983537303592) (lf 4228243487) (lf 4228243487)) (node (lf 1843297) (lf 1080973874617188416) (lf 1843297) (lf 1843297)) (node (lf 2072701) (lf 138004547862564) (lf 2072701) (lf 2072701))) (node (node (lf 88253503491431971867082756) (lf 1008911876090257472) (lf 114354578391076) (lf 88253503491431971867082756)) (node (lf 8486466154191170060422) (lf 8264925065921484406828) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1108016365787996358) (lf 1135019264605536332) (lf 1108016365787996358) (lf 1108016365787996358)) (node (lf 3244301) (lf 1130533261996294212) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1597587) (lf 3342673) (lf 882780298319101960) (lf 1597587)) (node (lf 1369121227842879528) (lf 1117010363385823267) (lf 1071984262045827120) (lf 1369121227842879528)) (node (lf 1712209) (lf 7527136368864564609070) (lf 1712209) (lf 1712209)) (node (lf 9372026984762366017710) (lf 698136016694919176) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 13758472325) (lf 878296495940796446) (lf 78067876003854) (lf 13758472325)) (node (lf 1116994424628740264) (lf 819741999237611550) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 778333) (lf 1080981570393391156) (lf 778333) (lf 778333)) (node (lf 69826975031351) (lf 1044920335231418382) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 100615985488019) (lf 864786796906020910) (lf 8560226080294565445652) (lf 100615985488019)) (node (lf 1441187619047702576) (lf 9150368779262130241576) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1990885) (lf 1135012667535769664) (lf 1990885) (lf 1990885)) (node (lf 17114783983) (lf 138002668584998) (lf 17114783983) (lf 17114783983))) (node (node (lf 57727112241189) (lf 109956800512035) (lf 1062958370958917668) (lf 57727112241189)) (node (lf 7047028805) (lf 7379562415175108132908) (lf 7047028805) (lf 7047028805)) (node (lf 132506789388457) (lf 1144046260438679628) (lf 132506789388457) (lf 132506789388457)) (node (lf 3408159) (lf 1062963871671484496) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13221568645) (lf 3539297) (lf 9076680864566774104072) (lf 13221568645)) (node (lf 64324987297813) (lf 1144037463741677664) (lf 1099009163311087726) (lf 64324987297813)) (node (lf 1728595) (lf 9150503890549486485550) (lf 1728595) (lf 1728595)) (node (lf 1990771) (lf 936833943771676680) (lf 1990771) (lf 1990771))) (node (node (lf 10671480967) (lf 131952335372318) (lf 936826793187737614) (lf 10671480967)) (node (lf 2056383) (lf 918821191039942686) (lf 2056383) (lf 2056383)) (node (lf 9224371956932425629850) (lf 9150449851752004452406) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 140204310192311) (lf 936833944576983060) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 153933104447496) (lf 864790095440904244) (lf 882787994900496406) (lf 153933104447496)) (node (lf 1630403) (lf 9371810772940340330536) (lf 1630403) (lf 1630403)) (node (lf 7047258181) (lf 1117024661869101120) (lf 7047258181) (lf 7047258181)) (node (lf 16980517089) (lf 114359611818032) (lf 16980517089) (lf 16980517089))) (node (node (lf 3154485291) (lf 112163272949836) (lf 114354578391078) (lf 3154485291)) (node (lf 1044949476249747652) (lf 9150485875051465343020) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16040960235) (lf 1135030259721961550) (lf 16040960235) (lf 16040960235)) (node (lf 3162411) (lf 1099008061853302892) (lf 3162411) (lf 3162411)))) (node (node (node (lf 10134560903) (lf 3342703) (lf 7674512144379207122956) (lf 10134560903)) (node (lf 65424633258023) (lf 7527028273677414498334) (lf 8707908152260916215888) (lf 65424633258023)) (node (lf 7986667543) (lf 9150548926545760272430) (lf 7986667543) (lf 7986667543)) (node (lf 68727597867093) (lf 137998104838156) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1543675923) (lf 900812295390167080) (lf 7674521155976508391444) (lf 1543675923)) (node (lf 8389107757) (lf 1080981568916996126) (lf 8389107757) (lf 8389107757)) (node (lf 6510338135) (lf 1008906378532257846) (lf 6510338135) (lf 6510338135)) (node (lf 16712130793) (lf 1071941933532561430) (lf 16712130793) (lf 16712130793))) (node (node (lf 10671546511) (lf 963870386754863158) (lf 8781587010278994346006) (lf 10671546511)) (node (lf 1026930679425286276) (lf 1134999473396285480) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7449944167) (lf 1144024264971288648) (lf 7449944167) (lf 7449944167)) (node (lf 3219847) (lf 114361558589520) (lf 3219847) (lf 3219847))) (node (node (lf 59926672416805) (lf 123151745400899) (lf 1044949469739221030) (lf 59926672416805)) (node (lf 44535388872717) (lf 131952938745900) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104127639725) (lf 1144037459110920276) (lf 139104127639725) (lf 139104127639725)) (node (lf 3391803) (lf 7674485120582419595272) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1138821) (lf 3293511) (lf 1062924286098178056) (lf 1138821)) (node (lf 91277957943850287122169894) (lf 16107724884) (lf 1098986069003108400) (lf 91277957943850287122169894)) (node (lf 61028331806795) (lf 1080962878292787246) (lf 61028331806795) (lf 61028331806795)) (node (lf 61030076637231) (lf 9372063005305799114848) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 13624500363) (lf 3539325) (lf 7674728317161321299980) (lf 13624500363)) (node (lf 106115288719541) (lf 9371729702649489375262) (lf 106115288719541) (lf 106115288719541)) (node (lf 794711) (lf 918833285667848244) (lf 794711) (lf 794711)) (node (lf 2023543) (lf 85221680906254) (lf 2023543) (lf 2023543))) (node (node (lf 98966046916740) (lf 94568939372588) (lf 1107966880112836628) (lf 98966046916740)) (node (lf 12953575599) (lf 7895981175048344272936) (lf 12953575599) (lf 12953575599)) (node (lf 15101305041) (lf 918839882334961728) (lf 15101305041) (lf 15101305041)) (node (lf 16980549869) (lf 138005084799012) (lf 16980549869) (lf 16980549869))) (node (node (lf 88255274414894044026257412) (lf 1116998271643877440) (lf 134148203610148) (lf 88255274414894044026257412)) (node (lf 4899528773) (lf 7379508371979579588652) (lf 4899528773) (lf 4899528773)) (node (lf 13282128667113555558440) (lf 131955086229580) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3244303) (lf 1130517868967493702) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1409359877) (lf 3211609) (lf 1071931485487235080) (lf 1409359877)) (node (lf 3691405331) (lf 1144031964036055126) (lf 1044942878038360132) (lf 3691405331)) (node (lf 12396644407632502292552) (lf 9150449847353957941294) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 1144045712696983726) (lf 85221278253064) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1171471) (lf 864780749256523806) (lf 891790796242845710) (lf 1171471)) (node (lf 499763) (lf 9297978755151535980574) (lf 499763) (lf 499763)) (node (lf 1810635) (lf 9150593965840568942644) (lf 1810635) (lf 1810635)) (node (lf 136905775538391) (lf 1130538755930636302) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 118208171532423) (lf 918829992434565166) (lf 82466593603606) (lf 118208171532423)) (node (lf 175926223011888) (lf 810740297540993064) (lf 175926223011888) (lf 175926223011888)) (node (lf 1990887) (lf 1116998268757901376) (lf 1990887) (lf 1990887)) (node (lf 17114833137) (lf 138004547862566) (lf 17114833137) (lf 17114833137))) (node (node (lf 26940786647049) (lf 963880282359513160) (lf 1044949469739221028) (lf 26940786647049)) (node (lf 5436416009) (lf 7896071249239915102252) (lf 5436416009) (lf 5436416009)) (node (lf 136905372803273) (lf 117653516222542) (lf 136905372803273) (lf 136905372803273)) (node (lf 3522847) (lf 1098992668690514000) (lf 3522847) (lf 3522847)))) (node (node (node (lf 882786900221427845) (lf 3309923) (lf 8560226073697495678984) (lf 882786900221427845)) (node (lf 101716973740181) (lf 139654084190334) (lf 8560181070686570725444) (lf 101716973740181)) (node (lf 14430134419) (lf 963865983540903982) (lf 14430134419) (lf 14430134419)) (node (lf 7986896979) (lf 1062934733338279944) (lf 7986896979) (lf 7986896979))) (node (node (lf 9597722761) (lf 1134996726899245086) (lf 936849887092932622) (lf 9597722761)) (node (lf 1400987) (lf 9298077834343338311710) (lf 1400987) (lf 1400987)) (node (lf 794717) (lf 9150485880549023481910) (lf 794717) (lf 794717)) (node (lf 9372063017957968232630) (lf 85222217777174) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 4093812749) (lf 963869287243235380) (lf 1107967979624464406) (lf 4093812749)) (node (lf 46734412161093) (lf 8265042157312772997160) (lf 46734412161093) (lf 46734412161093)) (node (lf 7315693605) (lf 9372062987713613070400) (lf 7315693605) (lf 7315693605)) (node (lf 16712081601) (lf 138004279394352) (lf 16712081601) (lf 16712081601))) (node (node (lf 11611234443) (lf 131955086876748) (lf 134148203610150) (lf 11611234443)) (node (lf 1044949476249731208) (lf 8265060173910305767468) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 15772246187) (lf 139654083887182) (lf 15772246187) (lf 15772246187)) (node (lf 3457327) (lf 1108016360619688046) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13355901063) (lf 3277173) (lf 76969035464716) (lf 13355901063)) (node (lf 11437260579116744491030) (lf 9150341752166807830558) (lf 9003074071839315427408) (lf 11437260579116744491030)) (node (lf 135804116164807) (lf 9298167915131978907694) (lf 135804116164807) (lf 135804116164807)) (node (lf 68727329169461) (lf 882790748511567884) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 12013707411) (lf 92369916166184) (lf 101165002162196) (lf 12013707411)) (node (lf 12685058221) (lf 1080987066475216926) (lf 12685058221) (lf 12685058221)) (node (lf 6376054863) (lf 1080981570527608886) (lf 6376054863) (lf 6376054863)) (node (lf 16712114361) (lf 10402267172) (lf 16712114361) (lf 16712114361))) (node (node (lf 1581215) (lf 1135007172595253302) (lf 12348342308) (lf 1581215)) (node (lf 56630151012359) (lf 1080987067146305576) (lf 56630151012359) (lf 56630151012359)) (node (lf 7986864231) (lf 1080987069293789256) (lf 7986864231) (lf 7986864231)) (node (lf 3318163) (lf 138004682702958) (lf 3318163) (lf 3318163))) (node (node (lf 90673421238059478307651596) (lf 136347495546915) (lf 1107999865461932070) (lf 90673421238059478307651596)) (node (lf 100344827939109294114947084) (lf 1080981569856520236) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104396091597) (lf 1135043453861691476) (lf 139104396091597) (lf 139104396091597)) (node (lf 3375425) (lf 828743704423596040) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1138823) (lf 3490125) (lf 882780298319020040) (lf 1138823)) (node (lf 130853629149326) (lf 136352529055828) (lf 1071965570347876400) (lf 130853629149326)) (node (lf 52232238784527) (lf 819750794927980590) (lf 52232238784527) (lf 52232238784527)) (node (lf 13503516619794991923246) (lf 1144052859924365436) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 5167489035) (lf 3441023) (lf 8560226075896518934540) (lf 5167489035)) (node (lf 136902151184567) (lf 810734799982854174) (lf 136902151184567) (lf 136902151184567)) (node (lf 8120967253) (lf 1008905279020580916) (lf 8120967253) (lf 8120967253)) (node (lf 69827109511255) (lf 137998239137806) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 2080563207) (lf 1008900885470511148) (lf 1044936278552674324) (lf 2080563207)) (node (lf 12819292319) (lf 7084333443002902364200) (lf 12819292319) (lf 12819292319)) (node (lf 876645) (lf 9150503900445091135552) (lf 876645) (lf 876645)) (node (lf 16980484285) (lf 16844718118) (lf 16980484285) (lf 16980484285))) (node (node (lf 88858040197222780681601030) (lf 1135012667535679552) (lf 127555697704996) (lf 88858040197222780681601030)) (node (lf 57729796874311) (lf 1080962878158569516) (lf 57729796874311) (lf 57729796874311)) (node (lf 136905372803303) (lf 8265105227498765598796) (lf 136905372803303) (lf 136905372803303)) (node (lf 3424537) (lf 1130533262130511942) (lf 3424537) (lf 3424537)))) (node (node (node (lf 2483134469) (lf 3473755) (lf 936849886690279432) (lf 2483134469)) (node (lf 12148170899) (lf 1117015863829921888) (lf 1107994372333289542) (lf 12148170899)) (node (lf 1513262256791060552) (lf 900815588623450158) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 16175194345) (lf 85221278351368) (lf 16175194345) (lf 16175194345))) (node (node (lf 43432789794823) (lf 918823944785068062) (lf 1071934784022020110) (lf 43432789794823)) (node (lf 1564861) (lf 1080969474288910366) (lf 1564861) (lf 1564861)) (node (lf 1827019) (lf 1135039059573309492) (lf 1827019) (lf 1827019)) (node (lf 136905775440087) (lf 85222083657748) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 963857191810515078) (lf 95663149137955) (lf 1044917583901655062) (lf 963857191810515078)) (node (lf 1581245) (lf 8264961092519480180776) (lf 1581245) (lf 1581245)) (node (lf 1925315) (lf 1080981571198697536) (lf 1925315) (lf 1925315)) (node (lf 17114800353) (lf 135250333057062) (lf 17114800353) (lf 17114800353))) (node (node (lf 128105521160329) (lf 131954818703432) (lf 1107999865461932068) (lf 128105521160329)) (node (lf 128106595147973) (lf 9298023798844391161900) (lf 128106595147973) (lf 128106595147973)) (node (lf 9150666052579048063176) (lf 138546787287118) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3309861) (lf 1130533264412213352) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4764803079) (lf 3228009) (lf 9076734907762302648328) (lf 4764803079)) (node (lf 846777897163571348) (lf 1144050657881211000) (lf 9076734940747651481668) (lf 846777897163571348)) (node (lf 7852433477) (lf 1144009971320078382) (lf 7852433477) (lf 7852433477)) (node (lf 16577880275) (lf 1098963530357309448) (lf 16577880275) (lf 16577880275))) (node (node (lf 14026924169) (lf 774711505823563816) (lf 8560172033800502018062) (lf 14026924169)) (node (lf 4362575925) (lf 131951999172638) (lf 4362575925) (lf 4362575925)) (node (lf 8389369933) (lf 9298077847537477845046) (lf 8389369933) (lf 8389369933)) (node (lf 2039929) (lf 137998776008726) (lf 2039929) (lf 2039929))) (node (node (lf 156136825651220) (lf 1116991674574110772) (lf 7305793441184017317910) (lf 156136825651220)) (node (lf 97926681115941660810297348) (lf 9371846801737359360040) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906709733) (lf 109956800561224) (lf 15906709733) (lf 15906709733)) (node (lf 1144052860462170304) (lf 138004682096688) (lf 1144052860462170304) (lf 1144052860462170304))) (node (node (lf 15771984011) (lf 1135019267223158860) (lf 114361557975078) (lf 15771984011)) (node (lf 5302214667) (lf 9371864818334892130348) (lf 5302214667) (lf 5302214667)) (node (lf 68726792478765) (lf 1008923970718318676) (lf 68726792478765) (lf 68726792478765)) (node (lf 3309873) (lf 5534653800828964536328) (lf 3309873) (lf 3309873)))) (node (node (node (lf 9740205152082650513412) (lf 3277175) (lf 936825693676011532) (lf 9740205152082650513412)) (node (lf 11437512784544503480342) (lf 7084324430306089467934) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 122609976533143) (lf 1144046258425413678) (lf 122609976533143) (lf 122609976533143)) (node (lf 136905641320629) (lf 936833944040112140) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 14161436819) (lf 1116985077504344104) (lf 101165002178580) (lf 14161436819)) (node (lf 1564735) (lf 1117024659587399710) (lf 1564735) (lf 1564735)) (node (lf 6375989279) (lf 9298167919530025418806) (lf 6375989279) (lf 6375989279)) (node (lf 1024123) (lf 107762541953060) (lf 1024123) (lf 1024123))) (node (node (lf 1335331) (lf 900827140743299136) (lf 127550328455204) (lf 1335331)) (node (lf 98531217821732469624815622) (lf 1117024660258488360) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7986798631) (lf 1117024662405972040) (lf 7986798631) (lf 7986798631)) (node (lf 3482023) (lf 138005219573878) (lf 3482023) (lf 3482023))) (node (node (lf 1062952877763674252) (lf 138549404860494) (lf 107764488110128) (lf 1062952877763674252)) (node (lf 114912724033677) (lf 9298167914032467279916) (lf 114912724033677) (lf 114912724033677)) (node (lf 139104127590573) (lf 9150593984532266614870) (lf 139104127590573) (lf 139104127590573)) (node (lf 3522881) (lf 8781316786604770230280) (lf 3522881) (lf 3522881)))))) (node (node (node (node (node (lf 286725) (lf 3260741) (lf 7674521149379438624776) (lf 286725)) (node (lf 61026184060943) (lf 117658683621460) (lf 130854232637488) (lf 61026184060943)) (node (lf 130305886822541) (lf 9298276000423524368428) (lf 130305886822541) (lf 130305886822541)) (node (lf 8855504637150434525356) (lf 1144046261109768278) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 13490004101) (lf 3219847) (lf 891789696731316236) (lf 13490004101)) (node (lf 135802505322647) (lf 9150359766565317345310) (lf 135802505322647) (lf 135802505322647)) (node (lf 1108003719927611542) (lf 864790090139303988) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 139104664461493) (lf 1130533258238197772) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 434197) (lf 878297596391964716) (lf 882786895388868628) (lf 434197)) (node (lf 4228309039) (lf 9372080983420424912926) (lf 4228309039) (lf 4228309039)) (node (lf 17114587351) (lf 9372080996614564446262) (lf 17114587351) (lf 17114587351)) (node (lf 2089211) (lf 127553751547940) (lf 2089211) (lf 2089211))) (node (node (lf 1400995) (lf 963875879145439267) (lf 12348424228) (lf 1400995)) (node (lf 1035945575462789314) (lf 7527055302971760164908) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16577847527) (lf 1008918473160114252) (lf 16577847527) (lf 16577847527)) (node (lf 3227913) (lf 1044942876092203076) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1335435) (lf 3244369) (lf 1071931485487153160) (lf 1335435)) (node (lf 35737416622121) (lf 139646433132611) (lf 1098992666072973360) (lf 35737416622121)) (node (lf 100949364644900102929465414) (lf 9150404811357684154414) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 140203773485231) (lf 129752774959212) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 11610988683) (lf 136350381572163) (lf 9002677718788222386190) (lf 11610988683)) (node (lf 136902151184553) (lf 9297969747952281223198) (lf 136902151184553) (lf 136902151184553)) (node (lf 991329) (lf 131953475616820) (lf 991329) (lf 991329)) (node (lf 65428660084791) (lf 891797947900542990) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 47830836371475) (lf 1116999921515298860) (lf 8781532965983954173972) (lf 47830836371475)) (node (lf 9371810785588483047582) (lf 7895990182247599030312) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 106994141370981130044981282) (lf 1008911876090347584) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 14093884496544902398014) (lf 108862053597222) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1384489) (lf 109956397858851) (lf 1098986069003108388) (lf 1384489)) (node (lf 5436416069) (lf 9150404810258172526636) (lf 5436416069) (lf 5436416069)) (node (lf 128108608430249) (lf 9371954907919625748556) (lf 128108608430249) (lf 128108608430249)) (node (lf 3490077) (lf 1130538759688732742) (lf 3490077) (lf 3490077)))) (node (node (node (lf 78582687194285503361908741) (lf 3408225) (lf 7674728314962298044424) (lf 78582687194285503361908741)) (node (lf 8929043885775664726162) (lf 1135030264486920288) (lf 1107999869891428432) (lf 8929043885775664726162)) (node (lf 16174948557) (lf 918829987132964910) (lf 16174948557) (lf 16174948557)) (node (lf 16175177937) (lf 1130511267736879112) (lf 16175177937) (lf 16175177937))) (node (node (lf 9961593105864873598982) (lf 107212987596830) (lf 1044913185855160334) (lf 9961593105864873598982)) (node (lf 1564851) (lf 9150485867354883948574) (lf 1564851) (lf 1564851)) (node (lf 1728667) (lf 7896071254737473241142) (lf 1728667) (lf 1728667)) (node (lf 135805995245751) (lf 882790749048438804) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 188437) (lf 1135002774548742190) (lf 936831191234166806) (lf 188437)) (node (lf 614467) (lf 7896071247040891846696) (lf 614467) (lf 614467)) (node (lf 1876069) (lf 9150593972437638709312) (lf 1876069) (lf 1876069)) (node (lf 16980582641) (lf 138001863180336) (lf 16980582641) (lf 16980582641))) (node (node (lf 127555698237576) (lf 112161125417036) (lf 12348424230) (lf 127555698237576)) (node (lf 114912455598217) (lf 7896107278036934131756) (lf 114912455598217) (lf 114912455598217)) (node (lf 9150666052578913616040) (lf 1135024762163740750) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3260711) (lf 1130538761970434152) (lf 3260711) (lf 3260711)))) (node (node (node (lf 4764917767) (lf 3342701) (lf 666609713886167052) (lf 4764917767)) (node (lf 1098981675520925844) (lf 6420223629252828135454) (lf 9002947965552190685254) (lf 1098981675520925844)) (node (lf 5839151175) (lf 1135002771931168814) (lf 5839151175) (lf 5839151175)) (node (lf 68727597867123) (lf 85221546688524) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1712265) (lf 810740302842593320) (lf 9002947934765865107470) (lf 1712265)) (node (lf 499765) (lf 1116979577060229150) (lf 499765) (lf 499765)) (node (lf 16980353229) (lf 1116992771199713334) (lf 16980353229) (lf 16980353229)) (node (lf 16712130805) (lf 936831194120192022) (lf 16712130805) (lf 16712130805))) (node (node (lf 1288081172555022350) (lf 900819991971561526) (lf 7674737329858134196246) (lf 1288081172555022350)) (node (lf 1026932878649893058) (lf 1008898681950863400) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 16443547845) (lf 131954817794120) (lf 16443547845) (lf 16443547845)) (node (lf 3162371) (lf 107764488822852) (lf 3162371) (lf 3162371))) (node (node (lf 59926403964941) (lf 13086916686) (lf 1044942872669356070) (lf 59926403964941)) (node (lf 1679437) (lf 1144008871808450604) (lf 1679437) (lf 1679437)) (node (lf 132507057873101) (lf 131956428505172) (lf 132507057873101) (lf 132507057873101)) (node (lf 3408183) (lf 639585916293333000) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 155659) (lf 3211591) (lf 882780298319003656) (lf 155659)) (node (lf 34637770711055) (lf 16106815523) (lf 936856480001851440) (lf 34637770711055)) (node (lf 8707854109071898132620) (lf 810743595673223214) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1957999) (lf 1135039062526099552) (lf 1957999) (lf 1957999))) (node (node (lf 1006739467) (lf 3441021) (lf 882806691430170636) (lf 1006739467)) (node (lf 1107986675685277846) (lf 7895990176750040891422) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 8120885333) (lf 900818887158333492) (lf 8120885333) (lf 8120885333)) (node (lf 1117027414004498612) (lf 1130537656284774412) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 98966046916740) (lf 900814494413422636) (lf 1062930883168043028) (lf 98966046916740)) (node (lf 8523341871) (lf 7527046293573482151976) (lf 8523341871) (lf 8523341871)) (node (lf 1585320401457348688) (lf 9150485886046581620800) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 14020088513050675216444) (lf 130852286480420) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 88255274414894044227608610) (lf 1008913531800387648) (lf 127550328537124) (lf 88255274414894044227608610)) (node (lf 1035945575395639430) (lf 1080959579623637036) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1908841) (lf 1144026463994495052) (lf 1908841) (lf 1908841)) (node (lf 3326221) (lf 1071964473856475204) (lf 3326221) (lf 3326221)))) (node (node (node (lf 7158066364012550996100) (lf 3162451) (lf 891787497708060680) (lf 7158066364012550996100)) (node (lf 1369129474381430824) (lf 1117010366271782998) (lf 1099005860212703280) (lf 1369129474381430824)) (node (lf 44535523156041) (lf 864786791604420654) (lf 44535523156041) (lf 44535523156041)) (node (lf 1080995317913796782) (lf 1130481580922486792) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 13758734477) (lf 783715955963707422) (lf 78068547092494) (lf 13758734477)) (node (lf 1116998273120780456) (lf 7896026205547059920926) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 12765696389844770111562) (lf 9150548929844295155764) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 113039213253971786519593014) (lf 1062934733740933134) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 118208171532435) (lf 900815587817930787) (lf 9002947938064399990804) (lf 118208171532435)) (node (lf 175926223028284) (lf 9297942731852075089960) (lf 175926223028284) (lf 175926223028284)) (node (lf 1876163) (lf 963875879145603136) (lf 1876163) (lf 1876163)) (node (lf 17114718399) (lf 127553751547942) (lf 17114718399) (lf 17114718399))) (node (node (lf 26940786663433) (lf 109962102210632) (lf 1071965570347876388) (lf 26940786663433)) (node (lf 4899512329) (lf 7527136367765052981292) (lf 4899512329) (lf 4899512329)) (node (lf 136904835899593) (lf 9298276018015710412876) (lf 136904835899593) (lf 136904835899593)) (node (lf 3440927) (lf 1130533262801600592) (lf 3440927) (lf 3440927)))) (node (node (node (lf 10000375941) (lf 3162467) (lf 7674737322161552801800) (lf 10000375941)) (node (lf 11363464594523139899412) (lf 136355549307000) (lf 1108016362565845102) (lf 11363464594523139899412)) (node (lf 5839167571) (lf 9298077843139431333934) (lf 5839167571) (lf 5839167571)) (node (lf 7986913395) (lf 1130517864806744072) (lf 7986913395) (lf 7986913395))) (node (node (lf 11745222791) (lf 131954482855966) (lf 1044913185855242254) (lf 11745222791)) (node (lf 1466539) (lf 8265060166213724373022) (lf 1466539) (lf 1466539)) (node (lf 6510321749) (lf 9371810780636921724982) (lf 6510321749) (lf 6510321749)) (node (lf 135805189939383) (lf 1044920335634071572) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1302683) (lf 918833290969448500) (lf 891795194289455126) (lf 1302683)) (node (lf 1663171) (lf 900812289685913640) (lf 1663171) (lf 1663171)) (node (lf 7047258149) (lf 1135039060378615872) (lf 7047258149) (lf 7047258149)) (node (lf 16980517057) (lf 114357464334384) (lf 16980517057) (lf 16980517057))) (node (node (lf 7181033515) (lf 963882483530252364) (lf 127550328537126) (lf 7181033515)) (node (lf 936859236700815496) (lf 9298059827641410191404) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 15906726091) (lf 1144037459110920270) (lf 15906726091) (lf 15906726091)) (node (lf 3375405) (lf 1130537662727225452) (lf 3375405) (lf 3375405)))) (node (node (node (lf 13355786375) (lf 3482023) (lf 675616912335618060) (lf 13355786375)) (node (lf 65424633258007) (lf 756691604454309918) (lf 8781695128555888640080) (lf 65424633258007)) (node (lf 65426781003847) (lf 9298122879135705120814) (lf 65426781003847) (lf 65426781003847)) (node (lf 68727597867061) (lf 85221546786828) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 3422724115) (lf 900812289283219496) (lf 8781325800401094754324) (lf 3422724115)) (node (lf 1024061) (lf 9150548917749667250206) (lf 1024061) (lf 1024061)) (node (lf 6510338127) (lf 131953609834550) (lf 6510338127) (lf 6510338127)) (node (lf 16712130745) (lf 1107970730551590934) (lf 16712130745) (lf 16712130745))) (node (node (lf 12819095703) (lf 1008906383028650038) (lf 9002947939163911618582) (lf 12819095703)) (node (lf 1026932878448541828) (lf 1080981569588084776) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7986815079) (lf 8265105225299742343240) (lf 7986815079) (lf 7986815079)) (node (lf 3227907) (lf 138002669437008) (lf 3227907) (lf 3227907))) (node (node (lf 33538393350157) (lf 123158389325902) (lf 1062963868517138470) (lf 33538393350157)) (node (lf 59928820162573) (lf 1116987273641623596) (lf 59928820162573) (lf 59928820162573)) (node (lf 130307900154029) (lf 136355548954708) (lf 130307900154029) (lf 130307900154029)) (node (lf 3473723) (lf 8559928836122088685576) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1204357) (lf 3342663) (lf 1098953083654012936) (lf 1204357)) (node (lf 91277957943850287122169870) (lf 136347495596067) (lf 936857579513495600) (lf 91277957943850287122169870)) (node (lf 44535523139599) (lf 7084369475098456277038) (lf 44535523139599) (lf 44535523139599)) (node (lf 69826438291535) (lf 9372081019704308629600) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 7453250302387237781643) (lf 3359103) (lf 8560172032700990390284) (lf 7453250302387237781643)) (node (lf 101717107974313) (lf 6715425577628246376478) (lf 101717107974313) (lf 101717107974313)) (node (lf 712777) (lf 9150503893848021368884) (lf 712777) (lf 712777)) (node (lf 69827109511283) (lf 137998239039502) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 12080816260) (lf 107213927071788) (lf 882806691967041556) (lf 12080816260)) (node (lf 12953575583) (lf 8264916056523206393896) (lf 12953575583) (lf 12953575583)) (node (lf 1843421) (lf 918839882737614912) (lf 1843421) (lf 1843421)) (node (lf 16980549853) (lf 135250333057060) (lf 16980549853) (lf 16980549853))) (node (node (lf 30239724216359) (lf 1116998268757762112) (lf 135247849455652) (lf 30239724216359)) (node (lf 57729259987013) (lf 7527082324569524437036) (lf 57729259987013) (lf 57729259987013)) (node (lf 108807751456828358694338600) (lf 1117004865827668044) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3326223) (lf 1044943975603830854) (lf 3326223) (lf 3326223)))) (node (node (node (lf 2483101701) (lf 3277145) (lf 1098953083654111240) (lf 2483101701)) (node (lf 7717969971) (lf 131956429054048) (lf 1062957276547874884) (lf 7717969971)) (node (lf 12396644407632502292552) (lf 9298023799943902789678) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 132507192107241) (lf 137997836386312) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 25840603750411) (lf 864777994370547742) (lf 936826793187639310) (lf 25840603750411)) (node (lf 516147) (lf 9371765731446508404766) (lf 516147) (lf 516147)) (node (lf 2056413) (lf 9298167918430513791028) (lf 2056413) (lf 2056413)) (node (lf 136905775538359) (lf 85222083559444) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 118209782210711) (lf 918841538044854318) (lf 101165136379926) (lf 118209782210711)) (node (lf 12953575609) (lf 9150395800859894513704) (lf 12953575609) (lf 12953575609)) (node (lf 1892547) (lf 1135012667535818816) (lf 1892547) (lf 1892547)) (node (lf 17114833121) (lf 130852286480422) (lf 17114833121) (lf 17114833121))) (node (node (lf 57727649128485) (lf 1008916278633300040) (lf 1062963868517138468) (lf 57727649128485)) (node (lf 57729796874249) (lf 8265006130714777223212) (lf 57729796874249) (lf 57729796874249)) (node (lf 136905372803241) (lf 123151745450062) (lf 136905372803241) (lf 136905372803241)) (node (lf 3178789) (lf 1130537660848177232) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1105927) (lf 3342691) (lf 8707800026287440527368) (lf 1105927)) (node (lf 103916265447573) (lf 1135043456478969976) (lf 9076689904751377694788) (lf 103916265447573)) (node (lf 16309182611) (lf 131953072914478) (lf 16309182611) (lf 16309182611)) (node (lf 7986896947) (lf 1130533257969762312) (lf 7986896947) (lf 7986896947))) (node (node (lf 1171597) (lf 1134993975838007326) (lf 1071957875914293262) (lf 1171597)) (node (lf 2056363) (lf 86867056377886) (lf 2056363) (lf 2056363)) (node (lf 6241820749) (lf 9371846809433940754486) (lf 6241820749) (lf 6241820749)) (node (lf 9150697582724241866934) (lf 137998775910422) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 6241296397) (lf 1008905279020367907) (lf 891813891356016662) (lf 6241296397)) (node (lf 97926681115943860034904130) (lf 1080973873006575656) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7852564549) (lf 9372081002112122585152) (lf 7852564549) (lf 7852564549)) (node (lf 16711950529) (lf 129752774836272) (lf 16711950529) (lf 16711950529))) (node (node (lf 15772000427) (lf 131955087138892) (lf 135247849455654) (lf 15772000427)) (node (lf 1663051) (lf 1080976072298299436) (lf 1663051) (lf 1663051)) (node (lf 9224444023324234301610) (lf 1135043453861691470) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3178801) (lf 1130538762373087342) (lf 3178801) (lf 3178801)))) (node (node (node (lf 891795199122014343) (lf 3309941) (lf 101164465291276) (lf 891795199122014343)) (node (lf 11437512784544503578662) (lf 9297915704756752678942) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 118211661586583) (lf 9371954891426951331886) (lf 118211661586583) (lf 118211661586583)) (node (lf 112434676557187077582389332) (lf 1130511268005314572) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 14161191059) (lf 1008898681950502947) (lf 891794094777729044) (lf 14161191059)) (node (lf 16980091061) (lf 9150593953745941037086) (lf 16980091061) (lf 16980091061)) (node (lf 8523604055) (lf 9150548930943806783542) (lf 8523604055) (lf 8523604055)) (node (lf 136905641238713) (lf 16844718116) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1843359) (lf 1144014371850010678) (lf 107756703236132) (lf 1843359)) (node (lf 98531217821735768226848834) (lf 9150593959243499175976) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7449927751) (lf 9150593976835685220424) (lf 7449927751) (lf 7449927751)) (node (lf 3326211) (lf 134152767889524) (lf 3326211) (lf 3326211))) (node (node (lf 103365704237196) (lf 136350381572174) (lf 1062977062656868390) (lf 103365704237196)) (node (lf 130305886871749) (lf 9150548925446248644652) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104396091565) (lf 1144050653250650196) (lf 139104396091565) (lf 139104396091565)) (node (lf 3408193) (lf 7231790284410349322248) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1204359) (lf 3359055) (lf 891787497707978760) (lf 1204359)) (node (lf 1071961176664260750) (lf 138549404860500) (lf 1107994367903711280) (lf 1071961176664260750)) (node (lf 61028331806735) (lf 819750795330633774) (lf 61028331806735) (lf 61028331806735)) (node (lf 140203907735787) (lf 9372081032898448162936) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 3020005381) (lf 3473791) (lf 8707800028486463782924) (lf 3020005381)) (node (lf 136901614297257) (lf 7896017198347805163550) (lf 136901614297257) (lf 136901614297257)) (node (lf 794709) (lf 131953475567668) (lf 794709) (lf 794709)) (node (lf 69827109511223) (lf 101165472792590) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 3691241495) (lf 1008913530458210348) (lf 1062950677062189076) (lf 3691241495)) (node (lf 17114325175) (lf 7379481348182792060968) (lf 17114325175) (lf 17114325175)) (node (lf 942181) (lf 9298077853035035983936) (lf 942181) (lf 942181)) (node (lf 9335178535360133824700) (lf 12349300774) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 88859811120685952419553314) (lf 1135014321366990912) (lf 129754720993316) (lf 88859811120685952419553314)) (node (lf 44535120453641) (lf 9297969755648862617644) (lf 44535120453641) (lf 44535120453641)) (node (lf 132506789404873) (lf 9150548943038434689100) (lf 132506789404873) (lf 132506789404873)) (node (lf 3375389) (lf 1071965573368102982) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4630618117) (lf 3490139) (lf 1044936277747367944) (lf 4630618117)) (node (lf 16308936883) (lf 1117015860944044099) (lf 1044949475108126800) (lf 16308936883)) (node (lf 123709085556937) (lf 7896107279136445759534) (lf 123709085556937) (lf 123709085556937)) (node (lf 132507192074449) (lf 137997836484616) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 43433863667727) (lf 107212987547678) (lf 1098956382188896270) (lf 43433863667727)) (node (lf 1548467) (lf 9150449838557864919070) (lf 1548467) (lf 1548467)) (node (lf 2056415) (lf 9372062981116543303732) (lf 2056415) (lf 2056415)) (node (lf 136905775440055) (lf 137998641790996) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 963870386419851410) (lf 1008901984982138926) (lf 1107967979624366102) (lf 963870386419851410)) (node (lf 1581241) (lf 9150404808059149271080) (lf 1581241) (lf 1581241)) (node (lf 1925283) (lf 9150548936441364922432) (lf 1925283) (lf 1925283)) (node (lf 17114800321) (lf 138005219033126) (lf 17114800321) (lf 17114800321))) (node (node (lf 12349415560) (lf 1117002669690388552) (lf 1062977062656868388) (lf 12349415560)) (node (lf 110514274869385) (lf 9371810775139363586092) (lf 110514274869385) (lf 110514274869385)) (node (lf 9150666052579048063144) (lf 139646433132622) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3326245) (lf 1071984265065775208) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1543626759) (lf 3309929) (lf 8707908112678497615880) (lf 1543626759)) (node (lf 1098981675520925874) (lf 1144052854756982908) (lf 8781695121958818873412) (lf 1098981675520925874)) (node (lf 5704818709) (lf 963865983540953134) (lf 5704818709) (lf 5704818709)) (node (lf 16577880243) (lf 1107970729612066824) (lf 16577880243) (lf 16577880243))) (node (node (lf 1712271) (lf 774711499381112872) (lf 7674737325460087685134) (lf 1712271)) (node (lf 4362575917) (lf 1116979577060179998) (lf 4362575917) (lf 4362575917)) (node (lf 761933) (lf 9371864823832450269238) (lf 761933) (lf 761933)) (node (lf 66528440393833) (lf 101165472858134) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 156136825651212) (lf 1135006073083625524) (lf 7674728322658879438870) (lf 156136825651212)) (node (lf 97926681115943859833552900) (lf 918826688195428392) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443580645) (lf 963880277192065096) (lf 16443580645) (lf 16443580645)) (node (lf 1144052860462039232) (lf 134150821412912) (lf 1144052860462039232) (lf 1144052860462039232))) (node (node (lf 8633859947400709554314) (lf 1144026466477916236) (lf 127555697704998) (lf 8633859947400709554314)) (node (lf 15772262603) (lf 94563637772332) (lf 15772262603) (lf 15772262603)) (node (lf 68726792429645) (lf 131955757334612) (lf 68726792429645) (lf 68726792429645)) (node (lf 3277107) (lf 630578717172793352) (lf 3277107) (lf 3277107)))) (node (node (node (lf 11342520455) (lf 3309943) (lf 1044912086343516172) (lf 11342520455)) (node (lf 135802102669491) (lf 7527046288075924013086) (lf 135802102669491) (lf 135802102669491)) (node (lf 135804116066455) (lf 9298276001523035996206) (lf 135804116066455) (lf 135804116066455)) (node (lf 139104664576181) (lf 1130517865075179532) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 7748434236364146507923) (lf 1134999476013858856) (lf 882786895388786708) (lf 7748434236364146507923)) (node (lf 4362592311) (lf 1135039058096914462) (lf 4362592311) (lf 4362592311)) (node (lf 8523603999) (lf 9371954895824997842998) (lf 8523603999) (lf 8523603999)) (node (lf 1040507) (lf 138001863180324) (lf 1040507) (lf 1040507))) (node (node (lf 303139) (lf 105564055650368) (lf 129749620146212) (lf 303139)) (node (lf 98531217821735768159698950) (lf 1135039058768003112) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 6912794663) (lf 1144046260170244168) (lf 6912794663) (lf 6912794663)) (node (lf 3514795) (lf 891820488761327684) (lf 3514795) (lf 3514795))) (node (node (lf 129754989961356) (lf 138551552344142) (lf 108863999754288) (lf 129754989961356)) (node (lf 130306960662733) (lf 9371954890327439704108) (lf 130306960662733) (lf 130306960662733)) (node (lf 130307497500845) (lf 9298167937122211463254) (lf 130307497500845) (lf 130307497500845)) (node (lf 3547567) (lf 675614714117668872) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 548869) (lf 3293509) (lf 8781325793804024987656) (lf 548869)) (node (lf 25841409253391) (lf 123156241842260) (lf 134152767569968) (lf 25841409253391)) (node (lf 8707854109071898132676) (lf 9372062976718496792620) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9298240007368015970476) (lf 9298276023513268551766) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 13490266249) (lf 3375485) (lf 936825693676109836) (lf 13490266249)) (node (lf 855785096552530070) (lf 9297933719155262193694) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 1108007568553853078) (lf 7896071253637961613364) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1135043461982863588) (lf 1071941932861472780) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 696341) (lf 810742501865848876) (lf 891794094777827348) (lf 696341)) (node (lf 4228309023) (lf 6420241649148895789096) (lf 4228309023) (lf 4228309023)) (node (lf 14967038111) (lf 900825484228100160) (lf 14967038111) (lf 14967038111)) (node (lf 2056435) (lf 138004279394340) (lf 2056435) (lf 2056435))) (node (node (lf 1466531) (lf 963875884313002048) (lf 107756703318052) (lf 1466531)) (node (lf 963880284776317062) (lf 783720898397323308) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16040911047) (lf 131955086180428) (lf 16040911047) (lf 16040911047)) (node (lf 3293449) (lf 1130531062973005892) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1597579) (lf 3260753) (lf 1098953083654029320) (lf 1597579)) (node (lf 35737416605737) (lf 139651063988308) (lf 1107999865461932080) (lf 35737416605737)) (node (lf 100949364644900102929465358) (lf 9297978763947629002798) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 140203773452463) (lf 698134917183275016) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 13758472331) (lf 756694358199435294) (lf 675618011847245838) (lf 13758472331)) (node (lf 864792845495992488) (lf 7084369466302363254814) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 991305) (lf 1116991671688134708) (lf 991305) (lf 991305)) (node (lf 69826975162455) (lf 936833944174329870) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 47832447049751) (lf 1144008874291871788) (lf 7674737328758622568468) (lf 47832447049751)) (node (lf 1581121) (lf 8264925063722461151272) (lf 1581121) (lf 1581121)) (node (lf 1892581) (lf 131954280874048) (lf 1892581) (lf 1892581)) (node (lf 14093884496544365527102) (lf 138001997414438) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 26940786663461) (lf 109962102161480) (lf 936857579513495588) (lf 26940786663461)) (node (lf 57729796874309) (lf 9297978762848117375020) (lf 57729796874309) (lf 57729796874309)) (node (lf 136905372803301) (lf 1117024662674407500) (lf 136905372803301) (lf 136905372803301)) (node (lf 3522845) (lf 1044949473161969744) (lf 3522845) (lf 3522845)))) (node (node (node (lf 9463472261) (lf 3490145) (lf 8560172030501967134728) (lf 9463472261)) (node (lf 1482805) (lf 1144037461594194016) (lf 1099005864776204392) (lf 1482805)) (node (lf 15101206729) (lf 8265060175009817395246) (lf 15101206729) (lf 15101206729)) (node (lf 16175145169) (lf 891797947497889800) (lf 16175145169) (lf 16175145169))) (node (node (lf 10671480971) (lf 963859941058854942) (lf 1071934784022036494) (lf 10671480971)) (node (lf 1564843) (lf 9298059819944828796958) (lf 1564843) (lf 1564843)) (node (lf 2056395) (lf 8265006136212335362102) (lf 2056395) (lf 2056395)) (node (lf 140204310323415) (lf 1130511268542185492) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 188425) (lf 1144009973803499566) (lf 1107967979624382486) (lf 188425)) (node (lf 680003) (lf 8265006128515753967656) (lf 680003) (lf 680003)) (node (lf 7315726437) (lf 9298167925027583557696) (lf 7315726437) (lf 7315726437)) (node (lf 16980582625) (lf 108862053597232) (lf 16980582625) (lf 16980582625))) (node (node (lf 127555698237576) (lf 112155823800355) (lf 107756703318054) (lf 127555698237576)) (node (lf 128106595131529) (lf 8265042159511796252716) (lf 128106595131529) (lf 128106595131529)) (node (lf 1925227) (lf 131956428505166) (lf 1925227) (lf 1925227)) (node (lf 3309863) (lf 1071986464089030764) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4765048839) (lf 3244399) (lf 828743704692031500) (lf 4765048839)) (node (lf 1499191) (lf 7084306415907579953182) (lf 9076734941847163109446) (lf 1499191)) (node (lf 7986667591) (lf 1144009971320127534) (lf 7986667591) (lf 7986667591)) (node (lf 68727329415221) (lf 137998104821772) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 114358739894408) (lf 819747502097350696) (lf 675621311187435540) (lf 114358739894408)) (node (lf 8389107765) (lf 1134993975838146590) (lf 8389107765) (lf 8389107765)) (node (lf 138553499295948) (lf 1135007169977630774) (lf 138553499295948) (lf 138553499295948)) (node (lf 136905775554793) (lf 1044920335768289302) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1288081174635470870) (lf 900819985864613942) (lf 8560226081394077073430) (lf 1288081174635470870)) (node (lf 918844288368394372) (lf 131952670310440) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1099008067021611204) (lf 1117002666804412488) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3187075) (lf 138001864130628) (lf 3187075) (lf 3187075))) (node (node (lf 33538393350181) (lf 117658683621454) (lf 936857579513495590) (lf 33538393350181)) (node (lf 59928551710733) (lf 963864884029325356) (lf 59928551710733) (lf 59928551710733)) (node (lf 132507057873069) (lf 1117015860944044116) (lf 132507057873069) (lf 132507057873069)) (node (lf 3424567) (lf 639585916427550728) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227975) (lf 891787497707962376) (lf 77978150488493595035746308)) (node (lf 61026049777679) (lf 16107462740) (lf 1044942872669356080) (lf 61026049777679)) (node (lf 8707854107422429315212) (lf 810743596075876398) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 69826438324303) (lf 1144046261780856928) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 9597722763) (lf 3473789) (lf 936849886958714892) (lf 9597722763)) (node (lf 1107989974287310998) (lf 8264925058224903012382) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 712789) (lf 8265042163909842763828) (lf 712789) (lf 712789)) (node (lf 1135041812513980596) (lf 1107970729880502284) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 10000416900) (lf 918828892922937388) (lf 1071938082557001748) (lf 10000416900)) (node (lf 8523341855) (lf 774711500119310376) (lf 8523341855) (lf 8523341855)) (node (lf 15101321425) (lf 9298059838636526469184) (lf 15101321425) (lf 15101321425)) (node (lf 14020088513050138345532) (lf 138004682096676) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 88255274378863047984037892) (lf 131954281570368) (lf 129749620228132) (lf 88255274378863047984037892)) (node (lf 1646665) (lf 9297942734051098345516) (lf 1646665) (lf 1646665)) (node (lf 13282196222757368004680) (lf 963882476215369804) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3162383) (lf 1130534361507938372) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1089541) (lf 3293523) (lf 936823494652854280) (lf 1089541)) (node (lf 1466419) (lf 1135024764781297750) (lf 891820490707484740) (lf 1466419)) (node (lf 53331750412365) (lf 8265006131814288850990) (lf 53331750412365) (lf 53331750412365)) (node (lf 1144046262788374702) (lf 698139315229851656) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 112711552835717) (lf 810737553727979550) (lf 101164599509006) (lf 112711552835717)) (node (lf 1116998273120764072) (lf 8264961087021922041886) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 1827037) (lf 9298122882434240004148) (lf 1827037) (lf 1827037)) (node (lf 113038991888536552793096246) (lf 1071941932995690510) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 118209782145171) (lf 900815593925050414) (lf 9003056024455457079316) (lf 118209782145171)) (node (lf 1441187619047702576) (lf 9371729708147047514152) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1876131) (lf 1008911876090396736) (lf 1876131) (lf 1876131)) (node (lf 9408965512754617893054) (lf 138004279394342) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 57727649128487) (lf 109964249694280) (lf 1098987168514752548) (lf 57727649128487)) (node (lf 57729259970569) (lf 864785691690139692) (lf 57729259970569) (lf 57729259970569)) (node (lf 136904835899561) (lf 9372062994310682837068) (lf 136904835899561) (lf 136904835899561)) (node (lf 3473695) (lf 1071971070926241872) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13221601413) (lf 3195235) (lf 8560181037701221892104) (lf 13221601413)) (node (lf 11363716799950764785684) (lf 138554572562556) (lf 1108019661100728436) (lf 11363716799950764785684)) (node (lf 102158438002440724053245970) (lf 9371864819434403758126) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7852679251) (lf 1044920334828765192) (lf 7852679251) (lf 7852679251))) (node (node (lf 11745353871) (lf 1116982328389730334) (lf 1071934784022118414) (lf 11745353871)) (node (lf 1466523) (lf 1080976071358775326) (lf 1466523) (lf 1466523)) (node (lf 6510321741) (lf 900819986669961270) (lf 6510321741) (lf 6510321741)) (node (lf 9372063017957968363734) (lf 1062934734143586324) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 1269907) (lf 98966985932852) (lf 936831191234248726) (lf 1269907)) (node (lf 1728707) (lf 900812290088566824) (lf 1728707) (lf 1728707)) (node (lf 7852630117) (lf 1144046259633373248) (lf 7852630117) (lf 7852630117)) (node (lf 16980385985) (lf 138002668585008) (lf 16980385985) (lf 16980385985))) (node (node (lf 90068884478223274941366282) (lf 1008918477656555596) (lf 129749620228134) (lf 90068884478223274941366282)) (node (lf 1044945627757707400) (lf 918828887218683948) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 15906726059) (lf 136355548954702) (lf 15906726059) (lf 15906726059)) (node (lf 3457325) (lf 1099009161364930670) (lf 3457325) (lf 3457325)))) (node (node (node (lf 10134610055) (lf 3178869) (lf 828744804203675660) (lf 10134610055)) (node (lf 65425170161703) (lf 8264898036627138740254) (lf 9003056057440805912656) (lf 65425170161703)) (node (lf 65426781003799) (lf 1080987067548958766) (lf 65426781003799) (lf 65426781003799)) (node (lf 66528305913909) (lf 137998104920076) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 5570207763) (lf 918826693899681832) (lf 81366410887188) (lf 5570207763)) (node (lf 12953559221) (lf 9298122870339612098590) (lf 12953559221) (lf 12953559221)) (node (lf 8523620447) (lf 1116992771199762486) (lf 8523620447) (lf 8523620447)) (node (lf 136905775456441) (lf 10402185252) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14966579351) (lf 131953610481718) (lf 9076734915458884042774) (lf 14966579351)) (node (lf 1630279) (lf 9150548923247225389096) (lf 1630279) (lf 1630279)) (node (lf 7047274567) (lf 1080981571735568456) (lf 7047274567) (lf 7047274567)) (node (lf 3260675) (lf 138004280049768) (lf 3260675) (lf 3260675))) (node (node (lf 59926672416781) (lf 16107462734) (lf 1071971067906097190) (lf 59926672416781)) (node (lf 59928551661581) (lf 1135001672419541036) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507057823949) (lf 138554572243028) (lf 132507057823949) (lf 132507057823949)) (node (lf 3506491) (lf 666607514057605128) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1335429) (lf 3391821) (lf 74770012225544) (lf 1335429)) (node (lf 104465350082702) (lf 136350381572180) (lf 1044943972181000240) (lf 104465350082702)) (node (lf 61028331806791) (lf 7379517380278345973806) (lf 61028331806791) (lf 61028331806791)) (node (lf 69826438094895) (lf 1135043461646352504) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 1155085) (lf 3383707) (lf 7674737324360576057356) (lf 1155085)) (node (lf 136901614297269) (lf 7379508364282998194206) (lf 136901614297269) (lf 136901614297269)) (node (lf 991319) (lf 98961684283444) (lf 991319) (lf 991319)) (node (lf 66528440377399) (lf 85221680922638) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 1237015) (lf 94568939421740) (lf 891813891221798932) (lf 1237015)) (node (lf 17114341567) (lf 1080958479843557416) (lf 17114341567) (lf 17114341567)) (node (lf 1843409) (lf 8265060184905422045248) (lf 1843409) (lf 1843409)) (node (lf 16980549821) (lf 138005219033124) (lf 16980549821) (lf 16980549821))) (node (node (lf 30239724199943) (lf 1116999922857476160) (lf 108863999754276) (lf 30239724199943)) (node (lf 40136939708425) (lf 810742496564248620) (lf 40136939708425) (lf 40136939708425)) (node (lf 13282196222757367775272) (lf 1135019264605585484) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3277079) (lf 1130531063107223622) (lf 3277079) (lf 3277079)))) (node (node (node (lf 4630585349) (lf 3359067) (lf 882806691161735176) (lf 4630585349)) (node (lf 92487031301390908245950482) (lf 131956428505155) (lf 936857586492899398) (lf 92487031301390908245950482)) (node (lf 1513254010252525640) (lf 9371810776238875213870) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 16175194349) (lf 85221278269448) (lf 16175194349) (lf 16175194349))) (node (node (lf 43432789794827) (lf 900809546275553310) (lf 1044913185855143950) (lf 43432789794827)) (node (lf 417835) (lf 864777995511398430) (lf 417835) (lf 417835)) (node (lf 1810587) (lf 9371954894725486215220) (lf 1810587) (lf 1810587)) (node (lf 140204444672215) (lf 137998641692692) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 118209782145159) (lf 95668451000366) (lf 891795194289356822) (lf 118209782145159)) (node (lf 1581247) (lf 9297969753449839362088) (lf 1581247) (lf 1581247)) (node (lf 1892515) (lf 1144019866924777536) (lf 1892515) (lf 1892515)) (node (lf 17114833089) (lf 138004682096678) (lf 17114833089) (lf 17114833089))) (node (node (lf 57727112224777) (lf 1008916280780783688) (lf 1071971067906097188) (lf 57727112224777)) (node (lf 7047028745) (lf 1080969475228434476) (lf 7047028745) (lf 7047028745)) (node (lf 132506789159081) (lf 16106815566) (lf 132506789159081) (lf 132506789159081)) (node (lf 3195173) (lf 1130538760359821392) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1006706695) (lf 3178857) (lf 8781587002582412951560) (lf 1006706695)) (node (lf 134702859493557) (lf 1135043458626453624) (lf 8560226106682844512324) (lf 134702859493557)) (node (lf 1089988771729391762) (lf 1116988373153202222) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16577896691) (lf 1071941932593037320) (lf 16577896691) (lf 16577896691))) (node (node (lf 14026924173) (lf 1144003926154002462) (lf 7305793436785970806798) (lf 14026924173)) (node (lf 9224227824150015983770) (lf 963857187447881758) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 8389369941) (lf 8265060179407863906358) (lf 8389369941) (lf 8389369941)) (node (lf 9372063017957162926262) (lf 85222217793558) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 156134677839884) (lf 1008905283517022260) (lf 936849887629803542) (lf 156134677839884)) (node (lf 97926090784102505085681668) (lf 9150485872852442087464) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7852564517) (lf 918844280784126024) (lf 7852564517) (lf 7852564517)) (node (lf 16175079617) (lf 138004547862576) (lf 16175079617) (lf 16175079617))) (node (node (lf 11745452171) (lf 1117004865827602467) (lf 107764488110118) (lf 11745452171)) (node (lf 5302231115) (lf 9150503889449974857772) (lf 5302231115) (lf 5302231115)) (node (lf 1941613) (lf 1144050653250650190) (lf 1941613) (lf 1941613)) (node (lf 3211569) (lf 1108019659154571380) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1122313) (lf 3162487) (lf 882782497342259212) (lf 1122313)) (node (lf 11437512784544503578646) (lf 9371702681051725103134) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 135804116164759) (lf 1117024660661141550) (lf 135804116164759) (lf 135804116164759)) (node (lf 112434528969722038816768052) (lf 891797947766325260) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 12013723795) (lf 1008898686447255592) (lf 936830091722522644) (lf 12013723795)) (node (lf 16980091053) (lf 9298167906335885885470) (lf 16980091053) (lf 16980091053)) (node (lf 6376054815) (lf 1080987068085829686) (lf 6376054815) (lf 6376054815)) (node (lf 16712016057) (lf 12349300772) (lf 16712016057) (lf 16712016057))) (node (node (lf 1843393) (lf 1144014369366499382) (lf 108856349081636) (lf 1843393)) (node (lf 98530627489893313900199942) (lf 9298167911833444024360) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7449927719) (lf 9298167929425630068808) (lf 7449927719) (lf 7449927719)) (node (lf 3350935) (lf 138005085356148) (lf 3350935) (lf 3350935))) (node (node (lf 129754989961386) (lf 136347495546947) (lf 1099005860212703270) (lf 129754989961386)) (node (lf 112713566560397) (lf 1080987067414741036) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507057627309) (lf 1144052852273938516) (lf 132507057627309) (lf 132507057627309)) (node (lf 3440961) (lf 7305577260705321746440) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1335431) (lf 3457359) (lf 936823494652772360) (lf 1335431)) (node (lf 130854635823246) (lf 138546787287107) (lf 1044949469739221040) (lf 130854635823246)) (node (lf 43435743043599) (lf 7896026214343152943150) (lf 43435743043599) (lf 43435743043599)) (node (lf 132507192090799) (lf 85221278965768) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 5167489029) (lf 3506559) (lf 9002947933666353479692) (lf 5167489029)) (node (lf 106115288703145) (lf 8264952079822667284510) (lf 106115288703145) (lf 106115288703145)) (node (lf 696393) (lf 1116991671688085556) (lf 696393) (lf 696393)) (node (lf 66528440148023) (lf 138001058480142) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 5838725143) (lf 131952939393068) (lf 7674728321559367811092) (lf 5838725143)) (node (lf 12819226783) (lf 7527055300772736909352) (lf 12819226783) (lf 12819226783)) (node (lf 827427) (lf 9371864829330008408128) (lf 827427) (lf 827427)) (node (lf 2089087) (lf 16845832230) (lf 2089087) (lf 2089087))) (node (node (lf 88859811084653856798556166) (lf 1144019869408149568) (lf 891820483057057828) (lf 88859811084653856798556166)) (node (lf 7047028807) (lf 7527091331768779194412) (lf 7047028807) (lf 7047028807)) (node (lf 132506789404841) (lf 1080987069562224716) (lf 132506789404841) (lf 132506789404841)) (node (lf 3391773) (lf 1130534361642156102) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2483200005) (lf 3539291) (lf 1062950676256882696) (lf 2483200005)) (node (lf 12282388627) (lf 1117015865977405536) (lf 1062963873617641552) (lf 12282388627)) (node (lf 132505178579145) (lf 8265042160611307880494) (lf 132505178579145) (lf 132505178579145)) (node (lf 16175194321) (lf 101165472743432) (lf 16175194321) (lf 16175194321))) (node (node (lf 9961448981879698046982) (lf 86867056025630) (lf 1107963581577854990) (lf 9961448981879698046982)) (node (lf 1548459) (lf 900806792530427934) (lf 1548459) (lf 1548459)) (node (lf 1826971) (lf 9372080995515052818484) (lf 1826971) (lf 1826971)) (node (lf 136905775308983) (lf 101165472841748) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 963870385950048390) (lf 131953073610798) (lf 82466593619990) (lf 963870385950048390)) (node (lf 1597507) (lf 7379562412976084877352) (lf 1597507) (lf 1597507)) (node (lf 1990851) (lf 9298122889031309770816) (lf 1990851) (lf 1990851)) (node (lf 17114734817) (lf 12349300784) (lf 17114734817) (lf 17114734817))) (node (node (lf 15570763945) (lf 1117002671837872200) (lf 1071984262045827108) (lf 15570763945)) (node (lf 128107132035271) (lf 7527172396562072010796) (lf 128107132035271) (lf 128107132035271)) (node (lf 8855486620552901755048) (lf 1008923970718318670) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3162407) (lf 1130534363923857512) (lf 3162407) (lf 3162407)))) (node (node (node (lf 2617368583) (lf 3342697) (lf 639588115316588556) (lf 2617368583)) (node (lf 9002857885867424759956) (lf 1144052852273938499) (lf 9076843027138708570180) (lf 9002857885867424759956)) (node (lf 7852433429) (lf 1008901980485746734) (lf 7852433429) (lf 7852433429)) (node (lf 16309182643) (lf 698136016963354636) (lf 16309182643) (lf 16309182643))) (node (node (lf 1155209) (lf 878296496611885096) (lf 8560181040999756775438) (lf 1155209)) (node (lf 532541) (lf 1144001175227056158) (lf 532541) (lf 532541)) (node (lf 1024093) (lf 963870381587415094) (lf 1024093) (lf 1024093)) (node (lf 8121147509) (lf 138001058545686) (lf 8121147509) (lf 8121147509))) (node (node (lf 1279072875734794252) (lf 1144013272338382900) (lf 8560172038198548529174) (lf 1279072875734794252)) (node (lf 125907840344261) (lf 918826688598081576) (lf 125907840344261) (lf 125907840344261)) (node (lf 15638241477) (lf 131954817744968) (lf 15638241477) (lf 15638241477)) (node (lf 1144052859925168320) (lf 138005084799024) (lf 1144052859925168320) (lf 1144052859925168320))) (node (node (lf 1417261) (lf 1144026468625399884) (lf 130854232637478) (lf 1417261)) (node (lf 13758980235) (lf 1008900880974069804) (lf 13758980235) (lf 13758980235)) (node (lf 68726792429613) (lf 1117010363385823316) (lf 68726792429613) (lf 68726792429613)) (node (lf 3391797) (lf 828739306377019400) (lf 3391797) (lf 3391797)))) (node (node (node (lf 13490004103) (lf 3342711) (lf 936825693676027916) (lf 13490004103)) (node (lf 105015777091735) (lf 774706002963824670) (lf 105015777091735) (lf 105015777091735)) (node (lf 1108007568553951430) (lf 9372062977818008420398) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 139104933028069) (lf 1044920335097200652) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1220629) (lf 1144006675268616232) (lf 936830091722539028) (lf 1220629)) (node (lf 4362592303) (lf 1144046257351671838) (lf 4362592303) (lf 4362592303)) (node (lf 15101321431) (lf 1135039059707527222) (lf 15101321431) (lf 15101321431)) (node (lf 1007731) (lf 108862053597220) (lf 1007731) (lf 1007731))) (node (node (lf 319523) (lf 105564055699520) (lf 130849265991716) (lf 319523)) (node (lf 127008023060679) (lf 9298275998224501112872) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040927463) (lf 9372062992111659581512) (lf 16040927463) (lf 16040927463)) (node (lf 3547567) (lf 1130512371275055172) (lf 3547567) (lf 3547567))) (node (node (lf 1433647) (lf 139646433083459) (lf 114361557975088) (lf 1433647)) (node (lf 130306155323533) (lf 1117024660526923820) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104127393965) (lf 9371954913417183887446) (lf 139104127393965) (lf 139104127393965)) (node (lf 3178821) (lf 828744803935240200) (lf 3178821) (lf 3178821)))))))
set_option maxRecDepth 524288 in
private def p35648 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x118c36a408ba36a46649e391a722f24f44377828301160ab40a4817325c243da4dfc1ff01a1022e8c582830dde15f402d8077279226f44df814921ee03c4970816102d642d40739391009a022c01653c98b0215f402d85b727924ea403d53c98afa05fc1a187830f121e1c44287f11082213c40a87c706f6067c23181ff27921b529e8d1a70afa05fc02d91bb2786204c405884111061f1c3c081a100f609c40a4802f22724c7487b53cf85064f1a9e6c8132766067a9e5c0e9027d4f2629c864b0c5a14942e491b6a78f051c89c53c5809a4c729e1c3430af2119c1bd53c18c9a1aba9dfc011003a043a9dec12106f54eee966880ca7731fc440a53b7802200749dac25902254ece42087c6a76312ec20353af8b0a1cac9b185390c554eb62c286d9275714e43194007a652215a002d17900e6469c2be806f216a000c0008005000e08049c8819f02c21f243f8881506f6118c233813d050646ea9d4c03321ee03c400181a523320a0c8c59179027205840b5939121694e9e101819ea74b180c29c8686a6770d042aa845b06b51c6e38d82d6897342d40b5813c890f0d2c1de933a890b121425c8486a747195c2b28542a74311741ad528f86924a3a9c9c27127254e7e371919904b246e29cec57908e20dea9cdc8410f0d4e660358088851f1624036838a851b0a34162828ea72f157437a85c0a72b0174046800ea72705fc9c3539182fe08040cf80bf271f1f0c9c6c8790f254e2e00a801102714e26008813aa70f15c403181a0a70b195c37486d4870b0d2c1c2479790d21e5a132c0710711098613282bd04c14e0e37e84ef061e1c94348d28502cd05061e1855f0b7504f60a0801d02791a2e2b685490c9a163c42b888310ee1ab2305c6910a561a2a303c60b0a52181a3e7c86d0f9d4e062b78594a6ff0a0c0df537d8cae1594344537b8c6619229bcc319050d4dde078813aa6df4dbc91e53758fe2217a9b9c563257d4dc62b7857123cd063e0be803b03e2063a9b7c6e324854db632b9362a6d703c408953698e0a1c0c3ae46d78cae1a32369c6d30a661b5a9b3c31325b94d9613b889b0fcf22043f353638b0a1cac368536184a604329afc18503a600b29a2c05b26894d760ff862ca6b7007c2a153598afa0de61a18378a49f1b8c92753578686019c1bd487390d221ca9aac2c105a607d29a9c051021d4d4631887808d3f0e7434f534f80f61ede3db934d910a1e0a3ecc8790fb14d2e2c9819f269318c442b4829908220a29a0c8830fa91a7e34f934100f54d1e9948820a68b0d0c1bc934380f6202c9a0c8830f014cfe1da839b1c914cf60e88216a677012c1b5469f868605fc3df880b03421a7c1bd53398afe16f299bc2b90fe6225c3f4533582fa4b240c9533385fe0caa998c2ff06594cbe16f832ca65b0d041ac532b8076010c834437586860dd2994c88310154c9e25b84c908114c960be818ea647085c31646598e0e1962990c3410a960e9c1ac46598cb2132a98fc54b0756165298ec0f1021d4c6e183811d02cd4c6618580bd02d14c5e17585e10e1d4c56286832f2627211c42487f8822b117c0ad41118222005408a476b801e1dac3b4530d80e64c32988c50d0e4e4c3e44a88428f3722043cd530d869611f42c4838ca6170c8439753098abe0d92983c54d031d4c1638b82d6a6071abc28e8594a5d315742de400b80160004974530184820b5a97fc34b077e160c1c552fd84720a2297dc0510225491691e86e124894be6011813aa5ef03c409f472f8e0a1cba97ac3bb0f7921d60e881f48ee71dcc43a4eb19d623abc26552f3a5de2162978c841100d4bbe44287b6a5db091c15452eb877e1ef62c192de8eef1ddc3de409582a20252974c54b0b2a4b0c1ad483590d220d21c3c34b070d4b7e1a583888f534b7c3d447af8c1a08723bdc77b0f5d4b9e2e58628a5cb0cf48a452e381ee04e2970c0f102714b7e44b8842a5bb074410e52db86960e3296cc4e1087a102296bc1d10bea07ea96ac8030f1721e43c552d3a5a61cd439f8da8a5a7367c3998da2903b225c40e486190f22182968c6570d0d4b3e2708408a59b2214400481f8f3e21123bdc77b103d4b2e4448844a593201c42087baa58f16e41e948339002221441952c58fc222043d052c39002221442c52c18cda0b9c38652bf8b96180a95ec7e11102223295dc5850c514ae60e88218a56f149c36845c5894235922e1c5c30a4e171295ac5330a7218a2959c5270a5218a2958c33311214abe04b85d7254d4ab62c286d0a557225444352a385ca4a8a954c185030e0b5a953c1d103f54a9638182f70bfe1c72948c6fb25214a8e37d84df0cda1c32950d29306591f2e3fa879f91161e7a3b3d2930655073e3b387cb039d4a7e17981f48fbf222c3ef529d869a0d3c265529b80e60e2294cc239252f074417982d6a52b137c0ad529391121fd2948c4df0e194a3e2b2836a8ff71ed4318c8830f7d18be31785310c611dfe3bf87fa909b1d9c42685248fa721b43e947d1912e1f42946c0f1005922264458888a5171fcc944c8970f514a1e0b49285913e1ec642487b0912b225c44a5283812e07ea940c2f303ed49fe19787a5912a225c3f9477d89da13c456e43338efa1e92198c33305620cc293ec4d305be056a93dc4f10602059a93cc3dd080d49de6d3842f1b9d49d62ea82d30995) (ReplayFast.packedGroup 6 0x1648bc54258ae24f4aa0fc07125b54fae2a5856b0b254f5e32b85650c254dd62e5872b0c514a6e028931c8f0f21043c3807aa367172c433c7130c0111e63c493750b250df69ba8788800b46cc1be8583069600141c7929b10ce4042239c47908e51f6e3c3822b10821f6a988c5830f2b0d2c3ca529ba3660df42c1834b000a0e3c0a3929b227146d61a5807308fa0e2a433c06d07111e561c783888c3713bc988437da366469ca0f805506fa1b6c9f5901100d601a489c9179216a05fc2be91990dde1bd48dd91b908d209c432686af10f621a43e281a30402462a1bed41f00aa469c1a191b327d640440358069227245e485a817f0afa0df42bf8581236e46ec107842308e209c4a12437da3164fac8089199236600148d381bb071e17042ad91b50b86507c03490b522f201ac89c805527ae08042be817f0686108c30d886710d621e43f8880f0f861e541be81a3024e031230dc4230b92186a9f5d41f002200848d38005071e46cc1cb93eb234150960d193b306f9508e2aa84610ced50860b0813aa83f469c002838f236646641d08393202246840dd804b01111e3e441878ea83b07bc2a883ef27d9506e9a0822aa80703440ff822aa78f008c068480782fe500a3f4c04901110aae0b5813a8117225c3f482b8800b022c002806d202201cc9e34005811601548d991a723320014035913922f20aac2be86db0dde1bd48dd91b908d24f0c3268271100d0aae8bc8069216a462c100805500d644e42be817f03760d0c234837b101a204c442884110021f1c0d1826704e20aac8dd858127e646840a290f704b246e499d803d01be41eaa0cc26728270cf415640058116469c8bc857d20224664a0980052315505e32686df0d5d50561798262800b01bc85a8055035a4f4c3df88830f02001403d53d382fe06b49e95413a78e4042a08c423281a1da29f7c55b0b9618d430247698aea108c1bc408b811640448d9876927730d2c2c183c1071121f6357887d0f911da68d993ef0ed14e5628e86ae8f270bc40fa4769a34e022c80891b3233206ec3b4913922f21e4c1e391a101be41ec01e93948f271da489c9179037602240178047272a41ea3b4c34300ca4ee41e391a108d2037c83d803d01b2462c85a808d22f215f43b4820106f604643c9880ea77306ec044802f0092011c87b907b01d603648c590b50ed245e29cac57d00ce05fc1a180d9231642d40468201272a0ab40b98139027a03a4231800f06f64ee43ba53958afa05fc1338283034646ec3e493b927851e4e43c8793017d1da62be806702fe0d0c0468201272a1dd43b887690fe2210444288150f8e1e441bd81a3024e02fa1b5c34906d5503e1bc940d81864e34407540b8a5218b2a04c5810b79501e26084bb08fd50161668216a807067c1169341a6821efaa00c2bf042d4fce1e393f2a7530d2402793a8900f204c40386aea7ff0a0c156425384aa094c16b53ed8b92178a9efc25902214f6e29a853700594f461a18271273a4f549d9d3b310254f3e1a5855b009e0eec9d4c40506d1147e20183f7099511ce23984ca811746cc04593db27de147a3eac05b2785147e28f851927be1f548bc805927d91f569ff93d1234e016c9ef85450a3e14648bc9199279e4ea42de8635236e462c101819f055a1efc19388830faa08b29d4c05b0a32462ca00807b028e4ea489c54018a3e14643c388410f8e067c0ff8203236e4fe631a86a4a7bf46d42a891a106924fe42c193dea7f3469c9fc93ff8b024f469e89178a7f3016c8da854f23724ff43c487f1102a4f0c8dd865727f14ff603d8147029200bc8cc913921ee4fee12c936aa7f31e243c387f1108220543e393c922f1022e9ed808a90fb1fc443f484f910a213c2924807908221f233ac03708b64cec33a87738ee6201a43bc86f110621da9fbc58307764fce2af85c0a7b745e40d6918a8c270964346408ba366022c30993db27df1bdc8cc53dba7b646ec8bc817f00b215ec9f6d3ed0f0e21043e3819f27de07fc2c1918b04061a948db53e18b9618129edc583069645e402c93ed0f062214400919927b64f82309c08b236645e430986eb27a14fbe31a93ee8d4b172c3164613a34e15f402d91990c2600cc87b93d1279e051c89c93a925c205cc15646138afa05fc02d834300f64d143c187890f0e22143f88841109e20543e3837b27aa067c0ff93f323761a9429285c70c2646dc9fac6350afe18b29f9c57d02fe067c0ff83430b024f2429c864b0a4a184c8db93f18c6a18b29f4c6410b790d6632b87130d0d022e8d991b5011645e402c919927da1bdc3c1888510024fa43de83bb23420d0401b835b06b24cec22e93db07de46e487b91bb20f60964138804d26d644e29f7d1b70406462a9edc34127b54fb61a5807b005e00dc8d083bb27d7157c1b553e980b205fc3c18787110a210440087c7034214842bd91bb0f7a0eec8d093db806e0d6c99d845d27b646e412c90f6a7cf1cac31753e58f3e1eaa9f1c1d905ad4f868d093df87760e229a6d34d10014f7601b933aa7b700dc99d91b90daf157436b53d982fe15ec13881a08117022c8d953d582fe15f40d0408b811645e48d393d1278e462c8cc828327a94f5e31d91b6a7ab15f40bf805b0686052424b90f706f64b84409816b108242d43e393d38402067a9e4c34302fe15f40d0837b04ce)) (q (ReplayFast.packedGroup 6 0x42848779179968a15f410090b4a2734ad480850bb8832105c85d50f781864e3c0cf50b5902a51140cf4897874a0e648cf488b84ce04f2441c3b1073246a21c5c5830715220603393c88d3f15ec34f411589a6045243dd29d286121e602f93908ceb0eb433a486d8ae24d2a36ec57527991a2e36e868a90d31c2493a428f86920a3a42ac39f25f5214e02b942490a301649e9484986924e8a423c06727a121061a1939c81e703cc9b0483f82fa4c1a41dc6fb262d1c4637d8710831b05f40c6419382fa064a0c5c17d031506460be819086ab0d041aa435786820d5a1aec34106b9068e0bf81a2833705fc0cd437b86860dea0cfc17f033d06760bf819c8e471bf439147298dfa1ca2392c6fd0e491c8637e872090731bec960470d8df61c321bbc34306ed1c3e37d870e8e4f1bf439347fd87564ef21acc6e506b11ece3fe87b28f4f1ff43d3481b9092211a3f8c84910351dd63f887748f1b1fc43c647898fe21e223bcc8410ef11dc6420877090272104409404590da011240cc86d10311f8644087e08fd7222c3f5476f91161dba40bc88b102d1fb644b87ec8fc7225c3f1423790d208da41bc86910f5209643c88248fbb220c3ee476591061d92292c8550a4920c64298524905f214429244ad907e12b2416c83b09591fb641b84ac8fd720e4256444f9062113a3eec82d089d1de6417844e85731fb415c476f8fd60ae211bc7dd046d01163bc8044801f1dbc007476d8eda003a3b2c765001d1dc63b8800e8eeb1dd4007507b8e2615849d24b458afa019c20c83788ed301843b4488580ce4f523eac3a10fa909961a58264831f154c0c7486b80ce4d6242fc03f2655200627d93188f930d2498440fd829e03f2330c7070cc107760c281dc87c70d341f1436786920d9a1b6c34906d9175638485d487170d2c1c54245830e091222bc34f08ad05c60a681708e3b1c0c38e47bf85da4a421b4c34906d10d961a48364890f16248da438d89ca4a921c4c06100ce42aa147c3fb06d107f616682c70511000600091a7071a01843e4400596de2db43a98b44800321ac8bc8005287e0014001828f077a46841c791790ae205fca1a931f21ee216442b8885110620043df919903fa000401e819f20f6462c10080d321690a3e8bc834b00060a3c03580050712149c2c391b7287e121c3e4d43d2169121e00180050ae205fc02f820f033e1f243f8885f263e121c8d0487f875650d2435c28f000a1b843719199237646e423e8589107b0a0c9c241fd851e03c40018049107906862b8817f27ae06820fcc1f9057e07f228ec3bd25bd0a3e89c8003000a45e40bf857100c60e34036918b035e21ac9c387c90fe2217c43f942b051e1472a15c005035e0e342b88003071e0ef48d093b58a96164a435c0050006018c1c6806d231606bc2b8817f04ce09c48dd8589287a42d4100819f0f921fc442f886b25be16240018005071e0ef4a15931f234120f699d93b523711fbe25682b90fde20f29d0c3ab2741147696f80050b1246ec37086af0a3a1642147c34b0006118c235828f2375510602583bd011150ee03692dea77b01049d0534b835e4d2a405c06d0973161c96f438d800a469c1cf880b09721b6c8d3800523321b8437191bb23720a0c32b838d22f14ea62e58600901744e4405814521ed4e7e9dd83789017462c8d38005073e44e425c86db234e00148bc81af27a246ec40585450a9246e432b939f0d19202e8d38005035e15bc1a1943b0fe21f249ea812106f6204c420885d288105b60b68138897300148d3839f22f215bc8c581af275245e4002918b035e202c89c91a7073e05fc2b7834309714ea644188570b2d202e00291a7073e45e40a2880b27a243dc8cc85490a9646ec8dc86e923414e062b193a8901705fc2b783432702215c44187bf10164ef40d0529986324a623f7c8490fdd5106002856f288151163f887c8a8871cac3695441835e164aa1fc1af23151866024931c8a370f7c206438d800a4d8c8db918b02fe15bc1a181af04064d2c0cf851b0f921fc440a886b06f61864231838ca87b036400150118b0a4042a1dc0050ade217c2c9534b82fe080c9a55439a692164a25cc7bf101606840cf837b04ce080423184b8a86f1414985543580824c7c96193a0a7af4d242ca46e98dd24f5a9d0c3410a964e82a19c7cb065150be1a1942ea863196426580f908ad000e001918aa84f05fc107819e86b70d041ad53fd82fe06829e6c17f0ed2083c9e650118e561b3a1c6c71f0da50d662b083588007404400281b9076e0e3423193fd234e509c8bc8571028e44e4039847d23761b84a18814921ee4c0c13392e102c205ac85a9391000601ea981c57102fe06843e487f110be21fc9815431800a15c40dc87890fe2217c2cb542d80a200b2a15c0050db61b8c8dc865726c61b448db871f0ad6186428d8592a7fb00141db81b9068615bc02d837b1026202c420888310ba1e0497d93fd23714bee2a486e327010e360029011076e06e4a189199284e051c89c807322f215c41c687c90fe2217c0a490f701e24bdc14191bb0dc24c7c2ca91a10a9246e412c92fa871b00142b8834b037250aca16838ca8630014808858d07a2070400281b9076e2d442478b4ea85f11a41bd542d8b0e45e48db93a782fe4e9aa15c00500e245e4a1290b4a853096419e82aea84f) (q (ReplayFast.packedGroup 6 0x4e165a2880f271a018420c91330402030c046906d81be41b285cc00101da216c6b791b7260644dc8bb918900ba05fc10090b9235a15fc06f9079011a05148cb90f5272e01248d79385233e0d0401e933b0ffe1e3c3b28119017d42e66b7930322ee462410080ed226e0174000885b01be41e404690b9262f030c3c78821086d46de0d281bb262e10648b98061236e461298bc1bb2606465a6b7c85b01da35bc85390ab216e42b40d7932b21664c5c2348b50a62f35bc85580ed214e216c85b90ad035e000499590b30ae2018c04180df20be11a41bd9387265242c4947885710aa42f28dcc12106f535be42d80ed00024cac8dc93a501be35bc20c91a922ee462483c93490ae202345a8811f10f135be9d2805d169a4d249c8931722f641c48b8856f011a0de4407938d104a03040618437023e08841f292c107da35bc5e2804b22fa17c41b45317868601740bf8bab168a4d2c4068811102a047408c811f106e51140d18201016a4634839876b270e00bc8c3928f23261b8c6b886ed278246528dcd32b10b603b400081a527ae10648d49177262e462483c8571260e1f0c318882510ae4ed42cb919f009646e4a12c4a508754f5e9d2805d034a020c06f93d708d20ddc4079329104a215ca12917b20e215bc9c39175279310dc2c983e527915096952811d26954f5e8d49177231241e42b893d5811a220a9d2d13708324e929e9c14521e14f465a8811f14d14f2e100819ea73b06ec85751bb85760a423b6c76d018542e61f283eb233e3c06025855f06d12eae2b8857d2351220e10090f690b7000442d90b926060e64859485b8002216c02580ed1e024cac4418bab0376037c9ce91bb011a0e649c2c55f279a01748bb8201279646c49c2827103461f0c3e2938d106e030c8d6857f251e17048d786db27814f362c086ef0b814f2e2b4857b0b821bbc8d84f0180023c0442d804b00da0e2c0df8088a79315141b453bd86f2001c2cc53a5a74a44c298bd349262d4e9602f9137227644cc0d791b6a74718ec2dd539d873246229c8d19b22e606bc8c2538f8a324cb23b6d38d0ed94e1e01e856f24ea4eec1bd538588d211ac8d84897904a200a42dc89700da0e2c42d537f90ae16662cc85190b2d4d8642b858ea35b107420c91aca65701b41c3530380da0e2a8ddc39920f1428628481709e030e648cb4bab873244da4d2c3df0129105677f8f03099507b6166829082a71dc43e340ed800201ac0f68015005e012c023804901da054c09d813f02c2099c981841502e6269482f90b1214242b41f58389215635b42be90bb0afe3c048579397217a155499687ff0c62068c1128baa9e034ff408387c1259a0d5a6b6d0ab10d626a440749a588324d2c3c847ef87d64cb23c8c061083241c48ba92c1011a03043c8938d259a203c20dd32d0a320de220ac1ed002a01ac09d8161027e03b41c5804702ab46248599079011a099c8bb919700be080414180bf23624e342bd932a82a701ac076838b03da012c44b800081db07b400a806b237604ec09f8267134a05840248047009600bc00080ed216e42cc82f90b1215649d43ff8631110a06bc85640ed8832105420d91a91e0241e48cf90f522ee02341a0927502fe017c3ff87650f1e03bc07680bf02aa054c103820d0fdd269600081ed0096011c6b6802f134a42dc82f90b107d649d49acc8031353209421b49a5a60601ac0f68015027605848dd80010096011c6b68049005e26944d48b4d269201849a5907122ea43bc8bd808d24ea04043b287fea69701845a2880f271a0304062808d040241ca9a4d1a922ee06bc8c44d6d80d635b2995c7c303454c0e04181eca58341c41f59174a37701ac1c351a1a5864ed28c5d349276935b61c391bb23520e9c8cf485b87620e948d141ed80d600041c381ed011206940dd918522e642bc8cb857d00be080420c91a083db01ac044806b070e000496080df034a045c42d81ed083242ac85b8389037e06949958d6d02ea04f41338283217e1b8423393029adb06fc0d28d6d08ce125c85f8d7526fe0a8c97b8c8f020a462a995c56f094a165c42b932909260dea0f6d1a9216645dc8c490790ae2106c02f8201260e023440387c310f20c043ec816704564a240f693198fe60cb298bd1a9216645dc8c48571260e18c442b8593276a151c8cf938123554b060358387110600028d0c19f0f864e34061808d01be41d242dc1a52342216c8b89317254a462c13392f690b74b04252931910b642da98cc389236e216c8bd531787120d0c856917120e605fc43592a5011a00e440a826727961dd2984c3e5086d4b0698490b321564b044355309887220843189329261246a4435917aa6134c1c8bb83890ade0de2983c05f040215c40cf52fb8ade0de4960d347087142e61d890b69757417c8568d0b0c6a07e485c81ef17554a964359291a76622128d0d0b320f202348bb91890402017c8d080c301e24e3409f87c304ce066a93ac3eb264146ee1cd8391234546de2be8201216b42d4435485b8ade165c42b885b265220941bc843700c20f9482f83eb07da42c48db90b8a3730f941f583ed233e46ac8dbc56306d146d601c876aa34f0c6414451a1a31242cc8bb90f520f205fc100805f007202340618791271a1f0c0cd819f04ce148409f80e90ed5466685d90b3083a46b28c5c38921e2) (ReplayFast.packedGroup 6 0x35ba8c5c55f06d5460e03887bca2ff15dc02c820f22f701ec8bad351033d44e620b9344a26f0efc13250f587760da2877c39b0b2542fe99692c30b2542f602f93d4a17300ec0f49324a16b0bcc95350b3815a102a858d2ef10b2164a857c0df081941de20c92faa0e311741ad506d88d20e641bd505f8afe4e8a6b7c559264a4b241ad4bab80da4ee24d8c06d0f79222e2b8918a896715c40d8819e8823072c182876f0fca09da205c40b09661042433c72b2271208e2be80670406105c85a47978bee19223c8c56f07360de44079329104a215c9e44597a342216a291c065285d10d60b08178883700f41f5843710462084966932908350ce60308769040a503212bc23904b505560ec8542824b4b0c2cc40ed88d61aba062c5310c01030612b8339055d003600690ab000203b48df80c521660e24856838f024a42dc1e390b1018242ec0aa857d078e42c41c780df20be00f41f5843b10462084966932906ae123c1bd41558c7642bc37b8129894a42e2060c86b101e209421b83eb018104961c781af025242ec09281af0afa165c42b857d0c624ca49fe819f2786099c0ff90bf0e564eb2094c86b254a4ca413388570b3242bc36d9412824b1b6c37086e3024a42fa062d0ad071e0f041de90b7216215c40d793b510b24b3442d80c181be417a006c001001a45c40aa8061083246fc076838f018a44c42348377101e209406083c701be4b0421b40c181da0e3c0aa80010832018400691bf22e20314898846906ee203c4128439094a45c48bd80c1011a037c83840c5871e01ac06f9071011a03141e3917b01821b6c8b986e123060cf49ff40c5a0e2018420c9175258200f43c8816126ee43bc22e930306ae148c9cf40c180c210642b78379101e4ca49c6882510ae030c21b93bd0b1e08141f2917d0a8a15248bf85cb230218dc433400d82aa0184076838f00022d1440a94450afa003410081a30832203c9c680c5023a055403080ed071e00045a28815288a15f400682010832203c9c680c3011a222c836400d82aa0004076838f136244cc00683c7230e037c5a2880d02fe018420c8343269641cc046803d02321daa006c0ed071e05540008b45102a5114407938d0afa018420c836f001a080406281a3111604749d2400d81da0e3c0aa8001231a0dbc4d893a5230a0f2c00686e10dc646548c986e927a500360258469071e2d1403091852652215c4088797101e4e342be841906de4ef485e918f0ac610d45d58161018a03040ca800d02512eae5d59184886b10d41f2836c97570cf4a1e49b1968a20340bf806108320d0c03580df269641cc0b0808d26ee04ec87880e92369222e44580c482ab03b41c7800102aa45dc1e0806d077a35bc8bd80df22ea4b048388437112e216a0aad1bf01da0e3c00089b123122eac1e3919f02aa1b6c83b91ad286246ac1f48551094a10ec41192cd09420d5283ec551011a00f40f780a325aa4cb283bc0ed078e467c83b800082ab000407691bf20fa01fc4d891ad17560f1c8cf83412312080402f817f071e037c83c808d007a0fac0aa9137232e43d421d882310424b343b5878f0c624cb405f85190246068a87ac63b0dee42e62498e0082ab41e41f5803d011a0d040aa90f508ba0d5c3ff878f0eca49d405f4155a6ee03c40b08155027d41f600080ed237e26c45d583c7233e462483bc38f20ee037c83c50778402017c98b4baba312080402f838f23524d245d59425260e201c36d8631064e215c2c98549235e465c37082af055a46c412c828321ea05149d249b1871e0f041de80df00da017ca1f89b10ae242e40d791c3260e220c318808d10ae4ed483b49b18402017c4d891a320fa4c5e04683eb262d50fe8c6918720e615c442d83eb10062094a1f91c3086d50fe8c6885b259a21642a5858ea87b142c0bc5435a5664ce2445c1611116068aa18c57f0ab618d42de542b8ab616f2a12d349284942e60d790b8a84b462485c91a8a38701b420e89b125b61b842c48587238510d64359347086950862ae85810dce16f29ebd2b50db14f0612c86f3055d4ef62a3858ea73b158c1b6538580d64dda984c58725b54c0e1a0808d07d64c0c3ff8356a6071e3c3b280c124eb03a4a1051bf810e03b28bcc05f22f142f602e91bf22ee106485e51bf80ba42e48c48419108e1b7495291b12322099c8dbc6ed288546c602f91b122f246528c5d18b260d42f62b793bca1734c1c318937ea14f195c3729010824b049485e4d7189c2101a6b7c41d25b6161c8bf4d6d8b961c4c30149b1883a4b6c2c391be90b700f493a41258cae4042076c85b01da00046b79303024a429c85590b31ada42ec2bf939d01be417c4d890af272e42f42be806308d20dec4078811104a20dc85c94251ae142e636d86ef217e09c49e04d6d824a35bc98190b310b6000406f905f1ada26c61f283eb1e0242c2092cd6f10b603b400090b908320184092913101be41c404689b101824e34407846906ed26c6046806108320d0c08c811f13620ddc406880f0ed6209401e917526123c02092d0b900021064076885b1ade46dc5a2880d102a51149c280df26964f5c6ae857d02fe01841a18471024a049c0d18201016a41cc8ca876b279a00f42af9186a7af0004076885b217210649c280df26962d1440a94450afa018408e81a3040246129c3c55506b5)))) (q (q (ReplayFast.packedGroup 6 0x15dc02c822b2682067aa76c10b1d7153ae03d94e986fa4ed2a6cc0dd043946be06e8eac937f53a4a6c8e82915746bc45582c105a607ec164821929c6539c48294e9137e3a0aa74c1e903de3c22a73d4e7040a080479a54e7899212fc25b84c51d2e080c75854e382a2053406851af91560b0416981fb059205440a68f551cda3d6477981f104323c64482820f01a23a62455c2c105a607ec264814f096e05440a688ab1eaa39b477981f129ce10342078349005a14dc4548f19235e0694a71818f1e8e1ed42be80670c62067c0ff80d1122602f474c51af9e3214dc29788db03563d4431e91aea9cf3bcc0f8814f02a224441f683ef1e963d0c1a4802d0a5e3c641b483c5078638ec0e081a911b545ee79082011d4126fe7348e5f1cca08040f58904915726fc45581eb03de39927e5c151029a03440ff917a91570b0416981fb137e3f2c25b84c9081e22ac48880dd29a95396180832c9223053c0a8890f122200b2a6ad4d507da0fa473954d59cf60fbc7c048ab85a6053c1648151029a085c48288ab005a244c45494d5121d22ae0a68915122222aca6ac0bd1d420fbc72f4fcb85820b4c0fd814f02a20d240168fcb29be236c04394d511b5537e9c383c729bb53740d381b31c6d537677781ad1c654e1e9c381b5035e3bba9c3cf05034e3cb27e5c2c105a607ec0a8814f069200b429784c9096e0da420694dd1f9614dc29781a5036a069c9c38f2ca9bb3bbc06e8151029e0d2401682c9299a3a4c10089049f9705440a78349005a236c29e853705923f2c0e080db299a18fc3164fcb8a7a14dc16982c90c7a18b406e8216937f0b0416981fb0992053c25b81511d063cc4a6e802d0a5e14dc78481e9034e236ca6f8f8929c63e64a728369081a26fc3e092ef275a42e47dc85570c7a16ec3788fcaa9cb0b0416981fb010e5356a6a891ea9c74b7ca70c3bd07760702a6fc2c105a607ec7988f09034e3a0c0f488db0a6e132425b835128a6103c3da890f0c620fac7d589bf1f324b7c9758087038126fe0a8814d0afa019c4df54dd9e623a0c0a8814d06920d2c7c48f99007a15f40338f0903d215640d393250f6a18c44dfd3cb033e26fc75654db836a42c441f4905829e05444828903005953660f58e64a9af02840ae54d58b6e0702a69c5e50bde150aa31c42f099e02840ae946307e5534626892a10e1d1fde3f387f6a99f1c242e884caa99b061410b54cb89a651eaa64c43f06c20f4aa63c12d026600b2a62c4ef0dfa134c3f554c383ae0872a60c349069a101a1f9c4cf07e552fe33e86850a8552f61e983cd0b064b6aa33c30928cd207e40f850ca97716741bf83caa7c3130425d8482862b0c541918760a2fb18e49f0501387220ea481c41f385ba088c0f9421fa02646f40d8917c8437087c163821a83e7072c0f954b98be6101aa5bc1fd043152d6336866f1ad152ce3068313043103f622980fca963121c14454af861e13f439354ad85c60624128548781fe521aa55c1e104991ebe05987aea8cf13bca33483b89b620ea95ec67325790fce1eb83f2a9531a4c14854a78ee220c234dc4f50d3552961818724a947224ca3854a185ce19cc386549f81520294016549d89761032a4dc56306d51d9e3b3870ca9331a4c08b828ca92f13f4a34549586564a4c38747f1898210321f8c7f107e14af617392bd0e19524e3118321043152460d491cca91f033410b548d91121c3234dc69b0e49522e17684df0bae1c3aa44c25d0e2607daa43c66304bd109e1eb8426a90b03fc13054838bee02b40fd548184b2182a9ebc58527ad51fe18792870e4951f630b8726a8f704140ad52bda57a093a2e9c1fb0126174c1f1547984c651de16681f6a8eb135c335870ca8e713e4a3454718cd61efa2e2c5c51af651be24f8deca8db0c4c10e546b8d561c92a34c30928cf1a743925465819e08723ccc7990295518e40c87a2a8c31a4c39247f18fe22242a2fc3e309951e663cf8798a8bb07d40ea86008b8b129c2e2545b822e1a4c145545981422a0aa2bc2990536170aa2acbe10142361a5b1cb63017a2ca2a29c559217150be2ae942ea51b01bc94654518afa067aa27d34f217151369cd885d0b314f1e03793c70285512e03782aaa893048444254478a9a00d43c1878125de18c441f819109660b8c0e58214857300d49a793ac842b15c402c84b327fa08c418282150fa60ae2a21c571287f15342c9441185c608c4208542f8afe18ec37885bca84b01c425c53878c7a16fa3e6c461270d1e1e3c387c68ed702340cd820d817e048c3b542078a9a00d42b880570f061e049778631107e064442984b327fa08c41718207041a022c3e681f2a0e300cc1d69070a5db4bb40c8486ba77621aaa09c63d02814f563e3838f0f0d4f4e0278366a79315941b653ad8a9a42e29d3c76f274b1fd419653a38fb208aa9cfc56f074600d49a5c54d25a94d263c093290a454c5e2a6856b216242e2981c03100ae01ea97dc0310ad64b5623c807aa5830f94996428f87720a3a416c55f07860a3a26ac051251d0a3e027828e889b0d6c99684d5089a0fcc40c882ca54b155c85c52758aee4e9a8e1c55d0de216ea8dfc0730f7946d61f291b18ab24cb289bc583226d1fbe2ac87eea27315d489c51af878616fa89cc031227146b61ee85d4a34308e4145519f90121e2403d5197871e) (ReplayFast.packedGroup 6 0xebc03d80591e6129f60d994530f764bc49cd931126061fbc75691371f5502e60258e5300a20524767400991560b0416981fb0172002453e8085096e012c264840f172a012c0f780e529aa2efc24f8bd094fb0b0416981fb115602e40048b9520fa12e472390b107de29f4721855327424bbc42c94f71c9e06d42b7839f0b2542c600480b911560b0416981fb172a4e8c83e84b91c8e07bc01790b114fa4e843dc878b29de53ee04680a2a163132425b83510726103c5df507d915602e400482c105a607ec5ca93a3099212dc858835107de103c83e50b1871e29f4721855307860ee47278e47036a15bc858818ea0fb0e3c45580b900120b0416981fb172a4e8c0f780dd1c5641f4a7d53a383de0b0416981fb099212dc2068e4b07da2f5407393a329f60d4431d83d2a9f7390c02890b91c5d4e8e5df94250732391a9d0d4dd031d42e60838bd0972b00bc26484b71c4e012c024840f1ce626fc7328e61172a39fc85c93a129aa3984739845d17a14e862bf83c929f942e67308e651ce60b041678e8b04c64e8a5cac1b5107e1eec97893a0801302e4455802f001253ec73b85872a0239fc2a381b9137e399485c8b9525de4b7c42c838f0772166473984a11add540600494fb1cee4bac85cc00900ee22ac01789bf1cca154c0d990b9172953ee00488ab25aa0e84017805b00f61e0c9778e650aa62e5296ac1ad1cd12e564df93251cc91f5e02d8e69035a11e62be8fca801302e4455802f05820b4c0fd8009172a1f5c02d8479172e3aaca7181ff1e5a06b42be819f0f824bbc0c78f04972f016c2a381b9074615bc96a447980b60d0c017808d08f253ec7c280511e0a3b340be81b3031e2e5c3da54fb872e41f223cc54703720e8c2b7847926051f5ea7d81ef1f2a06e4a8087c10fae08ac0ff94e31d4a4c1c7925501899212fc25b84c525de063c20a54fb899212dc2c392df071e0ee420794fb01ba07bc75083ef08922f52a7dc05720fa3e1479081b9040212cca78d35126052e5600481ef00ee2e541f68fa7037200049d690b98f721f6411581ff29c6039a5cacb95099212dc206800900ee02e4455802f05820b4c0fd80e721723e9c7c881b9284a0e3c79480590ae23f2a85cc1ef00ee504c5df90b907a5504e1c783b5284a3e5285cc051177e2f44765938729c22c32765c1071d912e5626484b7081a00240f7807705820b4c0fd836f1d962e541ce8fb387a22efa5cac05b17293b2e02d83ed172b3e9c0dc939f000100260f780b9115600bc16082d303f6132425b82cf282605f42a981b321721ed4a7894fb081a00241a1805b289e0e5c1ce8f811f6601441318ecb04962e5404d8b9782021d92004d4f100ee00bc004838f01ce50945cb40098366154c85c87bb27361ee43c581ef289e4c0c00480a307da53547538f9107765092a7dd4130366154c05c88ab005e4baca7d944f29ff016c02c8f24a9f753c41d08b97858207bc16981fb1f420b0416783ad1efa01441318ec90496117c5cb54f18366154c85c87b90f1615fc0f7802f29e2028c004944f071e53eca7ec63d238553ee1c7807701ce5094a7cc3a107663e42a78c1b30aa600bc1f694f129ee0e3c1e183bb289e016c7c854f787ca1f22a78c3ef0aa615fca6a863d238606cc1c783bf289e016c7be5413817222aca0994f0a9eb041475f541383de01dc01782c105a607ec25b8eef037a0164a7a871d1e2253dc1f283ef28263bec2dc87c8a9ef15fc26484b729ee18f4a7c840f0dee0502a7ccbd90dee2f5c3358bd0a9ef132425b840d0c762f52a7ac1a503de01dc16082d303f6132425b855d0dea504ca7a840d0002039c5ea85b7284a2efc1ce8efea9eb15fc31e81410b763bec1c7855129e7467c99654138afe0fbc1f68efb28260002a78c1ef00ee02e416082d303f6537431d8b16a0fb0fbc83e40b985a60b2410c80b890c7218c978932ca74711841258b9694fb3bec0258e3291bb4e8c3dc40b991560b0416981fb137e02e446e8a7d1c6653749a08eee94fb2374a6e8a7ca9df03747154a7d94fa0b0416981fb115602e42e489bf0aa6063c3dc88610bc60fb43ec8b850456080c74b80dd1e5129f646e82c105a607ec45580b9137e00bc7328e270aa606cc99287b50c6239a402c927491bb0b0416981fb115602e44df88dd1cca29f40d38e6894fb154c02585c9005e4c943dc88610fb2178ca6a80db170a397a46ec4b7099222ac025840f05820b4c0fd80b90b9226fc46e8a7d0aa6063c3dc88610fb250742f194d5170a036c7504b85840a08aa53ec04b1df60fbc0418b0c91bb012c46e8efb07de2e141018eee91bb012c0d388dd07de3c8246ec1a70aa601242e4802f0bc621943bb8193020a3ae205cc9bf099212dc7438f0d29de02e472b804b081e3e341f78b0d034e3cd205cd4ef02fa3a1c01784c9096e05340d9818f11ba2c1c53187b90f761e2c05c8ed100a2103c7c683ef161902e67438a7d01ba3abc04680b902021dc253ece87099212dc53e54ef8aa63a1c0d2818f0f721eec3c592f129de012c0288e5702923b4253ec40d1f5e0fb426484bf096e13140a8814d170a29f405180b501a23ac2a77ce87005e132425b814d081e3e341f78b8514fa4cb41ae94ef1cae01240838ed0a9df132425f84b7098a0e5c1d483af01463e747d78fbd016a44dc75853418406)) (q (ReplayFast.packedGroup 6 0xb4c16081250792389c721856303ea38cc0da93ad262e4bbc72b88590b9619e43718e5b0e2618dc30146799c6606d42cc43c9817206e41e486791ce6166401881b910ba4e6c03d80591e4119e605c81b90cf239942a680350b3221649778191048e051c0a48e631cc201449b546798cf206e4a26888097830fe48be4881806201ec3fec0591ddd19e60dc93ad25de3a721e4c0b90372002437186e107920d647458f110572016479c43c983723a3c78a82b900b23cea092c0b90012049437186e10cf206e41e446799cb60d6472e43c9801202e409286790ffa4b3442c93b50172002409286790ffa4b3442c93eb0dc21b8c2b4856f0ae2002444083c90c6e2f0233cc6e10dc61e0c9cd92cd10ba4fac44094e90ad218dc33c48819fa60d647e746798a9619e2092c8810372513444081b9024a1ff274ec8590b312f0679d930d26ea271e0a38eea8ffb06e401b87fd2676271c738930310b63a7406e8f6a938f01ec02c8f3927be3ae2440ce27110206bc71b4881910215c471b48818a96165442c92ef28a638ca33cc03727ba4cb41f286791f9e4dd47eb46798ac20d648d98fd287933e8c1ac8fa0817302e479f41a181ca0f2a05cc0b91ea200240a7814d110204e413382831e323d844e38bc116be0f2437081a111de016442c8e3b259a19e24e3cf610dc23d74779854d0356068402c805f1c76036474c48819db222040a189c69ebb0e3c1d583b11e863d2c75dc56301b52f061db83ab1c76012c7a14b5f83563bca440ced9110201244e3c1451d7522064408ed891df15b437085949103051c71d4679809601247a187fd1d7519d61fc8364879315347794143829e043a06dc3f906d102e673680090992053c25b815101b602e401683491e86050c7a5840907d60d247a1853b0ab6190430087131eba116c4e541439cda05440a780db017200b41a48f43007a0d2c7a3853b0a7e0aac004855b05a60b04321839303ea3bcc302855907ca4cb43ff86312652039471d87d51ec23cfc37785bd034a220478c40b99cda3bcc01d82c105a607d429e80db055600242ad80b9034a0f241c785b70c0a0f9433a932729c20f1c7a38e3b00b6050c3c0807a8ceb0e3c77983c3077e3d0c7a3855902861ffc99643c98ab619d432183c90b7519d616082d303ea14f42ad86410c0a0dac99343c98dee3cfa05cc0b91c760f249dc8f468793036c15580090ab60f241c783990b7e190c7a543c9817238ec7368ef30076036c15580090ab6050c3ff8f3f0a463d0c3f7933b1e963d741e493968a470f1c1b541439e32019c2be814f029a4ca429193c306f63b647b0846302860a0c79f40b99cda3bcc01d8f1905820b4c0fa80db0556002403b81a900b2236c05c80a1071e23bc22080e7264e0eec23c8f468557053c0a893da81b700242ad8e6d05a60b0400c801717823d0c06d81a5055638ec1d686790c86271c33a8531164707d430246759c763d0c1d689c70c86156c2df85bd077e19d47a385cb01ba016c74c808d1645271e321855b138e11042df4b239d323d64a08820f1e31271e16982c90afe160c7ac8f1904323d1c02c94e31d32023410794108cf32f047a182ab1c760eb406d81a5005e005c00c80090ab639b47a5932707d62c8c4e386350b9650c433ac5430c021b6c325870b0cf23d742aa8674938f3d0c1a0855b059e13147ac86410b7a1bc43758f5d0cc23d842aa845b267619342a18573138e1ffc2e3884c96470aac07382d3059205440a6857f1157086406842ab81b606945e080091e86012475d8e6d08ba0aac7a5932707d60e940428d568557156c25f84c50c860f242df85830b023d1c7b0847f0726119c6b040db978200242ad84c905a60b0425b80db0c6a172c2bf82ab1c7607d43028409079216fc0dd8f3e8557036c2bf80090ab6005c00c85cb0a862f047a18e6d075a22ac9758f47164605241558eba9647016c1d687830f024b3499493dd27863d7432b8f6091573d0c5918e6c81b72f047a18e6d01b638ec4558b239e960eb40178ef30fde20243c4807b00b23c62455cbc11e86036c71d83ad005e002473682d30582190c45581f51de615641558783259a4f749968f5d07ca29f638986068557053c25f84c5029a4c0c74c8147226e3cfc76c82ab25c20a0c23f48ab94fa036e5e08f4300923aec22e88ab1eb20b4c1648f190432036c74c820f01062c8a455cbc11e86012475d845d1cda3d2c99383eb01062d7a05cc55b0c8216fa004c8ab001202e47a18bc1809638ec02889be817300247368f55017207c47794a7d9c7626fe0a48eba817312dc2648351081e00247368f5507de154445582c105a607ec05c80531e7e044412c8bd108b63d7205ccef3005e012475d810503261eec978810706b9002645582c105a607ec26484b700123a0c05c840f1f1229f472989bf1f8e02147cc8bc11d5a036c7d583eb07222efa5e0c0e51f323eac1c8841917813f1e00488ab14fa394c7e3808509713f1e00488ab14fa394c78489bf01723e24741802f1f8e42c4a29907d0f721f649d08fb9074e3eac5c280db1d594e8600488ab14fa394c78480b91f123a0c858802f262241f2858c1a71e6141f6a2987bb25e21fbc5cac0e51f5529f600488ab01723e240178e831e1206cca2987bb27362e547dc8a7d1f32016c1cb807a972b06cca2987bb2736) (q (ReplayFast.packedGroup 6 0x7a40d380d9042e3a9c1008b07010624121e4c1a7000106760a7815111b6237c016412585a60b240a8814d033a46cc0ce83c91c9602e409281ad1e5104963eb80090b9602e4092819d0f2a42c431a857f0c5a0f247258f9100b64d0c16982c9042e11e479447d7833a1e541e494f91c950f261e4891326861f5c21680b9033a0f9409287952162002416982c1059205440a681f527de24543ed8f9d083a22ac75247db899212fc25b84c502a2053402d841708323c3475881b303d2034403d81ff0fb524567d08e768faf244c3ca89151cee0e7405c819d0fae039a48ac0b9033a0f241f281250f2a42c400482d3058207d4320945492270f241f280b9024a06743ca90b100120b4c1608e271c8e07d471993ef03d2395c20b864117c10f261e48e3305820b4c0fa83c91c4e02e40f48009024a06743ca90b1029e42e4717891327de4d4c99349139c8e053c0a88e57082e2f3c4898915285a4c9a85cc2d3033a0b240a8814d217246ce45580e6a1730b0416981f51c4e02e40f48009024a06743ca90b10ab6053c0a885cb0c6a15fc9f78603264e0d247658361005a245c22f87131cb53b2e2dd85bf0dee06f21e4c19d0f2a53e405c8795079239dc96a8eca9f43105c7434ecb9cca016c01a807b0f024ca47348b450afa3f2c72f43c9817204940ce87952162002426482d3058212dc01892f503661fbc0fa83c908123df49f791391f190f260ce91b301724bd40d982c105a607d41e487951d962444073805117a242e49888ec89d970d2416082d303ea02e40ce8009024a1e54858855b029e0544765802d0a7a243407385b7122e180c7d0810f26213e860d980311e4a0164389944f0aae3e82765c2c105a607d405c819d0f2a01441b08bc301ce3b2c988c1b30062016ca27807b0a321e0c977818b1f9653b21e4c14f02a2236c58688df16160f2499352f581721e5426484bf096e131420a94dd00b600c403d878126524bd28d9c03101721e540f491b30f024ca426484bf096e131420a92f580b653747778b450afa3f2c74951b38f2a53fc018807b017206b40f48eeea16339fc7278fa71f2a016c1ce803102a2053478281b303d201eca2787850a321f649a2841928063aaa3f7c3a90fde42c261fc3ad07663e02591c1f50c0d1e563ca931100121e5459186350b9606742ad84c905a60b0425b81f5187e10243024b23a3662c8c71b819d1c4e1e5405c82d305820b2410c8e57040630e41dd81f51c6607a45c14c399c96389c26484b70812390c1f58b1f187216dc62451b3a9ba02e270fc55b059e13142e594310a861bd43778660964702e4a6e80b9033a1e54004855b09920b4c16084b71c3e39a402c92f5236610240e7807b0f0218c493a8b231d0d46ce97a8e1f1cd2016405c8795077646cc9a18e8726a301ec9a89274a5eb387c0ce83b31cf5387e3ca93111c3d46ce0ce8fc69c3f02e40ce87950012156c26482d3058212dc70f840923662c8e2e5863516454bae0a48eb8a36700c48d98f291e423bbca2987efa5921fba8d9c03100b201ec3c1878125de18c493a8f0d28a63e3283ecf291e423bbc1f581e9177d387e97a8794987f0eec7e3479586de067409280b91cfe393c7d38f2d006206b402c87951f7a3c140739413289e14647e5479580b206b410192750f861f64115833983d23c120cec125017241f40ce8e7f1f7a393c19c8c3f1e5a06b402c92750f821f1c977939b1f9e3aac3ca82ab00a23e148588f048f2b1e549814c3f824a067472781491d990ce6092819d20fa0b4c1648f9529b204940ce8e4f20fa3ef405c8e7f02a205341d0833901a23aaa0cec2d3058207d40ce42299cd23cd479283391d2d073e01880371ce5067683e82d305925364a71907d0172539c00481cf033a08a4220844325d62e1453ecc3f0b8f127461d42298012073c321855b029e0544302853b0a7a14c401682290dee16f42dd80530b8e0a7c08845c7829a111c0bc422985820b3c2e3825d0012073c0a8814f0c86156c302853b0a7a08a401647fb9e1a3bfc2ba93448b8f00243218a7c8453044402941cf8ab60fe41e18364833b41f471380090172390c72b86430ab638cc3fd91b307ca18142e38e330ab207a40be83411cae387c16982c9029a38dc10c94dd040615dca298a790f6a1ee404d8631109a1f6411481cf033a08d418082df274d1fee71985690b0638dca6e8e470406019ca2987fb033d46ce8d99453034a38fc9cfc6f70b7946ce2ac81e9007a1ee43dd878b25e253ec9968e2b226e0e4c723507d8012172c31c9355236641f29a1c035006239928d9c55b22fa180c2bf862908821cc42dd50b18366514a83ec00926aa2f0409280b91cfe393c7c2803120fa3c142ac90b1289e016479650b1871e0e5c25c8f94a0fb06b47964fd380b64d0c3ea4b85875a0e847be412580120b4c1608125170a3f4c83e81f5178141f61c784b9076e391c1ca8e429faf3f5c1d783b51f013f5e72583a71c853f4e09283b70762392a5c2c125076e2e1233ac6751ef92e1605c8e271cae38cc0f481b5275a1ee43ec8b851f9e38aa33ac5630ce93f3e16982c902a205344554bc18ac62f027e3d42501cd3dae7be8f3f1df53d767328e771e7f016c9cf4f1181ba392a74ec06710d90ce6046842306712206231813a8cf306d49d643c986c200b2092c0b90012) (ReplayFast.packedGroup 6 0x14867988f090fde3e243b28f5d1ca606a429047659eba394c04b87648a433d7472980590abe00c40048ead0856132425b8097081a01ec3c08631265241f42908368a0fb05341dd8f990afa2214836837b033e099c774846303fe4f1a3f7cf5d1ca600c43f78f549faf06a403d4f5d80123ab404b8f5c8013025c83e8e531fae10647cc806d00113f5e79880b30856132425b8097081a0b4c16082c903f63d5410b82011fae310a83ec0b30856025c03b80e68ecb10ac26484b7081a0e741da83a91f323ee47c4855f21ea148600880088247083c2bb841d21ed02fe0bf878f0c62067c0cd80bf0a42048c3b2507783520ed42b8934a9faf02845c34fb3819a04927d0c4fd02d13d7603480089e2301c4a714e7b873a504a739c897265939967eb94eb1f01397e7a58faf24ea3ca272ec4df05da1c3a72dc8011c7f4a2c1964e319ea20e8c7a34e27938a387e20e84191f3930e626f870e938b132425f84b7098a3a9c75884171d4924e61cd9076915724e44558f18927306b40d88f50926713f4a4b9285263524467ae8e7e915706e4796488384022c1a403c39d2271165e0928e3b100e38ac2cb82c105a622ac0fd80551ca6389c0f788830c7603747138e5303de132425b8e4b081a0fb45ea48839c6e38ec16982c91cae08641018883034a24d2455c597024a201c715807100de389c71d893311562442499c55b1c6e38ec16982c9034a38fc49b8e570432080c49985810dde4fa249bc01f004215fc70f49118b2e04944038e2b1c6e38ec02a89351cae15fc48849358406506c93a49118c6a172c066862c8b2f04944038e2b00e2391c71b857d00de38c47138e3b00aa007c72781af1222080c72b89351c960e6c42385971cba390c2c289370b96212472d854921de215c3189329110a0dec71f826708c646da49bc125100e38ac0388e471c9e24d4725839b1c76389c26482d3058212dc0fd8e53081a07bc1f68fb2926b201ca7749119c5638dc71d8e4f035e01c4723857d00de015400f819f0f821f0c31892cd0fb2215c4888e53019a24cc49a8f11035e15f4877882310b6152472b8e431cb6172c2c28848926b0e7c72349339c6238dc72384bf05920b3c2628e5d05221224238891584e2307a403ce3b059202cc16982171c6e08044038e27058222ac0fa8883a9ba2c1a403ce3b1c6e080416480b305a6085c71382c1100e220c0fd8e5303de039c3238b8c9107201c05988830c86039a441c8831c8e201c0d28e3b1c6e080416480b305a6085c48a838f077e0eec61c4915900e156c4418e470b06049403985bb0b0612fc26283850dd6120a403c1a5024a38ec71b820100aa0534727857111be201c193851702f124460f7822a920b298c05e8b0e91bf02cc0734883910638da46ec55b0b7d22ae0f48e32910738eca6e80b3024a0b2416982171c7608042be8e27011a01549e588830f8e18c420c84231026215c7258e5711560dec9e184631cba23747278855214e396a46ec63d27cd22ae1b78e271c760b4c16084bf098a0e7c1c983711c9e390c31e857f0c5e050435281fb1ca607bc5c487d78d6e11fa3cac1451d710f1602185590f2a514a06dc56300960f1406d4125817203940924795a5924cb228ec8dd0cf10ce619c8e7e88f3042c0c84389915639ca05cc7d70171067626484bf096e131473b81e9082902e61c482c105a607d423c812501720024164821711be1e54a7387bd270e1f6c01d81e9120a19e43dc87bb0f164bc40ce885b22f506762b1804b033a021c1b483e529f63a9402582ab0a39241675582011e591f6e77782011d251ef62e593f48f2b02e446f82c905a6085c1c482c103ea04943ca8537120607a40508eff12661474993479588f202e446f82c905a6085c1c482c103ea0494264814f096e05444898409120a1e541c7802d0f7a4e1c3ed81e91df60e9c78247db81062c1a3dec4c9097e12dc26287db0f7a2442489c14f02a20d24025802c920b11e405c88df05920b4c10b8389058207d409284c9029e12fc25b84c502a210243ca802d120a4e1c48983c1122324447924913a70e132425f84b7098a1ef483e8911834e1052482c08501062c7246fc2c905a6085c1c48479024a02e473b8e691cbe39940d382010696053c0a887db055600b496f808711c11f6e26484b700961024042808316422c742168b1e871311e409280b905a6053c16481510fb61f5c10b83891cd2397c73281a7083208045908937010600b21c4c2c905a61f5c10b84c90fb60b040fa8479024a02e400484b711be244c204890507d624441c481e9010a2efa1c4ceef07123a4c2be8419011a0804a074911829e05440168911122a2712489c2c905a6085c46f814f02a2012c155802d0a7a244ca7393f1270e24d4043890d122a269a49ac8db11e224560f484191d25244e497808729be238246fc391120a012c46f49059df63a8479081e9083208045c348df871e526a3edc7d70fb522ae0f48efa8fb70b0416981f50012132425b8349081211e405c82c9042e1f6c45594e727de4e1c46f8f2d1e4215bc1cd859691bf15f41008ea107223aac0d78596915724d449c83eb08323a823edce691cbe106410089388faf036409247958696049405c8e771efa0fac06c834b1e4a0b4c16482171d4a080449a44799e5239ec09280b905a60b0416481f50002))))) (q (q (q (ReplayFast.packedGroup 6 0x131475880d71f5d0ae60ce82b9009a0ce4238859900f601649754599833a0ae4026804f002e0ce40e78471273621742cc867500b241da33ad39b10ba1e0c966834b08e200247908e831d72172c2c387cd276a3ce42b685611e76195c2a145999df63bbc2a5844d8ae2164a15cc339033a11c400482b907ca101422687fd00f61e0c96693211df511360ce8339057211c42268009080a0f94238878327364b3442e932128863c8215cc1cf0672067423881510162077c15c883f0f764e6c226c07b00b2015c06a8e96857311c47798eef00b201ec3c0863110a60ae42594339833a00240178037006a166477d42b99d2607fc78841cf833a11c400481cf005e00dc01a86ff080a3daa0e7c44d067211c4004869f00b601ec3c192cd05720f9433a81ce857311c402d807b0f064bbc9668009012e054405881df107e0ae437fd39d1df51a7e238800902a23e441ff80d701623a940ef80571dfe01ec3db883e889b0ce4238844d0f0601ec02d805701aa3a92226c09708e2132425f84b7098a054496692ef0d3e113499083e50162077c41f82b908291a7e00485998ac611e6202836c889b11c47b54339809a013c04b847106721e0ca7f807a867311c47b592ef259a11c42a5835b05723b2423c8efe8573152c1a0847100b615bc03d93450f024e6c994885d06f60ae437f87011c4205f442642c183be02c215cc4f30ade152c877932d07ae11320e7c3ff080a3e020cec4710012049402a8339033a01bc16082b90b32073c7348f251dae00c42b7934900f5073e2388125033a0b04004833905721664037869f039e00c40198e6d1cee2d8c7438e611d3a152473886e91d151a7e092806f00aa11c403d87810c6212cc34f8203028e3b6234fc12500de271a2ccc12500aa3d4473f8f2d1f7a00c49a842c1833a037458f80090b9604940ce806f067211c434f8fb30b323e547968ee7108e0b047e145998672067434f812500aa11c42cc87c727364d0c03d459988e20ce40ce8b1f1f6600242e5812500de0b042cc8f251dc24e4c7d14599824a067403780550b311a7e73d8fa707463e422ccc47116c600c42cc83a11e5a3b9c4238fc28b330e8c79f807b0f024e6c994885d0b3238c476b8ee30d3e3bb2718c8411e292d8e73f8e631cd23a3c1d18846963f18dc00449118c624ca48dc888487130e24482c2cf098a1c4c33047fb8b0a0e2233ac54b26590e262e5872b0c6e18aa0cec2d30592085c0ce807703810ae61d0838f1f2a0ed41d786751f2106769a19355067211c40a6838916c60ae41d0819d1d4a241458342b988e20ce49a1838916c6132425f807701ce4d540928055096e131403d878126521fec48882b917821052488cb07163a111c22082e9164e518c58f42b9a6862d8c9aa812500aa053448882b903d224147554bc19d261da478647fba6862c3c3fd81e912212d8e7188f471d323d447ac856b0c73108c9a2438980ee0ce4073934326aa049402a84710012172c31c8bc1071238c47a88f4300f6152c3c192cd265a18b41f2852722f90e2603b833901ce002431c847126aa05344888b1714e207a45b18e928673049403b807101ce01dc09281c1059201c4169821700aa004423880091ca60ee419c8f2d1dde3c6473483891e410ee61dc8eba8673049402a83391eb23ef47868e871f1a0e261d782b886734d0c9aa812500aa3ab43e3939b00f638cc1078b071d9e0e241d783389d9f3d441d78f429d5b15dc93a819f041e3a62741cf2d1e6a4fac7904e538b96161c31c862c9c673aac1d78ea09c4b01c40734e1f9e520804753447188e20022114c2291e312e5614b813c88e311c44554b5f8ab61bdc9f448aba9ba3c6477981a91c75214645588511c9d24de36582908ee71dcca1148519c6e06ac719447188e201ac05c447188e201240a1447188e23b740a28ebe8f2b034c092447188e202e40358ed71db2069c76947858dde50223b2c2af0e26098a238c4710022011c0924521821e098a244c14f02a214ec29e802c88e303940d280b900d201b42908471022e12fc262848102861e540d3800c88e324dc2ad806d00d211c403f93cc8173039406f80b888e312fc08b84c509120b2416982171e963a647a38f191eb23d8470f820f08e2314a290d3871ea22d7c78c42c18b0a18b2116c049021d066e14b8138801308b40cd80091dd201ac03982c0801300247d580e50ec90b067cc83a11ca508b60048fab235e3cc41608e53045a066c2908ee900e63e642be80091f56038c7aa8e8329e22142290cf310582394c116819b00aa00247d580e31eaa3a0c10080312606023405f8780845b00247d58fb904590b060048b94845b0394729419b80123eac07181248013066c00480df1d05066e72983b302a200247418ecf009e0b4c16081f701620f947848f55036614847568057006a389403d87830f021e1497786310fb2209421d8f312796080428c819b045a08ac0c8823105ba0bf40f0808b09a61e740ae4ecf9e123e242ac8043085612dc26484070a423ab40048e8302a241f472983a900ae3ee403d8f5d0f06077c96680b1009a41c4767507d85a60b040a8804703ee02c27dccf0903523cc27aec55900861fbe9a793248ecb051c72945218012035474140099eba394c01880091c4a3c242908fb9076a06dc2a68f3100b24bec03d82b9288d) (ReplayFast.packedGroup 6 0x24001802f015e035c5c282b929f104262118f9081af01dc06b812500e2039c00180af005e035c092807300120ae42ad8583071e190c2dd84bf098a04243778483070904261d68f6481af02bc1c780092702038c61f40af815e00bc00480030ab611c4169814f059205441c486430452035c1a58583077e44dc10b85bb1ca6539c497802d00aa01cc07182c905a6085ca73892d12620b3c03d87830f0218c43c781091d5a39a474b8ed7041a1bdc1438c168213132425f84b7098a3a1c79a8eb10ed63baa06bc009000600bc1c482290572190c10380af0ab611c47be80d7024a008400f805500f61e0c3c092cd0c623c9493a8f9d0b9615fc31485430c5a0ee40ff86010212067a06bc47101ae3a9402b819d1dfd0e261cb82071e4a016405783890012000c2388eff006a01ec3c0863124ea3e742e586350afe18e20cec03500f61e0c96681511eba06748d84397871203541cb805900ae3a5a1cbc2c9005e0b4c10b80af07fe12241c4800300124f3c2c1847127e20e5a1ffc389000600249e7802f015e11c416982c900aa01c410b83970b064fe21cbc3ff072e3e0472f80370f0d0ffe0a88f0d1f1a00d47ae807b03be1e0c05892cd23690e5e0a8839703be02c41f283ff24ea1f0c3e38825273610dc03d841d006e3a821ffceef1e4200d48cf91b0872f24d47778f5d1e410e2603b81251c4a11c40578207024a0e5c02a801f00420024001855b1cee00c403d87810c623c9493a8f9d0b9618d42bf8388872f049403b83971c4a049402a8207015e000c23880091cee0ce4018807b0f0218c41ff4397a64e049402a8207015e000c2388009077639dc018807b0f0218c41ff86350afe0e5c0378f251dc24dd49ec8fa287ff01547ce92751e49081e10393430012000c0178207045200d405784710002035474991791ddd0e2631486010772150a114c035006e0ae477d420780b600bc0018471001205441148675040e0ae41ff80d70162077c03d878126522f047ae8ea10ed23e32103c675045202bc23880d507120dbc9a289c51c4e081c7944675800615fc00486350b9608a431cc2d3059218b406a82168b33077c115447980424d6a1dcc72b120908a60928009000608a41cb806f0afe172c31a805b08e201ec3c093290c6218b431481ff28a23b5c420872b1e750e5e2bf85cb0c6a0b4c1649322841b0234106422980b611c403d87810c6202bc114805b00f61e049948631024a01bc1c4837b072e49d42348ed6872f016c03d8781265204941c4837b00de18c479a94491dd50e262ba857d1e6908a61b7822929ce514219cc01f0042156c2e586350afe150c2dd8629059e131435891c30cc10b0699692c926490ae61e18eba815f00bc057419d87ca0b02057c143137d00be0088125009e06747a183ad033a0ae47a38011024a00bc001847100123c640578f5922fe035474c40af8b06004409280170032156c2e58635015d0ae60088125033a005c00c80090006156c238805b06723c647ac8fcf0dba3a62147c0d502490676147819d0022049400b80190012000c2ad847106720044092804f1e423c941cb802f1e6a3f3c2ba86391d2d0a3e0ce8011024a013c0018471001201645c2828f05723f3ca7383890f0218c493a819f0afa3e721c4c02f00f50ae63218011024a005c00c855b0b960ae2147c011024a013c0ce8b850012000c2ad807708e20a3c1e686350afe3b2a19cc5cb0c6a0ae62bf80af8a8602bc9ba8904851f00bc0088fcf040e3a9475388231d5d081e02c807b0f0218c499492751cbe2d147ce419d8022049400180770012081c0ce80590b060134027802f001211c461f8599051e3ad403d8f5d0f061e040ef92cd0c6246c493a83e527de3b42147c04f187e0164017847100f61e0c3c092cd0c6249d48388471001214642ac819f1e1a07fc00b80190ab6172c31a8543071202be30080af0c05081e0088125009a4baa0cec5830022156c0a784bf098a053432183bf25fe23742dd81bd0dde0a7409c84828007000c1db8003033a00241c793811f0a0ea40718fa682130f949c7400380063c140ce80031e5a11c402c82071f0a00dc03d878325de4b342ac828f06b6064402681091d990a3e1038f850ab200dc238815100f63d743c181df259a4b0405842078012073e2b1804f08f1000e0ce80770012073c15c8207006e00d477d828f0005081e15c81cf033a002419c82070dfe0ee22ccc1491d890ee60ce81cf05720ce4238800907720a3c0008faf1e963ca42a6867487733c842cc8059077201ea147c563051d0ee67a194e70d3d081e004809708e2004402a80710e020ee477d807b1c463c841038ea086730ae40e7819d08e2002416982c902a20d4419c801100aa01c410b870107fe394c05881df00f63d7477987db0d3d1c067a587b71e510ce615c81cf033a002419c86ff8e023ca402c86fe8e030b4c1648e5301ae085a37fc70108e215c437f8fcb0f6f3a9c3c388528dff11c400482d305921bfa380c47100120b4c1648f191e9601642b886ff9ca63f2c10b43398a960d4415c819d08e20ce478c8f4b00b21bfc02689be8dff00241ff847102a202c40ef8f5d1de50ce62cc94e70672015c03d869f8f024e6c318885d09663a0a19cce97067219d602c886c8b3301dc059833901ae15ac79480591cc90ce626484bf096e)) (q (ReplayFast.packedGroup 6 0x273e4e789d1005942c60ee840c9da313f41879289112a3b42850c31b051141f6039813e9e430c6c79047cf84721f3a75aceb50f551e6e42c859082971eb43cd814a8e53227c394507789ca17cc38e5071913e1ec431c506d912a1c020ccc1351ef9065e0cc8197294d2f7e1868bde84eb0c1444a87e304ea022a818c50702e1405e35c828a9fa74a4c3df4fcf87d221027a3c1071e8d3f2e283813502e13f0e2c486d097bf3b5c5ef4fbd860a0c3467e4ee78666227a388c7a70e21187630e8ee69f7313e46924f598afe3d627d9c7cb06593e6626c8f989f5719343b94fa39f2a4634a4890309f2b3e540d881b722e13e7626c82df1f33041c0ad406980d2085a7cad0090356405a79fc5811e7e1b427c8c1b9035a47727c6c60d295d3e2617692949f0b1144359867b0f991a4618784fd0d2252ba792c30f1e493df611c82869d970bb426f8eca8c7b18f41e6471191261c427b5c68704b93d9603581389ec34ce42de8f598b021cba7aac79f07fd3d4616681f49e9716043684f4785da4a543d394a29e87115c265412789ee0c3c35881270d213cfe29585bc8f330bb43cc92949e77224419986dc9e7308e479ac6b905113c960e88217257202cc3068f251f413cc62bf862a9e5b0e3c2ca4f2981fe098a792d285295d3c8609882869d170c847454bc18be22f0278cc6bf026a0a2a78ac11d04ed3c46253849f1bcd3c3608b82909e1313f498d4f0589b60fb43874f018d461aa44269360987f08e475c8c3e9dff0bf41964e8781fe3a1a77dc1d503ed3bbe11d80f104b53bb6170870c9dd71b2c3974ee98bea12da13ac2750e4530fe11c929906321c2461f4ee78bca46b2771c62726153a2e31386251d153b8634182609db317dc0fc4ed789f251f2769ce2f11413b46380945b02cd3b3e0c38e8e8f5f52bc3d78fa09d9b0fbc9184ecb8e1e4ac41ff4ec9812e175c85a4ec5895e527275dc70903aa0b5a75cc2f30d06097215bc5d70cc6122213ac2b7041209d275ac8890e1d3ac60a7823b252d3abe26f82ed02b64ac43df4ead8dfe1eaa755c48f1bcd3a9e27d931a9d4b0c0471f86389d434a2c0b44e9d8a4e502a74cc2cd057e0b4c0aa4e97859a0afc12e43f987a20fe41e747cd847a19823b9c7730f99247648d891d0a853a4e51a8a390a853a4635b94369d1f08ec0164e8b85e64a5c954823d0a853a1e33182629c671b247194e839cae004402592db07a107761ee83df03b939fe02783d282ab4aa40aa82d69cef0bfc73b4e7b8f960cc273bc2fd184139c611e82d69cdb0d241a583ca9cd308f41314e6585ae4aa40ea85429cc738fc98d4e61a5160ca272fc023027d196e32d85429caf0f4c1e5806d25b521be43786769ca71424191872e9c7719dc439882e9c6f189c2a14e338d86150a718c2fd254138be3bf832c9c570c040b44e278c4a46b23e7c31b05ad07ce3e781f29c4b12dc12d4e23824e388627b81669c3f0bcca3c4d6f8982101a61fc289182f1ad435e854297830bcc0e881f68c3f187c310854288370e4420d461b8dfa186a091c05f02452d8e17094d0968b0e847e94b1f8ade43ba0a1c5570285271e2158e2687e710bc1f949bf89fa51fa498c2e528f524b6179825c920b06d498b48dd80ca41b2445c1b71e7d030637980c090a7010c6b7484780be4f2a3bcc3470ef11f761a387dc889f0d1c2274237830608da3b5c2e90ed51c0627e87008d630c2435843ff85da0ffa420c0432361208e033945089af135ca5047fd875a4f723e6c0410f991f6e0d793068f6f1b8492743898aca0e223cac3c71e011e3e1879289112a13f438081670d261e1e08b84828ed71374a6b476989ba0cb43e594d68e030c3c39246ff85da137c3cf888902b6521c3df46dd89ae041c176815a8d6313d4a35469f8d6a1af4a694675858e190e15d81f68c7313dc08f81668b3302cc0b44597a61e1c9225fc319042d12de16682bd03ed1226179848889670bcc1518489a8ee0972200c2e128e90ffe26f815c87730c8c850427b87ea1004265427984f60ad413c439780b212ca1c4c05106d90ce61e389b08583010c2ac835a840f01ac97b41438496064206bc01125bd02c6a1c819e80ab01bc068400380120b4c164800300aa035c71582071c9602c41608e470b06085c0a1841d27f2395a0a1c00300aa0b0472380b10b2e00249e782c901ae0b4c10b8e3b1c5638dc100838902860ce472143899c7638ac71b820105920b4c10b8597279e390c02683399c5e117462842c180aa000c1038e4b01ae38ac71d8471073245e471b40b1800601541038e4b1c9e0ec471d80d71c56165c238800902a20b0471b820111164c1c72187c3080a1f642cc80b08583392c72783b11c76165c0278e43111638da106c54b075621b2103c0550419035e00180d700ab0154034879480ab0b0405c807d00d601b407284bf098a120416482d3042e0e3c2388009059e4e0402a8f91040e3b8c2348b2480ab01541c7847100120e641d88ea51cee3c947ca808d0672048c7ce42cf859e3e441d28f7c859f0e4c1cc8f80858311c405c82d3097e0b24262814d00da01fc035807d042e120458e93d11db23b5c1008e908453156411442b9815a1802114c0430581083600180e30b2d081e70f8f4a833b15f4033863126ba067a06bc0d50b2d02be06f81bc805f010c2ac93248007) (q (ReplayFast.packedGroup 6 0x54a61ee840c8a47012c2915527811a083c0614fd7806a3f5aa0ec059035a01ea9abc57d26ad218e1f7803d10c65072a92d237072648c2a91c0430325481e903845b23f55486a19927caa3f01b40444ed39da6529244fc4ef113e52929f8d3f1196154765f585e11b25546e88e8149207d546681f92030366467299ac0df0815165e277859686bb4cd41ae5517815a07e29a5c8450f3e22241ff8e5d012e4d2a9f2cf8927ca059a9aec23126b9545627782e12a270c0ca88c50d1c5e212aa87c681286d54362f491aca9970b6c1964f39852e3ce249cc06112712eee16f8bbaa77313bc9dc536d8dca4db2713c1d91c4d3b5e1868ed6828700fc0a1445585ca532a121c24308a9542e01a8000842b06c410a40bf80ba02faa44c2f3291130561848c14a9ff0b7ca7f5509836a069c8f54d618926128c24e8d6098530c0c17f82fd1851541e12e84d504b55416175870caa070ba40ae550185f60b5a5ddc2e9177553fe7d9815ca9fb40bc0d491caa9f3475c0d69036a9ef13bc27884eb15e153c63cf86dca9df4ac441d54ed860218e2941c6ff07fe0b34941532f86024cbaa75c1bd0b8153a6422850c8f531ea428654e783b61752a1bc2f50e39227ea1b889e8b2f165c28654e389de5292a70c4ef06064c52a6ec0f5021d53660d381b3203d535e0d88f1aa9ab0c0c30d4bbb85da2eea482c3b512091f3e0a687ce8ed30ba43b454d185be0572a53c18503ed528e24e8d56a13b07ac0f4909ca943157412e528ba5163c62a4ec49d092634b2a4bc49d09263782a3bc2f328ed40f617a94bf0e3923ce24e88f29f233e4481e81af203140f67c8903ca9231bcc1315487815600b2a42c2cd057e096aa3fc0290a8551f62b186489ccb0bcc732547b88a21b04241547991c2088c46d4ecd9d9a48faa35cd1b0ed62ee2a31c79f0ed5516e18e872ea8ab08947d15451858a0aec131544f8476098a53dc04904c529e653c8a7aa89b0b8419647a98f52059a750c3011d41466e8cd944d035606dc80c544da01606c48b9519ba33647740d4903ca89315943435447859a0afc1315443894a12742518d66a87313442678d1c9d1f4aa474782d6a86f206c28654318a66149c3434a89830e2a22a16c4a528591d9e1708766a85b12745724a898a8214bc7b54a7b94ce2a241108a7a8803100417092a0a84714343d48168a837129424e8d32a827134426784cd1b2d29e653c8a650446298a53cc225044e29e2a08c493281f129424e8dde9cbf124c2528d3c8037006c72f47af912a4a240e883190f5d502e3b587cb1e315026181830115f14d8608593612685500e95592a298730bb43cf888907fe30e49e7c097279d4c3e337930ea7f34aac38753eb8ab64afa9e8d3eb27a232d29f5c66d27d53b861518ee0a7eb0a0c154465ba53a196c265465d830e00a400f813b0521091632e824482c704740b1535b86324d6a9f8cb7303122fda9f5c66b1945052e0a58166a7d31afc09d53e385c21c3a6acc3e91ab13c5622884ca8fcf1acc228847e8f5b3c2434e87ad0fce3c529eec1cb05c61dba78ac2311e294eae29993aaa0e30c3c838869aa7434afc2e593a0a49f38349278bf68fef39ec49842799dfe1fdc13c53db85ee0b5a987c2e5261e4d0a9e8c66f1bd14f3e2eb81f884a30414128531785ca041498b89308cbf197c2298244a6a30c4c1789350a52b0c3c94a51b1860646c222ac4550cc14f3618f85370a7a18a48cf53cb8a6e14f431453c7a51222543d753b989ea13e46df53ad85b60d0a13ac23104e94e9e9a192b109ad4e8e7d98930a61f042c98753a18a4e18aa9aec12126b909d637e869d04e90d0e181832c82a70d0c0a9539d85fa0c0c67e538f83ca022a775c31d1dd5093e085866f049d4e1e2c185429f970c6c7e551af897e086c16691ae82a7019c0a98822a6ff16e40e2537586320a649ba87b1113e1c04a5786930c1a52da9bac299061e13f47d081670166045c9b2d365097d058e183928902c602cc10b5365859a4de29b0c79d0f42022c3f094aaa6934d249a2535d86121aac9b286b0a6b74a2444a8ed1059a1eba9a8c1d1255e22643d587aea69f04143cc534b8bae102a9a4c7a711264a8a9a2c4df12614d0e17284d90216056a95ec4df02164af2991c7f51dfd4abe17684df0f3e222495747af861e1eba44dc2311132226c3ef87e7049e051413b53218f3a24c2711c3071c454abe1ff92af0e1d4c5e3d0824d8fc20932988c55d0d114c3e962824ea60f137c836c891066624c2388c4df05da1c441ff4e37a0da1fca312c6251c6d3ee63ce88951f721c92981c2f504b94bfe98e825aa5f70bd400c94bf04b94bd627e830f02cd3e861878fa0a5d718c41c7937ea5ab012c20552c1871e2102788cf111ac612846ba52998a6616f294ac32d25163c22943ce5305060ee2927c5e11b3d470e1bf83d0a373198ca4251b78aba09828dac60d0166086a8d9c5610c0546c67698726a35f1cac144519f830a08628bed37900de086a8bdc5050e5d45e6901918503e2420a89cd4af061e13f49435137836e40a287bc70927c53e36298860284db22547c686fd060e4a2444a8fa104da02cc04581c9043904c6098812b005909b618484fd0e0209b40b34e718e0e39c287ac4a11bb543be32b92b70d0d42e622984caa16b07c48c24f1985ba0cba4e8c31b1e31) (ReplayFast.packedGroup 6 0xd241cc8393073e495c0dd923089d713ac1a58349114522f613386d09173175c1f3486f81de0e3c010801901120cfc077834b069221bc451c8a320860e6482248a3874a0e4c826486f867e03bc275c3ad2b090cfe19f84eb14151f764bd8f888faf53bc3b544eb894603ba24cc7dd10dd11960c081830edd0cfe07784992b0e10ac29d85350a5a00ac01080190a7e009c071833f139e27b41eb83f10bae17840fc891c87e3137c1f88e5c867f14ec29a852d0a7e111474940ef81de0cfc1fe958714150ff645c89d501de0bb4ac389cb07fa1fd40bb81751306539446243e79e7639721b9c2ef04720a4c37f433f932e137c19f83e706e622e41a488450f3e22241ff8e5d012e175c230c44108150f9e07783e7108a0ff63cf888907fe0fbc72e43e7932e137c19fc50d09da22f4274833e86e7265c26f83e722461434274837287cf03bc422846113950dce1a5834f0a1a13ac27789cd0fae277a077c0ef07ce0ff44cb84df06e60cfc28694f110890f9e4cb84df09d20dcc28688450f3e1b74077c8b901de1124509437381de265c8348a5b117103be1fe899720d222e429d85350a5a0d2c29f834901de0f2c2d98e9281df265c1a483fd09be03bca6084af067e4d2c286433f86960d3c27584ed09de27a43eb8a0081df0d2c4cb834924a23e047c1906909be1c2c37d833f09ce4a74274850d108621143cf88891f120ffc3df8e5d0072153cac6809b0bb20f9c3f680ef0c9e119422c8779089e2794451883106e61dd21fec99720d20bb426f8a3f07fa0ffc3cf87a7108a224c28684ed13f251d44f243fd812e0ff44cb9069147e1c2c296853f0692233449089250d0e289c4f24925932e41a451f83fd012e2334490834905da137c276850d108a222472e9475136d248626f834913b227e420584ed0bae14349658e5c919b265c8348a3f09be028446689f9124a13b42868c39108923364cb9069094a28fa1fec99720d228fc45c84df0e160ff4ac98097089211043b1958f014224844f882f109da4a9c286894110864a2440081731199563e38584e72b1d564e4cb9069147e137c1ff879f108a143427688bd894a27e21fec99709be1c2c29d852d0bae191472e86010eb222441fe87051036143427484f109da4a740a688bcab1f0d341a4840f2247276424d89caa0d3145c1a48f831f02564251fc997117228fc52dc53b0a6a14b429f84491d2528fe51f870b0a5a14fc1a48a0b0d0e289e335925893ab10f48344997932e22e24dbc5d70816272a4cbc42b06960d241e589d50b6626dcac787f505da1cfc3ab89971e8e289c1a18982932f296c1a18996936f10ac1a4834b079627542d989b7147e3d1c50549d5936e10ac1a4834b079a564c4ea906989c253024eac02b0032043c385853b0a5a0d2430089d514264ac4083912301be0fb483455938a7614d4296853f1d25563e21583492b1d564628885152539563e3cf88892b120ffc72e80970bae102cac6c6dd1395562e37585bc943712742528a1aab130bb43cf88891e0a0ffa4dbc49d08560d241a583cb094a286c2d98a12917322e44db89af893a26ba958c3eb07d23b2a4bdd2b11cb911863cf88891f1211843df48b9935e0bb40bb817512f622e41808fb30db953061a68349298210242eb80971d95561e22d845d1d5d53e6a7c91faab0b0d2c1a483b307424942435c41710d539fe0238e7e843b172c2e7821c8c0b149c2988604ab07041c599405780ae0ed403d47ef80b600d43f7463d8b8218f499c5581837a23a21e2c3eb078955fe32481f9179124d60f78934aafb06d48ff486b872221ac7e7557b8d7611fa950c2ed25423972abbd5771e813f567cf84671fa955e67a484671ec555de0d78f1eaaeb019c9e1557389021b4aab8c5870c913b9e7738ed6aadf01640d6893486fb06c42b8837ca77b15c4799435586aa1b8c9668859277955b60698ea32a623c8aab5cf53035a3cbaab4c1b12ad1535e0dc94d6aad3016405855678dc63ddaab2cb4d0c1a185c10c8b1ca83b0394728531f835a01648ba941ca5874cec961931eaac71ffc99493c2aac30b541658705042e18ba20dc0610832106a736c5b31cd9557e2338f3caabb2d645a786731661556e3818705067a145c3af55598e0a18ba6bec7030eb1357e6af86171af9555e1018b1c9f274cfc72483b31f254cfe1d083991c990e8e99f8e4d07463e4a0a9c17f02a55556aaa83a507263e4aaaacf7f07323e0aaa9c1af00be24d2a8ac4d12a293f0e38387051f854c7e371931eaaa33d3c3ed92752a9f3ec47c994251d510df62c9837d283955362c38f96aa971c2416a82cb0e0a161ca1282170c65549e02c84232a4d55269489356a70f1c24383834b270d551e2a38590aa8b09c476f55438d563deaaa0d5411c8a0e847bf554187260eb4724553f873e3da2a9ec3ab07623e0aa9dc6e11ef554e65ff8c770446352a1cdd53907360e9c7bf55399f260e547c155378b0e18ca1aac54f08b60fa41aa55358ade15c47934e7387d21544739843aaa6706bc03380b0aa63017c0d78201016154be2bf81c0aa5b116c2aa8676aa57119c2bc86aea9f715c42ca47b18afe18ec2df40b18ae202c2394c4fd061a200430b87b10e513a2e3828e8a822b1e7c44481150f7d0d762ac835ca52f0bcc94b8ebb0c591f0e03587e88f17211ca7d878b0f85)))) (q (q (ReplayFast.packedGroup 6 0x399a20ad555098612d426384bd082a00044f690bb1ab50e2e5348b5b163a284c5a643718e120b54165870506e218ac4d9838a92cf38e471a8e591caa080c0f58b8c8c57160ca12863b042e18aa1c5c5830dee131c25a838b27ee2d7c9cb840712ce3d3c7ab8f451ebe0fa41d2845b1aad259e9fb89b10f8b0b541658219058607dc60d87c512ce0eb41d28e4c92cf259c51381eb181a555c7994a279de227b41018c3a92cf2c2c5e18c0d13d91f1616a82c303ee3c3c5138e591f622e241d98b0a87171bdc16a82c305961c0c38281bb1e9608640fb838b0f8a39647d88b890766243461e8bc88f8b1f140008f2b12ce3eb23e2c7c51c7238d472a8967840607ac5c6890318791f160d283b30f8a3ccc78582030aee01648ba8fd68f8b131c25a87c5270e157c2d584071ab2306a3e2c90d125e07ac1018ef0871706ec0d287051e363d3c77a8f5b1c7a3d5c2bb8059076600d42e4855322fe3a6c038838b08c635742438f630f8a259c66986df0d3a3d7c4e1855d270d334e4de8c3d1af5259e0bf93fd12ce335466987c10d2a213a3e2c1bb1c7a01640d287070e06099c14a93fd26221f147af8837282d35760a38eda987b16ac9c34c1b9e463e2c7228efd1f1e07acab7486b9e363d3c7ab8f5b10d63d12606c1a7036638e25e2cf1b1dea06a471e43718dee1c0c38283710c763cea4d9c6472ab50dc679c8f270dee2c3c0dd87050e0612f416a8f4b164a0b2c10c84c308fe26cc3ad8b131642515c14f8370964b0b5416181f7098612f423f8f5b1cb23f545c483a117892c866e08c690c2e38121b8c7052af20dc459082032abd2c8662d8c1b26ba3032589cd5f188126ce00c84c3097a11fc38487070e0a191c2cf85ab267e150c4d989c3134e24bc30b8fd4961f130c25e847f05aa0b0c16585c30c761904323821903ee2c4c5878f2b1e7a3cdc1cc841708ce3572589c4c3097a11fcabc8f4f1eb60e6420b8d5c961f2c3c5898b8904062c74590837116492e2678781eb1f912c4e0d3822100023c5c233839918792c3e58781a71e1e3c5c233820317112c3e5878b0b06e22c4a793cf390dee0b5416182cb1e063c9c7d2857b1e62170c31d864104323e7c0fb8f9b1e92080c0f581a7160d3cc678187090e061c140d281bb1c923d2401a80591e963e6c2a981eb264a1ed4318819f24ea07fc7cf863b1e613d2e37b86411e770cf43ad4f398dee12f42618b851cda0a0c2404e9380964e62736c7070e0a16043674e618ac21a1a723c2030a39390e38387030aba1a1a5c2c7070e0a3d2a530c10702b1296e18b917a8a3b06d40f4851c94af0064053948694a30414ac14a45a93a2912525c015271129166978a3f891e34e251cc49d17e1286e07f927c94273b5c9428800939b1fcca72433fa6260d0a0d0c0cf063e4b7200cca130342006419f81a10032284c4e68a1a942706845094a31863e5192509c019093a284a1a1c2df0685289e7ad81b31cb1282e1888a0a935f0a4c97e433f88920cfc4d74a0b85264682500c30f0c7127f619e920093b34e444ec81b5034e47724fcc2e91f3127c60f881e92441218e2a8886293db3bf422d8f12938f00040f58f4e938b0b540fb4109938e27140848fae93d30004a6c94fc93cb06cc0d381b52041277e8b99185035a402a4ecd1c5035648024eac30329fd273619f8e6d135d272e0678fca93833984a76498d8a96010c0da90be924b02cc89c453fa7f252ba29dc2e903de057229ac84b0efe14b616f8efe869b0b6c77f43498f5603be3cf84548057518c4224027885e1432010d57d247900661a680ef131a0b7c00c802b004e008451c89250692273c26e815b0f3e1fd4196892514720c0c3998a4a86931114272834881df14ec29a852d0a7e03bc522874d1d2526ee94994e492f70bbc4bd499d84720c7480b4997a8061c024c1d193230206b480a47cb8f96056a4bdc2390526097a223c2e11dfd0ff616f9330869f0a8c130434d820e282a1a5c31d1e7106860d08177088e0cfc3a583fd13390686223873f088e260c223897b060606842d9834b069e03bc16f834d13fa295c27c832d0fe62254a52869b0d262504518434d8e96111a1a4c34d069252e24c1c0ef0e962982223c9830e8e068429a852d06960d242dd85bd088e265a4dbc9b70846105c86149b7a3de10648634997810e0f324c1c33f07fa29420d0c34b069225ec0d083ce92f70cfc4dd83fd0e9627024a0c4ff08fd248627f8480919b48648c481f121092316189933c867f0cfc1c7834b069223144bd8399119a24844a0952492f72334462833f071e0d2c1a48921245e250629a852d1281231619f838f004200641c983a5119a2314044494183761bdc2e0492581de2912490c34b0692248492983b124a124861cf839924ad2336072833e91470c748d7486f81be07e23d4c3a1076e0eb4929450f8a0a132a275c393073e411a1aec04306b90cfe24f833f0946282a19fc34906965504275850f07260e84721833e8a270eac827450f89d60d241a595410a1e391c19f450f89d60d241a59541170a0cfe1a6834f0a1d0b3e27883070f5103be077833f06960d2428995910a2e0b3a289c34b0692145caaa450f8a26143c265433f81de0d2c1a4833f10de13ac45188c5074a0ec492981bb245d2316275834b069249441d59261037648da451c0ef09d6) (ReplayFast.packedGroup 6 0x3d4c77a854d1e3606ac2b8870516ae35fc2ca81c110ae18c499481e710163d220f3c70700ce0dec44284630d5640447b141439ea63bd42a68f1b035615c430686db0de61bb42ca8f5f1ec6216442b92ef0c62050c9c98ebd1db6079c02487c305464daa0f3c85d2736215c318885925de3d4c77a854d1e3606ac37c87031c7a070401a839716b2015c41f819103960bac10a40d38a9a15247894033a9f616542b68f3c8017002c019804b2936034a0f0c4df29fd034e00580330096131c25a80df081a0d9a019c00b005e0dc4069803303ce07840008f07045638d20f0c1e11f523eec7288f970aa606cc1ce87ee83cf00cc01787090e06158c9c086030c6e079c1148fa91ca23a047cb8fbf0366201a114c1e703c30e8c0da8228806700bc38487030066158c9c086030c6e07840f3c0011e0e38d47818e671e1e06e440341e183d23a04714888b1cf100ce0f3837d00663c2c7dd888b1f3500ce00c837d0682013c0f58f071e060ed40dc8547163e15bc02d8b9710ae1e4401984191d6e3a5404781c11de223ac488928d1da9034e005837101a607841be83551e0e07ac7dd437d9c6a07ac72a435586e2002c06981e103ce0ed41aa8f0b0a9a00d41be8f3286ab079c1da81b90a8e07ac0e08ef116aa54c432494251d29079e4e38fac83c30dbc0f38355000239340da803503c220fa1aac1e7005e034c1158e35036a0d54a12864903822c5a1aac1e7005e08ac71a81b51c5a0b5416581c1042e220c71c422b876a06e4114c1c11615079e0f380d30e121c147838fbb1ca2154c0d98035264a1ee443087d9045607fc9e983e527da54dc7df41e781a600bc26384b5081a0d040f38fa91f763a041f68bd51f8e19220f3c0d303ce0d041d8822886830d043158f0a868307ac0f48e8484533f1cabf41e786de00047268e7d036a19e40f0c7b50c623cac02c955081a700bc38487030ac64e0430186370382034c0f080011cfa3ec47238f2a83c30b54165821903ce06bc0f041e79c723bc479b89051cd507862b881e103ce38d47878e67076a080c018931e83cf15340f483951c5107865858b07076a080c72c40d39e0e39447408fbf1e5e27940f49340805f0b5416181f527022712005c37100163c1c7d48f87005e077c0698e51075206cc7ae80591e5d034e16a82c301be07d2017c37100163e1c7d483a506e2002c01780419e0e069c797402f86e2002c7c383411e0e15640218fa900821c243838703005e3efc06981e10c120f9442087ff1006202441287770322091c1148fc108b6079a114c6f30d11079e00c82471e0e05f438487070e061c144d6868f1ad235ac2a18fc10cce15a4426860f086d07861b88f070ab2010c37c87030e0a15842f78fc12676116c4048853169e355c6b48d6b0eee07840f3883b0322221c12494b50116359c184829d199d034e384870323663f0422d8d64805f3ea478383c51d021c24381863723663f04017845b03822d3a005c0410e121c0c00580011f06010c0da80d31f6215ac114953d131a0f94304856125863ed2114c001036a3e0c02181df107e1ee43ec8f2b040608aa069cf8300021c0c382863701a639341d7822903be181c9d083e503fe21043ff8631072e3caa114c3af0c6e000402187090e0608a441f83e50f76180497885610ffa3ed2069c02f05aa131c16184b50e06034a005c04105aa131c16184b50e060d541c8800b0c6e00bc069c409164500be069956080170e9c0058f0f036a037c1cd400b805e002c203c1af1de1002e2b583a70a96101c78989ed0dc6002c4368ef0880f1c1c38186f31cc100be2b583a70e121c0c0da83c5131a50fc1f2885925de00bc0ef86090ac2037c02192c31d190e6e78783c51d110e461b8804106aa0e9c16a82cb0e0a07041c88ef1036a2d545ad86372aca3cda1c8c3a70a960b5416581af16aa18dc10c8b1d04063c3c72c804306f90d5677e854d06aa07a473a8f23072239141cac3b5006a0df21c8cf231dfa1534a9e953101a63a8a1aacefd0a9a0d5472283b5006a0df4791435585aa0b0c1aa81f507223e3c79180d32aa63a8a1c8c6372ab23c8c77e854d05aa0b2c0ff8217284a3dfc1cd953286ab54f416a82cb179218dc7c78f230432080c5c1404186e20b5426382c3096a07dc20380411f063bf47c38f8b0aa607ac0da8355177e2c2c1f68e752ada07021aad53d1f0d010625a84c7080e0dc44d885510082159c1ca839106aa00047da89c7008606d441f92ef0dc61e6a1aac391074e26cc1aa8f128723006416a82c303ee1c243838f071f5207ac1f48bbf17aa243c1c886492a9a150a1cac019096a131c20382d5058607dc38487070ad2150c1ca8f071f5207ac1f4890e872b15c4a9e8f2b07d2268a020c371136212d4263840705aa0b0c0fb86f3072a01042b8953d1e560fa45df81eb1de10e5616a82c303ee0dc47838fa903d60fa41d28bbe8083154425a84c7080e0b5416181f700820e541d383af0002271c7268043036a20fc3da87b90c62218453483ef1cfa034c5138ea894d3271c9f6954f144f211c79540418aa226cc00083e9177e07bc73380410372037c71a40418e0642fc02094811d6d26ce2a8804303d6536a4d8c7031f5a3c2c7dd80430ab206d41d389b10de64ef49da885925de0644123860a93633eec7e693bd1e16010c961462b83de)) (q (ReplayFast.packedGroup 6 0x54f407081f523660d560698b1686a712f438284c30dca0d067e1957284571c145ad82cb05a20a1c59c84bd0986120caa18b50842b002c16880330b1a06fcabb82c30e06097410a8229aaba3dda10ac03301ca54f202bc58d037e55dc16182d10f86096c7498215039a015c59942158f8612d474982d10586096c16a84c70e0e1c0c347856103ee4e6402380d3081e2c245888b0d16160d4c0858ec6831f1c0c305414387623db202bcf6708b63dda019c03300ae1c0c383800b0452082410a81bd0286157c7a0826f0e063ddc115955c828706f416a82c305961ec40a18537233e16fc320875303ee3d040c7826f82fa0d0471a418fa8f256020a1c0190e0e1c240de87b10dd61c0c9c385430b36050c017818f1e8200bc16a82cb0432166c0de896704de3e4c41680d3162e0d060d98ef884df166c16a82cb04321c146208f691abe2c920a1c2d505961ec410c87052a82050a10ac70300161c1410a826f0b561d6c0bb875884df1c0c3838229041208542af855b0b8618ec32387c51e8108ae7b383ad1c81085600c87090e0e0852114c2c305a209743788e42842b08549c38543045206f42e142298b02167c5878f68842b14dca7542098de24c420e6cef91eee092c761418f8ab6036a069c3411dea39bc0f88f5680af00cc00580d305860b2c381870505a2015c14486930dd6121c7368135031e145c0e6863b20be55842af94a10166555410489bf1b0235fc7a38d6a84132b1c54b93a7157d07360c7851701a6002c02b82d105960a243758e6d025e04d4243858100d60b5416180df03ea1c2426384b50e061c1410c80d9039a14bc06d840d0f2a555445b89c3125e284c4d341cd80320b542638095058607d400587090e0e1c0c168802d0a86012c2ae855b2942555420a819d06822e4c5e693491795063e00c80d30016015c16882cb05121bac7368135090e160406f870905aa131c38384b50e061c143ac863b0c82191c10c840d01b21e54aaa818f0a8615742d58415071605f40cec86b1e91063e4de84a51369015e25e84c300ae063c0ce9369237e11fc0b9813c833b063c38487070e061c140e6801900d602240bb81750eb604e42cf85ab28fd063e00c806b0e121c1c0ce81cd0112168c2d78175031e150a0e6c1752715067602b806b0e121c1c25e87030e0a130c0ce8015002e4e2c09f847f270e169c0b9875e833b006403580890b4616d42d7875f0a8605cc0c7c0290271034e00582cb05a2034c143805681a70364069417d834e3c7a069c4bd0986120c00580d282872c4c7b940db8c82180a069c2cb05a20a1c76f82d50596085c7bd8e9f1e823c7c23582011229015e3758b8480673dbc005c371001600cca0e8f531e5e050c37986ed1f823f14326857b00ae18fcaad40579e0e155c797805900ee07040d9817d05aa0b2c10c8fbf040649d458e88e30f820eb4977884f1f0e4a942e48e8127023eea019c033076e015c1b8803300ee07040f3800b0e061c145ac80db16b502c602c8fd68067015c00583710066552c07282d5059608640f382c31c72070472c8203165219140fb837d160d00ce02b800b006602c436d86f301a6063ca9a81e7073e3c0c2c8885925de0732058c143001500ce02b800b06e2050c0f386db0de61bb4069803310ae18c40588f3d0fb6037475940b1898612f423f81e7033a02c20f3c1b5080d067636d803310b2215c977819d1e06073633c80e11cf10676994846726ae3bc407086791cd502c60e080b11c92119c5a8418f873e392206dc42b067a145c5a99515167d02c60da81b91c69015e00583711e363bd40be80b10e0a15c40d580571c7a07040a186db0de61bb47af8f630c9a0edc4768b5b0b2a216442b884f0c62036c1cb86111eb5015e02b86db02870cf428b936881b74ca4384954b0c7e3d240ce93570b0a55e202bc0b11dea06ac2b880db0b2a216497780571eae1914aad40578356015a06dc1ab0ae20eac7a280db1eae551c42c92ef00af063c0708e6e8017002c11480570163153477a405786aa002c0f3822929ae0e4478d82670df2015c226885910ae4bbc3189329072e0c1419e80b11e2e00d40c8883f04624f743f2814704ed02c638286ed04561b4c23193571e0600d497640578452002c1b881e706aa535c1c88f1b01621c1402b885929f61a740e640578412050c114800b1e3615c40bf92ef00ae213a104c37103ce08a41aa94d701620704476414380160dc40a181e704520d54a6b83911e3609ac13785710df21c0c382864d0d2e1a8c2ca8d7f1b022d6c42b86f3054a18c47e88d11072e082417093370655015e00583710286079c114835529ae0e4478d80b10e0a015c0e6c1c116b5015e2b886f90d3a165442b885d0c624e6c1cb8611039a3ec47878035032220fc02b82e304290e461b8800b02863d6c1aa822903ce002c1c8800b1e350e4602c8ef50ad64ff43188857287d0d56058800b1c7908ae3768fc2816308a40f383710016050c06c8f1b1dea3d6c74d854d0356083c02f80b08453002c1b88f5283cf0dc40058f5300160ec47a741439ea63d3c1d88f531dea3c6c0d58f4f0e0e050c0f382291e9208acaa48463202255e2115cf531e9e050c0f387070e0a099c95686e11ec508a677a8f1b035615c43838705284a161c74d805f287e215c37086311ec622f49fe41e78286) (q (ReplayFast.packedGroup 6 0x6142a0821b097e188c9564209837a021c48641c3839a034c0e184a71245070e0e1826f041205d425384a31475082616e8117037a007c06c80df037e06140148187027604e425f820905121a4c365879b10c2190c253884f14b1218625388ce841314dc297838f0b760c7410488ad044619048bc420985f60b7410482230c87251c27e859a841308242538a5884130bec104462b8c76394a0e1c1bd01b2037c31581c304df129c4c941c3894e0a340c289710386088c1378943023a085c18f88ce8c5706f406c80df030a061c3498643097e0a1c31586cb0636129c52c88cf1286213e39489f48c8714dc2a086d10772129c4678971023a09be8a4913503d241ba104d28b25e9079e71b8342839b06f40df80d3030a16d40f381cd01b2085c10d83212795079e0df85b90dd616d400f802903ce082409c81751372128c51a4209837e1bac2da81bd01b2079c3dd8185030e12fc1448697063a294c49f88cb142627ba0f3c28d038625ba0e6c93f123e088c4c741c3a412452413891c4833b005c014810e81a70cdc05c81e701a605dc0148017021a14bc2a087030d120cf40e6817d92b612944ab40d3867a079c05c875301a601040df88f881a714f429787030c06001400b8541030e082437585b9051205f40698f41033a239447381cd1ef64dac0e1419d81be09ba0bec8db1e8205f477c40db8a6e14bc2e085bd0e0614f477a8bc527e60f0430f863b01b606720f3c0b90586190c1618703067a2a22020c0411ea63bd40d58f1a8083079c0204643802e00a40c382a10c85213629785410d19187e00b801f0892022205cc61f0676061400f818701720b5a30fc185030e0cec16b833d115606f40bb861f11ee129447d48418ff629544ae866f14391fee3fd894f0cd6256a3e2c9830f8a474c0d49034905b033c10b480ba37a47d40d39228901347040d791809007467490181e921211ffe81481a923891fee3368673142d1f6626f906d1cb91f2e2ff82f7294d1f160d981a7204d1eee00f8029030e04ec850813e8f73061c8d347a598724c8a3cdc3010606235a3c8c2fd0d3d1a5e0c3831b026a1afc14844d78d2e135a37cc6f9020e1be43bbc105129d1be60bb81750df21d1c4a7897f02ea1ddc46984370e76235a3bbca1d0602105237cc7470e76136437c894b089a257a37cc2e526864e9c3cf899911a61fd4a7246d39d4a281234fc2e527451a5e449877f29951a3e39d81788c3f005c00f8029029a1914086861f02721a3c34b88af023a3b7234bc029003e053430f81391e3a3bdc76e8ebf04e2092c7bc86e51ee91a3e014861f002e191408694f51291187e164814d003e00a40c3861e8c8b005c01481870c87043c12d462b8a6e15040c38287051a0c74367462589e213f427d8dcc8c3f0a1c9f482888c13188c39746018b06507a147c14f02a200b414794cc8b97172c06a88c48b97074417781f48b7f13ac82145a79f2227f489b91848b472fec24e8bee8b3738fc0b3459585fe088ca0545918f3e3e722b8c1d92a1915ae11193328ac71574968454b88a604b424145478d8e1b0410a454382ea135667b849d19d912f618184b58d361e941a1447f85c25252226c2df0f960d0a21bc303082b0b6c207c4df2745102616f8fb31f31028e01b83a900b253ca047c1ef01450066047804d0031101e0e8864325710e1e038838687f7172c2c38214878b013c0e7836d0aca1c7200cc01925190ed600c8e64875f006481e43a380323b3a1cec0191d1d04c600c813087370064312439780323a2a0aac01902a90e5600c8e988723006461f438b803238ca1bec0190d3d0dc600c861e86ab006460b43538032531a1a0c01929a50b2e00c94be84570064a4f422980324d7a10ac0190a8500b600c802c841b0a5c97e41c3aa8a3c7a0a1d2ef0cf1015ea4d86488067012c1b3400b912a3b5a002c0330016001402b83b71c81015e019858d001600140e1957705861c0c168805704ba08a202bc00b006655dc2c680050386015c5ab870316b20b2c16886630dca0a2459c81430ea21d4c5a98b3f09a2063e1708e311dd9050e019858d001600140e1957716a903861708e310f7d015e019800b000a1c0c16182d10db654ecab3805709aa096c9be4057aa763be47a08e411e3e3d9c2a695690ae2016410689b303fe3dcc3fd8f70805f22441998454800b002c019858d037e55dc03b82c30e060b44002811700d61f0c12d808901ca012ca9e8b59269e2cc2002c005001600cc2c681bf2aee00bc16587030e0a0b4414380570ea2038459c8b5916b608ac5a98b3f0d26538c170812791421dfc77f40e181ca002c0a1803280af0b2c16882870b1a06fcabb84bd0e0a130c9b480570a2e54ec241822b17022cf45b786ab07623eda002c02f0ea60c9c00580330b1a06fcabb82c305a205cc072800500d61f0c044825b031e012c0e6953d166100162c681bf2aee12f4165870505a2130c14380572a76120c0028b8114e6049c59e4057897a1c142618340805f00cc2c6800b2aee06fc0708b550096015c2c681bf097a130c10a802f2a3e1202017c2d1009600bc16582870b1a06fcabb87090e0e1c0c38286d90a4e0da4301835307f60d521a9c4c7096a42ba10ac4c3097a120c995953e81c3002c16582d10066015c143858d037e55dc38482d505861c0c10a83530456) (ReplayFast.packedGroup 6 0xb7c50e86d3041e230418182fd144625a4248888b1409122e16f865d09a61aac50e895d091628bc35893a28d571aac24e894e8d574e9c269869f06020bf4460896909261a5c502465d82f629044ab826ba74e281a0ccc31b033105ee353817b0cba09ac355465d8d9e05ec39f865d0d551b3e0ba82df0f360cb43fa879f11be1b3c0ba869305be0cb43f99289081214bc00b80290a82061c08786871182098c97a82bb1e1a21aa367c6cf0d4f1cec3a886a68d9f1b3c36c83030cba1cfc45646d985be0cb43fa879f0cba1b7416f832d0fea1e7c3f988950e7e278446f84f929491b3e0bd86ab8d561ac6180830305fa234c52e888b12e51aae2048a1c8c8b1fd43cf86448d4f294c18186a18812283a32eca4d1e8e283a322cf9d143912d652a895b274e285a0bdc17b02ea1cfc16f8a291d4a232a135c7fb039a3aba0f1c29525f905ee0bd86f90a6e007c0148541030e078c36c82970c8a0aec14381750275078e0bd86f903c60a8c014801f096a04fc13582f30cba25cc5178a5d11fa1aac090913d228e069c8a9465d8df205d43cd865d146625d446b812109ee4f940838a2284d705ec37c81e3054612d416f826b02ea1e6c353892711fe1a8446b46a7865a1fcc44a86b11d4a22c2350c2271381197616f818709be083c743844c84d705ec37c84b505be25ac519929502ea231a0f1c029003e05ec37c84b5027e0b7c32282f303c628bc4b58a3309be0bf410791b90899078e16f865d14ba25d449386fb09be0bf40909159226a450413581e30652089c07088fe83c71fcc3fa808b0f3e078ca81465d86060b7c19687f3112a1ac43a8896e896b0a5c32e417b85be05ec45588af060612d44528a55145a13d4204843706864a8410787f30a9e225439394a50b921a9c3508e3a8cbb1eec14644b5915e0c0c32e84b5145d197645783030a8214dc36782df030e137c25e820f089a198c33680ff12a6098c15d81750cb922be52e88ad94b20b7c45787f529ca22b2457c88928e2288a455c8ab146625d429687f32512388c456c17511ad22ae18183430fe62254455869b12d651cc4f348ab945a1ac44b8484f8fe64a2444a88ce909b0b84a724777835638e238bc1a7036a47da369c4d105c226ec41c45df8de21bcc0df44d789ae0ad495e426989e24c6a0e1c4d11dd9038613481c301a603844278993109a0a544b88a17098b0bf4204420f9fa60cb2070c2690cc6070c069852f0a821b6c1078689052a038426289990f7e258c4439289263613ec4be44c585be0c0419687f30fea4a2444486630f7e25cc98d84fb13f5038607088ad1165038616f80e102ea1312070c8d301c222c2262c8af1dfe1fd444487bf094a2902137c14d04dd083e36d8269038614bc2a0820f052a1a32107c4c5041e177c45b82df08121b4c46044c581a6177c0e182690db605e427f820f0e0614dc00f80290a821c5c39a879b11560a5409c86d109061314954832505be0cb43f987f5251222543cf88df119e1dda46fcf9d1445233e7d091b5295d22f648488a91266249a455c2690db62132107c0d3041d177e0698175115609a40ba85df029a1c0c0c28187115e0c6c98248af894a25b22efc52d0fea1e7c7ce84a5140d09a613485df115e05d4441891b127a088c19887f50f3e3e74503488b8636061c09a89368bbf129413488af109e070c0bd81871246229416e8175110628ec4a184d30446072c17f83290fe61fd43cf888924fa057422a80ff0206040404c895b052a098c4b882f514aa1bec5b18eed0116177c2ed81f10ca2222a45bc30105fa22c2134c0d304d222bc454817905ba22dc3fa832d0f361cfc46548b78f3e1dde7ce88c084d322bc42781c301a61ddc491817904d229543a58a4c84d3137c37d82dd0602007c01493a329ca4a84a7f895b0fe607bc0f881e5052a45c4045813912e209a48994777915e070c3bb8295002e00a40c3810f04c60b64435d4e50fe61fd4944879f1f3a25a498d84fb13c11dde0698179115e213c43581cd094e12843bb89ad010e53943fa879f0fe64a24180876902ae025c0ad84ab09b2272422188df02d122be42780d31326083e250897e840b083c10291ca915b05d4455c4a51311222e0cb9170909f070c06982a30df2213c4364883830a0c7c416486d931212744bf484f909e070c15186f901a605e2435c2db05ba241a427c1c305461be414e884f1212241c48d82fd09a61a7a427c84f03861cc415186f9053a1d1416e886b279a255c4b68a47273a24f4a6582310dfa072c99b486b85ba4f34614832d0fea1e7c22a8958909f070c151814d0df2034c17c826f0ebe053406981c305460be413786f910d606140c385b50382021c072800505ae0bec18f884e90d7255c5208437148d213e16e832d0fea1e7c427845512b9213e29e853716c6175c319884e90c311544a6484f8b6a19223bbc9230942245a321c4d10ecd0a264918497123109be382832325510826878906503e244320e6c1070eed070e0de80d3038607340438978839b09bc0e681c3041206f40df81a50a6e14bc0c2808701be039406c85bb137a0a24111892f04361ee410b862312ca0c7c4e18933116d0a268e291ff210645e4864808d0c6a048c902426f839a070c10481bd037e14dc297808701be03642dd826f125e088c8e291792192083c31a920484df)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x101c189831f027222a43b6826f044e0f04242884e853f00bc4ec81a50a6e14bc2a086eb0b7a18ec13987bb233e0c64368427384de009601280e103be034a137c02f034a1db44ec85370a5e17041e083c7071e16f431d86470c82461490191ff240a47ec8fe8417117903860be80e0817300bc0d2853701a60bc405c94a716be0102135c02f2326474c0d5922c81730cd405c4221836a44020e7c02f21e243e40d5910a833b041c4bf417d805e089c01240e1805e24ac1108024815f05140a48ffc805f067401780e1030a061c057817d05e2529c2eb800304d60cdc19e82d9037e19043ac417d833a05e40578017005209cc3b1875d039e05f41378255021909ce0a6819d005e03840c2818704e60c5416c41cf833a05e405788d3005e038429785410eba09bc1798689039a2104888417d805e03840df81bd0c8221ba057c02f030a03840e7929f015e07d417b8491002e00a408688d30bbe07340be9111133219cc4bf41cf805e037c0de86f7038102be0178793054a02ba0cec185005e03840ce82f703ea529c3a382730a6e14bc06f81c10b760e3c3898185005e03840fa94a711a6077c00b8029030e043c0e78263039a43c4888910508b6214a0cec1770a5e15040ce86f90d12234c0bd899912961e6c00b8029021a0414888419d830e00bc07082f3033a098c33181852502235c14f929f012e175c0bd87111331235e017818501c202bc94f48d3805e03840ef8024914f1adc729484f9326125c4c3479b932619b44a546b1909e1e6c44186b0909f267c187830d1166220c495402f805e05d447988f6805f00bc42788e901a609cc47c484f914e0b7c46988ff11ae0094111884f11c1235e45388d311fe0b7c180832f0fe64a2444a88cf11c2284c47848d3805e1ccc47c402f805e23a40bd8178805f23f40c2802f01a521961978c390fe91e4e0c2879301a5087e10f886523ea06a482e4865836e06ac811478d8f1a2192465c2f5055d231e16f86b1065d0be617c92a8918b1d7494382ac90d714f429b862c8fff225494484fd02ce5264380476d93be21ac3ff405d80ba02343b640fd847e03f245ec3e926b23f3a05fc0bf0f6912b626d83d7095904fe00a8011027d22ee31f875e915f053c1159354915713bc8d8402180420002430c3192679207ea72881985be1fcc3fa92890f3e49ec0adc14502b5205e4f890868fcb17fc0fc47d989b22982275c3a109d50b1616294048f9718d49f5454b8a0e152a304c3210c111eb618889ae8cc301349b544b5852e267218bc5592a450ba61638316832f0ba49b0417f82fe065a207c69d1e010fce18387ac872b005c97d4391852e0e4218bc2d507290ace282930b0ae2151a158c2410cc109ce17b881e82bb02b476c4025915e06140c388bb004a0bc4a5385d70006057419b82d882bb061417881f5012e529c2eb840f02ba3b2c4a2415d85e2529c2eb818503ea025c765815c84d706140c38705062e0b5a0aec18505e207d404b80ad13b6137425a815d02b20ac415980ff04d60a7c14988fd04e61f9440b83f284e725cc0ca8273023a05cc469440f881e2574172818505e207d404b80ad13b613740ae84b58f4620641f9c18505e207d405689db012e529c2eb83f302ee29021f9c3f313f5103e0c2802f85e207d404b94a70bae3b2a012c8af030a0094a53928105ee05f4a5382f7133206149408491274e25fa012c8bb115e06142eb87d9081e0aec17d81f5012e009401787cb115500960c281f5012e175c2fa85f7114a0092207c5d7000606140c382d9096a00ba16cc70327b500be15c82d905e6124401782ff081e293a017c17b128a24f40178e5c896b175c0c285f50bee05ec01284b5128a24f47658e5d012e22440fa833305e622f225ac5f5030a0b7c17f8861096a229419680970fea4a7c3cf88bd88aa1242430c2ff0bae4a82012c18502f6005c00f8029004a276c4e78ecb1cba025c4488333253e21823ecc5d7115e1f6404b88bd1d96266245ec5f5131d1f662eb88af030a07d417b82f313321f644a548bb917622bc0c288bd05e2230645b88c4917b220c45988c1117a2662460c8b3030a061c38182f7294e175c00182d706320c844b1899f02f224cc3a38992917b30e444c87ab119e267c3dd898e917722bc16f88bb0602213ca7287f30fea4a243cf8c39117a12d493d814524f922f60c281870e060bdc3e594a703ea175c04b8003114a0b5c19089dc9177220c0c28187117a1c0c17b87cb294e07d445d85d7012e1374001950129fd22f616f888311a630e43fa832d0f361eec46548b781aa07d23d2c2df0f4922c618192a0915f034c48580e111b6089448f8903110622a2427c84f29c908660c282189153034c48587bb0f36249c4548185115e248c45e83190433086410b860d124922be456891909fa061c16f92950b36242408b86bf0ccd22b616f8ea4857314f4297818503ea0ae4a5348ab93a6229626e94fe911714dc297939e90d7277c0d381b32031207e2fa94a68ff713bc40f47bb830a524a36cd43302b91b4e16f95208d9f096415446b186060bfc4a346aba9521c92333c31905211976268847e8a4b0b7c26e815a896b05ec520449182fa252a245c6710cce1492135c18705e6096a0bec17b091605f4245817b092209ac520449190820b7c26984b509224c3c15a93a28923) (ReplayFast.packedGroup 6 0xd14418479b868a20ba3b8c3450ee11dee27d877a8f2704140838ca08ef70c1c08e8721820e4f92212c6150e4215e4212471185fe1a7a37ccbf50fae367236bc4a51b851b4622a8caa8d770bf455646b184721bfa353c6172361196e18182dd1dae088c93f4645885e185ca6a45c18dfe0dc2093c2e1024e51a22c8c3191e49150626f879d110e14ec72e43718f56226438092f50d26045c5054345868a16441b843af8b1215021a2c5c1068a0ebc51245c18e720ebc50843fb8f3a210c44383ff1e0a14321a2c371068a16421a3c6bf14150d161b8849d14221d4c1b885c106e20d1c1a294c507f5150696d930d00e20ee2203c6bb0d6600a21d7c49d06e30dc432d8a49141215041b883af13160b7c32d8a490dfa0d1c1a284d9080d0ebe1b88a0906e213641d7879d094228f436e874914850ebe1b8865b14920ebc32246a1860253fa34bc4510f991a3e118930e8d1317ec38e465b86e2196c344468b8d961822344c371147a1ce41b88a368cb71284504464582e623221d7c347068a1bf41d7461f88d649522efc507017205c22e6c1d503a6517a2e0c49d1301164624e84a51431151e07187130c91150627c89ea885310a43bd8168818f032c06380248a7b52bc20e8fa08a6f3d642dd452f809e4a3a290c4dd0d3d124643b8676880f1fb43ce8f98875f13f43f6438b85be50cc498437d875e4cba1b8c38b06fa0dc40ba88d90606101a1c5c37102ea1cd446a838b0e762342203c40911850fee3fa8342875f16443fa439b847227421c5cf4711850df60bb837102ea22d21b8c39b07160df439a837087370df439a830107161024512438b86fa1d2c3a7838b13210e463bf834287170df43a5830f081228421bec37d071605dc4cd438b86fa0e4452f830f07150e461be874313360c041c5c409143d0df61c5837d07161bec1a3834509be0bb43f687eb0f3a1fcc44387ab1f123e64498870d2636198c1c894e513010e4607f814525ea25844bd897687171bec1a383450e76137c1768391071613ec4f18f4713ed0e4639d8743132a3d1c4c0438b8fda27321bec4fb09fa27fa1b8c17713410d562528d2886a737ac70a93a7196d0d069b790a724890cde16d810502af3ecc0ab43358bd200a217cc4e30e390b6684e881685974f446598de70ce63842160c06d03760f043f442b980ce0e4c9e193bb05810ace37a86d6854b0c6414c94b6853f185c30d428988d6119c8aa427383ae0252137d03923fa06b48ec426b819e086a12ac175159108ae8aa846722b108661258faa81db193436f80ec842b15842e68028802f005c4574209802e0aca00cc0170031073e00b83fa839b005c2a3419d802e295a0c3c017075d061600b865a8263005c098417d802e0e6a0bdc0170721043600b838a81c3005c1be40db802e0dc2069c01706a9030600b89128173005c1a94063802e0d02020c017059500be00b822a805b005c4244029802e0852012c0170059007e03193d8802f00bc0d28025002e1bdc069853716be061405c82af2502036c0c3801f02f21f3c445863b05ea231406c80d502d61d742848eeb029a0c6c1298289015e082200fc017004a00bc0d2888b0e9602e437b8040802f005c00f874b004a02e4014804182f626644c98f4712fd007e0178041004a02e400b80c101a6007c7d180df024a4aa417d86a1131d0306012802f034a02e401482af05ea05ec4c74029830e009414b86f8802f007c017801701a63e8c0208187004a02e401480c101be04940bc831b2552038414b810d039a073a070c025017200bc0d288cb0ec5030601280b90182038406986f304d61d140c38297005e06947d1861f002e00a406c8491021a05e40e7869704960032070c025005e069405c82af01a63e8c06f80e10a7a14bc2a08537123a129449140e1830a4a7a060c02f01a63e8c01280b901c203640bc802f01a63e8c00f8025034a010405c82af01be187c00b8089071e061c13381850f9e3f2c06082f5001a09ac3ae88c50e3e1cac31b827303e24224345908a81c31d140c38025052e077c01780d31f46010405c801f01be0494070831b05f1038601280b902f1034e0c38025017205f407080d306321eec441899f043222ca0c3c02f034a009405c82ad04de1d440c3817d10d9061e01280b9005e0694156826f0e721ac437b82a70a7a14dc0c28fa30c3e03640c382bb04aa085c9bd8025017200bc0d282ad0dee073c2eb819d004a02e401781a5055a09bc3a28739118e4a843224187805e00940d280b9055a005c37982a70052061c290426f805e069400b802501720ab437982a70052061c13782bb0a4109ce017880b231e06ac8e7426f81a600bc01281a501720ab4139829f04dd09ce01781a5004a02e415686f704e6010437682a7029a394c95482f502ea1d7a139c86b110609cc9e5429f8d4e05e2139c025005e069405c868f055909be01280b912c600bc0d282ad0dee007c014813911660474899913f03564542069c025017209ba012c02f13b2009431d80d3053e09be0be898e81a700bc4ec80250c7609bc069874905e20ae2012c273004a0a7e01789d904de1bc414f81a5002e007c3b69185238a482404483c70782481c1c791fb23fa0b04033956284e700bc10d80d90ed909be14f802f13b2069429b852f003e00a42de85c104e6190431d87b9233e)) (q (ReplayFast.packedGroup 6 0x27c04d85d90bba1dc215bc2a3056d109617f842491c7074c0ea83e2853f0a7ca1e48d58616235245acc070fae36ba44fcbbd0fae347a40ed4390ef213bc28688450f3e12744b68d148ef3127469b44b3847602a40874427820e1b4a1fec2fd0ed10a7e471829f07fa109c2598c4f189a242c18184ef0a1a12944258c4b0efe532c2238c0b07363062259c2ff0ef236346c588b509de134411282230a1a12945ae8bcf108a212c6c488890efe4f8c77694cb0bae198c2598c908ef313b43bc881d0a1a13445ec865b1b612076421884b112a1dfc76b856b17b51de627684d30a1a210c42288951dae30e46d8442787fa109c24e8c44884f0ff4471829f084e1de44af87391b0d1de6276881d09a20b842528778903b13b417f8bd905ba088ca0993148ef30bfc98a822317aa1ce45eb442787fa238c14f842709da191624e8d82884f134c17f850d10961dfca2680a50bce36a2212c2230bc219721fec29f11c6118c21383fd0c8a259426784ed004e2114444879f1086207444a83d70ed649f47ce8b91171e240408094d5113e531421293e30c1e194c3bc89608c8b19142ca8989893a2f72322c2ff05be133c2768645262a088c51c43fd884e133c1fe8989099e13b4013884b0efe211461c834319010ff61fe82ff099e0b7c4c588a5279e4a824c5cdd909de54424c0c2f3108125965c387d718b1239e5f187d71ba9109e21388e71253127462848e7917a0b7c99887f50f3e3e7439c8db6884f133c276802710862074213884b0efe21143cf83fd12c9238e494829f1302238c62184ed09a61434425877f11cd238e17f84d31316134c276850d1086211444a879f1dae238c93e4981899e24a414f898111ca262a4c6c49d192d262e4c584ef081236f24c5c2df2a21262662d898789de0cfc2864981899e24a414f84ed004e2114425879f0efe26041fec4cf09da009c425877f07f926061a18f9d18cd24a649487331301260e2528c5693031cc44bfc4a51b9d25f642582df1c5d24a649487310e6625e62528da692cb14b47ce8c1c92530a7c39884ed099e009c39988450f3e12947ce8dec853f0a7c327c49d1a410a7ea0d8965053e13b4a1c8463185624a461a83d70df630c439c8c37004e12744218845112a20743f6879f111210947c487bf1cba0404327854f0bb21ee63bc87b8853f506c4b2829f12ef127468a429f8db650e4231849d12ea0a7c24cc6fb07ae13b40138843108a1e7c4448e5d0f7e3e2449887ed0bba193c0808498853f0a7c6aa49758e7223fa4b9cd2912e334ac7a38d2092df347468d8f471a2925b65dd876b1f322ec2052c3230152029406a85de884f141c7758fcb0c1a109a4b4c50b0ec525964b2896912d71d142528d1a92d334644b2c96512d21d14618496992ca1d1469389650e6213b42678027108622544b4496592ca1294619496592ca12946948d53099e0a7a4b4cd271dae353a4b2c73312c9259e0838c8492cb12946a54963820e34c214fc30d053d15ae16e856a8bcf179c0fc49618bba1ee2213c0b3084d22d626888b492bf12946c4495d85fa0bfc613495b9f0a1a0c014495987c2539a4abc6ed0909254e3769406929f1bb42414841911221024a6c93f0001252e025836c9083522c420427d8d8a1b3413e4949924e16f2213c4ed084d251e11481f4927f542449f45618ac2098a4a2c4a5093a36524a1d0ad219a06ac860493fa39606ac90f493da636309238cc7190bd6517a484c06f25c509f613e89088a1f1c14287492f893a33ba495c4a5093a2da2493c37f0b021212492c4af2761248e1e883cd0abe4ce248fc45104f5247629592b69237074c04a42b188a20ac203ac38100e903f609780fc85631b141584919845207da48bcae510722b9a261c48508a24d8a122c2d7098609142414915896212bcabd491380964f22488cf850b41031629380c4822b04543d5490f893a3592486d45d03f1197e7f181af1fb9130e261865f05ad242e26884cf1899242675d8028920f0edc1d59044920b12946a948fd85da23f246ac0bd11a9240e69886dd1a9923fe24e8d3091fb045444c48fb8d02097247cc3cb00960f421cbc5050bd617ec1cb81cd261523de2588d6e8c3b075430e48f385e63892478c5a9079523b62c4858107a123ae2528dae91d30c0c17e8ab491cf0d0c62748e586060bfc62d48e3820e3662470c4e5030d237e0be82088d17141434548db893a2afa46cc14f21711a2615d81f48cff0bdc33f868891af40ec8ed81ad23fd2356278942291a712746314137826e04bc01245e78bce17c40e688d18c6e394a465c22506610e6e14b839a8bfb08e414845ed8bfa17b401444798d9a1b1423c48c986060c3460a45a18b4216b401448c788a2120a462c02308a6517a461c4a5093a37d245ec4a5093a36e245ac2e129c122ce3118e90915f115465648a9894a2bb2445c49d1bc5220e24e8ddc90ef504487a8dfa90df39ec7ce486d88122f9a435d27f1dad1b6616f86d890a717ec2f58028909f0d84205483189e220c23b8c7710f712126268850d259620ea420c79f250520c62768ad6905f0d8402948178a9e202e33b88730f351fa638393008f9b0c0c1808af08f7720dc3cd46bb86021aea1a2cde31dae36ca02ec34500b9122e1a2848a82ff0d140bf440f868a103a007c345001d1dd61a287748f73) (q (ReplayFast.packedGroup 6 0x1834135463d81da056c31e8979103a10bc3a2815b02e62ebc3eb8d2a903b03b40ad81730c7a25e43a2881c92f3033c18f933c920b021c07347fb908a262a31ec15b01da0c7c0679031026604b47e589b30c7a1fec482842f12f2261c4dac3fd19d1261e1818768920b133c4828987094a340c05089af85fa53fa4c3c2dd099e13bca894905930e129460347fb81da056c18f80cf206204b409989b30c7a05cc26789af094a24143fd946a8c7b00bc31e49b382b626c60b9850b0eb926be2178354935b188410d49a19506178457e4991867a4d6a4c1c303160525fe06480cd004907b60f684be92df0a7448ac08726fd056e0ad943c91cf1ebc3ce481985be2064a72439783a20e5c00185d725010e5e0e8839725010a7e27884cf004e143414f8354916b12742528df282b722d40ad80ed122a239c3a48afc91cf1cf447387491c35239e3a484f1062625bc94493c726360b344738cfe92df133c3ce89310ed632ec2e58c00922b1d4c45ac8b5122a129457d4915916a056c0768915127a1cdc2528e18927b129470b491589e20c4c2678915108621149448895278e1e7c98d92f50e020744498876b022e1a4c5cd8a0b17452456278802712fd22d6076874102b6245445a874d160922d627788b5127a21143cf876b0e9a2a1a49ec027127922d627784cf0efa210c42288950f3e24c445a85cb152a519c55148b5916a172c552491581da1d040ad84f1122a25bc4c888450f3e260a4c8c0271341260e3b5874d181125be076815b0e8224542788983251225bc98d8991004e12946724991908a1e7c3b5874d174d260e278879d10861dac0138979894a2f8a4b7c0ed0e822454278935b05261df426788450f3e24c43b5874d173924562788313099e07443be8843278e21143cf893110864a2498d89150e9a341248ac8b50b9632fa45ac86101aa18f23bec0271179056e3be815b01da1f5c45a8a83116a1cf448a84ef15fd245617892af108a22d40138ada916b0bb43eb873d062613c445a8c0307f64f1c13682cd1746239e14d8ed087f70bb426783fa916b13c439e82f1255e4d4442280271ba51df63a9815b81da056c25288b5099e0bc43be9277122a143245ac7d717fd056e3a084a50e1603b44b788b511ce13bc267842f004e21244218845150a4a243cf82ed02b64bd24b7c77d05e224540138dd726a22b7248ad2af10891eee46c80248937178470d4235820a045c9f241618bb605fa076c49b02c203b411a87bb0e7a36aa3ddc0ed02c225e224dc16101da31240768161046a126c0b98ace893705840768a131b0d0586076823502c21d4c24d4161846a1d4c0b0823501da0a363a088ea82c308d40b9823501da1d4c40f8a1312bd03b60b0842f01da315411a80ed02c21d4c146467186fe2452146c42f130503b60b0842f046a03b4338873d1ba619c40768161085e25bc11a8dd102e610bc56d9589061a13bc3d58f0902ce338c08b828c8ce303b44c8816081db08d44b7816101da1d4c11a40ed885e03b42528dd481db03b4252842f0e82375a076c173094a10bc49e830d09de10bcac488990f561c9439392f5263633944f986930ae6184408b814514163abc64f86710c9a1eec07649a7894a2c024d1c4a5093a2fb23ffc49d094a318a0b0c1610ffe08d40b9898f893a2b8a0b0c1611346133c278850d108a210c94487ff131e4c6c611498f846a1cf43cf83110536263c22a8c12931f08e47688c7a82c31ffc0b084a5131d268e26784f10a1a210c94487ff046a0c2c4008167022e268c98d8ce3051b1afc14d828c9347133c278850d10864a2440088bc8fff08d43a982350ffe05cca16493d894a2b723ffc75313461ffc3a084a518fd1ffe4d184cf09e2143442192890ffe13c4252893c8fff210c187833d0ffd268e26784f10a1a210c94488010ea622f24d0c4a51bad267e19e91fe933b128c56445f18be207e24cdc33d108125ce4b98205840a432c10190c29333020c07348db8946236a2e3c4a30b8d243e251890e932b00bc42981f8932712746f8496f846a1d2411a896f0e9a2646217897e92df08d43a4896e931f133c4c7496f846a1d34267896f094a263e3be850d10864a2457d8dcf100231da4c5c4ed004d25ce91191ef0402438a4b7c173046923a625194a28bcf02942f344ad8df612b240cc4d31031009e26780268b4f0cf42d346e7860223a231ec2f725ad158e373856283c70c640f1459b8afe18f2107c2df041d0b26180859a851f0b24147496b87564b0a472c2f70bea1c7240fc4a515a11a9e17f830306022a4a322c2ff06022a422a1c2fd0a850a7e21784cf094a3754170881e846b0a7c11a88e50c8a25ac16f849d188a127427686a71b3125ae39c890b893a364a24dcc4b09363112480c2df236123964a2829f92020a7c11a890b085e25ac39c88e505be25bcac493a492df1ce4472896d881236ea4b5cc551ba2258616f958905fe4e92480c90b053e08d421787451201242e14f842f1179240662a82ff081236da47ec10527c908d614f89011216258439c896b185634746898d1f1dae23f468a42138bb61dbc109823502fd25ae217864e92c30a7c485896112dd25960bf8211842610741084961885e25ca485c96112d6242a4b0c29f121610bc3a2835492170a7c480cd190bbb10bc69345d98f7e193404dc3ff1cba) (ReplayFast.packedGroup 6 0x161c10d453587a6160c1e644cf837a06fc06f858103fa4a7a008c01101a1122e48682cd0ac110be08281071925009e0158027092610ba236c1d7004910be24e8d8e86e70a5c35843558242047c553420b9506089c5384045852a3df2013c027041600ac022849306aa1dac3cf88450e66186a1aac73317e5082e1058027008a00ac249873906a9082e013802b04150ade067862304350a7e17b829e83870c8c10b40278056011401384930e621ccc0e1429f84723aec2cb41c3894a3802013c373008a00ac2498026816b0bfca654027816a1ce42368323103a37042768027108a212c3cf88890efe122c70184cf03864f8c36882b716d902d6193850b0ec602d42678535053e10bc6e2896118a514d631181a0853f0a7c27686d6853f1434422884b0efe0a7ca2684a51c0d0a7e17f8c3918d902d6193829f016a11b640c8aea853f262c14f8ad6816b18f42ee884b0efe111c42284cf0a6a150c25288cb08da02d22eec81915dd14d640c8a8c8933123c69843e3867a455a1b9c37300560f8c2498bb30bba1daa1f1c17309260dcc022802b0e8220c424c88450f3e1cf43b584a517e902d6421884525121e7c05a43738a6a0dcc01583e3008a00ac24987331a4613b40138845187234fa31ec1d129250dce249817306e5186e4c58dc086e7011401587410e6e0dcc5754543899e307c66f8aad085e23521b9c4f106e502d62a18801016914d629a802b2939165e11c831d052a165a308c1310bf9165e49680410d924bf229ac4930a6a0a4c022802b0e6e1d040b986110b2e13c457546118056211417988411c0517763cf87fb1a45176606a83b88a6b01140158535092605cc72f87391a7514d624985351062165e01386d70e7a348a29ac4cf108a1e7c29a873d094a22ba2a1c931193114d64988c86872b0a544d69365072a04c2022c0450056143e249888a87f708e417983fa84bf0b3415f825e8933009c6e0448b919631a2022c0450056124c27783430ff2206c013849d1b6511b63cf823905e611b414a8a1b04b511b61798b6f16e20a5c420442b820e34da1fdc29711f50116022802b072d0f8e2498d3a872f124c441437399e64c6c94483fb1c050d5670187d717e502d64988a9c808b00ac05a8044849311b43f640b58ea65272022c02b008a397a04dce7101b501160b980450a1605e4249802b01361294704409b80561d3404d84a50169026ea7b809b094a092204dc2f129ee1df442188450f5e4abc4d34045808a1d14249802b008a026c0b986db099e34fc24e84991a45026e285875302f10116022802b0136142c136c74d02f101160158045013653dc136433f85e6266a136c4a50926092667a8aed1c0e4c6c94483fa808b00ac022820b894a124c05ac6f91c0d01164d88044813705cc72f4045805653dc02284a509263822022c045092622a2022c4a501360c3c24986fd18d634f45158e0704da4ac41fd82ed11321eac1b88701295e4bd40b48cad115e15cc3088119023602d41058147028a1e8c3d3808b1d5e224c124848b1e0a01143ba409b899e0c3c249850d0b2e186c42188450d2615cc944879f11124bd449881170232046c13686950136282c4c285d91a7d09b63cf88af1a7a381c1498980813732bc4a8809a82b71fcc2a08f1881db1a2c3b140a58602398a015c0ed02b60294136802b019e3f2c2a184091b250296136802b014a3462136c0ed04da22cc01580a502b6033c7e5833f1a3e337417e84091b310cfe269897705be0c0c277831f019e0cfc286842b236253fc30680972986039c2ef808511d10a362a1832c84db00ac4a2415ba87a0296052802b121502963a9802b051a05cc3a680a501da00ac1b984d30626207c1cb835502b6091c1f1826d1b5a24cc66d426d894a0bac4eb8cd913f209b408e888727063974a8286a90d46153c2ed880a87c72f5c4998b9e82b7134c0ad4397894a4d446d643738e9a0dcc1778239052612946d685c115a10dce40f84d302b60d563ce9289112a3e84a57841d12bd056e252815a814b1d4c052415b92623252052c173005603b43a088eb09de134c28688432512029440f931b094a3362052c4ef0e9a134c28688450f3e210c052884510860a4c9ad837315a50296269893113222a62015c02b0c7a056c076850b019e0f8c7e58173085e133c67185dd05be0bf477f869f0ed21fd464e8be12b120e5c6e8402b8a1e18f40ad84cf01da033c7e580a500561cc44bc82df06aa0bf477f87f910361434276876917c10d565d1898709da212467f402b814a056c076850f06aa14d4252802b1b9d14d60678fcb094a2f8c5d284ed0a6a009a1aac15b12f203b2052c15b02e626d40528355005713b40158026936b056c0b989750c79029631e815b01da143c4da84a502e62ee40e880a513730bdc0fa49b582e625a2287c63d02b603b428583e38a0e18243118733063e05340678a310772530c0ec847707c6139c28749b388961fb231ec15b01da033c7e5863d136625e42a18769093a2faa4d9c63d02b605cc2ee815b0c7a05cc6a780ed02b618f44bc84cf09de1434422879f0ed605cc5db481d819e4cf231ec15b01da033c7e589790c7a207421789b3136a2f924d9c3030ed210245ee49878fae339a40ec63d01da056c0678fcb12f220744c383fd093a33c24c3cba9098a2fc240ec4cf29aa)))) (q (q (ReplayFast.packedGroup 6 0x311a25bc2ff066210243fa86d71b210d3e2048b6482c7060c00581630d020a8c74b834e82c7060c00583f3029a0bdc0b185f51dd207e433a8ebb096e01042cf80df2a5e151a25bc5f503f202a433a88e51c3e12bc259d31d01aa05c20b1c18307e6002c0b1829f099e1d842848315029a0bdc25981f9096e02a475d852d04c601047ac80df038114b698e85d889671c4c25944cf985e317c73b84088967060c00582f7060a12cc6978d910a5a22943fa80970f3e133a259c4091a850a7e6638e770ba5058e0a6831b053e058c3b043f382f20fcc3a4874d0e6e33dc57988431c1d0d3e94f82a3069e12cc49645d3881233aa267d29f0a4a0b3479443f382f21d3439b8af30016060c14987490e9a0fcc17b88311c1e0dc43cf84cf0e26060c0fc809701be1f642d38b64899f0a4c11c825c87e708e426794890d2a24b21c5cd4318de08945b941638bea4a0416385f503f20a5405488f3263a0112005c00b02e61d2400586ab02c6320c6598a9f12661cdc65b41638ba61aac00586250626060c0e8874d07161b441f98da115ea13740b1932087e70fcc57946d199ae2abc26e93c726411aae0c186d10c491a6e01781f487170e2c709468f827e4daa312c00b0e9a002c0b9872f1c1e174e39b800b8306002c1a1c97902f10bee26587190ba5065e17d88768017065c0058c2f1912345c3998d491a4a1374773893080171894181868f0d360d0c3f9800b19351a6e181868f0606532c3f988951dae14846c24625832e1a6c17f86250e6632da34dc73318e918960cb87330a4236920cbcd43032e0c0c312468f8d1e311a312cd9f0a4232c20cbc1970e62383a0cbcd431c16367c3128c110a420ad40cb46258c4a0bfc290468f8a423042312cca318220c4617f8408832f4c3c62f418386221d3439981830ff62ed20c1c311032e060c27285f32a1e1d3435581970306139418885f32a1e189434782dd060610241968de719d61fcc34e8895294a13e46da46258622065c17a81830be61114272874d0e061a6c69786f90c4a28fa34dc68f0622065c17a818309ca17cca8784450e061be4312869b1bce123c6fd46f984da0c4234dc303097a10246ed468f86221ccc3a68deb1a921a3c9ce84088d1f0c440c1819705ea1ccc2f98deb088a1394381868f0c4a123c6ff468f86221d343998d491bd6502420446258f9e3f2c06a80cf2161060e188874d03062fa40c18311176a1ccc5fe8599860610220c1c3110e8a060a1cac6252635060e188874d03050bee24b8eaa83070bec18887331a92345c6a28183198e0c2434e8fb90ed5060e17d831102f21ccc6a48d1703063f2c0678d250ed63b9c617418385f6060c6a242fb82f20bec181868f0f460b7417d8303065a1fcc44a85990d3a529427c83948d1f05e417d83030df21a3c0678fcb0d361e8e3b48da08d370c0c16e832d0fe61fd444a879f0d361dac6cd46f98cb60c0c1cac7691b090bee1888733029a065c17a87030f461be417d939d05fe1e7c11c87cf18ea1fd487b81d7019e0cc4113839516f11e8e39987691b491a3e3b48c46898b0324a61438b99fa1a3c6f542e391b206720cbc3110e9a065c5da838b0f45065e1c581971912320c2628ca2832f0c443a281970716331c3d78d44832f0c441c58745055204440828ec10fbe0bf4118873322060b8c3fa8197275a37aa3efccf9094233aa171c2e30fbe52ac3b746f98ed636922ccc76919ad0e2e188874d071512361138223164d0e2e188838b0e8a12346a28179019e3f2c0c1448d85be0e2c2468179019e09ac7e5860d277246c2246c38b06221ccc7098179019e3f2c6ff848d1bd50e2e18887450b320e2c355cd45094234ba1c5c3030d5631c46598bf904460e2c26c8de68d570c0c16f832d0fe622543558bdf17151aae18181790d56102462f46ab86060cb43f988950d360c6c37e865b0396088c6df813519360e2c04584ab045e1aaa2ccc3110e66352463a8bfd0ad61fd43cf8f9d1bd50c464208e0f17ee16646a1881d0df2210470785991a862fdc6f2829304720c440b98af313f23b443ce481d99ee05cc5798f09103a1eaa421c9331c151be62cc8d430df21d2470546f98df22dcc6588bf70216379237cc5991a8632c44208e0f0df233dc1f9817315e51be62cc8d431082383c0b98af326ea1be2420c5990e6e350a418c293047252842de85810f59207e44d87248f5f1a3c6974183830634e2085c66f02164d0c96294ac8b33166470783030f5d16662cc8cf705fa1ebe2048de48b33207c3988e0b0b321ebc579459997ee207c6e384fb05ba3a941808df90d96539416487f3022e4a242cc81ec903f31bc5fb856b0fea20763cf89f91bc907660ec92ba8d2f062453745e9aa1e1d82104c2090bd217e446f81cd0cfa1a5a104c4e5286e389c47086850c4e0822405c5f911c11e8e5d082fd0f451fee5fe83030f451ebe0678fcb092e37e23d1c40917d107b618c81ec8efb1c4c12e46d989ba1b62397caf30df331bc5098dc6849f0b9412746d78f3e1492368c1d105ee22dc43046c9839a1a5a0c1c48d1a5d06060c081830115003e11b800e83e7178441d81f3111d1ac627e86fd13661e3a2cbc59707091a560ea80408d170434397462389ba534230dc5172479177617b85fb0aba1c722dfd257075a414a2cbc3870a8515863d485be8a87) (ReplayFast.packedGroup 6 0xfe671383b9063e3e147488133025a189c0be846d12b60d8c2b341a18a1605cc3af8247022a00ac34082f5019e0c7ca0281a102e6098c07f850b05af124c522888b09a611320d0c247022a0c7c28581730ebe1c0c0a682f509ca17a42fc80cf280a0b5c0eb802b1f0a40c4174812d11f61bdc487818306fe0fe204dc31f029a07445e082f301360682236c46d042d167e2d285b10051070e16681c2805700ac23194108ad71c146be454b8b4a0712015c173004e091c08a802b019e142c2a582b70eb9152e17a90770d0a19f42a3c0db043514b6a4282168a1b01cc984826a843b08748d9450983a24a7a015c02b12d113b674b8216805700aca07434580e60d12015c247022a142c01582090ec113360eb89a482c3173c3014115850e058426681150e821d4c276434782ce4c6c08b834719fd04561438115084a284c4c944ed917a284c46141158e7a13b4284873d09e20c2c0b48115094a37b2284c73707e513b605e88bc899f2b6c30b8afe899b058406584cd0ea6263a266c0cb285912de031927889672bec57e8f4715c504561768114895f36ec5098df68913284c6a9443189a21334573437386e60dc2143c7ff02c21d4c1434427893a2a2a0b0d43d019705cc0b080cb081f1274616416182e6058406583af893a32121a2c3af2612394a0b0c16101960d140b989748737039496a42138c2e349a0b0c0cb02c20d140b981cb8e8a23fa0b0c1610196134c2858027068a05cc3bc86fd061a185c76b8899113a225424e879f11121f4c6988a451a6a0e6c17683ff1f121c3c3868cc3020604042a7815d1762072c2a0809904250d160b9941a82c3032c0b9864e81970584065849d181d058625280cb02c20d1439c83fb893a32921a2c49d194d0c562048ca482c3032c4c6816106231274654416185be0fea065c4a5004e032c0b08493093a31720b0c0cb02c20a1e24e8c6082c3032c0b087390ffd0586065816107361ffa0b0c0cb12520a1c18884d3062a13b428681610ffe13b461482df065a052424e87f3112a10c42e38c1d18ce24ec63285b32362538c1078b630c1e107420b86a30a9e1dcc20790db1fda0ef486f4315985225f2143c16106220c9c14343118e8a234a143c0d902d6141c2858149028a3ffc3ae894f0dee114c2e394c9018d058661482df1f6649f2065c4a5068a032c3988733062237b2065c0cb050e0c9c285876307e60d2c17f84090f4a33b2065c28702c2009c1cb88a7062a243c45386b70882152c06583b902660674205836101720f7c4d281db081a19c431640cb8882032c063819d109d0fce24e8dee850f0fcc013873928220bcca4181d30bee0a1c05685f10c3a0c8c0e685df0a96031a1f9c73902c3504417f821102c213b42048db882c3058445e421186461b2c09a85fc82c30b7c26982ff1346088c0e5856b0da64c543f987d1042212742b587f50f3e534404c809d0fe6072c11182df05fe37cc67786fb0ece11fc080808b0a9e19440b04345868a0fcc0b1802687e70fcc21382ff1806088c257442785fe1d146038223084e37d21f9c48905be12cc32d83f289670bfc5f082230da6041c6db448985be1d141fd88bc868b009c244834502ba264a257c6d3020e37c2244c027068a057416f83fb084b12746db43fb8c2e22aa1a2c2df07f60d1460183f39156185c5f0434585fe088c369810107e60d1470c43f38cb60fcc6e843fb85be0fec51c88ab0c2e26221fdc2ff04461b4c08082ff04461b4c08383fb1bea0d162b5849305fe088c369810709a61fd43cf94d1013200e43f987d1112a072c1a2839b1bee33c46de86fb0ece11fc276808b0a9e19442ed896526290fee2b587f3112a3b5c1f983fb1ba90fce21283f287f71d1424e8dba87e70bfc2b582230fe61fe4321865d112a206c2a784d109de3b5ca71850d093a19342518677135221c21c5c30113810d3e26f86fb02b64a849c794fe8373197c0d681b921010c563528527257d06c60d890aa853f0af48dd406f80de241c2df406f874a0ec41d9904680ab01bc97c805484fb414c1cf904c8433127c24a8dda83ef01441b4419580e604ea009ca810d2e2a7a008c0130021060e042807f0049002e0c1800b02c702b43f2400b83060fcc4bc83f302e6002a057c0af21ce051c7f8400b84fa1cc40b1818300160fcc1fd874507161a0417b84cf053e3ef418a8195069e08641b6867f0bf612bc0fb82c7096508660c182f70016058c13e83f307f61a043a2838b0e62133c7de8315053e06541a786db0912098437b86ed22e2474c8e390f9239a47541d5821889134c74087823b04ba474c8e3913f0dda04842a5845b1bb50d3e05481f5238a0b3437b826300923e8a18ac34f168d0a1e05481f884fb058c0c1800b062a17d413e82ad050e1c54a3b818307e6053400582f70e0607dc0fc825b11c602a4a6e84cb0a0e065a143c18302c6002c18a827d055a17d4244427d80160fcc18d818305ee12dc38187cf03a617d40fc80a902620a1c12b800b0d0a0fcc18d8183029a0bdc2fe827d032d0a1e11c8259050d12de18d85f511ca12bc259c1f91c3e02a4259431582c60e2c18a82ad238a133c14f8195168e21bc5b2431587e61d8418a814d0016060c17b870304721f3c75d81d3096e098c389868503f204340548610896f03fc0b1838b1a860cc425b87f50dae)) (q (ReplayFast.packedGroup 6 0x2d43bc4115850e0454213426d9dce115208ac425050e04541368465093a4d143ce88951dae2b52136c425050e045428584d309e22a941368aa089e30c3434f849d15c62adc3a68ae6884b0a1c1d7c0ed093a2ba2188c2cf12610a1e1d78311050e13c42698455059e24a21d7c311069303b424e8c6686230c4424e8a13084a142425287531b710c4608a83af06220d24400431181da0c42284c8190c9d1096509842489a303b44c943af81da12746de40ed8036134407683af056e032a1d7c4d101da0ebc252873915450ebe40c83ae890704dc24143af81da144c1d744d1803603b41fd4165823602ec0b240ed81da1ce401384d308aa1e9c44984d10d3e1fdc15a93170a12127472e85d703d6545c5f5450989a2134c34f82ff08aa1e7c3fa834d1032124c07685090e62380c57e89cb19fd14263988c7889a3144c26882470881134607685130e623532076c4a501da1ccc24e8dec82530c8449b408186020202076c5130a1614b4268849d0a7a152c094850901da1e4467745098a961274268871118c504a6296853d0a96134424988190d3e142417f8c6b056e04a22a5c49d0a2634ca29ed3490a5b144c285852d094a134c249869f1c0e0bfc17e8c7d01da3402296c513094a3542289c7370e7a006c2898741094a32e2289c5130e824d249d38dec8a271cf43a0893c8a132bbc9a48aec887f018c21f840c827701ac09d44ed8dfa1bec70e44eb81b20032272c1a716dd133e8999131035e44ea266c10512cd12c60d69176891317fc859446f815a17fc17b92a688cb127454d444f899e2a42220cd31274e322a182c8c9186e0c146664421891234a202ec05d016f108405d80b70fda1dd42378653089d0e6e2d994c8868f0a741a34047808e0e6a0cbd411032d08662518218883f14ac3644413a8863c42189c301062502a6054850887e70a1c6084115848e04521cec14f11890b6616c8000872f36ec6dc8839192d0dce2f08d4c869f089c594434786423cd2189c30f061630da134c2fd04d10b3e3ce879f29d20a8694488950a7909a616f8231069d01060208a2084930c74148423d8b12507a11dd14f08d24852104d16f08d2499a0d0c41f049105562eb800304f5020617e8ab280831bf4232401b8a16091c08a801b0082172c0bc404182aa06840208753041202043a0829304720bbc2e088c2810308240d08041093a129424984f109a21bec3a9801b062628543a08307023a09a416788c301024f949c187ab0ae636e408086a31112183c2098e5d0f7e1fac2a787b8841301043a9801b28590686020874d0ea622d2020c01b0a1601040bc40698d72078a020c39700821cf44c9801b008206844c7830f041212745f5801b131e01a4177837280d3127415082ef0036091c08a8ced023a09a434887ab2512183437f854125ca08ec0348138841313c460083470f561e7c4fc8dee834301043a48155803650f2020c041004d033606481830882039c066882f004903260eb80c907be029c04a4069819a086a020c0412822142c123811500d2082436587ad0ec501a6a08850b0ad6091c08a876102aa1d62020c01b285a13c44d194432822142c123811500d2021c02082090ec60bbc19e839d09a607142d88313060e0684166823d02fa00a4a3691ad0166175c1f9816905d63ad20d0d4110a0a006ca168f6b03421b0422887868627129449741a189e20c1c0b38ead07e50106a218087048e0454285856b0ec21d641778313067a0102034d44308825044285892b03420c8410485050ec60cf425884cd01b2037c03484ec899b0d7c19e82ef0882169c1e694a10ab60e0411d83f889630cf47b089d883431d843ac82ef06260cf416b81a112922762034d07b0aca102a020c2d709ca01a42a585710052010411e825c87f30674205439d8c4e1b1c52d415584720b5c19e83132606055433e80dd0f5a1b34174821682ab08e416b84e506260bbc3be93030cfa1eb436681550052053c93c935304b50a3e0ce812480d3021c2a58441256a4b9c31482e907ba49e4206836101aa029c034828f07390b5e29385291015087693c862883434e2c97f82cd1212085a040d42d1186129424e8691023a33ba034c08103420712015c5610f5213ac289401b804e091c08a802b00d20a8c00d85b50386071c6b082a30b6a021c0e24069848e0454067802b063e0fe416b80690de6085c16682bf14f608740444069896202249df948500d112c6024852c85af0fe4015801b048e045406787530e720c7c2858085038e12c43798217059a0afc13180ff05ad12c61238115019e0c7c2768247022a00ac00d83f9010a071c3a286630d0619ec06d8a31290a03fc757949687f3091c08a801b019e111407380ab038e00ac6b08445019e039c05581c7063e16cc1fc83d307a21014324821726120b3415f821c87f31a0c33d854685eb12c43f8421da77e098a0e3c0cf063e40c4099812d0bbe067426641c38106071a0d0c21b042e15fc174401b8056142c0b9801b06960a5c11c875f05ea13943be85e88037006c1238115019e06841dc802b0e6225e418f821d042e0b3415f8263263a4f1402480e70882243a00dc247022a033c015831f042e0afc00d82cd0dee1bc412e401b848e045418f80cf03420ee401583f9027e0d1400d81c3263a358422083d1042e060c15f94911ddd) (q (ReplayFast.packedGroup 6 0x43a210ed2e7043909de601849b1b5509a64d08ace8243047c0908ab084670b4412d420b895652320f9c493269219da0e5c67f017a1cc20c7c65f0fae17c20bfc3230a0e05cc005873904d205c4099812d02fe394c46886090c5618fc2f381cb037e070415480df0106021c0c780250816269494d928f288d072e15681cb13b2037c2df85c7003645e20e5c00b01ce466c04b819d0b7e172c2d3857303e6171a0c7c595041505fe2f381730e720c8c283826902e204cc096872b261a045c1a683fd0826002c5dd869307f2072c22387370e32197c3f984df031e09e417e87e329fe4a8413b821b013202742ed87330cca19a4119817f0a15072e36386c100c60d7c1b081ca87fb05cc39c800b0da60fe62ec84a10bc1072e0e58024869b0fe432384450892039401584810e2a19741fe834c87f31b1c36083f9090215ac1e683cb030616a432081ca89031204399456b80161b4c2ec87af0ad61fd2369c4dd0fae028433789af0e111656240856b0fea1ebc3eb80a10cde2574452456b8f3e1dac253834c8903128436943f980c60fe2223c7370e32111c32f42cb805607148cd856a84d31ce43c8862b0f720c8c2838f59019e05ac06e80d501b205cc005872b0c821edc2ca82690fa21f3c2af81cd0ac6120426085d51d2e0b2c3e247cf91ae53e480987ce8fa309949fb838f29f21f3e0a390291fbe4104431903e8f23033c06c873902e60704156919b0b2b16fc2ca879108111ee60b980d9055a07040b982ad0f6f16dc209420b8e66194410585d88f5f168c2f884470c1d1c8618a934909a10af615e8f5082cf13ec0b346258a12200429e44f78196200421240b1874200d40d480b10aae2d143f787830f024bbc31881911046104444243a987521eba18ac625062a05d4550448d89ee047c3904315891a322c1808314891b05dc312401b80361232005c01b00150b2e00d82ca86a7006c1a947af803639ca3d4c01b27e11e9600d924e8f47006c9ce4791803639da3c3c01b12711df600d92d28ef3006c5c5477580362a3a3b9c01b18e51d8600d8e0c8e8b006c70847378036368a399c01b1b4110ee00d843a8873006c21c44a9803612a2398c01b18411cbe00d8c828e33006c66b471580363342388c01b198d1c2600d8cfa8df3006c67e46d78036358a369c01b1b211b4600d8ae08d93006c69746b78036317a355c01b1bcd1a9600d8de88d47006c6f54697803634e234ac01b1bf11a1600d8dfc8d07006c560468180362b3233fc01b155d19ee00d8a9e8cef006c57a467180362bca337c01b1a8d197e00d8d168cbb006c68446538036350a328c01b1a89193e00d89548c87006c5cc46298036328a313c01b1911189600d8cb08c3b006c6594617803632d2308c01b196d183e00d8ba08bef006c54045f580362f4a2f8c01b176917a600d8bf68bc3006c5f445d980362fe22e9c01b11e9172e00d8b268b8f006c58a45c180362cea2dfc01b168d169e00d8b768b4b006c5bc459580362d922b9c01b16c115c600d8b728ad7006c5a9456180362dd2219c01b0865152e00d8dca8a7b006c6e3452d803636d2289c01b19c1143e00d8d248a17006c6234509803631ba27ac01b185d13c600d8c7089df006c6cf44d380363792268c01b1c15129600d8ad88947006c64d449d80363722249c01b15ed120e00d8d7688df006c6a4446580362be222ac01b1c1d110600d8da48863006c70a44278036384a212c01b18e9103e00d8bfc87f7006c6b943af803635e21cdc01b1ae90e5e00d8c8e869b006c5e343499cae0e041e541e1860607821a1c6cb09050c463638ee2859f02540c1428d9a9a34d400d8d470ea212846a842878ab64ea2136c7070e1200a2134d141229206b47ff4213900607ac0f7907484171f5c2ca8c7c83971cac4ac81cc822b04543db9246822b198c36f87b72491004e00d801281df03bc5b5866d166503be335866f166d03b627a94a48197006c6e64027842630c200dc01b01de127401380ed094a1d4c6534027804e03bc22280cb01da50f4067849d022a071c05580e7010a128c6464115893a124c0768ca081df0fec076c20b274e134c251845501da13bc21b80ef1ab6341c167828c81df082c076843709de11543d3889301960a1c9d3831109a603bc08a82cf039605cc3a9826c8397009ca0d81cb156d04561cb87531a4103b610593a7050e032c18880ed0a16230c08a8a390ea634dc40c8269075e272c678431181da142ca08850f086e1d4c522428d82e6236a143c20b09a64e9c22a84d1086e13bc220817315c60b3c6db420b89a603bc22a879f0fea12740768df709de4eb46dd8d35059e05cc57341cb850e071a08ac753068503be077874901de134c07688c309de05cca168311117903be08a80ef0396506a08ac0ed0416134c1728455094a12743cf81150fea1a7c1a486e70e8a0a32105c027019611bc2698493093a045440c87f7069a1d1410589cb0849082e076899d12de082a1a6c0ed1185017644a92890dfa0c3c7d092f5295e1c040c0805c869303b4681834d1aa509b62188916822b03b469b40cb884e0454065834904da03be9d680ef0fe909b6136840e869309b41a44287810a0e6a136c11502e60a1c08a80cb093a0c34269869f04da3482213c173022910960768e04850f04540b980ed022a032c22a879f0fea) (ReplayFast.packedGroup 6 0x135418386fb0dfe08bc3b781e5130217a2076c01309aa194c17e825c80d30a9498d401380d20c54009865305b603b433882f10531004e07686710342115427e80130a120c2c0348507062a08d414c40ed81da05ec0d0c73d042505ee0bd850900d20c5432982ff082a141a0bdc0ed00d20c5408586530016141c067829904ae0b1408b84d1082a137c1a3934f056a1fdc98b81b30ae103b622a806902e6194c145850680d301a41a5867080d3141c26f82510ca61bec11c824d029a0cec26889d10d2a03b428480cf02f617a4193830308aa12d435c80690ae214f41a2822709e647f419890c903424822193c2510ca6141c0a6833b09a208e412689d10d2a03b4284817b0bd2137c123826707fa1c7c25a86b900d215c41a2822723fa1d9c23f8409241215e42a7848081db09443298239049a0bfc19383630d261ae4076845486c70c6c12692fc864f141c44c8895064d0d2e12884348677002c12b43278dfe056c17985e884a3002c128429b82e619c214cc507062a0a6c338829902164d143ce92890c490a6628383150532194a14dc31502e6194c2839345086e1e7c22a87f5077202d40678508851710dc18a424d85160ff4126865305170a6c109c4d10016084a126c50705c20934338828b05e3045c16482a589f614f2145c28b062a141c14cc4d709a50a2e0058327096a1d8a126c24d0772033c28482ff04bb1024269424d8a0e0b840058327022e0d2c3b18315053a15c426f9345082a1fdc082934f0f420ad40d9824c84af1d847a384d284270944109831484a305cc338810b052608e417787610dfe1eac3124213a6921d820f9d35d0e2107662a1943a831306ec2e140ef81de07cc5bf410b82ee004a029c21703b2086a009c2130ea6095c009861d0216095c029869302e619ec14586110e02226444494710c51004e0b982130312042c12b82e70532057412e8677002619b4951888d0fc2094212ec28b0216097402986930e0222643cf934502150a660b9828b0216014c34982990d0211044cb87328533042c26f817305160a9414c8839084e4d4433b42a5a60e042a14cc4db107620e42ec4213831215c4029821305361bac4ec428b80a61d0435c82138216095c39041898532084c14c805300160a2c0c4821a851706fc375863b0eb1084e451818981b206f2085c00b0216169c029817309264dd4218873d0d961d1424b86848217002c08585a305e20744460410b80161d8412b800b0c2e062408589d913be461406c80df042618d410d410b84ae002c30b829b0e8a042c352423f89c6002a0f9c70b01de2da43398b3480a70cf412b81f3062a07cc0bb800b02e6014c12b823f054a0c643b087a90ce2137c9a293170f3a08bc15a9289051618e408b869525ea296c22a423f82ee002c9b382f101aa4a9c2eb81050fba1d820f9c7530e8208fc0bb800b03e60b2e218825da692109a0f9c17302ee002c3a98741047e07cc9ad879d26864d14352423f82ee002c0b982570c2e19ec30884df26a24d6c321879d110e1504a8190b51cb90286050844080a707f4092833b00a5049618c948e80a707f411f80150596014c0bb800b063207f410b80d9037a097406e919b0c761e94a8c40dd8b4e171c3eb857280a708fc00a819d024a0c643f48217047e00540ce82cb02ee002c06e80d9037a014c205836106c61ec406d89d90ae1014e0de85d70c6e1f2c9b989d900a6142c2d342cb83a21a6a11fd1a7059a08fc4bf84be84bb18dc30342578f5a095c0bb829304720bbc18c8f7d098a0b2c853825c85971cac18c8f7d001608e435f847d0eb218fc31d82cb01b2012410b81d7026d0b2e1e895070595095e177829304ad131614982ef04ae05dc0058239052645f40b982ef063213149bb813704ba012402887ad08fa158c165c3cf05951d7e1f5885b112e10ea3a4c749029205147ed4749a0c6051c7ec45778aee509a39bc10506290c3639b84f5061a11ba39bc30305fe10922fcc1070c510cd62fc83348da7189c36493a70cdd1b1e3639231076248ca363c3ab074a48f2245c2f303f2122c0fa46c1881214b2356c1070d91104e005866f0ee60bfc209438b85be0e2a2e6c2ff0b99017627e805c8c8b16f429a85c288432af42108c32836f455c0a3903a836306c47f690c5035242da0d8c1b11fce06ac7f241b1836e06c213ec27d07660ec41cc904e86971d8c1a5875e84fb09f41db83a124c10ca632282df06521fcc3fa92890f3e3e74571868b98c220046db4027804e353a334ca6716362d045098b4a84c7098c11c82ac85130a2491d465f863a1a2a315cad11a360df46ca460996862d242f3cf470519178691a923f07d642422e6c30114c9172e2928d96891b123469e4595a7ee01cca5e456b9bba125c6f642d385a61732277c4ef0ad605dc68c456b9b2615ac2cc8daa8ad7364c277856b0e76369a2b5c56b159e0c04200877c8ad705d4277450b81fe1f72283c00b0ec1126e1818ed286631fcc2a083308227114c089420b85c22134164820b0fe9124624886530ec21d2426844918922352c3a38d4c89231d543a78e168903193424886ac888f1c2433782fd0827102435243fd80161d7a1fcc00b0b450d361fc834d15050fe65f983f9176e53b43d5879f1f3a2faa1fcc7550bd10d360ba85e8864754745f742d18a4e3e3213ccfff0292))))) (q (q (q (ReplayFast.packedGroup 6 0x1bc2ee828b00161d2c15285830b7a16ec00b94bd277e09140af4221844205140a49004848b0bdc127867d1cd1057e00b82a504d601bc005874b0516122430080e7012e096c39a815e802f08fc135806f0bba002c3a5828b054a160c2dd825b0b7a05d439a848905ee1c0c27f8381056a0adc00b802f0272039c14c897f04520c9494f8244856b002c11f84ff04d601bc2ee874b05160a942c185bb070216f42448703056a0ade1ce8539049d0ad6005817505ee00bc4ca80e705320ac4389891884fb09f40a390ec854b09ac1e6823500161d2c14584a728dd09d639a800a84d708fc00582f704d60e3438e85fb02ea09d4073836d053321d4008427d9ff60514803427584d608fc17b838d078909ae11f82f703ae02b41e2425b82ee002a127c2f70b3e17ac77d4221a1d6051c7fc406f80de0f4c11a41f3834e08820ecc2350b861b1a0ebc71303f106a681981a923a1071e6988ddd1be212f46f641c596da125c5bd418f87da3b320afc4ef062a1cdc26e82e502be1e843f0817b066e113415a8e19049e37c20bdc4991a7505c626084531236009209fcbb90e9e3012003c8ef000e55d2099d3490ee504c60988df50ce632f2098c66b0cda32a2096c5ef00c609b478a40cf919a033c83c81eb2131033e0f481ef2355028648f806281374d242514047863e033c0ba800b002605cc04d8fcb206205fc099812d014211140ce81c701ce04fc4cc81d90f86012c02385ef0eba004c0988f850a8d04c615382992232419c88b91150836428a050c09b019e0c7c818812d026605d40098131014208d422485b3027e39fc23640dd8c1e1f5c38c40a1819e05d4009809b063e40c40998fcb00d2137c096817f02e6002c05080cf02ea004c04d8fcb02fe05cc00580dd01ce22ec13540dd819e026c18f80e501ba26642ef81d7042d037606781750026026c18f9031071e04c47e581730016085c3e181d104d6037431d89d90de6511c153413f8892039c042846c826305d40b980cf01363f2c009817f00161d72050c097005e063c3d194fe813705d404d8013089204fa04dc17302ea002c067813107721d7418f80cf026205c427483b902e605d412d8069038a1bdc04d80df0432165c135882d1cfe4c2416682bf03e600740879490813705d412d8069063e033c098817109d20ee40b98013001609d404d817b04d6183431b8ec509be063c3d191b129fe0284207427582ea01a418f80cf02e213a41dc817303e508661e88218838b05d412d8069063e033c098817109d20ee40b98013001609ac416860d0c7618dc0e8817b038a037c762818f0f4646c42078769088107168cd81c504ea16fa12dc131019e0c7c41681ed059a1bb49bc421984fa08d2098c175026204fe10c8234826305d400982a50db61ce42d98131027e037c28683d0827f04fc98e817302ea004c00580cf03fe093412d8299054e440c879911b0a3a419a098c17500260a942d9817500260c7c135882d0c42075c7418130854b05d40cb425d80e64c220f9c4df03e61e8c34f864f0c22049c39741f38c4e1a5c0f9846e84b70c7c067940528020974a48825a84eb16942e981270b8109763a28651084e0c0c17085610026097404d85d9044e0cac3fa879f1f3a1aaa12ec651086e187212bc5e1211a0fa4847402b805608d212ac309103d08d611a825504ae097412a82350cba1d2c685425784aa08d432e87511a1509560bb80130ea61d043a682a5075e120c9a4839704aa1e7c4448f890f7e03fc331897b04ea24cc12b425580261d342418753054a4d241cb8741075e095412bc1730d050956499837104e908d611a82570e7e095418082b6858b1e7c3fa932e84af0b1412a8301081235aa12ac2c504ae095411a4257846a1cfc12b8ac2858b0b1416d874b04690b6e16d82dd046a0b14175875105490bae18184091356046a16ec303081235a216dc23502ea0c0c2048abe858b0c0c15bc4091ac9095e0ba82358dae095c1d782350016120c15b873900250ade341830108020a9211ac257075e0fec15b8a7d05fe1ce4152800b058a120a093c30305c2105420492a1041e049c24d823523610b1620086d684af0c0c12b42a587360a940bb8d0c854b0a946b3837d15890a960ba839a82370b84181832d0fe62254a5784fd251238ac16487f511121e7c7c48e5d0f7e0ffc2a786650072079c08d8119011a1a642e48770853705d40054299820a17e2145c747001509d613a8cc10e2a05d455483010812333a13ac1770e2909766868d071e8e343a12bc4090dad094639c873b002509362248904846312943ba8ed708c9072634e83090dfa08c444a827501161c8c3ba81c9296508d632685c90d52205a038c071261102a6054870506423ac44bf933c845f13f41644213828a0b220c7c18f0cdd0686176886482f70b8417585f080d3002c03440ed9dae143a034c44700d2002c0b9849280d301a4009800b051a1c2407687450e7210c416f929481db01a4009800b051a1c2436d875d01da1dcc17e82df1cb6152a076c0ed05ba18f41fc40ed8016029427d854a80d3004c3a0874d0ea610c438489330e89004e00984d501da19c408e830700d214f428384fb11f903b60b980ec80d30c54076829b05de004c26a81a1067a05ec03441a185da141a034c7ab00d105ee28384df11121c3c3cf83ff0026) (ReplayFast.packedGroup 6 0x40240489189059a461c1c4918d08c6119c8ca85810dde20f48c987fd100a21cc19c86d50c9654b4123868e82d702448c491710afa0a24804805b059a461c11a8325101a4b343fe93b7232500de1449009012246241c4918d22e215f4078805b059a461c01b82351dea3bcc026907302da0fbc8c7855b04a604e497b816b08c642b4192880d101e2054966938d0f121ff4a93807b232646440d286f50b35094e0489189071246348b8857d0512402402d82cd230e08d4133833905060c948ca880d10224b3441b87fd0d5e464c32586f50c2508ae948832482db05b4048918922e215f4144900900b60b348c38037046a099c19c8283064a46544068811259a20dc9ca832a82db0a2480482cd230e08d401b8389231a4bdc231838f08b6464c37a82590d9e096c3054091851240241669187046a0e248c68ef51de601cc1df8001029243c48c2804d20e60fac1c8404d81e2013433080250122094c115816c87230a2480482cd230e08d41c4918d077e01cca5e8289201246140a490f1059a461c11a803708c60e3c22d93df23250cee19d831e87130a2480482cd230e00dc1c4839112d621fc8c990f127be46121c8c2891f290e262c6828920120b741e7856d261a4652166c2892012052494d90f085130a241c882cd078e0ef48c691890ade46141cb826707320e7c1c49133050645c48ca8067064a204441b952b0c9a244c8c94389873e0e6414482cd077a46241e3918d0ade039400088dd028a204c878885d0712464c2a48346873f0e641cb918505120b341e3918d0dc61b848c9919507120a0c878814522650e661f28289059a0ef48c483c7231a15bc1c880e5000245c40338325101e20941a1439785120b341de9189078e46342b7804b07220394000839921e20e5c4078811104a20d41cf832708be464c9e483e506850e7e14491850db60e7619e808705590e661cc811087371ba48c94399a30a0a2416683bd23120f1c8c6856f01ca000412c9193073244cc46e881310ba21540d2833d055a255c15b4399a5360b321cbc39101ca000414483110832036485642cd859a461a1c7c38f064d0b3606c80df215a0b34839439380c2106411b830a859b0394000828908360b348c483c123190e4623182b6871f20cc198433988ce11a41c7919485130ce48c482eb05110ce6144822905b6461c19c918c86774d1c19d438f850644ca1c6c04702f109c600f827110f90a260728000846f4d1c184422b84fe094a111cf47024d078e27785f503c61cfc5ed41e3860610245e841e1976e300c5f984bd17fd072e11584690511055e16f815682b7072c289412795c6022e368823715d2022c53f81e1071d022e1c8823715d21b440bb8ab715aa13e41c68ae7060622fc111808b1516089c536812702b62aac44a946103c50e4654d8391156e0e345738237086e2ba21c8c1770da10e3e0bb8ab68447078453f838d0446022a1c6c74b0da108de39f86d083c3005c5738391112639742eb81e1012e07e2045cae7071a29fc26f82e106061bf445f84371e321d9c23f815b0fea153c2ed88950f3e3e241ff8ad50202079427c808b024e1c943938655046e18543cd438d95ce0b84181838d151621ac56a438d95c62b9c0ae8acb09be0c0c21b86d908fe3b2454d437b85620cd2076c0ed08dd0de635b8ed70a590dde948831e858f0b1c0fa40cf85b20bac067427392fe09ca1bad21723d2069c8d443638e2e20221adc34b234a06d49094357929a0b6c114834ba3ca483c0d391a280f70e3c03d4347871e163a1a2c38f0b250d0e1c7843a86770e3c21c4337871e0d6a198c38f06ad0cae1c7932c864f0e3c2544325871e0dea18fc38f06f10c461c7837486170e3c1bb4309871e10ca11ac3ad04690c1e1d58234860b10b411a42fd894e08d217dc3b304690be624a823485ef0e8411a42f1873e08d2175c39904690b961c9823485bb0edc11a42db876208d2003c39f000d05fe0ba817e85a714141a142cd874e1d7a161c03707510ade07284ea82cb13ec0b242b580be15da143c635050d0a966148304847f14e420f4187847e061a14cc74b001508ce161823284f3157c291426b8a0a0c4212ac26d076906161368184842713f426f82130899093e7c48e0283ef157c0fb4229874a08d200dc01b0ef208942e341fb893e08d20ecc6b3118d072612a84ab0e1a072444341d788d2119c8a941d58b02562a0e9d14d08d648720e3c2b10d8a19649f083df026d058e23a847b04f5020e1128c60802f002c28b801680fb005400e8088805f00bc4a3401782c6002c288801701b2037c11f82f70e06071c0e9808300fa05c416981f483a7071c0058511002e037c0bb828b0e9608fc17b8703049e09ac0eb82ad04520be40fd891303a607541ce818303b108a6145800b02ee005c127826b03ae0ab4288874b047e0bdc38185eb0bf60e744a580df03ea076403f822884d7005c06f800b02ee0a2c3a582f7010a012c0fc82bd0eca07620ebc017049e03f4005851101be0a2c3a5823f0e0626e40e981d505a608a409b818308a201b41b385c3090a1b3423c885303ae159a127c00b0a22037c9aa823f05ee1c0c024810f29ba008c17d41c780161cd40bb828b0e96093c0058735001605dc145874b0942071a127c1c7091e3802122c279028a051c7f9415f8c8a01ba00bc23f04d6)) (q (ReplayFast.packedGroup 6 0xcfe490800a865f4b3c005432b9ae2002a09fc13f00150c8630d800a861b4b6400542ef89fe002a16ec73f00150b2e280800a85371d4400542938a06002a12fc757001509563a1800a849b10f400542378eaa002a119c515001508c6288800a845f138400541f1845248ba0e7c5170015013602686048393002c09b81848387002c22184e1039e00a42e882e308190666a0f821a82ef05dc005418f882e15d40cc40c78642031a0bfc00b09c215fc3de92790c5905e600584e10afe08720bac941001505ce0ba800a82b744740c7842e8217444c233910681bb44840a2915e816b010c8cb409ba5920cda04ac0430ab20cda048ce350eee3942047c6f7048901a62e182ff0b75004e06f84608017002c00940318dee1db2005c0b50ea6002a00dc2e1045d002e0bf800b0036023c23286f9084e00c43d58394806302d403488892546184419f8031081d023e0058069016a023c00d867f094a19dca398899012219ec19f801b006217da048c01b0391023e0058069011e025401888990f56233c048403189be1e7c44483ff1cba14ec0f88030812b1764499860e81231eac7d08f090036056a047c00b00d2057405a801b01224d4404a808f142624cc24e409181ba24cc39987d70bb1002e00d800b02fe02d408581c3016a024414982ef02fe08e4085801b0dfe226404d83710461026e05a809104720bbc149817f0dfe1eac085801b09ee1192048c091001605fc165809102fe006c00580b50216026c249867702e64a8a04dc00b02f202d2048c00b016a042c048817f003619ec04d86108387124c21887731426152a0bcc10b0122026e509809a82e74aac11840ed8802049a05ac179003705cc05a8047061a08cc076801b00d20bb40e140ed808e03b427a4233803601a417680b5008e0c3444c88a10f3e1dfc7c4832d0d59070e05a8047072102d605a8012811f023c33f4199846e0c7a0c2c453124105be59a8b7f274e2da20a6c5a90c8218ec4ac8184826b000416d8229234504ae17d8229201a069c80d40d381a60caa072d07b06f5038e17d82eb0452410a070c64903da18ca069c2fb04524122065c0cb1f4e0b7472540cb85f60b6c72740c78a6e0bfc2e140958e6213c421289330ee9023e2898a130df101160338376805700ac1148307243d00ae90682db241d006e009817300360a6c38586d302fe011c186801b0536137c38586fb0d3e0d4c31483f3011e032a00dc17f02e6011c186829b05da006c14b83910d923d1c328401b82fe05cc023830d005608e414d82ed0e160c6c0a681990eba083435e86b5012a0114522801b065d01163f987f5112a1e7c02240959d720952022c6dd06f100ae18d8045052a08e4790829b0e1605fc18d814d026a04ac3ae85b50386031c0b782950b6a070c0878ee1004a00ac07180df033a0db4037402b9dc20a542da81c304720934a58836b0056039404a840b01c24bf204ac4e7012a0f8406992fc812b08cc43d825f01290a6e14d81730cde1a940bf85990861023e26c8ed71132222477693e30a9e22843bf879f09f20b7c32d8f8907fe0cbc01c84590fd60f641ed83d70bc61e340474391865a1fcc44a840906f30de4351419793ca133a0bfc74102f202d60b98739016a05fc0cb438d8f2a51f44a541d781a60a420e9c1d703a50e26270851a86e7067c9d9831e86771f6c0d792ea85c7100c1714035806a06cc03d4339a46208d481d432b86564962198cd27017a2aea138c57b04e10bde198904505ee4942198c23505ca4132195c23520b10bfe2d585b10b5e17120f1c1e317590b9e55c811d19890b36175822920863fd48df81452001098e13182ae841734c41058dee856b0ca46934257a8a217f20c7c5e1031e095a159cbb1091e2eca12ccbb706e613ba109c2df0425032e05a80cb06061b0205ac38d01690846750932e816b104c12c8739042202d431393490ca102d612c873905664d149a4879f09e21fd405a42b384b21ce410883f30c3a0bfc200862884b3002c12c4211802605e439c8211032d0966128876283931a7433682e70391026e24e809b0a95094e15d94008413105c20c90d482db15d420b833a82d70824235846722c9050686e8469215104ce09990e105d6437a099c2db05e24372078d0e1060e4362062d093060e426a048c4f102660fca02cc05905f608a48154059a05e08d4906404d802e031201bc037205e0bdc90a403785d60bec81640318512402401b86db00320b7417d82f7046a46340009189230e160c3238140803300dc36d82892012052487891850062462400c91950dbe1f548c98815067a0964a2291710d9e0abc13381a5110900660188289201246140a490f1006e00648c683cf0dc60e6a00cc289201246140a490f10032464c12c82b2803301640189189006e125c1449009028e44cc8c291710afa0c9440a9445101a4b34141814921e21b6c3fe9187067a0f0c1568001034a16dc0cf81ff275e464440382b520e600648564031851240240a39133029243c407891850062465423e828320f900c614490091de63bd402c814921e2051c899918500e601348398031006e128436d86e10dbe46348c983bb077e0cf412c918700020abc1f581a506624d3403d40598512402402c9170806f0a248048037028e44ca01bc289201205248789185012205ac01b40918512) (q (ReplayFast.packedGroup 6 0x16cc004817304d1002609193ef0012034c37580370b6609442d685b90afe05cc37886f7046608c40708135078e021406f81390286130407a81150c5d050ea678029048608b209cc1cf04c2056a09ac6f72a31038653a8a6b0fae298a069c03704a216cc0bb81230c1a04d407080d304ed038606980e11c3504d63068259051a0bb444f84df0a7d048e01b85b304a2048c31741339be210246a7412385160a1c0fc81d101aa19d410b412181be0364167411584e6060a078c41d21a103be20b842321a5038618092a081bb03bc528912f214a44b43c3912881af40dc0a4911481a713f448040cf891e049a04dc55901360c5a065c3011305031e0c892f306890316930846922cd02fe05f82e70d7610249508de0817f0d5408f86e7017b10240934089824233cc08e8aea80d7123c6f74069a5824b2418b405783de0782019caeb092e2bea016d2a524dd00ae6a98a0115790046008802b009600dc0e7806900ae01a40b9806b0022036417c821b039e0044016932b006e06140998089083a00cc4b98a8c81130bf46e14033817a00ca03ec177089e009c4568b2080d70044015804b01be526c008802d2656073c0fc80cf069901a6008802b00960e240358069039e004406f802d265607e406782f905fa2fd2035c02b0022012ca4d406984a24acc1b5405fa7ae0c64029405985be0b22024c2af0bfa0ab201bc02b04f20042019c2f905fa31aa016c011005609e401580110096073c01980df006e0daca4d81bf0a4e0bd49cc802c806f004401580370066037c02580d902ee05cc11781cf06d64a3ca4d95170a56149c17a8353081a50ec09980cf12a605d419f93f500d604dc09c944f123a4d8c12982dd030a2e345f0841d040900de008802b009653741b5929b0a4e00b6a1d833e802b07045b68d3b28aa31a2008c02b039e00440738049009e05dc06b83f70a5e0dac8c585270432032c96f8331070a4efc039800508e6091400a8251055e095c1564015839e004401580e7009e462c10c836b0a4e4b7c9df80732702035c297852906620e141fb80cb009200142398059039e05dc14c829b05ba03841568115233605ba008c015070e00ac132852702e60dac008826b06ce00541c3826502e600ac293836b002209ac02c40158056073c10c855f006e03540b98177005a00541b580511496017c14c815d05ba07ec17c87491a5a378c5f38de103de22c202fc1fb05f2377200ac2190abe0da40fb801514960d9417d82eb1fee0514801402d8056073c10c855f01aa05cc3e4836b045e004402f82f5081a05d419f83dd0b024e2c01682b10051017e32080c700b305cc0bb85c5051601a2024c22f27a500ae02c805f0056160c03e8265009101f602c8bab0057017c01581cf01c6036486e82e521b1017e02c802b039e08a417d805f01c6460c7f4406983f6049c6f78df1042634c202fc2eb0452016401580d91756435a02cc02b039e01bc02c822905b6036486d4059839e01bc01580d901e100ae0cd80b3039e00ac03780e7009208a417d82cd07120be40e7806f01c6160c03486db278a400419c86ef0dea016482580d30c9a09c2024c389039e01bc071858300d2039c02493c50dee06da024c1cf00de038c8df82208057073c06e802b00be01f4024800080fb0e240e792310dee062202fc1cf17560dc2024c0dd0056066c10082e500be073c0d380df009215a42c1819f00fa425a024c389046a00ae02480dd039e0bc4015839f028a000405f83070112121c8b340bf8336073c92b87db01be1f040a180c48113073c06e800103360d5c015820100be0c1c938857b01be067c062807d8f824bbca29404980924c740e780dd00fa00ac0cd808924ae1f6c3e080df25de031433c8000811301240e780dd00fa0bc40368089034a066c0158201060e459c06f80c50002023401e80bf28a5037606e812300fb2eac0e781f1037601f4116412381ba012416d82290336073c178806d0112069406f9095011a048c25c925c81bb0b6c114819b039e0b04178802b01ba121c92f80df06ae15ec84a813503d200ec85e83050f150b061c4819b0166073c16085830afe0dc410d8201072d0b061c4823580d2073c5d5839483370e240e78235074208a416d82eb23ca4784036858300d20b0487e814523ae066c8a142c18582475a1d0c389039e08d48f1830705ca47ac8f3806d0b0601a41d090ff0582476a1d0c1cf028a476c8a2819b82e606ec03e819b0e6d08d61d091e3046a407a1d0c22905f6406a1cfd11f060e44aa1cdc28d0dba2d0a1ccc243056204e2198d43b038106c6a2a833103610d3e618834f17190e5e0fd8c60858f0b1c233846922c50b1e30f915a85770aec16343958dee07c21c8c28d17721f5c68d438985ba0d9e14d829905fa07ec0454365a8960882045c17302ee022c6998df5042637ca06bc7c906ca00cc1b3852701ae086217bc6410815038e07182f6818f0b2c12880c686f7130c19f42f186f60b6c178437b86f60bac114925286f7495c172926085e30bc4183925082570d0c44b92c080b3016409589e882df09840b74339867208a417d903686f30bbca3d4377924e470a0f8c37705d607c21bbd23105ca48da1b8c37105d608a49054371a42a0b94906436d834e477a0c2c18505b60bc49314185a4d20bac936400b830a002a1a9c3890015) (ReplayFast.packedGroup 6 0x340368046815f069400981cf04f2037c19784bb03aa0f742d080230092102c9938091005205fc00e8177039602bc00b875b05763d62057c60304ea1c4c03e8e0124961b7c9264091834a0f7426384bb04f2073c0bf813d0276036407b865f02ee01f43ad85ff03ba0244006836d240902465af827f0e360b42036c2c7025605aa024c1a5039e007402482790022015c00981d501be501c1974057853616742d4816e80970c4c0b34049802205dc06f801d039e0f2c1af88f901b201fc024804b05360a2c02b81750dda276202bc4c108a60bd40b08120809700740e783cb11f20d7c06f80d900fe012402584c108a6537417a8121057e173c0148057034a27642c582630c6e35b202bc359288e01b2025c1a5067e05d49ff89d880930bbc00b814302e214c4abd8175039a1d6c2c28796804b40440244023804a008c008835f01b6015a011c0d90022008c10d40479a7603846ee4023839e01fc09a80c9030600941af804b003a08bc0be80a7008e024401280c9030608bc00e804b06be073c03f813502fa029c01183e5129a036415b81b5034e0dd486291f908ce0e4a053c2ef08a60724a678175080e4ab2023c047015e04f418c9385014e05dc00e8023039e0f94056810b091e049c05c820d0716133205cc48f0ad502b606c80ac815f0364053801d03a6073c01183e5015b0a244a6894307260dd40d591c8814f00941af817d039e08bc048c58500524b9c1ee90ae80db069415789d880570a3401581271a5a34cc8388d3680571f647a3879d1a7a4a24015406985da0b7c1464025802200740e783cb0047073c13c80250046015e06c821a804b156c99a402381b605f40bc401d802201a41af81a5014e0074056802300520f74126835f04da0d840d2822f081a175c238806d1f46039c4f2941f05de058c46c8197021e05140a38fee804705dc0d2806900da0044053801d015a466c2c3853106be008c16581808047004403481a5014e0074056806d233602441c1836105560dfc2c48023004a08c413d828b0e2602bc22b4025843e0a2ca8b8fa300ae06e2011c01106fe01a40d2806d014e00740568023043e1d6ca8b8fa3037207bc1a64023803a0b440d28011014e02b4034806d01220e0c1b082ab06fe161c29880250046115c0924025a33602441b0824d034a009405c80e701a2074434492b881730d7c149827b0eb603e407a80fb0de65054153831b03ad01a60d28011014e007405680b90b0e16241bf89d9061a12ec126806f0a4e11842eb83dd07ca069419e81810272061414586f305a201a415d92b901b20444006848f0f262c840f9910e80d30af40ef8247052e0bcca0a81f5040e07440b982b7017e123c0348b2122c1061624784a11c0104e609c8def051615aa09cc1a5061a12ec1ee8527049a01bc19e818108c201dc2eb870b05a20af43ad81390de6061415d82a725720a440418117099a1e620c2c2bd0a1650520c0c2510cbe0ab209cc24d00de0a240ef870b067a0f943ad817301b2049c10d83130272091c5ca829706ba02fc8a541398e1604e40d084cc82731f746f740b98022029c1868461034a007405683350bda085405c830d07be130412681a500de395c4ec833d0eb60ab404282d28173093411782511cae0d2410e830d097608dc126806f04a21b6c26089d9129e021408b824d129a118c186806f07be0f9409b80b901b24b8410d82a503020c244138835064e0ad41b1813908be116c01391248303069410d824d129a01dc1f2818114f204e427d802702961a4421541818512250c42f841d2422443c22e838e815b160c1dd830d08c20f742d0942a803b029c008824d003a0eec17b401d814e0044056835f02b60dfc00e415b845e00a41ee843e803b00440d280ad00da21441af80a7049a056c76295710039056e008829b04be0694056806d23360abc048885106be0a64343836100c616241c1815b0046115c13d8293032a01249a9945082b706948cd809110a200940578125846209ea057c2ad01f203d414f8262815b0044053824d08c2018c037837f08c217cc12683e5129a15a414d82b7068604ac4149431069621741ad854d0dc60d1a053c0df015a02bc008824d045e029c055806f06be0fdc202815b0c9208c42c38851003902b600880ad015e05dc06f81a5049a08bc0378e7f06be0fdc0b980a702b63e8c06a81b1069e086c2c3825d26120ba40cb8125011102be0bb80ae82df08bc01484b70b7902be00883bb0b0602b4126822f034a02bc01492790bca16f45d58030815f0eec5d5824d034a16b42ae85a90eda05bc3008595297a4efc13180af04a654e4250856a82df09342d6855b0b520eec19588f7175606943b683df070202ac156815d804a0b4c07e875b05ae0442048c09129ae55aa0adc2ef23860e0413687ba828708bc01485ed2a5104e6204808280db01b4a204135829e0a3a002c26d06be0012071c3cd01c5044e089833e803b08bc13692db005200741ee8f428247073c8ff41158a564a62076c29b01da0b746eb825f1b72166469440ed81da0a6412f897081db0a6416e80ed1bb20c0c4b640ed85ba03b40b98adf060210046de40ed82e60b84181832d0fe61bec0768181023503b618180ec81c31f3420440d39c122bb469e830f0811004e2ad855f002500de25586a080130a2c09180d3006e)))) (q (q (ReplayFast.packedGroup 6 0x45140a290ff02ee036407982ad136e4ce4a1a872d004a04a474e4093839e00441e391e3010a021c005803f012615fc06c89b68127010c0e791cb00224ba4a1591f123da116c0f5809b048e092c9b590fe80db073c02d803f0126401423480650022407c4f480ad04ce01b2056c57d045501b602d81cf01264014000803f08d201940058011203e15f403683248127073c005805b007e004480f857d00ce012c00089e900da0c94231808b82e604f2036c6f700ce073c817880d102a4bbca22882324ea07fc82b862f0f7a095482a82a903d6154c123818c809700fc0e7805b203e019c2be801104ce0a0c06580af0455002e02d803f039e002c10c81cf0c8218ec82a905708463fac06a81cf20ae3f840e7902f0196407c03389348053073c81d400b82ee0a6c16e81cf02e6006427d804b001600a408b806d0c1a18ec348834100b2354a036c0d9039e02e2014c019053205dc14d82dd039e455c08f80548017012c06c829b039e00a4005837b017100a608b804b02e6006406c80110532021414d82dd007e073c98e8029025e03e40ba80ef223243bc348924304c204140988cbe805303640b9801105ba016c03d81cf03063d940368175050a1b14366808b01260f841ef82170c6600a41c688f081170044119823109960b54090406d82e63d9400884c108ee07f4090404b82e6006427d8011010e037c14c808502ee0a6c16e805b055a02b408b93ff00da04dc0978175280e112c228827300d20c4c02582c902961eac3d9828d085619a42108889095a51d4509800d188901b614d817305320b74036848f011502b60088087053605dc156800b016202b2005c01101be08cc118808505ba016c03d81cf00160cfc242818309821144366812104e6053421f81db079618cc1c640b1802205cc00c80d9007e073c24b811f04760504211914522d60cec31d80c4815b0a6c14c817705ba05cc02a407b8022073c0a8814f0306392a02dc0c7028e01dc01f81cf04321bdc02d8ee5044203241f180010d9e45b4058914480b7031c0e7807704321bdc01f805b002202b4000950b13d201ec3c1878125de4ca40088173027a118c19281770a324bb2056c1cf00ee099c14180cb2a1602b2065c1cf13d102b60e780ad168a47ca064c267039e453c000950b03664514056c05b015a0042063c077039e038c0e7814722ae073c94d8149223102b69ea8884807f073c01f904d01c6051c0a491652536449a01fc1cf0192498401f92670dc215b40089215000206d42a68f2d10b24bbc33c80c6807f073c064926100220f2c068926501a6091c06586e926e225348938001007e02b2069c1cf01a2499432b801101920f2c2b286e50d1903460e780c924c21b8c2a48011242a479c9b881af1e5a215c31887db01b24372064c1cf0002032c00883c7039e48548f381a70191032e0e792368193073c00883cb24a2021c37b80cb224e032422d942924c903260e780010022494406492148197073c000801124a2485422e80c9816a07a4063c0df212d02fe2aa8336817b18ec8cc80ec809b055402640b981da02e491b80ef248102e610480f1247102b62a680c6812315f42bc91f2810703b46e04079863e0804a06404989f60162018c41d01d9009e48a8010803b332c6998abd0ef60a3200cc29902ee007400c828c803b007418180bc803b0b74582801984460a6c16e8177157a032c05e4015801a06943b689d904f2045406f82f680270694006811523360ab410c80130d8a1b0c1408083047a014c00a4013801a14ac0d2815f06c2045410c919b055a14cc7d194df0106004ca0f92db002a01cc0f64013845e0bbc0e3400d801a0074008824d043200c4009800d003a0044126821901c6157c0d280ad0b7a15a449183e513d2009c041834310424ca4192801900f2019c8124027809206cc2584019882e0c42009c00d02ee0074008824d0432038c1b0855f034a02b40488013055a08e42de88ed124605cc05c80190352009c33380c9026e020c02340b9801a0074008824d0432038c2af80ad02ee06941658251124616f40098531030102be82d8467209902b605680108123069404840ad8536003400e81cf04321674071855f02b60fdc1b080ad053251240148063045e18ec11885d510d25374a2340ad801a0a6c0d2817701230abc3b64049a01e069c80e40238596516a009c00d003a09340248023240a40a48fe801323fd008e011826e8093003400e824d034a248a011c02311ae05b403c80672031008e82081ad23bd004e02d83e5031d00360b98023001a0a6c16e8299009205dc009808b892e022a009c0130bce1082024c049001a01b614d829902ee0b7402ac05501c2179c0694055824e34b46f08de31406046c6ef40138d4e1022006c049002200740e7800d07960d7c011807f026a01b4056813d0276015407c8177002618bc04882510105004e1178013004e1c1416584cb07ba197a013c329004d02b600e80230022073c006806d0122074c349848f0106049c6db8c6104a21ca46f8409187ca02b2036c023009201b46ee8dc115d631a40838801044a1eac69d879f04b6093a041c497091e37b2036c17702f6123c0414013a44648ac90d8787219d003600880230092004c0d28279039e037c205832f264e12ec1ee85a1012207540bf801d07ca02bc19e818101b2) (q (ReplayFast.packedGroup 6 0x29c0e3833f280e4eac156931d25a2276400380dc804705dc08f8e210d22052c944842b05be4c6200fc0ed003e00442db80d5012e05cc00c84fb07ca0eec000834310561e241af859d04da0f1c0bb81cf04620a6431d80bd00d2042428f8023006202ec20c9051006a486a011c173003200840b487ab25121e7c3f9832d05360b740bb8173073600ac228800c803f05cc00c80ed09f605cc0088019053200840e783c701ce02cc00f402185360b740bb830f0602354c2f38d36803f0a640bb806902e600640b492890fe6007c196828c803f1eac14c817700d2007c444879f02e6006414d82dd02ee3e643df8d371a661b7c4df401fa5121fcc0b9884d0031002e2ad83c103aa05d2004cea500a9001e10d825326da39a49b14001839e016c005903b039e016c00580011fc203547f5902f001200fc0088021000e407c0d28201003d00860e7800b01c6016c0008fe1009e0884010803f0012401423480828043537419f4001839e000402d800b039e038c014802120b240bc01f8009002200ec0f485570046001c802822100ca11a4185880d25de064c123808300a2044a003c00b000e05dc02586f70559008e005800702ee002402d803f005a0042010c1cf000200ec0e7800b00b640bc0038177001200fc00881e90042008c016c5b9034a00440e7901f037a15f40338045063e099c40682a925de091c0c54023839e016c005902f000e407c101942f20ad00860e7800b0012016c01f8011203e27a400fc57d00ce0dca005c0df01b2004401f8009039e002c843906120fe01842be831f102a51141e48846801703640088007078e021c01f8009039e007c86c90c3007a15f4033831f101a4b3400590e5285e086c4b980ed18a9007e00881cf00c2007c18f830b0aea15f4048846323de1bac31d81152021007e0468011039e203440792cd271a030c4b9942f00420804906801f2449008600881cf23c647c400fc03d0017116c05f4007807e00240e7821901b2037c00f8011039e001c843909b20c215bc030831f20fe20540d79445108d001e00881cf000e487c8708061011a47ac2be8078800f00440e7856f00163d348658061011a0c7c8e5880d101e4bbc9c680c30002253401d854d107e01140c880070821002e0e7800b036a0002005c011039e000433c854d0015007e0e7821901be05dc004803f0002004403284690616203497781cf003e048c1908679211d007e0a2801100ca11a4185880d25de008404393c1003d00860e79109225619e4835401f80220194234830b039e2534409885d101a4bbc0e7801f0042487c42a9224804319e4016401fa136215484f400b8ade1ed4977932910b20c4424b8f2c8013007c0108123039e06dc004803f0022036406f800b00ca11a48ed90d3211e02b42be808d023a21e2005c01f0042048c004800b007e00440e790a9228a0184211857d108e45ac3e38813064a118c0b5872b00be4f9a010c009003e00fc00881cf004201fc30c91ff23b644642be806702e6036406f90d3211e211c100808d00721f1c0a9881301d22204192402180b6007c0144009803e00240e780208013002402d801f007e073c000802901b2037c0fc802303a2094c0fa4023839e1ef48ff81a7136d00260bb801f0016016c01f81cf00461c7c81d800901b203ba004c1a5039e490495a800d00420024a1a40238046002c6a7802584a2352c2508d308047007c00581cf23fe089c601825117fe12845f5401f839e007c000893f039e007c10c80d902ee05cc01180250022021c005802f0086045c10d860d009213e4348890114cd012653b80491695010e0b5848516d900be0e7862f12e62ca2011c1cf003e086402d807b001600441e588f9010e094412a82af055a08e40128023063a037c165870500fe010c17981f9252e00bc02680f90491010e0e78001003e086400580110796021c1288255055a05cc012802301be08cc13a806926e60b64021894b039e1034a0382b315060c04752886c80870d44008835f0aca078c1eb804304b209a41be83228087073c910926b24e60fc40da86e316fd009600881cf003e0864043800b007e1bb40bb82ad04ce0a0c012872b01b200fc00881cf136e25cc2be806703461f1c409832508d20504211916a804b004404386ed055a0a040b98267039e253406c805327ce26dc4b9806714ca2cbc59590710159007e0e78001004a004403686f7010e002c00f804305060ab412a8f3e8087002c0368025003e022c00883c7010a00fc0e78043241a489c15c845d08b644249fd9224808700fc0128067002201b437b8087034e5064056401f807e019c008857d01160c9440a94450dee0f1c04381cf00861a4c2428093057248348ae81a7003d024e0e784a116de069c437899f1a79010e045803f00ce004437b83c7010e073c02184a1012a50840498267015a069c906845b244902560e7848509ca489a021c067002215f4192880d259a0f1c0e78043012a496a021c067002215f4192880d259a0f1c04381cf0f0a15140498267015a069c9068043066d024e00886f70739022e00886f7078e021c01f81cf091e11a4233808b02d608ec8ae8785034e156c05a81eb22d1022e24b848f08c6022c0088087039e0a0c91381a716d1009603686f7001600fc0e7802501260002012c0110dee021c08a8085039e) (ReplayFast.packedGroup 6 0x1b74473801c800f05dc0028299051a0b747a38d370002000c0bb800505320a347a3893312e234546618a130fae30b42c88bb0800b00140bb8d31091e00140bb802504620014001800102ee13bc6938d3b1a9e13741eb86b10f3a1dac5db8017120500160008003060213bc2908315000a3e743b58beb0c46025c29280ff002e122a002c2c5000700140038173024e000c26c8107089a094457f4007803e000c0b9812709b2000400b800509de51644ea827515fd00160b98018800705cc0bb8019157500060bb81730006001455b800302ee000414688b9000d0016001817700020a3400385d7000a258c3ee4005800a000c0bb82dd053600246a084971aa5002614d8005000605dc000828d061e00242468d3280130014001817700020a347a390711a590016002800302ee000414680070bae004472e88910666221c9448ecb0fba03fc04b86dd1a4213ec400931b185a330c07e80cc800b000c0bb8001051a001c2eb8e5d11220ccc0b986dd156d0006001800702ee05cc2f98abb00120044002828b000e17cc00b800302ee002c4998d2719922edc69880e513f20dfc3ce82a10001002e004817704ea000c2508d368013001c2f9870b00061242002c0070be6000c0bb8d3b092e000c0bb848f051634ca001c00304ea001c2f9817300460b7c0bb8301081204cc27e89011b6e08443068e5b0166086c6304003800e175c00182dd04a2007c18092a10019000e00180070bae001416f817702e6011c752806b11622bfa002c00305be05dc0b9829b00120062001c00501be000a002c0070bae05dc0b980050eb6002c0078027053a1cdc37387dd001b10246f7400b800a002c0068012800b0bbc00386410009004e00385d70029002e00882ef000e05dc0b981cf0a561c1c228815501c601bc1c086410eb607540ec86f10731000e00882ef000e175c001822f02ee021c04280130eb6008418684c10016005400681c71f0a0a9c4ec40218022021c17780070bae0ef43f3800d002b2d9c1f38b7c8027004404382ef000e175c001822f02e60064180801307ea04b4299800d08124a845b5401382e6004400c8301010e001c06c80ed0c8218dc14d808505de0b7c2eb8003045e05dc0e794bb00c6071c15689d904364a8472d8b2c800b001c2eb80030022073c03791c3000a0282007c2a3004d001e008801306c2001c117817702e6073c007802109b20054762840d0a360bd41ea8abb1a4e13ec2478d3b00561e744fc8028805705dc0b98abb25121ac498d8d4f05a63322014c1770f3a1b7414680170516128409f4015800e004c0078021020e00a426c809702b21e7494480d501be00441af817702e6073c55d8d4f14024bd469d811706ee09b400a402989b2025c0ac87a7112605dc1288275051a01a4a3a8d4a8043003c00381771a610056177801101be0fdc03a82e2801f05cc00a800702ee003c1288021008d005616f8ea5019d003e0038015004209d400f800f06020c5420484151bdd008600381730042008e093859915fd008617782df0022004c1b0800702ee073c18094e5026610243f984fd252a126c3c782c919da1a4c17a94dd022e0084242400f848e001c16f81770eb6007c18094e5001e10243f980a925121a2a00fc1730965003e16f830129ca10243f987f5141a37bc5f58ded25121e7c37d820f0cca4a846db816507fe3e240f281671d4e027404c80eb001e1dba00ac1730ad60df40194013800e05cc00881cf08c2025c06f80e3002a004c963801f297a4efc0398245052a008c04480290065008e0bb817a803f05dc11781cf24f2004423080df0a6a00540c3800700264b1c3ad806f0b3e02ac04b832b099224940e38379047e045c3318023003d00a601b8058804705dc0b981070416049a00fc17702e63abc146808102ad004e11781cf24f2004423080df0a6a00540c3806f01c602ac06a809706560f7c47b800702ee05cc00f83810746244400985bd0c12057401182ad01fe528412985cd02ad008e0bb85bd055a46da00fc1cf0022118406f806f01c6001c0bb94bd277e01cc0478013038900560e7801108c2037c03780e307ca05dc0888015003e0084a5e8073011e0abc122402180220e0407e819c803f04440e78177054e1db4a8d80d714a2154488c8ff3014643ea00ac1cf0022118406f806f0156044406a832b099224941179279000e05dc2cf92c7002a071c154951b01ae1cdc88c82c31fe500560e78011258e01bc17f859f022214d4071817702e652f403981bd05521cdc00f8867021a066400a401f848205cc12481ed256a005603e827c800f0a6400a800702ee01a40088461012e0a6c16e8173003200240154015839e001c0bb80690022118405580d501be0cac26480ed124a0a6c16e822f02e60064037863b004213ec2db8057038e086c15680150cd2029472d8b18800f08bc0b98011039e0d7c00f86490c1a08c414c80190042001c1b78587077a09b4011838101da04d40e184fb08a2132c28f83d501ce02cc214402382e60064010829b05ba05dc0e7807101ce025c0158069115a0cb407087f51eaa3782003c01f053205cc00c81cf0c92183410c807701da13ec003802105360b740bb817300460152003c1cf003e0864008822f01be146c0c182f5081a01fc060823101b2021c14c864906be0d8414d82dd02ee))) (q (ReplayFast.packedGroup 2 0x1c99787f32512002c97a81190602102416f800505ba1fd4020811b0f3e172c6cb810309ba2294257805c8017000c0038001265e1fd41808409000a0b746cc82990ed237dc61c8bf08013001c002829b00023e745f6876b1b29001e002829b05ba000c000817702e60a6414680071aa60e4469980ed0842) (q (ReplayFast.packedGroup 1 0x13b43158409265e13744528df31bea28543f9844d013e13f448081e70036040410880b701d9002600580070006005c16280088017001414c80010006) (ReplayFast.packedGroup 0 0x180070602001414d82dd000205dc0b9800b0012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35648 : (runProg 6 (evenMask 217) (s35648,get4 s35648 0) p35648).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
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
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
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
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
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
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4225 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4393 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4609 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 59] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4669 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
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
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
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
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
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
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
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
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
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
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6263 := (m.poolC false [10, 39] [60] 0 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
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
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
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
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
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
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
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
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  intro h12 h14 h28 h44 h56 h64 h72 h76 h80 h82 h83 h88 h103 h106 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u108 := (R u44 Z2242 44)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s35648 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3633,Z6769,(R u1 Z3 1)⟩,⟨Z1154,(R Z4648 u103 103),(R (R Z7637 u28 28) u88 88),Z1154⟩,⟨Z1967,(R Z5504 u56 56),Z1967,Z1967⟩,⟨Z2781,(R Z5857 u56 56),Z2781,Z2781⟩⟩,⟨⟨Z177,Z3861,(R Z6965 u83 83),Z177⟩,⟨Z1393,Z5217,Z1393,Z1393⟩,⟨(R Z2237 u108 108),Z5586,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z2985,Z6080,Z2985,Z2985⟩⟩,⟨⟨(R u14 (R u12 Z460 12) 14),Z4313,(R Z7221 u83 83),(R u14 (R u12 Z460 12) 14)⟩,⟨(R u29 Z1556 29),Z5310,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2411 109),Z5705,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z6367 u82 82),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4527 u106 106),(R (R Z7498 u82 82) u83 83),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1800,Z5416,Z1800,Z1800⟩,⟨(R u113 Z2603 113),Z5788,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3351,Z6538,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3689,(R Z6812 u83 83),(R u65 Z27 65)⟩,⟨Z1202,(R Z4669 u106 106),(R Z7662 u88 88),Z1202⟩,⟨Z1993,Z5527,Z1993,Z1993⟩,⟨Z2820,(R Z5899 u82 82),Z2820,Z2820⟩⟩,⟨⟨(R u14 Z267 14),Z3886,(R Z7039 u82 82),(R u14 Z267 14)⟩,⟨Z1452,(R Z5243 u56 56),Z1452,Z1452⟩,⟨(R u44 (R u12 Z2258 12) 44),(R Z5632 u106 106),(R u44 (R u12 Z2258 12) 44),(R u44 (R u12 Z2258 12) 44)⟩,⟨Z3011,Z6130,Z3011,Z3011⟩⟩,⟨⟨(R u12 Z522 12),(R Z4356 u56 56),Z7251,(R u12 Z522 12)⟩,⟨(R u93 Z1594 93),(R Z5332 u103 103),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2497 49),(R (R Z5725 u103 103) u106 106),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨(R Z3232 u64 64),(R Z6410 u83 83),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z960,Z4551,(R Z7523 u82 82),Z960⟩,⟨(R u44 Z1827 44),Z5449,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2662,Z5808,Z2662,Z2662⟩,⟨Z3454,Z6590,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3756,(R Z6835 u28 28),(R u1 Z44 1)⟩,⟨(R u93 Z1293 93),Z4702,(R Z7708 u28 28),(R u93 Z1293 93)⟩,⟨(R u72 Z2069 72),(R Z5547 u56 56),(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨(R u128 Z2877 128),(R Z5988 u28 28),(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨(R Z322 u8 8),(R Z4226 u106 106),(R (R Z7095 u83 83) u88 88),(R Z322 u8 8)⟩,⟨(R u93 Z1487 93),Z5272,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2322 109),Z5653,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3037,(R Z6191 u28 28),Z3037,Z3037⟩⟩,⟨⟨(R Z563 u76 76),(R Z4408 u56 56),(R (R Z7321 u28 28) u83 83),(R Z563 u76 76)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5365 u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2519 113),Z5742,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R u128 Z3299 128),(R (R Z6452 u28 28) u88 88),(R u128 Z3299 128),(R u128 Z3299 128)⟩⟩,⟨⟨(R (R (R Z1038 u82 82) u83 83) u88 88),Z4584,(R Z7554 u82 82),(R (R (R Z1038 u82 82) u83 83) u88 88)⟩,⟨Z1854,(R Z5465 u103 103),Z1854,Z1854⟩,⟨Z2678,(R (R Z5824 u56 56) u103 103),Z2678,Z2678⟩,⟨Z3500,Z6664,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3813,Z6893,(R u1 Z101 1)⟩,⟨(R Z1357 u82 82),Z4732,Z7770,(R Z1357 u82 82)⟩,⟨Z2156,(R (R Z5568 u56 56) u106 106),Z2156,Z2156⟩,⟨Z2942,Z6034,Z2942,Z2942⟩⟩,⟨⟨(R u72 Z392 72),Z4258,Z7146,(R u72 Z392 72)⟩,⟨(R u29 Z1504 29),(R Z5293 u106 106),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2357 109),(R Z5682 u103 103),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u44 Z3060 44),Z6258,(R u44 Z3060 44),(R u44 Z3060 44)⟩⟩,⟨⟨Z724,Z4467,Z7358,Z724⟩,⟨Z1751,Z5385,Z1751,Z1751⟩,⟨(R u113 Z2553 113),(R Z5768 u106 106),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨(R u128 Z3315 128),(R Z6486 u88 88),(R u128 Z3315 128),(R u128 Z3315 128)⟩⟩,⟨⟨Z1096,(R (R Z4622 u103 103) u106 106),(R Z7588 u83 83),Z1096⟩,⟨(R u109 Z1917 109),(R (R Z5484 u56 56) u103 103),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2754,(R Z5841 u106 106),Z2754,Z2754⟩,⟨Z3566,Z6723,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3641,(R (R Z6794 u82 82) u88 88),(R u1 Z8 1)⟩,⟨Z1161,(R Z4655 u106 106),(R (R Z7641 u28 28) u88 88),Z1161⟩,⟨Z1972,Z5508,Z1972,Z1972⟩,⟨Z2785,Z5861,Z2785,Z2785⟩⟩,⟨⟨(R Z191 u76 76),Z3874,(R Z6976 u88 88),(R Z191 u76 76)⟩,⟨(R Z1408 u83 83),Z5224,(R Z1408 u83 83),(R Z1408 u83 83)⟩,⟨Z2241,Z5603,Z2241,Z2241⟩,⟨Z2994,Z6088,Z2994,Z2994⟩⟩,⟨⟨(R u12 Z475 12),Z4322,(R Z7230 u88 88),(R u12 Z475 12)⟩,⟨(R u29 Z1566 29),Z5314,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2424 109),Z5712,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6382 u82 82),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z894,Z4534,(R (R Z7503 u82 82) u88 88),Z894⟩,⟨(R Z1814 u103 103),Z5425,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2615 113),(R Z5793 u103 103),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3359,Z6550,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3694,(R (R Z6818 u28 28) u88 88),(R u65 Z31 65)⟩,⟨(R Z1222 u8 8),(R Z4678 u56 56),(R Z7673 u88 88),(R Z1222 u8 8)⟩,⟨Z2003,Z5531,Z2003,Z2003⟩,⟨(R Z2834 u103 103),Z5956,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R u72 Z285 72),Z4194,Z7060,(R u72 Z285 72)⟩,⟨(R Z1462 u76 76),Z5248,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u44 Z2263 44),(R Z5637 u106 106),(R u44 Z2263 44),(R u44 Z2263 44)⟩,⟨Z3017,Z6140,Z3017,Z3017⟩⟩,⟨⟨Z538,Z4377,Z7262,Z538⟩,⟨(R (R Z1627 u16 16) u28 28),(R Z5336 u56 56),(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨(R u113 Z2507 113),(R Z5729 u103 103),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3237,(R Z6418 u83 83),Z3237,Z3237⟩⟩,⟨⟨Z992,(R Z4559 u103 103),(R Z7533 u82 82),Z992⟩,⟨Z1831,Z5453,Z1831,Z1831⟩,⟨Z2666,(R Z5812 u56 56),Z2666,Z2666⟩,⟨Z3460,Z6608,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3763,Z6845,(R u65 Z63 65)⟩,⟨Z1316,Z4707,(R Z7721 u28 28),Z1316⟩,⟨(R u72 Z2075 72),(R Z5555 u56 56),(R u72 Z2075 72),(R u72 Z2075 72)⟩,⟨(R Z2889 u88 88),Z5996,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R u72 Z329 72),Z4235,(R (R Z7107 u28 28) u88 88),(R u72 Z329 72)⟩,⟨(R u93 Z1491 93),Z5276,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2326 109),(R Z5659 u56 56),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3043,Z6198,Z3043,Z3043⟩⟩,⟨⟨(R u44 (R u12 Z580 12) 44),Z4422,(R (R Z7332 u28 28) u88 88),(R u44 (R u12 Z580 12) 44)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5370,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2524 49),Z5746,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u128 Z3303 128),(R Z6460 u88 88),(R u128 Z3303 128),(R u128 Z3303 128)⟩⟩,⟨⟨Z1042,(R Z4594 u106 106),(R (R Z7569 u83 83) u88 88),Z1042⟩,⟨Z1863,(R Z5469 u56 56),Z1863,Z1863⟩,⟨(R u49 Z2682 49),(R Z5829 u103 103),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3506,Z6676,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3823,Z6907,(R u65 Z115 65)⟩,⟨Z1374,Z5198,Z7783,Z1374⟩,⟨(R u44 Z2198 44),(R Z5573 u56 56),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z2957,(R Z6050 u83 83),Z2957,Z2957⟩⟩,⟨⟨Z406,Z4270,(R Z7177 u28 28),Z406⟩,⟨(R u29 (R u14 Z1508 14) 29),(R Z5297 u106 106),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨Z2382,(R Z5686 u103 103),Z2382,Z2382⟩,⟨Z3082,Z6274,Z3082,Z3082⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R Z4486 u106 106),Z7372,(R (R Z748 u13 13) u16 16)⟩,⟨Z1761,(R Z5400 u106 106),Z1761,Z1761⟩,⟨Z2575,(R Z5772 u106 106),Z2575,Z2575⟩,⟨Z3319,(R Z6500 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z1107,(R Z4628 u103 103),(R Z7599 u83 83),Z1107⟩,⟨Z1936,(R Z5489 u106 106),Z1936,Z1936⟩,⟨Z2768,(R Z5845 u106 106),Z2768,Z2768⟩,⟨Z3589,Z6738,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3647,(R Z6798 u82 82),(R u65 Z19 65)⟩,⟨Z1169,(R (R Z4659 u56 56) u106 106),(R Z7648 u88 88),Z1169⟩,⟨Z1976,Z5516,Z1976,Z1976⟩,⟨Z2802,Z5866,Z2802,Z2802⟩⟩,⟨⟨(R u65 Z226 65),Z3878,(R Z6987 u28 28),(R u65 Z226 65)⟩,⟨(R Z1412 u83 83),(R Z5231 u56 56),(R Z1412 u83 83),(R Z1412 u83 83)⟩,⟨(R u44 Z2248 44),(R Z5617 u103 103),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R Z2998 u106 106),Z6106,(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u106 106),Z4336,(R Z7235 u88 88),(R (R (R Z508 u76 76) u78 78) u106 106)⟩,⟨(R u93 Z1580 93),(R Z5320 u106 106),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u128 (R u80 Z2471 80) 128),Z5716,(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩,⟨Z3183,(R Z6390 u82 82),Z3183,Z3183⟩⟩,⟨⟨Z907,(R Z4539 u56 56),(R (R Z7508 u82 82) u88 88),Z907⟩,⟨Z1819,Z5430,Z1819,Z1819⟩,⟨(R Z2650 u56 56),(R Z5797 u106 106),(R Z2650 u56 56),(R Z2650 u56 56)⟩,⟨Z3384,Z6570,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3706,(R Z6823 u88 88),(R u1 Z36 1)⟩,⟨(R u29 Z1255 29),Z4688,(R Z7689 u28 28),(R u29 Z1255 29)⟩,⟨Z2035,(R Z5538 u56 56),Z2035,Z2035⟩,⟨(R Z2838 u103 103),Z5966,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R Z298 u78 78),Z4206,(R Z7085 u82 82),(R Z298 u78 78)⟩,⟨(R u29 Z1468 29),(R Z5254 u56 56),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2314 109),(R Z5643 u56 56),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3026,Z6156,Z3026,Z3026⟩⟩,⟨⟨Z555,Z4383,(R (R Z7307 u82 82) u83 83),Z555⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z5342,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2511 113),(R (R Z5734 u56 56) u106 106),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R u128 Z3291 128),(R Z6430 u83 83),(R u128 Z3291 128),(R u128 Z3291 128)⟩⟩,⟨⟨Z999,Z4565,(R Z7537 u82 82),Z999⟩,⟨(R u44 Z1835 44),(R Z5457 u106 106),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2670,Z5816,Z2670,Z2670⟩,⟨Z3465,Z6616,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3771,Z6852,(R u65 Z70 65)⟩,⟨(R Z1333 u28 28),(R Z4716 u56 56),Z7733,(R Z1333 u28 28)⟩,⟨(R u109 Z2121 109),(R (R Z5559 u103 103) u106 106),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u49 Z2902 49),Z6008,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z352 u103 103),Z4243,(R Z7119 u28 28),(R Z352 u103 103)⟩,⟨(R u93 Z1495 93),Z5282,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2332 45),Z5667,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3047,Z6218,Z3047,Z3047⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4445,(R Z7337 u88 88),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1712,Z5376,Z1712,Z1712⟩,⟨(R u49 Z2528 49),Z5750,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R u128 Z3307 128),(R Z6470 u88 88),(R u128 Z3307 128),(R u128 Z3307 128)⟩⟩,⟨⟨(R u93 Z1070 93),Z4604,(R (R Z7574 u83 83) u88 88),(R u93 Z1070 93)⟩,⟨(R Z1869 u108 108),(R Z5474 u106 106),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u113 Z2719 113),(R (R Z5833 u56 56) u103 103),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3536,Z6692,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3845,(R (R Z6946 u82 82) u83 83),(R u65 Z127 65)⟩,⟨Z1380,(R Z5204 u56 56),Z7806,Z1380⟩,⟨Z2209,Z5578,Z2209,Z2209⟩,⟨Z2964,(R Z6058 u28 28),Z2964,Z2964⟩⟩,⟨⟨(R u65 Z434 65),(R Z4282 u103 103),(R (R Z7203 u82 82) u88 88),(R u65 Z434 65)⟩,⟨(R u93 Z1528 93),Z5302,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2386 45),(R Z5692 u106 106),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u128 Z3089 128),(R (R Z6352 u82 82) u83 83),(R u128 Z3089 128),(R u128 Z3089 128)⟩⟩,⟨⟨Z776,Z4502,(R (R (R Z7489 u82 82) u83 83) u88 88),Z776⟩,⟨Z1770,Z5406,Z1770,Z1770⟩,⟨(R u49 Z2579 49),Z5776,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3325,(R Z6516 u28 28),Z3325,Z3325⟩⟩,⟨⟨Z1114,(R (R Z4636 u56 56) u103 103),(R Z7609 u83 83),Z1114⟩,⟨Z1945,(R Z5493 u106 106),Z1945,Z1945⟩,⟨Z2773,(R (R Z5849 u56 56) u106 106),Z2773,Z2773⟩,⟨Z3613,(R Z6752 u88 88),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3675,(R (R Z6807 u28 28) u83 83),(R u65 Z23 65)⟩,⟨(R (R Z1196 u83 83) u88 88),(R Z4663 u106 106),(R Z7655 u88 88),(R (R Z1196 u83 83) u88 88)⟩,⟨Z1984,Z5523,Z1984,Z1984⟩,⟨(R Z2809 u56 56),(R Z5870 u56 56),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R u14 Z255 14),Z3882,Z7004,(R u14 Z255 14)⟩,⟨Z1444,Z5238,Z1444,Z1444⟩,⟨(R u44 Z2253 44),(R Z5626 u103 103),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3004,(R Z6122 u88 88),Z3004,Z3004⟩⟩,⟨⟨(R u12 Z513 12),Z4346,(R Z7240 u28 28),(R u12 Z513 12)⟩,⟨(R u93 Z1590 93),Z5328,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2490 49),(R Z5721 u56 56),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u128 Z3198 128),(R (R Z6402 u83 83) u88 88),(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩,⟨⟨Z954,Z4546,(R (R Z7514 u28 28) u82 82),Z954⟩,⟨(R u44 Z1823 44),Z5438,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R Z2654 u56 56),(R Z5801 u106 106),(R Z2654 u56 56),(R Z2654 u56 56)⟩,⟨Z3433,Z6582,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3735,(R Z6830 u28 28),(R u1 Z40 1)⟩,⟨(R u93 Z1281 93),(R Z4696 u56 56),(R Z7701 u28 28),(R u93 Z1281 93)⟩,⟨(R (R Z2055 u8 8) u56 56),Z5542,(R (R Z2055 u8 8) u56 56),(R (R Z2055 u8 8) u56 56)⟩,⟨Z2869,(R Z5980 u83 83),Z2869,Z2869⟩⟩,⟨⟨Z317,Z4216,(R Z7090 u82 82),Z317⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5262,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u109 Z2318 109),(R Z5647 u56 56),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3032,(R Z6182 u83 83),Z3032,Z3032⟩⟩,⟨⟨(R Z559 u76 76),(R Z4392 u103 103),(R Z7312 u82 82),(R Z559 u76 76)⟩,⟨(R u128 Z1645 128),Z5353,(R u128 Z1645 128),(R u128 Z1645 128)⟩,⟨(R u113 Z2515 113),Z5738,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R u128 Z3295 128),(R Z6438 u83 83),(R u128 Z3295 128),(R u128 Z3295 128)⟩⟩,⟨⟨Z1008,(R Z4574 u56 56),(R Z7543 u82 82),Z1008⟩,⟨Z1845,Z5461,Z1845,Z1845⟩,⟨Z2674,(R (R Z5820 u103 103) u106 106),Z2674,Z2674⟩,⟨Z3491,Z6654,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3794,Z6860,(R u1 Z91 1)⟩,⟨Z1349,Z4726,Z7745,Z1349⟩,⟨Z2146,(R Z5564 u103 103),Z2146,Z2146⟩,⟨(R u113 Z2927 113),Z6016,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z4251,Z7129,(R u80 (R u72 Z384 72) 80)⟩,⟨Z1500,(R Z5287 u103 103),Z1500,Z1500⟩,⟨(R u45 (R u14 Z2336 14) 45),Z5677,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3051,(R Z6246 u88 88),Z3051,Z3051⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),(R Z4454 u56 56),(R Z7351 u28 28),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨Z1735,Z5380,Z1735,Z1735⟩,⟨(R u49 Z2532 49),(R Z5757 u56 56),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨(R u128 Z3311 128),(R Z6478 u88 88),(R u128 Z3311 128),(R u128 Z3311 128)⟩⟩,⟨⟨(R u93 Z1083 93),Z4612,(R (R Z7579 u28 28) u83 83),(R u93 Z1083 93)⟩,⟨(R u45 Z1885 45),Z5479,(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨Z2742,(R Z5837 u103 103),Z2742,Z2742⟩,⟨Z3547,Z6714,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u12 Z149 12),Z3854,(R Z6950 u82 82),(R u12 Z149 12)⟩,⟨(R Z1384 u28 28),Z5208,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨Z2232,(R Z5582 u56 56),Z2232,Z2232⟩,⟨Z2973,Z6068,Z2973,Z2973⟩⟩,⟨⟨(R u65 Z447 65),(R Z4298 u56 56),(R (R Z7215 u83 83) u88 88),(R u65 Z447 65)⟩,⟨(R Z1552 u78 78),Z5306,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u45 Z2396 45),Z5699,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3105,(R (R Z6360 u28 28) u82 82),Z3105,Z3105⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u78 78) 80),Z4514,(R (R Z7493 u82 82) u83 83),(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,⟨Z1788,Z5411,Z1788,Z1788⟩,⟨(R u49 Z2589 49),Z5782,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3334,(R Z6526 u28 28),Z3334,Z3334⟩⟩,⟨⟨(R (R Z1144 u82 82) u88 88),(R Z4640 u103 103),(R Z7621 u83 83),(R (R Z1144 u82 82) u88 88)⟩,⟨Z1962,Z5500,Z1962,Z1962⟩,⟨Z2777,(R Z5853 u56 56),Z2777,Z2777⟩,⟨Z3618,Z6756,Z3618,Z3618⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3635,Z6770,(R u1 Z4 1)⟩,⟨Z1155,(R Z4649 u106 106),(R (R Z7638 u28 28) u88 88),Z1155⟩,⟨Z1968,(R Z5505 u56 56),Z1968,Z1968⟩,⟨Z2782,(R Z5858 u56 56),Z2782,Z2782⟩⟩,⟨⟨(R u72 Z179 72),Z3866,(R (R Z6971 u28 28) u88 88),(R u72 Z179 72)⟩,⟨Z1396,(R Z5218 u56 56),Z1396,Z1396⟩,⟨(R Z2238 u108 108),Z5593,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z2987,Z6082,Z2987,Z2987⟩⟩,⟨⟨(R u14 (R u12 Z470 12) 14),Z4314,(R (R Z7227 u28 28) u88 88),(R u14 (R u12 Z470 12) 14)⟩,⟨(R u29 Z1557 29),Z5311,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2412 109),Z5706,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6368 u82 82),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4528 u106 106),(R (R Z7499 u82 82) u83 83),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1801,Z5421,Z1801,Z1801⟩,⟨(R u113 Z2604 113),(R (R Z5789 u103 103) u106 106),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3352,Z6540,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3690,(R Z6813 u83 83),(R u65 Z28 65)⟩,⟨Z1203,(R Z4670 u106 106),(R Z7663 u88 88),Z1203⟩,⟨Z1996,(R Z5528 u56 56),Z1996,Z1996⟩,⟨Z2822,Z5915,Z2822,Z2822⟩⟩,⟨⟨(R Z270 u8 8),(R Z3946 u106 106),(R Z7042 u28 28),(R Z270 u8 8)⟩,⟨Z1454,Z5244,Z1454,Z1454⟩,⟨(R u44 (R u12 Z2260 12) 44),(R Z5633 u106 106),(R u44 (R u12 Z2260 12) 44),(R u44 (R u12 Z2260 12) 44)⟩,⟨Z3012,Z6132,Z3012,Z3012⟩⟩,⟨⟨Z524,Z4358,Z7252,Z524⟩,⟨(R u93 Z1595 93),(R Z5333 u106 106),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2498 49),(R Z5726 u103 103),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨(R Z3233 u64 64),(R Z6412 u83 83),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z962,Z4554,(R Z7525 u82 82),Z962⟩,⟨Z1828,(R Z5450 u56 56),Z1828,Z1828⟩,⟨Z2663,Z5809,Z2663,Z2663⟩,⟨Z3455,Z6594,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3758,Z6839,(R u1 Z45 1)⟩,⟨(R u93 Z1299 93),Z4703,(R Z7709 u28 28),(R u93 Z1299 93)⟩,⟨(R u72 Z2071 72),(R Z5551 u103 103),(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨Z2878,Z5990,Z2878,Z2878⟩⟩,⟨⟨(R Z323 u8 8),(R Z4227 u106 106),(R Z7099 u83 83),(R Z323 u8 8)⟩,⟨(R u93 Z1488 93),(R Z5273 u56 56),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2323 109),(R Z5656 u106 106),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3038,(R Z6192 u28 28),Z3038,Z3038⟩⟩,⟨⟨Z564,Z4410,(R Z7322 u83 83),Z564⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5366 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2521 113),(R Z5743 u56 56),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R u128 Z3300 128),(R Z6454 u88 88),(R u128 Z3300 128),(R u128 Z3300 128)⟩⟩,⟨⟨(R (R Z1039 u82 82) u83 83),Z4586,(R Z7562 u82 82),(R (R Z1039 u82 82) u83 83)⟩,⟨Z1856,(R Z5466 u106 106),Z1856,Z1856⟩,⟨Z2679,(R Z5825 u103 103),Z2679,Z2679⟩,⟨Z3501,Z6666,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3816,Z6901,(R u1 Z102 1)⟩,⟨(R Z1358 u82 82),Z5193,Z7772,(R Z1358 u82 82)⟩,⟨Z2189,(R Z5569 u106 106),Z2189,Z2189⟩,⟨Z2946,Z6038,Z2946,Z2946⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),Z4259,Z7148,(R u80 (R u72 Z394 72) 80)⟩,⟨(R u29 Z1505 29),(R (R Z5294 u56 56) u106 106),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2358 109),(R (R Z5683 u56 56) u103 103),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u44 Z3066 44),Z6262,(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z4470,Z7360,(R (R Z745 u13 13) u16 16)⟩,⟨Z1757,(R (R Z5393 u56 56) u103 103),Z1757,Z1757⟩,⟨(R u113 Z2554 113),(R Z5769 u106 106),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨(R u128 Z3316 128),(R Z6488 u88 88),(R u128 Z3316 128),(R u128 Z3316 128)⟩⟩,⟨⟨Z1101,(R (R Z4623 u103 103) u106 106),(R Z7589 u83 83),Z1101⟩,⟨(R Z1920 u103 103),(R Z5485 u103 103),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R Z2757 u56 56),(R Z5842 u106 106),(R Z2757 u56 56),(R Z2757 u56 56)⟩,⟨Z3572,Z6725,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3642,(R (R Z6795 u28 28) u82 82),(R u1 Z11 1)⟩,⟨Z1164,(R Z4656 u106 106),(R Z7643 u88 88),Z1164⟩,⟨Z1973,Z5512,Z1973,Z1973⟩,⟨Z2786,(R Z5863 u56 56),Z2786,Z2786⟩⟩,⟨⟨Z194,Z3875,(R Z6980 u88 88),Z194⟩,⟨Z1409,(R Z5228 u106 106),Z1409,Z1409⟩,⟨(R u44 Z2243 44),(R Z5604 u56 56),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R Z2995 u106 106),Z6090,(R Z2995 u106 106),(R Z2995 u106 106)⟩⟩,⟨⟨(R u14 Z478 14),Z4326,(R Z7232 u88 88),(R u14 Z478 14)⟩,⟨(R u29 Z1567 29),Z5317,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2435,(R Z5713 u56 56),Z2435,Z2435⟩,⟨Z3158,(R Z6384 u82 82),Z3158,Z3158⟩⟩,⟨⟨Z904,Z4535,(R (R Z7504 u82 82) u88 88),Z904⟩,⟨Z1815,Z5426,Z1815,Z1815⟩,⟨(R Z2626 u83 83),(R Z5794 u103 103),(R Z2626 u83 83),(R Z2626 u83 83)⟩,⟨Z3375,Z6552,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3696,(R Z6819 u88 88),(R u65 Z32 65)⟩,⟨(R (R Z1224 u8 8) u56 56),Z4681,(R Z7674 u88 88),(R (R Z1224 u8 8) u56 56)⟩,⟨Z2030,Z5533,Z2030,Z2030⟩,⟨Z2835,Z5958,Z2835,Z2835⟩⟩,⟨⟨(R u72 Z286 72),Z4196,(R (R Z7082 u82 82) u83 83),(R u72 Z286 72)⟩,⟨(R Z1463 u76 76),(R Z5251 u106 106),(R Z1463 u76 76),(R Z1463 u76 76)⟩,⟨(R u45 Z2297 45),(R Z5639 u56 56),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3018,Z6146,Z3018,Z3018⟩⟩,⟨⟨Z550,Z4378,Z7266,Z550⟩,⟨(R (R Z1628 u28 28) u64 64),Z5337,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u113 Z2508 113),(R Z5730 u103 103),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R u128 Z3242 128),(R Z6420 u83 83),(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨Z993,(R Z4561 u106 106),(R Z7534 u82 82),Z993⟩,⟨(R u44 Z1832 44),Z5454,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2667,(R Z5813 u56 56),Z2667,Z2667⟩,⟨Z3462,Z6610,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3764,Z6846,(R u65 Z65 65)⟩,⟨Z1327,Z4708,(R Z7727 u28 28),Z1327⟩,⟨Z2083,Z5556,Z2083,Z2083⟩,⟨Z2893,Z5998,Z2893,Z2893⟩⟩,⟨⟨(R u72 Z331 72),(R Z4238 u56 56),(R Z7110 u88 88),(R u72 Z331 72)⟩,⟨(R u93 Z1492 93),(R Z5278 u106 106),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2328 109),Z5660,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3044,Z6202,Z3044,Z3044⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z4426,(R Z7333 u88 88),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5372,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2525 49),(R Z5747 u56 56),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R u128 Z3304 128),(R Z6462 u88 88),(R u128 Z3304 128),(R u128 Z3304 128)⟩⟩,⟨⟨(R u29 Z1044 29),(R Z4596 u106 106),(R (R Z7570 u83 83) u88 88),(R u29 Z1044 29)⟩,⟨(R Z1865 u108 108),Z5470,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u113 Z2708 113),(R Z5830 u103 103),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3517,Z6678,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3825,Z6909,(R u65 Z116 65)⟩,⟨Z1375,Z5199,Z7803,Z1375⟩,⟨(R u44 Z2199 44),Z5574,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z2958,(R Z6052 u83 83),Z2958,Z2958⟩⟩,⟨⟨(R u1 Z408 1),Z4274,Z7180,(R u1 Z408 1)⟩,⟨(R u29 Z1509 29),(R Z5299 u56 56),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2383 45),(R Z5688 u106 106),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u128 Z3083 128),Z6278,(R u128 Z3083 128),(R u128 Z3083 128)⟩⟩,⟨⟨(R u80 Z755 80),Z4490,Z7373,(R u80 Z755 80)⟩,⟨(R Z1762 u106 106),(R Z5401 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2576 49),(R Z5773 u106 106),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3320,(R Z6502 u28 28),Z3320,Z3320⟩⟩,⟨⟨Z1108,(R Z4631 u103 103),(R Z7606 u83 83),Z1108⟩,⟨Z1937,(R (R Z5490 u56 56) u106 106),Z1937,Z1937⟩,⟨Z2769,(R Z5846 u106 106),Z2769,Z2769⟩,⟨Z3591,Z6740,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3649,(R Z6801 u82 82),(R u65 Z20 65)⟩,⟨Z1170,(R (R Z4660 u56 56) u106 106),(R Z7649 u88 88),Z1170⟩,⟨Z1980,(R Z5517 u56 56),Z1980,Z1980⟩,⟨Z2803,Z5867,Z2803,Z2803⟩⟩,⟨⟨(R u65 Z239 65),Z3879,Z6993,(R u65 Z239 65)⟩,⟨Z1440,Z5234,Z1440,Z1440⟩,⟨(R u44 (R u12 Z2249 12) 44),(R Z5618 u106 106),(R u44 (R u12 Z2249 12) 44),(R u44 (R u12 Z2249 12) 44)⟩,⟨Z2999,(R Z6114 u82 82),Z2999,Z2999⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z4338 u103 103),(R Z7236 u88 88),(R (R Z509 u76 76) u106 106)⟩,⟨(R u93 Z1581 93),Z5321,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u80 Z2476 80),(R Z5717 u103 103),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨(R u128 Z3195 128),(R Z6392 u82 82),(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩,⟨⟨Z908,Z4542,(R (R Z7509 u82 82) u88 88),Z908⟩,⟨(R u44 Z1820 44),Z5433,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R Z2651 u56 56),(R (R Z5798 u56 56) u106 106),(R Z2651 u56 56),(R Z2651 u56 56)⟩,⟨Z3385,Z6572,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3726,(R Z6825 u88 88),(R u1 Z37 1)⟩,⟨(R u29 Z1266 29),Z4690,(R Z7691 u28 28),(R u29 Z1266 29)⟩,⟨(R Z2051 u56 56),Z5539,(R Z2051 u56 56),(R Z2051 u56 56)⟩,⟨(R Z2839 u103 103),(R Z5974 u82 82),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z300,Z4210,(R Z7086 u82 82),Z300⟩,⟨(R u29 Z1469 29),Z5256,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2315 109),Z5644,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3028,Z6164,Z3028,Z3028⟩⟩,⟨⟨Z556,Z4386,(R (R Z7308 u82 82) u88 88),Z556⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),(R Z5345 u106 106),(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2512 113),(R Z5735 u106 106),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R u128 Z3292 128),(R Z6432 u83 83),(R u128 Z3292 128),(R u128 Z3292 128)⟩⟩,⟨⟨Z1001,Z4566,(R Z7540 u82 82),Z1001⟩,⟨(R u44 Z1836 44),Z5458,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2671,(R (R Z5817 u103 103) u106 106),Z2671,Z2671⟩,⟨Z3467,Z6618,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3773,Z6857,(R Z87 u82 82)⟩,⟨Z1336,(R Z4718 u56 56),Z7735,Z1336⟩,⟨(R u109 Z2122 109),(R Z5560 u103 103),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u49 Z2907 49),Z6010,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u72 Z380 72),Z4246,(R Z7120 u28 28),(R u72 Z380 72)⟩,⟨(R u93 Z1496 93),Z5283,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z5669,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3048,(R Z6238 u82 82),Z3048,Z3048⟩⟩,⟨⟨(R u14 Z688 14),Z4446,(R Z7341 u88 88),(R u14 Z688 14)⟩,⟨Z1723,Z5377,Z1723,Z1723⟩,⟨(R u49 Z2529 49),Z5751,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨(R u128 Z3308 128),(R Z6472 u88 88),(R u128 Z3308 128),(R u128 Z3308 128)⟩⟩,⟨⟨(R u93 Z1076 93),(R Z4606 u56 56),(R (R Z7575 u83 83) u88 88),(R u93 Z1076 93)⟩,⟨(R Z1870 u108 108),Z5476,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u113 Z2726 113),(R (R Z5834 u56 56) u103 103),(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3540,Z6694,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3847,(R (R Z6947 u82 82) u88 88),(R u65 Z129 65)⟩,⟨(R Z1381 u28 28),Z5205,Z7809,(R Z1381 u28 28)⟩,⟨Z2229,Z5579,Z2229,Z2229⟩,⟨Z2965,Z6062,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z440 65),(R Z4286 u106 106),(R (R Z7204 u28 28) u82 82),(R u65 Z440 65)⟩,⟨(R u93 Z1531 93),(R Z5303 u56 56),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2393 45),(R Z5694 u56 56),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R u128 Z3091 128),(R (R Z6354 u82 82) u88 88),(R u128 Z3091 128),(R u128 Z3091 128)⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z4506,(R (R (R Z7490 u28 28) u82 82) u83 83),(R u80 (R u72 Z811 72) 80)⟩,⟨Z1784,(R Z5408 u56 56),Z1784,Z1784⟩,⟨(R u49 Z2586 49),(R Z5779 u56 56),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3326,(R Z6520 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z1119,(R Z4637 u103 103),(R Z7610 u83 83),Z1119⟩,⟨Z1948,(R Z5495 u56 56),Z1948,Z1948⟩,⟨Z2774,(R Z5850 u106 106),Z2774,Z2774⟩,⟨Z3614,(R Z6753 u28 28),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3677,(R Z6808 u83 83),(R u65 Z24 65)⟩,⟨(R (R Z1197 u83 83) u88 88),(R Z4664 u106 106),(R Z7656 u88 88),(R (R Z1197 u83 83) u88 88)⟩,⟨Z1986,(R Z5524 u103 103),Z1986,Z1986⟩,⟨(R Z2810 u56 56),(R Z5871 u56 56),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R u14 Z256 14),Z3883,Z7010,(R u14 Z256 14)⟩,⟨Z1446,(R Z5240 u106 106),Z1446,Z1446⟩,⟨(R u44 Z2254 44),(R Z5627 u103 103),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3005,(R Z6124 u88 88),Z3005,Z3005⟩⟩,⟨⟨(R u12 Z517 12),Z4350,(R Z7242 u28 28),(R u12 Z517 12)⟩,⟨(R u93 Z1591 93),Z5329,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2491 49),Z5722,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R u128 Z3199 128),(R (R Z6404 u83 83) u88 88),(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩,⟨⟨Z957,Z4547,(R (R Z7516 u28 28) u82 82),Z957⟩,⟨Z1824,(R Z5439 u56 56),Z1824,Z1824⟩,⟨Z2659,Z5802,Z2659,Z2659⟩,⟨Z3434,Z6584,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3738,(R Z6831 u28 28),(R u1 Z41 1)⟩,⟨(R u93 Z1286 93),Z4698,(R Z7703 u28 28),(R u93 Z1286 93)⟩,⟨(R (R Z2056 u8 8) u56 56),(R Z5544 u106 106),(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨(R u128 Z2871 128),(R Z5982 u88 88),(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨Z318,Z4218,(R Z7091 u82 82),Z318⟩,⟨(R u93 Z1484 93),(R Z5264 u56 56),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2319 109),(R Z5648 u56 56),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3033,(R Z6186 u88 88),Z3033,Z3033⟩⟩,⟨⟨(R Z560 u76 76),(R Z4393 u106 106),(R Z7314 u82 82),(R Z560 u76 76)⟩,⟨(R u128 (R u80 Z1648 80) 128),Z5358,(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,⟨(R u113 Z2516 113),(R Z5739 u56 56),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R u128 Z3296 128),(R Z6442 u83 83),(R u128 Z3296 128),(R u128 Z3296 128)⟩⟩,⟨⟨Z1035,(R Z4576 u56 56),(R Z7544 u82 82),Z1035⟩,⟨Z1847,Z5462,Z1847,Z1847⟩,⟨Z2675,(R (R Z5821 u103 103) u106 106),Z2675,Z2675⟩,⟨Z3495,Z6656,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3795,Z6861,(R u1 Z92 1)⟩,⟨(R Z1354 u82 82),Z4728,Z7746,(R Z1354 u82 82)⟩,⟨(R u44 Z2150 44),(R Z5565 u103 103),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u113 Z2933 113),Z6018,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u72 Z386 72),Z4254,Z7131,(R u72 Z386 72)⟩,⟨(R u29 Z1501 29),(R (R Z5288 u56 56) u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2337 45),Z5678,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3052,(R Z6248 u88 88),Z3052,Z3052⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z4458,Z7353,(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨Z1736,Z5381,Z1736,Z1736⟩,⟨(R u113 Z2549 113),(R (R Z5761 u103 103) u106 106),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨(R u128 Z3312 128),(R Z6480 u88 88),(R u128 Z3312 128),(R u128 Z3312 128)⟩⟩,⟨⟨(R u93 Z1088 93),Z4614,(R (R Z7580 u28 28) u83 83),(R u93 Z1088 93)⟩,⟨(R u45 Z1886 45),Z5480,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨Z2743,(R Z5838 u106 106),Z2743,Z2743⟩,⟨Z3550,Z6715,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3855,(R Z6951 u82 82),(R Z164 u8 8)⟩,⟨(R Z1385 u28 28),Z5211,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2233,(R Z5583 u56 56),Z2233,Z2233⟩,⟨Z2976,Z6070,Z2976,Z2976⟩⟩,⟨⟨(R u65 Z452 65),Z4302,(R (R Z7216 u28 28) u83 83),(R u65 Z452 65)⟩,⟨Z1553,(R Z5307 u56 56),Z1553,Z1553⟩,⟨(R u45 Z2397 45),Z5700,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6362 u82 82),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z830,Z4516,(R (R Z7495 u82 82) u83 83),Z830⟩,⟨Z1789,(R Z5412 u56 56),Z1789,Z1789⟩,⟨(R u49 Z2590 49),(R Z5783 u56 56),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3335,(R Z6528 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R Z1145 u88 88),(R Z4642 u103 103),(R (R Z7633 u28 28) u88 88),(R Z1145 u88 88)⟩,⟨Z1963,Z5501,Z1963,Z1963⟩,⟨Z2778,Z5854,Z2778,Z2778⟩,⟨Z3619,Z6760,Z3619,Z3619⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3637,Z6771,(R u1 Z6 1)⟩,⟨Z1158,(R Z4650 u106 106),(R (R Z7639 u28 28) u88 88),Z1158⟩,⟨Z1969,Z5506,Z1969,Z1969⟩,⟨Z2783,(R Z5859 u56 56),Z2783,Z2783⟩⟩,⟨⟨(R u72 Z180 72),Z3868,(R Z6973 u88 88),(R u72 Z180 72)⟩,⟨Z1405,Z5219,Z1405,Z1405⟩,⟨(R Z2239 u108 108),(R Z5601 u106 106),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z2990,Z6084,Z2990,Z2990⟩⟩,⟨⟨(R u14 (R u12 Z471 12) 14),Z4316,(R Z7228 u88 88),(R u14 (R u12 Z471 12) 14)⟩,⟨(R u29 Z1564 29),Z5312,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2420 109),Z5707,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6378 u82 82),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4529,(R (R (R Z7501 u28 28) u82 82) u88 88),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1812 u103 103),Z5422,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2612 113),(R Z5791 u103 103),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3353,Z6546,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3691,(R Z6814 u83 83),(R u65 Z29 65)⟩,⟨Z1206,(R Z4671 u106 106),(R Z7664 u88 88),Z1206⟩,⟨Z1998,Z5529,Z1998,Z1998⟩,⟨Z2828,Z5935,Z2828,Z2828⟩⟩,⟨⟨(R u72 Z276 72),Z3963,Z7050,(R u72 Z276 72)⟩,⟨Z1457,Z5245,Z1457,Z1457⟩,⟨(R u44 (R u12 Z2261 12) 44),(R (R Z5634 u56 56) u106 106),(R u44 (R u12 Z2261 12) 44),(R u44 (R u12 Z2261 12) 44)⟩,⟨Z3015,Z6134,Z3015,Z3015⟩⟩,⟨⟨Z525,Z4360,Z7253,Z525⟩,⟨Z1604,Z5334,Z1604,Z1604⟩,⟨(R u49 Z2505 49),(R Z5727 u103 103),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3234 u64 64),(R Z6414 u83 83),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z989,(R Z4557 u103 103),(R Z7528 u82 82),Z989⟩,⟨(R u44 Z1829 44),Z5451,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2664,Z5810,Z2664,Z2664⟩,⟨Z3456,Z6596,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z61,Z3759,Z6840,Z61⟩,⟨Z1304,Z4704,(R Z7710 u28 28),Z1304⟩,⟨(R u72 Z2072 72),(R Z5552 u106 106),(R u72 Z2072 72),(R u72 Z2072 72)⟩,⟨(R u128 Z2880 128),Z5992,(R u128 Z2880 128),(R u128 Z2880 128)⟩⟩,⟨⟨(R Z325 u8 8),(R Z4228 u106 106),(R Z7101 u83 83),(R Z325 u8 8)⟩,⟨(R u93 Z1489 93),Z5274,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2324 109),Z5657,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3041,Z6194,Z3041,Z3041⟩⟩,⟨⟨(R u44 (R u12 Z569 12) 44),Z4414,(R Z7324 u83 83),(R u44 (R u12 Z569 12) 44)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5367,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2522,Z5744,Z2522,Z2522⟩,⟨(R u128 Z3301 128),(R Z6456 u88 88),(R u128 Z3301 128),(R u128 Z3301 128)⟩⟩,⟨⟨(R (R Z1040 u83 83) u88 88),(R Z4590 u103 103),(R (R (R Z7567 u28 28) u83 83) u88 88),(R (R Z1040 u83 83) u88 88)⟩,⟨Z1857,Z5467,Z1857,Z1857⟩,⟨Z2680,(R Z5826 u103 103),Z2680,Z2680⟩,⟨Z3503,Z6668,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3817,(R Z6905 u88 88),(R u1 Z103 1)⟩,⟨(R Z1359 u82 82),Z5194,Z7773,(R Z1359 u82 82)⟩,⟨(R u44 Z2191 44),(R Z5570 u106 106),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z2947,(R Z6046 u82 82),Z2947,Z2947⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),Z4262,Z7149,(R u80 (R u72 Z397 72) 80)⟩,⟨(R u29 (R u14 Z1506 14) 29),(R Z5295 u106 106),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u109 Z2363 109),(R Z5684 u103 103),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u128 Z3079 128),Z6263,(R u128 Z3079 128),(R u128 Z3079 128)⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z4474,Z7362,(R (R Z746 u13 13) u16 16)⟩,⟨(R Z1759 u106 106),(R Z5398 u106 106),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2556 113),(R (R Z5770 u56 56) u106 106),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3317,(R Z6494 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z1105,(R (R Z4624 u103 103) u106 106),(R Z7591 u83 83),Z1105⟩,⟨Z1924,(R Z5487 u103 103),Z1924,Z1924⟩,⟨Z2763,(R (R Z5843 u56 56) u106 106),Z2763,Z2763⟩,⟨Z3574,(R Z6734 u82 82),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3644,(R Z6796 u82 82),(R u1 Z12 1)⟩,⟨Z1165,(R (R Z4657 u56 56) u106 106),(R Z7644 u88 88),Z1165⟩,⟨Z1974,(R Z5513 u103 103),Z1974,Z1974⟩,⟨Z2787,(R Z5864 u56 56),Z2787,Z2787⟩⟩,⟨⟨(R u1 Z195 1),Z3876,(R Z6982 u28 28),(R u1 Z195 1)⟩,⟨(R Z1410 u83 83),Z5229,(R Z1410 u83 83),(R Z1410 u83 83)⟩,⟨(R u44 Z2245 44),(R Z5610 u106 106),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R Z2996 u106 106),Z6092,(R Z2996 u106 106),(R Z2996 u106 106)⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z4330,(R Z7233 u88 88),(R (R Z506 u76 76) u78 78)⟩,⟨(R u29 Z1568 29),Z5318,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R (R Z2459 u16 16) u64 64),Z5714,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R Z3181 u64 64),(R Z6386 u82 82),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z905,Z4536,(R (R Z7506 u82 82) u88 88),Z905⟩,⟨(R Z1817 u103 103),(R Z5427 u56 56),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2628,(R Z5795 u103 103),Z2628,Z2628⟩,⟨Z3380,Z6554,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3697,(R Z6820 u88 88),(R u65 Z34 65)⟩,⟨(R (R Z1226 u8 8) u56 56),Z4682,(R Z7675 u88 88),(R (R Z1226 u8 8) u56 56)⟩,⟨Z2031,(R Z5535 u106 106),Z2031,Z2031⟩,⟨(R Z2836 u103 103),Z5960,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u72 Z289 72),Z4198,(R (R Z7083 u82 82) u88 88),(R u72 Z289 72)⟩,⟨(R Z1464 u76 76),Z5252,(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨(R u45 (R Z2312 u13 13) 45),Z5640,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z3021,Z6150,Z3021,Z3021⟩⟩,⟨⟨Z551,Z4381,Z7269,Z551⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z5338,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2509 113),(R Z5732 u106 106),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R u128 Z3246 128),(R Z6426 u83 83),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨Z995,(R Z4562 u106 106),(R Z7535 u82 82),Z995⟩,⟨(R u44 Z1833 44),Z5455,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2668,Z5814,Z2668,Z2668⟩,⟨Z3463,Z6612,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3765,Z6848,(R u65 Z66 65)⟩,⟨(R Z1328 u28 28),(R Z4710 u56 56),(R Z7728 u28 28),(R Z1328 u28 28)⟩,⟨(R u45 Z2084 45),Z5557,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u49 Z2895 49),Z6000,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u72 Z332 72),(R Z4240 u56 56),(R Z7112 u88 88),(R u72 Z332 72)⟩,⟨(R u93 Z1493 93),Z5280,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2330 45),Z5662,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3045,Z6210,Z3045,Z3045⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4434,(R Z7334 u88 88),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5374 u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2526 49),(R Z5748 u56 56),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R u128 Z3305 128),(R Z6463 u88 88),(R u128 Z3305 128),(R u128 Z3305 128)⟩⟩,⟨⟨(R u29 Z1057 29),Z4600,(R (R Z7572 u83 83) u88 88),(R u29 Z1057 29)⟩,⟨(R Z1866 u108 108),Z5471,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u113 Z2713 113),(R Z5831 u103 103),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3527,Z6680,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3830,(R Z6918 u82 82),(R u65 Z118 65)⟩,⟨Z1376,(R Z5201 u106 106),Z7804,Z1376⟩,⟨Z2203,Z5575,Z2203,Z2203⟩,⟨Z2959,(R Z6054 u88 88),Z2959,Z2959⟩⟩,⟨⟨(R u1 Z414 1),Z4275,Z7184,(R u1 Z414 1)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5300,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u45 Z2384 45),(R (R Z5689 u56 56) u106 106),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨(R u128 Z3085 128),Z6286,(R u128 Z3085 128),(R u128 Z3085 128)⟩⟩,⟨⟨(R u80 Z756 80),Z4494,Z7374,(R u80 Z756 80)⟩,⟨(R Z1763 u106 106),(R Z5404 u56 56),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2577 49),Z5774,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3321,(R Z6504 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z1109,(R Z4632 u103 103),(R Z7607 u83 83),Z1109⟩,⟨Z1940,(R Z5491 u106 106),Z1940,Z1940⟩,⟨Z2770,(R (R Z5847 u56 56) u106 106),Z2770,Z2770⟩,⟨Z3594,Z6742,Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3651,(R Z6803 u82 82),(R u65 Z21 65)⟩,⟨Z1172,(R Z4661 u106 106),(R Z7652 u88 88),Z1172⟩,⟨Z1981,Z5521,Z1981,Z1981⟩,⟨Z2804,Z5868,Z2804,Z2804⟩⟩,⟨⟨Z244,Z3880,Z6995,Z244⟩,⟨Z1441,Z5235,Z1441,Z1441⟩,⟨(R u44 (R u12 Z2251 12) 44),Z5622,(R u44 (R u12 Z2251 12) 44),(R u44 (R u12 Z2251 12) 44)⟩,⟨Z3000,(R Z6116 u82 82),Z3000,Z3000⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u106 106),(R Z4340 u103 103),(R Z7238 u28 28),(R (R (R Z511 u76 76) u78 78) u106 106)⟩,⟨(R u93 Z1582 93),Z5322,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u128 (R u80 Z2477 80) 128),(R Z5718 u106 106),(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩,⟨(R u128 Z3196 128),(R Z6394 u82 82),(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩,⟨⟨Z941,Z4543,(R (R Z7510 u82 82) u88 88),Z941⟩,⟨Z1821,Z5434,Z1821,Z1821⟩,⟨Z2652,(R Z5799 u106 106),Z2652,Z2652⟩,⟨Z3390,Z6578,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3729,(R Z6826 u88 88),(R u1 Z38 1)⟩,⟨(R u29 Z1267 29),(R Z4694 u56 56),(R Z7692 u28 28),(R u29 Z1267 29)⟩,⟨(R Z2052 u8 8),Z5540,(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨Z2867,(R Z5976 u82 82),Z2867,Z2867⟩⟩,⟨⟨Z314,Z4211,(R Z7087 u82 82),Z314⟩,⟨(R u29 Z1473 29),Z5257,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2316 109),Z5645,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3029,(R Z6178 u82 82),Z3029,Z3029⟩⟩,⟨⟨Z557,Z4388,(R (R Z7309 u28 28) u82 82),Z557⟩,⟨(R u128 Z1639 128),Z5349,(R u128 Z1639 128),(R u128 Z1639 128)⟩,⟨(R u113 Z2513 113),(R Z5736 u106 106),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R u128 Z3293 128),(R Z6434 u83 83),(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩,⟨⟨Z1002,Z4570,(R Z7541 u82 82),Z1002⟩,⟨Z1837,Z5459,Z1837,Z1837⟩,⟨Z2672,(R (R Z5818 u103 103) u106 106),Z2672,Z2672⟩,⟨Z3488,Z6620,Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z88,Z3774,Z6858,Z88⟩,⟨Z1345,Z4722,Z7739,Z1345⟩,⟨(R u109 Z2128 109),(R (R Z5562 u56 56) u103 103),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u49 Z2908 49),Z6012,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z4247,(R Z7124 u28 28),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u93 Z1497 93),(R (R Z5285 u103 103) u106 106),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2334 45),Z5671,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3049,(R Z6240 u82 82),Z3049,Z3049⟩⟩,⟨⟨(R u14 Z689 14),Z4449,(R Z7344 u28 28),(R u14 Z689 14)⟩,⟨Z1733,(R Z5378 u56 56),Z1733,Z1733⟩,⟨(R u49 Z2530 49),Z5752,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨(R u128 Z3309 128),(R Z6474 u88 88),(R u128 Z3309 128),(R u128 Z3309 128)⟩⟩,⟨⟨(R u93 Z1077 93),(R Z4608 u56 56),(R (R Z7576 u83 83) u88 88),(R u93 Z1077 93)⟩,⟨Z1871,(R Z5477 u56 56),Z1871,Z1871⟩,⟨Z2731,(R Z5835 u103 103),Z2731,Z2731⟩,⟨Z3545,Z6696,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R Z139 u83 83),Z3848,(R (R Z6948 u28 28) u82 82),(R Z139 u83 83)⟩,⟨(R Z1382 u28 28),Z5206,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2230,Z5580,Z2230,Z2230⟩,⟨Z2967,Z6064,Z2967,Z2967⟩⟩,⟨⟨(R u65 Z441 65),Z4293,(R Z7206 u82 82),(R u65 Z441 65)⟩,⟨(R u93 Z1533 93),Z5304,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2394 45),Z5695,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3093,(R (R Z6356 u82 82) u88 88),Z3093,Z3093⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z4510,(R (R Z7491 u82 82) u83 83),(R u80 (R u72 Z812 72) 80)⟩,⟨Z1786,Z5409,Z1786,Z1786⟩,⟨(R u49 Z2587 49),Z5780,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3327,(R Z6522 u28 28),Z3327,Z3327⟩⟩,⟨⟨(R (R Z1142 u82 82) u88 88),(R Z4638 u103 103),(R Z7618 u83 83),(R (R Z1142 u82 82) u88 88)⟩,⟨Z1956,Z5496,Z1956,Z1956⟩,⟨Z2775,(R Z5851 u106 106),Z2775,Z2775⟩,⟨Z3615,Z6754,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3680,(R Z6809 u83 83),(R u65 Z25 65)⟩,⟨(R Z1198 u88 88),(R Z4666 u106 106),(R Z7658 u88 88),(R Z1198 u88 88)⟩,⟨Z1987,(R Z5525 u106 106),Z1987,Z1987⟩,⟨Z2815,Z5872,Z2815,Z2815⟩⟩,⟨⟨(R u14 Z264 14),Z3884,Z7011,(R u14 Z264 14)⟩,⟨Z1448,Z5241,Z1448,Z1448⟩,⟨(R u44 (R u12 Z2255 12) 44),(R (R Z5628 u56 56) u103 103),(R u44 (R u12 Z2255 12) 44),(R u44 (R u12 Z2255 12) 44)⟩,⟨Z3006,(R Z6126 u28 28),Z3006,Z3006⟩⟩,⟨⟨(R u12 Z518 12),Z4352,(R Z7243 u28 28),(R u12 Z518 12)⟩,⟨(R u93 Z1592 93),Z5330,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2492 49),Z5723,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3209,(R (R Z6406 u28 28) u83 83),Z3209,Z3209⟩⟩,⟨⟨Z958,Z4548,(R (R Z7517 u28 28) u82 82),Z958⟩,⟨Z1825,Z5441,Z1825,Z1825⟩,⟨Z2660,Z5804,Z2660,Z2660⟩,⟨Z3451,Z6586,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3739,(R Z6833 u28 28),(R u1 Z42 1)⟩,⟨(R u93 Z1287 93),Z4699,(R Z7706 u28 28),(R u93 Z1287 93)⟩,⟨Z2067,Z5545,Z2067,Z2067⟩,⟨Z2872,(R Z5984 u88 88),Z2872,Z2872⟩⟩,⟨⟨Z320,(R Z4224 u103 103),(R Z7092 u82 82),Z320⟩,⟨(R u93 Z1485 93),Z5265,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2320 109),Z5651,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3034,(R Z6188 u88 88),Z3034,Z3034⟩⟩,⟨⟨(R Z561 u76 76),Z4402,(R Z7318 u82 82),(R Z561 u76 76)⟩,⟨(R u128 (R u80 Z1651 80) 128),Z5360,(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,⟨(R u113 Z2517 113),Z5740,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R u128 Z3297 128),(R Z6444 u83 83),(R u128 Z3297 128),(R u128 Z3297 128)⟩⟩,⟨⟨(R (R (R Z1036 u82 82) u83 83) u88 88),Z4578,(R Z7552 u82 82),(R (R (R Z1036 u82 82) u83 83) u88 88)⟩,⟨Z1848,Z5463,Z1848,Z1848⟩,⟨Z2676,(R (R Z5822 u103 103) u106 106),Z2676,Z2676⟩,⟨Z3496,Z6658,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3799,Z6869,(R u1 Z99 1)⟩,⟨(R Z1355 u82 82),Z4730,Z7755,(R Z1355 u82 82)⟩,⟨(R u44 Z2151 44),(R Z5566 u106 106),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u113 Z2934 113),Z6022,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z4255,Z7137,(R u80 (R u72 Z388 72) 80)⟩,⟨(R u29 Z1502 29),(R Z5289 u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z5679,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3054,(R Z6250 u28 28),Z3054,Z3054⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z4462,Z7354,(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨Z1737,(R Z5382 u103 103),Z1737,Z1737⟩,⟨(R u113 Z2550 113),(R Z5762 u103 103),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨(R u128 Z3313 128),(R Z6482 u88 88),(R u128 Z3313 128),(R u128 Z3313 128)⟩⟩,⟨⟨Z1091,Z4618,(R (R Z7582 u28 28) u83 83),Z1091⟩,⟨(R u109 Z1905 109),(R (R Z5481 u103 103) u106 106),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2751,(R (R Z5839 u56 56) u106 106),Z2751,Z2751⟩,⟨Z3559,(R Z6718 u83 83),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),Z3856,(R Z6953 u82 82),(R u72 Z173 72)⟩,⟨Z1390,Z5213,Z1390,Z1390⟩,⟨Z2235,Z5584,Z2235,Z2235⟩,⟨Z2979,Z6072,Z2979,Z2979⟩⟩,⟨⟨Z455,Z4306,(R Z7217 u83 83),Z455⟩,⟨(R u29 Z1554 29),(R Z5308 u56 56),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2398 45),Z5701,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6364 u82 82),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4522 u103 103),(R (R Z7496 u82 82) u83 83),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1791,(R Z5413 u56 56),Z1791,Z1791⟩,⟨(R u49 Z2591 49),(R Z5785 u56 56),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3337,Z6534,Z3337,Z3337⟩⟩,⟨⟨(R (R Z1147 u82 82) u88 88),(R Z4644 u103 103),(R (R Z7634 u28 28) u88 88),(R (R Z1147 u82 82) u88 88)⟩,⟨Z1964,Z5502,Z1964,Z1964⟩,⟨Z2779,Z5855,Z2779,Z2779⟩,⟨Z3620,(R Z6767 u88 88),Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3639,Z6775,(R u1 Z7 1)⟩,⟨Z1160,(R Z4654 u106 106),(R (R Z7640 u28 28) u88 88),Z1160⟩,⟨Z1971,Z5507,Z1971,Z1971⟩,⟨Z2784,Z5860,Z2784,Z2784⟩⟩,⟨⟨(R u72 Z186 72),Z3873,(R Z6974 u88 88),(R u72 Z186 72)⟩,⟨(R Z1407 u83 83),Z5220,(R Z1407 u83 83),(R Z1407 u83 83)⟩,⟨(R Z2240 u108 108),Z5602,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R Z2993 u106 106),Z6086,(R Z2993 u106 106),(R Z2993 u106 106)⟩⟩,⟨⟨(R u14 (R u12 Z472 12) 14),Z4318,(R Z7229 u88 88),(R u14 (R u12 Z472 12) 14)⟩,⟨(R u29 Z1565 29),Z5313,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2421 109),(R Z5710 u106 106),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6380 u82 82),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4530,(R (R Z7502 u82 82) u88 88),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1813 u103 103),(R Z5423 u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2613 113),(R (R Z5792 u56 56) u103 103),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3357,Z6548,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3692,(R Z6815 u83 83),(R u65 Z30 65)⟩,⟨Z1212,(R Z4672 u106 106),(R Z7665 u88 88),Z1212⟩,⟨Z2001,Z5530,Z2001,Z2001⟩,⟨Z2831,Z5954,Z2831,Z2831⟩⟩,⟨⟨(R u72 Z277 72),Z4190,(R Z7054 u82 82),(R u72 Z277 72)⟩,⟨(R Z1460 u76 76),Z5247,(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R u44 (R u12 Z2262 12) 44),(R Z5635 u106 106),(R u44 (R u12 Z2262 12) 44),(R u44 (R u12 Z2262 12) 44)⟩,⟨Z3016,Z6138,Z3016,Z3016⟩⟩,⟨⟨Z531,Z4366,Z7257,Z531⟩,⟨Z1606,Z5335,Z1606,Z1606⟩,⟨(R u113 Z2506 113),(R (R Z5728 u56 56) u103 103),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R Z3235 u64 64),(R Z6416 u83 83),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z990,(R Z4558 u103 103),(R Z7531 u82 82),Z990⟩,⟨Z1830,Z5452,Z1830,Z1830⟩,⟨Z2665,(R Z5811 u56 56),Z2665,Z2665⟩,⟨Z3458,Z6606,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3762,Z6842,(R u65 Z62 65)⟩,⟨Z1307,Z4706,(R Z7720 u28 28),Z1307⟩,⟨(R u72 Z2074 72),Z5554,(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨(R u128 Z2883 128),Z5994,(R u128 Z2883 128),(R u128 Z2883 128)⟩⟩,⟨⟨(R u72 Z328 72),Z4230,(R Z7103 u83 83),(R u72 Z328 72)⟩,⟨(R u93 Z1490 93),Z5275,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2325 109),Z5658,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3042,Z6196,Z3042,Z3042⟩⟩,⟨⟨(R u44 (R u12 Z574 12) 44),Z4418,(R Z7330 u83 83),(R u44 (R u12 Z574 12) 44)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5368,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2523 49),Z5745,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R u128 Z3302 128),(R Z6458 u88 88),(R u128 Z3302 128),(R u128 Z3302 128)⟩⟩,⟨⟨(R (R Z1041 u82 82) u88 88),(R Z4593 u106 106),(R (R Z7568 u83 83) u88 88),(R (R Z1041 u82 82) u88 88)⟩,⟨Z1860,Z5468,Z1860,Z1860⟩,⟨Z2681,(R (R Z5828 u56 56) u103 103),Z2681,Z2681⟩,⟨Z3505,Z6674,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3821,(R Z6906 u28 28),(R u1 Z104 1)⟩,⟨Z1360,Z5197,Z7774,Z1360⟩,⟨(R u44 Z2197 44),(R Z5571 u106 106),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z2953,(R Z6048 u82 82),Z2953,Z2953⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z4266,(R Z7176 u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨(R u29 Z1507 29),(R Z5296 u106 106),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R (R Z2381 u78 78) u106 106),(R Z5685 u103 103),(R (R Z2381 u78 78) u106 106),(R (R Z2381 u78 78) u106 106)⟩,⟨Z3080,Z6270,Z3080,Z3080⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z4475,Z7371,(R (R Z747 u13 13) u16 16)⟩,⟨(R Z1760 u106 106),(R (R Z5399 u56 56) u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R Z2574 u82 82),(R Z5771 u106 106),(R Z2574 u82 82),(R Z2574 u82 82)⟩,⟨Z3318,(R Z6496 u28 28),Z3318,Z3318⟩⟩,⟨⟨Z1106,(R Z4626 u103 103),(R Z7597 u83 83),Z1106⟩,⟨Z1934,(R Z5488 u106 106),Z1934,Z1934⟩,⟨Z2764,(R Z5844 u106 106),Z2764,Z2764⟩,⟨Z3575,(R Z6735 u83 83),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3645,(R Z6797 u82 82),(R u1 Z18 1)⟩,⟨Z1167,(R (R Z4658 u56 56) u106 106),(R Z7646 u88 88),Z1167⟩,⟨Z1975,(R Z5514 u106 106),Z1975,Z1975⟩,⟨Z2801,(R Z5865 u56 56),Z2801,Z2801⟩⟩,⟨⟨(R u65 Z221 65),Z3877,(R Z6984 u28 28),(R u65 Z221 65)⟩,⟨(R Z1411 u83 83),Z5230,(R Z1411 u83 83),(R Z1411 u83 83)⟩,⟨(R u44 (R u12 Z2246 12) 44),Z5612,(R u44 (R u12 Z2246 12) 44),(R u44 (R u12 Z2246 12) 44)⟩,⟨(R Z2997 u106 106),Z6094,(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨(R (R (R Z507 u76 76) u78 78) u106 106),Z4334,(R Z7234 u88 88),(R (R (R Z507 u76 76) u78 78) u106 106)⟩,⟨(R u29 Z1569 29),(R Z5319 u103 103),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u80 Z2470 80),Z5715,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨(R Z3182 u64 64),(R Z6388 u82 82),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z906,(R Z4538 u56 56),(R (R Z7507 u82 82) u88 88),Z906⟩,⟨Z1818,Z5429,Z1818,Z1818⟩,⟨(R Z2649 u56 56),(R Z5796 u106 106),(R Z2649 u56 56),(R Z2649 u56 56)⟩,⟨Z3382,Z6556,Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z35,Z3704,(R Z6821 u88 88),Z35⟩,⟨Z1254,Z4686,(R Z7688 u28 28),Z1254⟩,⟨Z2032,Z5537,Z2032,Z2032⟩,⟨(R Z2837 u103 103),Z5962,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨Z292,Z4202,(R (R Z7084 u28 28) u82 82),Z292⟩,⟨(R Z1465 u76 76),Z5253,(R Z1465 u76 76),(R Z1465 u76 76)⟩,⟨(R u109 Z2313 109),Z5641,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3023,Z6154,Z3023,Z3023⟩⟩,⟨⟨Z554,Z4382,Z7280,Z554⟩,⟨(R (R Z1630 u16 16) u64 64),Z5339,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u113 Z2510 113),(R Z5733 u106 106),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3263,(R Z6428 u83 83),Z3263,Z3263⟩⟩,⟨⟨Z996,(R Z4564 u106 106),(R Z7536 u82 82),Z996⟩,⟨Z1834,(R Z5456 u103 103),Z1834,Z1834⟩,⟨Z2669,Z5815,Z2669,Z2669⟩,⟨Z3464,Z6614,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3767,Z6850,(R u65 Z68 65)⟩,⟨(R Z1330 u28 28),(R Z4714 u56 56),(R Z7730 u28 28),(R Z1330 u28 28)⟩,⟨Z2107,Z5558,Z2107,Z2107⟩,⟨(R u49 Z2901 49),Z6006,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R u72 Z334 72),Z4242,(R Z7114 u88 88),(R u72 Z334 72)⟩,⟨(R u93 Z1494 93),(R Z5281 u56 56),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2331 45),(R Z5665 u106 106),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3046,Z6214,Z3046,Z3046⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4442 u106 106),(R Z7335 u88 88),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5375 u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2527 49),(R Z5749 u56 56),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R u128 Z3306 128),(R Z6464 u88 88),(R u128 Z3306 128),(R u128 Z3306 128)⟩⟩,⟨⟨Z1065,Z4602,(R (R Z7573 u83 83) u88 88),Z1065⟩,⟨(R Z1868 u108 108),(R Z5473 u103 103),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u113 Z2714 113),(R (R Z5832 u56 56) u103 103),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3531,Z6690,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3842,(R Z6921 u28 28),(R u65 Z125 65)⟩,⟨Z1378,Z5203,Z7805,Z1378⟩,⟨Z2205,(R Z5577 u56 56),Z2205,Z2205⟩,⟨Z2962,(R Z6056 u88 88),Z2962,Z2962⟩⟩,⟨⟨(R u1 Z415 1),Z4278,(R (R Z7202 u82 82) u83 83),(R u1 Z415 1)⟩,⟨(R u93 Z1527 93),Z5301,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2385 45),(R Z5690 u106 106),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3087,(R (R Z6350 u82 82) u83 83),Z3087,Z3087⟩⟩,⟨⟨(R u80 Z757 80),(R Z4498 u56 56),Z7375,(R u80 Z757 80)⟩,⟨Z1765,Z5405,Z1765,Z1765⟩,⟨(R u49 Z2578 49),(R Z5775 u56 56),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3323,(R Z6512 u28 28),Z3323,Z3323⟩⟩,⟨⟨Z1111,(R (R Z4634 u56 56) u103 103),(R Z7608 u83 83),Z1111⟩,⟨Z1943,(R Z5492 u106 106),Z1943,Z1943⟩,⟨Z2772,(R (R Z5848 u56 56) u106 106),Z2772,Z2772⟩,⟨Z3595,(R Z6750 u82 82),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3672,(R (R Z6806 u83 83) u88 88),(R u65 Z22 65)⟩,⟨(R (R Z1195 u83 83) u88 88),(R Z4662 u106 106),(R Z7654 u88 88),(R (R Z1195 u83 83) u88 88)⟩,⟨Z1983,Z5522,Z1983,Z1983⟩,⟨Z2807,(R Z5869 u56 56),Z2807,Z2807⟩⟩,⟨⟨Z247,Z3881,Z7001,Z247⟩,⟨Z1443,Z5237,Z1443,Z1443⟩,⟨(R u44 (R u12 Z2252 12) 44),(R (R Z5625 u103 103) u106 106),(R u44 (R u12 Z2252 12) 44),(R u44 (R u12 Z2252 12) 44)⟩,⟨Z3003,(R Z6118 u83 83),Z3003,Z3003⟩⟩,⟨⟨Z512,(R Z4342 u106 106),(R Z7239 u28 28),Z512⟩,⟨(R u93 Z1583 93),(R Z5323 u56 56),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u128 (R u80 Z2481 80) 128),Z5720,(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩,⟨(R u128 Z3197 128),(R Z6396 u82 82),(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩,⟨⟨Z953,Z4544,(R (R Z7513 u28 28) u82 82),Z953⟩,⟨Z1822,(R Z5436 u106 106),Z1822,Z1822⟩,⟨(R Z2653 u56 56),(R Z5800 u106 106),(R Z2653 u56 56),(R Z2653 u56 56)⟩,⟨Z3427,Z6580,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3733,(R Z6829 u28 28),(R u1 Z39 1)⟩,⟨Z1278,(R Z4695 u56 56),(R Z7697 u28 28),Z1278⟩,⟨(R (R Z2053 u8 8) u56 56),Z5541,(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨(R u128 Z2868 128),(R Z5978 u83 83),(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨Z315,Z4214,(R Z7089 u82 82),Z315⟩,⟨(R u29 Z1477 29),(R Z5261 u106 106),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2317 109),Z5646,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3031,(R Z6180 u82 82),Z3031,Z3031⟩⟩,⟨⟨Z558,(R Z4390 u103 103),(R Z7311 u82 82),Z558⟩,⟨(R u128 (R u80 Z1642 80) 128),Z5350,(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,⟨(R u113 Z2514 113),(R Z5737 u106 106),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R u128 Z3294 128),(R Z6436 u83 83),(R u128 Z3294 128),(R u128 Z3294 128)⟩⟩,⟨⟨Z1005,Z4572,(R Z7542 u82 82),Z1005⟩,⟨(R u44 Z1838 44),(R Z5460 u56 56),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2673,(R (R (R Z5819 u56 56) u103 103) u106 106),Z2673,Z2673⟩,⟨Z3489,Z6624,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3793,Z6859,(R u1 Z89 1)⟩,⟨Z1346,Z4724,Z7742,Z1346⟩,⟨(R Z2133 u106 106),(R Z5563 u103 103),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u113 Z2921 113),Z6014,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u72 Z383 72),Z4250,Z7128,(R u72 Z383 72)⟩,⟨(R u93 Z1499 93),(R Z5286 u103 103),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2335 45),Z5675,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3050,(R Z6242 u83 83),Z3050,Z3050⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z4450,(R Z7345 u28 28),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨Z1734,Z5379,Z1734,Z1734⟩,⟨(R u49 Z2531 49),(R Z5754 u106 106),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨(R u128 Z3310 128),(R Z6476 u88 88),(R u128 Z3310 128),(R u128 Z3310 128)⟩⟩,⟨⟨(R u93 Z1082 93),Z4609,(R (R Z7578 u28 28) u83 83),(R u93 Z1082 93)⟩,⟨(R u45 Z1873 45),Z5478,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2734,(R Z5836 u103 103),Z2734,Z2734⟩,⟨Z3546,Z6702,Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z141,Z3850,(R Z6949 u82 82),Z141⟩,⟨(R Z1383 u28 28),Z5207,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2231,(R Z5581 u56 56),Z2231,Z2231⟩,⟨Z2970,Z6066,Z2970,Z2970⟩⟩,⟨⟨(R u65 Z446 65),Z4294,(R Z7207 u82 82),(R u65 Z446 65)⟩,⟨(R u93 Z1535 93),Z5305,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2395 45),(R Z5698 u56 56),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u128 Z3096 128),(R (R Z6358 u28 28) u82 82),(R u128 Z3096 128),(R u128 Z3096 128)⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z4511,(R (R Z7492 u82 82) u83 83),(R u80 (R u72 Z823 72) 80)⟩,⟨Z1787,Z5410,Z1787,Z1787⟩,⟨(R u49 Z2588 49),Z5781,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3328,(R Z6524 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R (R Z1143 u82 82) u88 88),(R Z4639 u103 103),(R Z7620 u83 83),(R (R Z1143 u82 82) u88 88)⟩,⟨Z1957,(R Z5499 u56 56),Z1957,Z1957⟩,⟨Z2776,(R Z5852 u106 106),Z2776,Z2776⟩,⟨Z3616,Z6755,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3684,(R Z6810 u83 83),(R u65 Z26 65)⟩,⟨(R (R Z1199 u83 83) u88 88),(R Z4667 u106 106),(R Z7661 u88 88),(R (R Z1199 u83 83) u88 88)⟩,⟨Z1990,Z5526,Z1990,Z1990⟩,⟨Z2817,Z5875,Z2817,Z2817⟩⟩,⟨⟨(R u14 Z265 14),Z3885,Z7013,(R u14 Z265 14)⟩,⟨Z1450,Z5242,Z1450,Z1450⟩,⟨(R u44 (R u12 Z2257 12) 44),(R Z5629 u103 103),(R u44 (R u12 Z2257 12) 44),(R u44 (R u12 Z2257 12) 44)⟩,⟨Z3009,(R Z6128 u28 28),Z3009,Z3009⟩⟩,⟨⟨(R u12 Z519 12),(R Z4354 u56 56),Z7249,(R u12 Z519 12)⟩,⟨(R u93 Z1593 93),Z5331,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2494 49),Z5724,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3211,(R (R Z6408 u28 28) u83 83),Z3211,Z3211⟩⟩,⟨⟨Z959,Z4550,(R Z7522 u82 82),Z959⟩,⟨(R u44 Z1826 44),Z5445,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2661,(R Z5807 u56 56),Z2661,Z2661⟩,⟨Z3452,Z6588,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3741,(R Z6834 u28 28),(R u1 Z43 1)⟩,⟨(R u93 Z1292 93),Z4700,(R Z7707 u28 28),(R u93 Z1292 93)⟩,⟨Z2068,Z5546,Z2068,Z2068⟩,⟨(R u128 Z2874 128),(R Z5986 u28 28),(R u128 Z2874 128),(R u128 Z2874 128)⟩⟩,⟨⟨(R Z321 u8 8),(R Z4225 u106 106),(R Z7093 u82 82),(R Z321 u8 8)⟩,⟨(R u93 Z1486 93),(R Z5270 u106 106),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2321 109),Z5652,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3035,(R Z6190 u28 28),Z3035,Z3035⟩⟩,⟨⟨(R Z562 u76 76),(R Z4406 u56 56),(R (R Z7320 u83 83) u88 88),(R Z562 u76 76)⟩,⟨Z1659,Z5363,Z1659,Z1659⟩,⟨(R u113 Z2518 113),Z5741,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R u128 Z3298 128),(R (R Z6450 u28 28) u88 88),(R u128 Z3298 128),(R u128 Z3298 128)⟩⟩,⟨⟨(R (R (R Z1037 u82 82) u83 83) u88 88),Z4580,(R Z7553 u82 82),(R (R (R Z1037 u82 82) u83 83) u88 88)⟩,⟨Z1850,Z5464,Z1850,Z1850⟩,⟨Z2677,(R Z5823 u103 103),Z2677,Z2677⟩,⟨Z3498,Z6660,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3800,(R Z6887 u82 82),(R u1 Z100 1)⟩,⟨Z1356,Z4731,Z7757,Z1356⟩,⟨(R u44 Z2152 44),(R Z5567 u106 106),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u113 Z2939 113),Z6030,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z4256,Z7139,(R u80 (R u72 Z390 72) 80)⟩,⟨(R u29 (R u14 Z1503 14) 29),(R Z5291 u103 103),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u45 (R u14 Z2339 14) 45),(R Z5681 u103 103),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨(R u44 Z3055 44),(R Z6252 u28 28),(R u44 Z3055 44),(R u44 Z3055 44)⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z4466,Z7356,(R u14 (R Z696 u13 13) 14)⟩,⟨Z1750,(R Z5383 u106 106),Z1750,Z1750⟩,⟨(R u113 Z2551 113),(R (R Z5764 u56 56) u103 103),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨(R u128 Z3314 128),(R Z6484 u88 88),(R u128 Z3314 128),(R u128 Z3314 128)⟩⟩,⟨⟨Z1095,Z4620,(R (R Z7584 u28 28) u83 83),Z1095⟩,⟨(R u109 Z1906 109),(R Z5483 u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2752,(R Z5840 u106 106),Z2752,Z2752⟩,⟨Z3564,(R Z6720 u28 28),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u72 Z174 72),Z3857,(R Z6963 u83 83),(R u72 Z174 72)⟩,⟨Z1392,(R Z5215 u106 106),Z1392,Z1392⟩,⟨(R Z2236 u108 108),Z5585,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z2983,Z6078,Z2983,Z2983⟩⟩,⟨⟨Z459,Z4310,(R Z7219 u83 83),Z459⟩,⟨(R u29 Z1555 29),(R Z5309 u56 56),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2409 109),(R Z5703 u56 56),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z6366 u82 82),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4526 u106 106),(R (R Z7497 u82 82) u83 83),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1799,Z5415,Z1799,Z1799⟩,⟨(R u113 Z2602 113),Z5787,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3339,Z6536,Z3339,Z3339⟩⟩,⟨⟨Z1148,(R Z4647 u103 103),(R (R Z7635 u28 28) u88 88),Z1148⟩,⟨Z1966,(R Z5503 u56 56),Z1966,Z1966⟩,⟨Z2780,Z5856,Z2780,Z2780⟩,⟨Z3632,(R Z6768 u28 28),Z3632,Z3632⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35648 ok35648)
