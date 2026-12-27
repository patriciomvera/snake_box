import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s21992 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 963880277192015907) (lf 57349) (lf 57349)) (node (lf 101717107957927) (lf 1117002666804314176) (lf 101717107957927) (lf 101717107957927)) (node (lf 729175) (lf 936830095749414924) (lf 729175) (lf 729175)) (lf 66528306077785)) (node (node (lf 109960357789828) (lf 109955995140112) (lf 109960357789828) (lf 109960357789828)) (node (lf 16980091053) (lf 1130481581190922252) (lf 16980091053) (lf 16980091053)) (node (lf 15906676901) (lf 7305658333195195957270) (lf 15906676901) (lf 15906676901)) (lf 3522841)) (node (node (lf 153937533927432) (lf 1135017065582231592) (lf 153937533927432) (lf 153937533927432)) (node (lf 57730333810761) (lf 1130537659237564472) (lf 57730333810761) (lf 57730333810761)) (node (lf 132507057873101) (lf 7674737355146901635140) (lf 132507057873101) (lf 132507057873101)) (lf 3162467)) (node (node (lf 103915728511141) (lf 9150503890549486485550) (lf 103915728511141) (lf 103915728511141)) (node (lf 13624729743) (lf 8559964864919107715080) (lf 13624729743) (lf 13624729743)) (lf 1085497268139327664) (lf 10939269160))) (node (node (node (lf 7158066364012550996100) (lf 1080981565829988419) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 66524279136309) (lf 1144050653250650176) (lf 66524279136309) (lf 66524279136309)) (node (lf 1810635) (lf 7969930265536739541004) (lf 1810635) (lf 1810635)) (lf 1121531563521933528)) (node (node (lf 112159649513604) (lf 1144026463994478608) (lf 112159649513604) (lf 112159649513604)) (node (lf 1441187619047702584) (lf 16845488142) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16040927463) (lf 135249997512726) (lf 16040927463) (lf 16040927463)) (lf 3457327)) (node (node (lf 88255274378863047984037892) (lf 7895990184446622285868) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 128107132035269) (lf 16846028880) (lf 128107132035269) (lf 128107132035269)) (node (lf 9298240007368016167084) (lf 129755526299716) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3457393)) (node (node (lf 97318524510351) (lf 900818886352961588) (lf 97318524510351) (lf 97318524510351)) (node (lf 12396716465226405969936) (lf 91268592222216) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 112434676557187077582389300) (lf 918828892922937388))) (node (node (node (lf 13221798021) (lf 98959536488464) (lf 13221798021) (lf 13221798021)) (node (lf 16644513974) (lf 9298122895628379537484) (lf 16644513974) (lf 16644513974)) (node (lf 106994141370981130044981282) (lf 936831195797913622) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 1139548161054703804)) (node (node (lf 1224988445433233416) (lf 95661806960680) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1026932878649893058) (lf 1130511268676403222) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 108807456308923179341512744) (lf 828759099599945766) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3293509)) (node (node (lf 1035927981531652258) (lf 7896107278036934131756) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1925323) (lf 1130538762775740532) (lf 1925323) (lf 1925323)) (node (lf 140203907735727) (lf 127557308317776) (lf 140203907735727) (lf 140203907735727)) (lf 3506557)) (node (node (lf 1466419) (lf 8855401024664405458996) (lf 1466419) (lf 1466419)) (node (lf 1089988771729391762) (lf 9002893888271801679880) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 66528440377399) (lf 1135006073083625524))) (node (node (node (lf 10134610055) (lf 95661806960656) (lf 10134610055) (lf 10134610055)) (node (lf 2056371) (lf 1130481580922486792) (lf 2056371) (lf 2056371)) (node (lf 1876069) (lf 972885281584382020) (lf 1876069) (lf 1876069)) (lf 3449251)) (node (node (lf 10256777044238822162438) (lf 963870381587218472) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 44535120453701) (lf 138001058758712) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906726059) (lf 14496956504) (lf 15906726059) (lf 15906726059)) (lf 3391829)) (node (node (lf 11745468587) (lf 9372080991117006307372) (lf 11745468587) (lf 11745468587)) (node (lf 114912724033677) (lf 78074452492296) (lf 114912724033677) (lf 114912724033677)) (lf 1657386792662138960) (lf 109962102112272)) (node (node (lf 134702591025317) (lf 8855337975369133785142) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804250415315) (lf 9003056017858387312648) (lf 135804250415315) (lf 135804250415315)) (lf 140204310421687) (lf 112163272884288)))) (node (node (node (node (lf 1204357) (lf 1080973872671359048) (lf 1204357) (lf 1204357)) (node (lf 135802102669479) (lf 1080976068271767616) (lf 135802102669479) (lf 135802102669479)) (node (lf 991321) (lf 1107966881589805068) (lf 991321) (lf 991321)) (lf 13872496543862660726840)) (node (node (lf 9597722763) (lf 136347495432208) (lf 9597722763) (lf 9597722763)) (node (lf 8523358271) (lf 1130504670935449612) (lf 8523358271) (lf 8523358271)) (node (lf 9003074085041038983332) (lf 101165136543766) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3473693)) (node (node (lf 19059408908) (lf 1135019264605519912) (lf 19059408908) (lf 19059408908)) (node (lf 99135754527527676485877828) (lf 1130531062973005892) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 130307900154029) (lf 7969930296323065118788) (lf 130307900154029) (lf 130307900154029)) (lf 3211625)) (node (node (lf 130304812916909) (lf 9298122879135705120814) (lf 130304812916909) (lf 130304812916909)) (node (lf 130855844003982) (lf 792723703497785352) (lf 130855844003982) (lf 130855844003982)) (lf 16577880275) (lf 109964249595944))) (node (node (node (lf 2483134469) (lf 1135024764781297750) (lf 2483134469) (lf 2483134469)) (node (lf 3825655849) (lf 9150503904843137646664) (lf 3825655849) (lf 3825655849)) (node (lf 2056395) (lf 118756651761676) (lf 2056395) (lf 2056395)) (lf 2056315)) (node (node (lf 112161729912964) (lf 1144031961552699408) (lf 112161729912964) (lf 112161729912964)) (node (lf 565315) (lf 138001058529336) (lf 565315) (lf 565315)) (node (lf 16577847527) (lf 91270471270436) (lf 16577847527) (lf 16577847527)) (lf 3424567)) (node (node (lf 125906229502117) (lf 8855247897879028072492) (lf 125906229502117) (lf 125906229502117)) (node (lf 128106595131529) (lf 1130537661385048152) (lf 128106595131529) (lf 128106595131529)) (node (lf 9298240007367613317292) (lf 8560226107782356140102) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3252619)) (node (node (lf 131403519221903) (lf 1116991671687970868) (lf 131403519221903) (lf 131403519221903)) (node (lf 1712329) (lf 11812274184) (lf 1712329) (lf 1712329)) (lf 139104933028069) (lf 1144008874291871788))) (node (node (node (lf 1543577607) (lf 136347495235600) (lf 1543577607) (lf 1543577607)) (node (lf 1007677) (lf 9372026965513663807564) (lf 1007677) (lf 1007677)) (node (lf 1876163) (lf 972868788909965350) (lf 1876163) (lf 1876163)) (lf 69826975227999)) (node (node (lf 14161191059) (lf 1144009971319816232) (lf 14161191059) (lf 14161191059)) (node (lf 1026932878448541828) (lf 16845553686) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 136905372803303) (lf 7674728331454972461094) (lf 136905372803303) (lf 136905372803303)) (lf 3293511)) (node (node (lf 31338833174565) (lf 9371846803936382615596) (lf 31338833174565) (lf 31338833174565)) (node (lf 59928551710789) (lf 6051162634893771505672) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040943791) (lf 127557845188696) (lf 16040943791) (lf 16040943791)) (lf 3408255)) (node (node (lf 16308936883) (lf 9298239976024551850036) (lf 16308936883) (lf 16308936883)) (node (lf 186922882973764) (lf 7969885227341442498568) (lf 186922882973764) (lf 186922882973764)) (lf 69826975260759) (lf 900819985864613942))) (node (node (node (lf 13355901063) (lf 819754091852234768) (lf 13355901063) (lf 13355901063)) (node (lf 4362575925) (lf 138000521560072) (lf 4362575925) (lf 4362575925)) (node (lf 7047258149) (lf 1044943975134068806) (lf 7047258149) (lf 7047258149)) (lf 3178761)) (node (node (lf 14429642887) (lf 1144014369366392872) (lf 14429642887) (lf 14429642887)) (node (lf 48933703852103) (lf 138003206242392) (lf 48933703852103) (lf 48933703852103)) (node (lf 68727060930667) (lf 9002893914660080746552) (lf 68727060930667) (lf 68727060930667)) (lf 3359063)) (node (node (lf 15772016811) (lf 7896026214343152943150) (lf 15772016811) (lf 15772016811)) (node (lf 130305886822541) (lf 828743704423890952) (lf 130305886822541) (lf 130305886822541)) (lf 132507192107185) (lf 112155286855696)) (node (node (lf 6936804533563976614036) (lf 8855355989767643299894) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804250415255) (lf 130851011411976) (lf 135804250415255) (lf 135804250415255)) (lf 135805189939383) (lf 117660831105088)))) (node (node (node (node (lf 1204359) (lf 1135017065582231619) (lf 1204359) (lf 1204359)) (node (lf 9076653869361651925158) (lf 1080981565829988416) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 136903762043081) (lf 792723703766220812) (lf 136903762043081) (lf 136903762043081)) (lf 136905775554745)) (node (node (lf 1155085) (lf 963880277192015888) (lf 1155085) (lf 1155085)) (node (lf 12819292335) (lf 1130531059214909452) (lf 12819292335) (lf 12819292335)) (node (lf 7047274567) (lf 108861718052886) (lf 7047274567) (lf 7047274567)) (lf 3195173)) (node (node (lf 12751913102) (lf 1144031961552699432) (lf 12751913102) (lf 12751913102)) (node (lf 128106595147973) (lf 1130538759554515012) (lf 128106595147973) (lf 128106595147973)) (node (lf 139104396091597) (lf 9076734940747651481668) (lf 139104396091597) (lf 139104396091597)) (lf 3195245)) (node (node (lf 6936768500368374268044) (lf 9298276001523035996206) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 62127843418185) (lf 90169080578056) (lf 62127843418185) (lf 62127843418185)) (lf 8121131123) (lf 138549404860456))) (node (node (node (lf 10000343173) (lf 1117024659922944112) (lf 10000343173) (lf 10000343173)) (node (lf 66524816023605) (lf 9150666034429723279432) (lf 66524816023605) (lf 66524816023605)) (node (lf 16980353229) (lf 6125057700878335901710) (lf 16980353229) (lf 16980353229)) (lf 2089211)) (node (node (lf 11745222795) (lf 1135043453861691408) (lf 11745222795) (lf 11745222795)) (node (lf 1614019) (lf 138004548190316) (lf 1614019) (lf 1614019)) (node (lf 16577781927) (lf 101166076067876) (lf 16577781927) (lf 16577781927)) (lf 3440961)) (node (node (lf 1026919682161262724) (lf 900814488306450476) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8560262142083443769540) (lf 1130537662458789992) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 69826572574767) (lf 127556637229126) (lf 69826572574767) (lf 69826572574767)) (lf 3449251)) (node (node (lf 8781505959783715651726) (lf 7896107282434980642868) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 16174948557) (lf 8560117987306438590472) (lf 16174948557) (lf 16174948557)) (lf 1135043461982863588) (lf 1116988373153112110))) (node (node (node (lf 4764852231) (lf 819749693805658128) (lf 4764852231) (lf 4764852231)) (node (lf 1564861) (lf 9298276023513268551766) (lf 1564861) (lf 1564861)) (node (lf 1892547) (lf 1441940) (lf 1892547) (lf 1892547)) (lf 115457101795695841518534718)) (node (node (lf 98966046916740) (lf 918833285130780712) (lf 98966046916740) (lf 98966046916740)) (node (lf 98531217821732469624815622) (lf 1130504672680280102) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 136905372803273) (lf 118758396592166) (lf 136905372803273) (lf 136905372803273)) (lf 3391821)) (node (node (lf 57728185999399) (lf 9298077842039919706156) (lf 57728185999399) (lf 57728185999399)) (node (lf 59928551661581) (lf 7969624018563054534664) (lf 59928551661581) (lf 59928551661581)) (node (lf 17114718383) (lf 134156257230956) (lf 17114718383) (lf 17114718383)) (lf 3539327)) (node (node (lf 1482805) (lf 900819985864589366) (lf 1482805) (lf 1482805)) (node (lf 1761367) (lf 7969930263337716285448) (lf 1761367) (lf 1761367)) (lf 136905775538391) (lf 1116992774085738550))) (node (node (node (lf 1140924421) (lf 1080962874132037648) (lf 1140924421) (lf 1140924421)) (node (lf 4094074925) (lf 1130517864806744072) (lf 4094074925) (lf 4094074925)) (node (lf 7852564517) (lf 13959856208) (lf 7852564517) (lf 7852564517)) (lf 3326221)) (node (node (lf 3825393673) (lf 131948912050216) (lf 3825393673) (lf 3825393673)) (node (lf 48933166964745) (lf 138005085290612) (lf 48933166964745) (lf 48933166964745)) (node (lf 62129722662989) (lf 8560226100085774745656) (lf 62129722662989) (lf 62129722662989)) (lf 3539287)) (node (node (lf 11068532857727317475340) (lf 1116988373153087534) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 8707854109071898132620) (lf 1044916486538067976) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 132507057856721) (lf 136347495456784)) (node (node (lf 9002857884217955877012) (lf 9298122883533751631926) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1108004270019068102) (lf 6789041407241773760524) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 9150697582724241866934) (lf 136347495456832)))) (node (node (node (node (lf 1335435) (lf 1117004868713644108) (lf 1335435) (lf 1335435)) (node (lf 9076653868811560468630) (lf 1117024657037197376) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778315) (lf 11812306956) (lf 778315) (lf 778315)) (lf 136905641238745)) (node (node (lf 5167751181) (lf 1144024264971190288) (lf 5167751181) (lf 5167751181)) (node (lf 17114325167) (lf 1130494775464869902) (lf 17114325167) (lf 17114325167)) (node (lf 7449927719) (lf 127553416003606) (lf 7449927719) (lf 7449927719)) (lf 3211559)) (node (node (lf 1368227) (lf 1144052852273938472) (lf 1368227) (lf 1368227)) (node (lf 128107668906183) (lf 1130538759688732742) (lf 128107668906183) (lf 128107668906183)) (node (lf 139104127590573) (lf 118760409858116) (lf 139104127590573) (lf 139104127590573)) (lf 3285391)) (node (node (lf 1433647) (lf 7896026217641687826484) (lf 1433647) (lf 1433647)) (node (lf 1513271052884082760) (lf 7674593206973476683784) (lf 1513271052884082760) (lf 1513271052884082760)) (lf 68727597867061) (lf 94568939257900))) (node (node (node (lf 11074117765) (lf 1144050653250650179) (lf 11074117765) (lf 11074117765)) (node (lf 8120705081) (lf 9372062992111659581512) (lf 8120705081) (lf 8120705081)) (node (lf 1777873) (lf 11812323342) (lf 1777873) (lf 1777873)) (lf 1711436586065690684)) (node (node (lf 9346855575561) (lf 900814488306286632) (lf 9346855575561) (lf 9346855575561)) (node (lf 1613893) (lf 2056340) (lf 1613893) (lf 1613893)) (node (lf 66528037642313) (lf 8560262117887677497380) (lf 66528037642313) (lf 66528037642313)) (lf 3547567)) (node (node (lf 88859811120682653817520134) (lf 1116987273641459756) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8560262142083443753096) (lf 16846258284) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 132507192090799) (lf 8560262142076933308496) (lf 132507192090799) (lf 132507192090799)) (lf 3391869)) (node (node (lf 11879694508) (lf 9371846808334429126708) (lf 11879694508) (lf 11879694508)) (node (lf 679955) (lf 7674728314962298044424) (lf 679955) (lf 679955)) (lf 1135041812513980596) (lf 918833290969448500))) (node (node (node (lf 9597689991) (lf 1080958476085461008) (lf 9597689991) (lf 9597689991)) (node (lf 1564851) (lf 9372063014101892137072) (lf 1564851) (lf 1564851)) (node (lf 1925283) (lf 1044936278552674360) (lf 1925283) (lf 1925283)) (lf 140204511772862)) (node (node (lf 98966046916740) (lf 1144013269854748712) (lf 98966046916740) (lf 98966046916740)) (node (lf 13490512007) (lf 1130531060959739942) (lf 13490512007) (lf 13490512007)) (node (lf 1117024664621465800) (lf 1044936280431722552) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3178833)) (node (node (lf 57727112224777) (lf 9150666019036560490540) (lf 57727112224777) (lf 57727112224777)) (node (lf 12249124497688531337228) (lf 6124958618387998687240) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 62129856946257) (lf 100066497314832)) (node (node (lf 101716973740197) (lf 1116992771199598646) (lf 101716973740197) (lf 101716973740197)) (node (lf 65426780905495) (lf 114358336749576) (lf 65426780905495) (lf 65426780905495)) (lf 140204444672183) (lf 109955995164736))) (node (node (node (lf 79791760605864921497911300) (lf 963870381587218448) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8389107757) (lf 1130534357481406472) (lf 8389107757) (lf 8389107757)) (node (lf 15638241477) (lf 15570468968) (lf 15638241477) (lf 15638241477)) (lf 3293463)) (node (node (lf 153935386165256) (lf 918844280247222312) (lf 153935386165256) (lf 153935386165256)) (node (lf 44535120437257) (lf 1130512370469748792) (lf 44535120437257) (lf 44535120437257)) (node (lf 68726792233005) (lf 127555697705016) (lf 68726792233005) (lf 68726792233005)) (lf 3490139)) (node (node (lf 97318390292621) (lf 9150485876150976970798) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040730823) (lf 7231799291609604079624) (lf 16040730823) (lf 16040730823)) (lf 1085498367919587536) (lf 139646432993296)) (node (node (lf 65424767508519) (lf 9372080996614564446262) (lf 65424767508519) (lf 65424767508519)) (node (lf 1108003719927611542) (lf 96766956503052) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 66528440393833) (lf 139646432993344))))) (node (node (node (node (node (lf 286725) (lf 963880282359513160) (lf 286725) (lf 286725)) (node (lf 101717107957911) (lf 1135017065582231616) (lf 101717107957911) (lf 101717107957911)) (node (lf 5973401673) (lf 972858892768444428) (lf 5973401673) (lf 5973401673)) (lf 66528306077753)) (node (node (lf 13422895238) (lf 112155286831120) (lf 13422895238) (lf 13422895238)) (node (lf 1564735) (lf 137998642544652) (lf 1564735) (lf 1564735)) (node (lf 16443547845) (lf 9076545764274534137878) (lf 16443547845) (lf 16443547845)) (lf 3375389)) (node (node (lf 19059408908) (lf 1144024264971190312) (lf 19059408908) (lf 19059408908)) (node (lf 48933703852041) (lf 16845832248) (lf 48933703852041) (lf 48933703852041)) (node (lf 132507057873069) (lf 7969885260326791331908) (lf 132507057873069) (lf 132507057873069)) (lf 3195235)) (node (node (lf 97318390243469) (lf 9371864819434403758126) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040648847) (lf 9076473698983914684424) (lf 16040648847) (lf 16040648847)) (lf 7986913395) (lf 109955994943523))) (node (node (node (lf 872488965) (lf 1117010366271782998) (lf 872488965) (lf 872488965)) (node (lf 35737953558569) (lf 1144052852273938496) (lf 35737953558569) (lf 35737953558569)) (node (lf 2056413) (lf 8707800028486463782924) (lf 2056413) (lf 2056413)) (lf 1121531563521933496)) (node (node (lf 918828891447050372) (lf 1080981565829988368) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 175926223028284) (lf 137998776827926) (lf 175926223028284) (lf 175926223028284)) (node (lf 16577798375) (lf 792724804888477732) (lf 16577798375) (lf 16577798375)) (lf 3424565)) (node (node (lf 88255274414891845003001860) (lf 810742495222071340) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 114912455598217) (lf 1130531064315183192) (lf 114912455598217) (lf 114912455598217)) (node (lf 8855504637150434525356) (lf 130855037943876) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3482023)) (node (node (lf 105015240155303) (lf 918833285130879028) (lf 105015240155303) (lf 105015240155303)) (node (lf 14027432137) (lf 828759097586679816) (lf 14027432137) (lf 14027432137)) (lf 139104933028083) (lf 918841537910636588))) (node (node (node (lf 7231862348606289805445) (lf 100059182333968) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 16644513972) (lf 9371909871923351961676) (lf 16644513972) (lf 16644513972)) (node (lf 1892581) (lf 10067542038) (lf 1892581) (lf 1892581)) (lf 1139548161054572732)) (node (node (lf 1225023080250851340) (lf 900815587817930792) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 918844288368394372) (lf 1130531059885998102) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 108807751456828358694338600) (lf 1044931881714122790) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3162439)) (node (node (lf 1035923583015338118) (lf 8855337969871575646252) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1663115) (lf 16846323828) (lf 1663115) (lf 1663115)) (node (lf 16175194287) (lf 129756331606096) (lf 16175194287) (lf 16175194287)) (lf 3539325)) (node (node (lf 3691421747) (lf 9150548929844295155764) (lf 3691421747) (lf 3691421747)) (node (lf 7852417093) (lf 9076680864566774104072) (lf 7852417093) (lf 7852417093)) (lf 69827109511255) (lf 1144013272338382900))) (node (node (node (lf 11208351879) (lf 900815587817930768) (lf 11208351879) (lf 11208351879)) (node (lf 2056363) (lf 137998642511880) (lf 2056363) (lf 2056363)) (node (lf 7315726437) (lf 1044942875622441028) (lf 7315726437) (lf 7315726437)) (lf 3482023)) (node (node (lf 12282159251) (lf 1080963973643681832) (lf 12282159251) (lf 12282159251)) (node (lf 48933166964805) (lf 138001864065092) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040943819) (lf 15570698344) (lf 16040943819) (lf 16040943819)) (lf 3424597)) (node (node (lf 11611234443) (lf 7379508373079091216430) (lf 11611234443) (lf 11611234443)) (node (lf 130306155323533) (lf 738671711876317192) (lf 130306155323533) (lf 130306155323533)) (lf 1657386792527921232) (lf 109955995164688)) (node (node (lf 134702591025301) (lf 9150485880549023481910) (lf 134702591025301) (lf 134702591025301)) (node (lf 119311441748119) (lf 9076842994153359736840) (lf 119311441748119) (lf 119311441748119)) (lf 140204310323415) (lf 117653516058659)))) (node (node (node (node (lf 1335429) (lf 1080973874818842696) (lf 1335429) (lf 1335429)) (node (lf 135802102669463) (lf 1117004865827602496) (lf 135802102669463) (lf 135802102669463)) (node (lf 8120901705) (lf 9933258764) (lf 8120901705) (lf 8120901705)) (lf 13872496542763149099064)) (node (node (lf 11476770955) (lf 138546787123216) (lf 11476770955) (lf 11476770955)) (node (lf 4228309039) (lf 1130512367516958732) (lf 4228309039) (lf 4228309039)) (node (lf 1892455) (lf 7674728322658879438870) (lf 1892455) (lf 1892455)) (lf 3490077)) (node (node (lf 19059408908) (lf 1144026463994478632) (lf 19059408908) (lf 19059408908)) (node (lf 99135164195684672269221896) (lf 1130533261996294212) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 139104396091621) (lf 8560226106682844512324) (lf 139104396091621) (lf 139104396091621)) (lf 3228009)) (node (node (lf 130304007577741) (lf 9371909855430677545006) (lf 130304007577741) (lf 130304007577741)) (node (lf 130855843971214) (lf 6789140484234552836104) (lf 130855843971214) (lf 130855843971214)) (lf 9224480056519836713138) (lf 112155286634531))) (node (node (node (lf 4630618117) (lf 1135024762163740739) (lf 4630618117) (lf 4630618117)) (node (lf 8120639543) (lf 9371864833728054919240) (lf 8120639543) (lf 8120639543)) (node (lf 137453719142602) (lf 127552744914956) (lf 137453719142602) (lf 137453719142602)) (lf 1024123)) (node (node (lf 1171471) (lf 1117024657037197328) (lf 1171471) (lf 1171471)) (node (lf 581699) (lf 138001863835716) (lf 581699) (lf 581699)) (node (lf 16040911047) (lf 828759099465728036) (lf 16040911047) (lf 16040911047)) (lf 3350935)) (node (node (lf 810742502000967812) (lf 819749694476828716) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 128107668971721) (lf 1130538760896692312) (lf 128107668971721) (lf 128107668971721)) (node (lf 1957999) (lf 114362497499206) (lf 1957999) (lf 1957999)) (lf 3277175)) (node (node (lf 131403384938639) (lf 1135006070465888308) (lf 131403384938639) (lf 131403384938639)) (node (lf 16174948553) (lf 7231952413996934955016) (lf 16174948553) (lf 16174948553)) (lf 139104933028021) (lf 95668450885678))) (node (node (node (lf 2617319431) (lf 138546786926608) (lf 2617319431) (lf 2617319431)) (node (lf 516147) (lf 9372062994310682837068) (lf 516147) (lf 516147)) (node (lf 1876131) (lf 107763951894596) (lf 1876131) (lf 1876131)) (lf 14093884496544902529086)) (node (node (lf 12013723795) (lf 819754091852234792) (lf 12013723795) (lf 12013723795)) (node (lf 1630279) (lf 138000521789476) (lf 1630279) (lf 1630279)) (node (lf 136904835915977) (lf 9002902911963730853926) (lf 136904835915977) (lf 136904835915977)) (lf 3342663)) (node (node (lf 22542605918217) (lf 7896125292435443646508) (lf 22542605918217) (lf 22542605918217)) (node (lf 59928820162629) (lf 6124949611188743929864) (lf 59928820162629) (lf 59928820162629)) (node (lf 17114718439) (lf 129756868477016) (lf 17114718439) (lf 17114718439)) (lf 3441023)) (node (node (lf 12282388627) (lf 9372026952319524274228) (lf 12282388627) (lf 12282388627)) (node (lf 186924762071122) (lf 8560181037701221892104) (lf 186924762071122) (lf 186924762071122)) (lf 69826975031351) (lf 918834390481076278))) (node (node (node (lf 13356032135) (lf 98960341893136) (lf 13356032135) (lf 13356032135)) (node (lf 4362575917) (lf 1130504670667014152) (lf 4362575917) (lf 4362575917)) (node (lf 7315693637) (lf 972891878654148688) (lf 7315693637) (lf 7315693637)) (lf 3211529)) (node (node (lf 14429905047) (lf 109955995140136) (lf 14429905047) (lf 14429905047)) (node (lf 57729796874311) (lf 138004279984232) (lf 57729796874311) (lf 57729796874311)) (node (lf 62129722712141) (lf 107764488110136) (lf 62129722712141) (lf 62129722712141)) (lf 3408215)) (node (node (lf 8633859947400709554314) (lf 900815587818078254) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8707854109071898132676) (lf 882786899952435208) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 132507192074449) (lf 117653516083216)) (node (node (lf 9002857885867424759972) (lf 9298077847537477845046) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 118211661586583) (lf 134149546344456) (lf 118211661586583) (lf 118211661586583)) (lf 9372063017957968363734) (lf 131952334995520)))) (node (node (node (node (lf 1335431) (lf 1135017070347386952) (lf 1335431) (lf 1335431)) (node (lf 9076653869361651925142) (lf 1117010363385823296) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16711885001) (lf 8707601870102859120652) (lf 16711885001) (lf 16711885001)) (lf 136905775456473)) (node (node (lf 3020038157) (lf 1080973869248479248) (lf 3020038157) (lf 3020038157)) (node (lf 1564855) (lf 1130533258238197772) (lf 1564855) (lf 1564855)) (node (lf 7047274535) (lf 8560226081394077073430) (lf 7047274535) (lf 7047274535)) (lf 3227941)) (node (node (lf 303139) (lf 1135039055815114792) (lf 303139) (lf 303139)) (node (lf 110514274869385) (lf 16845930564) (lf 110514274869385) (lf 110514274869385)) (node (lf 139104396091565) (lf 114362363281476) (lf 139104396091565) (lf 139104396091565)) (lf 3244397)) (node (node (lf 8707709976289488486564) (lf 9372080992216517935150) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 44535388905489) (lf 792724803009429512) (lf 44535388905489) (lf 44535388905489)) (lf 8389566579) (lf 139648916504616))) (node (node (node (lf 11074084997) (lf 1144046257687216240) (lf 11074084997) (lf 11074084997)) (node (lf 3825639465) (lf 9298239987019668127816) (lf 3825639465) (lf 3825639465)) (node (lf 8523604055) (lf 8560027918612425900046) (lf 8523604055) (lf 8523604055)) (lf 2056435)) (node (node (lf 11745222791) (lf 1144050653250650128) (lf 11745222791) (lf 11745222791)) (node (lf 1630403) (lf 138004682408046) (lf 1630403) (lf 1630403)) (node (lf 15503777959) (lf 107763145932836) (lf 15503777959) (lf 15503777959)) (lf 3473729)) (node (node (lf 30239724216359) (lf 918828887084367916) (lf 30239724216359) (lf 30239724216359)) (node (lf 7969930299079227113608) (lf 16846225512) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 13503521126143666995246) (lf 129755660517446) (lf 13503521126143666995246) (lf 13503521126143666995246)) (lf 3187075)) (node (node (lf 8781505959783715618958) (lf 8855337974269622157364) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16174948553) (lf 9076626821371245559816) (lf 16174948553) (lf 16174948553)) (lf 9298276040563618513076) (lf 819754099167117364))) (node (node (node (lf 2617434119) (lf 94562295316496) (lf 2617434119) (lf 2617434119)) (node (lf 1548467) (lf 9372062999808240975958) (lf 1548467) (lf 1548467)) (node (lf 1892515) (lf 882806691967041592) (lf 1892515) (lf 1892515)) (lf 140204310388927)) (node (node (lf 10000416900) (lf 963869282075574312) (lf 10000416900) (lf 10000416900)) (node (lf 12027736550504384708614) (lf 1130511269750145062) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1117024664621465828) (lf 127554489745446) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3440973)) (node (node (lf 57727112241161) (lf 9371864818334892130348) (lf 57727112241161) (lf 57727112241161)) (node (lf 12249124497688531386436) (lf 8559919828922833928200) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 9372026984762366017710) (lf 135255768875116) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 4496621584)) (node (node (lf 64325255864357) (lf 918834384642506806) (lf 64325255864357) (lf 64325255864357)) (node (lf 65426915254343) (lf 8560226073697495678984) (lf 65426915254343) (lf 65426915254343)) (lf 136905775538359) (lf 1116992771199623222))) (node (node (node (lf 2751602697) (lf 100059853537296) (lf 2751602697) (lf 2751602697)) (node (lf 499765) (lf 1130522262853320712) (lf 499765) (lf 499765)) (node (lf 6778560549) (lf 1044953870738718808) (lf 6778560549) (lf 6778560549)) (lf 3408145)) (node (node (lf 5972877321) (lf 136347495432232) (lf 5972877321) (lf 5972877321)) (node (lf 57729259986953) (lf 138005219508342) (lf 57729259986953) (lf 57729259986953)) (node (lf 68727060930637) (lf 9076734934150581715000) (lf 68727060930637) (lf 68727060930637)) (lf 3359067)) (node (node (lf 11068532865973856059404) (lf 1135002771931004974) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 8707854107422429315212) (lf 9933225992) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 132507057856689) (lf 138549404860432)) (node (node (lf 9002857885867424645268) (lf 9371909859828724056118) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 972895731106496662) (lf 78074720927756) (lf 972895731106496662) (lf 972895731106496662)) (lf 9372063017957162926262) (lf 136352529055808)))) (node (node (node (node (lf 1597579) (lf 1117004870861127756) (lf 1597579) (lf 1597579)) (node (lf 1515577) (lf 1135039055815114816) (lf 1515577) (lf 1515577)) (node (lf 680011) (lf 7674674273965792755724) (lf 680011) (lf 680011)) (lf 136905641238713)) (node (node (lf 81000834017446539126980612) (lf 963882476215304208) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 2089151) (lf 1130533258372415502) (lf 2089151) (lf 2089151)) (node (lf 7986798663) (lf 129752439291926) (lf 7986798663) (lf 7986798663)) (lf 3309863)) (node (node (lf 1400995) (lf 783720897457799212) (lf 1400995) (lf 1400995)) (node (lf 119310502125705) (lf 16845946950) (lf 119310502125705) (lf 119310502125705)) (node (lf 130307497500845) (lf 8707908145663846449220) (lf 130307497500845) (lf 130307497500845)) (lf 3342703)) (node (node (lf 61026049777679) (lf 8855256909476329340980) (lf 61026049777679) (lf 61026049777679)) (node (lf 1513254010118275088) (lf 7969741112153366380552) (lf 1513254010118275088) (lf 1513254010118275088)) (lf 8121131061) (lf 94562496806956))) (node (node (node (lf 13221601413) (lf 1144052854756982908) (lf 13221601413) (lf 13221601413)) (node (lf 8120639529) (lf 9372081006510169096264) (lf 8120639529) (lf 8120639529)) (node (lf 14765719760) (lf 7674674275065304383502) (lf 14765719760) (lf 14765719760)) (lf 139104664527069)) (node (node (lf 44531361898509) (lf 918828887084204072) (lf 44531361898509) (lf 44531361898509)) (node (lf 5167980613) (lf 1130494776001740822) (lf 5167980613) (lf 5167980613)) (node (lf 66528037642281) (lf 118758262374436) (lf 66528037642281) (lf 66528037642281)) (lf 3178821)) (node (node (lf 88859811120685952352403462) (lf 1135001672419377196) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1663051) (lf 1130537662861443182) (lf 1663051) (lf 1663051)) (node (lf 16175194343) (lf 118761215164496) (lf 16175194343) (lf 16175194343)) (lf 3416479)) (node (node (lf 131953275027628) (lf 7896125296833490157620) (lf 131953275027628) (lf 131953275027628)) (node (lf 16309215443) (lf 7969876220142187741192) (lf 16309215443) (lf 16309215443)) (lf 1135043461982748852) (lf 963869287243235380))) (node (node (node (lf 10134560903) (lf 1116987273641295888) (lf 10134560903) (lf 10134560903)) (node (lf 1564843) (lf 9372081028500401651824) (lf 1564843) (lf 1564843)) (node (lf 1990851) (lf 12349243448) (lf 1990851) (lf 1990851)) (lf 140204511707326)) (node (node (lf 12080816260) (lf 100059853537320) (lf 12080816260) (lf 12080816260)) (node (lf 14430036103) (lf 1130533259983028262) (lf 14430036103) (lf 14430036103)) (node (lf 1117024664621449416) (lf 12349472824) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3211601)) (node (node (lf 57728185999369) (lf 9298239971626505338924) (lf 57728185999369) (lf 57728185999369)) (node (lf 130305886871749) (lf 792711608869699592) (lf 130305886871749) (lf 130305886871749)) (lf 62129856913489) (lf 10939269136)) (node (node (lf 99517816152213) (lf 1135007169977516086) (lf 99517816152213) (lf 99517816152213)) (node (lf 103366625961301253300994070) (lf 8560262102494514708488) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 136905775440055) (lf 109964249595968))) (node (node (node (lf 9195012228) (lf 1080963973643681808) (lf 9195012228) (lf 9195012228)) (node (lf 1024061) (lf 1130537656016338952) (lf 1024061) (lf 1024061)) (node (lf 15638241445) (lf 16375775348) (lf 15638241445) (lf 15638241445)) (lf 3408153)) (node (node (lf 153937533648904) (lf 963880277192015912) (lf 153937533648904) (lf 153937533648904)) (node (lf 57730333745221) (lf 1130531062167699512) (lf 57730333745221) (lf 57730333745221)) (node (lf 110016824881924623630630988) (lf 129754720993336) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3539291)) (node (node (lf 130304007577771) (lf 9298059828740921819182) (lf 130304007577771) (lf 130304007577771)) (node (lf 14027382927) (lf 7305586267904576503816) (lf 14027382927) (lf 14027382927)) (lf 1085498367919587504) (lf 94560953106467)) (node (node (lf 65424767508503) (lf 918844280247222336) (lf 65424767508503) (lf 65424767508503)) (node (lf 1777753) (lf 828743704692326412) (lf 1777753) (lf 1777753)) (lf 66528440393785) (lf 139651063988288))))) (node (node (node (node (node (lf 1106053) (lf 963880277192015939) (lf 1106053) (lf 1106053)) (node (lf 105015777091751) (lf 1144024264971190336) (lf 105015777091751) (lf 105015777091751)) (node (lf 8120901719) (lf 1044916486806503436) (lf 8120901719) (lf 8120901719)) (lf 66527500640313)) (node (node (lf 13422895236) (lf 117653516058640) (lf 13422895236) (lf 13422895236)) (node (lf 4362592311) (lf 1130494775330652172) (lf 4362592311) (lf 4362592311)) (node (lf 16443547813) (lf 91269531746326) (lf 16443547813) (lf 16443547813)) (lf 3391773)) (node (node (lf 2326540) (lf 1080976068271767592) (lf 2326540) (lf 2326540)) (node (lf 57729796874249) (lf 1130512371275055172) (lf 57729796874249) (lf 57729796874249)) (node (lf 139104127639757) (lf 8560181070686570725444) (lf 139104127639757) (lf 139104127639757)) (lf 3342691)) (node (node (lf 130304007577765) (lf 8855401021365870575662) (lf 130304007577765) (lf 130304007577765)) (node (lf 130855844004038) (lf 82472499068936) (lf 130855844004038) (lf 130855844004038)) (lf 16577896691) (lf 109962102112296))) (node (node (node (lf 2483101701) (lf 1117010363385823299) (lf 2483101701) (lf 2483101701)) (node (lf 4362543159) (lf 7896125307828606435400) (lf 4362543159) (lf 4362543159)) (node (lf 1728715) (lf 9076734909961325903884) (lf 1728715) (lf 1728715)) (lf 1121531562716496056)) (node (node (lf 112161729912970) (lf 1117010363385823248) (lf 112161729912970) (lf 112161729912970)) (node (lf 175926223028280) (lf 137999850569766) (lf 175926223028280) (lf 175926223028280)) (node (lf 15638257863) (lf 6789149506826970382372) (lf 15638257863) (lf 15638257863)) (lf 3506485)) (node (node (lf 88255274414894044026257412) (lf 7379508371979579588652) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 128107668906181) (lf 1130533263338471512) (lf 128107668906181) (lf 128107668906181)) (node (lf 9298240007368015970476) (lf 134153572876356) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3539313)) (node (node (lf 97318524477583) (lf 963869282075672628) (lf 97318524477583) (lf 97318524477583)) (node (lf 1712333) (lf 936845488643768328) (lf 1712333) (lf 1712333)) (lf 136905641320629) (lf 1116987276527599660))) (node (node (node (lf 1105927) (lf 4295294992) (lf 1105927) (lf 1105927)) (node (lf 516157) (lf 9150666036628746534988) (lf 516157) (lf 516157)) (node (lf 1925349) (lf 972867689398337572) (lf 1925349) (lf 1925349)) (lf 1139548160517701820)) (node (node (lf 1225023080250834952) (lf 1116988373152940072) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 8412634141899923931268) (lf 1130533258909286422) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 108807751488355205487591464) (lf 11812519974) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3211591)) (node (node (lf 1035927981061849222) (lf 9150485875051465343020) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1679437) (lf 16846340214) (lf 1679437) (lf 1679437)) (node (lf 17114718443) (lf 135253889826896) (lf 17114718443) (lf 17114718443)) (lf 3359103)) (node (node (lf 12282405043) (lf 9371909858729212428340) (lf 12282405043) (lf 12282405043)) (node (lf 7852466245) (lf 107761266884616) (lf 7852466245) (lf 7852466245)) (lf 69827109511223) (lf 100066497396790))) (node (node (node (lf 13355835527) (lf 963865983540641808) (lf 13355835527) (lf 13355835527)) (node (lf 1126004373065187498) (lf 1130485978969063432) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 7852597349) (lf 13154549828) (lf 7852597349) (lf 7852597349)) (lf 3514795)) (node (node (lf 14429642899) (lf 1116992771199516712) (lf 14429642899) (lf 14429642899)) (node (lf 57729259987013) (lf 138001998282822) (lf 57729259987013) (lf 57729259987013)) (node (lf 9224444023324234301610) (lf 7674728341350577111096) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3473749)) (node (node (lf 15772000427) (lf 8855247898978539700270) (lf 15772000427) (lf 15772000427)) (node (lf 130306960629957) (lf 747678911131074568) (lf 130306960629957) (lf 130306960629957)) (lf 132507192107241) (lf 109964249595920)) (node (node (lf 103915996881045) (lf 9298059833138968330294) (lf 103915996881045) (lf 103915996881045)) (node (lf 135804250415303) (lf 127552476479496) (lf 135804250415303) (lf 135804250415303)) (lf 140204310323383) (lf 117658683621440)))) (node (node (node (node (lf 1597573) (lf 1117002666804314179) (lf 1597573) (lf 1597573)) (node (lf 135801968320663) (lf 1135019264605519936) (lf 135801968320663) (lf 135801968320663)) (node (lf 14564384969) (lf 792716007184711692) (lf 14564384969) (lf 14564384969)) (lf 136905775554793)) (node (node (lf 11476787339) (lf 139646432968720) (lf 11476787339) (lf 11476787339)) (node (lf 8523341879) (lf 1130517865075179532) (lf 8523341879) (lf 8523341879)) (node (lf 7449944167) (lf 8560172038198548529174) (lf 7449944167) (lf 7449944167)) (lf 3522845)) (node (node (lf 1237135) (lf 1080981565829988392) (lf 1237135) (lf 1237135)) (node (lf 114912455614661) (lf 1130534361507938372) (lf 114912455614661) (lf 114912455614661)) (node (lf 132507057823949) (lf 8707800059272789360708) (lf 132507057823949) (lf 132507057823949)) (lf 3309929)) (node (node (lf 130304812884133) (lf 9150666020136072118318) (lf 130304812884133) (lf 130304812884133)) (node (lf 130855441318030) (lf 7969732104954111623176) (lf 130855441318030) (lf 130855441318030)) (lf 2007157) (lf 112163272884264))) (node (node (node (lf 4630814725) (lf 1144031964036055126) (lf 4630814725) (lf 4630814725)) (node (lf 35737953542185) (lf 9298122893429356281928) (lf 35737953542185) (lf 35737953542185)) (node (lf 1810637) (lf 129751768203276) (lf 1810637) (lf 1810637)) (lf 1040507)) (node (node (lf 11745222795) (lf 1135039055815114768) (lf 11745222795) (lf 11745222795)) (node (lf 614467) (lf 138001998053446) (lf 614467) (lf 614467)) (node (lf 16040911015) (lf 1044931881579905060) (lf 16040911015) (lf 16040911015)) (lf 3375425)) (node (node (lf 1026919682631049378) (lf 7379517379178834346028) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 128107132035209) (lf 16846094424) (lf 128107132035209) (lf 128107132035209)) (node (lf 62129856929839) (lf 8560262136579375169606) (lf 62129856929839) (lf 62129856929839)) (lf 3408249)) (node (node (lf 8781505959783715651750) (lf 1144013269854847028) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1974481) (lf 7674674271766769500168) (lf 1974481) (lf 1974481)) (lf 136905641205941) (lf 900827139535339566))) (node (node (node (lf 4764803079) (lf 139646432772112) (lf 4764803079) (lf 4764803079)) (node (lf 516139) (lf 9372081008709192351820) (lf 516139) (lf 516139)) (node (lf 1925351) (lf 114361021661264) (lf 1925351) (lf 1925351)) (lf 14093884496544902398014)) (node (node (lf 14161207443) (lf 98960341893160) (lf 14161207443) (lf 14161207443)) (node (lf 12027736550504451858498) (lf 16845668388) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 136905372803301) (lf 8560226090190170095654) (lf 136905372803301) (lf 136905372803301)) (lf 3424585)) (node (node (lf 57727112241189) (lf 8855355984270085161004) (lf 57727112241189) (lf 57727112241189)) (node (lf 44535388872717) (lf 792710509358055432) (lf 44535388872717) (lf 44535388872717)) (node (lf 140203773452463) (lf 130856380121176) (lf 140203773452463) (lf 140203773452463)) (lf 3473791)) (node (node (lf 16308953267) (lf 9298276004821570879540) (lf 16308953267) (lf 16308953267)) (node (lf 186924762021956) (lf 9002902895471056437256) (lf 186924762021956) (lf 186924762021956)) (lf 113038991888536552793096246) (lf 963870386754863158))) (node (node (node (lf 1122313) (lf 900818886352863248) (lf 1122313) (lf 1122313)) (node (lf 532541) (lf 1130511267736879112) (lf 532541) (lf 532541)) (node (lf 7315693605) (lf 1044949472692207696) (lf 7315693605) (lf 7315693605)) (lf 3293449)) (node (node (lf 118209782145159) (lf 112155286831144) (lf 118209782145159) (lf 118209782145159)) (node (lf 44535120453641) (lf 138004548419692) (lf 44535120453641) (lf 44535120453641)) (node (lf 68726792478797) (lf 9076689898154307928120) (lf 68726792478797) (lf 68726792478797)) (lf 3424599)) (node (node (lf 1417261) (lf 918829986595995694) (lf 1417261) (lf 1417261)) (node (lf 8117504253868195217548) (lf 891794099207192584) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 132507192074417) (lf 131952334995472)) (node (node (lf 9002857885867424759956) (lf 9371864823832450269238) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804116164759) (lf 135249057988616) (lf 135804116164759) (lf 135804116164759)) (lf 9372063017957968363702) (lf 131948912074816)))) (node (node (node (node (lf 1597575) (lf 963882476215304259) (lf 1597575) (lf 1597575)) (node (lf 9076626847213796245654) (lf 1135024762163740736) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 136354006221000) (lf 792724803277864972) (lf 136354006221000) (lf 136354006221000)) (lf 136905775456441)) (node (node (lf 5167521805) (lf 1117002666804314128) (lf 5167521805) (lf 5167521805)) (node (lf 17114325175) (lf 1130537656284774412) (lf 17114325175) (lf 17114325175)) (node (lf 7986864231) (lf 114359276273686) (lf 7986864231) (lf 7986864231)) (lf 3309861)) (node (node (lf 319523) (lf 1135043453861691432) (lf 319523) (lf 319523)) (node (lf 119311039013063) (lf 1130531063107223622) (lf 119311039013063) (lf 119311039013063)) (node (lf 132507057627309) (lf 8560262135479863541828) (lf 132507057627309) (lf 132507057627309)) (lf 3162479)) (node (node (lf 8707709976289488486540) (lf 819754092523339828) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 62127843418129) (lf 6789149491433807593480) (lf 62127843418129) (lf 62127843418129)) (lf 68727329415221) (lf 810742501865848876))) (node (node (node (lf 13221568645) (lf 1135043456478969976) (lf 13221568645) (lf 13221568645)) (node (lf 8120639541) (lf 9372026963314640552008) (lf 8120639541) (lf 8120639541)) (node (lf 1810649) (lf 8560036925811680657422) (lf 1810649) (lf 1810649)) (lf 2056427)) (node (node (lf 1171591) (lf 1144052852273938448) (lf 1171591) (lf 1171591)) (node (lf 1663171) (lf 138005085061236) (lf 1663171) (lf 1663171)) (node (lf 1908841) (lf 9002902910864219226148) (lf 1908841) (lf 1908841)) (lf 3506497)) (node (node (lf 56628540153895) (lf 963864884029161516) (lf 56628540153895) (lf 56628540153895)) (node (lf 8560226109437932765320) (lf 1130534364192292972) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 140203907735787) (lf 134153707094086) (lf 140203907735787) (lf 140203907735787)) (lf 3219847)) (node (node (lf 8781505959233624260750) (lf 9150485879449511854132) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1728595) (lf 101164197019656) (lf 1728595) (lf 1728595)) (lf 1135043461982863540) (lf 98966985769012))) (node (node (node (lf 4764917767) (lf 900814488306286608) (lf 4764917767) (lf 4764917767)) (node (lf 1548459) (lf 9372081014206750490710) (lf 1548459) (lf 1548459)) (node (lf 1990891) (lf 891813891221798968) (lf 1990891) (lf 1990891)) (lf 140204511772910)) (node (node (lf 12080816274) (lf 1080962874132037672) (lf 12080816274) (lf 12080816274)) (node (lf 14430052551) (lf 1130512369261789222) (lf 14430052551) (lf 14430052551)) (node (lf 1080992019110461640) (lf 129753513033766) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3457357)) (node (node (lf 31338833158153) (lf 8855401020266358947884) (lf 31338833158153) (lf 31338833158153)) (node (lf 12248998395249496195084) (lf 76974940848136) (lf 12248998395249496195084) (lf 12248998395249496195084)) (lf 1974385) (lf 94568939094032)) (node (node (lf 11363716799950966136882) (lf 963870381587300406) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 48934106488855) (lf 9002947931467330224136) (lf 48934106488855) (lf 48934106488855)) (lf 140204444672231) (lf 1135007172595253302))) (node (node (node (lf 4899086345) (lf 900819985864507408) (lf 4899086345) (lf 4899086345)) (node (lf 8389107765) (lf 1130531058946473992) (lf 8389107765) (lf 8389107765)) (node (lf 15906709733) (lf 14496727128) (lf 15906709733) (lf 15906709733)) (lf 3457297)) (node (node (lf 5973155863) (lf 138546787123240) (lf 5973155863) (lf 5973155863)) (node (lf 48933703852101) (lf 2056368) (lf 48933703852101) (lf 48933703852101)) (node (lf 68727060930605) (lf 114361557975096) (lf 68727060930605) (lf 68727060930605)) (lf 3391835)) (node (node (lf 11068532865973856010252) (lf 7896107279136445759534) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 8707854109071898083468) (lf 6124994647185017716744) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 132507057660081) (lf 138551552344080)) (node (node (lf 1499191) (lf 9298239977124063477814) (lf 1499191) (lf 1499191)) (node (lf 1108004270019068054) (lf 738671712144752652) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 9372058511608756486326) (lf 138549404860480)))) (node (node (node (node (lf 1335443) (lf 1135019269370642508) (lf 1335443) (lf 1335443)) (node (lf 35737953558581) (lf 1144046255204073536) (lf 35737953558581) (lf 35737953558581)) (node (lf 1558312547588390986) (lf 101164465455116) (lf 1558312547588390986) (lf 1558312547588390986)) (lf 136905641107641)) (node (node (lf 112711552835717) (lf 1117004865827602448) (lf 112711552835717) (lf 112711552835717)) (node (lf 1441187619047702584) (lf 1130537656418992142) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7986798631) (lf 130851950936086) (lf 7986798631) (lf 7986798631)) (lf 3326247)) (node (node (lf 1466531) (lf 7379481350381815316524) (lf 1466531) (lf 1466531)) (node (lf 128106595147913) (lf 1130531063778312272) (lf 128106595147913) (lf 128106595147913)) (node (lf 139104127393965) (lf 9076843027138708570180) (lf 139104127393965) (lf 139104127393965)) (lf 3375473)) (node (node (lf 11142328850567594852366) (lf 9150404814656219037748) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 12396716465226405969936) (lf 8560036922513145774088) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 8389566517) (lf 900814494413422636))) (node (node (node (lf 11074183301) (lf 1144052856904466556) (lf 11074183301) (lf 11074183301)) (node (lf 136901614297269) (lf 8855401037858544992332) (lf 136901614297269) (lf 136901614297269)) (node (lf 843877) (lf 101164599672846) (lf 843877) (lf 843877)) (lf 139104664527037)) (node (node (lf 44531361898505) (lf 1080958476085461032) (lf 44531361898505) (lf 44531361898505)) (node (lf 97926681079912863791333380) (lf 138000521674774) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 108807751488355205487820872) (lf 129753378816036) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3195205)) (node (node (lf 127005875364007) (lf 1144008871808335916) (lf 127005875364007) (lf 127005875364007)) (node (lf 1679563) (lf 1130538762373087342) (lf 1679563) (lf 1679563)) (node (lf 132507192058031) (lf 8707908152260916215888) (lf 132507192058031) (lf 132507192058031)) (lf 3441021)) (node (node (lf 16107577518) (lf 8855355988668131672116) (lf 16107577518) (lf 16107577518)) (node (lf 14430134419) (lf 8560172030501967134728) (lf 14430134419) (lf 14430134419)) (lf 2023543) (lf 1116991674574110772))) (node (node (node (lf 11208302727) (lf 1135001672419213328) (lf 11208302727) (lf 11208302727)) (node (lf 2056383) (lf 9372081032898448162936) (lf 2056383) (lf 2056383)) (node (lf 1990819) (lf 891820488291565636) (lf 1990819) (lf 1990819)) (lf 1148555360443678910)) (node (node (lf 1237015) (lf 900819985864507432) (lf 1237015) (lf 1237015)) (node (lf 8486466154191170060422) (lf 1130537658029604902) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449976939) (lf 13154779204) (lf 7449976939) (lf 7449976939)) (lf 3244369)) (node (node (lf 1400875) (lf 9372026947921477763116) (lf 1400875) (lf 1400875)) (node (lf 112713566560397) (lf 6789041405042750504968) (lf 112713566560397) (lf 112713566560397)) (lf 62129722695761) (lf 4496818192)) (node (node (lf 103916265447589) (lf 7527172402059630149686) (lf 103916265447589) (lf 103916265447589)) (node (lf 103367511432038939215151126) (lf 118756383326216) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 136905775308983) (lf 112161125400640))) (node (node (node (lf 109960357789828) (lf 1135007169977434128) (lf 109960357789828) (lf 109960357789828)) (node (lf 12685058221) (lf 1130538755527983112) (lf 12685058221) (lf 12685058221)) (node (lf 16443613413) (lf 9076536757075279380502) (lf 16443613413) (lf 16443613413)) (lf 3424537)) (node (node (lf 153937533927446) (lf 1080973869248479272) (lf 153937533927446) (lf 153937533927446)) (node (lf 48933166948361) (lf 1130533261190987832) (lf 48933166948361) (lf 48933166948361)) (node (lf 110016382146554406048989228) (lf 130854232637496) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3318163)) (node (node (lf 130303739125925) (lf 9371846805035894243374) (lf 130303739125925) (lf 130303739125925)) (node (lf 16040730767) (lf 7674521149379438624776) (lf 16040730767) (lf 16040730767)) (lf 1085498367919390896) (lf 94568939094056)) (node (node (lf 65424633159703) (lf 963880277192015936) (lf 65424633159703) (lf 65424633159703)) (node (lf 5973401673) (lf 882786900220870668) (lf 5973401673) (lf 5973401673)) (lf 66528440295513) (lf 918844280247222339))))) (node (node (node (node (node (lf 1138821) (lf 963880284506996808) (lf 1138821) (lf 1138821)) (node (lf 101717107859607) (lf 963882476215304256) (lf 101717107859607) (lf 101717107859607)) (node (lf 729161) (lf 1098959682335047692) (lf 729161) (lf 729161)) (lf 13872496543863466033208)) (node (node (lf 1006739467) (lf 131948912050192) (lf 1006739467) (lf 1006739467)) (node (lf 4362592303) (lf 138000521592844) (lf 4362592303) (lf 4362592303)) (node (lf 15369543845) (lf 11812388886) (lf 15369543845) (lf 15369543845)) (lf 3440925)) (node (node (lf 2326588) (lf 1117004865827602472) (lf 2326588) (lf 2326588)) (node (lf 57730333745161) (lf 1130522266879852612) (lf 57730333745161) (lf 57730333745161)) (node (lf 139104127639725) (lf 108864805060676) (lf 139104127639725) (lf 139104127639725)) (lf 3178857)) (node (node (lf 103915728511117) (lf 9150548926545760272430) (lf 103915728511117) (lf 103915728511117)) (node (lf 114362766901390) (lf 6125057697579801018376) (lf 114362766901390) (lf 114362766901390)) (lf 16443662547) (lf 109955995164712))) (node (node (node (lf 4630585349) (lf 1117010368419266646) (lf 4630585349) (lf 4630585349)) (node (lf 66524816023607) (lf 8855355999663247949896) (lf 66524816023607) (lf 66524816023607)) (node (lf 2056403) (lf 114358605185036) (lf 2056403) (lf 2056403)) (lf 1121530463204868280)) (node (node (lf 918828891447050372) (lf 1135024762163740688) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 175926223011896) (lf 16845766804) (lf 175926223011896) (lf 175926223011896)) (node (lf 15638257831) (lf 7969741127546529169444) (lf 15638257831) (lf 15638257831)) (lf 3522869)) (node (node (lf 99517413499013) (lf 7896017206044386557996) (lf 99517413499013) (lf 99517413499013)) (node (lf 119310502109321) (lf 1130534362850115672) (lf 119310502109321) (lf 119310502109321)) (node (lf 9298226494919463764140) (lf 7969930297422576746566) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3195253)) (node (node (lf 131403519221927) (lf 1080962874132135988) (lf 131403519221927) (lf 131403519221927)) (node (lf 16174948557) (lf 1044931879700856840) (lf 16174948557) (lf 16174948557)) (lf 139104664576181) (lf 1135001675037114412))) (node (node (node (lf 1006706695) (lf 112155286634512) (lf 1006706695) (lf 1006706695)) (node (lf 499755) (lf 9298239989218691383372) (lf 499755) (lf 499755)) (node (lf 1990885) (lf 1062939681945911332) (lf 1990885) (lf 1990885)) (lf 9335178535360133824700)) (node (node (lf 10134659219) (lf 1135002771930857512) (lf 10134659219) (lf 10134659219)) (node (lf 1026930679425286276) (lf 1130537656955863062) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 108807751488355205353373736) (lf 101166210285606) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3260743)) (node (node (lf 8486322024707295297670) (lf 9298059827641410191404) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535388921925) (lf 666609719791681544) (lf 44535388921925) (lf 44535388921925)) (node (lf 140203773485231) (lf 8707908156658962727000) (lf 140203773485231) (lf 140203773485231)) (lf 3383707)) (node (node (lf 12148170899) (lf 9150666023434607001652) (lf 12148170899) (lf 12148170899)) (node (lf 1531287650886631492) (lf 7674737322161552801800) (lf 1531287650886631492) (lf 1531287650886631492)) (lf 66528440148023) (lf 100060054945846))) (node (node (node (lf 11208417415) (lf 1144009971319816208) (lf 11208417415) (lf 11208417415)) (node (lf 1548349) (lf 1130494775062216712) (lf 1548349) (lf 1548349)) (node (lf 7047258181) (lf 936857584076980294) (lf 7047258181) (lf 7047258181)) (lf 3547567)) (node (node (lf 12282159239) (lf 1135007169977434152) (lf 12282159239) (lf 12282159239)) (node (lf 40136939708425) (lf 138002669371472) (lf 40136939708425) (lf 40136939708425)) (node (lf 1941613) (lf 8560172056890246201400) (lf 1941613) (lf 1941613)) (lf 3539285)) (node (node (lf 11745452171) (lf 7379517380278345973806) (lf 11745452171) (lf 11745452171)) (node (lf 121509793800333) (lf 96766956470280) (lf 121509793800333) (lf 121509793800333)) (lf 132507192107217) (lf 112161125400592)) (node (node (lf 134702322458773) (lf 9371846809433940754486) (lf 134702322458773) (lf 134702322458773)) (node (lf 119311441649815) (lf 129751499767816) (lf 119311441649815) (lf 119311441649815)) (lf 140204310192311) (lf 117653516083264)))) (node (node (node (node (lf 1138823) (lf 1117002671837872200) (lf 1138823) (lf 1138823)) (node (lf 7010591510958326464662) (lf 1144026463994478656) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16711885015) (lf 82472767504396) (lf 16711885015) (lf 16711885015)) (lf 136905775554777)) (node (node (lf 909820592747806859) (lf 918844280247222288) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 8523341871) (lf 1130522263121756172) (lf 8523341871) (lf 8523341871)) (node (lf 7986815079) (lf 107762206408726) (lf 7986815079) (lf 7986815079)) (lf 3178789)) (node (node (lf 1564815) (lf 1117010363385823272) (lf 1564815) (lf 1564815)) (node (lf 119310502125765) (lf 1130537660042870852) (lf 119310502125765) (lf 119310502125765)) (node (lf 132507057823917) (lf 9002947964452679057476) (lf 132507057823917) (lf 132507057823917)) (lf 3342697)) (node (node (lf 130303739076749) (lf 9372026949020989390894) (lf 130303739076749) (lf 130303739076749)) (node (lf 1712209) (lf 9002749773083725561864) (lf 1712209) (lf 1712209)) (lf 68727597867123) (lf 136347495456808))) (node (node (node (lf 9463472261) (lf 1144031961552699459) (lf 9463472261) (lf 9463472261)) (node (lf 4362543157) (lf 9371909869724328706120) (lf 4362543157) (lf 4362543157)) (node (lf 2072797) (lf 82472901722126) (lf 2072797) (lf 2072797)) (lf 2072827)) (node (node (lf 1171595) (lf 1144046255204073488) (lf 1171595) (lf 1171595)) (node (lf 680003) (lf 138004279754856) (lf 680003) (lf 680003)) (node (lf 16577781959) (lf 11812503588) (lf 16577781959) (lf 16577781959)) (lf 3408193)) (node (node (lf 1026915284114751620) (lf 8855256905078282829868) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 128107668906121) (lf 1130533264412213352) (lf 128107668906121) (lf 128107668906121)) (node (lf 69826572574823) (lf 118760544075846) (lf 69826572574823) (lf 69826572574823)) (lf 3424633)) (node (node (lf 8781442908838841073806) (lf 7527172400960118521908) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14027432137) (lf 7969822176946659196936) (lf 14027432137) (lf 14027432137)) (lf 139104664461493) (lf 918829992434565166))) (node (node (node (lf 2617368583) (lf 810742494416699408) (lf 2617368583) (lf 2617368583)) (node (lf 417835) (lf 9372026971011221946454) (lf 417835) (lf 417835)) (node (lf 1990887) (lf 127555161194600) (lf 1990887) (lf 1990887)) (lf 14093884496544365527102)) (node (node (lf 14161436819) (lf 900818886352863272) (lf 14161436819) (lf 14161436819)) (node (lf 12027736542807803314182) (lf 138000521805862) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 136904835899593) (lf 8560262118987189125158) (lf 136904835899593) (lf 136904835899593)) (lf 3457353)) (node (node (lf 31338833174537) (lf 9150503889449974857772) (lf 31338833174537) (lf 31338833174537)) (node (lf 59928820162573) (lf 6789032397843495747592) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040911023) (lf 134154915053656) (lf 16040911023) (lf 16040911023)) (lf 3506559)) (node (node (lf 16308920467) (lf 9372080995515052818484) (lf 16308920467) (lf 16308920467)) (node (lf 186924762071108) (lf 108860778528776) (lf 186924762071108) (lf 186924762071108)) (lf 140204444672243) (lf 1080963977066709046))) (node (node (node (lf 1140924423) (lf 963869282075574288) (lf 1140924423) (lf 1140924423)) (node (lf 8389140541) (lf 1130512367248523272) (lf 8389140541) (lf 8389140541)) (node (lf 7852564549) (lf 1062963871201722448) (lf 7852564549) (lf 7852564549)) (lf 3326217)) (node (node (lf 963870385950048390) (lf 117653516058664) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 57730333745223) (lf 138004682637422) (lf 57730333745223) (lf 57730333745223)) (node (lf 68726792478765) (lf 108863999754296) (lf 68726792478765) (lf 68726792478765)) (lf 3490135)) (node (node (lf 59926403915789) (lf 963865983540789294) (lf 59926403915789) (lf 59926403915789)) (node (lf 8707800064226900869260) (lf 936830095480979464) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 132507191877809) (lf 136350381572112)) (node (node (lf 9002839869819446395028) (lf 9150548930943806783542) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804116066455) (lf 792711609138135052) (lf 135804116066455) (lf 135804116066455)) (lf 9372063017957968232630) (lf 136350381572160)))) (node (node (node (node (lf 1204363) (lf 1080976071694614604) (lf 1204363) (lf 1204363)) (node (lf 9076653869361651826838) (lf 1144031961552699456) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778323) (lf 936845488912203788) (lf 778323) (lf 778323)) (lf 136905775325369)) (node (node (lf 42334217707533) (lf 1135017065582231568) (lf 42334217707533) (lf 42334217707533)) (node (lf 1564847) (lf 16845471756) (lf 1564847) (lf 1564847)) (node (lf 7449927751) (lf 118757322850326) (lf 7449927751) (lf 7449927751)) (lf 3162407)) (node (node (lf 1351843) (lf 1144050653250650152) (lf 1351843) (lf 1351843)) (node (lf 114912455614601) (lf 1130537660177088582) (lf 114912455614601) (lf 114912455614601)) (node (lf 139104127590605) (lf 8707836088069808390212) (lf 139104127590605) (lf 139104127590605)) (lf 3211631)) (node (node (lf 8707709974640019669132) (lf 7379517383576880857140) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 62127843385361) (lf 7305658325498614562824) (lf 62127843385361) (lf 62127843385361)) (lf 8389599349) (lf 819749701120606252))) (node (node (node (lf 10000375941) (lf 1144050655733727352) (lf 10000375941) (lf 10000375941)) (node (lf 4362543145) (lf 9298276015816687157320) (lf 4362543145) (lf 4362543145)) (node (lf 1810641) (lf 936845489046421518) (lf 1810641) (lf 1810641)) (lf 1711436586065756220)) (node (node (lf 1433743) (lf 94562295316520) (lf 1433743) (lf 1433743)) (node (lf 1728707) (lf 138005219278966) (lf 1728707) (lf 1728707)) (node (lf 66528037642341) (lf 114360215797796) (lf 66528037642341) (lf 66528037642341)) (lf 3522881)) (node (node (lf 88859811084653856798556166) (lf 1080958476085624876) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8560262142083443769480) (lf 1130537662727225452) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16175194347) (lf 135253218738246) (lf 16175194347) (lf 16175194347)) (lf 3375485)) (node (node (lf 132503030849709) (lf 9298059832039456702516) (lf 132503030849709) (lf 132503030849709)) (node (lf 712787) (lf 7305793433487435923464) (lf 712787) (lf 712787)) (lf 1117027414004498612) (lf 900818892459933748))) (node (node (node (lf 4765048839) (lf 963864884028997648) (lf 4765048839) (lf 4765048839)) (node (lf 2056381) (lf 9298276037806919712880) (lf 2056381) (lf 2056381)) (node (lf 1925315) (lf 936849887495585848) (lf 1925315) (lf 1925315)) (lf 1148555360443678910)) (node (node (lf 98966046916740) (lf 1116991671687872552) (lf 98966046916740) (lf 98966046916740)) (node (lf 15503794375) (lf 1130522264866586662) (lf 15503794375) (lf 15503794375)) (node (lf 1117020816129425608) (lf 134151559610406) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3490125)) (node (node (lf 57728185999397) (lf 9371909854331165917228) (lf 57728185999397) (lf 57728185999397)) (node (lf 12249124497688531386380) (lf 6051171642093026263048) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 62129856946281) (lf 98966985670672)) (node (node (lf 11363716799950966136868) (lf 1080963973643763766) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 65426915254295) (lf 9076734907762302648328) (lf 65426915254295) (lf 65426915254295)) (lf 140204444672215) (lf 1144014371850010678))) (node (node (node (lf 4899282953) (lf 918834384642424848) (lf 4899282953) (lf 4899282953)) (node (lf 499757) (lf 1130533257969762312) (lf 499757) (lf 499757)) (node (lf 16443580645) (lf 1062977065341255784) (lf 16443580645) (lf 16443580645)) (lf 3522833)) (node (node (lf 5973155849) (lf 139646432968744) (lf 5973155849) (lf 5973155849)) (node (lf 57729796874309) (lf 1130511270958104632) (lf 57729796874309) (lf 57729796874309)) (node (lf 62129722466349) (lf 118759604551736) (lf 62129722466349) (lf 62129722466349)) (lf 3440987)) (node (node (lf 97318390292645) (lf 8855337970971087274030) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027415751) (lf 6789077433839769534472) (lf 14027415751) (lf 14027415751)) (lf 132506789224625) (lf 139648916504592)) (node (node (lf 31339772698647) (lf 9372026953419035902006) (lf 31339772698647) (lf 31339772698647)) (node (lf 1108004270018969750) (lf 747678911399510028) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 2039929) (lf 138546787147840)))) (node (node (node (node (lf 1597587) (lf 1144026466477916236) (lf 1597587) (lf 1597587)) (node (lf 3825655861) (lf 1135043453861691456) (lf 3825655861) (lf 3825655861)) (node (lf 1810643) (lf 107761535320076) (lf 1810643) (lf 1810643)) (lf 136904835801273)) (node (node (lf 94567463469188) (lf 1135019264605519888) (lf 94567463469188) (lf 94567463469188)) (node (lf 1441187619047702584) (lf 1130538755930636302) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 6912794663) (lf 134150485868566) (lf 6912794663) (lf 6912794663)) (lf 3457325)) (node (node (lf 29140078370853) (lf 7527055302971760164908) (lf 29140078370853) (lf 29140078370853)) (node (lf 119311039013061) (lf 1130533262801600592) (lf 119311039013061) (lf 119311039013061)) (node (lf 9298240007368016167116) (lf 127556503011396) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3408241)) (node (node (lf 97318524510375) (lf 9297978767246163886132) (lf 97318524510375) (lf 97318524510375)) (node (lf 1513271052884049936) (lf 9002758780282980319240) (lf 1513271052884049936) (lf 1513271052884049936)) (lf 7852564533) (lf 900827139401121836))) (node (node (node (lf 13221666949) (lf 94560953106448) (lf 13221666949) (lf 13221666949)) (node (lf 12416630964) (lf 9150548943038434689100) (lf 12416630964) (lf 12416630964)) (node (lf 942187) (lf 114358739402766) (lf 942187) (lf 942187)) (lf 1139548161054703836)) (node (node (lf 44531361882121) (lf 1144008871808172072) (lf 44531361882121) (lf 44531361882121)) (node (lf 125907840344261) (lf 1130504671606538262) (lf 125907840344261) (lf 125907840344261)) (node (lf 108807751488355205487820840) (lf 134151425392676) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3227973)) (node (node (lf 819750800901554310) (lf 7527172396562072010796) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 15772262603) (lf 16846274670) (lf 15772262603) (lf 15772262603)) (node (lf 17114734831) (lf 9076843033735778336848) (lf 17114734831) (lf 17114734831)) (lf 3473789)) (node (node (lf 16107577516) (lf 9371864822732938641460) (lf 16107577516) (lf 16107577516)) (node (lf 16309182611) (lf 8707745983091911983112) (lf 16309182611) (lf 16309182611)) (lf 66528440377431) (lf 1116991671687995444))) (node (node (node (lf 13355786375) (lf 1144008871808172048) (lf 13355786375) (lf 13355786375)) (node (lf 1466539) (lf 1130480481410842632) (lf 1466539) (lf 1466539)) (node (lf 8929278100447367282850) (lf 936856484565352516) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3187075)) (node (node (lf 5838921751) (lf 918834384642424872) (lf 5838921751) (lf 5838921751)) (node (lf 1646665) (lf 16845684774) (lf 1646665) (lf 1646665)) (node (lf 16040960235) (lf 13960085584) (lf 16040960235) (lf 16040960235)) (lf 3375445)) (node (node (lf 3154485291) (lf 9372062976718496792620) (lf 3154485291) (lf 3154485291)) (node (lf 130306155323589) (lf 8559928836122088685576) (lf 130306155323589) (lf 130306155323589)) (lf 1657386792662171728) (lf 13086752784)) (node (node (lf 101716973625493) (lf 7896107283534492270646) (lf 101716973625493) (lf 101716973625493)) (node (lf 119311441748167) (lf 8707908112678497615880) (lf 119311441748167) (lf 119311441748167)) (lf 140204310421719) (lf 112155286855744))) (node (node (node (lf 109960357789828) (lf 1144014369366392848) (lf 109960357789828) (lf 109960357789828)) (node (lf 16980091061) (lf 16845438984) (lf 16980091061) (lf 16980091061)) (node (lf 15906676933) (lf 90170020102166) (lf 15906676933) (lf 15906676933)) (lf 3490073)) (node (node (lf 1261056277933637640) (lf 1117002666804314152) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 57729259970569) (lf 1130534360702631992) (lf 57729259970569) (lf 57729259970569)) (node (lf 139104396091627) (lf 134152767569976) (lf 139104396091627) (lf 139104396091627)) (lf 3514795)) (node (node (lf 130303739125901) (lf 7896125293534955274286) (lf 130303739125901) (lf 130303739125901)) (node (lf 16040681671) (lf 7969669054559328321544) (lf 16040681671) (lf 16040681671)) (lf 1085498367650955440) (lf 100066497314856)) (node (node (lf 93696104730989123407855638) (lf 1080973869248479296) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8120901719) (lf 891794099475628044) (lf 8120901719) (lf 8120901719)) (lf 66528440295481) (lf 918844288233209928))))))
set_option maxRecDepth 524288 in
private def p21992 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x386a6dec2951b79029631880a48e2701ac3894d79886235e2737c36105890b3624882ab1c2e0b3209cc493022a39bc09c4e8788420e22742c31b01053a0e2ab84bc9d0300d418980809b43137c28f469789221a5c6d08df29cff06f46b481be9ad70a446b54e2b83a2035a361c05d0e1d1a76355869c8d2f045415586970d8604e471582d09cfb0f440774e7b80623712100c20104c939e619e83709cef016403e4e75806a0c9c6e24d5589be3552739c0ef001201ea738c1510bfe1274737cdd90985365e08c820d1b2d39b670884c09cd70cf41c24145823205140a18201033d1c3e08c870e8dc31cec37042c785620b1a734cd75053938b61558e2c9ccf370421580cd0781399608a819b026d398e08a8138811b13840464e61817201e20a3c067023208340a34e5f89220b3a72ec4650c0237ca377c1190ddd396e05880209c5b0f5416846ef840e1bba709c4911c251c3e2588e2c8cdf19bc38784c09cb315446d84e0180d2380239ac2b300d20fbc16e42c7807e0b1a388c7350e21395e19e842a9cab00d403e4e5384fa07c2728c5850bd5393e21e82ce9c9b09fc0f44e4b82321bba724c03100f9391e15882c69c5f00c403d46bd8d7a1cd402b8e2e9c8b00bc03d4e43805e01f2720c1990a6538fe19e8388893b045424e4e01894a0acc18c8e009c3706946d343679c361b221aec36706ba10aa71ec497059d068601b80a0811b06840bd808d02d538ee2e7845e9c7301343a64e378ae6134a71ac31109a91c0e39a8703088138ce08c81449c631294188847909ad38be3628de29c4b11e471240a7802e029a6f2c1150096127624e8de49c5b08240a24e2b87a207d40774e2585623892335c66b0d7938a608a849d03fa04e2712c03f1c49389e08a849f027136ae2538daa9c4b0c941634e23806e02a23a6c2ab09360f4c1684187800a00543a64179830e05e41324e219b161b1270fc0051c3b00440694e1b8dfa1a6a70cc4550aa5385e70884c29c2b130c709c2cf1c231ccc3834dd385660c4c6e94e0f8b0a120c22f4e0d85621d32705c0371bcd37fe0fe8dfe8cdb1bf43364217895e017c16e4215842a096410b4e0988ee186426b4e0788ee186c26b4dff822a37fa702c0331c07017c0404e0187ce0b726ffc49300a604e20f9c32f010507be0f9825303dd37f616a83f08ddf01ac3774dfb8a7e19526c8c2991b2137e6017807b001e028a6fbc117007204aa2ddc23b046e26a22dac33d070d14a62dd84470b69149629484450a4937d612b82510cb51cfe31580971b7613e40b9873f0d3f1c8c34f4df38922130a044c089013d37c622184450aa51c3e355870e8243044c014816f024137be06380d68be7022405145ef8bde113c2f941478962051a6f6c2b1085a0b22354c7310d5137ae1588487059137a62f685eb041a0fca6f3c08901411c9e39a87269bcb07e409c4de3893e0b3e15582ce9bc30aac02b82d09bbf00fc0694ddd8d6e19a26edc0cd07c60f02348c0790d2219ae39a866a9bb31adc3834dd78e661b623a2c7450e8e1b7a371c7310dc5375615883271ba700d41634dd188be18cc2c4842a9b9f08ac11c89d0824b044c34a81248e5f1cf430386618cc21cba15ec2a90579373615582cc9b971a3c399c7330d8537260fc88dc9b8f044c0904dc580b601f26e0c6331b81370e154846705ee0af26e0c587085536fe23382fb098502a606380d2814b0a6c32d4007814a001c0544dbd8c62179c32c4da3850e368a6ddc27909f218e26b1c4f31ac5191621886449b730d0431a85450cb6096c27240db8c5e190c322858508fa117a06ac0d50012036a042c117006612140f081308107021400280829b6f016c0414db5807e0b0a6d9c6310b9e196233ec7310cf936c614c86569b5f11e41604dad88f613526d5c119040e05126d4c4690241369e08c84a7028536960e682649b4709bc1514da18e661c1a6cfc0c701dd367615882c907460b1a6cdc47f06ca0b2238ac7330e290dde1bb83eb0855068e39a8690833f068c0cf82649b3310b419e83a506d919763188147095a12c432e4d97896205126cac0b70361364e22a85b29b2318c42a8865a8e27046425981468d4f1ca438946678cce1a9a6c7c42f04fe363631786449b171cd435e46ef89660512374c7470dd11bb637f86ee8d83198437646958d821bf434a4d898d461cc434346578c62195a6c3c6bd0e6a1c226c2c289051e25aa6c1c4df0a411c7638e855e9b031a8c398873c89b7110c2f644d989b2110c26d4d7f8cca1d02390c4a90bd91c763a287470e39198e33187209adb09dc6b64d7784e635da12fc21904be06d26bec11b023a09926bdc161032935e631782810a3a191a31bc62b0c6d35de31585990c6d07fe14281fe9aeb1abc342c73b0d0935ce6b3829e928f09bc13589469ae30ad415b842a9adf0edc1ee4d6d89ea18e26b5c1c51ad3058413e82649acf1ce43574d65850e0a144b341ff838607fa3a6c483058d1c0634786b78e661a5a350c6670d6d197e32f8701088106760ce874d0e461a826b1c55f0c721c7c39cc73b0e7135863a387449abf110438387330e0135763a287470d591a2e13682a301261ad408486658cca1a2a6adc6850e7619ca153c2a7129e025442d42a78126026444e42a5854e09141524d5984da041a6abc225050a0a926aac3410709) (ReplayFast.packedGroup 6 0x16da0b8c175048e05c27adc3a71c7d3d6613b809302113d5e6858bd305ce34a27aac3b708020f2a7a9c26b1e653d4620d8347079106ce2eb8658835f06cc12d81ae9e9f175c6fd4f4d80ca0b722a0c5411e8d3d2e2de82109e93170c1ee4f478532196a7a2c74b0c990a7e14f8f439aba19320a0c4b102813d060af87309e7f057c27b809902e53cb6796873c811f0d0c0474f3d890204ba70cc44f1c313cee3038f110c993ce62d581ea9e6f12040964f358a62192a799c15f02e536062ce8d8087bb0edc1ff83dc9e6316ac3214f2f882e0f2a796c6e307953c5e287850308bd3c4e2198f168e3f0a2432646d18e863c4a13ac2750b3a18da20cc6ed07b90d5e368855f08320d5c38f4f2b876e0ffc2e183cb0e8a193238ec2810e393ca6116829e9e4f14c43274f25838a07b2791c47f1c8d199e33386e69e13181c78486369e43359c31c4f1f884a0dc278ec2810d5710bc32143538d560d4a6c0c2751b0218da38ec42f0e393c6e25681409987052c6614f198d1a1b9a78bc5c30c9906460c8848102612dd62238b748e7f0e5439f471d8a263632368c71d0c9d0d5e36883569b0336040ea4f158b2e18da789c5971d113c46330874a9e1f1b5c3a7435981320d625cbc5cb0c990d6615d8f0b172e0d62786cb9706a93c2e138810b8132042a784c6610e7932065bd80f8972f1b5434446ed8dda1d3a355c6ab0e812dee342867a96eb115428f404980922dec02b805516e92dee0248b9700a62dea024c049009601346404e97863a3a5a71ac4791c693c1e24f81369e030e54780456b8ad61352782c70d098137a60318de89e0707440914f018d7a0af2777c03d1ddd38ae2398e2a9dff00dc06c4ed7890e010476b4efd8cda011a0f3c03d090a079c0984efb861e391a77cc30f0585398624182c88cdf1244179802508d219ba023c023008e398277bc0c703be035a77ac4870082391a337c66f00f1361e6c382bc9cdb0f7c215437583360dd2394c48d1cd90c8623c83210e513bce01f8e0c8e5300ec3944ef1870210aa777c47b1ddb077c098447183a611c2775c473057911c623881229dd30b9c1674e9188e63a42773c57706421352772c33f09c93aa625284d48cd33aa43344ddd807638da195c499009602f40cd80791bba04da0eec61f065613620ecc4a50c3e067e18c84d6828b07740a28443026204bc0ec8177033e0994102813e83bb06040ee812a9dc712cc0a14ee1857a361c2604edf80a607dc73146f78dc61bda766cecd0e1135ee13e8d7a9dbb11ec0974edb80663aca76cc4a708f63b5e7198143026235ac0974ed584b60652769c57709a93b46243812e9d9f060c0974ecd8346048a765c03300f538ae0168e2b02450dd62498153026d0dbe1b7842106e937a60d58de89d1f3a3c7374ec98526084a727c1d101a938b602a8e2c82ff168c22f416b82fe13840b546d980560d341ce86db0db2362c3998e4e9d8f10941c44ec5867a0d0c0504e158922119c70a4ec3889a147a0b5c08b02d53b0625084750aca134a75fc05f00f53af61a58dc29d7713141ce4eb98062387670e807a9d6f10b421d4eb5867a0daa759c05b00f53ac6217863e9d5f35b421d4ead88c6157425e4eab9aba193a101c20301dd39b6167855b1cd93aa63998de29d4f16241e04ea588ce181409c4ea388ca180c2614e6f805639ba750c25104313a7e01a847905893a76251861509ad380e01a8e0280ff017403f4e51894618347284e9b867a0db2263c05d1bd5131636e86be887b131c21e84c49d3311fc73c4e9780be36a274ac5f11d270a4c088425f8522097a748c34d0579393e72782bc9d1f361c746c46709813a2e25582dc9ce3378c1b3c3671c4d39be1a68dc29ccf189c2c286249c1f383c6f14e5d884a0e1a71bc4791c8d383e365869d026d37ae0d38de9895a050a6ddc4b305b936a625282dc9adb10841c34d639ae2399a3a3c4b11bd11cfe3158d628e77124c738473184f21cfa395c0411bd5197608c865c8e530ac4737472380b201ea38cc2ef1cb91c1623a8e368dff0ac470746fd822636a237cc62b1b75048e089812283ff08740ff413b822a04ea168c2ab05a104de08a81368c9718b432546518c5a1942326c62d0c991ae63158d6c85a70aac16946398c5618e2327c62d0c9d1a3635c868c8d031ae434046778d7219da36bc6ff0df11aae37f86d68cff1bfc33f46718d5619c2364c6fd0d9119e637e86788dab1c8c36a46cf8e461b3a33ac7230ce91b3639886cc8d471cc435146f58e761bd2368c73b0da11bce3a386f28df71c6439546dd8e521b72220c7050881107637d841c8def1bdc20e46f38de6107237cc6f908391bd637a841c9c7b014471e4e2780ae389a10bc2b3042d38e61788e38824311b40904ddb856e376a6fdc6311bf5378e02b8de28c8b18bc3224db5856236d26cdc2b11b3536be1588dae9b5b129c6d6458b8c66162a0b5c11b02d5195631886548cb318c432c465b8c62196a0a1c1190285050608c81408263045c098412d822e04b2097c117025d04fe08c813e85870ac416142c985620b22272c63509c9190e31786428c8318bc320463f8c5e18fa16ec2b305b90f0615b83c08257045c09546478c5e191a744c27b0c6d0b1615882c485830ac41604d9780ce365a39ac4af0e6936ae0338daa811b046c0464e1b80c6)) (q (ReplayFast.packedGroup 6 0x42167229083975233140a58cae97132e240a68b92a10303747e0401f801a007c069507f8ce61a1483b507d895a154a83dc65b0cb215142f050798a963d7283bc095020941d613d8f9a9fb713447ed507385ae0e2a2e8c3bb0ba21694807500b9e2e402c22f4b838b96037c5c15071816e06d2837c2e5178d3fde0e2820e9f4f016c7fb4c378cca041a5f7c27b1f4d2d6e5ad8bef017e30da836ca6915c2056c575501380c6404a5d2cb5b169a02ec5d2438d867a0e32835c429071940fe81f8ba0a0d3034c0f441438962018c0a15067894617b2368c27b020e1a3436850659faa356c0604f9f9f5a3e7c32d5063a0ba33e2830cfcd20bf3c647aa505d995205440a78be4a0b70a3c7894c8184f6320408341db83b609927f1c27b1fc641663a086651f9932a66638ba102aa32a282bcfcf0e91415667b8c9701e22f72739c05b1ce5414e02e8e32a0a316f4827c52b0c953fbe7f78742a09b0f14675504b88663c9a6b4c2971ad114f6287853ca09306dc0b08d95852e36526b7c4011add411e2ee80eb0425411603a84070201410e14a902c87ef39741f9413f82821c4c09f806707ed41065d0856d207f2e440a68be49fcb071432e8d6b0c663f927ecc2851fb118de13786368caf179c32b4d958a86365281ec5131f6540ee0488102a07339a40814f358b8a3cd27f2c1c51ad60a4431a8fe4a06f134419b503584da40ce1439031a02e041a817d0171f353c6e6b880da828f0a6c78d81470ca940b629f865aa0571444322502984da3e6a813c2d507153d6e2a18f5a884b107c21283729eb702dc7ad500d8aa24032812c63502ca099232ec27d025216b40f540b5816a1972811c1c71ad1396e13d9023020d02ce0598e5a9e13165c2048f08a04735fc74450219ea6407e34f8688a03b049c6f3501b80ce050a80cc5b103dd405e6ba82a29fd73fac6d15015878210aa32ec0af0041051e0a3865d00c63e62809c0670221404606f80fc8913146c244500f8392162a35ac1eb03da00f4097467f8cfe1ad2806c2990caa058405b8fc11b2e06d2805c34109c93e9613e8d691afa072422f45e584f23e947ac45e18bca1782804c5890be13b7601c8edc9fd73fac357500780c638ca802cf59200735d41525001839209927ffc447088617c27fec6a70d253fee1328d7d02ca117a7b9c2b51ee53fe62c4845e9fef01647cc4ff5817630627f9c54d08bd17862f0845e9fbf13e47ef4ff18bb23ed2398c26f0df21cc43a1824d1fdf1a841514fed852609927dfc6af1f7d3fae1378fea9d9f00e47674feb8e723c5231cc4f30c71122615f84889fd31ae46bf8f589fcf08dc1524fe588be3f8409e82108b27164c3814fe38b1a18da7f0c5d30bb6117a7efc09702e53f7629b853b08bd3b260e28ec89fb70eac2bf453d84fa06dc09481610325091e04b82468a7314e429e845e9fb3089414e4f01872e3c027cac2e11c251b6617086d89f230b947ca472985d61ca27bcc4931ef13a3e17b8e8e9d4b0bec7524e1585ca3852793c28f1e4d3a6619e8e989d0712347414f6388ca3e42774c04d1dd13b9e23c8f629d8b09cc0834e91806e3b12337c4791dcd0dd60ac866e8407012c1ba402980523a42065c0cb04053f5e13b810a972f0a345cb4fb384fe3eca7eac27b02113f4e2168faa9dd700b47754f0780ae3c1a71ac4a51c693bee01f8efa8e0b129c3824f9389063e4a768c0411da13a7e1948e9e9b7701ac6dd4fd1854235d40854fcf84f61a140834fcd84f6041a5cbc433172d3f2e2e985db0a013f2621982890b863d0c7df4fc7867a0e941c44fc5885a0ec421d4fc384d60a727e0c297016e044274cce9906d93efe11c82a4951f2a3c2154fbd81d63a4a7ddc42d074a10ea7dcc3ad1f6f0e24210843a9f6b0a6c32c4fb38b5619027d8c53f01493ebe1378f149f5b152c2ea86549f570cf41d283709f5302544fd40c3872a030a7d3c1091f4b1a343a186389f470eb421d4fa18a3a19127cfc54508bd3e761d38e789f3702540844e3b8baa38ea7ccc29b02213e5e0198f3c86cb0d6c1b2842a9f2b12442338f95081237ca7cac7070e663bfe2008f6c814f00dc0538efe9c57068c7154f93807e0b22741c4631d05374e23c8dd29d4b05447524f91891e17e4261472980ae1ca27c7cd8b1ed51a5623986949f1b01641c34e0f80ae383a34ac02d057a1a546e34e0f893e383a7c5c51f013a14827b5c46705790c361868f6a831f00e40c74f8980823cf27c3c5e704313e162b984a71ecd063e240818f025d3e0e2b984750a453aa62b984751d513cf60c28f3c83bb15dc0ee469188e600b43488dc69f0302ac1c34f7f829601e27becf6f012622ea7bdc4af05b93de6231815309813dde13d86389dc701ac7714f758d5e0a727b3c47509a90c8e23f803506463d9a7b9c2b307093dc6447809910a93dbe423883f813220fa6c9cd930a410d7e23f835e8cdf01343374f6d809a0b427b5c47f1ecd3da624785fd09850d7e1af82c09ecf0d7c1624f658652391a34dc44d0a4d0b4e34d86c905a53d8e192861f09ad049609282bc9daf215404a893e9d773aec15e46b1896601ac76b45018a02143422f46a98bba03ac1fa44e385421aa435840e98c6a138c21540e581ca03a40104f6185620ad41b54f5f8a1613fc22f4f5d8b4e16bc22f424780e603120bac44f0886) (q (ReplayFast.packedGroup 6 0x413467f490d899a243446a89a70c261854267847b08f2244c66b904d19ed335e4d98223133617744e083fd1976450c0a48bdd18ea334403fc03100fd244e26684cf121a26cc46a89a70c26183466b82231336177467489c0921b183430a84cf099a11d47588913121a23f44ff822d21e5243648686131f7533a61fe8d4e99af183430a8cfe921b184c306861508f6133423a84791d62244c2ce8cd70b3a23c448282bb1a3233a41fe821d121a17744714baf84a2094c39a8dbb041d244e26684cf0c2a184c50d8a33122601dc11b8407175d335e6a78cbf19fe34941fe814905760b8c51e8cd7228e34d28a4d149172205245da514999522f146dd82e3179d33562678082997b33ec65e814919a9451e2ee8e4aa28b33dc65d815517b9450e65d815519ed450607b82fd19d544fe07a8bcf0e6a2e12893c08317b9441e17390a181e234bc39a8c969aa3352c69083c51aa11cbe2038d188c6f1cbc31b4f2d84de13d479090a09b4f1414772427584ea1674796406380c6369a1dfc26d224d02c61409106811f02c404741cf839e0efa34bc0570d2d3cae2198f2aa27b09b481c513b87ce44c289ccbbb05ee2f6a89bc2770211449e13b9126a26b35fc37c513388520e22898c06905b944be259845ea25b211411c8848999b05640a58ccca0173a0c7088ee882cb117c0b2900aa257110c16e501d84b209440f5419584fa064c80e8194a25310a41c2512784f624ea892c2ff1a11448e1368108a0c709bc84a505d8902149a80ac47708f607aa7fdc5c50b96284a7f7c2891fdd3f4613b8fd08c8f09fc7ae86469efb10c41b541c7838e09840e49014858b0b14005845e8d37110c34d4ccf812a3df265cc27d1ff5329e6938d3905e62f42652c47f05812e6e12c825103e124fe1a8893e971700cc73b4b87a0c641745c5814d02b22e1a5c5cb8b02a632925c6ccb9171a05340ac8b9a971b2e340a98ca6997332e45ed814b199d448624684c0a23f007400580d2a23b0b7422783c0a237359c152511988420e127f7c26f1fde18da6b9cfaf04de35ca88bc237044a210a86bc26b04de21726bacfd71aea4282855c29b215505fe7d6817f0a0a36e20bfc17f21ae094432c410b813213dc08551158b361a92889c09917f5444606a8c509b0711d46c1510f890a16ca1d1c33d07460daa886c4850b7102e605c8c26a2170a6c7f881b301dd07fe14281fea21300bc6f34ff99ae23fe4215437d87060df419851078a3216a432050ab8c6235f48554f1188fa16e2304cf110c1141fe83f80c4998b054c6625105812a328c7cd5103829a2f4a073c28d01cd42fe85f8e2ea203001c06a8c0aa1ff070c35250fd854a1abc39c8274a1f703ac7e050f984d20a8a87bc3bb085537462578dd0a1eb0e4c06241d5843e0752879c59d19fd3e861408fa0a1e308bc877d0031d8943b614085a30c8543ae140826483ff08740ff50e98902147a352c2730d493c6e14d86311afa3c6c6c650e78b363d5278dc5071e3536060e18d80a02310148084d899b123b12860c27b218143960e68210862f0c5c03e43bf877e162a871cba9183202fc66f50e1802e002405050df84e6040a073c43301cd40be136902ea1bb08bc7348ec4a1b71a1c35190cca1b3144431f50d79c76195e21885170b5218fa322c2950cad05fe21886450c86141428b817ea1ab129422f50d3886214447ce4c37876e0f22085cf33203e042a352c1d5186e1a92868c6e70d1a041a867c1c3219b166c0ea50cb81aa2fe284fd09f0d0d43260d481baa18f0a147e14d9388fa364a66ccec50d1a1d0c13a413188f604c2271c15919b107fe27181fea18b1a1435790c3850a0a82860d0751afe18e285fc01101a142f623b85b28ccb1d043328ec4a1770024008807a9fe7006400580a09877306c5d680b91875151e2a38ff2a17311a409150b783da00f40f550b58036003404f46f18d1a1bc2859c2df1dd542c610381a5022115461378f2121290e3605b8fc1067a154472c8389071a0e8c39a43f785aa0fda857c47d0a41023e0b3808ea15b046c08c81ac8ca3120429040e78b961942071c5490a9e117a010c0e701c60082800c6332001305e01b803903dd2e96722802f001e027a5adcba516b602e405e8c16a15710c432285051e3542a67d881ba9f4f3e9c03e50a78d0a3d6226dc58509b616c2852c3bd0855428e6ae90a184d60a8a84fc67d01f9411e1499046883310cc2e58b9708020edc06f8418a13b0a4c1084d5b8682149a29bc33d074e0e2429b8d5a9fdb07147f64baf81062eba35ac1eb09021ad284dc0c901a5426600b80d2a12f407c0b9509585120a8a849c23b00e604020a1c0fb01ba050c088509180760222847c4d10c4d42366ba8106a1170254600419d8a620a3c0ce8f26a11310241e74f2f8d061a1c6b086e31e5e193a843c397018941e6343867d01f5030606086750d12040a81bcee30715361e25785ec8e9f19943a74143838a3fdc0a18212973b0eac81b4b9588fa11dc2bc4b87972a2e1c0ab8b9c9ab70e9c1c4853b08be1404241836a99870d446c34b5d817e2d72370c4170dc20f2a1abc395051e14c41ab4cad8a8a41e2651cd5b01892dee5bd810097132e246568cc3174d2e265c4815302b2328a392c67d020119de33b87250ac53c6e3178fb5014a12a478d46078b8a181a79ac28b1e69) (ReplayFast.packedGroup 6 0x155c27e453396161944571448b83f223920f0c1170c6618d41598a6508be12ac2458423085237446c38b1d05ee0bec17f846705520b7c7028a7314e2299c53e8a7906f629840cd804f14d20454516865114ee137429987170e361c0c34e8583026e29ec0a881e114d5299658e82f705f60bfc16f813b1c0a29c209dc4850902119c154825d04c20dec6f0804500d201ac02f8a6514ce29cc53b8a7b14c2124c1bc8a7909ba066c09d8a7d19fe083c4db413b822a160c0fe84410d3a04ea6f0cde1006600f45314de1810229fa58ecb23163a29d416f8e049647045c23d8ca8963b0bf417c8b1d08722c8a4dbc6330c6212bc4db4a9d86f62a726e6c0271d79361e31a8633056644ba388c7110b2613ea6a8c3d31b99353e1f486330c6212c410685f49a6b18cc31884b10bd5349601e8ef699ff18cc318861719f533f631986311b0d335e319862f19ad33ee25783e50bd52c665878601160d2c5e58b85f916310786319862f03c218748874ce98c6618bc670c1e12219335e0f0910e99ab18cc31885eb0bda0f440fa8cb499a3170c5a24ccb9dea251c58d4cbd965a32ee1e28b42996b0d9c0a04ca98c6a18cc15990d4988f00e40c185f2987b0bcc0268e128ca315d43284c138c6a10a42118b11160a2f361598dd08047008c05f8078975f0d4415e4b9f9dea2c4a5c7c0f11589194631a862f0ca128b631a862f0aaa155c53b8651830a19424dbc3e50be926c62318557097d251e58982e714fd244e58185ff168924362558aee91c7119c2328b0e9003119c1728df28b9b0f4c24d85cc8d2b124c261467185c20d2c23582cf00020af2337c55909ba05bc27e466983be37da306d09f020d016e26c805b09461352297c27f085e3cc2274c2272185011e30980470a5e13a401f80350bb32dcc07b8c748baf32a40a78149172113a616f861309d2020c2eb4135826a34ac68382f51a5d13a604d812509460b7c26a8577008e184c274860d0cd21cd466e82fd0bb119a668382fd1a5d183609284a309aa15dc5d445d78bae2f145ee82f517b1175e2eb830305fa344a2ebcd1905f234ea297c613024a011c04d852f05be175c8508bdc8bb303c464b45d785be04943098047013614bc07b913f008d14be16f8e4709d313a45ee82e71a3113a617182f1178904d609a8d1905c234ea09ac2cb05d204d204dc2df0105011e09286150946184c67b852f008e026c5da8dd319de0ba467a84e919b5026e16f82f119de1cd42eb40478a5e18540928047176a00d47b240478c26185467b85d70a5e18540238cef06221cd2023c6151b2e331c2978615094619a402386cb1bc5011e0268671021a30f466d866f19ea02f40238c1d01361654658409b804a3dfa043c1831da1011e05e8023008e021c0a58cb11da23e240b68cfb069e026a2ebc0f3191116560c18edc8a5f183430a8cd689d30cb47694141893e378209acd1305c634aa092ccd5014f11e430980a71a32184c0538bdd0c261854267805b014e441c67b40a780b611e430a860d2282029c1e28bea814f185423c805b22822f1202dc05b08ea11ec2678125026a280c4758fb30162195c4d0893113f6047c04c84f7188e029c6094135824a016c23c8475099e18343098135120202c432b88b9028223e209ac6130c1a1854267847508f2016c0928b8f09d23ecc4898901044604d47d985bd0bba17640e28a2d1476197421982370512251c14f44e9936e02c432b8925135e050627b8d50826b27947d98996824b016c23c847508f6133c23086150c1a184c471890d100204d446781250446265a09ac8010c26183430a84cf08f611d423c805b11c6243413784610b7a0504116813519d633fc67d8cb105120aa42ca84f309d2044c7948eeb0d5a1aec6b0865f0a5e192a0a0c8dd043a33ac67d8cb109e613d434a41359002016c30984a30c1a1854267847b08ea11e4471890d08c208b466d8ceb19fe33ec65882a90b2a13cc27481131dd61aec399865f0282331c09a89b107a2175a0a0d0071c96050461e8cef034e38f467e49b18296127c5da8e9719dd200602d86130c1a1854267847b08ea11e4471890d0b7a17742ec89b11002240c5c7c22d122520062de860d0c2a1184267847b08ea11e402d861311c624342ee85d9136209bc1448b8f11f62004402822d1e5233ac67f8cfb19621ab42ca84f309d23584775864b0d7614bc32f4b8f8c26183430a84cf08f611d423c805b11c624342de872e936326e439789b0921b268447582331225238e23088e3121a274447581d104520492486c8eb0bba07144fe865d03d624c45d784f51a9634cc65e83d51b2e326a471c1d108c2049411282370b7a23742ee85d911f61cbc481412599d633ec65884f309ea00b409245d78bae17742ec8a2e8baf277c2eb89e68e5f0a242198f4320c5016e26684cf19d2016c47e823713fd016e30984790e5e33a430a847b0c1a24340f784cf08f2016c47182e305fa0f1465a8bcd171e45240a485dd1c962e7a65ace4900ba017c66581491969238e02d8ce9121a184c306861508f6133425188e3038a07ac12b901d1cfe3382471ccbb228a05248298cd080b733a430984cf080e016c8838bdc80b713344788ce90c2a183423d890d203a07bc2678031044a016c11b88e280b7020402d805d1fed33a6306861508f2335e309891399ee)))) (q (q (ReplayFast.packedGroup 6 0x1234574855708c600f404d8b0515ca29bc2e686511b161c247bc84bd15aa17dc2588cd7162d194604d805d1516060c6fb81df15591736013848d0aae118c04d8af902b63a343848d8b00ba3dac545856f868a060c00344ed807a2c6c019831780be0c5a09dca73062a04ea0f3c37b1531016e31a862f20b9014602888bb0ef613b432f405189de13e43c5865e807b079c02d82cb0c6a10a431886fb007a12840288553010b02dc1c340518ada2bd201ecb1300a20d2c1a6803d165e063c548403d810a1bec589805106960d3401e805b0e360b2c21486050ade2cbc5498adb030605446fb81a795fa077c55c40518df62c4c02d871b00a21734575873b165e11ac04d81a715b2194462386bd15211736028805b0e360b2c04d85cd144e0cd401987230ce1173637d8051010a069c02d871b0e7600f416584290aba2b6c0a98a770b9a0e1a042c05b0f1a1bea028c6fb00b61c6c0288085031e181454888010db22a023c6c2cb08520e1c36ccde9159e00f40a986d8810b014437d803d00b61c6c16584290b0215bc3c68801010a311c54281530b9a297a042ca991502054c0428a6090030b2c2148f808f1b0b2c2148a910072060c2f9838680a3155437d8b1300b60b2c04d84290f1a15bc0288b2f15b211ac35ec6bd00b9014621482cb00b61bec2b78b1300a239bc6c587091626119c248809b15421734593478d80b61c6c3028af48db31734534405180a202ec36c473b8c6a18bc87446fb8596016c894467180b619461658429070d0e761a780bb0739181631a862f0902061429345cd80661c8a2b7cde9070d00f601e8b1283cf016c590403d80b600f45904085830637e202ec02b175d00f655c805d06960d34042803d08f6079c0c78ecf15d9079e5498f3d150d02161a6834b03ce02142b780830b9a2a2454a8a9114be180c0268f95100117360c78afd14ee03c47118ac48adf00f402d82cb1c3a0cd2265ce45152502160f3805b0596026c3178b0703be120459b80851979017655c805b0e360b2c04d88f900ba3bbc042cb8b0669017655c805b0e361e343178909013623e401e82cb0c6a18cc08b805d0b2e241c042833508f6132a042c4291f1a01ea02ecab900b61c6c317809b03ce18d402e8b310922021459b818f0902147c54a85551d1d021623384910aba130438487071b161ccc338405d96021e3431a863304ba098408b847b08be129c251821115ba2d040fc88de80b7026c59e805b15de124402e81e70a6617dc0428dbf0e0e1ccc7168aa30ade2adc6cb8de3154915be2488d50810b01740f38aaa80bb2bbc248805b167a0fec04d88e300ba2c6426187070e6638b45608edb1dfe29b202ecb3d15de016c7c8805d078a29ec5c58ab480bb2bbc02d8b3d1f22124404d83c5160229ec3028edb1b7e2b1c38387331c59016e02d8b3300ba2cf41fd82cb0c6618c421380850bee18042fe853314f62d040a9874715b914ce24288c2810b124402e8b3d01360214536815315a62b8c2b78651161a2c2c74187070e6638e47168b111b2e2b02042c085167a18cc317853319c22cf404285330b9a12043288b07154d173657a8b3d0b9a1b1e1e28b368b9b2cf402e85cd078a28b453d45cd967a15bc53f849101360f148058b3a8a6704bc1e28b00825f079c5544085967a01740ad808503ce298a042ca6d078a29ea02ecb3d00b6026c019805d090a079c4618085025e17dc2e6853308ce2aa40a88aa5154e1944263818315622acc5418e830056330a299c09b00b62cf4019805d090a230c04285cd092217dc57b853302a22b4c57184c7161a3a0c38387331c5a2b046cb8d511621173657d8eb301ea2b0a02ecb3d00b601742e686c71db62b0a363c0f515f517365c58aae80bb2cf4019809b092201742e68e2d1d662b1a2e6c09b0d921c3455a8b8b160205443028add15e219442638b371d062cea02ec05d0b9a1b1c37d8b8b15711bee59e809b092238b4364870d084e0b2c1fd80dd07e61804319825d0c62098410785f509521bec0a88aff15c23a0c3288afc8df703d456846c780ba00cc3638eb31576054455f46c79db62e2c55145cd80ba238c59e809b0b9a0f145888ac11556349439d45cd967a1804248809b1c5a1b1c37d83c516222b4c2c181fd0b99017602e8eca8adf15bc0d348918852108c2138651112112c63198631096208242f64b27964e130265ec9010b3a233a5c5c03303be42fa59ec439165922465928ecf11211cee5698af700ae1cea0d3c6350c62069c83e4b2794fe054c56f4b1d83062a5a574cae915e92c1e01e8eec95df016c5994ae98ca22ce2547cb3314cb17e45a14a2d82a62b7247ec0f715d1053e0a78de4918718cc31785b080b70ea402d489186a22a3a0f0ccbd1625016e516809b0c5e18c402d8af50ca215dc0f08dad1122240c48088fd11f214c42798e0f15b522463178073112e224c44784f3167115ae48188fd0a62230a02dc47b0ad62bbc23d856b145a0b2c04d84270aee016c59e843907e22c9c1e988fb00e62242516ca7f065a2e2c165847b0ad641aa265c4cb08bd15ae250856a83c31c6c21484230ca216541b9409b8136078416f8cca8e3710a4211836d031e0daa043c42908463e24043837083c3078416f8b9e8bff17dc3198631160e17fc67d8b108bff17dc2ff85f915ee335c58744fd89ba) (q (ReplayFast.packedGroup 6 0xd4c7bb40878136021c0a8c439086a2c846b840878342026c0a88087086e34ea0a8c151034107861598015001a0ac41d981df80f60cca0d0c09b0101045604a8f0c8103045421b8080822b0ac4689409b822a068404d8413034210341fd827b0da2209c1db810703071a1c37183c88137060c08a81a1071e104c04d86d11035069e14482a083430e3c15882b306660054006807a83070d341a58bee827735fc7bb4115822a04ec3ff842d010205460438b2d1ae104ee3b28115001a0ac400d8345012a028460f80871851045613d800d003604543ff8765014202547cd868d0e863ddc1588c1f069610e4613412b8c6235c208ac439013710b415a82b11ec20db4273809117dd021e1e28e5a81030ac403ccb131ae10176102820080b7110c226852280a3426404f4041a132068201cc469098100ce3588003806600e4001872b010e2b9a01ec3d5159100e60018041090e3672019c38f00062bd4043872a800701741c7813b00723b8c035811502762c8c5758117027600e46c3848508c2392c0198b23000601b402e838f0e36026c2ae8ae3069637346c5870915e200f4836820915e6123c2fc84bc807b23e421e8f630672180c5798cff15c100e609d8b2316662c4c04d8003006601742ae8dcd1b161c247bc8ade806704ec59182b3000601741c7871b013618d43198117006600f45858b2f004e0d34549803900a22cd4255845f090a2cdc02d8adb0926054c0258aed188e060c54d812b017a01e4336870d1d46069a02dc03d0276014459a806b1bd62bb2028c03d15da00f402e813b00a22b6c771852b071e0202028c03d00ba00cc585834d152604ec5918b2f0006009c1c7871b0136054c1958a9b188e2bb201ec03300ba0e3c38d818f0c0a00f41a68a86807b01741c7871b03c100ce02e838f0e36079c09d8b2300ba0e3c38d81510006009c036813b164601741c7803d06721c6c04d863108ce370c35d8d8b0d6e1c24019890b00a21cec18a85552241014623380330276000c04d805115b6124c02586951cc607d42e289b71aa5014623380330276000c04d81171b0e121459b8f631aa633fc6a78b8f15f900ce09d800300ba0e3c38d809b0066056c0a9860515fa2b6c6748cff00d637ac59b8d53166a123c2fc855b097900f609d8b23000601741c7871b013610a447c80330c0a2cbc0a98adb1dc601ac6f581a5071100ce09d8b230006045c5758aed02a612046c38ace800700f40018b230065000e01e8003006729bc019807b00ba0e3c2148f8c800701741c7871b0006077c0288a770c0a29a2028c05b0406014418a8b25022e18cc31a82b3166a12ac22f84850d8d0c56159805d071e1c6c31a8633022e1204302890d08bd080e15986350c66045c5858b0d090212ac22f405b80ba0e3c38d805b03cf2c2c0f0c60515c5016e04d848d00ba156c233805100b612f43848d8b1cde017c1c7871b0996063c3028a8680b70acc02e838f0e3618cc08b85f70a66078430085fd166e2d0439d805b095e3c5a0f0c2b30c6a10a42118117164a2ca424085f91ba22caa028c05f006601420efc00300ba0e3c38d8151965e1814575400383c2000a08acdeb01030694899405186360202001c11509ce0acc02e838f0e36026c31a8633022e29d453c8a6d08c6157425582a90696117c2428a7b03ce0c5452f839d1d5a1c243838d8b0e4e3af40018a630e2210fc1018a6714d2060c6fb81d103be1684535815100a10e7653a8493091e299c53e806b1bd61c3c836858112090c562ae84631cde362c38484bd0926299c101c06b1bd629a20f3c5f90c02180c53e8a7319fe29aa08ac05d013613742ac81e114ea29b4231848d069629a40f38a5f1d1e39bc35d86bf1b161a9c36e870909f63ab41018a61022a299c0d28ee2822b29b4154811502a2197c535858f19d229ea101c5590739079e02e852b071e1c6c623913283c300cc75f405d827601745918b3280bb017409dc03d1635017602e8b21025f0de459f405d96422ba423184b50136137424684ed0b9a04ec02e8ae314d22b8483682a903ce03c455e88fd0c620c541f389030f061cd447d87030b922bca02ecb2102761734276848d15d2155c231809b0c5e29fc0f38d8b03c204bc18a820302b624045cf802700ba3dac27c8b1d117104be5748463007a026c08b812f02b6130438386b70ade2c3c2428d871826053c569456f8136009c7b580f716521214448412f825e2c020f0c56f0b1a07822b7cb2115d2173409d848d09da29fc0f38d8b09ba118c04d862f062a080c0ad89010f061e1c2c9420395d2118c04d8af7004e01747b5856f1511079e246855709ba118c04d87090e2e13047bc815b04062b4209dc5cd09da1234574855709ba118c04d813b0e121c1c6c586b70e2a2bd410181e714da017452f859114c5080e7208ee283cf362c57484630136079c1018ad300ba2a145528591830619a20f3cae919d2123426e809b153a079c08a81530096398c0fa8591091a13742c685ff19fe07822ffc58d08c612d42ff85830e061e1c3c783150c4117fe1bd8a9e8b232ba423185f70ca2335c67e8b1116820aa42c8870282772ba4231809b097a17dc66b82b315d2026c31a84290846045c32886710c022d146e88cff09622b5c7bc813b0bfd19c653d8b411ef212c456e46518bee335c53245cd89da) (ReplayFast.packedGroup 6 0xfd44d886ef0e0e2b7c35b819b009e04da0a7c00d07f618d431984791f760b12033c06714fe03b602f82b280cf1cd4564804519fe03cc59640459606020c53f806701da053c5998045030e2c6c39a8456830f000c566846902aa00941798df301ee1c2459681a303ed01160018acd029e2ccc234806701da0114581808314fe05545a2848f030e07e458d82f31be603c43838ac915721ccc0638e7d1ed9061e0a78b45030e188c5998b0300062b340418a7f02aa2b7c13a82ff162607ee7798ab883f3053c5a281870c4a019c259871322763f020c3c14f1666019c076808314fe2c0c0018acd030e2c6c72580ed1606000c5668a7f02aa122c56f418788d2055401282f31be6278c10f8ecc829f2c0c0418a7f029e03dc596414f80ce053c5a2861306e5053e03380451606000c566808314fe055401281870c322d0c238868f0d6e053c56f84a71c65061e0068b0308a2019c0768083000618d4319825704c210fc0f589b5133a1ef40fc81fb15be2b24253913b08be2c6c23c894681db2c0c2fb80ed06e62d142fd843f168503b62fb8b030c5e18c459986031226136c5a1406780ce03b458d84b3010629fc58180f101ee2b2489d8b2c81db003403381190c6a18cc0768b33094e061c22f40ed9606020c53f80ed08ad07de195812281db000c5668469010629fc179806716060554012820d122637cc3848ab90346393c091406783ea2c0c0018acd010629fc0aa802504ba18c41308adf0422083c39a8b1b1c4e1a640d1847101ee2d0c596832b07d2048c7288469166501165818003159a020c53f8155004a09743188261008a07d403381f715be083c07680691636389c34c81a308e203dc5a18b2d1ca20cac85c8b3283ef097480941879606000c566808314fe055412b826108ee11e480a8b43128e074c467406784ba0984108806704250116581808314fe01140338456808b00340228013160618d4214842315be061c5a2845b163601a44db8cfd1ba22b2459681250c4e120c0fb8b331d4a2c4a22dcadf093e061c5a28b0300062b340418a7f02aa0094319863101ee2cb422d8b4308e21a3c35b8f071dbe2b2403083e9154217d40cd84a9167d116e31786310c1e136a0c3cadf008a2c0c0018acd010629fc0aa802503f2127434c81a308e22d0c22d80691636061c738445b9606020c53f845781e22b220c3c187128d10fe319862f087d11460018acd0c6618bc0e881d31686186485e443f88ee16c21b9c6330c62419a195c003159a18bc0e881d31686183c2944321801a046431a863305de0b8c5998b13094e11e422f42b580062b3417482ef05c62c845998b1306420c8c54b81211671011e25486330c621c842fa83d105a20bbc0238b328567392455c408181022ae2158c4430bd509d612e82610b7a08446e4408180062b340408b0302aa052413a4081801a000c56686350c662bd40418a7f02b2052c5998adf1c3604642538f851542117c703847916862c4c15881dd01010ac65898b390852108c590836b017a0be41a5888e84eb29fc03f8ade84c72c4c59c8003159a098c214825708462a5c0cb837302de24fa0b8d0170211054608f8170825704ac11a822f11e504ae466823911ad021e13684e8810b09b40d3407984ee041a00fd03f02960564669401b85d60c145db400d801a12f47b94015876e09d2006c00d085a02141d8832b0a2a0ac415a90b506d9003600a8451001a116c00d80790fc202843af8095010e1fec09583930fb61034209801f0fd217ac3f985c3181101e603c8087087e0aca043c53f010901e60a88079010e10fc3ba407989ba01e440d84c1010e115a03cc015082601e43ff44dd84da18b400a83fb072602547cd86830d0e1b8c26084ed101e103c26e880689db18b400a83fb081a104c41384dd8866132e1db8f510de513061448239227905460a8801488af021404a881d01261c743d1412b802a10e400a8a8d086a35c2042c085002a10d4095408588ae11442a98085097b10e400a410b84ee042a159c0871079021615982b50109124e1378638891b09b4306446385e62ee2224c6131f690f565bd810687670a6c0d9431581be183215bcec51e320f2a0f0c22f21f904ce09980731741077e1378fd8826b13442c04081878a2cb200ac08103c20052040c1df002a020409a800d056a0adc00d83150aee15c41d887650ffe10ac317825704c6000c40981930f3e028c27c809715250c5621d81df826a0eca00ac2b3002a003415883150752077a18ac1351f760f5421b84490c5e0c52224c7ff1016115c22482b5056e204c28f84f3167210aa1eac1350eca202c7dd87ff072a115c224800d003610ec21788130a3e02841ea443f885e18bc6b843d589e60254611408185660ac404083a90661020609a87db026a0acc00a800d07aa0e3c18a808116362cb4599807d0eca29fc0398f9087ab04d415982b5070e09b40868fc10f5a041c14386850d5e0a7411b8788876710bc0438812873b16e43134353885e10ea18ac2b5056e0c52195c42d1ec1021e043807980f20acc15a82b7026a054421a82e1163610aa09ac13500f20acc59682e3163504d615982b505620adc09a8315886e10aa03cc2b3056202041c78135056210d403c42058e0211c2101c2ff20dd0806273813b82763f320f3d1351fad06860db8d7a8137))) (q (ReplayFast.packedGroup 6 0x3d72033c00d01b50186006845e80ab062c2f94039893e015c7808f950071011e01a82c2808b0a24851871e805300fc71b4023805219ac011403d80062b3c565814b14d1009604080251666019c58d8045084e00f402386150c3e01541f88b2d018e0bc41718a7f03ee2c4a023c03d004a2ccc0338b1b008a011c030807f165a0bc41748a7f16423a7c1d884d880ff0094599804500ce2c6c01e806108f218c42138e9d168a01fc56483f907b22442030cb1305c20b8c59081dd1659011e01e80251666019c58d8045084e01842518373008e082c1f98ee7014d018601e80251666019c58d8045084e01841f883f900fe029e0f9894680ff39d453f82ed03ba2c82030cb4500fe00f40338b1b014e0184063cac9168a0974130832115be08640fe88e0814f01fc01e80251666019c58d80451b562b7c48785c51c4e1a640d18415165a0bc415a8a7e80ff0094599806716360f440238b4507a6018620a8b2c808f18cc31884a30bd500f60128b3300ce2c6c0228631008e0f4402a803d15be34d44818cd111fd015630a861f168a0f4c596403d801a00945998055167e128402383d100ce2c6c0228003159a18d4319862f0c621e1448089031c0e117c5a1846108f22c4c01e86991c4e07d42e585f5168901560128b3300ce2c6c2958af500fe383a023c0251666019c58d804511f6011c59f849700aa1b2c34e806115be015c09b8af500ff066421486310ad615dc1c24061884e36ac1fc83f30c2e12c202ac14105a22b7c02a8dab1591011e00688fb004a2ccc0338b1b008a000c56686350c6618bc21384a10f0a2404703845f1686118423c8b13157200f4362814115be36ac03f83f9014e12c201ec02d03461674091402580ce2c6c0018acd08d2053c59682ef004a2d141e985fd01da0b32012c04500062b34012814d02b22b7c3618a7e804b011c59f80671636053c59682ef008a18c403084b115be335422180250bde07d4105803d196900960338b1b008e2cfc0a78b2d05de000c5668491084e0f441f981411b6e04bc0128a7e80c30bbc2488003159a11a42fb84c30e0e1ccc7168e3d15722b2455080c70416018434b80ef15be0f443618f6d14fd011e0338b1b029e2cb41778491008a000c56686330c62109c0238adf095a044c3a382090d8618442fa8a7f16860f440ac8f6d1c221c62023c2ef00062b34234814d00ae011c5a28f691c221d32023c05700062b340a682ef092211a42548cd50bee1a5409c870703ea1ccc023414f83360114089861709622b7c07680671636000c566846905e633542548b3f0e52061a097c003159a18d431786c50d92068c38686fd007205b42aa85570a422ce2089c0ed00ce2c6c2138b45010629fc179811315920fe41ec88fa8227019c58d808314fe0bcc0018acd004a2d14076849108d212d415581130c5e18c40978adf187a37cc2fb8a8f02de07d40a78e27196a2ce434c869d0b8616fc0d18441147613bc37e416f80ce2c6c1798003159a009424884690c6205bc0fc85c703a23db46e58dc683f332d42e189e683a305b425a8a8f0bee0bcc0018acd004a124423482ab022618bc2e385c11eda1b1436481a30e061c3409184ef0072074459c85551b2505be3178631147617144f2414f8c6618bc23e85b0825f000c566846900ce2c6c0228631040e0bcc248890311ba172c2e28e171ed903b60018acd02b2066a033c081029e2cb407680671666389455c40679572000c566846901da053c596842908463bec23f8db516720d140338a9706e205bc09086930d4e13f4097406781da36d4033836116420c1453f805f1c85019e0018acd08d203b40a78b2d00ce2d14214842303f207ec564820d15723bec23f8db506e2387c7218a7f01aa0094781420d8d1e068c35b87091bfe3d8c56f8b430232120c6c341fb829e2cb4076913b08863bec55c41f9810629fc55c80ed00ce2d147798b431b6a3d8c1bd83610e1a2a8477e8a9681db053c596843901d907760ee8af481db2bd4590808314fe03b45898067168a18d4314862f0c6207e454b8901120607ec47c834b068e2ce40c585270a4a22e423e85690df22d0c59f87410c920f0c36b41fb81da020c53f81f9152e000c5668b1308e600b40338b450c6a10a4211862f068a0dac775818b1d52362c5998709091e3b847b18555215e2d0a0fccb21162610a42118091017e0d341b6888e81db2c4c0a78b2d01da29fc17c818788722c820a7c067168a0974130842707f6053c589818715920fd41eb8dbb15be08640fe89df05f60bf45998e9714fd061e0a78b13030e0bf40cdc08314fd061e0068067168a053c0c38b33094a18d4319819b0f0a117a0cdcb1308ee32ea0c3c003159a2c4c02286330c5e123c2fe82fb078a36fc5a18ab90e12078c0638e2b006e3c44131414f80ce053c25984a51666061c0cd830714fe07de01a8dc48337019c0a784b3094a066c0c3cb45166617f456f83fb04ba09842138ac907ea08641eb81fd13de07ec310414f87f6019c5a28003159a109c0a78b3308d2061c7b487070d6e07dc56483f51bfe36ec56f41f780ce053c0c3819b833629fc0018acd168a2ccc2348f690e12068c012812303a22ae401f8dee833701a472a418780ce2d140a78b330bfa123c1fd8045084e0c1c1808a7f1642017c1bc832306f60b7459f8b391542) (q (ReplayFast.packedGroup 6 0x3fa238c4c30837011420d847109d309b4818441b80e213ec20d827d04a201140d984e909b61ea2274c04509f601c420d825104fa06cc26d84fd1f8a20cc7f48776895b0a1414480eb0fad0dee10d844b0016007422e80d30b6213a47da84ad06f51406130847185120a1441d84710fa913f640f81e70f5113ee10d81d089df09b425882a2862b024c04a87a081ff09f424e4045808a03fc18a84ef09620a92277c451045e08e43de827d0f4a3ec44188fe90edd13b688d86b887f30fe472d44e9823a045c72944e583e218740f444298c2e183c0f74315808a3ec4022829b08ba01c4318844b08a6047400680a51fe203fc0058013003a006404f831522163e6486484e900f60a14272877f012610a2274c00b002601ec34584e58232045c841877c862b1db43ac875509ea0a1419140ff81fe0c5226ec3b7056d03fe02280ff04fa114207fc0ff098720d40f0c23903a3116c15240ff808a20a4009801d1fe203bc3ea80ff01be1e9c00580190ee6027c0498c0c81ff02947cc81a92151011607f807103c2086c20d827d0986137441487a7086608943ea81d10b7a011226ec4c309b712c483144c383c208dc3c9449d823a045c7f181ea83c303fc038845308ba07842fa823d083609f416882a1895a1ea20f0c0ff00e2007400981d101de0464005811703c21f54414883b0f22172c06f8c7d1906052c03d8b8283c30b4441687d70f26037c64080730eed074608c823d03c103fe229845d0bd6074407f828904c2046410d81e183c2085207fc45d08a617ac41d882d106e03fc11c883681ff046c08b84ad0f5203fc34287391faa3ddc6bb809109ce12743e140ff84da046408e867b0d5e0a84141821901ba101407f877700e61e4a256d0050eed0746256883b0fae074441b44b19f9e1aba256c2890962021435686af1ac21a142568f131f9a20a2258c4b1097b08943e844b1844e1f543e685c30e5d12b64118b970fa1127613e819689170a14130c26d04c111c61498119023a03ac7c3446988624362230c4090c19117e30b8fb488b70d1c3574457885e3e8a228c631053635f2220c26b0126081a214c119022e30545a6814b1821109e1fc88350b361f021fcc59d0b2e1ef21faccab1746052c66043d78cca3dda0f0c1190026007408e909d01dd047e83180a18d5e01f6342873903b901c60388119023a028408f82931fe201f418a81e10f761f0c6ac84330d060b446b0821b1e961c7a18ac7c107f21dcc414827308020f54039879083a7100418a411f80e2028408f81d304de16743d98d59084e43120e9c07101421f041fc87d504e643146ac411f9cb61f041eb87d481431ed43fa8ec50b3a1a1c3718f550fca01f43e284271b0101f608c811d052603ac2ee821880e3028421c84130016004c03e8453081e0b742258e47003a035c03883f50f6d01c621c84130016004c03e8453081e0b742258e470232045c1fa876100e22db45b58b6316ca2dbc01684731e02202438e879d023e1e12038c413081e112c0058e470026114c16e807d08720fd440183b70ec20fec03980710852100c15b858d0b3e3c743ce81d3012630020e9c119022e02fc5fe8bf517ee074c01c8bfb0c3e3012214cc67017e100c5ff43f587ea10a463382f918b910a617382ed18bd0fd65b68b6b05c22dba050c01d00160344050842f089609cc1fa842908063eec3b382c90882101c15987608883046408b8c45189218341ea8c0318c2014c0a5809905761a4221fc3b5079110a6117875a87eb007400580d10142100c2148fbb087e02541fa443f8142007400580d1084e086c08e822f0f8a300c82384010fc910a67dd82730c5e046c08e8429012602543d082811d8a099434282830d5e0a743ee4429880610bc159800b002601f45a3807300ea1e12201c00b0032027c7d08ff28143100c050821b023a411c21387b288071ed400e800b01a202846ac868518b61abc2018fb505a21f0a201c6110bba3c743d990c70f290286217843b0f761d5c005801300323eec1d487b901421edc03e8095080601d45a84427843e08943da441b8016007408e811720d10fe63e0822f0fe90fd611787dc87e308e404987a487d313fc32d825104b6363421084e487af087487f43c398822dbc0788c56836306c485680b286f72584368895e801f003c00280a086e7025489e4361820a0aec34486870daa1b8c1aa841b07910d1e3428d5882d305a46d3432b8bc6177c030432384de3c841514321881208e430642d184da423404242cd85120b1613490dc856b10bc159c3a9087509d613f864280cf10bc32c80670cb5098e136823904c339a4083418d8a961514030402385f2008a0bec17d031a099212bce5d1bf9083617583991bae397a104c28121da02c46c6850700c1019e2548d8d09be019a103c22f2006040a0fdc4df095601820fcc41309a218820fbc6830e6e07767ea8f770122139c7e941d184de3c546b381de801b003465c4165801a05920d1c00d0c8d05fe006817e8043003401040e3801a038a0cdc00d0a8d06660068cac830f003429b416f801a3f720a7c00d1f3d0506006907a816b003405a40b3801a02ca09cc00d1f4904de0068fe4825f00342f04123801a38ea089c00d1f9503b60068f1681cb003429c40db801a3f82063c00d01c9029e0068f5e81030034280407f801a) (ReplayFast.packedGroup 6 0xc2e15482ab00ea0c2a161c2c30582001489544fb85823294241863e88bb1b3436943f98532019a0ffc0df03fd026e1d483f906a611741fc809b087613ec200882a87f30fe4277c3fb0839130e2cd82b688bb0fe420ec2a9055e0f360c18d588137026c1fd84588137117420e83cd1d6e10ec04d84c309f620ba04dc4ef01360ecc26188148a3f1abc6d144ef85360ecc261902d1041134e0e29046879b0fe4269845d05520abc36888391ab21a1c34286e30d5e0f342ce87bf0536368c0ef87b10fa6179c32281c51f7a03ac0d5821889a7130c36888248987100422c4471844e35ca22ec4db07f110761fc841d0ef20a2413082370ea5107614d83f905520abc6ac86870d1a1b8c3a183c91f5e10043b881b30ed50fe63ae83a907f20a6c20e83530fee116420484010fe206cc3f3445985520abc228c1831f9910761fc82a9055e0fec209840d0fe21f9c1e486e70d021a342288fcd020e1f1c3fb826705290fe63fc841d07f21fda04dc2a9055a0e5404d445388263eea1fcc44b0fce10cc31582af055a0fe2225c3a9081a0b54225407f86860cc419b803500fd112e21d841f09dd10763fc862d085e0ea415782ad0876104c20687f10fce10cc37b82a9055e10241e4411585520ab408a9028810b08e404243f9883a1bcc34681f720ea1f7a1f8c4f31eed026e279809a852b0a54033432b80e608cc08043299f7a3a52150c2692071095e2828018841f087c11289a8841301946d441fb806a0ca471b4041806e01020d1c3a50b69066e279832283330e94735400b8016130a0cbc00b03f50636005818c830f002c195417f80160822033c00b00cd05be0058ca882cb002c0b2414f8016068a0a0c00b1ff104de005817e825f002c5e6402180160082071c00b01c5048e005819a823b002c0cc411b8016061a08cc00b02dd045e005814e8227002c0a040b5801602d2059c00b016503fe005813681db002c09740e58016048a06dc00b0225031e00580ec814f002c07240818016036a03fc00b018d01ee00580a680e3002c0404061801601fa029c00b0dfd006600580608027014c714400b80f6006408c800b0026045c1fc4045813240847eb401d8bae331c658814b1769006600c801d0a86046408d829720e1007e2078fc4803b007400c8197041e01ec00f8297022e1164229844b08ba04e402280710b6603fc3fa87ef0b3232fa03dc01d04ad007e0cb820f0032114c22581190016004c08e811700f6007c2698d6900e1083e00e81190016004c2388adf04ae052c1074257808a1e020cbc01d008a1e643f5875b1fd21fd200cc019037902a62588da280330064054801d0fea095c13d875b0236045c3ee8ff31f3602543468bef0e86139c0cb827d00e21ed46bb87ee84af14543c0801d0fea1d6c08c800b0026045c7e9807b012201cc83280ab20823f1a00cc00b003202a412b81bb0eb61e643d58f410fba027c21683b10bca139c73c4257803a1fd2107c07b14fd02a6022801d803a02a43ad82a10ede08e41418260815302a400e820f04fe1d6c8778756841f18bc6be40a9803a1d6c10d801d0232002c08e851f04ae0fc4054876f041e089c3ac451f8eb608bc3ab4403852e100a280c57f09be160227ec5c31e26101430442138ba6073410944fb883e0b54277cd6d021a0fca23bc47708ea18fa236c009000a03ba090c34f08da04847fe866e898700847e0417d800605f2101c2f7040512f60018ed887e309fc1f844ad8aca360a24ec1191b0d11c60018acc82cb05bc0b241ff84d207fa228c22b202109e613c8fde826f08f409b414580060512213c2811e35050614a8140883707342c544038c5e43aa1f8c11d022e3ce218ac2731f35095e08e81171c99036616a825681a318fc20d8d8c803b034406c8403003a306206cc093012a1e647d087dc803b034415087ef003a1fac20184530896134c3c081bf09763e843ee80951855007638e8403084e0fc418a80d10542112c005801d08ba1fbc3da85b701b2166c60344278e3a034420182a1085e18bc13f902b062a447c3cc8117023a07a410d84530232046c22e8277075a10ec1fd8fed08a218343e285ed17ee07f460443f1854210bc225845d0a2216dc31f40d181a20a84217844b08ba0fc4288902b0c7e106e13f85b687e3034438e83f1054a1abc34290291eb21e821fcc07b21050fc615084bd01a21c7415084030c5e046c1f8821184fe3fb2068c2a101a2084413f824284230344150862f02360474132829304810346150842f0c5e046c08e80d108a2099414984bd0422336a068c40300160074140827f01a2316c1f8c01d001603441f88c0a86f714747e9420784da081a150c52f00e108461288283052e0a4c6c681bb0a3a09b415186ad0d5e358434290290f5e205c40c87cb1e6a207a07fc0450f69034e1198c80808b002c00e804501fe034c108840f084e112c22e85b118f50846108804501fe103c261821b04c21b441448285106e0dec2f387d08423011407f840f0986086c28040ff808a13ec20d847101fe0fe408c811d095a0b4424e84ef04a208442f382a089df13bc3cb81e709da1f2c7e287ce89df09b425890c2895b12b425ec239097912b608c811d093a09447fb82110bce12b427744c38896002c00e845d022e034c80c43f988e2106c1fc40ff88e2106c1fc847109f6))))) (q (q (q (ReplayFast.packedGroup 6 0x3be112822f1331026e0778d91013612f41368a4309d70a2481844bd897a077404d80ef0b3e364452990290d0a3efa25ec1dd013a026c0778d9109d6290c14484bc89d714bc2cf90f1138912de134822f053a19fc82240ef813603bc25b44bd8a5e0b144dd44b784da40cc4bf40ef8136027421781dd01de109c0c0c45d205d03be0dd81808137026c5038a11013a077425b81dd140e284c04a839501de001c49a8c2709ee0ea425e40ef9f82077404e8a071b22284c04a8395085e0a040778d8d0752139c25ec54513f903be0ee8a07052e025407789a5062a1a2433a80c500e623ba077ca1703ba281c04a809d0c5e35ac07789d50bde003c7fd8c24896f0254508852f134a0c5434486750a59026e508896f013a281c25e8a170a620a3c0ee83950fc6025428c89a5062a1a0c34486871ac219d433186e30a5a284c793864b09d612dc20b809b0b2114b6217854f0a69146608589350502025425e8a170a620a3c2978a1306ae139c320858d020a102479744bd885e109c085893482370cf46e0811a835f12f40d740e581620392278c0e51b6113be2e78122812f025c27b8172819b162406683c089db14642838018896f12dc278856289d714b4275855e88bb0a24276418183ba001c1e38c1882ef05dc0c08264878f0254049894a813b027450a845d078e0e3420e8a5488bb117404e90351311117604e8a14878f02740ee8a15148240a4817868505120a143578a5513e20a947f8823914a1059627b8c2c823f020c5c3409d878e059404e820103ba0e3408f845d09dd047e08f8956878f08040b2809d03ba36441e386850b1d168611c822f13850596100809d02ca364403e858f8d5e13be152906309dd160e15f8eb484f30a2414289f2839718cc6d24165813a05840b281b71b29059604e820103ba403426d858e813b08040ee8165013a033c49082790396117685386ae84f31a2c8028285047225a47f88986828f1174723409d82ca08040a390f100fa1abc0e582a5013a08e44c3414784020594067c0a11b45027619e83a5085a18c4229843b05363fc42158fb50892185c08b81470b9e146c74c83c11d6a02740678ef51f4e19745c388d282cb08040ee858302ca0f1c34486850d3e1abc7d882791b4625fa13cc5a104f2418c4ab45a18e6224820b2c1dd1f6205942d0897f1fd628fa0b1c1630041168681486850d5e0aa44c38085131505960b284db148505960b2898b0b3f0a248174165a0521a1435786890cea02541378287058a15ac14e9063138a28bc10d8225082613442c986251cce27cc2d685db02c9160e10081dd0152160a191c4f30e7e0c8c29582830cb516667e98f231b31164e209908e8b2310241e5458f949e43045214583930a43044bf4547804a3bc2100c547040109e60af82788ac316942d6811886c302541c9840706c1151e2a38561076210b47e2841307f600947e686870d1a1b8c3a18f770adf139c21fc33d1d6a10ac15c843e8ac3281c0f38935209207745038fb1142e25bc2b085468ad701d487a4561a0ea1a0c6b0828f0d1a1d0c744858d012a1a2433a827b11de01cc06080c501560e4c4fe81f9082616f48278fb88403077450890c1140e10b41d2807d0ce60804048854f13fa151c209843a8137026c2a78583018a1584039848f1abe3d8a2a7c075210d08068608a0704023f4a2a3c6d11425151603a8397097219dc062453f88722f7229bc4391a3114d64fe853388260aca0e5cda320c6262a059c1cb016513be11b891089db0a1c4c540efa04635ac07743c79eb241d44a543558502019a0eec885078e0a6c1aa81dc89d302c408b4425886235e419e851d0856161c2128e790906367422ec0090781045e32c85cf022d0f1e45483c7114e221414482c510de14bc13188a4878f22a426d888486ab117403341dd914e2214274885709b622a41e388a3201a07741aa43c7878e150443282871fe221e4112826089d313a44548fb111463cb42768285047221e47f888a489d3079c08f889a88bb09fc878886e88b3416435c441d851213a21f4cfad02fd077613d86850e7218e40ee889a878f1b4445243558a3e2192185c2dd00220f02157c623099a106c00c42ad8386088488a42ab8a6a0fa2154c287205d045630e864281370aac08a87e701361f641fe82a9055e0f2436f86e70d1a0ab43fc8fcd00f21fdc3cd8309885e109a156c2af055a18b421986f285570d541fd8115055611643fb42ab855604543ae811501361f641c983970fbe10743f642ab822a0d5420787f107f60c2c3fb811501361f6415482af05560f2437286e70d9e1a34184807909721e6c38e87ec8617045404d87d905520abc2cb83c70dca1b3c185875c86ab045404d87d91f761f7c22e81150eba04547dd87df022a026c3ec840706a911761c9875c86ab045404d87d905520ab404a830b08ba0d521e7c59b079d107619e83b1085a14448698f7d0c7e00ec70641158a6e14cc277811501361ff4203811501361ff403a82a9055610721f5c33d085a3f0405b8fc70346153c89883eb0a7300942154537822a1da4299c3a5085a13bc21d45298a7e37ec1d68fb7087644642578f4c883b2f7468c8e031a5d045620e84ef013614a42038763022a40a4200838f0d0a201421d86af083e10bc354881103be1f22294c40708122032290c2870589) (q (ReplayFast.packedGroup 6 0x8a443944ef89de39620bfc42f02fd13be2778f468abf094476a44f580be0b721c0c3811cd913c61fe84dc82ef13c40bb84f50abe0be468a44f5860a449220dc5d30835097e1448f12827b13d4279893281670a5c010813d04be02cc10c45bf812a24ca282c62d0c5629720c3c5170a0a061a25dc235097506be2198f4882ef0fec0d74003800605da02ec29100b9113627a8a4c832f3b1c0cb8e5c87d33c2c80f844c844324cc279893a838702640e1822107d105a60e1822102d1130626089528b7704f40ed444584ee425c89b414f888611140a741f18e5607c22dbc2ed1a5916ce20f8f1e83df18640f744bd99c612f45d445b1896e2dca0f8c03f03e10fde1fb83368b57111c22185f4874f18c472b43519dca00621a4c57d0afe13240384249874e3ad2084c68506a20d2408482490de9071e19d81c68b4f1b444e3454b8a96041a13cc27911e5162e11586068a9b020c5ec454584fe40aa296cce3198a2ea228cc153186113c60d784f084a7094c75041af8a3206bc2af451985ea0c041818bbc8a0f2f4c65382ef178d13c689c8bd081cf0dbc37680e689d312a400c43c5878a1a921b7c4330a89014e1b780530cb112ee2048518889b09dc79f40d9a0a2036214cc23b097613f20b4d0e70cce13a2091c2990cae11346d9812302d20062226c44d0a9a13c2076c5050a2e03b20a7c517029d13a613990cc87d309cc86d90de81cb437c78c90e6816302c41408fad09d20fa412c80e51b7214b432040e5883e141c276863b01ca162a2d0c3b707fe130a2cfd0e71e323c2a0c0c3b7030115ae78987450ad5167613f80668b231334053458f84120e222bdc5a700f515be31683b71e1e3c4a030c42f00c1149e280852687bb170c219905b0dda0f722b5c3ff186d158e0e281f08abf342c69c82fd17a5154e6758c1d069a33d22a7d09f1d8907ae81e81ea8a971a0c3748d6e89971a0c26586868a8b037c2e58d6e89971b8c26541eb84fe16ac7d9823d038a1ad20b1c59d1ea904b613e8293047a071479290b703d6409432e812d0102058c764453585120a144f643ef87de0f9c3104271845609c4867426b84d635d41268534825704ac11985ba89f313e452d45359fae026484b407f875601fa296c5a300310a86112860c83cb08bc15041979c32065a0dbc273036d04b60f2812c802b100400a45218626380a284c0591c8906c614b81b081d3409c07484a901b11046143828910cd01fe20882d509a22e7403f83f782c21c8a03fc2d5082213441c3807f07ed018613f80610c85134e04c8852898325742798960832f37c40cb43bf877e042225ec159195d109601a82c881d30b5481384251cba03a225bcc4301e2316a244c4df094215942a941ad835a30e2218c13d0861118e318842a88bb131c81b44318bd20852212c2d51ad9100e31383cf86620cdc01a8e608797176462d439d88863b0a1aece67073903a6074855283ab0ab443541b7838607520d7c30705f62ee20d0d09b06b9049e0538126832b28748608a228327274c15d89d082c30cc401a8336824f06dc0b0827d0342064c0ca857b001e049c0d743c7a0020062094c1290b5a133c244414f8862053a1accec513410ca60b08402845b0254505422386fe39b20c6c33d070a3a640c640d78446035c4204223845a088c434420f86b2083c19489d886b3083c11c822f13390ca611a899484f308ac46d421d847a134a107c22b041d076e0e282188397146c2848018835b3fd466f41818b2e0f2a0b8c0830085057e32e800c825b000c0ed411b9eae080c2318d0081732f6405c8c3e81af0874421405d80ba072c05381ac8137004400280d680170274217809b0e3a002c288863f07623e7408d90911d6903be1c983588017027404d81dd0e3a001c21283ad085e10ec0af800b01de168413683c7082a060425e812d137605c451f4181816e150c1c5831b0486306c5f880bd169d04b622e8fd1097903be04d842503ba027438e800702be002c21783ad08760f1c13f86431b1a10542d785a700f6046483980b70302290c2608a3e8017027421783ad08761c7429784130016023e75885a90b46186408c85788017077404783c7000e0274273850b194a002a047c9bb1486289414484b68017077419480d5079e023c09680830086002c13c80ef1fa10f3e6138393008a25d2194c95705120ca20afc42f075a10ec1fd871d078e281c49a8fd704ee1a2434386750d3e1b8c2b589fd0826284c0af89a501aa08d41e78c01222a0d2c127817282bf09fc3218d8d0b5e169c273807b023205cc839815f016e25ba25ec9270a422482212cfb1013500e6016847300710ca649384b7128105c61188f59222a1a141258f748137077425e852d013a026c194841d02e2294c4ab8239200905c619e842f0c5e35e421280911ac63f0422e826d02e114b604e809b085e14bc2998fa107d606ec8884329867a10bc317842b074a04dc7da80a506a6109c2c4854b031a376c1e085f106523a6400480888a33166c30544bd813602740ee84bd14261464296896e8a3310bc1d28519126a09dc7e080dd0812183411d88ee8a5b10bc1d28519126a024c3178277020a102434486870d3e1b8c2b78f328a3318bc28e8425012204142048f19087d12f604d81dd013a3e842978a11085e0e9429989fd072e03541f581bb1899) (ReplayFast.packedGroup 6 0x190c80d825503610086145851103d603542898257004206e42bf8fdb06be020c0038c4f17f2312c2778b668087035428f402186a20a2c2888513000e07ac06a850b09fe020412b80210afe3f6c1af8171008610e4310404380420a2c28584ff0102095c31785a30c7a01ec02e81670165008614581eb0a263cdc288800701aa0a4c217850b09fe020412b85750876104c08a8083194a010c85882550526094c01081b48a3f06e462843518516144428981eb0a1613fc04086250826103c1a8436189ba21aa022c88110aa223c022886286a3002c311858d0c4a0fec06a84e701060d845b9835109ba21b21a8c07706a113c60038bfb16d2316462984ef85fe05b21b0c083000e03540778bfb16d201d40b640ef81de08dc11989a106c2268a077c0ef11a20d8446740ef845e23ac45b80ef11d90a2e12b828b075a15e2266c23310d50d46278884085170a2c2bb842f1d62186421d43238992133412b84692056168c12a83508517095c1d6857c84af10bc7d182570aca1864758425788261c74297842f051611a4758864301aa15a4128832304ae05b40038bf886470e0c255913b0221095e209828b08d23ac465282570106006a12bc2570517168c2d4811882db05b476b42578ace3ac20dbcff102e60894143826082070d4c08180b1074a06dc7f88173051614bc11282c5124a3f444d741b7836e02c449841b79fe205cc29789a1085e36240db858d1d62190c1288df51b6619642b385d513fe095c08589fa8207040c6c8896a820714bc2178ff11b22109c4b18863020624720b9c9d10ac62794137887502e6147c4ee84ef0646278228fc8750ac627940b98d9100fa147c4b3417382e62784277c26f09de2774398892d2092157a277c3eb2066259a0b9c9e70a62066c83180a113b9040e134809302060794344824d1aca14c434f817309de139c2f9c5a91d61158e2b189e310ea17cc496852f0882265a2f9c56313c602c443a8fa113ba14c481745639b9e21d42b1892d1f42277415286af0d0a40a22b1c8750126158c10389968ac7024c217827f1b1a139c3458445849a11122afc2a912cd14c6142828913cd13960038b5a832306442af40e78a62039a26dcd89036d09e613c84e509b6158c5e442b1888e0ac22f6c42d1cad0cae200832a82db05b40498f70805700ac1a682f9017e3aea24cc4991cc917ae50186d1140117a604985be8bcf1b4444545e19c9231c22efc39521150fbe160848307dd05c679b81708b6f40a41128e688a33104413042578a2e095a063c0c70371052e28c8b5f186a052c61945198a322d640a68b568a33056428c456389ca0bac5ed4507996e33348818b9889cb09e426d830105d22f2a26dc305060616da13cc507194e0c1c1788d288407139413c411b84fa158a00dc4db0236080c00d42db85b60b6420a43e587ca0c3c7bd45dd846e08ec11489d88bb339b488e45cf8b9e08dc11489d28b9f23b411288de89cb08e411b822511c907a60f484e50481136e08d84db05f20b845e544db977a0bb4682445b9412077c22d84db148e173c522840f0a5e0d4c091822f1ab21a1c33e90450752289a2e7c2390b9e0b4452445cf89b6291c22d8dbd13d20ab414f812289b7136c3688a4489b7136c66c812289b7356434286af08b608746ab89e888b7173c524828908b6136c523445b88b6291451e81df0a5e048c2ec894d012607922ecc52f02463c742c6840109b9173e22d8a45147a09b47f889e90b7708940e9445b947a08e47e4840514920a6c7da85bd0b761684523859d02450a7e14d859c835f06bc78942719e2a165c39e86e31ea9077e138854f115e10cc443826d03be22ac11c85c3053d077e0ef88ad110e153c457828908b5153e0ef88ad04e2221c14d859d0246173c4558ff110f6089420080df0a9d173e0ef88ad0536167409185a104e3077c456842f03ba221c6ac86870d46173c457829b084e16741d98dbd10b2048c455827110f5173e443828903be22b46ac86850d5e0214455845b8a5e0b14091429f85120a7a0efc88708b61b4445588870b9e22bc7f881df10f5173e831888684eb10bc13a45cb94060fc44fd432184da0c820ffc95503fe24dc2e58ff112ba14bc26d895a8b9724dc091822f04d221642e78073117907fe49b81ff0d0a1abc6ab892e83ff24bc4aa8fcd12b614bc09181ff0b7a172c7da895c8b77165c31b41af8dda06ba2d3c395220913e673683c0898310b475a444d898213e427b844c89f313e4524404b8096008e0a580228b0311e423f8580875f13cc09d42a1873a3d9a148c2910bd216ea091c9a701eb03d44e4842f10e2169c09189bd06c214cc4d941238b4e21c407a89c9085e3e844948093075e27046ac86890d0e1a7c3718f550b1a18fc2738f5312ca0a8409189ca8543356407a89c91f4224a434286af05120a847e143af90e203d44e48fa11252024c2d3840f06a60e3c1d789b300ea03141a386728b4f07844e340f581ea272c4d3828904c20a8611b88d481eb169c7f8899b01ea270406f8401134e09ec15040f5934e03546ac86850d1a1abc3a18faf138e0ecc20789cb18ea355c16880f5133603ac62145d7812a28322e9cc731892053462240ad95d605645344021815a00822e7c40107a9030604a80c08b9b11d46d045c98c6618d400c44cf899e0a6c08b45c1a22e))) (q (ReplayFast.packedGroup 6 0x7c501827b002a281431883a50802041c34386e302c6060414d89a1012e0e9c21f8db3022e10ec32c83c109020324214401f803e011403789a100c2030c04b406f808a005414f8a0480c3011400a8a05055a16840b98dbd13f9007e0228015140a10bc1d38fbb067a04dc1da83fb012e130c4d082750b3a053c08e825b0caa06646d3812e802b022c04b804500de280c13d8061003e27f421988810c5a100408386830d0e1ba4371836f1eaa058c0b9858d1342005409689ff12623f1404989fb000e132c1d68c20811701140378a03003e27f42cb906080df011400f89fd011605cc0378097011a24c413b8dcf03a50236022808d12d60ca40458173051a10bc00f89fd086605a44d081c70add0236022871d13fe007c4fe808b01ce05ca045c62f008a007c4fe83b70866220403780970b42268404589310e3a35ac4ff896b1b0a3e84793856b13f63ea43a4810906ad022e022801f13fa01bc04b840111023d64343867d212623aa037c045003e27f4200842f00c2220429780c306a603bc06a8fa109ba24c42c680930c7e0d8c6014061808a007c4fe8881082a01840778ec50d0e19f419588ea80c3011400f8415086a10e41fd89fd076e10cc440862d140609ec7e686830d121a1c37486f30d3e1b8c1b7833b1eaa058c1e481730b1a268415c8015025a08f44ff8931012601844fd836d06d6305c27380db013e3ccc3118017011625ac2b984ad03610186022801f13fa3f3434186e906de05cc20a86870dc63d542c68163134204b449886890cea0fec21988810c5a132c12388ea802b011400f89fd1102005472d8fe913421634096893080a730840208c6a803f011400f83d11102014c04b8409016601844d0835901aa09cc156859b098608d4341868707aa118420b83b90d4a358435186e30cc210e4037807301c2092c327864d03ae422425d8c710cf21254239855b1e090186022801f00a6025c0598409110209d42c6806102e60a3408a4061885e09fc6c6862f01d63ef47f68439011a1384030829102d6020c87140b3881231d406a8e1f1c9209d40f18cf720aa03ac6e74053803e103c7dd80c2803f011402989311406007c3688096803f01140f389fb1102007c7f489fe80a70114501827b0da2025c02981070d1a1d0c66c813b1342139c1f580450b96049c4ff4053808a280c368809719b2268410e804502e625ac207888111d6020c09f8132808b10740da805312fa0a1c02280b31476368c0cd86af00fa28aa059c41d00a605fc297816680a705fc0db81b510c6014c4bd826f096205b2029c29b036a10bc213859d123a11044b14045808a07040598097036a36f46b28dcf04c101160298045036a040c4bb405383823ec40298045019e28ca029c1c1008a02cc04b8fa100a6002c0f2828703d6224c4a181750d5e3f0c118829b0b3a03d20f5c045020702cc08141e5808a02cc04b81b512ee15142d0896280a702cc04b81c11b7a05cc11381b51aca09b414e86af0d0a014c4498175808a3e84853894280a70704136804501660ec481585450a2211a4155825102ea40ec02941c1808a02cc0da841d12fa28d444c828703821c744a48545012607944dc41c18382025a022c1eb008a225c0da886301663fac04b4045836a07ac4318287083a22642a7888f0166025c217871d10aa01147e884e70462363413f886c83d707ac0b981b5045608cc154904312ed08ce0da841d055225f2115c1eb02e61074515904308b507ae20e826d050a02cc04b8227053a1abc342902914563ec422d40b381663fc40b9826d03d602cc1158f4f0a5108ae115826d036a02cc7f88d6502e6224c2db845a845709b40598ff102e63eec0f5c40f0b76002a0e0c1b5083a25f47f58a3a836b3644059c41d016505fe0f08096824f14f42e8812682db3f64152817304723fc404b4115845617142c58f3b0dc21cb204bc895012e28e4500828904da40bc1518a290d5e1a1403e8a371eb2448c4a2809106f5025e5008115112a0a6c514816d146e10bc213859d128a09b44da90290d121a1434f86af21f20934143809712f21504518416d94522254052852b04de3ec439f8a30822b10b41c683a5074e25e4500828704da0a8c357807d146e0d4c7da83e10829040e20a8fc48187010c297802101aa040c4ff89a113f622041398315012a1a24343869f0dc6030c4b58115000e24c45fe85df012e10e42d3824f180603dc1e241158a5e268478e817f065216340e084db1eaa1a940b989fd043603ac21840c38042220429789a1062a1a1c37186890cea02544ff83e9018624c40558f1d0b1a136c7aa81731f7a27f2081c52f01aa0454059842f1fe2040c213845f02e605b4003822517f5059e87889b8822b0a2416280ef8a5e10744d040b38166281206bc40120f2041a059c3470d5e3f9c481408f883e10ea021c2c1194a17ca010c0210a5e08fc1d6811500421c7429784570826020c059808f09ce010c0b380ef01ae05c62e0884482cf035427840438e3a045400384570166104c29780d5011e05c4217825709921864309857300f6190c0e782550362010a08ac2570a220c8c2bc40b38826095c1608ca5172a3ac202ec23304522652010c42f0516142c27f80810a2614440f5825705260354003802109a215c42648f831b5e10ec03d81710c32187c0e790e50426) (q (ReplayFast.packedGroup 6 0x31e218acc6302d62daa0bbc17718d90a765be8b7903ae2e02073cbe1053a2f02032c06501cd05de633817718bd0c0688c8fa285f70c0417d42e79cee068a138c2e704e20b9c18a8bbb02e62f2218ac2e70362078c681430381760382180c30302ce0c02181c3030302049c68243038606342a183c20d1a610c160bb81751a9106ce0d98d1e860705d4694430185f606cc1068d0085ff09b484a414b8a0e052c05d80bd16a62d240a68b4a85fb00fc6cd42fb85f6342468181af1a290bee17d8d2702ee34e217dc17303ae34b217cc1c71a8d0bde0cc8fc70412103c26c42f5892e070a179c2f305ea2f5c0eb8be285eb08740f18d3e85e734745e1816b1a210bc673b802f0a42366212dc25b085a159412482ef9bba3f4a176c3a5085a145c2c141a9874a16d40d48198840b104c01240f398ea2dcc0798c42812f081404b80e082d310e4309841302d1052665783f5029205545c94071867a01c2117cbe71a8606c46994135875604d2062c07503ca03120e1c1c3045d044e089829b1f6a118c052811709524022171cca31fa90b461db840107990ab60438fd701c1025e04b82e2852b094c1418537043a3522141c16d002a347a129c25317b909c60e38181024e2eda027c2ab009d0386441827110ee0a0c07088a08507220c1688237108d09c6441825f844a122a070cff101c207420d3c01f108d061e2808186810f216c429825f10ba435c04381dd1e2a1d0c35082391e1216f413881a710bd09c66de865910a20a0c238425f90a6021c0ee885b1ab21a14357808510be36f442882ad053e213a043c85310b6021c42e90d704e1021e176884f10b609fc0438851052a3f2442f408790b60bb4427829f10be097c3a886a1010d0bb62d0885a8133227c04c885c849f093c5ee8daf05d5034602b80d08433103415941f1869e116a0b8c1f1059102060408218825f445c0b8405d825e0172102c1e50406116a016cb61005a2e820c6c3772261013e0c68d12805b2ed45f48beb178a2e44027802d04090bae17581b5002a341a175cbcf02ea2f120bfc17f1a5d0ba61bc8d4c85cf0b9c6848bb9036a3402173c2e7002a05fc69342e7978e05d45e842e584461052171c45b0406077a146c28d12650b861628bb519ea06c40b58cef1c6233e216fcd1317b208746a042d396e206bc5b642cf85a60b3c0f181d717610b4e6728bad043a33c2167cbab02d6339a162cbb519d6078c67a42bd9926078c64642bb8de20f6a0f7c61f03dd0aae155817303622f12155cbcf03c6341a14ec1d7043a2f52148c2911a2e05b468d4291843a00546a3428d83c2253a145ccf3176606c467642879a9205ac69d427984f2346469d81e317b909e613c8d13038e2f1213cc127002a2f62139c24f04e606d40db8d48831b2f640bf8d2a815f18c4216833d085602947da83e1070612a42c485f1085a0e9408980af031a105415f8ea7074600240e5809e84e72f3c6958d31087205b4697425b88263f1212bc40d1f75095623f8424843f2ddc30f8b7e814f0d242c880a680bb017446d821f1199029e077857f0b02029a129cbe5041a2f12127cbdd17ca06cc5e7424d8af609d2123c9390e3a2862113c227045d033e24f80ce8467023c1f942279bae08ca0f6cdc303ab131411341c39bae091a076c0ed03d9061e313862500f615fa0b4c2dd003503b684d900e81cb12ac89840d186ce08ba03dc58509d1019e0338883215601ec00583ff049a09fc1b0406780f6002c033827f050221ac2cf885280cf0a6c033407b9b7a21cc072842f0bee01ec7da8585030e03442d781d480f7220c7da8dbd10e6039421785f70b0a01ec0688d8d0b5e0a0443581c310a501ee2c285e30c7a13b403d83f910a6077c085886081cb10bc31f82750c8621ac12882810cb2214c072800b1b7a061c43981c31105039621786430502214c128865904ea21ac31f80e502d2026443980ed110509362c6859b0b2e21ac13a888a849709b42d3419184b609440c8424785be0e6a11ac2df074108ce16f839e84630b7c15e422f85be0b3a115c2df0879089e16f8398802b0bf400a421d85fe0052106c2fb0029080e1c9801483d7102c00a41e5872e00520f1c2f90029075e17b8014838f0c0c00a41c187fa00520dbc2f3002906d6178801483670bbc00a41b185da00520d7c2eb00290606174801482ff0b9c00a417785ca00520bac2e3002905ce170801482db0c1c00a416b860a00520b3c3010029058e25c801480030bac000414f8bae222a01cc2eb0071050614481ae809f013c24c413f8aca1732066c3ed019900e60a68038801b172400641398b920502099c5c9027104be11b822f044a232a093c2f5002904760918cd914350456203801482130ea46b682b280eb01d400a41038126025448f40f5886a0e02077c01b070615fa073c38105b901be61d806f16ba2fc2070c89d0472220a06dc3d916ed033e02b82d2818705dc19c801481671004509409787220052046c47f1ba900061cc820d0db600047c7408ba0ae412a038c50d00e2172487b40778bba080a037c0bd01762d3a030c0770029011619b82790029006e19a801b0029007e15d8015808a007c00a8a0500c227f414d81b30bd501860308045003e280c13d8015140a01bc7cd868d0e860fc47d889fe80df01144404061808a27ec022842d07a2) (ReplayFast.packedGroup 6 0xeac29984d1001e3f6c2bc8e87060206e40bd81890a1e043c16b8503078d04c60dc84e481db16342c940e781ce34bc1838d0681cf0c140d98d1881cb333c7b740cb8562410c7ff40439a6e35140d88bec803b10042654013849a363a008c353001f10e4007861d0c2e187c209840f0bee010c2aa80cb003a36ec04182f30022039c072829d01da05ac10e8cc902a6004a076c13117b1039e233846501ce05ac6874013891e12fc6ec80128023032c007861f0022347a072c4130872003c30f80688023003c30f841301060044007861f01b710e46a040cb8872003c209861f0106051c160409b813606c40b58b14813729d40d78a6e80bb0d9479180cb001200142ec405b8bb217b2021c439001e187430f841300ba18bc2178eb102ee016c0218f23000a002423f8dd5019603942ec836480b7003c30e805d02ee3ac478e84390c3e104c207809b01b605cc27a802d00b5036e194806d03c60c5204dc00f00ba05dc21c861f0826026c21c84130a99017602e801d026e003c21c840f0826036c79180ed0c3e0b7a09bc413081e017400e80db1e4603b4007861f026e078c0314137826e104c207805d003a03b4007861f17c904de209840f00ba007406d8f2301da003c30f813183ae018a076c4f5005a0e7206dc413081e0024002911d05ba3a2c1ce8fc7085a104c2a340a7876e060c082409b98da087462f405d8872003c30f8413081e009400e805d014e35045ec821d0136344a053c0250022018c04dc30b058500460f1801080c72f140b58d1e80bb104c041401d801e104c21c861f01060b02007c439001e018c209840f003a0a4402e809b026e0fac244409b803a003c031829108ea103c209805d0942172426f825b1b32184c30c84ad1f16072c0e785ed016a11241f5819680bb0cf42c78198803b003c0318413081e007400d82cf00d20a7410980f1065617b470f80c9223900b602f8e8b05e23f1a00ec00f003a017c02c81a2803b104c7218063001e10b474d400f886a10e400e800f005a104c0f78063014e0b3c07882bc805b104c06d801d00be025c2f0401d801e07bc209840f01b636ec0108fb1003a085431180830b1a07bc053840f0016037c031841307f60b3c0c9823711d23fbc473401d83de029c06d80630826103c10b84af02d20b3c70f80f1065500460eb8be4801f07bc0538413081e036c6dd80630c32184c74b8209094a36a4007858f1d8e0d040088019201e026c2d8401188f60b1400e80f10059003e06d8413081e36a400881ef040a0dfc10f842b0782003c2248fc11c31003e128825901b6104c2078da9000a36ec0f78613042a3a5c30c856d1c3e03b4007805d026206440a4822e843f104c20780db03de08240884213859e0c0c0788a7083df104c06d84391c0201a2053c2130872104c20780db1b76184c10a8e9703de0fec13283c303c6029c10f4265881e084c20980db1c3e36a2109c43903de104c0fdcc9503ae32620f7c063191d064e0c989db076e11420bbc52f01a904be23a82a109aa3c7402d40db8826020c21c806304c9029e2e78203025d018e20981470872018c0238daf1b6a0392031c439028e104c03182c1006a0b9a031c4131c6e00ec224806307d60bdc2448fd280c71324207800b082638dc01d8e251dea07bc0fd86130c3210d421c82b900c611b408680db0ae62d6c0f480a700c22da206dc3710b660cfc15740a783d208dc2664063881e002c71284131dea07bc0fd86130872051c06d805d05260854088821300c6386c05340db82ee0a2c06d8c54828f103c20982c3028e00147918337804a0c2a0a3c40f08260b0c21682dd1d16113c2218fc7028e151a195c3c306532dac0eb8b7085a70ca464842658826013a076d0b701d907a6168884482ef0f0c0d88c5481cb0b4c0728c69036231b20a0c849108a050442640e585a60cac0b58c6681970d6c652406980d239d416083e701ca032c161417382e605da034cdb700360f9c0728069019704347e3406980360f9c07287350caa36ec034913106760c0c04b8415004215fc2bc809d09ce1a6c0bd818503120cdc5c380cb04ca0a4c6cf81e9047d0cde19b820311da24242a8890a8677006c1f3854d0016018403a8337908a069c1684303860629d40eb8a6c860705ac0f18b08857b025c5ec429d853a0af410e816b19150be689682eb847608dc44442c185f20bac16081b117c90be66a08d2b036e2f62160c1af05d508be11780e1107e2fea117c075199e2d3a0b7c16f045e06d60b78be7087234cc0da8d4a82df2f9c0b782c1002a10e46a542ef869a0c0a160cbe702de078c6a14291885a0e9475a416f85220b040b782f9074a3f4c260803b066e38dc1774337874a130419e842d1cda0c2a0b7cb2f161611e40b742f99a420a446da8daf18ed0bbe17c8d3c85830a445df8bdf08f20bbc160429197ce05ac148833b068e0cdc161434782d60f7c1a38439163e17b21a3cdb5087231ba19dc16d1a950ce61ef85ec866f10e458f830b9fa617b401d8e47088e110c185429182d612d414884391a190cd601a8ef882e705cc0d781d718b905ce634817318c50b4e1698b6e831b129421b818c865706dc0d78b6e85d734c40b58bce83b7090c0ed8240850701c4260425384a60a0c6a4821d1a3105fe1758d1902fe2f72194cc8f02e63252191cc7102d6)))) (q (q (ReplayFast.packedGroup 6 0x62c6434039817e0d34070402380360e3c21d8e9f08f2012c6f6401b8036008c5c2816b03c63264015cdaf191d008e041801b801e0e3c206809b191e006c197831b19323244011800106960d3464d8c0f005e321c0c5805501460d0c1c34023992212441c785550aba156c64d8c87193a35547cb84c718fe32140a6803900ae034470a81dd03ea171c65084a90be217bc02d8fff16ea194c0a4401b8136323c5c2801b06323264015855d0ab6326c6438c9d070630bc05e80e1069a008c607402b88ce2e140158c0f011a310a024cc9b0047062c003401b970a026c1c78c910036008c6438049185e0e2c05e856d03bd0126011804d001e386c642849f044e02fc0398c0f01a2382c0fa8241096d008e2aa8c87012e008c64d804901360c641978c8f19222e141a5846b004e038478080bd190a386c61740498092323c74f84790592012e01f80f28093155464380231936156464e82b9069603840248eb9188501261c78b8502d202f41c18c2e8047025c1c7802308761084217813f0a4a3a1c1c2818b030a386c188831d181e31fc6428c8f00962e12011c475012e0e3c007809b06320cbc3828c8f1aaa2e140248c850a46062c0c28c0f004631fa04dc327170a310c18f8c95061e32441928c99007e027c04d80bf017a303c7058c2e813f00fc18f8c951592027c05f81a1181d027e1a2830f192201341928c9909220c7c0e18c9481371cac1648c7f08fe0dd42ae8c9a811b00dc564810f008101ae21c8c96806305640ad815318fe32246428c8700d60512014c029062e00c46214029992e2e1400a816d191e326401480f280f743447aa405b89be01ea01ec0cf1c4d00ee13d8a1a8067003c20a4017846e08a44eb400d9f76003c00b83a500660664006803b1d8200f4046847f1dea141c04d85ed018e046407181bd017100ee7dd800f001a105401981a3002e0e9419e842d1cf20a4401d85091bba3bd4283809b214a02d2006c03303463eec00b83a5085a003402d8e7905221424192852c80b73eec019800d0332003c00b8ec1007a0c9c296403d83460e942168e9b0a12006a006c03303320e9421681a9001a00f40a384871f123b3c73c403d835206f40cc81a3002e10b42b4856d1f3a14245c3400d9f76003c2168241048606e40de81c50a2a14ec7ce8249052605e415f8633001900ce7dd800f002e0e9419e842d05b600cc01e82911d36062c0df8f5b037100f60078e31061e0f9420a80691dea39b408f825d03b500ce7dd800f05b6005c19e842d0066027c740830f007a016a04fcfbb001e0b6c00b83a5085a3a6c0a3908480673eec00b90bb007a17b405d83190a59005e1d2842d087605ec03580171d0212cc0aa8177006605f4771833d085a0c3c0568e6d0269005e0bd842d074a01ac0aa84b302ee3a6c04f833d002e12747368dbb063600cc0be84bc813f391406140178522146c22383a5085a3a6c0bf80170012027a0bfc3a5085a3a6c0bd84b302aa05dc019817d00d60cf472280ad09f217b2056c0ad195d05de7dd81d91dce11d4148415582f612cc216815502ee11e471a81571f4505de0aa817b09660a4423a8fbb02af003c0cf4155806605f40bd806b074a10b40aa8e811c8a3a6a019c17b0066051a0aac177195e05540ab8ba682fb05ec771806b074a37ac0d28e3e82ef05dc657417b834637a40cc417789c62e8a0b8c9ab04da05c427589ce82e326ac0b88239044a27347f8899e82e7003c21d417183a226aa0b4c33304e1057e197831d0211052675883550a4501ee23e807a828f0a440c78d98826b36ec0d181ab033104c621784fa825f0e5404a907e8193032484d8ddf006e3662087d09b0bd900d629080351cee068c02340d7875a01b406b842f08ee1354252810f025e3ac2087c42f08ee003c30d83cb058e05fa06bc06d01c20eb40ef884b054213cc0b740998132024c04c809512a1031e00783bb082902ee00783bd082902e677a8b88810310d4111407f854e08e42f44021817202ec05e8b5480073ec403f83ab001e023c14980030b2607e420d85db0416031a001c00f075601fc21d8423052613440a38003047a07142d28625030e176c0af81310371000e0a384d1001e0eac03f8fc5079e163421d8021011e1aa404e829306ba16e410d8455039a043c0988ee301020374001806d01860ae439580d700e60edc20082b7091a233206bc1e908022e32001c3ab00fe03540078021011e1aa404e829309a2000c09a817d01ad000e00180d6828f134400783ab00fe3f141e7858d0876008404786a9013a0a4c23e85ad172a120c242813501aa0e0c0618131022201b422e80dd01af0edc20080d7056e174c13688cc818f134400783ab022210ec1fb84d107560e0c0988fdb018e15e2087c13709a2008400783ab087604c40dc8527026903b6439888b04f6074a03fc10f004203b4445887d04da16ec03f40ed821e03b4446825f10fd03b6076814680ff01fc04e40ed8512098472d821b01d9051e439827b020e1a0c374836f00fe080209bc00f1f75043e268800f075614cc7dd8131021e18947338403095e0b542fa41318a8602dc743410f875601fc0078fbb09a208fc087853b0ac207e42fa85ab039204dc08482d90262030c75c8e731d962e6c0884131884a05c413e8130826f003c7dd84d106fa0e0c2128b9c821f) (q (ReplayFast.packedGroup 6 0x282c1168f9b01820b8c34180ab1ac200d40058433003900d606c9026806700640398003075a00ac1a98033006a00de11b81d0806b00345054033812a080c17189910552287a001c003001100b61d682d5046500ae0158019005a00cc36888f50e3a06e445b8c51012600dc60c4033805a00ac1fd8019006301cc11d86d107aa424c13382770cf61a140828031001a053a018c71d205616fa016c02b001e0fec00c855511e601cc016827b04ee091c50f402d820e0f54343821b025601dc33e8293028500ae007826d03c200ac81988c48057006413683fb00e608dc1ea40199f62002400182f9003201b401583fb081a002c28c888d10c222241478f130e4a1d2a015c00900060be47d883ad06a600ac01685e68033002400182f91f62006428c83ad00060d4c2f3802a805b3ec4208800900060be413040198012000c7d880190057146444440199f620024206801901ba002c06f83ad0a3222344308873051e13f42f382930ad612d438e8111057206e407740198012103400583fb00063ec40a082eb0032123444683dd10c1006624688888013020c1d68019002a003c01980eb048201dc17040019c020002002c00f005600140048045006a0bea004c00f00560014004803501cd0026007802b000a0e3c1394005805a020c0048004805b00b400283a505850026015800f052900160078031085a00ac04180c3005a00e41b4835b0a7216640048005223900e60168031010600ac0078337018500c6007802b0106030c161802d8056003c7dd808304a60fbc00a402b805a00ac041800f1f7601d40128015031a093a016c083001e0062015c083001e006409b802b022a2f72015c06101ad00a613a82770b1a01ea013c027186e284a013c4090165008e136803a8037005400d81610e46006c08480148037006c01184010015008e02f8e2f18e9006e16a80158106005421c8001802a009400084b50582008c5ec81d7178a006c21a800f082a32941118579012d006e25a801a8047003c25a8025043a05ac689802906721052000c00100462f645f2802b094a009c016402b802a00cc0118be500562f6400a8031179e0094040801500462f94015803d17b2003c0188bcf007200fc1c48e910b62090c70482410236001a01fc02501e900f65ec8031179e36bc5e2802516aa0bbc07a8b60807311ec26b4031859600b66d782aa8057008c5f2801517b2009401682ab08f200aa016c015001e008c5f284d9004a00b40184027894e1294251800d17422f3c02181fd07b200f2011c015004635040138e2518e100b621684a5005a019471f4027802a003c02784d91a2600c40308075034d008e00a80010046009c027800f094a13640f1802500c203c463282c51dde10d4659806505ca0e24691803902de04847488c1e807315cc66e4031894a10b4260833d0aca01c42c74027802a009423c8daf004e00ae00781990bda13640638118804f36bc00784d9085a009401680270ae600aa016c00f09b210b42b2802b9bba39e2011c1e300c6008c014cdb50645008e00a801b801e105416080250671005600a801984f2006400d80231a82071c5f2402382da059c5ec401b84f200641438bdc803310ec2168dae802b005412980f3007e045412983ad17ba35240db80751a5e077c18681b50aae0ba200ac115075a13645ee806100ea0e9406b4001800232541d28001192a0ea40008c9500d6005464c820d02da323c0238b84802b000464a8015065a3a7c6478019192e05d40148c908033000421c8c94802b000464a8439000232541d48b85192e005401540018002323c00c8023003600c40018001191e026c1c7808f005a0fcc0228c91192e006415a8425013a032c1e98ca080630004647801b01360e3c0168161008a326400c8eaf04aa379c018402d80360004647831301363264079801b0002323c04d802d0566006404682fd0063303c64d855d03e100b600d8001191e0c4c5c2809b192e00641c7855501e600fc7c9808d0062327c6078601017e08ac38586dd046a10ec1a78d9b1935006e00c8001191e006c64c816b035e059c5c28c91066a325a00dc0190002008c64740198002323c00c801b08f200b464881810362325c6ea8b84805b006c2528001191e11e400c8dd3170a071c0ab8c96804f10b402e857c803700640008c8f193205ac0d78b851c06324200cc001191e026c7dd40018032006c216800105720e3c09381e305a6325c5c284a5001e00b414184d88033006c216834500020ae41c78ac900722e140138049063232440258c9d0942130419e85ed08ea355400c81390b0e328464f849b08de3ba471082308097013400d83450002125c17a8ee9017e1b146438c0f1b1616548598c7e80933eec00d4039803600041978fba803700e4000801b02be01647178c428037020c01c40019932012c643801b185e0bbc60780010aba012200dc04b00720e3c0fd801b0636326415c837d193a156c8848c0f069a0754737401b80960e3c0fd82b900360cc201bc03700a1012e02a804b0001015615c8d9880973264643855d19362b240c580070bda03246214001871e07ec64c804b068a00045c2802703d900060258fbb00960d1464c838f03f60c6c0008c90809701046214039970a00e4607804b017a30bc705801b01e5012e5c280e10696326c01c8c0f000e) (ReplayFast.packedGroup 6 0x2dc0d182cb00260e940088fc101ba364400a801b0866007c49d802380fa1bac025401f80f210041db82ba803701dc5118459127900561d28011016e3f1c29583eb04ae002c0068d9104da02cc00a88bf1b220e94008800d08b2246200ac05900e6023c27382d105720a42000c013002a114c0098015000201440038c190752004401a80990152029a00ac00100a201d400a8ba91cf63142000c013000a004c00783a90002029409b84cf02e6006c1c182d91f32442c87080390141006e6b6810d003500061d48013001e000416a8043021a08ca000c013003e002c1d48011004a008c000804d00ae013c04386830d1a35843a18b971d12018c2c6812d0159015e006803c804b0ea40088029141e003447b402387520044011897320961d24342802500a7003447a40258022024c5064023875e008c045896c804700340fb8d612096230200fc01304da007c275826d0752004401190331325008e1d78023206a260a011c00d00fa1abc6d188c8803f0ea4008841d00e601c46d1809f0d5e01f402740198102001c04182ff0d6619d400c80b08027004c00f800d004640d44624023803e0fac12b800b016e3f1c295838d001a004c13680b3122d007e05d80230872007c0308d91001201ba00fc0230872007c012800981020022011c0130046007c0298024804702ec009806100a601bc011900d00d6023402b4053812e1a1435786890cea020c04080b501620a9407b83a900a502ee20e801281670a2484a84331d5501866c88a4a804f1d3c049401380c2009c505801311e5009e0138a1f0c5e17b41da80bd020a02ec341838d07d602dc7e086e91442095c0d180dd001602cc165843307b502f60138a1f012202147e9851d127102ee4b88027143e0cf42168061020a1a0c3448d610cea02c412b82ed0016412c0898a20804f10b4030807d1f9a04ec339868709ce1b8c1488fab057202440138257016102e602680b91419019605d8a4c80b7013c02d826b1aea0a2414280a31fe2019205dcff104be27aa03fc0ff139d00ce019807e813729344fc8033850a089404d402385360a7c1aa805f00ae021410340138066004a004c009002500060008022817304bc00940178002005a05ac24b002502c60628012815f079400940ad8002047203ac0750025029e08180128147000422640438002010a050c1ad0025027e1548012813b424c009409b86e6004a04bd0290025025683a8012812741dc009408f8bca004a046c7310025021e7cd8012810b024c0094083812a004a040c395002501fe00089f680ef000450e40738002296a038c001131d01be0008a5880d7000452b406980021492033c0730025019600089f480c700044eb40618002286202fc00102450176000893680b700044ad40598002257202bc00112b1014600081ba809f000422d404d8002286a025c3b708020f6a024c4f7044100de8178012805300040ca8012804b282c81a8980803f000450c90351319004e02580291112179c217801f0092012c01b80291112179c2d0886b04ea1634009401f809600a444485e7004a007a014c001004a038402581df075e00a4445401f8262007a01bc03700962234026804b00ce2222026c04b11161b4444440378096223401b80b1009900de000804b004a03840ef888b09e600dc1eb886a806f012c7f883b303ba0a6c7da8117024a16b401b821b01d9013602588530002012c01280e103be042c6c888608097000402581e1004a107402688b31b220c2414f800703760a9c865404d809600a6217800f0566001200fc001004a038404b801f022a00a2025c00103c2077c01280e11ab21a343a1849311621a14357826d1aae21f47f890951169012610c800a805314dc68940259f760cf4216802508c601147da80cd1f3100960078025005222cc131832121021042014c41d004b04dc01281dd1112179c2d08fa110d600a442940259f761034012801507c617b2023c62f0421011600780ae80870ea407440418802029a001c00303fd00fe21683a6807b0004478403b8002136201cc001037900de0078626806b17a426980e0806701cc097401b80360112018c0e100620ea40e080750752449a018c0010062025c0e08d3a80630ea41369031005b0a240708d910002004429a845b149a3fa44a990f101fe26fa015c26d054500861d48034803b139c07082750d56268c14089330bd23d64344869f02a223b200cc3a9184d004e03d82451e55002604a8c27008231c2000c0091eb600248248009016e00240008019075a004c0348fc080270eb4004854300320e2c74280010af20e2400783fb05ae3f0406e801d0026356c240802b04361bbc07e867b0d0a0ab400383ad02960394010402b8012150c1d6801907163a140078007061e00ac037807f004300845f9402b875a038417c8552803b001c00783ad048604ac06a806f010e444c0704001803200242a183ad03e600741c583190001007605b8008803300242a180b71f7100267d8801d003200ac36880088057078447b40098032002400e83ad00560d4c47a88c7010a35740164019803a000c1d6802b06a6006446288f3122a0aa46d180a1120d007600e81e1003a00642048030805b0eb41478f13001600b40868034803b006403980031f620eb401583530a0a00cc01b8971143e288413d828f001a))) (q (ReplayFast.packedGroup 5 0x414343867d0dc6040407d8f55041e03742c68e931af20222006c001000e000c00c801100161014004862f0bda366406483271805001e000801100161014009800f000e005c00e8081001900760028001001e0a3413b80150022002c00485a100f6268c2c6827f003a1902007c01500120a04008800b001e024c34386e3003e3d52007c0010022002c00485a10c5e004c4d18309141e10cc00d841901ba274c74980471ad602ac0ae819d12d9000e00a8003001e00241408011001601ec00fc58d0d55000e000800f0006004400580090b42041c03d86830b1a358413a8eb1135a248c2738f13010a1112007c009001e3e8400f402186f6002200fc00104ee09b412280030022002c009893d053222da007c0010022002c2028013003e0204007806704da000c47b80010022002c00f8245004e3c4a00fc00104da091400180110016004c507829911d9000e004800306120a7c00b9100803700042e184331ade152c36082451e8900460008013089607ac0088005089600ea00bc00103c200d2004c00103c2005c02980170032004c1d4800914190066000801303d6001401d8010802f1b440004013802a004c33d86850126015c0274013800200542048012802b07840004013813a00f2008c001015e058c06d8d48801f14fc5ec400d984e10e461440058bee0002001cfb51f76011401f8f990b12376a000c013000200340028d91016e003c1d48011002a000c00b8031001643ec00c801f00c90066144802b1aba008200bc04f141a24cc09e808e80070ea40088069000e020c00b80030032006c0f3805c803701a40248c2c803324ec0b2804c80070ea400880030032016a001c28901060ea4008800f011a066c1df800300361a0a00bc08300d2001c0518c2c802b0ea40088d91002a005c511809b21e201fa00bc3a90022364400f80ff002e43c4012401f9b22007c507825f13d9007e01483af0065005e4df83af00bd00561d48011016e003c00a8017003e28347f380310512008a00fc0670022007c05c4017875200540338fc101ba034c01683af012a017c34380ff0cfa005c07c402d9f8203741d4801500ce034c01689a301fe173c640402d875202dc0078fe7006200b4011c6ad0016006e6b08020802b0044011801b002a03fc01b88ed0b9e074201bc3af003e00f2011c8f51212007e144803680370b3409d88ed09e600f200ac01100be23441d78170801b00047e080dd0026364414b80b7074a00341f581a31f8e004412b82cb05ae14ac2a4800b002a006c00f8023016609a41378170804743c446c401f825204ca00dc00d11ee23d42198022802b00041f582570016) (q (ReplayFast.packedGroup 2 0x1c0018011001600340048ba500aa0102004c0090022002c003800d1af2163482f8104801b002414f808501220024008800b0026003449e84330036106406e892b1d26011c055815d033a3f0448d400d8042001a002c007000a0244042802112450016000800500060034017800700da004400584050012) (ReplayFast.packedGroup 0 0x5400080110016000c2d080048007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21992 : (runProg 6 (evenMask 217) (s21992,get4 s21992 0) p21992).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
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
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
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
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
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
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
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
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h14 h24 h42 h64 h72 h76 h78 h79 h80 h84 h96 h103 h106 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u42 (R u14 (R u12 Z472 12) 14) 42)
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u112 := (R (R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80) u96 96)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u46 := (R u45 (R u42 (R u14 Z2336 14) 42) 45)
  have u111 := (R u112 (R u109 (R u103 Z2410 103) 109) 112)
  have u48 := (R u112 Z2435 112)
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s21992 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4565,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1388,(R Z5714 u96 96),Z1388,Z1388⟩,⟨(R u42 (R u12 Z2246 12) 42),(R Z6909 u10 10),(R u42 (R u12 Z2246 12) 42),(R u42 (R u12 Z2246 12) 42)⟩,Z3066⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z4849 u72 72) u96 96),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u93 Z1535 93),Z6032,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2555 113),Z7323,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3439⟩,⟨⟨(R (R u12 (R Z591 u10 10) 12) u16 16),(R Z5380 u84 84),(R (R u12 (R Z591 u10 10) 12) u16 16),(R (R u12 (R Z591 u10 10) 12) u16 16)⟩,⟨Z1835,Z6524,Z1835,Z1835⟩,⟨Z2763,Z7733,Z2763,Z2763⟩,Z3765⟩,⟨⟨Z1132,Z5556,Z1132,Z1132⟩,⟨(R u103 Z2016 103),Z6773,(R u103 Z2016 103),(R u103 Z2016 103)⟩,(R Z2892 u128 128),(R (R Z4270 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4679,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1417,(R Z5751 u96 96),Z1417,Z1417⟩,⟨(R u109 Z2315 109),Z7009,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R Z3099 u128 128)⟩,⟨⟨(R (R Z295 u72 72) u78 78),(R Z4875 u72 72),(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z6168 u64 64) u128 128),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2602 113),(R (R Z7397 u64 64) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3540⟩,⟨⟨Z906,Z5425,Z906,Z906⟩,⟨Z1856,(R (R Z6628 u64 64) u128 128),Z1856,Z1856⟩,⟨Z2782,(R (R Z7762 u64 64) u128 128),Z2782,Z2782⟩,Z3829⟩,⟨⟨Z1177,(R Z5598 u96 96),Z1177,Z1177⟩,⟨(R Z2056 u48 48),(R (R Z6817 u64 64) u128 128),(R Z2056 u48 48),(R Z2056 u48 48)⟩,Z2968,Z4334⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4786 u72 72) u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R (R Z1464 u76 76) u84 84) u96 96),Z5805,(R (R (R Z1464 u76 76) u84 84) u96 96),(R (R (R Z1464 u76 76) u84 84) u96 96)⟩,⟨(R u49 Z2505 49),(R Z7180 u10 10),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(R Z3206 u128 128)⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R (R Z5329 u84 84) u96 96),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R Z1759 u106 106),Z6256,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2651,(R Z7567 u24 24),Z2651,Z2651⟩,Z3639⟩,⟨⟨(R Z984 u84 84),Z5467,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6704,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2822,(R (R Z7807 u64 64) u128 128),Z2822,Z2822⟩,Z3878⟩,⟨⟨Z1254,Z5639,Z1254,Z1254⟩,⟨(R Z2133 u106 106),Z6845,(R Z2133 u106 106),(R Z2133 u106 106)⟩,Z3003,Z4462⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4815 u72 72) u96 96),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u93 Z1495 93),Z5960,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2522,(R Z7250 u10 10),Z2522,Z2522⟩,Z3333⟩,⟨⟨(R Z538 u15 15),(R Z5357 u84 84),(R Z538 u15 15),(R Z538 u15 15)⟩,⟨Z1819,(R Z6452 u24 24),Z1819,Z1819⟩,⟨(R u113 Z2714 113),(R (R (R Z7672 u24 24) u64 64) u128 128),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3708⟩,⟨⟨(R u93 Z1070 93),Z5508,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1963,(R (R Z6747 u64 64) u128 128),Z1963,Z1963⟩,(R (R Z2865 u24 24) u64 64),(R Z4010 u72 72)⟩,⟨⟨Z1348,Z5668,Z1348,Z1348⟩,⟨Z2218,Z6871,Z2218,Z2218⟩,Z3038,(R Z4520 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4574,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1395,(R Z5721 u96 96),Z1395,Z1395⟩,⟨(R u42 (R u12 Z2258 12) 42),(R Z6915 u10 10),(R u42 (R u12 Z2258 12) 42),(R u42 (R u12 Z2258 12) 42)⟩,(R Z3077 u64 64)⟩,⟨⟨(R u65 Z221 65),(R (R Z4856 u72 72) u96 96),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u29 Z1557 29),Z6060,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2574,(R (R Z7352 u64 64) u128 128),Z2574,Z2574⟩,Z3455⟩,⟨⟨(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46),(R Z5388 u84 84),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46)⟩,⟨Z1839,Z6548,Z1839,Z1839⟩,⟨Z2770,Z7741,Z2770,Z2770⟩,Z3794⟩,⟨⟨Z1136,Z5575,Z1136,Z1136⟩,⟨(R (R u103 Z2027 103) u111 111),(R Z6794 u24 24),(R (R u103 Z2027 103) u111 111),(R (R u103 Z2027 103) u111 111)⟩,(R u113 Z2933 113),(R Z4276 u84 84)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4686,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u12 Z1421 12),Z5758,(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u109 Z2325 109),(R (R Z7021 u64 64) u128 128),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3105⟩,⟨⟨(R (R Z299 u72 72) u78 78),(R Z4893 u72 72),(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6192 u10 10),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2612 113),(R (R Z7500 u64 64) u128 128),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3575⟩,⟨⟨Z927,Z5439,Z927,Z927⟩,⟨Z1860,Z6644,Z1860,Z1860⟩,⟨Z2786,Z7770,Z2786,Z2786⟩,Z3854⟩,⟨⟨Z1184,(R Z5605 u96 96),Z1184,Z1184⟩,⟨(R u112 (R u103 Z2061 103) 112),(R (R (R Z6828 u24 24) u64 64) u128 128),(R u112 (R u103 Z2061 103) 112),(R u112 (R u103 Z2061 103) 112)⟩,Z2983,Z4366⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4796 u72 72) u84 84),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u29 Z1472 29),Z5813,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u113 Z2509 113),(R Z7220 u10 10),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3228⟩,⟨⟨(R u65 Z441 65),(R Z5339 u84 84),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1763 u106 106),(R (R Z6292 u64 64) u128 128),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2659,Z7589,Z2659,Z2659⟩,Z3649⟩,⟨⟨Z991,Z5472,Z991,Z991⟩,⟨Z1930,Z6717,Z1930,Z1930⟩,⟨(R u103 Z2829 103),(R (R Z7822 u64 64) u128 128),(R u103 Z2829 103),(R u103 Z2829 103)⟩,Z3882⟩,⟨⟨(R u93 Z1287 93),Z5648,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R u42 (R Z2158 u10 10) 42) u46 46),Z6849,(R (R u42 (R Z2158 u10 10) 42) u46 46),(R (R u42 (R Z2158 u10 10) 42) u46 46)⟩,Z3011,Z4475⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4826 u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u29 Z1501 29),(R Z5984 u24 24),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2526 49),(R Z7259 u10 10),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3351⟩,⟨⟨(R u79 Z556 79),(R Z5362 u84 84),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1823,(R Z6468 u24 24),Z1823,Z1823⟩,⟨Z2736,Z7694,Z2736,Z2736⟩,Z3716⟩,⟨⟨(R u93 Z1083 93),Z5526,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1969,(R Z6753 u10 10),Z1969,Z1969⟩,Z2870,(R Z4015 u72 72)⟩,⟨⟨Z1354,Z5676,Z1354,Z1354⟩,⟨Z2225,(R (R Z6880 u64 64) u128 128),Z2225,Z2225⟩,Z3045,(R Z4532 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4583,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1408,(R Z5739 u96 96),Z1408,Z1408⟩,⟨Z2276,(R Z6947 u24 24),Z2276,Z2276⟩,Z3082⟩,⟨⟨Z247,(R Z4862 u72 72),Z247,Z247⟩,⟨(R u93 Z1590 93),Z6080,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2578 49),(R (R Z7369 u64 64) u128 128),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3489⟩,⟨⟨(R (R u79 (R Z776 u77 77) 79) u111 111),(R Z5407 u84 84),(R (R u79 (R Z776 u77 77) 79) u111 111),(R (R u79 (R Z776 u77 77) 79) u111 111)⟩,⟨Z1847,Z6564,Z1847,Z1847⟩,⟨Z2774,Z7746,Z2774,Z2774⟩,Z3811⟩,⟨⟨Z1142,Z5584,Z1142,Z1142⟩,⟨Z2042,(R (R Z6805 u64 64) u128 128),Z2042,Z2042⟩,(R u42 Z2949 42),(R Z4306 u84 84)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4710,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1426,Z5783,Z1426,Z1426⟩,⟨(R u109 Z2363 109),Z7082,(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u103 Z342 103),(R Z4901 u72 72),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6216 u10 10),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2616 113),(R (R Z7521 u64 64) u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3616⟩,⟨⟨(R Z933 u84 84),(R Z5454 u96 96),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1865,Z6664,Z1865,Z1865⟩,⟨Z2796,(R (R Z7786 u64 64) u128 128),Z2796,Z2796⟩,Z3861⟩,⟨⟨Z1198,Z5611,Z1198,Z1198⟩,⟨(R u112 Z2070 112),Z6833,(R u112 Z2070 112),(R u112 Z2070 112)⟩,(R Z2993 u106 106),Z4411⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4801 u72 72),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u93 Z1484 93),Z5860,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2513 113),(R (R (R (R Z7237 u10 10) u24 24) u64 64) u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3237⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R Z5343 u84 84),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨Z1789,Z6408,Z1789,Z1789⟩,⟨Z2671,(R (R Z7617 u64 64) u128 128),Z2671,Z2671⟩,Z3672⟩,⟨⟨Z998,Z5479,Z998,Z998⟩,⟨Z1943,Z6724,Z1943,Z1943⟩,⟨(R u103 Z2833 103),(R (R Z7847 u64 64) u128 128),(R u103 Z2833 103),(R u103 Z2833 103)⟩,Z3886⟩,⟨⟨Z1307,(R Z5653 u96 96),Z1307,Z1307⟩,⟨Z2189,Z6856,Z2189,Z2189⟩,Z3028,Z4502⟩⟩,⟨⟨⟨(R u12 Z152 12),(R Z4834 u72 72),(R u12 Z152 12),(R u12 Z152 12)⟩,⟨(R u29 Z1505 29),Z6000,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2531 49),(R (R (R Z7271 u10 10) u64 64) u128 128),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3380⟩,⟨⟨(R u12 Z573 12),(R (R Z5369 u84 84) u96 96),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨Z1827,(R Z6484 u24 24),Z1827,Z1827⟩,⟨Z2746,Z7706,Z2746,Z2746⟩,Z3724⟩,⟨⟨(R Z1118 u24 24),(R Z5539 u96 96),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1974,(R Z6758 u10 10),Z1974,Z1974⟩,Z2878,(R Z4039 u72 72)⟩,⟨⟨Z1358,Z5696,Z1358,Z1358⟩,⟨(R Z2236 u111 111),Z6890,(R Z2236 u111 111),(R Z2236 u111 111)⟩,Z3049,(R Z4543 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4610,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1412,(R Z5747 u96 96),Z1412,Z1412⟩,⟨(R u45 Z2303 45),(R (R (R Z6981 u24 24) u64 64) u128 128),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3092⟩,⟨⟨(R u14 Z267 14),(R Z4867 u72 72),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u93 Z1594 93),Z6120,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2588 49),(R (R Z7387 u64 64) u128 128),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3500⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5417 u84 84),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1852,Z6596,Z1852,Z1852⟩,⟨Z2778,(R (R Z7753 u64 64) u128 128),Z2778,Z2778⟩,Z3823⟩,⟨⟨Z1148,Z5592,Z1148,Z1148⟩,⟨(R (R Z2051 u39 39) u48 48),Z6810,(R (R Z2051 u39 39) u48 48),(R (R Z2051 u39 39) u48 48)⟩,Z2959,(R Z4326 u96 96)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4727,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u12 Z1432 12),Z5787,(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨(R u112 (R u80 Z2479 80) 112),(R (R (R Z7117 u24 24) u64 64) u128 128),(R u112 (R u80 Z2479 80) 112),(R u112 (R u80 Z2479 80) 112)⟩,(R (R Z3182 u46 46) u64 64)⟩,⟨⟨Z354,(R Z5317 u84 84),Z354,Z354⟩,⟨Z1712,(R (R (R Z6232 u10 10) u64 64) u128 128),Z1712,Z1712⟩,⟨Z2645,Z7546,Z2645,Z2645⟩,Z3620⟩,⟨⟨Z960,(R Z5461 u96 96),Z960,Z960⟩,⟨Z1870,(R (R Z6688 u64 64) u128 128),Z1870,Z1870⟩,⟨Z2817,Z7797,Z2817,Z2817⟩,Z3874⟩,⟨⟨(R (R (R Z1248 u72 72) u84 84) u96 96),Z5616,(R (R (R Z1248 u72 72) u84 84) u96 96),(R (R (R Z1248 u72 72) u84 84) u96 96)⟩,⟨(R u45 (R u42 Z2090 42) 45),Z6840,(R u45 (R u42 Z2090 42) 45),(R u45 (R u42 Z2090 42) 45)⟩,(R Z2997 u106 106),Z4434⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4809 u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u93 Z1489 93),Z5870,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2517 113),(R Z7242 u10 10),(R u113 Z2517 113),(R u113 Z2517 113)⟩,(R (R Z3260 u111 111) u128 128)⟩,⟨⟨(R (R Z510 u78 78) u106 106),(R Z5351 u84 84),(R (R Z510 u78 78) u106 106),(R (R Z510 u78 78) u106 106)⟩,⟨(R u103 Z1798 103),Z6428,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R Z2679 u84 84),(R Z7637 u24 24),(R Z2679 u84 84),(R Z2679 u84 84)⟩,Z3689⟩,⟨⟨Z1005,Z5503,Z1005,Z1005⟩,⟨(R Z1950 u46 46),Z6735,(R Z1950 u46 46),(R Z1950 u46 46)⟩,Z2843,(R Z4002 u72 72)⟩,⟨⟨Z1335,(R Z5660 u96 96),Z1335,Z1335⟩,⟨Z2209,(R (R Z6862 u64 64) u128 128),Z2209,Z2209⟩,Z3032,(R Z4515 u96 96)⟩⟩,⟨⟨⟨Z164,(R Z4843 u72 72),Z164,Z164⟩,⟨(R u29 Z1509 29),Z6016,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2551 113),(R (R (R Z7282 u10 10) u64 64) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3428⟩,⟨⟨(R (R u12 (R Z586 u10 10) 12) u16 16),(R Z5373 u84 84),(R (R u12 (R Z586 u10 10) 12) u16 16),(R (R u12 (R Z586 u10 10) 12) u16 16)⟩,⟨Z1831,Z6500,Z1831,Z1831⟩,⟨Z2754,(R (R Z7722 u64 64) u128 128),Z2754,Z2754⟩,Z3739⟩,⟨⟨Z1124,Z5548,Z1124,Z1124⟩,⟨(R u103 Z2009 103),Z6769,(R u103 Z2009 103),(R u103 Z2009 103)⟩,(R Z2887 u128 128),(R Z4047 u72 72)⟩,⟨⟨Z1369,Z5707,Z1369,Z1369⟩,⟨(R Z2241 u111 111),(R (R Z6905 u10 10) u24 24),(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3054,(R Z4551 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4566,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1389,(R Z5715 u96 96),Z1389,Z1389⟩,⟨(R u12 Z2251 12),(R Z6910 u10 10),(R u12 Z2251 12),(R u12 Z2251 12)⟩,Z3067⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),(R (R Z4850 u72 72) u96 96),(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1553,(R Z6036 u10 10),Z1553,Z1553⟩,⟨(R u113 Z2556 113),Z7330,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3451⟩,⟨⟨(R (R u14 (R (R Z692 u10 10) u13 13) 14) u16 16),(R Z5381 u84 84),(R (R u14 (R (R Z692 u10 10) u13 13) 14) u16 16),(R (R u14 (R (R Z692 u10 10) u13 13) 14) u16 16)⟩,⟨Z1836,(R (R Z6532 u64 64) u128 128),Z1836,Z1836⟩,⟨Z2764,Z7734,Z2764,Z2764⟩,Z3767⟩,⟨⟨Z1133,Z5558,Z1133,Z1133⟩,⟨(R u103 Z2022 103),Z6777,(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R u49 Z2895 49),(R Z4273 u84 84)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4682,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1418,(R Z5752 u96 96),Z1418,Z1418⟩,⟨(R u109 Z2316 109),Z7011,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R Z3100 u128 128)⟩,⟨⟨(R Z296 u72 72),(R Z4890 u72 72),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R Z6172 u10 10),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2603 113),(R Z7489 u24 24),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3566⟩,⟨⟨Z907,(R Z5432 u96 96),Z907,Z907⟩,⟨Z1857,Z6632,Z1857,Z1857⟩,⟨Z2783,(R (R Z7765 u64 64) u128 128),Z2783,Z2783⟩,Z3830⟩,⟨⟨Z1179,(R Z5599 u96 96),Z1179,Z1179⟩,⟨(R u103 Z2057 103),(R Z6818 u24 24),(R u103 Z2057 103),(R u103 Z2057 103)⟩,Z2973,Z4336⟩⟩,⟨⟨⟨Z87,(R (R Z4787 u72 72) u84 84),Z87,Z87⟩,⟨(R (R (R Z1465 u76 76) u84 84) u96 96),Z5806,(R (R (R Z1465 u76 76) u84 84) u96 96),(R (R (R Z1465 u76 76) u84 84) u96 96)⟩,⟨(R u113 Z2506 113),(R (R (R Z7187 u10 10) u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,(R Z3207 u128 128)⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R Z5330 u84 84),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R Z1760 u106 106),Z6272,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2652,(R Z7572 u24 24),Z2652,Z2652⟩,Z3642⟩,⟨⟨(R Z985 u84 84),Z5469,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z6708 u64 64) u128 128),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u103 Z2823 103),(R (R Z7811 u64 64) u128 128),(R u103 Z2823 103),(R u103 Z2823 103)⟩,Z3879⟩,⟨⟨(R u29 Z1255 29),Z5640,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u42 Z2144 42),Z6846,(R u42 Z2144 42),(R u42 Z2144 42)⟩,Z3005,Z4466⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4816 u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1497 93),(R Z5964 u10 10),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2523 49),(R Z7251 u10 10),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3335⟩,⟨⟨(R u79 Z550 79),(R Z5359 u84 84),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1820,(R Z6456 u24 24),Z1820,Z1820⟩,⟨(R u113 Z2719 113),(R (R (R Z7677 u24 24) u64 64) u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3710⟩,⟨⟨(R u93 Z1076 93),Z5511,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1966,(R Z6750 u10 10),Z1966,Z1966⟩,(R (R Z2866 u24 24) u64 64),(R Z4011 u72 72)⟩,⟨⟨Z1349,Z5669,Z1349,Z1349⟩,⟨Z2219,Z6872,Z2219,Z2219⟩,Z3042,(R Z4529 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4576,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1396,(R Z5722 u96 96),Z1396,Z1396⟩,⟨(R u12 Z2262 12),(R (R (R Z6916 u10 10) u64 64) u128 128),(R u12 Z2262 12),(R u12 Z2262 12)⟩,(R Z3078 u64 64)⟩,⟨⟨(R u65 Z226 65),(R (R Z4857 u72 72) u96 96),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u29 Z1564 29),Z6068,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2575,Z7354,Z2575,Z2575⟩,Z3456⟩,⟨⟨(R (R u14 (R (R Z696 u10 10) u13 13) 14) u46 46),(R Z5389 u84 84),(R (R u14 (R (R Z696 u10 10) u13 13) 14) u46 46),(R (R u14 (R (R Z696 u10 10) u13 13) 14) u46 46)⟩,⟨Z1840,Z6552,Z1840,Z1840⟩,⟨Z2771,Z7742,Z2771,Z2771⟩,Z3795⟩,⟨⟨Z1137,Z5576,Z1137,Z1137⟩,⟨(R (R u103 Z2028 103) u111 111),Z6795,(R (R u103 Z2028 103) u111 111),(R (R u103 Z2028 103) u111 111)⟩,Z2942,(R Z4277 u84 84)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4687,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u12 Z1423 12),Z5760,(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u111 111),(R (R Z7026 u64 64) u128 128),(R (R u109 (R Z2328 u77 77) 109) u111 111),(R (R u109 (R Z2328 u77 77) 109) u111 111)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z300,(R Z4898 u72 72),Z300,Z300⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6196 u10 10),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2613 113),(R Z7501 u24 24),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3613⟩,⟨⟨(R Z930 u84 84),(R Z5443 u96 96),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1861,Z6648,Z1861,Z1861⟩,⟨Z2787,(R (R Z7775 u64 64) u128 128),Z2787,Z2787⟩,Z3855⟩,⟨⟨Z1193,(R Z5606 u96 96),Z1193,Z1193⟩,⟨(R u103 Z2062 103),Z6829,(R u103 Z2062 103),(R u103 Z2062 103)⟩,Z2985,(R Z4378 u96 96)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4797 u72 72) u84 84),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u29 Z1473 29),Z5815,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u113 Z2510 113),(R (R Z7228 u10 10) u24 24),(R u113 Z2510 113),(R u113 Z2510 113)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u65 Z446 65),(R Z5340 u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1765,(R Z6356 u24 24),Z1765,Z1765⟩,⟨Z2662,Z7602,Z2662,Z2662⟩,Z3651⟩,⟨⟨Z992,Z5475,Z992,Z992⟩,⟨Z1936,Z6718,Z1936,Z1936⟩,⟨(R u103 Z2830 103),(R (R Z7826 u64 64) u128 128),(R u103 Z2830 103),(R u103 Z2830 103)⟩,Z3883⟩,⟨⟨(R u93 Z1292 93),Z5649,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R u42 (R Z2159 u10 10) 42) u46 46),Z6850,(R (R u42 (R Z2159 u10 10) 42) u46 46),(R (R u42 (R Z2159 u10 10) 42) u46 46)⟩,Z3018,Z4478⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4827 u72 72) u96 96),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u29 Z1502 29),Z5988,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2528 49),(R Z7265 u10 10),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3352⟩,⟨⟨(R u79 Z557 79),(R (R Z5363 u84 84) u96 96),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1824,(R Z6472 u24 24),Z1824,Z1824⟩,⟨Z2737,(R (R Z7696 u64 64) u128 128),Z2737,Z2737⟩,Z3718⟩,⟨⟨Z1091,(R Z5532 u96 96),Z1091,Z1091⟩,⟨Z1971,(R Z6754 u10 10),Z1971,Z1971⟩,Z2872,(R Z4027 u72 72)⟩,⟨⟨Z1355,Z5678,Z1355,Z1355⟩,⟨Z2230,(R (R Z6882 u64 64) u128 128),Z2230,Z2230⟩,Z3046,(R Z4538 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4584,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1409,(R Z5740 u96 96),Z1409,Z1409⟩,⟨(R u112 Z2285 112),Z6954,(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3086⟩,⟨⟨(R u14 Z261 14),(R Z4864 u72 72),(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R u93 (R u79 Z1591 79) 93),Z6084,(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u49 Z2579 49),Z7371,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3491⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5413 u84 84),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1848,(R (R Z6568 u64 64) u128 128),Z1848,Z1848⟩,⟨Z2775,(R (R Z7747 u64 64) u128 128),Z2775,Z2775⟩,Z3813⟩,⟨⟨Z1143,Z5586,Z1143,Z1143⟩,⟨Z2043,(R Z6806 u24 24),Z2043,Z2043⟩,(R u42 Z2952 42),(R Z4310 u84 84)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4718,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u12 Z1427 12),Z5784,(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u45 Z2394 45),Z7089,(R u45 Z2394 45),(R u45 Z2394 45)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u79 Z343 79),(R Z4902 u72 72),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6220 u10 10),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2617 113),(R (R Z7530 u64 64) u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3617⟩,⟨⟨Z941,(R Z5455 u96 96),Z941,Z941⟩,⟨Z1866,(R (R Z6672 u64 64) u128 128),Z1866,Z1866⟩,⟨(R Z2810 u39 39),(R (R Z7790 u64 64) u128 128),(R Z2810 u39 39),(R Z2810 u39 39)⟩,Z3866⟩,⟨⟨Z1199,Z5613,Z1199,Z1199⟩,⟨(R u112 Z2073 112),Z6837,(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z2994,Z4422⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4802 u72 72) u96 96),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u93 Z1485 93),Z5861,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2514 113),(R Z7238 u10 10),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3255⟩,⟨⟨(R (R (R Z507 u76 76) u78 78) u106 106),(R Z5346 u84 84),(R (R (R Z507 u76 76) u78 78) u106 106),(R (R (R Z507 u76 76) u78 78) u106 106)⟩,⟨(R Z1791 u39 39),Z6412,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R Z2676 u84 84),(R (R Z7622 u64 64) u128 128),(R Z2676 u84 84),(R Z2676 u84 84)⟩,Z3674⟩,⟨⟨Z999,Z5480,Z999,Z999⟩,⟨(R Z1945 u46 46),Z6725,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2835,(R (R Z7848 u64 64) u128 128),Z2835,Z2835⟩,(R (R Z3987 u72 72) u84 84)⟩,⟨⟨Z1322,(R Z5654 u96 96),Z1322,Z1322⟩,⟨Z2197,Z6857,Z2197,Z2197⟩,Z3029,Z4503⟩⟩,⟨⟨⟨(R u12 Z158 12),(R (R Z4838 u72 72) u96 96),(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z6004,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u49 Z2532 49),(R Z7272 u10 10),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3393⟩,⟨⟨(R u12 Z574 12),(R (R Z5370 u84 84) u96 96),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨Z1828,(R Z6488 u24 24),Z1828,Z1828⟩,⟨Z2748,Z7710,Z2748,Z2748⟩,Z3733⟩,⟨⟨(R Z1119 u24 24),(R Z5540 u96 96),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1975,(R (R (R Z6763 u10 10) u64 64) u128 128),Z1975,Z1975⟩,Z2879,(R Z4042 u72 72)⟩,⟨⟨Z1359,Z5697,Z1359,Z1359⟩,⟨(R Z2237 u111 111),(R (R Z6900 u64 64) u128 128),(R Z2237 u111 111),(R Z2237 u111 111)⟩,Z3050,(R Z4544 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4612,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1413,(R Z5748 u96 96),Z1413,Z1413⟩,⟨(R u45 Z2306 45),Z6984,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3093⟩,⟨⟨Z270,(R Z4870 u72 72),Z270,Z270⟩,⟨(R u93 (R u79 Z1595 79) 93),Z6152,(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨(R u49 Z2589 49),(R (R Z7391 u64 64) u128 128),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3505⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5420 u96 96),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1853,(R (R Z6600 u64 64) u128 128),Z1853,Z1853⟩,⟨Z2779,Z7754,Z2779,Z2779⟩,Z3825⟩,⟨⟨Z1167,Z5594,Z1167,Z1167⟩,⟨(R (R Z2052 u39 39) u48 48),Z6811,(R (R Z2052 u39 39) u48 48),(R (R Z2052 u39 39) u48 48)⟩,(R u42 Z2962 42),(R Z4327 u96 96)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4730,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u12 Z1433 12),Z5788,(R u12 Z1433 12),(R u12 Z1433 12)⟩,⟨(R (R u112 (R Z2482 u111 111) 112) u128 128),Z7120,(R (R u112 (R Z2482 u111 111) 112) u128 128),(R (R u112 (R Z2482 u111 111) 112) u128 128)⟩,Z3201⟩,⟨⟨Z357,(R Z5318 u84 84),Z357,Z357⟩,⟨(R u42 Z1723 42),Z6244,(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨Z2646,(R (R Z7551 u64 64) u128 128),Z2646,Z2646⟩,Z3632⟩,⟨⟨Z962,(R Z5462 u96 96),Z962,Z962⟩,⟨Z1871,Z6692,Z1871,Z1871⟩,⟨(R u103 Z2819 103),(R (R Z7802 u64 64) u128 128),(R u103 Z2819 103),(R u103 Z2819 103)⟩,Z3875⟩,⟨⟨(R (R Z1251 u72 72) u96 96),Z5619,(R (R Z1251 u72 72) u96 96),(R (R Z1251 u72 72) u96 96)⟩,⟨(R u109 Z2121 109),Z6841,(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R Z2998 u106 106),Z4446⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4810 u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u93 Z1490 93),Z5871,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2518 113),(R (R (R Z7247 u10 10) u64 64) u128 128),(R u113 Z2518 113),(R u113 Z2518 113)⟩,(R (R Z3261 u111 111) u128 128)⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u106 106),(R (R Z5352 u84 84) u96 96),(R (R (R Z511 u76 76) u78 78) u106 106),(R (R (R Z511 u76 76) u78 78) u106 106)⟩,⟨(R u103 Z1809 103),Z6432,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R Z2680 u84 84),(R (R (R Z7642 u24 24) u64 64) u128 128),(R Z2680 u84 84),(R Z2680 u84 84)⟩,Z3690⟩,⟨⟨Z1009,Z5504,Z1009,Z1009⟩,⟨Z1956,(R Z6736 u24 24),Z1956,Z1956⟩,Z2846,(R (R Z4006 u72 72) u96 96)⟩,⟨⟨Z1341,(R Z5661 u96 96),Z1341,Z1341⟩,⟨Z2211,Z6863,Z2211,Z2211⟩,Z3034,(R Z4516 u96 96)⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R Z4845 u72 72),(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z6020,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u113 Z2552 113),(R (R (R Z7291 u10 10) u64 64) u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3433⟩,⟨⟨(R (R u12 (R Z587 u10 10) 12) u16 16),(R Z5376 u84 84),(R (R u12 (R Z587 u10 10) 12) u16 16),(R (R u12 (R Z587 u10 10) 12) u16 16)⟩,⟨Z1832,Z6512,Z1832,Z1832⟩,⟨Z2755,(R (R Z7726 u64 64) u128 128),Z2755,Z2755⟩,Z3741⟩,⟨⟨Z1125,Z5549,Z1125,Z1125⟩,⟨(R u103 Z2010 103),Z6770,(R u103 Z2010 103),(R u103 Z2010 103)⟩,(R Z2888 u128 128),(R Z4253 u84 84)⟩,⟨⟨Z1370,(R Z5708 u96 96),Z1370,Z1370⟩,⟨Z2242,(R Z6906 u10 10),Z2242,Z2242⟩,Z3056,(R Z4552 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4567,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1391,(R Z5716 u96 96),Z1391,Z1391⟩,⟨(R u12 Z2252 12),(R Z6911 u10 10),(R u12 Z2252 12),(R u12 Z2252 12)⟩,Z3072⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),(R (R Z4853 u72 72) u96 96),(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨(R u29 Z1554 29),Z6052,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2557 113),(R (R Z7331 u64 64) u128 128),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3452⟩,⟨⟨(R (R (R u14 (R (R Z693 u10 10) u13 13) 14) u16 16) u46 46),(R Z5386 u84 84),(R (R (R u14 (R (R Z693 u10 10) u13 13) 14) u16 16) u46 46),(R (R (R u14 (R (R Z693 u10 10) u13 13) 14) u16 16) u46 46)⟩,⟨Z1837,Z6536,Z1837,Z1837⟩,⟨Z2768,Z7735,Z2768,Z2768⟩,Z3774⟩,⟨⟨Z1134,Z5573,Z1134,Z1134⟩,⟨(R (R u103 Z2024 103) u111 111),(R (R Z6778 u64 64) u128 128),(R (R u103 Z2024 103) u111 111),(R (R u103 Z2024 103) u111 111)⟩,(R u113 Z2921 113),(R Z4274 u84 84)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4683,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u12 Z1419 12),Z5755,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u109 Z2322 109),Z7014,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R Z3103 u128 128)⟩,⟨⟨(R (R Z297 u72 72) u78 78),(R Z4891 u72 72),(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R Z6184 u10 10),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2604 113),Z7490,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3569⟩,⟨⟨Z908,Z5433,Z908,Z908⟩,⟨Z1858,Z6636,Z1858,Z1858⟩,⟨Z2784,(R (R Z7767 u64 64) u128 128),Z2784,Z2784⟩,Z3832⟩,⟨⟨Z1180,(R Z5602 u96 96),Z1180,Z1180⟩,⟨(R u112 (R u103 Z2058 103) 112),(R Z6821 u24 24),(R u112 (R u103 Z2058 103) 112),(R u112 (R u103 Z2058 103) 112)⟩,Z2976,Z4358⟩⟩,⟨⟨⟨Z88,(R (R (R Z4788 u72 72) u84 84) u96 96),Z88,Z88⟩,⟨(R u29 Z1468 29),Z5811,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u113 Z2507 113),(R Z7208 u10 10),(R u113 Z2507 113),(R u113 Z2507 113)⟩,(R Z3208 u128 128)⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R Z5337 u84 84),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1761,Z6276,Z1761,Z1761⟩,⟨Z2653,(R (R (R Z7577 u24 24) u64 64) u128 128),Z2653,Z2653⟩,Z3644⟩,⟨⟨(R Z986 u84 84),Z5470,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1924,(R (R Z6712 u64 64) u128 128),Z1924,Z1924⟩,⟨(R u103 Z2827 103),(R (R Z7817 u64 64) u128 128),(R u103 Z2827 103),(R u103 Z2827 103)⟩,Z3880⟩,⟨⟨(R u93 Z1281 93),Z5642,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u42 Z2150 42),(R (R Z6847 u64 64) u128 128),(R u42 Z2150 42),(R u42 Z2150 42)⟩,Z3006,(R Z4470 u96 96)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4820 u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5968,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u49 Z2524 49),(R (R (R Z7256 u10 10) u64 64) u128 128),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3337⟩,⟨⟨(R u79 Z551 79),(R Z5360 u84 84),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1821,(R Z6460 u24 24),Z1821,Z1821⟩,⟨Z2731,Z7689,Z2731,Z2731⟩,Z3712⟩,⟨⟨(R u93 Z1077 93),Z5517,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1967,(R Z6751 u10 10),Z1967,Z1967⟩,Z2867,(R Z4012 u72 72)⟩,⟨⟨Z1350,Z5670,Z1350,Z1350⟩,⟨Z2223,(R (R Z6873 u64 64) u128 128),Z2223,Z2223⟩,Z3043,(R Z4530 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4579,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1406,(R Z5723 u96 96),Z1406,Z1406⟩,⟨(R u112 Z2273 112),(R Z6920 u24 24),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3080⟩,⟨⟨(R u65 Z232 65),(R (R Z4858 u72 72) u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u29 Z1566 29),Z6072,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2576 49),Z7356,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3458⟩,⟨⟨(R u80 (R u79 Z755 79) 80),(R Z5404 u84 84),(R u80 (R u79 Z755 79) 80),(R u80 (R u79 Z755 79) 80)⟩,⟨Z1845,Z6556,Z1845,Z1845⟩,⟨Z2772,Z7743,Z2772,Z2772⟩,Z3799⟩,⟨⟨Z1139,Z5581,Z1139,Z1139⟩,⟨(R (R u103 Z2029 103) u111 111),Z6799,(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,Z2946,(R Z4280 u84 84)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4690,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1424,Z5777,Z1424,Z1424⟩,⟨(R u112 (R u109 Z2357 109) 112),(R (R Z7030 u64 64) u128 128),(R u112 (R u109 Z2357 109) 112),(R u112 (R u109 Z2357 109) 112)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R u79 Z340 79),(R Z4899 u72 72),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6200 u10 10),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2614 113),(R Z7506 u24 24),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3614⟩,⟨⟨(R Z931 u84 84),Z5444,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1863,(R (R Z6652 u64 64) u128 128),Z1863,Z1863⟩,⟨Z2791,Z7776,Z2791,Z2791⟩,Z3859⟩,⟨⟨Z1196,(R Z5607 u96 96),Z1196,Z1196⟩,⟨(R u112 (R u103 Z2064 103) 112),Z6831,(R u112 (R u103 Z2064 103) 112),(R u112 (R u103 Z2064 103) 112)⟩,Z2987,Z4384⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4798 u72 72) u84 84),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u29 Z1474 29),Z5816,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u113 Z2511 113),(R (R Z7230 u10 10) u24 24),(R u113 Z2511 113),(R u113 Z2511 113)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u65 Z447 65),(R (R Z5341 u84 84) u96 96),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1786 u39 39),(R (R Z6400 u64 64) u128 128),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨Z2665,Z7606,Z2665,Z2665⟩,Z3654⟩,⟨⟨Z993,Z5477,Z993,Z993⟩,⟨Z1937,(R Z6719 u24 24),Z1937,Z1937⟩,⟨Z2831,(R (R Z7829 u64 64) u128 128),Z2831,Z2831⟩,Z3884⟩,⟨⟨(R u93 Z1293 93),Z5650,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R u42 (R Z2161 u10 10) 42) u46 46),Z6853,(R (R u42 (R Z2161 u10 10) 42) u46 46),(R (R u42 (R Z2161 u10 10) 42) u46 46)⟩,Z3023,Z4490⟩⟩,⟨⟨⟨Z141,(R Z4828 u72 72),Z141,Z141⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5992,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u49 Z2529 49),(R Z7266 u10 10),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3357⟩,⟨⟨Z558,(R (R Z5364 u84 84) u96 96),Z558,Z558⟩,⟨Z1825,(R Z6476 u24 24),Z1825,Z1825⟩,⟨Z2742,Z7703,Z2742,Z2742⟩,Z3719⟩,⟨⟨Z1095,(R Z5533 u96 96),Z1095,Z1095⟩,⟨Z1972,(R Z6755 u10 10),Z1972,Z1972⟩,Z2873,(R Z4034 u72 72)⟩,⟨⟨Z1356,Z5679,Z1356,Z1356⟩,⟨Z2231,(R (R Z6883 u64 64) u128 128),Z2231,Z2231⟩,Z3047,(R Z4539 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4599,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1410,(R Z5741 u96 96),Z1410,Z1410⟩,⟨(R (R Z2292 u76 76) u106 106),(R Z6959 u24 24),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,Z3087⟩,⟨⟨(R u14 Z262 14),(R Z4865 u72 72),(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R u93 Z1592 93),Z6092,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2586 49),(R (R Z7376 u64 64) u128 128),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3495⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5415 u84 84),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1849,Z6580,Z1849,Z1849⟩,⟨Z2776,Z7748,Z2776,Z2776⟩,Z3818⟩,⟨⟨Z1145,(R Z5587 u96 96),Z1145,Z1145⟩,⟨Z2046,Z6807,Z2046,Z2046⟩,Z2953,Z4318⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4722,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u12 Z1429 12),Z5785,(R u12 Z1429 12),(R u12 Z1429 12)⟩,⟨(R u112 (R u80 Z2474 80) 112),Z7101,(R u112 (R u80 Z2474 80) 112),(R u112 (R u80 Z2474 80) 112)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u103 (R u79 Z344 79) 103),(R Z4903 u72 72),(R u103 (R u79 Z344 79) 103),(R u103 (R u79 Z344 79) 103)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6224 u10 10),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2628,Z7536,Z2628,Z2628⟩,Z3618⟩,⟨⟨Z945,(R Z5458 u96 96),Z945,Z945⟩,⟨Z1867,Z6676,Z1867,Z1867⟩,⟨Z2815,(R (R Z7795 u64 64) u128 128),Z2815,Z2815⟩,Z3868⟩,⟨⟨Z1200,Z5614,Z1200,Z1200⟩,⟨Z2083,(R (R Z6838 u64 64) u128 128),Z2083,Z2083⟩,(R Z2995 u106 106),(R Z4426 u96 96)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4803 u72 72),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 Z1486 93),Z5862,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2515 113),(R Z7239 u10 10),(R u113 Z2515 113),(R u113 Z2515 113)⟩,(R (R Z3258 u111 111) u128 128)⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u106 106),(R Z5348 u84 84),(R (R (R Z508 u76 76) u78 78) u106 106),(R (R (R Z508 u76 76) u78 78) u106 106)⟩,⟨(R u103 Z1796 103),Z6416,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R Z2677 u84 84),(R (R Z7626 u64 64) u128 128),(R Z2677 u84 84),(R Z2677 u84 84)⟩,Z3675⟩,⟨⟨Z1003,Z5495,Z1003,Z1003⟩,⟨(R Z1946 u46 46),(R (R Z6730 u64 64) u128 128),(R Z1946 u46 46),(R Z1946 u46 46)⟩,Z2840,(R Z3990 u72 72)⟩,⟨⟨(R Z1330 u10 10),(R Z5657 u96 96),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2198,Z6860,Z2198,Z2198⟩,Z3030,Z4506⟩⟩,⟨⟨⟨(R u12 Z159 12),(R Z4839 u72 72),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R u29 Z1507 29),Z6008,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2549 113),(R (R (R Z7277 u10 10) u64 64) u128 128),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3395⟩,⟨⟨(R u12 Z575 12),(R (R Z5371 u84 84) u96 96),(R u12 Z575 12),(R u12 Z575 12)⟩,⟨Z1829,(R (R (R Z6492 u24 24) u64 64) u128 128),Z1829,Z1829⟩,⟨Z2749,(R (R Z7711 u64 64) u128 128),Z2749,Z2749⟩,Z3735⟩,⟨⟨(R Z1121 u24 24),Z5545,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1976,Z6766,Z1976,Z1976⟩,Z2882,(R Z4044 u72 72)⟩,⟨⟨Z1360,Z5703,Z1360,Z1360⟩,⟨(R Z2238 u111 111),(R Z6903 u10 10),(R Z2238 u111 111),(R Z2238 u111 111)⟩,Z3051,(R Z4546 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4616,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1414,(R Z5749 u96 96),Z1414,Z1414⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u46 46),(R (R Z6991 u64 64) u128 128),(R (R u45 (R Z2312 u13 13) 45) u46 46),(R (R u45 (R Z2312 u13 13) 45) u46 46)⟩,Z3094⟩,⟨⟨Z292,(R Z4873 u72 72),Z292,Z292⟩,⟨(R (R Z1627 u16 16) u24 24),Z6160,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u49 Z2590 49),(R (R Z7394 u64 64) u128 128),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3506⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5421,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1854,Z6608,Z1854,Z1854⟩,⟨Z2780,Z7757,Z2780,Z2780⟩,Z3826⟩,⟨⟨(R Z1172 u24 24),Z5595,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R Z2053 u39 39),Z6812,(R Z2053 u39 39),(R Z2053 u39 39)⟩,(R u42 Z2965 42),Z4330⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4732,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1443,Z5803,Z1443,Z1443⟩,⟨(R u49 Z2490 49),(R (R Z7127 u64 64) u128 128),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3202⟩,⟨⟨Z360,(R Z5323 u84 84),Z360,Z360⟩,⟨Z1735,(R Z6248 u24 24),Z1735,Z1735⟩,⟨Z2649,(R (R Z7560 u64 64) u128 128),Z2649,Z2649⟩,Z3633⟩,⟨⟨Z980,(R Z5463 u96 96),Z980,Z980⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6696,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2820,Z7803,Z2820,Z2820⟩,Z3876⟩,⟨⟨(R (R (R Z1252 u72 72) u84 84) u96 96),Z5621,(R (R (R Z1252 u72 72) u84 84) u96 96),(R (R (R Z1252 u72 72) u84 84) u96 96)⟩,⟨(R u109 Z2122 109),Z6842,(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z2999,Z4458⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4811 u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u93 Z1492 93),Z5872,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2519 113),(R Z7248 u10 10),(R u113 Z2519 113),(R u113 Z2519 113)⟩,(R Z3263 u111 111)⟩,⟨⟨Z512,(R Z5353 u84 84),Z512,Z512⟩,⟨Z1815,Z6440,Z1815,Z1815⟩,⟨(R u49 Z2682 49),(R (R (R Z7651 u24 24) u64 64) u128 128),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3691⟩,⟨⟨Z1042,Z5505,Z1042,Z1042⟩,⟨Z1957,Z6737,Z1957,Z1957⟩,Z2852,(R (R Z4007 u72 72) u96 96)⟩,⟨⟨Z1344,Z5663,Z1344,Z1344⟩,⟨Z2212,(R (R Z6868 u64 64) u128 128),Z2212,Z2212⟩,Z3035,(R Z4518 u96 96)⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),(R Z4847 u72 72),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R u93 Z1531 93),Z6024,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2553 113),Z7318,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3434⟩,⟨⟨(R (R u12 (R Z588 u10 10) 12) u16 16),(R Z5378 u84 84),(R (R u12 (R Z588 u10 10) 12) u16 16),(R (R u12 (R Z588 u10 10) 12) u16 16)⟩,⟨Z1833,Z6516,Z1833,Z1833⟩,⟨Z2757,(R (R Z7729 u64 64) u128 128),Z2757,Z2757⟩,Z3756⟩,⟨⟨Z1128,Z5550,Z1128,Z1128⟩,⟨(R u103 Z2013 103),Z6771,(R u103 Z2013 103),(R u103 Z2013 103)⟩,(R Z2890 u128 128),(R Z4254 u84 84)⟩,⟨⟨Z1380,(R Z5711 u96 96),Z1380,Z1380⟩,⟨(R u42 Z2244 42),(R Z6907 u10 10),(R u42 Z2244 42),(R u42 Z2244 42)⟩,Z3060,Z4555⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4568,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1394,(R Z5719 u96 96),Z1394,Z1394⟩,⟨(R u42 (R u12 Z2257 12) 42),(R Z6914 u10 10),(R u42 (R u12 Z2257 12) 42),(R u42 (R u12 Z2257 12) 42)⟩,(R Z3075 u64 64)⟩,⟨⟨(R u1 Z195 1),(R (R Z4855 u72 72) u96 96),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u29 Z1555 29),(R Z6056 u24 24),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2558 113),(R (R (R Z7342 u24 24) u64 64) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3454⟩,⟨⟨(R (R (R u14 (R (R Z694 u10 10) u13 13) 14) u16 16) u46 46),(R Z5387 u84 84),(R (R (R u14 (R (R Z694 u10 10) u13 13) 14) u16 16) u46 46),(R (R (R u14 (R (R Z694 u10 10) u13 13) 14) u16 16) u46 46)⟩,⟨Z1838,Z6544,Z1838,Z1838⟩,⟨Z2769,(R (R Z7740 u64 64) u128 128),Z2769,Z2769⟩,Z3793⟩,⟨⟨Z1135,Z5574,Z1135,Z1135⟩,⟨(R (R u103 Z2025 103) u111 111),Z6793,(R (R u103 Z2025 103) u111 111),(R (R u103 Z2025 103) u111 111)⟩,(R u113 Z2927 113),(R Z4275 u84 84)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4684,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1420,Z5757,Z1420,Z1420⟩,⟨(R u109 Z2323 109),(R (R Z7015 u64 64) u128 128),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R Z3104 u128 128)⟩,⟨⟨(R Z298 u78 78),(R Z4892 u72 72),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R Z6188 u10 10) u24 24),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2605 113),Z7494,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3570⟩,⟨⟨Z926,Z5437,Z926,Z926⟩,⟨Z1859,Z6640,Z1859,Z1859⟩,⟨Z2785,Z7769,Z2785,Z2785⟩,Z3843⟩,⟨⟨Z1181,(R Z5604 u96 96),Z1181,Z1181⟩,⟨(R u103 Z2059 103),(R Z6823 u24 24),(R u103 Z2059 103),(R u103 Z2059 103)⟩,Z2979,Z4362⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4790 u72 72) u84 84),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u29 Z1470 29),Z5812,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u113 Z2508 113),(R Z7210 u10 10),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3209⟩,⟨⟨(R u65 Z434 65),(R Z5338 u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1762 u106 106),Z6284,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2654,(R (R Z7587 u64 64) u128 128),Z2654,Z2654⟩,Z3647⟩,⟨⟨Z988,Z5471,Z988,Z988⟩,⟨Z1925,(R Z6714 u10 10),Z1925,Z1925⟩,⟨Z2828,Z7818,Z2828,Z2828⟩,Z3881⟩,⟨⟨(R u93 Z1286 93),Z5647,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R u42 Z2157 42) u46 46),Z6848,(R (R u42 Z2157 42) u46 46),(R (R u42 Z2157 42) u46 46)⟩,Z3009,(R Z4471 u96 96)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4825 u72 72),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1500,Z5980,Z1500,Z1500⟩,⟨(R u49 Z2525 49),(R Z7257 u10 10),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3339⟩,⟨⟨(R u79 Z555 79),(R Z5361 u84 84),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1822,(R Z6464 u24 24),Z1822,Z1822⟩,⟨Z2734,Z7691,Z2734,Z2734⟩,Z3715⟩,⟨⟨(R u93 Z1082 93),Z5522,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1968,(R (R Z6752 u10 10) u24 24),Z1968,Z1968⟩,Z2869,(R Z4014 u72 72)⟩,⟨⟨Z1353,Z5671,Z1353,Z1353⟩,⟨Z2224,(R (R Z6877 u64 64) u128 128),Z2224,Z2224⟩,Z3044,(R Z4531 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4580,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1407,(R Z5724 u96 96),Z1407,Z1407⟩,⟨(R u112 Z2274 112),(R (R Z6931 u64 64) u128 128),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3081⟩,⟨⟨(R Z244 u77 77),(R Z4859 u72 72),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R u29 Z1568 29),Z6076,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2577 49),(R (R Z7361 u64 64) u128 128),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3488⟩,⟨⟨(R u80 (R u79 Z758 79) 80),(R Z5405 u84 84),(R u80 (R u79 Z758 79) 80),(R u80 (R u79 Z758 79) 80)⟩,⟨Z1846,Z6560,Z1846,Z1846⟩,⟨Z2773,Z7745,Z2773,Z2773⟩,Z3800⟩,⟨⟨Z1140,Z5583,Z1140,Z1140⟩,⟨Z2030,Z6803,Z2030,Z2030⟩,Z2947,(R Z4303 u84 84)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4691,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u12 Z1425 12),Z5778,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u112 (R u109 Z2358 109) 112),(R (R Z7067 u64 64) u128 128),(R u112 (R u109 Z2358 109) 112),(R u112 (R u109 Z2358 109) 112)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u103 (R u79 Z341 79) 103),(R Z4900 u72 72),(R u103 (R u79 Z341 79) 103),(R u103 (R u79 Z341 79) 103)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6212 u10 10),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2615 113),(R (R (R Z7511 u24 24) u64 64) u128 128),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3615⟩,⟨⟨(R Z932 u84 84),Z5450,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1864,Z6656,Z1864,Z1864⟩,⟨Z2792,(R (R Z7781 u64 64) u128 128),Z2792,Z2792⟩,Z3860⟩,⟨⟨Z1197,Z5608,Z1197,Z1197⟩,⟨(R u112 Z2067 112),Z6832,(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z2990,Z4386⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4800 u72 72),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u29 Z1477 29),Z5859,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2512 113),(R (R Z7232 u10 10) u24 24),(R u113 Z2512 113),(R u113 Z2512 113)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u65 Z452 65),(R Z5342 u84 84),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1788 u39 39),(R Z6404 u24 24),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2668,Z7612,Z2668,Z2668⟩,Z3656⟩,⟨⟨Z997,Z5478,Z997,Z997⟩,⟨Z1940,Z6720,Z1940,Z1940⟩,⟨(R u103 Z2832 103),(R (R Z7831 u64 64) u128 128),(R u103 Z2832 103),(R u103 Z2832 103)⟩,Z3885⟩,⟨⟨(R u93 Z1299 93),Z5652,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R (R u42 (R Z2162 u10 10) 42) u46 46),(R (R Z6855 u64 64) u128 128),(R (R u42 (R Z2162 u10 10) 42) u46 46),(R (R u42 (R Z2162 u10 10) 42) u46 46)⟩,Z3026,Z4498⟩⟩,⟨⟨⟨(R u12 Z146 12),(R Z4832 u72 72),(R u12 Z146 12),(R u12 Z146 12)⟩,⟨(R u29 Z1504 29),Z5996,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2530 49),(R Z7267 u10 10),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3359⟩,⟨⟨(R Z562 u76 76),(R (R Z5367 u84 84) u96 96),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1826,(R Z6480 u24 24),Z1826,Z1826⟩,⟨Z2743,(R (R Z7704 u64 64) u128 128),Z2743,Z2743⟩,Z3722⟩,⟨⟨Z1114,(R Z5536 u96 96),Z1114,Z1114⟩,⟨Z1973,(R Z6756 u10 10),Z1973,Z1973⟩,Z2876,(R Z4038 u72 72)⟩,⟨⟨Z1357,Z5695,Z1357,Z1357⟩,⟨Z2235,(R Z6889 u24 24),Z2235,Z2235⟩,Z3048,(R Z4542 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4606,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1411,(R Z5742 u96 96),Z1411,Z1411⟩,⟨(R u45 Z2302 45),(R Z6974 u24 24),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3088⟩,⟨⟨Z263,(R Z4866 u72 72),Z263,Z263⟩,⟨(R u93 (R u79 Z1593 79) 93),(R (R Z6100 u64 64) u128 128),(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u49 Z2587 49),(R (R Z7382 u64 64) u128 128),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3498⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5416 u84 84),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1851,Z6592,Z1851,Z1851⟩,⟨Z2777,Z7749,Z2777,Z2777⟩,Z3820⟩,⟨⟨Z1146,Z5588,Z1146,Z1146⟩,⟨Z2049,Z6809,Z2049,Z2049⟩,(R u42 Z2958 42),Z4322⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4726,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u12 Z1430 12),Z5786,(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u112 (R u80 Z2476 80) 112),(R Z7110 u24 24),(R u112 (R u80 Z2476 80) 112),(R u112 (R u80 Z2476 80) 112)⟩,(R (R Z3181 u46 46) u64 64)⟩,⟨⟨(R u103 (R u79 Z346 79) 103),(R (R Z5316 u84 84) u96 96),(R u103 (R u79 Z346 79) 103),(R u103 (R u79 Z346 79) 103)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6228 u10 10),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2639,(R (R Z7545 u64 64) u128 128),Z2639,Z2639⟩,Z3619⟩,⟨⟨Z959,(R Z5460 u96 96),Z959,Z959⟩,⟨Z1869,Z6680,Z1869,Z1869⟩,⟨(R u103 Z2816 103),(R (R Z7796 u64 64) u128 128),(R u103 Z2816 103),(R u103 Z2816 103)⟩,Z3873⟩,⟨⟨Z1231,Z5615,Z1231,Z1231⟩,⟨(R u45 (R u42 Z2084 42) 45),Z6839,(R u45 (R u42 Z2084 42) 45),(R u45 (R u42 Z2084 42) 45)⟩,(R Z2996 u106 106),Z4430⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4807 u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1488 93),Z5869,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2516 113),(R Z7240 u10 10),(R u113 Z2516 113),(R u113 Z2516 113)⟩,(R Z3259 u128 128)⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z5349 u84 84),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u103 Z1797 103),Z6424,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R Z2678 u84 84),(R (R Z7631 u64 64) u128 128),(R Z2678 u84 84),(R Z2678 u84 84)⟩,Z3677⟩,⟨⟨Z1004,Z5498,Z1004,Z1004⟩,⟨(R Z1948 u46 46),Z6734,(R Z1948 u46 46),(R Z1948 u46 46)⟩,Z2841,(R Z3998 u72 72)⟩,⟨⟨(R Z1333 u10 10),(R Z5659 u96 96),(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨Z2199,Z6861,Z2199,Z2199⟩,Z3031,Z4510⟩⟩,⟨⟨⟨(R u12 Z161 12),(R Z4840 u72 72),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z6012,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u113 Z2550 113),(R Z7278 u10 10),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3399⟩,⟨⟨(R u12 Z585 12),(R (R Z5372 u84 84) u96 96),(R u12 Z585 12),(R u12 Z585 12)⟩,⟨Z1830,Z6496,Z1830,Z1830⟩,⟨Z2750,(R (R Z7717 u64 64) u128 128),Z2750,Z2750⟩,Z3737⟩,⟨⟨Z1122,Z5547,Z1122,Z1122⟩,⟨(R u103 Z2004 103),Z6768,(R u103 Z2004 103),(R u103 Z2004 103)⟩,Z2885,(R Z4046 u72 72)⟩,⟨⟨Z1368,Z5704,Z1368,Z1368⟩,⟨(R Z2240 u111 111),(R Z6904 u10 10),(R Z2240 u111 111),(R Z2240 u111 111)⟩,Z3052,(R Z4547 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4618,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u12 Z1416 12),(R Z5750 u96 96),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u109 Z2314 109),(R (R Z7000 u64 64) u128 128),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3098⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R Z4874 u72 72),(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨(R (R Z1628 u24 24) u64 64),Z6164,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u49 Z2591 49),(R (R Z7396 u64 64) u128 128),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3531⟩,⟨⟨Z894,Z5422,Z894,Z894⟩,⟨Z1855,Z6612,Z1855,Z1855⟩,⟨Z2781,(R (R Z7758 u64 64) u128 128),Z2781,Z2781⟩,Z3827⟩,⟨⟨Z1175,Z5596,Z1175,Z1175⟩,⟨(R (R Z2055 u39 39) u48 48),Z6815,(R (R Z2055 u39 39) u48 48),(R (R Z2055 u39 39) u48 48)⟩,(R u42 Z2966 42),Z4332⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4784 u72 72) u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R (R Z1460 u76 76) u84 84) u96 96),Z5804,(R (R (R Z1460 u76 76) u84 84) u96 96),(R (R (R Z1460 u76 76) u84 84) u96 96)⟩,⟨(R u49 Z2499 49),(R (R Z7151 u64 64) u128 128),(R u49 Z2499 49),(R u49 Z2499 49)⟩,(R Z3205 u128 128)⟩,⟨⟨Z366,(R Z5326 u84 84),Z366,Z366⟩,⟨Z1750,Z6252,Z1750,Z1750⟩,⟨Z2650,(R (R Z7565 u64 64) u128 128),Z2650,Z2650⟩,Z3635⟩,⟨⟨(R Z983 u84 84),Z5464,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u109 Z1905 109),(R (R Z6700 u64 64) u128 128),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u103 Z2821 103),Z7806,(R u103 Z2821 103),(R u103 Z2821 103)⟩,Z3877⟩,⟨⟨(R (R (R Z1253 u72 72) u84 84) u96 96),Z5624,(R (R (R Z1253 u72 72) u84 84) u96 96),(R (R (R Z1253 u72 72) u84 84) u96 96)⟩,⟨(R u109 Z2128 109),Z6843,(R u109 Z2128 109),(R u109 Z2128 109)⟩,Z3002,Z4459⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4812 u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u93 Z1493 93),Z5956,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2521 113),(R Z7249 u10 10),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3318⟩,⟨⟨(R u12 Z522 12),(R Z5354 u84 84),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1818,(R (R Z6448 u64 64) u128 128),Z1818,Z1818⟩,⟨(R u113 Z2708 113),(R (R (R Z7666 u24 24) u64 64) u128 128),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3707⟩,⟨⟨(R u29 Z1044 29),Z5507,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1962,Z6742,Z1962,Z1962⟩,(R (R Z2864 u24 24) u64 64),(R (R Z4008 u72 72) u96 96)⟩,⟨⟨Z1347,Z5666,Z1347,Z1347⟩,⟨Z2217,Z6869,Z2217,Z2217⟩,Z3037,(R Z4519 u96 96)⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),(R Z4848 u72 72),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨(R u93 Z1533 93),(R (R Z6028 u64 64) u128 128),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2554 113),(R (R Z7319 u64 64) u128 128),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3437⟩,⟨⟨(R (R u12 Z590 12) u16 16),(R Z5379 u84 84),(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨Z1834,Z6520,Z1834,Z1834⟩,⟨Z2762,(R (R Z7731 u64 64) u128 128),Z2762,Z2762⟩,Z3763⟩,⟨⟨Z1131,Z5553,Z1131,Z1131⟩,⟨(R u103 Z2015 103),Z6772,(R u103 Z2015 103),(R u103 Z2015 103)⟩,(R Z2891 u128 128),(R Z4266 u84 84)⟩,⟨⟨Z1383,(R Z5713 u96 96),Z1383,Z1383⟩,⟨(R u42 Z2245 42),(R Z6908 u10 10),(R u42 Z2245 42),(R u42 Z2245 42)⟩,Z3061,Z4556⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21992 ok21992)
