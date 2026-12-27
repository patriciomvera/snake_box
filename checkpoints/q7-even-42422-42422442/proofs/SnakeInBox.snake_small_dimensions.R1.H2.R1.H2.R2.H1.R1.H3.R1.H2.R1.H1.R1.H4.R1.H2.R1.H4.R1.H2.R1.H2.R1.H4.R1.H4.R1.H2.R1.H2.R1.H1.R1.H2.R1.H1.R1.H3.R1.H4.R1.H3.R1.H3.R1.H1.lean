import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1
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
private def s37791 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195173) (lf 134149948997646) (lf 57349)) (node (lf 7046897705) (lf 1080963977066709046) (lf 7046897705) (lf 7046897705)) (node (lf 57730333745223) (lf 7822203208151649861676) (lf 57730333745223) (lf 57730333745223)) (node (lf 7852564517) (lf 9298167937122211463254) (lf 7852564517) (lf 7852564517))) (node (node (lf 110511187370119) (lf 3359063) (lf 135250937036836) (lf 110511187370119)) (node (lf 925761) (lf 138551552344142) (lf 925761) (lf 925761)) (node (lf 61028331806791) (lf 8264952088618760306734) (lf 61028331806791) (lf 61028331806791)) (node (lf 68726792429613) (lf 16845553686) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 83418980840614172431630340) (lf 783709901133471768) (lf 8560118002699601379364) (lf 83418980840614172431630340)) (node (lf 9076626847213796245654) (lf 810731501045317656) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 134705007206597) (lf 8855337974269622157364) (lf 134705007206597) (lf 134705007206597)) (node (lf 1085498367919587536) (lf 1130531063107223622) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 12684796045) (lf 918841537910636588) (lf 9003056057440805912656) (lf 12684796045)) (node (lf 105565935550638) (lf 954858784151683112) (lf 105565935550638) (lf 105565935550638)) (node (lf 2056395) (lf 7896125303430559924288) (lf 2056395) (lf 2056395)) (node (lf 2056427) (lf 6789149491433807593480) (lf 2056427) (lf 2056427)))) (node (node (node (lf 7158066364012550996100) (lf 3424567) (lf 1044913185855569934) (lf 7158066364012550996100)) (node (lf 7315234853) (lf 1008911880586788928) (lf 7315234853) (lf 7315234853)) (node (lf 128106595147973) (lf 7379517379178834346028) (lf 128106595147973) (lf 128106595147973)) (node (lf 7047274567) (lf 1130533257969762312) (lf 7047274567) (lf 7047274567))) (node (node (lf 909820592747806859) (lf 3473761) (lf 135252279214136) (lf 909820592747806859)) (node (lf 64324987297813) (lf 1080987066810892384) (lf 64324987297813) (lf 64324987297813)) (node (lf 5436465225) (lf 8855301942174068244526) (lf 5436465225) (lf 5436465225)) (node (lf 139104127590605) (lf 16846258284) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1237015) (lf 963877532842246168) (lf 8707755016679445807160) (lf 1237015)) (node (lf 3825639465) (lf 864774696573861912) (lf 3825639465) (lf 3825639465)) (node (lf 65426780905495) (lf 8855401024664405458996) (lf 65426780905495) (lf 65426780905495)) (node (lf 8389566565) (lf 138005084799064) (lf 8389566565) (lf 8389566565))) (node (node (lf 1351843) (lf 819750800632234030) (lf 1351843) (lf 1351843)) (node (lf 1630403) (lf 900819985864507432) (lf 1630403) (lf 1630403)) (node (lf 16980353229) (lf 8855446067257749012544) (lf 16980353229) (lf 16980353229)) (node (lf 25636552814) (lf 891787498916200456) (lf 25636552814) (lf 25636552814)))) (node (node (node (lf 11074117765) (lf 3227973) (lf 135249863294996) (lf 11074117765)) (node (lf 3154468879) (lf 963880277192015939) (lf 3154468879) (lf 3154468879)) (node (lf 5302214667) (lf 7527172396562072010796) (lf 5302214667) (lf 5302214667)) (node (lf 16577781927) (lf 1130533258238197772) (lf 16577781927) (lf 16577781927))) (node (node (lf 5301985295) (lf 3211631) (lf 17181491270) (lf 5301985295)) (node (lf 134702322458773) (lf 954846689523728408) (lf 134702322458773) (lf 134702322458773)) (node (lf 132506252353737) (lf 963865983540903982) (lf 132506252353737) (lf 132506252353737)) (node (lf 110620845065368920025317422) (lf 1130504672680280102) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 118209782145171) (lf 107214597963816) (lf 1153055657374416952) (lf 118209782145171)) (node (lf 172627352502314) (lf 9298077831044803428376) (lf 172627352502314) (lf 172627352502314)) (node (lf 5973401685) (lf 8265042165009354391606) (lf 5973401685) (lf 5973401685)) (node (lf 2023543) (lf 5239505895649074839560) (lf 2023543) (lf 2023543))) (node (node (lf 1368103) (lf 1135002771931029550) (lf 1368103) (lf 1368103)) (node (lf 117111478853765) (lf 109956397858856) (lf 117111478853765) (lf 117111478853765)) (node (lf 140752589668572) (lf 9298122893429356281928) (lf 140752589668572) (lf 140752589668572)) (node (lf 3219847) (lf 7674485122781442850828) (lf 3219847) (lf 3219847)))) (node (node (node (lf 10134560903) (lf 3490125) (lf 7674674279463350894614) (lf 10134560903)) (node (lf 8781505959233624260750) (lf 1008918479804039244) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100344827885064449117683724) (lf 1135001672419491884) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7449960523) (lf 1130534357884059662) (lf 7449960523) (lf 7449960523))) (node (node (lf 663565) (lf 3416479) (lf 135255500439656) (lf 663565)) (node (lf 11437512781245968695318) (lf 9297933715856727310360) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 16309182611) (lf 7527091336166825705524) (lf 16309182611) (lf 16309182611)) (node (lf 62129722695761) (lf 1130533261190987832) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 48929945329673) (lf 131948912074792) (lf 1153035867104346182) (lf 48929945329673)) (node (lf 4094074925) (lf 810742494416699432) (lf 4094074925) (lf 4094074925)) (node (lf 6510288921) (lf 9298113876334496874550) (lf 6510288921) (lf 6510288921)) (node (lf 7986913369) (lf 91268592222216) (lf 7986913369) (lf 7986913369))) (node (node (lf 31338833174565) (lf 1008905279020490804) (lf 31338833174565) (lf 31338833174565)) (node (lf 118210990497927) (lf 138546787237928) (lf 118210990497927) (lf 118210990497927)) (node (lf 1892515) (lf 9298167931624653324364) (lf 1892515) (lf 1892515)) (node (lf 3522833) (lf 936825694213242892) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1204357) (lf 3211559) (lf 1153012773601722382) (lf 1204357)) (node (lf 3154485291) (lf 918839888039215168) (lf 3154485291) (lf 3154485291)) (node (lf 57729796874309) (lf 9297942734051098345516) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638241477) (lf 1130481580922486792) (lf 15638241477) (lf 15638241477))) (node (node (lf 109960357789828) (lf 3490135) (lf 11140792358) (lf 109960357789828)) (node (lf 92487031301390908245950482) (lf 1008922877850550356) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 61028197523471) (lf 819750794927980590) (lf 61028197523471) (lf 61028197523471)) (node (lf 139104396091627) (lf 137998776336406) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 12147925139) (lf 864780748853870616) (lf 1107975676206186532) (lf 12147925139)) (node (lf 35737953558581) (lf 9297969744653746339864) (lf 35737953558581) (lf 35737953558581)) (node (lf 990909030104334484) (lf 8265060178308352278580) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 7986913395) (lf 1130538759688732742) (lf 7986913395) (lf 7986913395))) (node (node (lf 14765490324) (lf 954857684640227372) (lf 1099005860212703320) (lf 14765490324)) (node (lf 141300197744825) (lf 1135002771930857512) (lf 141300197744825) (lf 141300197744825)) (node (lf 6510321741) (lf 954868679756595264) (lf 6510321741) (lf 6510321741)) (node (lf 1711436585662906428) (lf 9076545756577952743432) (lf 1711436585662906428) (lf 1711436585662906428)))) (node (node (node (lf 2483101701) (lf 3391803) (lf 9003056021156922195982) (lf 2483101701)) (node (lf 130303739125925) (lf 1080969471201927232) (lf 130303739125925) (lf 130303739125925)) (node (lf 128106595147913) (lf 7896026213243641315372) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449927719) (lf 140754333794312) (lf 7449927719) (lf 7449927719))) (node (node (lf 13758472331) (lf 3162467) (lf 13154058308) (lf 13758472331)) (node (lf 101716973740197) (lf 1135030264486920288) (lf 101716973740197) (lf 101716973740197)) (node (lf 53331750395977) (lf 7822320302841473335342) (lf 53331750395977) (lf 53331750395977)) (node (lf 9298240007368016167084) (lf 2097403) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 5838675991) (lf 1080953530968047640) (lf 936849883469054008) (lf 5838675991)) (node (lf 3825541145) (lf 8855301930079440338968) (lf 3825541145) (lf 3825541145)) (node (lf 135804116164807) (lf 7379562420672666271798) (lf 135804116164807) (lf 135804116164807)) (node (lf 68727329169461) (lf 1130534363923857512) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1351717) (lf 918829992434565166) (lf 1351717) (lf 1351717)) (node (lf 46734412161093) (lf 1008906378532012072) (lf 46734412161093) (lf 46734412161093)) (node (lf 15034212566) (lf 8265060189303468556360) (lf 15034212566) (lf 15034212566)) (node (lf 141304224686305) (lf 936823495189987336) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 13221798021) (lf 3162439) (lf 90170020102166) (lf 13221798021)) (node (lf 61026049777679) (lf 1080973869248479299) (lf 61026049777679) (lf 61026049777679)) (node (lf 1053954476615417994) (lf 8265042159511796252716) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7584161865) (lf 140754333827084) (lf 7584161865) (lf 7584161865))) (node (node (lf 95667109314694) (lf 3482023) (lf 130855843250256) (lf 95667109314694)) (node (lf 9002839869819446395028) (lf 1134990677302902808) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 131956429430988) (lf 7896161322331974303790) (lf 131956429430988) (lf 131956429430988)) (node (lf 1080995317913796782) (lf 137999850078246) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 963870386017198226) (lf 109964249595944) (lf 9002902928456405270596) (lf 963870386017198226)) (node (lf 2056381) (lf 1080947480969461784) (lf 2056381) (lf 2056381)) (node (lf 53332287348761) (lf 7822338321638029361206) (lf 53332287348761) (lf 53332287348761)) (node (lf 974903) (lf 78074452492296) (lf 974903) (lf 974903))) (node (node (lf 88859811120682653817520134) (lf 878307492533633076) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7822338331541218279556) (lf 1080973869248479272) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 843877) (lf 954875276826361932) (lf 843877) (lf 843877)) (node (lf 3350935) (lf 675616915825278988) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11208351879) (lf 3457359) (lf 8560181045397803286550) (lf 11208351879)) (node (lf 385065) (lf 1135019267223158860) (lf 385065) (lf 385065)) (node (lf 112713566560397) (lf 9298113870836938735660) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040943819) (lf 16845537300) (lf 16040943819) (lf 16040943819))) (node (node (lf 5570224147) (lf 3539325) (lf 135255768875116) (lf 5570224147)) (node (lf 105015777091751) (lf 7379481339386699038744) (lf 105015777091751) (lf 105015777091751)) (node (lf 48933972254741) (lf 9297978767246163886132) (lf 48933972254741) (lf 48933972254741)) (node (lf 132507192107241) (lf 140754334187576) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10330573028832560988180) (lf 783720896249823267) (lf 1098987168514900038) (lf 10330573028832560988180)) (node (lf 12953559213) (lf 918828887084204072) (lf 12953559213) (lf 12953559213)) (node (lf 761931) (lf 8855446061760190873654) (lf 761931) (lf 761931)) (node (lf 7986683961) (lf 114358336749576) (lf 7986683961) (lf 7986683961))) (node (node (lf 2751782921) (lf 1135006073083625524) (lf 2751782921) (lf 2751782921)) (node (lf 963880284776317062) (lf 1135023662652096552) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1990851) (lf 1008923970718318670) (lf 1990851) (lf 1990851)) (node (lf 3277079) (lf 675618015336906766) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 1204359) (lf 3244337) (lf 9002839848374808018958) (lf 1204359)) (node (lf 11745452171) (lf 105558351306816) (lf 11745452171) (lf 11745452171)) (node (lf 57729259970569) (lf 7527082324569524437036) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906676901) (lf 1130493675550572552) (lf 15906676901) (lf 15906676901))) (node (node (lf 1138699) (lf 3440987) (lf 135251071254566) (lf 1138699)) (node (lf 12282388627) (lf 1135023665269669972) (lf 12282388627) (lf 12282388627)) (node (lf 12322920480632667160590) (lf 8855256906177794457646) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 139104127639725) (lf 16845668388) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 14295441557) (lf 900827138058944536) (lf 8560181054193896308774) (lf 14295441557)) (node (lf 4362543159) (lf 819738700300075032) (lf 4362543159) (lf 4362543159)) (node (lf 1098999269653250196) (lf 1008905279020580916) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16577880275) (lf 1130533262801600592) (lf 16577880275) (lf 16577880275))) (node (node (lf 19193315342) (lf 1008913530458210348) (lf 140753461166168) (lf 19193315342)) (node (lf 140750441922748) (lf 918833285130780712) (lf 140750441922748) (lf 140750441922748)) (node (lf 8389369933) (lf 1135012667535769664) (lf 8389369933) (lf 8389369933)) (node (lf 141304224719037) (lf 8560117987306438590472) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 2483200005) (lf 3375425) (lf 1153055654555844622) (lf 2483200005)) (node (lf 846771849111306380) (lf 1135014321366990912) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 128107132035209) (lf 7379562415175108132908) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040927463) (lf 1130493675819008012) (lf 16040927463) (lf 16040927463))) (node (node (lf 112711552835717) (lf 3309923) (lf 135253084520516) (lf 112711552835717)) (node (lf 134702322573461) (lf 774702701744554008) (lf 134702322573461) (lf 134702322573461)) (node (lf 6510223437) (lf 9298059828740921819182) (lf 6510223437) (lf 6510223437)) (node (lf 9298240007367613317292) (lf 1130512369127571492) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 3691175943) (lf 1135014318682636312) (lf 1044936275599753272) (lf 3691175943)) (node (lf 106115288719513) (lf 7896107267041817853976) (lf 106115288719513) (lf 106115288719513)) (node (lf 1108007568553951430) (lf 7896071254737473241142) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 139104664461493) (lf 1130534364192292972) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 99517413499013) (lf 95662746656814) (lf 99517413499013) (lf 99517413499013)) (node (lf 55530505150469) (lf 918839882200645672) (lf 55530505150469) (lf 55530505150469)) (node (lf 1585320401323098192) (lf 963880277192065096) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 141304157569248) (lf 1107960283043397640) (lf 141304157569248) (lf 141304157569248)))) (node (node (node (lf 4764803079) (lf 3342663) (lf 10067050518) (lf 4764803079)) (node (lf 131404458746023) (lf 112155421147171) (lf 131404458746023) (lf 131404458746023)) (node (lf 59928820162629) (lf 7822338316140471222316) (lf 59928820162629) (lf 59928820162629)) (node (lf 132506789404873) (lf 1130494775464869902) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 11678113926) (lf 3424633) (lf 15570108504) (lf 11678113926)) (node (lf 31339772796967) (lf 7084324427007554584600) (lf 31339772796967) (lf 31339772796967)) (node (lf 7718215763) (lf 8265105211006091182126) (lf 7718215763) (lf 7718215763)) (node (lf 131407344877742) (lf 1130537658029604902) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1253401) (lf 13086867496) (lf 8560226106682844512324) (lf 1253401)) (node (lf 1466539) (lf 9298113859841822457880) (lf 1466539) (lf 1466539)) (node (lf 53332287332425) (lf 9298077847537477845046) (lf 53332287332425) (lf 53332287332425)) (node (lf 7986667575) (lf 5534689829625983565832) (lf 7986667575) (lf 7986667575))) (node (node (lf 127005338427527) (lf 98961281417251) (lf 127005338427527) (lf 127005338427527)) (node (lf 1630279) (lf 963882476215304232) (lf 1630279) (lf 1630279)) (node (lf 1892581) (lf 1135019264605536332) (lf 1892581) (lf 1892581)) (node (lf 3547567) (lf 114358605185036) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13356032135) (lf 3277139) (lf 91270471270436) (lf 13356032135)) (node (lf 368681) (lf 116561319460942) (lf 368681) (lf 368681)) (node (lf 130306155323533) (lf 8855446056262632734764) (lf 130306155323533) (lf 130306155323533)) (node (lf 1941613) (lf 1130512368053829652) (lf 1941613) (lf 1941613))) (node (node (lf 14161191059) (lf 3441023) (lf 17181818990) (lf 14161191059)) (node (lf 135802102669463) (lf 7895990173451506008088) (lf 135802102669463) (lf 135802102669463)) (node (lf 102762089264516544363790356) (lf 7822284277342989189172) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132507192074449) (lf 1130531062973005892) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 101715094462613) (lf 878301994438541356) (lf 9003056051943247773766) (lf 101715094462613)) (node (lf 1548469) (lf 1008900880973791272) (lf 1548469) (lf 1548469)) (node (lf 1810643) (lf 900825483825446976) (lf 1810643) (lf 1810643)) (node (lf 7047159865) (lf 134149546344456) (lf 7047159865) (lf 7047159865))) (node (node (lf 57727112241161) (lf 900827140072210486) (lf 57727112241161) (lf 57727112241161)) (node (lf 1646665) (lf 1080987063388209192) (lf 1646665) (lf 1646665)) (node (lf 7315726437) (lf 1135030259721961550) (lf 7315726437) (lf 7315726437)) (node (lf 3522841) (lf 101164599672846) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 1335435) (lf 3424565) (lf 891790797451083790) (lf 1335435)) (node (lf 1417261) (lf 954870336271843392) (lf 1417261) (lf 1417261)) (node (lf 57730333745161) (lf 8264952087519248678956) (lf 57730333745161) (lf 57730333745161)) (node (lf 9003074085041038983332) (lf 1130512367248523272) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 13624254603) (lf 3318163) (lf 12348751928) (lf 13624254603)) (node (lf 1482805) (lf 1080981565829988419) (lf 1482805) (lf 1482805)) (node (lf 62127843434573) (lf 864786791201767470) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507057823917) (lf 16845946950) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 14295408773) (lf 107212584894488) (lf 1153052357631524902) (lf 14295408773)) (node (lf 35737953542185) (lf 8855256894083166552088) (lf 35737953542185) (lf 35737953542185)) (node (lf 48934106488855) (lf 8265096207105371308084) (lf 48934106488855) (lf 48934106488855)) (node (lf 2007157) (lf 140754334384208) (lf 2007157) (lf 2007157))) (node (node (lf 303139) (lf 1135001675037114412) (lf 9076897090125446414440) (lf 303139)) (node (lf 581699) (lf 1008905279020367912) (lf 581699) (lf 581699)) (node (lf 1843421) (lf 9298113881832055013440) (lf 1843421) (lf 1843421)) (node (lf 9445872513900345131196) (lf 882780299661443080) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 10000343173) (lf 3522881) (lf 101165002326036) (lf 10000343173)) (node (lf 8707709974640019669132) (lf 109956397858883) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1044945627757707400) (lf 7896071249239915102252) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16577847527) (lf 1130512367516958732) (lf 16577847527) (lf 16577847527))) (node (node (lf 122891) (lf 3309929) (lf 127556637229126) (lf 122891)) (node (lf 134702591025317) (lf 864774695634141208) (lf 134702591025317) (lf 134702591025317)) (node (lf 101553901350691461298487368) (lf 8265060175009817395246) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 7584211023) (lf 1130534359360454692) (lf 7584211023) (lf 7584211023))) (node (node (lf 118207768879251) (lf 107214061027368) (lf 9003056044246666379320) (lf 118207768879251)) (node (lf 864792845495992472) (lf 7822338305145354944536) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1108007568553853078) (lf 7527172402059630149686) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1135041812513849524) (lf 1130538762373087342) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 1026919682631049378) (lf 1008901980485607470) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 97926681115941660810297348) (lf 1008911876090232872) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 141302345490641) (lf 7896161336625625464904) (lf 141302345490641) (lf 141302345490641)) (node (lf 141303352131776) (lf 5534662810227242549260) (lf 141303352131776) (lf 141303352131776)))) (node (node (node (lf 2617434119) (lf 3293515) (lf 738672808166719510) (lf 2617434119)) (node (lf 1071961176664260774) (lf 954875284275494988) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 51132458639373) (lf 954857684640317484) (lf 51132458639373) (lf 51132458639373)) (node (lf 128108541542600) (lf 1130517865209397262) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 5435940873) (lf 3187075) (lf 16509747288) (lf 5435940873)) (node (lf 30239992635415) (lf 7822194189957278826520) (lf 30239992635415) (lf 30239992635415)) (node (lf 16309199059) (lf 9298167915131978907694) (lf 16309199059) (lf 16309199059)) (node (lf 7584211053) (lf 1130512370469748792) (lf 7584211053) (lf 7584211053))) (node (node (lf 31337759301641) (lf 117660831105064) (lf 140750642413636) (lf 31337759301641)) (node (lf 1548349) (lf 8855446045267516456984) (lf 1548349) (lf 1548349)) (node (lf 48933972287513) (lf 1080963973643878454) (lf 48933972287513) (lf 48933972287513)) (node (lf 135805928259766) (lf 6789077433839769534472) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 1035923583015338118) (lf 954862082686738484) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 98531217785703672605851654) (lf 116553870327848) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1876131) (lf 8265105227498765598796) (lf 1876131) (lf 1876131)) (node (lf 3293449) (lf 7674674273965792755724) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4899151881) (lf 3391829) (lf 11006574628) (lf 4899151881)) (node (lf 925741) (lf 123158389325902) (lf 925741) (lf 925741)) (node (lf 8707800064226900869260) (lf 7527082325669036064814) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 68727060930637) (lf 1130533258775068692) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1220629) (lf 116561319460899) (lf 6789149506826970382372) (lf 1220629)) (node (lf 135801968320663) (lf 6715425574329711493144) (lf 135801968320663) (lf 135801968320663)) (node (lf 102762974726248130400518164) (lf 9298023803242437673012) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 141303419347153) (lf 1130538759554515012) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 84122707067016) (lf 900814488306475052) (lf 1071971067906162768) (lf 84122707067016)) (node (lf 2072765) (lf 864786790262095912) (lf 2072765) (lf 2072765)) (node (lf 1827019) (lf 8855337980866691924032) (lf 1827019) (lf 1827019)) (node (lf 1693418338057388088) (lf 738665111585325064) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 31338833158153) (lf 963870381587218467) (lf 31338833158153) (lf 31338833158153)) (node (lf 40136939708425) (lf 6715398563727063498796) (lf 40136939708425) (lf 40136939708425)) (node (lf 7852630117) (lf 8855446078252865290324) (lf 7852630117) (lf 7852630117)) (node (lf 3473695) (lf 9530179598) (lf 3473695) (lf 3473695)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3309861) (lf 135249460641806) (lf 77978150488493595035746308)) (node (lf 7046766601) (lf 1080971125167358006) (lf 7046766601) (lf 7046766601)) (node (lf 48933166964745) (lf 7895990184446622285868) (lf 48933166964745) (lf 48933166964745)) (node (lf 6778560549) (lf 9298239994716249522262) (lf 6778560549) (lf 6778560549))) (node (node (lf 110511187370117) (lf 3408215) (lf 17181212708) (lf 110511187370117)) (node (lf 11216124835161132335144) (lf 963886874261880899) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 44535523106831) (lf 8855247898978539700270) (lf 44535523106831) (lf 44535523106831)) (node (lf 68726792233005) (lf 1130494776001740822) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 10268876947) (lf 783715955561054232) (lf 891802892078989348) (lf 10268876947)) (node (lf 9076653869361651826838) (lf 7822230218754297856024) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 121510330671253) (lf 9298059832039456702516) (lf 121510330671253) (lf 121510330671253)) (node (lf 1153054011731837136) (lf 1130533262130511942) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 14832279693) (lf 94563234840611) (lf 1153049061915164752) (lf 14832279693)) (node (lf 1581121) (lf 963865983540641832) (lf 1581121) (lf 1581121)) (node (lf 1126021967398977738) (lf 8265060184905422045248) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 2072701) (lf 7674593206973476683784) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1089541) (lf 3506487) (lf 1098956382189322254) (lf 1089541)) (node (lf 7315234829) (lf 1008911876090257472) (lf 7315234829) (lf 7315234829)) (node (lf 110514274869385) (lf 7527091331768779194412) (lf 110514274869385) (lf 110514274869385)) (node (lf 7047274535) (lf 1130534357481406472) (lf 7047274535) (lf 7047274535))) (node (node (lf 1155085) (lf 3490145) (lf 17181376568) (lf 1155085)) (node (lf 93091568025198314593337380) (lf 1080987063388209219) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 62128917192783) (lf 9298023799943902789678) (lf 62128917192783) (lf 62128917192783)) (node (lf 139104127590573) (lf 16846274670) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1677910035) (lf 1008889885857701912) (lf 8781541992974418231352) (lf 1677910035)) (node (lf 3825639449) (lf 7822284261949826400280) (lf 3825639449) (lf 3825639449)) (node (lf 12618104419557713788998) (lf 8855446060660679245876) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 8389566549) (lf 138005219033176) (lf 8389566549) (lf 8389566549))) (node (node (lf 1368227) (lf 878301994572759086) (lf 1368227) (lf 1368227)) (node (lf 1663171) (lf 100060793061416) (lf 1663171) (lf 1663171)) (node (lf 1810637) (lf 9298167925027583557696) (lf 1810637) (lf 1810637)) (node (lf 3129462) (lf 8560181037701221892104) (lf 3129462) (lf 3129462)))) (node (node (node (lf 13221601413) (lf 3260741) (lf 17181081620) (lf 13221601413)) (node (lf 3154436111) (lf 963880284506996808) (lf 3154436111) (lf 3154436111)) (node (lf 99740291179273090748661770) (lf 900814488709169196) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15503777959) (lf 1130534357749841932) (lf 15503777959) (lf 15503777959))) (node (node (lf 5301723147) (lf 3244399) (lf 13959364688) (lf 5301723147)) (node (lf 6936804533563976614036) (lf 963853888912687128) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1080987069898653896) (lf 1008901980485697582) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 132507192090799) (lf 1130511269750145062) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 118209782145159) (lf 105564055535656) (lf 7674737355146901635140) (lf 118209782145159)) (node (lf 1564861) (lf 954846689524039704) (lf 1564861) (lf 1564861)) (node (lf 48934106603545) (lf 8855337975369133785142) (lf 48934106603545) (lf 48934106603545)) (node (lf 974963) (lf 76974940848136) (lf 974963) (lf 974963))) (node (node (lf 30239724216359) (lf 819754099167117364) (lf 30239724216359) (lf 30239724216359)) (node (lf 125908377247941) (lf 954873077803057192) (lf 125908377247941) (lf 125908377247941)) (node (lf 1153045214564942032) (lf 8855446071655795523656) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3260675) (lf 639588118806249484) (lf 3260675) (lf 3260675)))) (node (node (node (lf 11208302727) (lf 3539277) (lf 828744800714293270) (lf 11208302727)) (node (lf 3154485289) (lf 1080976071694614604) (lf 3154485289) (lf 3154485289)) (node (lf 100344827939109294114947084) (lf 7896161321232462676012) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040960235) (lf 1130537656418992142) (lf 16040960235) (lf 16040960235))) (node (node (lf 663561) (lf 3441021) (lf 17181769832) (lf 663561)) (node (lf 101717107957927) (lf 6641611576436974796824) (lf 101717107957927) (lf 101717107957927)) (node (lf 8929188018558074372242) (lf 7896026217641687826484) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7584194665) (lf 1130534360702631992) (lf 7584194665) (lf 7584194665))) (node (node (lf 48932092846101) (lf 131954482479144) (lf 1044943972181147718) (lf 48932092846101)) (node (lf 8389107765) (lf 819749693805658152) (lf 8389107765) (lf 8389107765)) (node (lf 5973286937) (lf 8265105215404137693238) (lf 5973286937) (lf 5973286937)) (node (lf 7986913337) (lf 101164197019656) (lf 7986913337) (lf 7986913337))) (node (node (lf 22542605918217) (lf 1008913530995081268) (lf 22542605918217) (lf 22542605918217)) (node (lf 127007083520135) (lf 963886874261880872) (lf 127007083520135) (lf 127007083520135)) (node (lf 1990891) (lf 9298239989218691383372) (lf 1990891) (lf 1990891)) (node (lf 3522835) (lf 1153035863212032012) (lf 3522835) (lf 3522835))))) (node (node (node (node (lf 1335429) (lf 3260711) (lf 7674674275065304383502) (lf 1335429)) (node (lf 11745468587) (lf 918839882200670272) (lf 11745468587) (lf 11745468587)) (node (lf 44535120437257) (lf 6715425585324827770924) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638241445) (lf 1130484879457419272) (lf 15638241445) (lf 15638241445))) (node (node (lf 900803497552822404) (lf 3211609) (lf 127554489745446) (lf 900803497552822404)) (node (lf 12282405043) (lf 1080980469741125716) (lf 12282405043) (lf 12282405043)) (node (lf 12322920481182758551622) (lf 7822239238048180518958) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 132507057873101) (lf 1130531059885998102) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 14295408787) (lf 864774695835664408) (lf 7305739406784581795878) (lf 14295408787)) (node (lf 31339772813337) (lf 7084369463003828371480) (lf 31339772813337) (lf 31339772813337)) (node (lf 1098999269653364884) (lf 8855355988668131672116) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 7986896979) (lf 140754334302278) (lf 7986896979) (lf 7986896979))) (node (node (lf 14765490316) (lf 963877534184423468) (lf 1108013059601662040) (lf 14765490316)) (node (lf 106115624304824) (lf 819754091852234792) (lf 106115624304824) (lf 106115624304824)) (node (lf 8389402717) (lf 963875879145553984) (lf 8389402717) (lf 8389402717)) (node (lf 1711436585126035516) (lf 1153012773199069192) (lf 1711436585126035516) (lf 1711436585126035516)))) (node (node (node (lf 4630585349) (lf 3473723) (lf 9076842997451894620174) (lf 4630585349)) (node (lf 130303739125901) (lf 1080971125838446656) (lf 130303739125901) (lf 130303739125901)) (node (lf 128107132035269) (lf 8264961094718503436332) (lf 128107132035269) (lf 128107132035269)) (node (lf 7986798663) (lf 1130484879725854732) (lf 7986798663) (lf 7986798663))) (node (node (lf 112711552835723) (lf 3195235) (lf 127556503011396) (lf 112711552835723)) (node (lf 101716973740181) (lf 1135039058432458864) (lf 101716973740181) (lf 101716973740181)) (node (lf 62127843418185) (lf 7896107279136445759534) (lf 62127843418185) (lf 62127843418185)) (node (lf 8855504637150434525356) (lf 1130494776941264932) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 47832447000599) (lf 1080947480969371672) (lf 8560226100085774745656) (lf 47832447000599)) (node (lf 94298575369917379513745432) (lf 9298023787849274884120) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 135804116164759) (lf 7527136373262611120182) (lf 135804116164759) (lf 135804116164759)) (node (lf 139104664576213) (lf 1130537662458789992) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 29140078370853) (lf 918829986596020270) (lf 29140078370853) (lf 29140078370853)) (node (lf 46734143692805) (lf 1080963973643681832) (lf 46734143692805) (lf 46734143692805)) (node (lf 1843297) (lf 8855355999663247949896) (lf 1843297) (lf 1843297)) (node (lf 141304224686273) (lf 8560226073697495678984) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 1105927) (lf 3211591) (lf 91269531746326) (lf 1105927)) (node (lf 96218744414351) (lf 1080973874818842696) (lf 96218744414351) (lf 96218744414351)) (node (lf 1679437) (lf 8855337969871575646252) (lf 1679437) (lf 1679437)) (node (lf 7584161833) (lf 1130485979371716622) (lf 7584161833) (lf 7584161833))) (node (node (lf 9597698182) (lf 3252619) (lf 134154378182736) (lf 9597698182)) (node (lf 9002857884217955877012) (lf 6420241640352802766872) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 131956429430984) (lf 8265096203806836424750) (lf 131956429430984) (lf 131956429430984)) (node (lf 1080995317913796782) (lf 1130531060959739942) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 7896026202252887867526) (lf 112155286634531) (lf 9076689904751377694788) (lf 7896026202252887867526)) (node (lf 1564851) (lf 1134990677303214104) (lf 1564851) (lf 1564851)) (node (lf 5973401673) (lf 7896125297933001785398) (lf 5973401673) (lf 5973401673)) (node (lf 7986667575) (lf 7674485120582419595272) (lf 7986667575) (lf 7986667575))) (node (node (lf 88859811120685952352403462) (lf 900818886352986164) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8412634141899923931268) (lf 1135017065582231592) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 876645) (lf 963882476215320652) (lf 876645) (lf 876645)) (node (lf 3416479) (lf 90169349013516) (lf 3416479) (lf 3416479)))) (node (node (node (lf 13355835527) (lf 3539279) (lf 936831191771381782) (lf 13355835527)) (node (lf 532527) (lf 1135019264605519939) (lf 532527) (lf 532527)) (node (lf 121510062301381) (lf 8265105209906579554348) (lf 121510062301381) (lf 121510062301381)) (node (lf 16040943787) (lf 1130493676355878932) (lf 16040943787) (lf 16040943787))) (node (node (lf 10109185075051545919507) (lf 3359103) (lf 17181802604) (lf 10109185075051545919507)) (node (lf 135802505339063) (lf 7527055291976643887128) (lf 135802505339063) (lf 135802505339063)) (node (lf 64327403610133) (lf 7379562419573154644020) (lf 64327403610133) (lf 64327403610133)) (node (lf 141303419363565) (lf 1130512371275055172) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 10330573028832560988168) (lf 783720904101576748) (lf 1107994367903858758) (lf 10330573028832560988168)) (node (lf 1581245) (lf 94563234840616) (lf 1581245) (lf 1581245)) (node (lf 680011) (lf 9298167919530025418806) (lf 680011) (lf 680011)) (node (lf 7852597337) (lf 9127526408) (lf 7852597337) (lf 7852597337))) (node (node (lf 7046766631) (lf 1135006070465912884) (lf 7046766631) (lf 7046766631)) (node (lf 1035937878814244998) (lf 1008923970718318632) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1990819) (lf 1080981565829988430) (lf 1990819) (lf 1990819)) (node (lf 3375385) (lf 9076473702282449567758) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1335431) (lf 3277107) (lf 9076626824669780443150) (lf 1335431)) (node (lf 15772016811) (lf 107215269249088) (lf 15772016811) (lf 15772016811)) (node (lf 57730333810761) (lf 810742496161595436) (lf 57730333810761) (lf 57730333810761)) (node (lf 16443547845) (lf 1130494775062216712) (lf 16443547845) (lf 16443547845))) (node (node (lf 9814001136676590682123) (lf 3473755) (lf 17181229094) (lf 9814001136676590682123)) (node (lf 16308953267) (lf 1135023662652096579) (lf 16308953267) (lf 16308953267)) (node (lf 1712209) (lf 9297978763947629002798) (lf 1712209) (lf 1712209)) (node (lf 130307900154029) (lf 16845684774) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 117108257235077) (lf 918817891968114712) (lf 1044926379995103270) (lf 117108257235077)) (node (lf 31339772715033) (lf 7822239225953552613400) (lf 31339772715033) (lf 31339772715033)) (node (lf 1761367) (lf 1080962874132250676) (lf 1761367) (lf 1761367)) (node (lf 16577880243) (lf 1130534362313244752) (lf 16577880243) (lf 16577880243))) (node (node (lf 2342934) (lf 1080958479508570156) (lf 1108019656671527000) (lf 2342934)) (node (lf 140750441922744) (lf 98961281417256) (lf 140750441922744) (lf 140750441922744)) (node (lf 15101305045) (lf 7896161332227578953792) (lf 15101305045) (lf 15101305045)) (node (lf 141304224653533) (lf 9076626821371245559816) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 4630683653) (lf 3408193) (lf 82473304375316) (lf 4630683653)) (node (lf 1062952877763674276) (lf 918844286085726280) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1044949476249747652) (lf 7527136367765052981292) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16577798375) (lf 1130494775330652172) (lf 16577798375) (lf 16577798375))) (node (node (lf 13758734477) (lf 3178857) (lf 17181474884) (lf 13758734477)) (node (lf 103916265447589) (lf 783709901133512728) (lf 103916265447589) (lf 103916265447589)) (node (lf 7583965261) (lf 918829986730311726) (lf 7583965261) (lf 7583965261)) (node (lf 1957999) (lf 137999715860516) (lf 1957999) (lf 1957999))) (node (node (lf 5838921751) (lf 94568939094056) (lf 1062950674377670712) (lf 5838921751)) (node (lf 106115288703129) (lf 8265042148516679974936) (lf 106115288703129) (lf 106115288703129)) (node (lf 999917328870719638) (lf 8265006136212335362102) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 139104664330421) (lf 1130537662727225452) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 125906229502117) (lf 107214061289518) (lf 125906229502117) (lf 125906229502117)) (node (lf 97926681115943860034904130) (lf 105558351282216) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 193520556802136) (lf 1008916274136858696) (lf 193520556802136) (lf 193520556802136)) (node (lf 141304157569216) (lf 140746615881736) (lf 141304157569216) (lf 141304157569216)))) (node (node (node (lf 1543626759) (lf 3375433) (lf 127553416003606) (lf 1543626759)) (node (lf 131403384938639) (lf 112155421147203) (lf 131403384938639) (lf 131403384938639)) (node (lf 44535388872717) (lf 7896125292435443646508) (lf 44535388872717) (lf 44535388872717)) (node (lf 1080992019110461640) (lf 1130504671069667342) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 95667109314694) (lf 3449251) (lf 15838576728) (lf 95667109314694)) (node (lf 31339772698647) (lf 7379472332187444281368) (lf 31339772698647) (lf 31339772698647)) (node (lf 5704933395) (lf 8855401021365870575662) (lf 5704933395) (lf 5704933395)) (node (lf 1974385) (lf 1130538757541249062) (lf 1974385) (lf 1974385))) (node (node (lf 13745439023113) (lf 116559171977256) (lf 8707800059272789360708) (lf 13745439023113)) (node (lf 2056371) (lf 8265105198911463276568) (lf 2056371) (lf 2056371)) (node (lf 6510288981) (lf 954863182198456374) (lf 6510288981) (lf 6510288981)) (node (lf 135805995245751) (lf 81372987424776) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 127005875298439) (lf 98961281540148) (lf 127005875298439) (lf 127005875298439)) (node (lf 47834058006599) (lf 1008918473160097832) (lf 47834058006599) (lf 47834058006599)) (node (lf 1925349) (lf 7896161338824648720460) (lf 1925349) (lf 1925349)) (node (lf 3383707) (lf 9395961868) (lf 3383707) (lf 3383707)))) (node (node (node (lf 7305658333200028598407) (lf 3293523) (lf 101166076067876) (lf 7305658333200028598407)) (node (lf 7583670313) (lf 117653516173379) (lf 7583670313) (lf 7583670313)) (node (lf 130305886822541) (lf 9298167914032467279916) (lf 130305886822541) (lf 130305886822541)) (node (lf 68727060930667) (lf 1130517865612050452) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 12013723795) (lf 3473791) (lf 135256305746036) (lf 12013723795)) (node (lf 135801968418983) (lf 8264925054926368129048) (lf 135801968418983) (lf 135801968418983)) (node (lf 102762974726248130400632852) (lf 7896071253637961613364) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 141303419363537) (lf 1130533261996294212) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 101715094462601) (lf 864785697394393132) (lf 9076843028238220197958) (lf 101715094462601)) (node (lf 16980091061) (lf 1080958476085461032) (lf 16980091061) (lf 16980091061)) (node (lf 1810635) (lf 7822320312737077985344) (lf 1810635) (lf 1810635)) (node (lf 1693418338862825560) (lf 135249057988616) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 3825541157) (lf 107214598160438) (lf 3825541157) (lf 3825541157)) (node (lf 44535120453701) (lf 1135030259721961512) (lf 44535120453701) (lf 44535120453701)) (node (lf 7852597349) (lf 1135039055815114830) (lf 7852597349) (lf 7852597349)) (node (lf 3359007) (lf 107761669537806) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1597579) (lf 3522869) (lf 8560181040999756775438) (lf 1597579)) (node (lf 3020251173) (lf 963875879145439267) (lf 3020251173) (lf 3020251173)) (node (lf 99135164195684672269221896) (lf 8855247897879028072492) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1892455) (lf 1130517864806744072) (lf 1892455) (lf 1892455))) (node (node (lf 11476787339) (lf 3375457) (lf 127555697705016) (lf 11476787339)) (node (lf 31339638464533) (lf 1080981571400237142) (lf 31339638464533) (lf 31339638464533)) (node (lf 5436465229) (lf 7822284274044454305838) (lf 5436465229) (lf 5436465229)) (node (lf 139104396091597) (lf 16846028880) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 14295670933) (lf 954846689523949592) (lf 7305793459875714990136) (lf 14295670933)) (node (lf 35737953542169) (lf 9297978751853001097240) (lf 35737953542169) (lf 35737953542169)) (node (lf 65426915254295) (lf 8855392017465150701620) (lf 65426915254295) (lf 65426915254295)) (node (lf 8389566579) (lf 138004279394392) (lf 8389566579) (lf 8389566579))) (node (node (lf 319523) (lf 1135001672419401772) (lf 1153052362329145452) (lf 319523)) (node (lf 614467) (lf 1080962874132037672) (lf 614467) (lf 614467)) (node (lf 14832804045) (lf 8265105220901695832128) (lf 14832804045) (lf 14832804045)) (node (lf 9445872513900345000124) (lf 8560172030501967134728) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 11074084997) (lf 3547567) (lf 107762072190996) (lf 11074084997)) (node (lf 1062952877763625100) (lf 109964249645128) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1044949476249747592) (lf 8265006130714777223212) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16040911047) (lf 1130517865075179532) (lf 16040911047) (lf 16040911047))) (node (node (lf 122887) (lf 3178861) (lf 129755660517446) (lf 122887)) (node (lf 134702591025301) (lf 900803493189976088) (lf 134702591025301) (lf 134702591025301)) (node (lf 123709085556937) (lf 8855355985369596788782) (lf 123709085556937) (lf 123709085556937)) (node (lf 7584210991) (lf 1130537657895387172) (lf 7584210991) (lf 7584210991))) (node (node (lf 100615582834823) (lf 98966985670696) (lf 9076843020541638803512) (lf 100615582834823)) (node (lf 101717040857240) (lf 7896125281440327368728) (lf 101717040857240) (lf 101717040857240)) (node (lf 9076798001593970114710) (lf 900819986267308086) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1103514964915290292) (lf 1130538762775740532) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1026915284114751620) (lf 1008913530592428078) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 97926681115943859833552900) (lf 1080969471201902632) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 141302345474257) (lf 8855392028460266979400) (lf 141302345474257) (lf 141302345474257)) (node (lf 1157563658807279808) (lf 78074720927756) (lf 1157563658807279808) (lf 1157563658807279808)))) (node (node (node (lf 4764917767) (lf 3375437) (lf 9076536757075279380502) (lf 4764917767)) (node (lf 1071952929991475342) (lf 963882476215304259) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 59928551661581) (lf 963864884029276204) (lf 59928551661581) (lf 59928551661581)) (node (lf 131957033582792) (lf 137998239465486) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 663567) (lf 3219847) (lf 2097240) (lf 663567)) (node (lf 65424633159703) (lf 7895981166252251250712) (lf 65424633159703) (lf 65424633159703)) (node (lf 14295916691) (lf 9298239972726016966702) (lf 14295916691) (lf 14295916691)) (node (lf 62129856913489) (lf 1130517868027969592) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 48929945346057) (lf 123156241842216) (lf 936857580050448454) (lf 48929945346057)) (node (lf 4362575925) (lf 9298167903037351002136) (lf 4362575925) (lf 4362575925)) (node (lf 5973385241) (lf 1135007169977630774) (lf 5973385241) (lf 5973385241)) (node (lf 135805928128694) (lf 7674521149379438624776) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 1035927981061849222) (lf 954870335466537012) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 98531217821732469624815622) (lf 117653516173352) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1925351) (lf 8855401037858544992332) (lf 1925351) (lf 1925351)) (node (lf 3326217) (lf 9076626823570268815372) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4899282953) (lf 3424597) (lf 127554355527716) (lf 4899282953)) (node (lf 532521) (lf 131948912164931) (lf 532521) (lf 532521)) (node (lf 8707854109071898132620) (lf 810743595673223214) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 68727060930605) (lf 1130534358286712852) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 46732801122323) (lf 89620398538776) (lf 8560036937906308562980) (lf 46732801122323)) (node (lf 7010591510958326464662) (lf 7084360455804573614104) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 134704470319301) (lf 900818886755680308) (lf 134704470319301) (lf 134704470319301)) (node (lf 141303419314385) (lf 140754334285892) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 101165338640532) (lf 900827139401121836) (lf 1098992666073038928) (lf 101165338640532)) (node (lf 12953575607) (lf 900815587817930792) (lf 12953575607) (lf 12953575607)) (node (lf 2056415) (lf 9298059838636526469184) (lf 2056415) (lf 2056415)) (node (lf 1693417238545760312) (lf 8560027915313891016712) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 57728185999397) (lf 963877534855512118) (lf 57728185999397) (lf 57728185999397)) (node (lf 48933703852103) (lf 7084333445201925619756) (lf 48933703852103) (lf 48933703852103)) (node (lf 7315693637) (lf 9298167936022699835476) (lf 7315693637) (lf 7315693637)) (node (lf 3490079) (lf 127552879132686) (lf 3490079) (lf 3490079)))))) (node (node (node (node (node (lf 1106053) (lf 3326245) (lf 17181032462) (lf 1106053)) (node (lf 57728185999369) (lf 1135007172595253302) (lf 57728185999369) (lf 57728185999369)) (node (lf 57729259986953) (lf 8264925065921484406828) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906709733) (lf 9298240000213807661152) (lf 15906709733) (lf 15906709733))) (node (node (lf 83572078723204) (lf 3424599) (lf 101166210285606) (lf 83572078723204)) (node (lf 1466419) (lf 963886881576763476) (lf 1466419) (lf 1466419)) (node (lf 61028331806735) (lf 7379517380278345973806) (lf 61028331806735) (lf 61028331806735)) (node (lf 110016824881924623630630988) (lf 1130504671606538262) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 99516071190675) (lf 810731500307120152) (lf 8560181053094384680996) (lf 99516071190675)) (node (lf 9076653868811560468630) (lf 8264952076524132401176) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 134704470204565) (lf 918833285265195060) (lf 134704470204565) (lf 134704470204565)) (node (lf 1153054011731804368) (lf 1130534361642156102) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 12617678988) (lf 94563235029036) (lf 8781713142954398154832) (lf 12617678988)) (node (lf 4362575929) (lf 1008901980485435432) (lf 4362575929) (lf 4362575929)) (node (lf 1810525) (lf 8855355995265201438784) (lf 1810525) (lf 1810525)) (node (lf 1711436585663037532) (lf 8560036922513145774088) (lf 1711436585663037532) (lf 1711436585663037532)))) (node (node (node (lf 872488965) (lf 3277113) (lf 1107963581578280974) (lf 872488965)) (node (lf 59926403915789) (lf 1008913531800387648) (lf 59926403915789) (lf 59926403915789)) (node (lf 128107132035271) (lf 819749695416352812) (lf 128107132035271) (lf 128107132035271)) (node (lf 7986864231) (lf 1130537656016338952) (lf 7986864231) (lf 7986864231))) (node (node (lf 5167751181) (lf 3514795) (lf 108864805060676) (lf 5167751181)) (node (lf 93091568025198314593337364) (lf 1080987068958376032) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6510223439) (lf 7527172397661583638574) (lf 6510223439) (lf 6510223439)) (node (lf 139104127393965) (lf 16846323828) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1677910023) (lf 1008913529116033048) (lf 9002902921859335503928) (lf 1677910023)) (node (lf 4362543145) (lf 7896071238244798824472) (lf 4362543145) (lf 4362543145)) (node (lf 12617969311018801217558) (lf 9298167918430513791028) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 8389566517) (lf 17181925464) (lf 8389566517) (lf 8389566517))) (node (node (lf 1400995) (lf 864786790262095907) (lf 1400995) (lf 1400995)) (node (lf 1728707) (lf 954863182198259752) (lf 1728707) (lf 1728707)) (node (lf 2072797) (lf 9298239982621621616704) (lf 2072797) (lf 2072797)) (node (lf 3129454) (lf 9076689871766028861448) (lf 3129454) (lf 3129454)))) (node (node (node (lf 11074183301) (lf 3293509) (lf 7305739396888977145876) (lf 11074183301)) (node (lf 7449468967) (lf 1008916274136809539) (lf 7449468967) (lf 7449468967)) (node (lf 15772262603) (lf 7822320301741961707564) (lf 15772262603) (lf 15772262603)) (node (lf 9076870068535266164902) (lf 1130537656284774412) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 43433863536651) (lf 3285391) (lf 127557308317776) (lf 43433863536651)) (node (lf 9002857885867424759972) (lf 1008889885857480728) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 123159329734856) (lf 1080959575597367342) (lf 123159329734856) (lf 123159329734856)) (node (lf 132507192058031) (lf 1130512369261789222) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 819738705199775878) (lf 107215269134376) (lf 891820484265033796) (lf 819738705199775878)) (node (lf 1548467) (lf 963853888912998424) (lf 1548467) (lf 1548467)) (node (lf 53332287348809) (lf 9298059833138968330294) (lf 53332287348809) (lf 53332287348809)) (node (lf 7986896983) (lf 6789032397843495747592) (lf 7986896983) (lf 7986896983))) (node (node (lf 88858040197222780681601030) (lf 878301994975412276) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 117111747289221) (lf 963880277192015912) (lf 117111747289221) (lf 117111747289221)) (node (lf 140752589668560) (lf 9298167929425630068808) (lf 140752589668560) (lf 140752589668560)) (node (lf 3293443) (lf 1152999579327774732) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13355786375) (lf 3359055) (lf 9076626829067826954262) (lf 13355786375)) (node (lf 385069) (lf 1080976068271767619) (lf 385069) (lf 385069)) (node (lf 100344827939109294114897932) (lf 8265096202707324796972) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15906726091) (lf 1130538755930636302) (lf 15906726091) (lf 15906726091))) (node (node (lf 1225023080049508360) (lf 3473789) (lf 130857722298476) (lf 1225023080049508360)) (node (lf 101717107957911) (lf 6715398552731947221016) (lf 101717107957911) (lf 101717107957911)) (node (lf 1744981) (lf 8264961099116549947444) (lf 1744981) (lf 1744981)) (node (lf 7584194641) (lf 1130537659237564472) (lf 7584194641) (lf 7584194641))) (node (node (lf 48932092846089) (lf 138549404860456) (lf 1062958370959065158) (lf 48932092846089)) (node (lf 8389107757) (lf 864785690750451752) (lf 8389107757) (lf 8389107757)) (node (lf 103971162662587912732344344) (lf 8855401025763917086774) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 7986815065) (lf 107761266884616) (lf 7986815065) (lf 7986815065))) (node (node (lf 57727112241189) (lf 1080962877555081268) (lf 57727112241189) (lf 57727112241189)) (node (lf 127008023044231) (lf 1008922871206674472) (lf 127008023044231) (lf 127008023044231)) (node (lf 1925315) (lf 1080980466318344270) (lf 1925315) (lf 1925315)) (node (lf 3277077) (lf 82472901722126) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1597573) (lf 3309863) (lf 828740402667782158) (lf 1597573)) (node (lf 11611234443) (lf 918841539252813888) (lf 11611234443) (lf 11611234443)) (node (lf 57730333745221) (lf 7084360466799689891884) (lf 57730333745221) (lf 57730333745221)) (node (lf 16443613413) (lf 1130485978969063432) (lf 16443613413) (lf 16443613413))) (node (node (lf 109961364447366) (lf 3359067) (lf 130853024677926) (lf 109961364447366)) (node (lf 12148170899) (lf 1080980466318344259) (lf 12148170899) (lf 12148170899)) (node (lf 12322785372643846045710) (lf 7896026214343152943150) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 132507057873069) (lf 1130534358420930582) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 10268876933) (lf 878307490654584856) (lf 8560118003799113007142) (lf 10268876933)) (node (lf 3825655861) (lf 7379517368183718068248) (lf 3825655861) (lf 3825655861)) (node (lf 1098995421161226388) (lf 9298077846437966217268) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16577896691) (lf 138002668650576) (lf 16577896691) (lf 16577896691))) (node (node (lf 120958896734348) (lf 1008900885470511148) (lf 140753058463832) (lf 120958896734348)) (node (lf 1153027620231151800) (lf 864790088797028392) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 6241820749) (lf 1008911876090347584) (lf 6241820749) (lf 6241820749)) (node (lf 14020088509751603462204) (lf 7674674271766769500168) (lf 14020088509751603462204) (lf 14020088509751603462204)))) (node (node (node (lf 2483134469) (lf 3522875) (lf 9003083042754686468110) (lf 2483134469)) (node (lf 130303739076749) (lf 1135012670153392192) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912455598217) (lf 8855256905078282829868) (lf 114912455598217) (lf 114912455598217)) (node (lf 7986798631) (lf 1130485979237498892) (lf 7986798631) (lf 7986798631))) (node (node (lf 11610988677) (lf 3228003) (lf 130855037943876) (lf 11610988677)) (node (lf 134702591025331) (lf 1135039055815114819) (lf 134702591025331) (lf 134702591025331)) (node (lf 5436448841) (lf 8265042160611307880494) (lf 5436448841) (lf 5436448841)) (node (lf 9298240007368015970476) (lf 1130504672546062372) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 3691175955) (lf 1134996726496591896) (lf 9002947957855609290808) (lf 3691175955)) (node (lf 106115288719541) (lf 900803493592891416) (lf 106115288719541) (lf 106115288719541)) (node (lf 135804653068487) (lf 864791189248278582) (lf 135804653068487) (lf 135804653068487)) (node (lf 139104664576181) (lf 1130538761970434152) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 88255274378863047984037892) (lf 95662746484771) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 55531042086981) (lf 1135007169977434152) (lf 55531042086981) (lf 55531042086981)) (node (lf 53332555800657) (lf 9298077857433082495048) (lf 53332555800657) (lf 53332555800657)) (node (lf 141304224555201) (lf 1153035862943596552) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 1543577607) (lf 3227975) (lf 101165136543766) (lf 1543577607)) (node (lf 131403384971431) (lf 1135017065582231619) (lf 131403384971431) (lf 131403384971431)) (node (lf 59928551710789) (lf 9298059827641410191404) (lf 59928551710789) (lf 59928551710789)) (node (lf 7047028777) (lf 16845488142) (lf 7047028777) (lf 7047028777))) (node (node (lf 95667109314694) (lf 3375481) (lf 135253889826896) (lf 95667109314694)) (node (lf 9002857885867424645268) (lf 6641602569237720039448) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1728595) (lf 8855392014166615818286) (lf 1728595) (lf 1728595)) (node (lf 131957436268718) (lf 1130533259983028262) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 963870386017198214) (lf 112163272884264) (lf 1153030369411907652) (lf 963870386017198214)) (node (lf 1564843) (lf 7896161310237346398232) (lf 1564843) (lf 1564843)) (node (lf 48934106505241) (lf 8265060179407863906358) (lf 48934106505241) (lf 48934106505241)) (node (lf 7986896951) (lf 639585919782993928) (lf 7986896951) (lf 7986896951))) (node (node (lf 100617059360903) (lf 918833290969448500) (lf 100617059360903) (lf 100617059360903)) (node (lf 8412670170696942895236) (lf 112155421147176) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 827427) (lf 1008918473160114252) (lf 827427) (lf 827427)) (node (lf 3449251) (lf 91268860657676) (lf 3449251) (lf 3449251)))) (node (node (node (lf 11208417415) (lf 3211601) (lf 1107967979624792086) (lf 11208417415)) (node (lf 925743) (lf 1135019269370642508) (lf 925743) (lf 925743)) (node (lf 130306155323589) (lf 8855401020266358947884) (lf 130306155323589) (lf 130306155323589)) (node (lf 15772246187) (lf 1130494775867523092) (lf 15772246187) (lf 15772246187))) (node (node (lf 10134659219) (lf 3383707) (lf 134156391448686) (lf 10134659219)) (node (lf 101717107859607) (lf 783709903281045528) (lf 101717107859607) (lf 101717107859607)) (node (lf 64327135043605) (lf 7527136372163099492404) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507192107217) (lf 1130517868833275972) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10330573028832560971784) (lf 810742501865848876) (lf 140750776631366) (lf 10330573028832560971784)) (node (lf 16980123837) (lf 954857684640038952) (lf 16980123837) (lf 16980123837)) (node (lf 190221686292554) (lf 9298239977124063477814) (lf 190221686292554) (lf 190221686292554)) (node (lf 7852597305) (lf 127552476479496) (lf 7852597305) (lf 7852597305))) (node (node (lf 31338833174537) (lf 1135014320561684532) (lf 31338833174537) (lf 31338833174537)) (node (lf 8486466154191170060422) (lf 1080981565829988392) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8929278100447367282850) (lf 1135024762163740750) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3424537) (lf 90169483231246) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1597575) (lf 3375413) (lf 882783598196326414) (lf 1597575)) (node (lf 15771984011) (lf 954868685058244672) (lf 15771984011) (lf 15771984011)) (node (lf 48933703852041) (lf 7822230229749414133804) (lf 48933703852041) (lf 48933703852041)) (node (lf 16443547813) (lf 1130504670667014152) (lf 16443547813) (lf 16443547813))) (node (node (lf 9597722763) (lf 3490139) (lf 108863999754296) (lf 9597722763)) (node (lf 16308920467) (lf 1135023667417153620) (lf 16308920467) (lf 16308920467)) (node (lf 44535523156041) (lf 7379562416274619760686) (lf 44535523156041) (lf 44535523156041)) (node (lf 139104396091621) (lf 16845832248) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 117110136316053) (lf 918841536568459288) (lf 140748629147686) (lf 117110136316053)) (node (lf 3825655849) (lf 7896026202248525037592) (lf 3825655849) (lf 3825655849)) (node (lf 48934106587207) (lf 1135006070466002996) (lf 48934106587207) (lf 48934106587207)) (node (lf 16309182643) (lf 1130537660848177232) (lf 16309182643) (lf 16309182643))) (node (node (lf 2342926) (lf 1080958476085649452) (lf 140753863868504) (lf 2342926)) (node (lf 140750441906360) (lf 954862082686615592) (lf 140750441906360) (lf 140750441906360)) (node (lf 15101305037) (lf 8265096213702441074752) (lf 15101305037) (lf 15101305037)) (node (lf 141304224653501) (lf 7305793433487435923464) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 4630814725) (lf 3440961) (lf 6789077440436839301140) (lf 4630814725)) (node (lf 1062944631225090188) (lf 918844280247222339) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 936859236700815496) (lf 864785691690139692) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 15638257863) (lf 1130504670935449612) (lf 15638257863) (lf 15638257863))) (node (node (lf 918828891447050372) (lf 3211625) (lf 114362497499206) (lf 918828891447050372)) (node (lf 103916265447573) (lf 810731499300388888) (lf 103916265447573) (lf 103916265447573)) (node (lf 6510223433) (lf 7822338317239982850094) (lf 6510223433) (lf 6510223433)) (node (lf 7584211051) (lf 1130531060825522212) (lf 7584211051) (lf 7584211051))) (node (node (lf 84023517546404981246148614) (lf 107213926793256) (lf 1098979471933505592) (lf 84023517546404981246148614)) (node (lf 864792845495992472) (lf 8855337958876459368472) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1108007568553951382) (lf 8855301946572114755638) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1135041812513980628) (lf 140754334613612) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 125905692565637) (lf 954858784151855150) (lf 125905692565637) (lf 125905692565637)) (node (lf 97926090784102505085681668) (lf 954868679756480552) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 193520556802128) (lf 1080973869248528456) (lf 193520556802128) (lf 193520556802128)) (node (lf 141304157438144) (lf 9076842994153359736840) (lf 141304157438144) (lf 141304157438144)))) (node (node (node (lf 2617368583) (lf 3457353) (lf 135249997512726) (lf 2617368583)) (node (lf 131404458745999) (lf 112163272900684) (lf 131404458745999) (lf 131404458745999)) (node (lf 59928820162573) (lf 8265060173910305767468) (lf 59928820162573) (lf 59928820162573)) (node (lf 131957033582820) (lf 1130511268139532302) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 122893) (lf 3506553) (lf 15972810840) (lf 122893)) (node (lf 65424767508519) (lf 7527046284777389129752) (lf 65424767508519) (lf 65424767508519)) (node (lf 102158438002440724053245970) (lf 9298122879135705120814) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 62129856946281) (lf 140754334040102) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 31337759301653) (lf 116561319460904) (lf 1153035866970128452) (lf 31337759301653)) (node (lf 2056363) (lf 8855401009271242670104) (lf 2056363) (lf 2056363)) (node (lf 53332287332377) (lf 963870381587415094) (lf 53332287332377) (lf 53332287332377)) (node (lf 135805189939383) (lf 666607517547266056) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 819750800901554310) (lf 107214463942708) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 98531217821735768226848834) (lf 1080976068271767592) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1990885) (lf 8855392030659290234956) (lf 1990885) (lf 1990885)) (node (lf 3178761) (lf 135249326424076) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1122313) (lf 3342675) (lf 108862657576996) (lf 1122313)) (node (lf 532525) (lf 117660831105102) (lf 532525) (lf 532525)) (node (lf 8707854109071898132676) (lf 9298239971626505338924) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 68726792478797) (lf 137998642118676) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 14161207443) (lf 3506559) (lf 17181868148) (lf 14161207443)) (node (lf 135801968418967) (lf 8855220865286147522584) (lf 135801968418967) (lf 135801968418967)) (node (lf 102762974708232082422267924) (lf 8265006135112823734324) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 141303419347177) (lf 1130534361507938372) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 101715094446217) (lf 864785690951942188) (lf 1044949469739286608) (lf 101715094446217)) (node (lf 1548461) (lf 1135001672419213352) (lf 1548461) (lf 1548461)) (node (lf 2056413) (lf 7896107289032050409536) (lf 2056413) (lf 2056413)) (node (lf 1693418338862825528) (lf 17180983304) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 2751766537) (lf 954863182198366262) (lf 2751766537) (lf 2751766537)) (node (lf 48933166964805) (lf 1135039055815114792) (lf 48933166964805) (lf 48933166964805)) (node (lf 7047258181) (lf 8855401042256591503444) (lf 7047258181) (lf 7047258181)) (node (lf 3408159) (lf 108861181181966) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1335443) (lf 3359031) (lf 936826793724870670) (lf 1335443)) (node (lf 4094009381) (lf 963875884313002048) (lf 4094009381) (lf 4094009381)) (node (lf 99135754527523827993837576) (lf 9297969755648862617644) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 7449944167) (lf 137997836812296) (lf 7449944167) (lf 7449944167))) (node (node (lf 13624270987) (lf 3408225) (lf 130854232637496) (lf 13624270987)) (node (lf 64325255864357) (lf 1135024762163740739) (lf 64325255864357) (lf 64325255864357)) (node (lf 53331750412361) (lf 7896071250339426730030) (lf 53331750412361) (lf 53331750412361)) (node (lf 139104396091565) (lf 2056280) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 117110136283269) (lf 954870333587488792) (lf 891813887195267128) (lf 117110136283269)) (node (lf 4362543157) (lf 7379562404179991855128) (lf 4362543157) (lf 4362543157)) (node (lf 65426781003847) (lf 9298113875234985246772) (lf 65426781003847) (lf 65426781003847)) (node (lf 68727329415253) (lf 138004547862616) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 352291) (lf 1135014320024813612) (lf 352291) (lf 352291)) (node (lf 680003) (lf 1135006070465789992) (lf 680003) (lf 680003)) (node (lf 16980353237) (lf 8855401031261475225664) (lf 16980353237) (lf 16980353237)) (node (lf 9445872513899808129212) (lf 1153029265873731592) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 13221568645) (lf 3178821) (lf 9932832788) (lf 13221568645)) (node (lf 1433647) (lf 954873077803057219) (lf 1433647) (lf 1433647)) (node (lf 1044949476249731208) (lf 8855301941074556616748) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16040911015) (lf 137998105247756) (lf 16040911015) (lf 16040911015))) (node (node (lf 385039) (lf 3244397) (lf 130855172161606) (lf 385039)) (node (lf 103915996881045) (lf 918817891967893528) (lf 103915996881045) (lf 103915996881045)) (node (lf 132505178579145) (lf 9298077843139431333934) (lf 132505178579145) (lf 132505178579145)) (node (lf 7449960527) (lf 1130538757407031332) (lf 7449960527) (lf 7449960527))) (node (node (lf 118207768879239) (lf 107214463729704) (lf 9003074058645175894072) (lf 118207768879239)) (node (lf 105565532897432) (lf 8265060162915189489688) (lf 105565532897432) (lf 105565532897432)) (node (lf 53332287348821) (lf 7822320307239519846454) (lf 53332287348821) (lf 53332287348821)) (node (lf 9298262528114529304756) (lf 140754334679156) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1026919682161262724) (lf 1080959579020197934) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 117111747322053) (lf 1135012667535654952) (lf 117111747322053) (lf 117111747322053)) (node (lf 1153045214564942032) (lf 9298113886230101524552) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3187075) (lf 6789041407241773760524) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4765048839) (lf 3391821) (lf 9076545764274534137878) (lf 4765048839)) (node (lf 1071961176664260750) (lf 1008918477656555596) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 100344827939109294114947140) (lf 1008900880974069804) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 131957033566408) (lf 1130531059349127182) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 106505) (lf 3375485) (lf 130857453863016) (lf 106505)) (node (lf 11437233557518980268054) (lf 8264916047727113371672) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 16309215443) (lf 7084369478396991160372) (lf 16309215443) (lf 16309215443)) (node (lf 7584211049) (lf 138001058037816) (lf 7584211049) (lf 7584211049))) (node (node (lf 48932092846103) (lf 123151745310760) (lf 8560226107782356140102) (lf 48932092846103)) (node (lf 4362575917) (lf 9298239960631389061144) (lf 4362575917) (lf 4362575917)) (node (lf 6510288969) (lf 8265096208204882935862) (lf 6510288969) (lf 6510288969)) (node (lf 135805122822326) (lf 675614716802023432) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 8486322024707295297670) (lf 963869282075697204) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 98531217821735768159698950) (lf 123151745400872) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1990887) (lf 9298122895628379537484) (lf 1990887) (lf 1990887)) (node (lf 3457291) (lf 7674728317161321299980) (lf 3457291) (lf 3457291)))) (node (node (node (lf 40134926082057) (lf 3490133) (lf 130852890460196) (lf 40134926082057)) (node (lf 7583834153) (lf 131954482479182) (lf 7583834153) (lf 7583834153)) (node (lf 8707854107422429315212) (lf 7822230230848925761582) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129722466349) (lf 1130537656821645332) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 29138736029701) (lf 774708756306296856) (lf 9002758795676143108132) (lf 29138736029701)) (node (lf 9076653869361651925158) (lf 7379508360984463310872) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 117112149942421) (lf 7822320306140008218676) (lf 117112149942421) (lf 117112149942421)) (node (lf 9445818464107210014928) (lf 1130517868967493702) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 101165338640520) (lf 918828892922937388) (lf 8707908152260916215888) (lf 101165338640520)) (node (lf 12953575599) (lf 918829986595848232) (lf 12953575599) (lf 12953575599)) (node (lf 1728715) (lf 918839882334961728) (lf 1728715) (lf 1728715)) (node (lf 2072827) (lf 9002749773083725561864) (lf 2072827) (lf 2072827))) (node (node (lf 57727112224777) (lf 1008906378532118582) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729796874311) (lf 7527055302971760164908) (lf 57729796874311) (lf 57729796874311)) (node (lf 7315693605) (lf 9298239993616737894484) (lf 7315693605) (lf 7315693605)) (node (lf 3522847) (lf 129751902421006) (lf 3522847) (lf 3522847)))))) (node (node (node (node (node (lf 1138821) (lf 3162407) (lf 8781388847497343172622) (lf 1138821)) (node (lf 1400875) (lf 900825483422752832) (lf 1400875) (lf 1400875)) (node (lf 48933703852101) (lf 8855220876281263800364) (lf 48933703852101) (lf 48933703852101)) (node (lf 16443580645) (lf 1130480481410842632) (lf 16443580645) (lf 16443580645))) (node (node (lf 900803497552822404) (lf 3473751) (lf 114360350015526) (lf 900803497552822404)) (node (lf 3691421747) (lf 1008922871206674499) (lf 3691421747) (lf 3691421747)) (node (lf 61028197556239) (lf 7527091332868290822190) (lf 61028197556239) (lf 61028197556239)) (node (lf 110016382146554406048989228) (lf 1130512368188047382) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 117108257235091) (lf 878300893584719896) (lf 1098968476817227812) (lf 117108257235091)) (node (lf 1515577) (lf 8855247886883911794712) (lf 1515577) (lf 1515577)) (node (lf 1098999269653364932) (lf 7822338320538517733428) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1153054011597586640) (lf 1130537660177088582) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 14765162636) (lf 107213927071788) (lf 9076897076931306881104) (lf 14765162636)) (node (lf 175926223011896) (lf 1080959575597105192) (lf 175926223011896) (lf 175926223011896)) (node (lf 6510321749) (lf 9298077853035035983936) (lf 6510321749) (lf 6510321749)) (node (lf 1711436585663037500) (lf 9002758780282980319240) (lf 1711436585663037500) (lf 1711436585663037500)))) (node (node (node (lf 1409359877) (lf 3359035) (lf 140747018534926) (lf 1409359877)) (node (lf 95119232770189) (lf 1080969474624847936) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912455614601) (lf 7822239236948668891180) (lf 114912455614601) (lf 114912455614601)) (node (lf 7449927751) (lf 1130538755527983112) (lf 7449927751) (lf 7449927751))) (node (node (lf 11610988683) (lf 3539297) (lf 114362363281476) (lf 11610988683)) (node (lf 93091568025198314593222676) (lf 1135030259721961539) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 7583965263) (lf 900815588220796974) (lf 7583965263) (lf 7583965263)) (node (lf 9298240007368016167116) (lf 16846340214) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 3691192343) (lf 1080947480969109528) (lf 9076689898154307928120) (lf 3691192343)) (node (lf 4362543129) (lf 8265006119719660945432) (lf 4362543129) (lf 4362543129)) (node (lf 12618104419557713788950) (lf 9298239976024551850036) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 7852433461) (lf 1130533264412213352) (lf 7852433461) (lf 7852433461))) (node (node (lf 1466531) (lf 864786796906020910) (lf 1466531) (lf 1466531)) (node (lf 1613893) (lf 963870381587218472) (lf 1613893) (lf 1613893)) (node (lf 15101321431) (lf 918844280381472840) (lf 15101321431) (lf 15101321431)) (node (lf 25636552814) (lf 1153030365385375752) (lf 25636552814) (lf 25636552814)))) (node (node (node (lf 13221666949) (lf 3342661) (lf 891794095985967124) (lf 13221666949)) (node (lf 7449468943) (lf 1080973872671359048) (lf 7449468943) (lf 7449468943)) (node (lf 13758980235) (lf 7896107278036934131756) (lf 13758980235) (lf 13758980235)) (node (lf 1908841) (lf 1130538755796418572) (lf 1908841) (lf 1908841))) (node (node (lf 5301985295) (lf 3309935) (lf 129756331606096) (lf 5301985295)) (node (lf 9002857885867424759956) (lf 1080947480969150488) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 131955422757064) (lf 1135002771931119662) (lf 131955422757064) (lf 131955422757064)) (node (lf 131957436268774) (lf 1130517866820010022) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 963853893275631750) (lf 109955994943523) (lf 8560181070686570725444) (lf 963853893275631750)) (node (lf 1548459) (lf 1008889885857792024) (lf 1548459) (lf 1548459)) (node (lf 6510288983) (lf 918834384776822838) (lf 6510288983) (lf 6510288983)) (node (lf 974935) (lf 7674476113383164837896) (lf 974935) (lf 974935))) (node (node (lf 88859811084653856798556166) (lf 864790095440904244) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8412670172896167502018) (lf 1008916274136809512) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 140752589652176) (lf 9298239987019668127816) (lf 140752589652176) (lf 140752589652176)) (node (lf 3326211) (lf 7674521151578461880332) (lf 3326211) (lf 3326211)))) (node (node (node (lf 10134610055) (lf 3408207) (lf 891795195497594902) (lf 10134610055)) (node (lf 4362461225) (lf 1080976073842098252) (lf 4362461225) (lf 4362461225)) (node (lf 114912724082829) (lf 8855392013067104190508) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906726059) (lf 140754333843470) (lf 15906726059) (lf 15906726059))) (node (node (lf 1543675923) (lf 3506557) (lf 134156257230956) (lf 1543675923)) (node (lf 135802102669491) (lf 7084333434206809341976) (lf 135802102669491) (lf 135802102669491)) (node (lf 64327403610181) (lf 8855256909476329340980) (lf 64327403610181) (lf 64327403610181)) (node (lf 7584161873) (lf 1130538758749208632) (lf 7584161873) (lf 7584161873))) (node (node (lf 10330428896601853558792) (lf 138551552344104) (lf 1071965570348023878) (lf 10330428896601853558792)) (node (lf 12953559221) (lf 900814488306286632) (lf 12953559221) (lf 12953559221)) (node (lf 761939) (lf 9298122883533751631926) (lf 761939) (lf 761939)) (node (lf 7986815033) (lf 108860778528776) (lf 7986815033) (lf 7986815033))) (node (node (lf 3825541159) (lf 1080962874132160564) (lf 3825541159) (lf 3825541159)) (node (lf 1035945575462789314) (lf 1080980466318344232) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1925283) (lf 1135023662652096590) (lf 1925283) (lf 1925283)) (node (lf 3162391) (lf 7674521152677973508110) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 1138823) (lf 3326247) (lf 8560117990604973473806) (lf 1138823)) (node (lf 15772000427) (lf 105564055650368) (lf 15772000427) (lf 15772000427)) (node (lf 48933166948361) (lf 7379508371979579588652) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906676933) (lf 16845438984) (lf 15906676933) (lf 15906676933))) (node (node (lf 109961364447364) (lf 3391835) (lf 134151559610406) (lf 109961364447364)) (node (lf 16308936883) (lf 1080980471888609364) (lf 16308936883) (lf 16308936883)) (node (lf 12322920481182758551566) (lf 8264961095818015064110) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 139104127639757) (lf 1130537656955863062) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 12147957909) (lf 900803493190197272) (lf 891803991590617126) (lf 12147957909)) (node (lf 35737953558553) (lf 7527091320773662916632) (lf 35737953558553) (lf 35737953558553)) (node (lf 9003002017000365523092) (lf 954862082686828596) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16443662515) (lf 1130531063778312272) (lf 16443662515) (lf 16443662515))) (node (node (lf 19193315342) (lf 1008900880973979692) (lf 1099008059235991640) (lf 19193315342)) (node (lf 1153027620231151800) (lf 900818886352863272) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 8389369941) (lf 1080969471202017344) (lf 8389369941) (lf 8389369941)) (node (lf 141304224719085) (lf 828737104132898824) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 4630618117) (lf 3350935) (lf 1153052356020912142) (lf 4630618117)) (node (lf 130304812884109) (lf 1135012667535679552) (lf 130304812884109) (lf 130304812884109)) (node (lf 128106595131529) (lf 9297978762848117375020) (lf 128106595131529) (lf 128106595131529)) (node (lf 6912794663) (lf 16845471756) (lf 6912794663) (lf 6912794663))) (node (node (lf 13758472325) (lf 3260771) (lf 134153572876356) (lf 13758472325)) (node (lf 99517816152213) (lf 1135039060579942512) (lf 99517816152213) (lf 99517816152213)) (node (lf 62128917192781) (lf 8855337970971087274030) (lf 62128917192781) (lf 62128917192781)) (node (lf 9298226494919463764140) (lf 1130511269615927332) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 47832446984211) (lf 1134990677303123992) (lf 9076734934150581715000) (lf 47832446984211)) (node (lf 101717107974297) (lf 7822320290746845429784) (lf 101717107974297) (lf 101717107974297)) (node (lf 135804116066455) (lf 7822284278442500816950) (lf 135804116066455) (lf 135804116066455)) (node (lf 139104664461525) (lf 140754334580840) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 88255274414891845003001860) (lf 95668451000366) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 46734412128261) (lf 900825483422728232) (lf 46734412128261) (lf 46734412128261)) (node (lf 1585320401323098192) (lf 954873077803106376) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 141303419248833) (lf 1044909887320686600) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 2617319431) (lf 3293511) (lf 108861718052886) (lf 2617319431)) (node (lf 131403384971407) (lf 1135017070347386952) (lf 131403384971407) (lf 131403384971407)) (node (lf 42336231399437) (lf 918828887218683948) (lf 42336231399437) (lf 42336231399437)) (node (lf 108807456308923179341512744) (lf 1130493675953225742) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 11678113930) (lf 3408249) (lf 17181573200) (lf 11678113930)) (node (lf 1499191) (lf 6715389545532692463640) (lf 1499191) (lf 1499191)) (node (lf 5839167571) (lf 9298113871936450363438) (lf 5839167571) (lf 5839167571)) (node (lf 131957436235950) (lf 1130534359494672422) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 963870385950048390) (lf 5234819107) (lf 936856480538820676) (lf 963870385950048390)) (node (lf 2056383) (lf 8855392002071987912728) (lf 2056383) (lf 2056383)) (node (lf 5973401625) (lf 8855355989767643299894) (lf 5973401625) (lf 5973401625)) (node (lf 7986798679) (lf 1152999579059339272) (lf 7986798679) (lf 7986798679))) (node (node (lf 127005875364007) (lf 918833285130903604) (lf 127005875364007) (lf 127005875364007)) (node (lf 8412670172895966150788) (lf 954875276826345512) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 106994141370981130044981282) (lf 1080976068271784012) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3482023) (lf 101164465455116) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13355901063) (lf 3244369) (lf 1153056754604359702) (lf 13355901063)) (node (lf 4362444841) (lf 116553870327875) (lf 4362444841) (lf 4362444841)) (node (lf 114912724033677) (lf 9298122878036193493036) (lf 114912724033677) (lf 114912724033677)) (node (lf 9224444023324234301610) (lf 1130504671472320532) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 12013707411) (lf 3408255) (lf 135255903092846) (lf 12013707411)) (node (lf 135802102669479) (lf 7822203197156533583896) (lf 135802102669479) (lf 135802102669479)) (node (lf 102762974726248130400632900) (lf 864790089736650804) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 141303419363561) (lf 138001863344196) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 84122774184073) (lf 819749701120606252) (lf 8781695123058330501190) (lf 84122774184073)) (node (lf 12685058221) (lf 963864884028997672) (lf 12685058221) (lf 12685058221)) (node (lf 1827037) (lf 7527172407557188288576) (lf 1827037) (lf 1827037)) (node (lf 7852466233) (lf 129751499767816) (lf 7852466233) (lf 7852466233))) (node (node (lf 57728185999399) (lf 864791194952532022) (lf 57728185999399) (lf 57728185999399)) (node (lf 1035945575395639430) (lf 1135024762163740712) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1876069) (lf 1080987063388209230) (lf 1876069) (lf 1876069)) (node (lf 3490073) (lf 91268994875406) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1204363) (lf 3391797) (lf 7674737325460087685134) (lf 1204363)) (node (lf 8633859947400709554314) (lf 954868679756505152) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57729796874249) (lf 7896017206044386557996) (lf 57729796874249) (lf 57729796874249)) (node (lf 15369543845) (lf 1130511267736879112) (lf 15369543845) (lf 15369543845))) (node (node (lf 11476770955) (lf 3539291) (lf 114361557975096) (lf 11476770955)) (node (lf 8929043885775664726162) (lf 1008923970718318659) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 53331750412365) (lf 7527136368864564609070) (lf 53331750412365) (lf 53331750412365)) (node (lf 132507057823949) (lf 16845930564) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 12147925125) (lf 83568118751256) (lf 1153049059096592422) (lf 12147925125)) (node (lf 3825655833) (lf 8264961083723387158552) (lf 3825655833) (lf 3825655833)) (node (lf 65426915254343) (lf 7896161325630509187124) (lf 65426915254343) (lf 65426915254343)) (node (lf 9224480056519836713138) (lf 1130538760359821392) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 19193315342) (lf 1080971124496269356) (lf 1153052362060709992) (lf 19193315342)) (node (lf 565315) (lf 963869282075574312) (lf 565315) (lf 565315)) (node (lf 16980386013) (lf 8855392024062220468288) (lf 16980386013) (lf 16980386013)) (node (lf 9445872513900345131228) (lf 7674728314962298044424) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 9463472261) (lf 3506497) (lf 675621313871790100) (lf 9463472261)) (node (lf 1062952877763674252) (lf 918844288233209928) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 8560226109437932765320) (lf 7822284272944942678060) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15638257831) (lf 1130511268005314572) (lf 15638257831) (lf 15638257831))) (node (node (lf 1171471) (lf 3228009) (lf 13288276038) (lf 1171471)) (node (lf 101716973625493) (lf 819738698689347608) (lf 101716973625493) (lf 101716973625493)) (node (lf 7584096337) (lf 7896125293534955274286) (lf 7584096337) (lf 7584096337)) (node (lf 7584211047) (lf 1130533259848810532) (lf 7584211047) (lf 7584211047))) (node (node (lf 100615582834835) (lf 95668450738216) (lf 1107986671322464312) (lf 100615582834835)) (node (lf 105565532897460) (lf 918817892102406168) (lf 105565532897460) (lf 105565532897460)) (node (lf 1108003719927611542) (lf 9298023804341949300790) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1135041812513980596) (lf 1130537662861443182) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 810742502000967812) (lf 954870335063883822) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 97926681079912863791333380) (lf 963875879145439272) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 193520556769360) (lf 1135017065582280776) (lf 193520556769360) (lf 193520556769360)) (node (lf 1157563658807279808) (lf 1153049057083326472) (lf 1157563658807279808) (lf 1157563658807279808)))) (node (node (node (lf 4764852231) (lf 3490121) (lf 17181098006) (lf 4764852231)) (node (lf 855780147877691534) (lf 954875276826345539) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 59929625468997) (lf 8855355984270085161004) (lf 59929625468997) (lf 59929625468997)) (node (lf 1080992019110461640) (lf 1130512367651176462) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 122889) (lf 3539321) (lf 16375513176) (lf 122889)) (node (lf 65424767508503) (lf 774702704026288152) (lf 65424767508503) (lf 65424767508503)) (node (lf 14430150867) (lf 8855446057362144362542) (lf 14430150867) (lf 14430150867)) (node (lf 62129856946257) (lf 1130511270958104632) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 48929945346069) (lf 117653516083240) (lf 1044942872669519940) (lf 48929945346069)) (node (lf 1126004373065187498) (lf 9298122867041077215256) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 5973385289) (lf 1008906378532208694) (lf 5973385289) (lf 5973385289)) (node (lf 135805928259798) (lf 82472499068936) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 1035927981531652258) (lf 954862087988478004) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 98530627489893313900199942) (lf 1135019264605519912) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1876163) (lf 9298113888429124780108) (lf 1876163) (lf 1876163)) (node (lf 3211529) (lf 17181016076) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2751668233) (lf 3375445) (lf 114360215797796) (lf 2751668233)) (node (lf 7583834157) (lf 123151745400899) (lf 7583834157) (lf 7583834157)) (node (lf 8117504253868195217548) (lf 7084360467899201519662) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 68726792478765) (lf 1130531059751780372) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 945853788350218387) (lf 3539327) (lf 17181884534) (lf 945853788350218387)) (node (lf 135802505322663) (lf 9297942723055982067736) (lf 135802505322663) (lf 135802505322663)) (node (lf 102762974726246480931749908) (lf 8855301945472603127860) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 132507057856721) (lf 1130537660042870852) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 828746454143238280) (lf 878307491996762156) (lf 1062963868517204048) (lf 828746454143238280)) (node (lf 16980091053) (lf 819750793317302312) (lf 16980091053) (lf 16980091053)) (node (lf 1827027) (lf 8265042170506912530496) (lf 1827027) (lf 1827027)) (node (lf 1693418338862694456) (lf 6125057697579801018376) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 7046766629) (lf 954870335600754742) (lf 7046766629) (lf 7046766629)) (node (lf 57729259987013) (lf 6641611587432091074604) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047258149) (lf 9298122900026426048596) (lf 7047258149) (lf 7047258149)) (node (lf 3440927) (lf 114358739402766) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1597587) (lf 3408183) (lf 1153035863346249742) (lf 1597587)) (node (lf 3020201997) (lf 963875879145463872) (lf 3020201997) (lf 3020201997)) (node (lf 114912455614661) (lf 7084369473998944649260) (lf 114912455614661) (lf 114912455614661)) (node (lf 7986815079) (lf 1130531058946473992) (lf 7986815079) (lf 7986815079))) (node (node (lf 13624500363) (lf 3440993) (lf 134152767569976) (lf 13624500363)) (node (lf 64325255864341) (lf 1135024766928781398) (lf 64325255864341) (lf 64325255864341)) (node (lf 62127843434569) (lf 8265006131814288850990) (lf 62127843434569) (lf 62127843434569)) (node (lf 132507057627309) (lf 16846225512) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 7822230218758660702340) (lf 963853888912908312) (lf 8560181064089500958776) (lf 7822230218758660702340)) (node (lf 31339638497305) (lf 7527136356769936703512) (lf 31339638497305) (lf 31339638497305)) (node (lf 65426781003799) (lf 8265105214304626065460) (lf 65426781003799) (lf 65426781003799)) (node (lf 64329148440629) (lf 138004682096728) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 417827) (lf 810743601377476654) (lf 417827) (lf 417827)) (node (lf 1614019) (lf 864791188308672552) (lf 1614019) (lf 1614019)) (node (lf 1810645) (lf 9298122889031309770816) (lf 1810645) (lf 1810645)) (node (lf 9335178535360133824700) (lf 7674737322161552801800) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 10000375941) (lf 3195205) (lf 134150351650836) (lf 10000375941)) (node (lf 3154468903) (lf 954873085252239432) (lf 3154468903) (lf 3154468903)) (node (lf 5302231115) (lf 9298023798844391161900) (lf 5302231115) (lf 5302231115)) (node (lf 16577781959) (lf 1130531059214909452) (lf 16577781959) (lf 16577781959))) (node (node (lf 647183) (lf 3309933) (lf 135253218738246) (lf 647183)) (node (lf 134702859460757) (lf 83568118530072) (lf 134702859460757) (lf 134702859460757)) (node (lf 132506252353741) (lf 954858784151945262) (lf 132506252353741) (lf 132506252353741)) (node (lf 7449731119) (lf 140754334023716) (lf 7449731119) (lf 7449731119))) (node (node (lf 118209782161559) (lf 100066497314856) (lf 9076897063737167347768) (lf 118209782161559)) (node (lf 105565532881048) (lf 8855355973274968883224) (lf 105565532881048) (lf 105565532881048)) (node (lf 48934106603593) (lf 7896107283534492270646) (lf 48934106603593) (lf 48934106603593)) (node (lf 1135041811574325428) (lf 140754334695542) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 8412526040113556504708) (lf 1135002774548742190) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125908377215173) (lf 918844280247222312) (lf 125908377215173) (lf 125908377215173)) (node (lf 123709958095056) (lf 8855401035659521736776) (lf 123709958095056) (lf 123709958095056)) (node (lf 3195139) (lf 7305550241306580729868) (lf 3195139) (lf 3195139)))) (node (node (node (lf 9597689991) (lf 3457357) (lf 7305739397988488773654) (lf 9597689991)) (node (lf 1071961176664227982) (lf 1008918473160097859) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 100344237589254090412032012) (lf 1080958476085739564) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7449976939) (lf 1130533258372415502) (lf 7449976939) (lf 7449976939))) (node (node (lf 5435924489) (lf 3391869) (lf 134155988795496) (lf 5435924489)) (node (lf 11437512781245968695334) (lf 8855211858086892765208) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 14430134419) (lf 7379517383576880857140) (lf 14430134419) (lf 14430134419)) (node (lf 7584211025) (lf 1130531062167699512) (lf 7584211025) (lf 7584211025))) (node (node (lf 31337759285257) (lf 123158389325864) (lf 8707800060372300988486) (lf 31337759285257)) (node (lf 8389140541) (lf 783720896249823272) (lf 8389140541) (lf 8389140541)) (node (lf 53332287234073) (lf 8855392018564662329398) (lf 53332287234073) (lf 53332287234073)) (node (lf 7986913385) (lf 90169080578056) (lf 7986913385) (lf 7986913385))) (node (node (lf 2751782949) (lf 963877534721294388) (lf 2751782949) (lf 2751782949)) (node (lf 127008023060679) (lf 131948912164904) (lf 127008023060679) (lf 127008023060679)) (node (lf 1892547) (lf 8855446073854818779212) (lf 1892547) (lf 1892547)) (node (lf 3457297) (lf 7674737324360576057356) (lf 3457297) (lf 3457297)))) (node (node (node (lf 79791760605869319544422404) (lf 3539285) (lf 134151425392676) (lf 79791760605869319544422404)) (node (lf 925737) (lf 138546787237955) (lf 925737) (lf 925737)) (node (lf 8707854109071898083468) (lf 7896017207143898185774) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 68726792429645) (lf 1130538756333289492) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 46732801155093) (lf 878296495538143256) (lf 7305739405685070168100) (lf 46732801155093)) (node (lf 9076653869361651925142) (lf 7527082313574408159256) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 134704470319253) (lf 8265042163909842763828) (lf 134704470319253) (lf 134704470319253)) (node (lf 1153054011731837160) (lf 138001997561926) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 101165338624136) (lf 918828887084392492) (lf 8781695128555888640080) (lf 101165338624136)) (node (lf 12819292335) (lf 95662746484776) (lf 12819292335) (lf 12819292335)) (node (lf 2056403) (lf 7822338327135587500096) (lf 2056403) (lf 2056403)) (node (lf 2056435) (lf 1153011673687425032) (lf 2056435) (lf 2056435))) (node (node (lf 3825541129) (lf 1008913531129298998) (lf 3825541129) (lf 3825541129)) (node (lf 44535120453641) (lf 783720898397323308) (lf 44535120453641) (lf 44535120453641)) (node (lf 7852564549) (lf 8855446079352376918102) (lf 7852564549) (lf 7852564549)) (node (lf 3178789) (lf 130851414065166) (lf 3178789) (lf 3178789)))))))
set_option maxRecDepth 524288 in
private def p37791 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3662984c7b30b89460607b8020a2f713f42c150298e1a1cda810c70d0c261cda175c5970f650b9e17582e706ad40461bf82faa01b4084806500f81da051a806d00d201e1dac8085021a0421dc43b69022a04340843b79028a25b129c25b84b31b9944ae896918122ea1dbc89541ad833200b411281aca25b44b48bd876d225144b63b8876b22594c1e3869202a60b03b408f5303812a0322980c09501691d763be87b48eb71d6c2ee875ca5ff09e456e52fd8d4a1ec297dc10b25e54be61be9246a5ef16642df45c7869a08ca2e2c5c70ade1712416c8f7068220ec416482191a620828c3c749230d4bd61cf8613079e167c2828188a5e7167c0c452f18ba21b22977c7590eae0be429952ed85e214ca975c09501954ba60d2820d00414b9e31886c6a5cb0b540e452e386fa0e2a970c0130bd94b7e31783d987320f6289fd13f23271db43b59136a27f44fc3b89192a5bb18ec36352db873201741ed52d985160d5a898c7630ec244c296bc1a30c7a17b296ac6cf0fa94b4e31e806303b14ae631e92b890032004968c8db0fad20464658810a59f193c0e392cd8d9e22ca424c84911b21f52475c8eb11da21da7c4c1eb04063e22965c75f1d494b263af8f16a58f105c1fe8e18a58b082c12b52c39dca0a6c73e52c18e4639f295fc4ef11c621ee469887aa57b00f41e652bb8ebe432a95cc6eb0d8d4ade2f6877f0e22160a46fc6310ca9234618b83271a511f2e46f87cb113a16ca3e6c7cd11a14ad61af8786a567162c3c243b7872e0eda1eac39907a94ac63ff92af91b22122956d2ad2116077c83d52ad83ee07ac83852a9833206b28e2c2570d950ab6375860d0f1e1aa435387b30f620da42ca92a90b7e08ac2bd86cd240e47148fd8737055a0d5a955c3970bea10241db52a98f660da43669207238a47ec1058737057208c2953c20b01360322952d2a501c203547fb52a59f76036c7e852a38e661e6a950c43f0b12117a94fc12703254a760638194a5371cbc39585eca5331d1c3d0529786ca1a0c3c544659146229441b446188c215a42325295910a1fda3cec5a10f390e563be879b0f3a1c3430685ec8727068401d8615057206f2047c39506860e4a046c08f000a0232949c04707914a4600b801101951f063eb87bf80061f043df46698cd21122947c09908ce02d2946c5b525171e94944d1af11354a1e44f87ed91a61fb2942c609078d4a0e0d182ed03b54a062fb81aca4ff026c12580c8a4fb181c32a527b85260d5a815c28b05f9409693d902b204a1dc4809527ba4f640843b3900ca4f71da43b2900e904b2314412527989ae160a93bc42124d549d61058230a4e739842c152718c2e01241e5484591322112937c8db100149b6212926b8c6a499a934c0ef06ad201602282c1023d1f263e48804a453027406547f3a4521fca1f4c3a107d1499e1d083eaa4cb18ec3218258a4c7068c931525b8742496a3e8c7fd0b6a1f44453526383b618dc3218438a49b49343f952618d66097292fc48d239b1f3c3fc4869a39a21a292ec6630d8d496e32183eaa4b319040ed41dd8346077292bc0f3028949560768144a4a712ec2df52518b32468a927c375233d4936476889aa497046408580208227041c0898020a493178c39b5247841609728cfc59f233d49162cd8508a48718fc1f7c3a107dd490691585b4a47f0e8432183eea47b068c32181dca4770dac1c852398b2a12ec23b523786da0e42432c8ed10c91f9646287e4917b232c45e52358e1a1cd240dc7d1103548ce3be879ca463236c41f522f8c86076a916c8bd11962102440c8ed11011f3e3e78868a45746fc44e522991da2372444c8a5111122163e68884a44f168c912c36b0315488e4228899100548861b491f0911720fc46d888aa34b168c8d2521d8b4a487290fc83f11b622d290ec3790315486e39283630f11484e25f84bb0b2a484a90cc36b0715485e33186a8a42b46bc3d15213a426469462582711791484e13f8279234a2d9a908c20b04b1483e3198652a41b1d24879520b8ba21d6232ec65d0ed61db484c465da1361dbc868465b8cb6174432e5209a13e435c3b890dea40f17742f186c6a40b17442e986c6a40718e43ac5201823a0f1428851ff8f4647f68d788dca3f70da41c551f9866646b28fbc30506a209828fac0af031547ce0d281a706ad47be8f78386a3e3082c11b51efa34e1e928f6c275189547ae3b18761213147a63be83770d4a1e7a8f3c7610ebe43428f2d1db070d205e4708816a3c70e8c1d28582a3c3150426784f2a3bf0a2c8eec20b06de0d5a8edd1bf10654766193831d15f9475e1b8810f031147560c5818706e2047a8e9c28705c1474608a817ea36f181c32948078c260f32367c8d9100d1b3636685db0d9d034605f91b6819f033c00780d0a39f09e461848398fa220e2454c26d19291ef63de88a90b9d473646488f2a39704ec0be51c984ca312a8e3c6b90f4947161be87b2a38703b401051c189ae142a8dfc8e111bd46f602f80caa37720c48dcc8ed0fe546de35c91b58f4a46ce0ca91b191ea1fee45287faa35f23b447547d391d623cc3e987cf11ba21a43c58569091d46b61b3838aa3570dbc11951a98b9e22cc46c88a8a34f23ac4768830a34b02cc8d1c375031546862f185d306f216940c4919f0f3e043c39d519f822206228cec44508e9) (ReplayFast.packedGroup 6 0x18f40ec43ed8c860fb2476c63507d91f9e0ab87e691c3190497748d3809e4b52465c623259d23262f893ae918b189c9a042ad8cc60ab2458c7812341197632e9208915f0e7c9de48ad8db24e32452c04f2685173602c85cc914701749c34899870641ea44bc75f226122560cc928091271df49514891892e4a82447c59b240122362d191f4835f06640d743b3872e0eca1dac39707690eee1cb83ba8397066c0e541c5833607121edc39907b5071e0cd81c687af0e641eb43dd87320f7241dc40d265103ae41d80ea8ffb20ec3fe47f190761fc23f0c83b0fc120a6452882890fb22944514861914a21f242bc8a510c120be45288568fdf22943f747c7905e1f1a3edc82f0fb51f8e44c87e28887226422147c591321f12427c899109d024e464809290bf232442f4855919221523efc8c90fbd206646988189027238440947c391c21f0a42ec8e110b920ae476882a903b23b440e47dd918a1f72144c8c5051121be465886e8b9f22c42e74875915e173a439c8ad0b9d15b644b856c90e322442b64859912615b2415c88d0ad920a644a856c9027223c2b644d590ea13523f1c87309a91f7643884d488872164221434190560d023e1c82906810a26409828881d71f8c07540938fba024a001c7c300051f163e280028f8f1f1c001532f8f1e183499753bf8c5e017424183d8a713015c9c4534780ba4d1a9b0c40326c10b361d082cc835b17f40d652df80ba4b7a334c3a30cd11e763be879ca5270e7c94951fb86fa47ea942c39f250949fe034927e8e2f1dfc38b4217834a085a0ecc1a303b1075e0d181d688930e8c22441bf834206fa0dec1a1037906e60d081b8837706840dd41d5834607521e4c39f07910f3e1cf83ce8cdf1e04337479b8efa1e6a3ccc77d0f311e5e3be879687db0e841f64297834e0a5a271c3a509c506de0d081b68f3f1df43cf43cb873e0f2a1e3c39f078d0be603682f88a5f18fc297534580da4d1291ec071247949c61cf9270a3d316848f453bd88de0f2a9ddc351069a0bf29dcc4d70a6108ee1588356846b08d41a3823aa76f108c933532980664ca2967c1eb259d4ed603293658c76499a969c6630d4d477e307936484a30dfc8ef41db80c6068c969863d049a09440ed53b38532047a9d8c06326a9203e417880ea75f08049c9536d83de4db20edc1db275b0b8c1ab53ab8c724cd490153a98c721d5a967c19b048a1b7496753a7a59a193a92cc085000e033217cc1a305f249629d2c1a305de19040eb46b18b461ac29aac1a326a94e7e44e887991c221e2994c3970bea4ca291fc399273d45ee038923e8a07140c8bd43b9872e0ee20e4c19b03914db60cd862326d94e8e1b98356a683066c9c4824926814d36306934ca73b068c9ce53a1804e058403f539f8a320f6a998c19b266148be0d182ef245d4e76176922ea73701ac1f753998bea187436e864ea6ab19049aa53978c821d5a9cac6650b054e4e371864ea70b20fc03f452d82ea4e12294c52d0a51236e03592ea8a5f0e84037852f07d922ae36085cf1182236c45553918b36142a9c7c63507d70e8403283ea9187232c461538d844617ec22d936a81a7005c069482791da209c1a0538b87e20222080c6330cb217543ac40e781ce055c274803302014d0e0cd81e926854e26313848907b14e1e1699346a70b00e404353838e1a1d629c0c3a10c6a10a41f5537f834648ba9bec16f0115144601c80848a1b14342b885108c5b0174316537b823e167c91243cd873e0f329bcc59f030d4dde30386330ca94dd62be85790a614dce1b58184a6e30d1c12b536f86f60bec1a2838a91b318dc21793588fcf00cc27480e7077204d441e88d90fcd17362e685c926db0b4c0e45365873e010c9b242b5856a0aac1ab462da67e4ce4316422f845e1aa2316c19b0c594dae32f8686a6d30b941ab5367847a033299cd339109d4d9623983ca8a5314a42c15363827e05f29b0c051267d4d7e387835685e70bcc17b8356a6bb236c45585cea6b7068c0ed44218c6a10849acc6090cb14b9642786c11132231a316c62d25c94d5e12286c0a6ab0bbc0ed5353872e00ac1dc53518dd218c4365534f8dd24972996d32d0d4d4d36386878f0e694b461098356907f4b4441f534b80564af29a4c70d0ead4d1e0cd862f03914d1631b9282a687090c0e35341909e4ce40e3533f873218ac28b83daa67b144c3ad533ba462212a99cc89910194cde2bc8474a66b178c3685333a55e22ca998c245038d4cbe354932d8bc61cd295ec3970bfe139c1dc45398742108c95e45378a6e15dc29c525b80e2496a995c4d70a694ca627483b8900f0e7c40347d980fe0c0e44c87d886030c041a58302a64f00dc98053258c0e196298fc19b263d4c8e004800502894c860028146a5ab066c0f681c725aa01fa98fc62300b207221f3c3a107cd1fa646287e8859b01ac1f542c9859a0d14164531da362064a98dc5932633169c2df522f80e248ba98bc1110b3e142a98ac42b0c12194a989d31119f20d94606531186be0d6c1ae8c1c829b053481c8161213105360af8165207905260a68011029141ee18c930c83fb4c440fe907b03f2426a0fec1fd040a41ca988cf6d1ec607ec7af530f834201040db530d86520c9457d473f8b2616fa39cc73f0baa1ce2358c01701524752356c6b10ba61ab2985c7250e4e)) (q (ReplayFast.packedGroup 6 0x52b6a56852691d7133c2a0874709e623ac3d1552ba35e5422a74c37729d154a68d791c6aa231d04a8855278c1e0f32a92c2870e525402a57c58f0eee52bc3c45523887e1172a8fc5992a3d548607c812102f1547e9288189007e029c0818020aa3b0a1ca80551b83820b7aa80c3632a015466099874b032e0b8441087f6a9d3165ca7455178c260f2aa8ac63d03ad544e2d384c70b7d544609f8534aa1f0a44a86c4db01ed542e41c88d6a9d31ea4a7455098e8e1e8aa83c8dd2435541611895038c2206f2a80c2a51032238c3c454ff821e0b1aa7ec369297953ee26b8532a9f3043c0bd54f785be208447894b49a7f1d1c3a48d3ea9eb10fc24754f380d20082a78d4c529c553be1348bcaa9db131c2e254eb8e461c9467e54e98d3a48caa73c8e710fa16baa72c749299252d2959d4b50e4623bc8df92b2a9c7163c90d54e186da52f2a6fc5470b6d46ce8d987a2a9bb031c35f848f10ce21ac3e788130ffa23cc0cb851f0f4d536e434848aa9b310fca6854d78d7e1e92a6ad1bf2435534e5ef86bf170d53463d28869091d533e2c787230f11533608d8188a99747f43c454c98eee531e3e688f0a98b47f4a5a54c3905223d2a60c87b09dd52fe07c8188a97b0df41c854bb81f252e62cc93c4a96f1d443d154b58e921e8aa59c5770a0d52c62d385c0a3ff1d248ff921aa95f1f3447154ad911223d2a55c63f07d5215e42b88e6a95318540dc54a786f648eaa52c8e510be118aa51c60d0e6e178c35354a186f646b619691aca93f01140db549d82421d0417f549b8f9e1232a4cc5992449525e2cc818aa8870dec198838e91db1f7c3fc484986fe4eb41304441809e100c317807f10920f6a1a0c60328850b660b7900e843b182c10dc03b0375022e0c18429027e022a0c1c42911d904be0c18582812706641cc87d70faa49bc36792af25524d1c1ec83db043a086c16c812f06821efc2208092a387019c8e154958c5e071a9d1c73b0e6a0a2c9d15493905613de43b84f6a92303bc14b40d380ce034c0a7548f84a60332a46c06b26c94e160158165270a4af29e8c4ed27a1522e3e78858a0f701a483d5489853206baa43c5e30e755216013840f2845520e02081baa8d7185ca35545f808a517a9d9c6032765520601f839f0a0a008405483cea8ff185c0249418a50701b4941547d808a185416081bca8f72d2424b8b58a8f3010c1e454778bee510aa3ac61700920f3aa39c0990cd119ae3358216a8e300ac03f546f8bc6174c39d546d8bee187436e942b288551ae02483cca8d3107c45754678c060edc954844b04324c02a32c609085622baa31c04928354efe02393be915f010c457546188c6217c42c46018c02510a998c6292661517e305945d856e06f2a2cc29d28b1516e30183b6a8a318d4a2854598c0206baa2bc4450cdd515614582fea8a7182c32c5451884a0b32a27c64303b151360318084a8971b9c1fe864ea89300dc04454478c621bc43295445876e487c327536780be02549b35443805a087c954544180660a6c0d7543f80b20b4c0e4543d90f621c2a1dc615037950e62b78534a86f0dbc8f85435827203daa19c06102e6022aa18c03b00c6506aa17c60b037550b615b8184a85749bc45a864ea853190c9db54278aee16faa12c0350c06508c14d87c9908e1f240d7542389d20ee2a10c061010950760fb840d2839507e28c83fb07b5507630192a924460ee2a0dc6370c1650669ad81d9037a09440dd54178c2e06f2a0ac36907160d3411b5413807a10b404454118c2e06eaa07c06102e60212a06c03b036d502e0328429011150260329380a80f00f42178088a80b0c1c18082d3174d500e087940186e2168c0c453ff806a17dc32788b5246249bc1db92a90896086499353b3806a0ee40d784e527654b3631192cca7fb188c0f881c688ff013c0f893a088f311e42b9847ea7f718bc02e8245090244c29eec03327b94d9e317805d0d9e4d9c0e351098d3e1c0283dc25320f5416682c851922114e1e9c392cea7f3138438980f6a47f016c91f53e586620e2a333c22b0cce4f929fbc37b07194fd62d993f3902622729f8c28b05854fbe32081d8a7db084c2f653eb848e1b023c8c7910e714fa628283cea7cf176c35353e5812e085a9f1d20511bd4d3e318934ea7c3168c9e253df89ca00cc1dc52ab88a24aaa9eec4e907694f6e3028654a7b3094419e536d80b24db29ebc63b07dd4f562c98508a413015490452cda6521b9c96653d38b3e1422967c02f259d4f462ff83b8825704ac1ed53cf8486071a9e6c34306094f2e30483caa79318cc32c53c79fda036c83b53c586d60622884c5212211416682c851720b54d266608133191144060318088a1f718cc9a450f9a1f644040f590f8a787168c0c3533ba6760f6a9e0c5090afa11da437c86f108144163fe856ca1ff4414881877121fd4efe2828806a77b01941f448ed80ca23b29d7c44701414e367588582a3ef0dfc8fb5387a43e4bba966d2cd25dd4d0e97785f5006622d491883b89663151c2b08b30a68318841ec532980aa090c31181c6a5df17d432752d5a6724d1a967c45325554a8e02b862f048644c689892dea543183c1e5528186fa4862904d3bf0c5e090c8985201a40e4ea28fac7af011d46862cc8186a00f120c2409006a263214440781c6a1f708040f390faa0f7) (q (ReplayFast.packedGroup 6 0xf3ab41c27b04d62e12b40c5a3219e11c40c5567f8e2217b2b3ec471099159ee03181d4acf302cc6ef5677877a11d2b3ac3bd0a1959ce119967185520d5ab37c11b031959b613d828117e158f62cf963cacd70294b34c49b08c5599e1079456accb20e41c3566386ea02cc11b566186ea02cc8f8565f817e0652a66c371299959762be8474acb70dbc08d80b30319554e33c9552acb3082c8d55657a82206ec01d843cacab043c1b8818caca70dc40c4565186de06ccb27c20b0465593636186c50bd952063099480a4bf0fdc92f55f78c4657daac7c3a32b1d572e02795caaa73161ca9c541d806a5072a25c62128954e1e2049386a59b102496646b1800e1ac2ad0c6132b4157ee02895faac97135cac654ff86e253fa23fc41908fd51b60fb946ca83f016ca0f54238066508a598c55d16614f3e02a93ce8fc70e743f147dd873a1f7226ac39d09a90a260cf828888870e6c221561d80ca5872a2dc03528b5581e31c9606a92b0174a4a41b98c2a06e2b24c40f26954f4601993d085b3018416c478d86ca1e32a66c59f29994ca60f59328a27f122436c8627048e197c3605135a27e1d7c3b387652269591e1b5919ea677184499d53e98c264fa2a08c049282155561b69554ab2f1694acb43ed80e20fb2b22d1b9235e1e8c0c98741024214d2b21c589095e16d2b20d27123be08c2b1fc18b2b6a02d2b1ec18903160254925563b82320632b1cc8dd2c6f46e48d78195048e1e92ad0c3c70b465682b1ad1b9235e064c16b87a2aa3f0dd4a8f563380be096ab18ce3d0b0558be1b8919eac5b04a40c952378f5648dab15c5b32c534a243d15627887e16342b656258ace1d1ca56d4ad0f4553ce12c825d012a53cab11c35f299d58862d1818aac3f1a943ce533b808208b40df525f805617d4310925f00fe1f5c3ea9231255e0ee42a095d6a4bf188401585f50ab6153c99d83b88323497c0c853fd809e4ff2b0ec42728914ece918926f27654fa602393e8ac3710bc9c75619806a180c1dc414b80c203b40b7814aa65b1834996561785321ce2b0ac00524cd4e9e9d381c6ac2717d420688caa447180c91156118c0600d4b08513180ba44c2911c0352445231602e88c4ac234f4415087c8ac1f00d430192a8a5c300549705223876e488c95447d9a882057c3ec8802a26318bc898560d88e2131aa20c6032881582e22596098bea0eda452c62f1149581e33186eb0d91581620f96028d97198c31d86ed0d954906920878aac0711b493855ff808257faaf1c6052bc558060b78084abff184411681baa69309242449348abfb13b465f483f907e4e82afdc3f907b157e615b850aabef17c40f8864eabeb46ec1c3544f80e2513aaf9d3550a6957c6a5a91b1253d57be1218b5eabdb0b6c5fc55eb8de21b32af4c15b0a321102af2c6dd14950d0601a86032bca0d02ae6c60f007a10b4ae655e78862196aaf2d223076d50aea3b85f72855578e37a8654a6a3198c9a855e184621ab2aefc6370ca9492692486a8ab0b0114ac255dd80ba232aaedc63d0d8d51de0fb9476abb318ec92e55d780a20f6aaeac66325ad574e1cf83a1087157461778758ab9f06c411855cd88da0f2aae5c1ed02ca01faae4c2d51715571e45f8845076d571642788c6ab8718dc0ec5273848a49caae0c1f728562252449c59d06e6224aa3fc64300e251fa0dcc2b903711a5e34586970bd956fe1d283a10a6556f6307860d0a0d56ee4108834ab7306940d18256ab6f0d240c555b5a43a00fcac0519d897a1a6c2d084d7077a568c283919d253556ce26b8508ab0b0b04ac255b184220972ad7c6950d1217b2ad6c72d0e6217b2ad5d4b5251216caad4c5dd0ba21ceaad3c0bf094a0654ad2d24d0b6d1f863f088a6ab4719441ef8432ab43184c9df83cd2b3f02bc0c6559d8afa15e429a559b832a566692685b2ab2f0de43cd5595899e150c27954a58b2252943c655378b4a54daac0c5a52b010b2608782c8ab2701ac29d55858c2a06fa12fc5a52b09096e12f834d04b54de60889378aab70dc4aad55918d3611d2ac7c0210bce1122ac6c1110a114eee9dd8258ab1704f40be5589907215b2ac3c59923ad56160879580ab071d1c267843f0b1a530c3d1558186f20622abfc379243a11c43ce557d8f661702a8cc287017e54626dec7250e4e36f2abdc81d102955562cb9554aaf319040eb55778b16486aabacc8504c62e82ab9c1032ae3137c07b556f841220b23e9c0bf094e1f4aab6c36d0f5a510aab5c36d246555a63258bcaaacf0db43d68390aacb16642e0554b8ea2552aab1c36b27c9558603481d4a32f192c8cb5533aa66238aaafc7b1011d206e40d877aaabb0d840d58321054d1f4e35c87d3238d556e0878184aab318440dd555786fa47e2a43c60d290e1aaaaaac7ad2465554e2c8878a905b1d24143882d0f4555460e6833aaa9f1c44271554d8e265242a63c777298e1e8aaa5c1332a931e9c8d88196a4c302dc93055478c2206e240fc7c3103e0b72aa2c37b2431550e2c994b0a5e70dac97955418f56023aa9fc5870aa616baa9ec6150c221e7aa9dc333011d54e62a984f28f1b1a0c2c8878caa6f0de491952978b224a5aa9ac379233d118e21f846291af169c2e1481b9036235aa99c87b09e554c60e69010aa5f1f142e7468d8d321a342f653e586f64f92a96c37b0721) (ReplayFast.packedGroup 6 0x5ade774912d8f56412634e953692b73ba48248b852d1a1fec47a970b12b6257c1b787ab0d3a1e741c687992ad60d3439687310ae61d243d386b32259412616796b7209258d2b5bcee903ae545431b96350f561a7437f56658c665c1c3ac563584d25cda896c7030dfe19bc2f6865109893ba6b5b8ee9225a0df41bf95799a661d24b6491b2862701dc0938313209a5bcc7b1510d83fe080c0f4910caac358d446e555f8e8e46ca896d6b72d2a3ba41bd912d0666495c1348c8f2be22bca896cee906f65584774837b225a323ca1bc269175144b6aaf9049811e5c6cb328315210a036c0f590970df6426a774cee9286e5adc896904904165b1c19781cd164e573c5dc87b52e120942774d4372d6e44b45108a2520925b1c14581cf04a25ca45dc81b32ca255e43db8ee8ad8f44b4b5b8a21144a4124b6396ab20925adc8968d330416097405b971aa95b133ca5656c7a25a5adcb49cda101a23632a1bd701209150b635c90f0a25b5a4ca1b81a32092082c1b7972d225a177c31e96cd29e650b4118512dad26412410596c7065a50dc0d1969b26b6111400a80632d561324952912d1ed2035c7fb56cd82125b34b98c5752ca5573e1b797252b9d5cbe3a38d62ae5309443bf87810bd950de1b783912092082c12b921106de1ec4375943704664bac0d080152d555c764af895b2d553ede7c581eb1f6d573eae78084ad2747ec824532385160bea824d6b72d264124b4a8333065a59ec0ea806d2e65495e56295f117514126b5b90492d29414e3788434845308a41ab5049ad260cb4199925720a64c8cb8e8b85191e2bcc093904b03be4122991c0612e3a2e14b988af2a0a7495c1b78391065a0ccc15493232e3a2e146478af300ee049c8258e811eae09fc0f5835700be335c82982270df64a92991c39100c24c8a92bc36f07220cb419992572e525cd411892a72e5e5c74b9ccb852e6f09fc66b5735ae4a5cceb8e8b85191e2bcc03b81271ead5ca61b78333065a0e440d882a9010a4c8eb8e9728a4af0e4492b9323010a5c745c28af32e525cc603b8f6103be3d7ab97c2350df24a92b96c36f022e02b40c2572b810a5c9401c81848eeb1d243ba5729970a2bcc03b8e0f1ec20d5c0f5827f044e3db466b8f430df603847b45727848a43bab92c03701095c4670a82011c3d55e61b79710aac355e4ab0971d170a323c18a87492d12404ab91c73505895c86136826917e15c7e9539303046d5c761348ba92cca5c6e3a491b2ad275adcb4957198f6a436ab8bc6bf21dd5a4e1b7838b2d26327ab8ac037010d5a4e1b7838b2d255c4e05e8f48acb7167cb2d57118366181c1624ee99dd23cbc0fd8ebeae1f01dc1898f62ae1b18cc3ac5071a0e2323aa10d32328414c76a5b8133263941c6b738d6883f35c340fc81ed20e15c367b081e11ebd5c2e5c296e717e15c2603b8e28ae0f175432a57058d7e37bab81c2af06ad496602f9258ade70dbc030808503625bcab80c20b04ae4844b7fc0b70d6646d29f7c06327dd5bf612e82570c7a5bee031935aad57594436186c52d565932b7cd6b71b465284b7c8d6aad571dfcb5556f98e9246cc05f8df0adcf1aecb4691b10f495b1e1b796d701660adc11856518d325942b5bd6e729fe09ecb5b835f2d8e0e1ab7bc0ad04610b8609382e0adeb01e42b1816cacdf167cb3756c7906646fca6696c6a47b55e491e81d500da14dab79c03905855bc603b8f62addf0d7c3c456ed8eba3aa2a7fc10f2b0253fab75c2b904655ba63a087a2a9ff53fcb73c27b17e559e634f8234a25b44b4b3c849b1bdd5b962598dd8adc7478c1ca479d8d361e72a7fd4ff060e0d7c1c38831235e0cbc13d94b517515b862b88532accb02f45c254ffa9fe5a8247bd66511ed5b7e9bf8536adb704f41f08536a93b1e8ca4e8192a9ff59b41b7968304f6043cb6d828b06fe0944a7f82c30efe1e0430a81a112be17b4b2681cf24215b6e1b7810f2dae0d7c5d48bd30b225b6c3c496df0e320d2ca7f56df86de043cb6b8bd30b22256c3c587890ce21c64b2894ff06a60a3cb6f52618f4a49840ca56df92be5b7cb2686712d595b7e3c5859117a55b762c291d6adb7237447496352cc95b6602f8088adaf02ccb5156d58ce21e1ab69c17f02f65b460308088ad9f135c98b56cd851a4772a57c7230ab652ba42bd29710ae59aab65c1172b3d5b2605f8d8cad8f588c5f25109897a4422b62d303000a4c02b61c3bd2b655b0639a82c6a45b48b434356bf8212045c01056adaca25ab2b5ec32706222c5ab5dc59b2ced5ae61de8478ad6f0c941938ac4acd71644341966aad6b006c0654f6f80ee3dbab59c72321e95ac616282c7008a06ea4c6c98d132217b23f7c7ef106d5abe615830f15b95ab6105836f24220974a1b82330346025403481b1283247742ef828d00415aae1b791dd23e60a3c2f656a98b360ef4b2e8506ad4f164434196a6ac67018cb1956a7814a4a5c472885f2cd23632b52d1b903295a8e2d1818cad4309ec13a8b70888b0964b4d825c842f11142238216ad330624b4c818aad3f043c16553eda3e64fb41ab569d84d609d4602569b80d24d6ab4cc03f01695a5e0c58189007e4c02b4acc9f2d2709a45dc5691817e3fdab47c28f06ad5a3605e8194ad173fec80187651ff159ce1b79672ad1302f405f8cc2ad0f57d494f56858086)))) (q (q (ReplayFast.packedGroup 6 0x478cb3f8582b0074b8400d80c8aa8f0a5c1ab54a9a952551c3cb40f381e660063898296afbf0304bef5721ae4259b2bf7c1ab17715d462d1810d2fdd5c86b909750afff0cc404757fd827a017c0be5721a9fa5c82b6bc3752dad2076093881cac77167c1ba80ad2c7547368e6848eaf2f0dfcbcb4d198e463462bfdc1ab21055fe6008811eafef049cb9dd73b03255fd633d97e0afe70d6c8d3866aafe30d6c15257ef815e061abf6c35f0f155fae90e95b52c7e4c04ad857e980864c02bf3d3830e1a5e3211fc23f05b94ade31f92b6afcb1ce487a42e185c24a7a104c2090fe90b863fb882105c1082610483610f850b863a482e0afc7164490d57e18e4a1e1ab31c69f2cc50b86143830b05c15f7e35f848ea66b177499a57dd81f20a92bedc36110595c3eb879508afb31fd440b82a4afaf001c00b811eab2b057caca57d5ab0256d408f551b816e546abe9d2170cc64bc2b0fd20525a556ee1bb961e85bf0a1c1c395bb05bd5d7e00c80132ebd5f461bb8356af9f184c39d57cd8c221a9abe5c01900260322be4d2452042142abe3c7271bf55f1638787368e2b1c5426f8296af870ddc352978723d15e96be197a519e95f0e18e830d1a655f0606a819485470a1c151471786fe4842270c4e10e2d5efe7e780e1212d3eb680f80d71f595ef680280d71ee953de18694f6af7746e48d79260af730d6c33557b786c6554a247c43f0936123ab82d70519ae5ed635c8cc2ae0b1aecb8257b386d20e42bd8d1b9106219aabd7d52b106120b63a4882caf5b129c24557ab868e5ddaa8dc1210e821acc8fb482d861a0a1c3d191b3105a23c405b82071042546c12b57a98a32064abd3c6350bd95e961888ce4af471c34ad48758903b20748dc82dd031e070405b82568cd70c741c3424f849e19aabd0c4cb219549263069248af331844bcc579f84665e76020979b8c1606f2bccc03b03795e5e8dc91af293a0d449305795a3fa5422bc9c6070caa177439b56b9897a5ae2bc8c4cb20ed5e3e26b87410a695e362e88736a82f0124a0b578b8c0e1cdabc4c00900220212bc3c23704665ce6020943aae5f109c2995721ae425ce2b41d71d0f71573eae7909aa9ff0e941cf850694c31d24b9742a9a9fe5a0c530978505525d42bc2c37d246d576e33195daaf07289413a8990aeff4bac035805f086d5dde12e825900d24baabb9c00f000a02d2ba5c3730e6616743cf56f9878a04749225561954a1ae453c525786e2495a530d6f914c253fe1549772a4af043cba5955a94c3528453082a92ac229841549257299a298415494ff280630ec6ca8d830e4653143c65257abe25dda530ca6106660aa492b57418c0e1cd42ee865494c35dfc1548a612ac330ac13a8d3294c35584bbf82a914c253341b282752e81298661d8a6115ba0d7cb43578186ce4b8aab0c2a928065dfca7f8c3b1a66360c3da90a32ac24a5abbfc37125c65a0abbec5670a4d5dee10880a9275d5de623886aca34f469ca5a5777964e5dd613a8adcaee75a84bb4d769187546f612c825b042246f2badc6b3016e096a92bd25704e25d6abb8c4d72edf0ef4922576d9b1a215c6c1576b8c1a1aa2bb4c27117715d9e036825aae8334cc59397411b295d9605f91b2aec706940d18258aa630734a98806704b55d861b8966f02365d2abafc0cb2b715d7602f92eaaeb72b74af88c2aaeb3184435452d18f024b42808c24b20215d5e26b97558b360ef428357538d661e92b5ed6bd04b55a3e3bf968eaea35d445b8827917e15d46138827f18e15d3e12e82570c7a4d6ab41c2a92d0549e62cd9278ae9b001c0424ee99dd2565a335c09b0cd521be43784b88e371c6c3de56cb8b460dc4b6556af8e1a482c39a4a61ad5e30ea0b4c7f70fda05a252eca5d14c20082ba0c7492e815d2eba3948305855d2646e8788a95f1d24a57549da37246bca4e5747858618541635745893612b46d9569dad3a5cceb998c9eae8703e4ac054ad8a8652b2ba0c317295d5ac616286112d615cfe1b294ceae7b028c913573b8fee1fb40b347a791ea1e9a10bc21706ad5cde3a49735817a46cab8ec5a12e395cce135972984ca30eab8ec69b0f3d5c3e47a87fb2c595c2e0338144ae130ca403b816cae0f017c04256f788a2516ab79c32902d55bae31f8758ad9b1d2c26785410266149ab5ec6410eb11f063e0807ead2715fc2ba8508ad0758d4132826916e158d65c2827118094f6626f85329dd30aecac043138f7248ca154d6352d060c4c1548ee90efa4f62b36d66d2d255ab62d2958105761e7ab55c6510e01536635f849b29b141c6b5e90711771573e0f2908486273ba43be963504a258d418996ab2b9e0aa4774877d2d9a59b413d869d2e3a5ab2b66cbb9164e5c3c69955cf8416573cb64c05f00c6095ab55c2a929fe28845128ee92c6a1df418996930d3a5aacb564313ac6a0d2c1bf9683062609ec92b431385522ee459383131a655a0e12f8ee8ace704eca98563585524776b41969492b708b40c642a99dd21df44ad82a906fa477415595808f331df4b3942a98552256c196833324ad0aa63cc963484530dbc15482288f331e6491b8ee88f33256c774834d07121e6434e9634ad8f0f3ca3a804304611e661b796eb0f31256e8fd895a83630dbc0d896f6ad6f177c2f286c6a0e30c541948b1692b7256cb5b94a120e1) (ReplayFast.packedGroup 6 0x388ac8ac7491345644e22d83b6b2231e0496e5471882251c2c87cf1b24625922c86cf1b080a3872c85c747191964261a4834f0efa641e1c587b2b20b641470e8eff07f23bbac82d9051c2e100c775590587ea103c70c570d8efe5c32c7ed8fd1dde102478659038a661d6ac80cedd08023b62c7fc535277963f620684131dd963ee74e84131d3563e678b87671db563de77398deb1eb3a642008e9cb1e763cc1fe84091dd563ce77e83f71dd9637ec6f8edcb1e363c41fb84011ddd63c677f840d1dd563be3b88efeb1db22bc11b58eb8ea24b6ac74c7670eca3b72c73c7810efe06841cf86170bd9639611e86d091931e044648ec11dae188c9cc92ef1dc61b4c96e48c987421e042c0877f0af615d40d088c9256e17b431d98e50ece3be2c72d3990ece3ce2c71cf3127323bca464c6110c2a2324311876d1da1232646498e18eda3cca773c7710eca3b9ac6fc7671e45636ec6d93fb31be1dc4c6e58df9dc2573476d58dd9e3a573478658db9d821dc47645131848a44c2c6ccec92652396a2f9c5f50be63bdac6bd46b097651d2437d6f708a221bac53c36d314d635611092a8b157164cc5558d380aa07ac12193a6b0a3018cc2858d18c2656f2920c4af0cf24902157c2af29214e9e31193a68f4f4a7435f87fb0f4d628e2c598a2b19f154cc66c5870b65632e1b2867b2481632605f84a53061631e1888386b18b0cfc17f58c3805617ec1dc4801844207d440058c185725ce29bec06100724df2c5fd8bf1f4e4534207916cb17f62fc7d983f922b162fe1fa84031f3962cec5988beb17b0b3c3679346a5b718bc96d55c788b600bcae388acab8b571489f58bba0e642140f18f62b173164c28358b7a9f6135c2b78506b16b169ca7d58b3908a0eeac58c59b0a0d62be5e48079158d62b633e8b74b157141c2bb85c0b15315842db58a78f5a1e6ac52c599031956f62c991c0a72b56f435387812729628e1af85b32c56227445391bf10726286b778763070d627e2a987230b22133ca9f889b113a21e48df84ef0f0a1134415589d86d24f92c4dc38708ca16dac4cc36d0f561e72bb1c63507cd515e2db84650cd51a3e3479456ae8b1a84397879eae63151c2d95533a9c61ca4a99495b80d2570a114c2290aea256aaefc4b12e8956362cf958ca4bf014492f52cd83d64b32270c6072bbd0a5614a84e0812701740495467806a519aa79d76329e5501609094048fcf0e5c3f352418b164902159c2b72e620acac4bd28b0b6561ae1d081a330d56256c3b985731273e642048fae851b0d943c44105820a0a32c48c613079d623e05e959a9e8f035c06a80db1e8d0e061c083569e83038c0708f40b09f613c2da4fbb8c8617b27a1cf431e9203747dd588daee6062ab42c4732d096176c2e8f4901c63fdac1dc5890b0e2f3a7a6d83b311a038c7a6495b86de0adc4ad588db0764072c45d87730f33e64c3c8faeac5358a42da54a5814a5292c44c017001202d27c1c1df03ea3e0ac3ec1a130f9621e2d2879eb10b162c2c48bd6acdf0dc4b37546d882e51b2c41c411229d5c4634e974a928b5c440ff82031dbd24e64a2826b127162061d285e90bbe1d64298587fad7e0622c3bd87722ae0fe48b1587d834a08cac3dd8771f3261e61fb8fa0b0ef10142089144b0eb16242c38d7eb0e716242c38cb4b0e3162c2c38a94b0df1844357428d89be0a32c36c26b17f961ae3218696b0d3169490e80952c7d619e2c395aa822f045c1e458658c120f32b56c3732d59618e2c585871b31218643088369e8b3d140708f8c94b316242c38a58b0c324cc886c27512853e461b995ad0f3d045e1b88117008606127c0d10d1f2207ac1008f809f2344347c281e71f21617e2d18474a86b17642f386ae8437184410d428d851a50d2c2dd27130b5617606b80db1ed1047608a811d0109616e28482c10a0d6166861908921a23fe496690a8b0af456c8ba84051f51615630783c6ad0b183cb424f4381ae03547a1584d8ac261328c0c17502e64602c29c06530a300ec044584fa49a064aaccd599032561362a38553169959c601d96d885670accb38584b956e0c4455c58498ac2157455d5847b08a3f4406e8f68b08b03840718f42b087151c2a98d92b083019c0349322b073099464e5825b04a60e2c1fc58b0b12361a846c24704864232c1ec87d0b6960ee06b80db1f5160e6c1c826904ca2d92c1ccbfb04e22de2c1bc5dd0ba21cd2b91c1a1034e17ac2ec9722b06b588c1af91e4b067154c56058318b6a49340ca582f83d65252c13c561304d60b6afa8194b05715745d758298b1616242c38dd6b04f154c59156c1858e1c34ba396c0b04b09d4135827b16bd608e32387008837157c03c84b50835608613582751595607e5fd8365194552963418365294949868d791b904160dfc93041978266065ac0ec5e90bae1ceaabdd57b05495df6bbe921ab037167494d879ab033153c09481692c59605e26b9644afbb1c64bee5815827607341805813a61e527c0c2581186ae0b8c12b580f82220632c06d19f0e755f1e30a87369a333464be38d249a331c9468c564b8b3e592a3ecc02b0fb1200603f88012551602e2cf818ab0075f2cc0185ecb013019c0a340c981925c2a17ac0ad021a0612079c2f501e55d3602f974d0195601e00380050195601601d80848193005c00880c8acff)) (q (ReplayFast.packedGroup 6 0x1db476e414b859e144c0a558e985ae3c6abfcc77f2ba31904ae852cb9de239dc9e8883d0d9e4abc965861b0c8218e47658f2900ba4b6c96f851331d21d6a965c77f0eae1d6428982ef25b63b2a900d2cb05ae0f440d9877f0af615fc78d8eef1e461884be38f212ff2480473a8f3f0ba21d5c9768758a4030f443bf857f0af62384764805d27a220f436792af25be4b6c28992010eb63c7cc74c2cf0d7e072abfcd7c71e423bbc78d81b332a663a4bfc8e7532ae3872c74c77f0af615fcc7488e11d91655e0d985750efa15fca3e82b70a0e3c84101995597962f0c3948b8eaff33bbc0d985750afe00ec1c993b10a0e3c8476498e91cea14b415b81752ff163a636998e8b2a71b4c7778f1b036615d42bf843907264ec42838f211d9257e473a98e989da07ac9a155f9807656fe15b81752f12047aa2ec2a917314b2ea2e82d71d3e5f1c965545d85ae63a478d53619e42209630a8824a6931df43d84f3f808a517254dc75f104a3c821dad2130f610e3654d86b914e90b5e16b860b03660e3441283b51dde3c8479f8e7528be1d8c76e4f3f8c5601449e8883d255e1d1c1ed43b5871a1d8416b838d0e82182c412876926c2212c91881b31dee3b941da945f09d239f21dac02b31860ed4caa844b269124e654d827f12b10e3616b860b07a206cc2ba857f034220942838939071a3cfc87495ff01ba391a79fc78106aa1dfc2bd834f0afe18cc47085ed0caa1bdc3788f1d1e660964afc493987a21dfc2bd857f1df218cc47099531d850e362bf85750c16209428382d707a206cc3c083550efe0d242bd834f03423cfc31987590eae23842f686552b7e1bc437d82f104b20e3449c95f91da2654e0f48b0c92733b240f48938abf3139c4aa8269136d3cfe33895f90afe15d430588250a0e0b5c7918f3b09ce3cfc31899570db2654a79fc6550df63cfacabc6510c6e2f9c0f48ed28e371c6c41e59559e663c743b090e8b2a706cc77a8f1f1e623ce401585fb26c2212c91892bd2846654679b947d1cf5648673c947d1e65641677c90e908b6391a9a5cefb1e4a4d2c79e55f985ae57e432d860b288e06cc3c083550efe0d3c0d086fb320a25242f6863704b24b5476a59058df6514c31b990183d23b52afcc60b288e3a8a96ac24516f50b5e96a860b07a21e041aa877f0af60d3c2bf803b08625e6ca23967101120184c28826125c218cc16b52d58c16648496a8e250caa18cc70e95b78ec2389a96ac60b104b1dfc3be947d2d261cd20d9c3f125aa06cc412927132094d263c0877d0dee1a9a963d2c707fe0fe477652c79c360fcc70b4e858df61eca741c5810aea11dcaff847496ef037471f4825a34a06cc96a94113209202e9638e1b080a3bf20d9d2d5007606ccbcd9417101663c4780480b8366505c01d979b1d2e0fdc1fa8f1a836706cc1f8808c865715d4adb41b3869e654402f806100c6005496a878106aa1dfc1a981a10366395c7628e8706563c0430585ed04ae18cc12183051e120b6c05f8c888657654403092d51d0e018c762805f1cae0d3c1a98e83060e07bc16982fb017e2e8a0d9d95102a20a641a7805f00c2018c1aa835303661004741830705f63b240f78e8911460b4c405882504ae0cac1358b769d074b541f885750afe63c4c80946b072657e20d9d951069e017c2bd806100c64b541aa857f04ae06cc74f86330c620b5e29d9953069e0d4c18282d71d063a347428e4b048612240f38b7e85af0b5c7288e5332aa399216bd3491d823b4c767852105ae091c6465349a6923b8c79c995583ce1484a0259538aea517cb2941b3869e0d54ca8805f00c6095c00a87810efe06842f681b323f26092ca8c03b2715195e37b8656ac0b5814ca88eff07e63c32ca8c40707ea3bf2b02ceeb1dda0fec77752d587e24b54c299604b28f09145c352d5b28e5e9cca88ef12f4e4b52ca8d94708323bbcca8875f31d25f1c79059518af60e840d085750f02160430b994fa56e3c8aca6c7670ebe3b5cbe38ef6b26f1d7c79b46878cbe1b543435605b28e385c1f897a71c3e64dcb028e1ab2971d7c7125605a822185c1aa83492c0a63b2ca3d94708220fc420698531c3965261238c06b28f5e9cca38e1f07e2614abd3c1a10c165e9aca3c40f1e3565163798f0ab28701340ac9470b23b6474ca0cee50ed63b727ddc7810efe0e847dd57598f021df4bac86a7045a112c703802f2c1164fe3798f2ea87b10fca1e593d85824cea9cbc77f272d64ee76483a10f0216042bd857503421d9476992b70c2a1dac76856eb8efe5baac9cce1b326f104c70e59359dee1dac77759338bea10449a959318ed63bfac93d3292662649ac97cf070ebe3c22c93cf131dfa523472c57c78efe1df4be3533d8faa4abc99e92daaf8f0ae4be355f78dc657daa34cecb009e3ca4998880d01ba38fc42786290c2e51a478d8f01247e649c745592d9d961e041aa834f04ae39743689209325718ec78059298f020d541a7863b291a095c36859279d960d541a782591e52231472e806701ba4c0c71f52d58c2e037471f946901c63c3a586c77f0eae1d6428982cf25a923464688b0d06222c72c92c6fb1e15648e3a392d5a5aa4b6ac90c6fb1c515e9e3c0877f07425e9ac8fc7810b0215ec2ba8ef91dd60e8495b591d8ee21db4790591b8efe1df439a591982ca057c73a59178c72) (q (ReplayFast.packedGroup 6 0x340de81b30efe1df4425884d2462230c36085cb023a3ccca3e873527be17ca08ec4510efa2a040d993d10e4617cc9a98a71023a388267ec355069e3b3412c82451365255636f8a7c8e9b182c24087810efa18dc3a686a7177e0d541a7825912a92efe22886d71b9d255676686df048a33123a6c6370c1606cc3c083550efe0d3c0d086d30ca2252c22884530cea3b3412c8245194d19d6aff8e4887af039c74187810efa1d34778860b07ae3bcc35386f51df50f5e3a68ef101ce3bb43c083d70da61b5c9738ef487af039c77689551dea12044aa8ef50c4e039c1eb874d1de2182c7768e8303661e043bf81a1129619d422a88c71c6e213c04a83d90096032a4aac3d70e9a3bc430581a10efe1e0431885ed001a06f483d8ec325c20b5c2ba81e91c2e25368eb98048ceb1d34778860b01ce3a0c0d987810efe06844a586750c3618c431b8ef51d86197c9ab46758f021dfc3be85ed25c22a0453e86751df61bbc77a86270d8208f412295c31d85252e6e78da714aa19442f643d78e9a3bc40738eed0366395424183d7129621321ebc0570efe0f641eb861b0c56144c3ab8ef892971e04461913f1dea18c436386ef1df51d3616b8201040607ac76b8e171d86018c9aa874c928f10cc04442d785ae3a5a420c05709064d023a6d94d1df119ce95786cf31d64d1a16bc0e71d060e640d987810efe1df40d082d70066251c2fd874d0c1621042288bbf17ae25344a583b70bda20f430d86310c6619445ea86d70ce63ce43a187bc90831d34305894705ae03e40738e830366068442096933235210607c87810efe15d43be857f0a1e3c548d484ed25962fa44aa86790bda19445f3474d928e0b5c01980f901ce3a0c0d985750efa15fc3a686150a1e210431088bd1e2a13b45f48bcf0cf24d0a45ed2ab243e33f2420cf0f1e5611442768bce8e9b251c2fd82d70066039c741839903661e043bf877d0342210445e8f0f08a22f5c4a6894b076e2f5433985ed107a1b5c30d86cf1e521ef496b86391d963cb43a69346917b21044a380e71d0622f422886e117a922f6310894705ae039c0d9877f0efa1b8c7474841928e17ec16b803301ce06cc3bf877d0da62104310864f268622d427284ed24624aac73b48418da6251c2fd867105ae00cc0738e8307a206cc3c083550efe0d247878451177e25341db8437107a210401d88bd037608649b58f2925ae08dcc9693671d95251e16b80e71d0606cc3c0877f0efa251c78886110d4e1b4c73e8f0f0c423a3e9a184e509da39de39a8f14928f209416b80f92d26039c1e881b3128e191c2198bc309d213b4790494785ae03e4b4980e71d060f440d98e77128e13b45e1895508663a3c87dc7810efe1df40d095ff0c2238fc2f686510d4d39de2298bcf09da3ccc73b934f1e5517fe79390fb21d10b5e2ba857f05ae51f428385fe99fb188437092ee928f3cccaff8e448bff0b5ca3e80e71d060f440d9877d19fa3c5496085ff1c7656fc21b8946ab7f51f478a877d2bf256fc78855f98c161c763c0877d1cfa1a9a2ffd47d01ce3c542ff8e8303661e041aa877f069e1df40d095ff1e221c74305945f235257e44b385ed0c6e18c476382591e2609145c455f98f021dfc78c99090ca217b43918954a3531df44a3cbc30e462f2a38ec3d107321df478784370c421b8c5e1894717962efc327871d0cea46a2960ccfd25820b5aadfc45b25972f5c3918bcea5830114adf80e728fa3c5476d876f1e19480601799129cfb1bd478c4cfd85ae51f40738e830f021df467e845108a639f43058e8f2bfe1a9c724c6f51c913a3e30581b30f021dfc0d08f331d1e17b431b86311d9a4fec7984e8f92aa139c78e4e8b81c6381a73ec45308a251f473e8e8b28fa57fc77098e11e4d3a2e71a8e450eda38fa73ed47d01ce0f440d9877d1e7e0adc3088f331cfa655267ec0e71d0633f45e74e7dabf210da73bcf3709022f3267ec0e71d061df45eb858f129a06cc5df83d10f021dfc2bd857f034210cc30585ed0c6614c439188eb17a10b5e0738e831ce617ccb4982d7179e1df45eb97c7258117ce22884531cf257fc71542d781ce3a0c73982d70efe1df439a80e71ce60d241a982c7037a00ec0208e0b01be38aa16bc3490aea1df41a9857f0c221854ba38e791cfa143c2288bcf17ae1ca45c840e7904a039cc9a92010afe15d428380e70be60b5c1e881b324be33f473b8bc3087200ecafc876b0c4239f441d883d255e48fca078e8e9cef139c2748e252bf239f267ed95b01cd1f963b5995681cf17cc90082d707a206cc2bd85750afe3bc441285071e56139c5e1843901ce33f43f285331d1614645f14cfd9dbe3cac1a483531cee0b1c14f8b948be70b5cca98ef124020f442f98439036615d43be857f104a141c7958dbd0ede139c3b08cfd1dbe3cb415b92cab2a717cc90083d10efe15ec2bf876b0eca20947128f3b03e223847684843840638822f9c82524020b5c2ba857f0a0e17cc7788f2b01ce1dbc76f47e580c205bcc0240e789ce17fc1e881b30af61df42bf95f91cee508c42187e532a614cc745851901ce1c946fb59538076503a2f9d2010afe15d4283803b036618842f999531dee656491f8e8f281e656eca99957240165660d9884b2462508c73e95f932af1dc477259538ed64802c74c5171da54806900936131d2) (ReplayFast.packedGroup 6 0x14d41f741b987ae00bc01185f10366571c14181b91c0e6304712844d246222d49cc821b0ebe5fe4713444d8366387495e875f0002389c465922f1c2506e60d985f12b8e19c41019399116a48c40dc98c11d4a1dac74e41b983660d541a48237037239149e88e2b056e527a141c3d7004606cc2f895c7005e191c4a29399116a22cc45c92310d9e0c0c141844d1c0e38d401599432c1238b437f823d048a513c71946ff804619c40d093fd1c663eec17c8615320a38f43b08e44850706cc3238945273222dc40888b524620f5c017861d00461b5435985f10aea1df42bf83b331864d0c2688e0b28fa141c3388be917862f9c34186ff09820a0c1c187b4889b06cc3238945273222d4918844d1c3a20ec2738e0b28fa3892268c23d048a513c709444d83660f5c01186d5273222d4918802b2c121acc01780d708ae113445983970c3a197c2f880e706aa0d3c3a284d110da2326bbb944e90db1acc1aa834f04b2534a421cfbb1cd91d161aa834f17821acc35f925b04b22dea268c77d0982134424687450f9e2fcc45085b489a3253c5ee87bd0b6a13449f94745891a219c3e791bf1142538c2da945c805f039c74c402381ce008c7758f030e8a3c044218e19005e08040f58ed91d8a4ec41c9992e805f57fc71c802f0e8a3c044368f0503664e6445a92312c12112c1ec86f91e1521b64218e192bfe38e43be86ed07b2035472b967109761ec47854843abfe037471c4745abfe38e437b95e701ba3862011d7a700463c9caff8e3f01ba1c760da8e1e80470e843c0877f0342008c31d85ed0d8e18443798f348e37496cc9440238342008c10d8fbb0c22496c2138842843707ac1018e13036b109cc2940238e3606d40118f312bfe086c72180dd1c45008e0d99399116a48c4011871d005600bc710961d1c811c7601181b30e3a06ec30a8f33257a3c7238ec3490aea0114020818c804706ccaac82d70046582a38dc0e703423bcc3088675b29a647a0dac3a103661e042c0857b0aea06840da98e3273218447dd92b711923ce4be39936836b22d491881b3036a3cc4aff8e43005e3c7c41d92bd32a106d645a92310bea06cc36e81b51792109c33a861107b25d64225802b076d19d678e883b0ed664820dac3a10f0216043bf857b0aea06840da863f256e1a3430a8f330ed63c720dac8b30d9e19d41d083550efe0d242bd834f0afe0684a27864326fe01c47dd868d036a0fbc11b94f3028214d233ac35506920d3c12c86750df208dc766961d048a4ff4710467583663b5412293fd16f6109c71443d781ce3bf4bd38f0f023a039c77e97a71e1e0e843c085810af615d40d08615256e5f1cc7c42d78f021df4c37411d9e2a1dac78640e7823a039c16b83d71e1e19d478a8203040207ac70d8edb1d8e4ec496446758406080470d83931db50f5e073811d1d06182c38e860b023a0f5c16b80e703661e041aa877f069e15d42bf81a11e2219d478986270cbe1c6c2f686330c6e3c5c76387451c765e7412c824503d2079c70d8edb09720e4ca2f8e591e2a39cc28784892bf91d160cd85fb0732480441e92af0f7a1d1496d471b801a50bc08e80e71e2219d4789865f0c4e0f5c2fd82d7073206cc1aa83490aea1df42bf823710da3b6ca2f98c11ce6143c78a84ed27a22a5447c871a90db182c00681bd002a0d541a781ff03ce386c76384b904ba570a33ac11d01ce19d43778f188e9b561c04246758f024b9a08ec2d701ce3a0c3c0877f0342047433a860b0c624b842f6800d285e06f43a686c706aa0d242ba86ef046e036c733907b320238a48eb97248e9b1e043be86e90d4d1b6e3c08355069e1b1c366863d04ad19d608e82d701ce0f4433a80db1cba41ec76581e91c3e10ccb384675823a038416b867501b60f5410182011c12394c9d883931cca1d7c731467585ae039c1e8907b0cea01043a682030db6384a3a6c1eb05ad1b6e02f89468ceb07ac71943d59cba07ac728411d823a0f5479895ff01c2390a1eac11d07aa17ce0718e2287ab0f5c228867107aa04740738e830e0200ec36981b30f021dfc0d0860b2f36252c2418e610973017c2ba894c87ab04741e880e707ae3a0c3c0877f0af615fc0d083d91e6211441ea8f290c161b9453385ed0c663ce43a385311bb50f561eb811d01ce3a0c1ec8f3108a20f440d986470dc2373c6d58483086e398401d83d50ba206ec02f835506924bac11b43d58c8e039c1e881b31d0636ac21b82d70af615fc10081eb1dc63b3c94193b10a763a3479c85211bb504760738e8307ae0f4408e848107aa06cc5df83d91e4e1b6c2198db487b31e043be97cc87ab039c74183d707a2047424082d703661e043bf85750efa15fc0d086d307aa57fc30886af0e0a172c1ec868d1476295421b8453040238d479f83930a1e17cc72284ed14e10f661eb95ff0b960b5c2ef83d908a6080410181eb1c6a381c71983930c8239143af8e4687b30f5c24095ff01ce3a0c30885cb0bea0b5c1e881b31b4e10dc25c803b076e06f491883d88b97038471f44b98c2257fc019802f1c5643ec79f82011c690f66240862703660d3c3be884b10da0f6425c804b0b5660148fc87b487ab039c74183d70e020476240862703661e043bf81a10c161d342f692e114aa114422989550da619d467e81d9047a04741ea85130e8e4e5c874411d88a2))))) (q (q (q (ReplayFast.packedGroup 6 0x3b2c32087691e59086e0f3862d27f63cb431c8f2883730004a359271036a185c2bf83931e7e4e420dac0e300463884aff80e11c0d00be3ea98bd2679008e249800131ce185c0d0867101c606e40118e1f0dc206d40178e18836b387c1aa834f1f7618ec70987011c4609640f59946805f00040d998e701c606e40118e1f0dc217c430d83d1005e384c0da81eb0c72193c7138673116500be0dc80e30046387c3708001282219c41aa8349046e124cc738617073e1e043bf92d70c821c047118e2709022f7c4a298c13295008e0dc8001282219c41aa8349046e639c0d983d7004618f4bae86db0da600bc72b8f011d8a17c4c69402f80460004a08867106aa0d2411b975d0db61b4cc7386390c7a06e430d81b3005e120c7288e651cba0f5402e85f10c9e22cc36792af267e6362017c00131ce008c31c863d282219c41aa8349046e06e4024975d0436503c017421b869e0d5412b8353060a086c06d8e511c960b6c732421b991209a45d14023800250443388355069208dc0dc8493069e008c380821b2eba09741308cc504d22f7a10dc3d704363c121ebc0010493108cc29421b8372124c338870100460004a088355069208dc30b85750afe086c2118f011dfe09245ef82011db20e4c79f8f071ce2142c16bc4eb1bc90926000821b08461214bae8e568437614c12441b98002038cc73861b009206cc2bd834f06a65e9c31886330c6e1b940da842f28d60224b38806126560c1410d81b904c3120c2408e60843736c498e8d3a836b38647118e130cbe120412292e525bd039e79f850a805f3a5475387671d3d008e37086d71e51000600080e30045000601184931d06039c0d987810efe0684000860b2f4e3bac70c803b2f3600bc10d8f0308a20984782894b097206d2130c7810efe18c42f68a670dde3c2a10dc0e72f4e008c2498e8307b21bd4785402f81ce0004bd3802309263a0c36986e507b23c0a000c001005d06d62428e56800300040da83a10046124c741877f0342209410d876b0eca3ccc79d83d905ae18fc346421b87421e042c0857b0aea068478e8f210c221d7cca741b58002008c79395ff0b9500060da821b1d3e000477a81a10efe1e041d0863b089a17b2000c00104c206847dd86151d4909860d080011f7618542bf85750a0e008c22884931d06019413084e71d3909863218bcf07de09843b582011db909862bd857f273a57ca000c02308a21b8433883a109263a0c0d987810efe0684130863b0bda18540008ed10ed63b22000c1eb0c4618ec37085f10f02193c45a923125560004c7293a684c33b3c38081eb17a9086e0da83a10f021dfc0d08e1f1c4618ec2f686151c4a1dac70e41b5804606d470b84511c3e1b5c359867109263a0c1aa834f09a21c0465d8bd50cea09644a2806b26aa5f1cca58e26836b008c36b86b30ce20e842498e8303660d242ba81a1007601940da85f10e02098422895c70cea0f5c10d8e3d0c2a1dac722467597aa1acc1aa834f04ba513c65d824707a909862f880650dae1acc1d0835506920d3c2ba826107ae097472a944f31a63b0a1ebc095010a0084081818884c319c41aa8349046e38dc22a822318ad086e07381a10cea00ec0dd82190af60e840d085750f02160495b85f10046114434388bf108a4b3c7238765153506d601186d70ce23bc42288ef10d66008c2498e830aea15fc3808f1b036a1854795850709ce37520dac1b30046124c7418dab0d660d3c0d08fbb2cae3b2c90882451975008e07383d7036a008c10d871d1e01086e30597a71c3210c4a2381b984923c12011c1b507ae008c07381b303723bac78083970bf6182c10d945f2f8e39c478393d1107a098478586fb0ca9098630d86310c6618dc7828f091d8a197c384819b0f79086e0738ed91dfe086c31987691e11086e0738ed90c16008c3c0877f034217b40ff992512c61b643638f0483735e9c0da81b91e523bc401583d7004617ec0d98355069e571c71f821b11923b7c7948ecb0c52091446981651e35086e0da82612f4e06e47948ef12f8e086c7958ecb009e4cc4c87880884c35e9c03a894503d2086c76541b9836a5e9c1eb87810c7664fc36341b587ae039c0dc81b51dd63bd4c8886f31df506d60dc83d704c206d237fc0612c0106d607386ff036a63bc76c41b58f0206d237fc7810dfe06d60da8e230c761b1c3798e288dff5f1c07399311e0d09860dc864707ae039c0d9807504c23c1437f87452f8e3c1c2ba857f1dfe10e428384e7328a36ea3a2c0e71e0a01d432381b31db2081421c994517911bfe371802284c306e41eb80230be20984be386ff1e6e1dac78f428383e20a0a37fc7810c761b44363823d0da6086c10181b332760a0e02793a684c30e840dc83d70f021dfc0d082610c3617b430a87e51dba1db49b042618c8e01d44a280230be206cc1309231116a4e4a130c64700ea25141d080230be206cc3c0877f03421b8c32788b90606098478f863b0bda1b1c30a86f3269509860d9802b2c9220ec13095cb1d4a068430a947d1085098676b8edd1dca20eca3e8e6e849300ec35981b306aa0d3cc2896d91d8a395c1308249017e329a0dcc3d7005e06d41eb802f0c3a008c36a85f1036606840dc8e170406193c45986cf05063b0c7dd844d8c2a64d2141c24527f9086e2bd857f0c864dfc038939d05de) (ReplayFast.packedGroup 6 0xe7c2bd80011d2e3aa474c8e911d3622f475184810e7e29c439a88f98e463a9245ec0350dde1bac74f821b117a3a8245bc267073e22dc47c84bf146e28ec42b897b06ea49444a5835500023aa437c82329297099c51d8015128a4bac4a3c0bf200923e645b82670bca177c52588f9128a28ec363942c91f322dc1338a4b147617942ef88f8916f17942ef84bb098222dc5338a55119223e636386b91d4522de3c184bb0bca175c26086a7116e0e7c3418679132e29f41ba88c906aa000411948c9898217942ef86c70742005400d8945218243c424480cb200922de8758ea11289099e464826707423a641fb88b71d3d099e47c8945074222dc133494587460e942dc85bb0b0523e646488d3874243041fa90da91931a1c1d0839f214a0fec85448b787e221b62ef85d70cb119d633a83a1073e210c7ca83fb1f2d210e20383f51f3d19d62078674904b06740cf87c290231c8c86b468790221a1c1cf85b90b763a5c8f14811873e429a400c5df0bd21d5a3f2c4a514a91d1615489e28e3b151c54246e1873e0e94c5c4687873e42ca33ac3a1073e10542019142877713b41dd46738bfa2002174c2e9275918b62e885db0d5517fe031852c82571b3c957812b0391172e2fb864e8a73196482988de8a03498c1bf95c289f73ebc0fb8f7889a341e40fa8f6a89870daca5e44b99ed6035c7fc447f86ca19ec2c5878a88db0dacb1e444d88a60d021ecc5fb2401099e13390d121860ff485b43d787ae413c28d90be87af146428b905487ab0f5481d84e7207d0f5627584e9215d0b5e28495170a150b563b3916a84cf099c86284012169099e20983fb217108a6047838b06da1ec210dc1f71d3d08162fb81f7289507c6236860d078e140427d86f90f1e4e542dc84c28373198c97886a6836b06d45f88649178d06d6325864d1b8506ce01a83b881cf165cc53402fa8fe008e011802f1e1a0004c73941703663b6c15c8f150ed61d8407341b38ed21dc4073cf170c663c3a017c0010c2e50441aa8349036a000407381b9282e0ae4a3e98e7036610b4215841f005e0004215842d03e206e4a0b80e70572639c0d9877d040a1da43b887b10de63cb470f89450c8251a20f8c1b30002505c073947d057206e490992710982107c215842d31ce0d241a7877d005e641c102402f9cde3b7c70a8ed91dce1904760847f03e200ba102c7711e5d06e60d981b9242606e4073947d1cea0004a0b82b91dba639c30d81b324e210b4215841f0982387478d8eff07b26464013820500a23c7403f85f1060622e4c7b864f0c721b5478f41b9800250440dc80e728fa39d4000941705723b74c73861b036649c4216842b083e387478d8eff3232009c102805100fe0c0c45c84c90da6193c2f88f1d0df23c920dcc355069211bc236823681cf000430b85750efa15fc0738f3f0a1651acc6b9475097a06e43d88f248373000407386171e7e15d42bf850b31ae51ac216842b28ea11bc25e81b90efa1dac3d88f3c83732ddc70f40e7800206e421580e732823b7a073c001037210ac073876d0fca3c82073c0e71e5506e600083490c2e50441aa81b5ac0663b2073c76f1e35008e0dc800131ce039c10d8641058e0004c73821b0c8218e431f80e7037206d401181b30451098678e87711dc108a61148ec11db24fec77142298ee263bcc6d8f1e843706e40738ee70372637c073c21b036a000430b85750afe0e4c073421b8372191c0da80012822639c30b839f0f021dfc2bd857f0a7251aca3a821b25ae190437391090a6208a45f38bdf17da098424085411dfd08a62bd80010c2e06d429c857f31ce086c3208531282251ac0dc864728ea1e041cf877f25ae442437380490452099c6fa82d51e3e080477183931e7e3cdc2758e7a85ab000430b81b50a72639c10d8641037208a42408eff0eca3c22133c20104c2120476c8eff1e12146ca078e8684c33c1479c85171e3d08a60dc80010c2e06d429c947531ce086c3208781073e1dfc96b857b0afe14c4373941128d6191c8848deb1bca505c11481cf1ab21d442a08f22845359ec66282672942363a10dc00128ea185c0da946b0a7206e432398e728220d541a7821b0dce0964322910904521df45ef8b870d7e3c7c91a876b1e6d08a6000941128d606e43239475043644243738617036a14e40f582c71d8a3b2476783931e7e120476882d71cd9086e00094750c2e06d429c81b90046639ca08857b0afe18e4298821b1e3a3b24791869f0dce07ac3a38bec843715ec0008617036a14e42bf98e70c7214c4a3a81b90046504410d8261045251f479f87e4843715ec0008617036a14e42bf98e70c7214c4a3a81b9004650443bf877d0e6a086a130c57b0002185c0da85390afe14c4a3a81b9004650443bf877d09d61cd413042c783d6080476042299ce239e473f82291cd909867838f331e763b44114c69f0dce145c0f58bec84371dac799869f0dce2f9c6fa81eb31d23b120dcc1b500460004a0b9411069e06e42178f27045206d400081b9085e3c6c1eb8f0131ce06cc10d8ede837306d41eb80230002639ca0b941103660d3c1a9927128d606e41308f031e023b6434f86310c6618dc7828f0905fa3b1436f82d51a8509861308115011909861a4857b06a615fc16382610c66196c298869f0bfe3b843b48f1c84c33b7c78d821b8436)) (q (ReplayFast.packedGroup 6 0x264400d89ff8b4a0de4a9b879d13c5115e2d0845693c71a74b1f49bb803658fa492c9250e8921be1d1839f0d3e21ba4c6c31d12bf0d7c4c6492592be2aa44928a2506be007c00a800d00360c748d28a5d0b2226368f2921a92bf5e0c492c5e50bbe175c2f489ff1cca26344f1892506d6591c9f28cfc924b257c1b585df002a0034492808500ee383c0ef82691ec226ec723935a93c7175c0068e61037a257c00a89e32c8e2f0c49249e393c62aa42eb85e915121cf4394907e9ccb09c44af4bc3810a01dc7af49ff9cc2278c1b5838b06f62f0c18689fe9cc35334a508cfd93fe2a2455485df0bae17a439a8cfc954b16a44ed44638932118a4c8ce61154a09e44c84e638752429a730caa514f25adcab084a7234a13248644e538b3a392e3d58e498d3a55aa723c20b05d1390e34e964e9c7f1ec41c84e3d86f21cda71bd50b0ef538d6006801b31321eac82480b49c5b0e7c1d293d29c570de40c64df5865a4fda6e1c59f0a1d33f63ac872324192f3e1cf83a50e6616742874bc38532175c2f48aa90e6e1c9484f4a7d86b65ebc3354a3ba1fa07a47be49db8efa16948f1494b8e46252a4a8c28b065a0dec17d494b8e4a276a4a2c1f9317524e62528a7c90df168c059847c900312c42da451586f65eca27dd2890b5d115e1d1839f2b2100062cc84fb10de115c26085c50dde1ea42df85a7100200045408a9f0e8e433487784852365115e437826708ae17143d4893888af166443784fb04ce0e8400a839f00361bdc37d84bf0b8228dc51d85a7087e290c06580bf2cbe3fe47fa8ff31ffa1fd428a84571025232621f849b29b921be27d86e18bbe175c32a46878b4e14c227dc94b09f61a1c437877d09f6005400d894501961b82437c95109f7252c27d85e50bae0e841cf8433097621bc35388c9050228345188679142617942ef86c70d72466c798894491930004557486f873e0e84219894b0efa21bc4648a7c90df13ec5e186b910dd2f0e1408a1290df252c2f2839f074210cc2ef86c70efa2514878468784ce292c51d86b90bca177c363886f0d0e43224a5c94b0f5225441d0839f098210ca4a8c2671271252e13385c5097e130451b894b1fae0294928897a9297171426085990b8215ec4a544fb89f6254404749819302299c3418996930319e433d898093db02fca6849518f5a13ec4a889ed07160d3c4a249ed869225124a8c26707420e7c219893889f7099c1d0839f09f610cc2e287ad1273000452746e184ce251c51d44fb87420054006839f09f610e42608085060e0ccc198817302ea27b45e1875b0dc225044a889592a3224f2370c0150bbe4d6c2eb800d037a0e8437089390a822f3c82c9102979f07dc0ef911297870e841d289498b4e14ca370c27f151d13ee13385df0bae005400684fb06660cc44a481bd26b64ab227dc2670bbe00542f489111786252403b84fb29424d6c4f887590e923e247da44fb84ce24444a480770bae00340de84fb04ce24442eb85e90676156c1bd8a3f2ace1cdc3704bc3802a00340434bbf8da6194a5bbc4710d552a6e363825a950b0df496249ed873e0e949ea45fd8bfa63524bbc59711ad2556110960e917b1edc86d4267801a00549c582668daf4e7c2784267873e0e8436b874d07e2177c2eb8653073e0e8436b82670e9a1becc5f474db0ee100c20c840f228d1b5e13386d70e9a1bec4aa83a1073e22f433ac3f508023e6a133c67504cd258e54a872713d925561d0839f30f12536238921c8daf0e7c1d083f10bbe175c36b987b0ca63eba36bc5d70bbe0fc41d0894d07ea1b5a1eed33907b925362eb85df07e20e7c7cc83a11f2a10043298f9a917b3e5445bc40d1f451d361d0839f317d1b5e20686531f45099e1d0839f04ce3e647d083f31f51099e1d0839f04ce0ffc205914484cf0e841cf914f07f2456a117c72321cd00062cc88b700021e0c13388bd0bca177c2df86c70b4e200436b822f21de12044aa46d78bca177c36383a1217a2554242874d1fe908be1d0839f086a17942eb894d14fa29d428b852121aa414436b82d921a6061c1178188929b120c240874d1ffd22f62f285df0742430c85a85bf0d8e169c8648801219a145c1c6474d802a5ad2133c2670bca177c525886f0e9a1b1c51d86b9219121be52585e50bbe0e843638a3b0d7242f23a6c2670d0d000645b80010b891a1e51d8483090246d2000c001116e099c1d083a3073e0e94343886f0b32160c2d38a4310021d1c85890cd129a42fa343c8b700021a1c2eb83a1001a0e7c21a81bd002a00343a646878f5e099c1d0839f0d0e21bc21986f50dde432485690e520fa1144110922304f628348d2897690df099c1d083a3074a16642c185a70f4a290c40088f50e8e1fec86c97a9217d1a1e13383a1073e1a1c85a90a520ea21bc24290b7117a42e43b291b2917b180c36986f52176088422896f70cbe48b2437c6d30b5628ec43788bc8d0f0e8c1cf83a512c61a1c24085990b06169c4008a750e8e42c24b1c26707460e944a690c320ee258c51d85990912160c2d391b30a2e290a4b1c6030f5e0e8400a839f08661bd486395c71fa2258c24492eb1fed258e509894f84f625424a6c3a3073e120451d88bd0ce21144c2f8a54917b0e841d1839f074a16642c185a70866200453a86f50e8e43a2000c8b704ce1e0c2eb83a10bd2) (q (ReplayFast.packedGroup 6 0x261e08d8bce93030d6c4c048ffa37246bc47f498186360e1a4bdc997238e261a4b8c3a111ff1e8c3a085370242064a437c6b9232d17962f2800d064e0c8c4e445e5801a243418e89068bbf07d4711421d8f72436a00fd62d0a925692006c8d3003e006c00a80cb25f20004335800d12720e848d284c91fee432476d90b483bb0dec10e41d986fa4842006c00d2c8e177c2f2886f0bd2175cc01801511fe07744c881d9000219ac4698971211a268c4db85532b5525c600a85df10de23fc0ee85e90eb2234c7f78fff20060914c8a48ff801a627400f486f801a007c1b488d30bbe00541be921127ca4d6a370d65f2d1a26ca0ecc01f000219ac4378a88801b2644000866b0dc2005400688ff003e0dec04294a10bae06f4bd988d30bbe006c4378a890b6a22748df897101964be40ec8ed90df64ab24b8c967243624f24a6c4fb296923fe000866b1322007c4378a890dc216d444d91af237252d4b2f89f28dc3007c000866b234a1f92164ca670d72295210ec32d28a9007e1b5801f0b4a26ec1b5801f0b4a08743cf86e1303a00044c882c906f60cb411442c9803e276c00082c912f5087610e894d003f1b84164800104ce19ac4b8836b043a0e8400f8015001a006c4c084bd016a5a6447f80cb26e615bc08f94a113f6620449049818bae17a439a8a4f147e247440849718dc200043359871043a124c2da889b237225c4b2f898692e30004335821d09261b84c3885b5113a46fc743847f06ca533c54746e18b3e175c2f494cd0dc2264439b94fe8dc30054164800d010a087437095d312e125ee2ef85e90eb20e8400f8015028a14dc2d449718002132a4a5c0bf130d244687c81f32b9d1cf6a5a92892a7d1c762a9871c859300342eb81bb043a2444b23873d124a0b244a5800d0bae06ec87a907f12b21bec49a81f721bd256687a907f0df2088487342c986660b22488c0010bbe175c32a85e906d61cf449287b128861d644ce473dac8e0dac10e800d003648742d2825f016a11c4c0e879e8db352d450143a382e614da10ec6d91cee0e8c000866b043a62642eb800d073e0e942d1958d23ae06fcab1891120ee25c42ef85e90eb2175c39e894b230d24462528a711296175c2f4873d0aa6435a1d1c21d07460e7c48885a308ed244636c83a1002a0e7cb92843490db226c3e5d1b92cbd120e2418ee1219212247fb448391a63b8424084831ffd1b6636c8267149609e44bd46d984ce1b6237ec58b0f961e2a36cc0010cd60874c4c83a3073e25ec527858b06ca617c338878b11ba239c8d7887d000219ac2c594b513e2558c48886ab8ac216ca10ec0010cd60874732821d0bbe175c32c85e50bae1b6451286aa8db31b6410e88d307420e7c8af918522a645f41fb8a252bc91b6643686d90dc621b410e88d30ce2260437e8a370db2175c006839f0036299c4cb8959044641dc0df974b151e0ea405a8fdc8dfb1eac37e498190da28944c0486d843a21b236cc21d144a234c8bf839f0db2454251bc97b146e19f452546d9930219c42eb800d0db2299c52589970752088454790772e9606fa4acc2210dc6265a10ece77043a003400d80b5308d0876006801b016a00044c8836b0cd63bec1f883a1002a289410e808520ee4f94b4c955b0ade6204778854712b13bc62f285d70d5e234c1d0839f229e456c8bb91790bf6571c77884891fc24c9c80e4efb80021f943354a2591a617942eb87050e021eac35749fb8bbe0e8400f80150bd21d640a2853713f6289277cc43f1deb1afc060c0c129a1139e0118eb31d5e139c75d4ef38046088483b4ef19502295434189869cff0d5473f4ee786f6559a772c33123e93b8646983a1216a3fd424290bc9dbf02fcaaf4edb891202f44d94ed99f0641da761c7a51d1f47f494b4e7d8f521e74b4c48d391a6277e000866a922b07d40ef81f71f09234e48a88d312c60444ac0892491a739f446986b314b24a320edc36903b5245673e88d30d661e9447a887d315224542c4928c93170cc48fd495992b2277c0d5898a9cfb234c3f2c4b10fc9399625884b5146d37d62b7853a9b870d9c6fa45c78b8e5eca4b1c39f074a04446e148d392c6112cb5b86d307420e8c1cf8e650b46234cc2f84770dd645548b091831cfa188455795ff20ed234eb5b8963097a5adc37986ed2a6e1acc469858b2519234e4698a4e9d1b08849114aaf8bea00d40fb944494db07dc83b496387460e7c249985f2d6e1a7c338849308ae2974ba988ef237e162c3c58365094a261a4a5c94b12c5267687b90e30ebe43d24c0c981155e267433e8a6c9d0f2abc4ce827312cd3a0e8d284c89cff008c1194e7d87420e7c8aa916107ee460a0edca8503b647ea73dd1af0f4939e60118355069208ca73bc5df0bae0e841cf8655086539ce0af903691ff24c448a891910ae23fa738d5f52c5927ee093812913f525c64e28941035625c249cc4b71271234e1cf88d3216539b625b84b5149539961d1839f0de21ba4c2f4e61a7e616c2287c11b0a1d391e23283869c6b125c2da491d8ac2154c48e4cfda9aa22725e1c89b0b6d2aa634d95369513162c2c48a6c94f349342d84a5d894a2a02512cfe901aa3f22490c5610a8e24824c8ce35243924962eb85e90e6e533439a474580465062335c7451322249452e87ab144a0d6c33588312372597c53c4a5d924a) (ReplayFast.packedGroup 6 0x1b9c1aa834f03d62f24375825916f609142f9411d9d2e15d42c084750842008c27383b30c32187c3f2811d00021f9437180230f021dfc22884091b5614b451987011d7617b431c875f1d791f96000802306aa0d2411987810efe3ad4787822108a21b946208c5712fa0fcc380992b0bd9187e00085750b0211d40118355069208cc3c0877f0c3617b430f8eb51e1e0884228897c8c3f068c31198fd1d8e114451943b38842139c2ba858108ea008c1aa834904661f941d9861f0c4663f445d84511882088475e97f91d5522ee78b97f91d8d1f9638c802306aa0d241198421060e3ad4787822108a21b946208c57080e1c043bd86b31cf623321d9c5750b0211d40118355069208ccc7e86e30bf6008c296907708a2310413880230efa193ca2288b5006648c473583b30576139439c452d8dc617ec01a82212b81139e011877d1e223adc79386e7006a180c0fb840909ce14b497788b5246249bc0d981af09ca585a296c61f0c4643a4bfc8ecc89cf000479380230f021dfc30c8f3309ce186c31185ed03463b32273c0231d6e180c01a92ef116a48c493781b30e4e06ba210c0011d52008c3c083550b021dfc1a485750842068c31b85ed0cb6578c99286090dde1bec119847509ce14b474b8ea100463a441108b67188207d4228845b1c364c9c71d452d80d215d42c084750fca14b4963925b1dd51f9600085750b0211d43bf8781034617b42f797f90fca3c4478a8f170e123c4c011907703320e5c32f86250f7a22ec3ff88ad12aa38ec0fa93271c351f961f9840b00d214b492d8e188a5b0d242ba852d264e06322efc2231c61139e00084210c6e3aa432d83550dde0d3c12e95c300c61bec92d877f0f02068c2f68609264a5fe41aa834f04ba58147a685df09ce07d4adb8e2489cf58142bf85750a0e008c2c0857b271a41dc27390071b5d177e5bd86d917811086754878106aa0d3c3f285df08421bec32d45df8c6a523437791c4884318d4af1932508424e3c1aa834f04b2008c1a48233121a177c48389191e1a102c70e4919881e101c70d490792322484110890725aa3b32490c57f0aea141c0118eab09ce091465449198afe15d42838b67188a241c27345df80460d541a482331d72177c7118f1f1e26247420a8b66921b3bb40718e16920f077c0fa8e128fcb3aa43f289070afe15ec298802306aa0d241a7865b0dde1bd437d8259046624347638ec91da63b3c1fd84810a2e36c2486c90d123224741228b7b16fe0f4c5c1491d80463ae41108f309233008c0ef82631d6641dc75e851707f632aa486c023121a077c7598eb91d7a145c1228c02921b2dac5b383d316dd241e76280231d620d541a4834f0cb61bbc37a81df04b23c141198f03048a08845af47e58af615fcb8692ed0efe18cc3ab471d8d7e2f02335c035246249bc0d98729035d17a63a48ba08baf36f4a758d028a8712942da450f863639c2241c4d70a0d11a60c685090a16010c30984690795115e8268f6302a640e21d2c3a115720c7455a43a186460c9c5c6439fad0a5f3c3cf426784ce0e7c5f2854917c50e7e2aa854317d5099e5608ac50a7a2b0a00ac009264100360068f6d03d2422a006c20303d63d82000c0010cd6143c1cf800d002a0e8413385532c9628fa1d0c4570bae0054000866b0a1e1d241d08121027e56642c389f68743143c22b8483074a0e843a080151bea475a241c7410bd200343a489f10906271236cd4d723624a722f4c0150742143c09f85368907000433585e906b612d4a2b438d86b6515a00ac015071a115c00085470cd5115e000866b0f4623d443e800d2c5616dc2c584931cca39b422b8a5c871b000433587a311ea21f40068a430593157400dc4b50b6d00563a380010cd617a40068a430aba628c5528a9e801b003400a801b0196120c4a785e8801b0034000866b0742124c25e87e50b6a226c8d788ff000219aca8498c914e90036000866b0e3a162c2c4800d23721fec44d88f50f461e9473b82c90926537c1c6400d800219ac38e87e50b1600343dc86d88fcb0004335850f073e0e94ac68a588db3065448395bb0fca252a164c00d00021ee42f4850f07421d0429b8121027e064c3fd88f50f4a1b6416482770d7225ecadd8a808e3b00043358e77092616d444d91b9235e25c4000866b0a1e0e7c1d2890d2b1a1c72486c001001a0872483d65f1501234e0cc8603006a54ba3f2c2750bd11b86145949c8bd300342eb8a19000219ac00685530dc1175ea66850f0bae17a48cf8e3d12c51b86ad38a128907234c241450f8a1e277a2f2c7230b1e23aa287c50f0bca247408d8e2c8bcb143c49085e50ac21b841d0890706b60e1c47f88308dc32434287c7e5124a003437087e51462162c2d9889d237e486c4e485ab0f6a143cb598a188a1f0e7c1d2859f0a1d1f9600686e112321f942d985b70b12124c22b8a0c8fcb1b843f24919801a1b8451584b70b6e1f9644d91b913211b86c5187e50dc2633c2d985b7152a296424984b708ae2a3a370c89b237224c4370965f12311b863be889b235e52d48dc8327127209d413d86e11282094449a493184f6259a3f2d8a30fca24c41938a5d0b6e533449c47e5930e179449c85b7092612943f24939914e20e41c3827b06b624f23f2c9d506b6515c49c84570fc92646006965f1425243600685611219)))) (q (q (ReplayFast.packedGroup 6 0xbec70682d317150a0e011835306921c6416282c7083210147598eff00521c74a2c861f0ffe14bc367936d1d110986150811d00460a7c3be8ea906920d3c1a998f7323a0a0c130990685074efc161902084c31b4c01182830ee238747598ec91dde188c29680e304c21be47864283b1ee008c76e8ead1c2a3b0476b85f70506188c02796130a5a08f4771960704c10bf601f9466853f1f94150811d1d52008c1a4834f06a60b1c14f87bd26fa0b0cc7a8e911d263a54734852f05360bf4ae48ea68f7b0d3c1a982fb00460b1c1aa834931ea63ec7408e931d2a587437c82d30462177c5b1429f869e047415082c706a60a7c9be82fb17423a0474982d31d290a7e08e802306920d4c1618b8f0f7a0a7a45dd4ab0a65202e2bd857f2dd6640a3f2c11d32123aa23dec77f0aea1df42bf87370e72184c284475d8e724084284471d9dba0a74790461f86a60d3c17e8edd1d92187c791471b8e361c74608867918351c76341867b1a151c6e6868c1d0cfa349a335ce270046384470a834f06a6384c17e861f83c25722150ce9f1d52047415045f18f021df430286a688eb0c3cb4342a1869e0d241c5857b0aea1df43d9875d0df616fa14fc02305423ab475d829f1cd50a86961829d054239ba210c60506550ece31b96fa86571bd4354411d823a108474f411d823a3aa43be847506560ecc2f886f30f62484c26345f189ce0d541a7825916f617c438e8ece8be3091475143b388323a72195c3b31d52047423a871b06560d541a7825909ce008c1a48e131c461b741228b870df208cc3358b5e865715ec2bf94ab065605ccc7f432b80ca0d242ba832a87673aa408e861f0be211d427383b30fca100445d849308420d541a782590802139cc868ec90f7a202c78f48bb8efe15ec2bf88bb1e451f963bf857b0afe3c243f288bba4064bb49d447e58fca3b141aa834f04b23c14405c24516bd187e2f8861f0eca3bfa3f2c0231d621df4110821f1e0638e437c97788f7b008c75982210f790ece1d998f08f7b6374c78461f88021d7c1a4857531e23c849df81888be311d408e85f11d323a4c3a4847509ce648a2f8c4e7004617c47098e111c4e38642fb8b0d2bba645a2f8c4e700463a9c749861f0bee17d42f88eaf2b9a3ada30fce99161a577431c8ea289cf008c0fb81eb1d5511de01181f70406384223ad7f91d4e1d9474e445582e60232195d715031506cec9c841708323c3208ec11d0366477c19541b3823a06cc01e910106aa0d3c22a82592dfe095a22ac421023a11d43de84e70766115430f8e5d1ca211dc3f244558b0215d4981847b0bbe31047508e9b08aa38ba3f2c6db1cba394472c8e5f1cae17dc373822100ba4e9c36c8c428f7b139c21081b308ea018c02f8e4d0c3f036c30f46db83ee077c765461f9e1e3c4476385f70dc6634a273c421023a06cc1d98355069e139c031806500be187c12b86db04861c7c06d85f28e3f02fc5ff46db8db63972273c11d09ce06ca36dce5907fa395a30fcecb1d8a0ff476344e7807a022223bd3650e0211dc273861f180e331448e8221090a397a30fc5810af615d42bf824324e5139e2f98f133292396223bc6e70dc63c420d9c11d07661084011847709ce06cc83b8eb51c22105c1018b668367187c0d946af8c42172a30fc80b03ee2d9a273c02309ce477c30f90771c22037c718461f843e3a2c71d44e78be6038c3354477823a1084754847709ce187c335c0231c220884710461f9d52108408e847709ce038c2f9cef31e21139e1e88023036617cc83b8e1b03ee00a427388948be706cc01183b308ee038c70881f70dce17cca46870116e517ce0d980230766038c70881f724b638241aa834f04ae57bc70945df804617cc2ef8eb68be7088410f8e4089cf1ffc36785f31d8e068c7dd861309cd17ce027992688ef0ecc3c0877f0efa183c8ef86a90d5e1bacc3581b308ee386c06e8e3a88ef0d541a782590be607ac23b45f38046384c7558ecf28da38ca23bc02308ee17cc70880dd1c6117ce10f8e8a88ef2d9c5af8417048a388a0d9c1b31e1d0ece0118355069208c48ef8e7e8367038c70f419980ca021a08ec4211d3e047475480230f021df40cc90771dda00d430181f707663c4c30e86dd08ee63f49cc8aaf116a112c918926f0d5e06cc0d7860d09ca36f478a4477804641dc0fb8eed006a086444a926f116a63f49cc43b39dda008c83b87810efa1bac1d98e1b082217cc10c86ad2fa65dac225823d1e2a516c41e86cf27fa11da2f9c4110dd6008c83b80350f021df4911889508961ffc0dc86a70d9e08f430693fd09cf3c5423bc75f11750ece1d98781069e1df436684e70bb256e490b86a7291a086422598f324450ece01183550b020d242ba877d08ed066608e8ea900460d542c083490aea1df43738e9708120ecc0cc86eb148e139c23bc4772bc1139e27386db000200dc1a9857f012a460404344e780be1b6a0cccea3033211d60118e908333187420485f50dce1e043be81f7155e172c22588b5116649bcb0782190d5e1834752803524de06bc91881b303320e5c3be866b0e3e36dc35e87bc87673aa408e8e9708121b9c3c083b301c611d495c8e2288eb008c70881f7006a17d43c0877d0c3a4e6455788b5089648c493781b32c1e06bc10c86af0c1a1c9c71243b38766038c70943b38812) (q (ReplayFast.packedGroup 6 0x17642f5877d0e6e068433d8a1304423aea0fcc1a1065617642f589f70efa1cdc0fc8ebb03463b440ef8932865727dc1a4838b145627dc196895313ee17ac2f087590bb219540d181a106563b540ef8ebe86571df42f385d9034606940d086ef065609645188eb91d563af41228749134128c60d181df1da63b343a4822112dd254e1968952945727dc51294a10bc217ac3ac893f0e92254cc7b8f2c92a70ccc18394cd12a528960d181a109ce1b6c75a49538efa25944a9893311f624fc1b294ae93d327a4555867d14d127a6341867b14c5275e4f4872513ad28660f58f7a941b283451d4a1393ca1c945554a0d83ea077c7c34a01944e0344507499384ea0a044c949f3932609944de49dfa9c6476c4c0479d80160064a74879d016926662c688c892db163421f946086331df450041f992da1c944cc41e393e628340fc893303c609ec4b941f99266284c4ef800b003202d449981a3002606840fc95452e4a25cca01831912d928361388a0d2a8a4432509c1a303423f2c7e681e11f9d2836138910d03c717640d1800b034a004c2f581a703420dec1b58331065a0d5c042877d1d223a4c707873703c63a9449dc93b0e4a25924f9ca0d13e602940518a1306860994b1089a8942728344f98a19142615d44fb4a1981464894509c27504ca269a506c37f2ebd27ce4f98932940705747b54a0186f247ca4f4c9e90e4e2a424ebc72313ad27ee1bd89f786d647ca4f9c27104f609a44b9896b13e30df4baf49df8346068483981df2109276e24c94f493ab3d1c7a08f4b01ba3f023b1c76322661d8489e47638ec61da48c749c9896e12945a444af8b5612bca3d8b3e895f128c2578b36938b2afc0688ac6907f097441f825690871d34c4a8843137719d47ca49b7af76226a4d9c02306aa39fc11886eb11c11d2e099830d0e96474a4ced5f50325265e2c983bd247215f42844991822a56f24bec58f10251a3e85090990eca426a2b5c45f0ad613c2109c2130d1d259e0e8825a8a8b151400d455982521524acc42838ab230b414189968ab313346b491a51a9e16242ac44cd850616644c889670f660a0c69a8d591366353c21f849b13222c64b87897d017e597c6b28ce723661fe43fe85a7299a1d043e78d5f091a589c1e884cd0a612646ac38ce712fb0a0c69a831d06b60e1c4dd883092cf2c642e085a702923594094896692f71c9c475428392f635a42cc828306d6062407c96471abe27143d68d6d0b1e561c673872911d635942d3899112fa26da4bdc2832c8e357c2c38559b1923562141c2830b3216943d889c485070a0c6b4899d16320a0c6b4836b031203e4c54889f0fda1584b848baa85070dac0c48b19138a1eb46b6970f1aca169c98c82831abe533426b8ce72c8a237490d85910ab2353a141cd6d09ca1c8c2ad897b21ae0b0415d96af306e41e484c90d906521d9c8689315236e10948548431216e0a0c7b549c586d652f46ac86d9192126ee8dc965f1ab126de8d28d4e82330de42d281192b3d26ce1358275192230b44d1c6a52cc126762528d5889e74e7c27947ef82da1fbc1c34559963216642df84bb1a8601e48d28c2d1ab2156467389910ac6280405f8ff91ed609d402f846d1a69156658c8079140253341b88d5f0d62156449280bf1ff2017c7b549918b32170414c899112f62c624c8c2991abe16642e08c2d0b7e25f46a784bb2ea2350c13a8d350f5a35b439c8bab036e1ca42ab81ab220d25f62cc897d0b82356421f8991185a215c6b687ad132f09d469a4991ab0e339c50087e513223bd4648499180224944056820b017e534435989871a6a0df4470498786b65ec4b2f497d892616fa4bdcce71abe156c4bd8d350f5a35b439c872921ad25ee673855b02a20e0c18d83392131086e0118e7f1d2217c410d49718d664be20b4c1690325259e289875b0a9e1d1c8364963825252b2041c083010200824a7c1e92661252e034948e9283025401f8000927b01ac1f44939a19a400c06c8f72832302fc21f849b032124d62d393b88caf181432b493180865a141e786130f3d0ed637583b4800300048e1446d800211b2492c00130fd24860008f90923b0004c0d491980025afa486c00127d9241e000963c91c30004a79483f800257523f2c0012a3d1a36000868c8fb30004b2641138002044a3dec0012b5d1c76000919c8d2f000434b466b800256b2315c0012495187e00092e88bdb000496b452f80024a6a1cac0010729147600085ec8043000401042c7a4ce176c22442a18f625c8214fc065276d0a76022941a853720fca42428380a20fe43ec86030c5600a43b1828300fe0c8c0d787ff10064abc42295fb2bae4d4c1db851d0b1a50f4aca428387f21f5c3ea9231255e4d4c1db95fb2bae1634267943d23c10986bca962283e3163ca9941b3807a0f2208ec1b3054204740f8877f0af615fc47098f6844b03b40b78039276507c692d81b385420474754802306aa0d241a982c7053e09840d9829d0a5e0a0c14d8e111c3a38942068e170c264efc0f888af0586382c7108e070472089214dc02306aa16041a4857b0aea0d4c2bf841908223acc7908eef0c264efc0f888af058639d478e82392c62089614d822516c114be76e84191c290a7670984191d910a0e011835306921c6416282c7069e0a0c7088e1d053a10043358e190a5e) (ReplayFast.packedGroup 6 0x50ec38c86d30ace151c3a395092b4e46cc47888f5016e02ec44287cd10fa148c3b994df07fa4d043108493109e22e42e593c6870b591c1c245d9896e1336a6f84abaa56226a1c2c2c506570444b6b4319894a12dc5ef42c5858a2eec13a8b72858b0a0413c8b64848f477c0fc41158b16161c5f48115177a591c5648be1034f1584ad341158b1662145f080d117ea09ac13a8b8916ea007610596628027391c2d9400b803a002c009801902290696123902f0486446208ac36930fa19c40d281a10462028c05981a7022a26fc4cf89a906c616443c588e510be59a44d74115858a0dec2f385d9022a1a9a162c5e70bb21a9c33882c5137e267c4d489a106c61644a62878a858b068cbe582c50dd624a20d3c5e70bb20da4c3e81a5034208c405986a7034652840d38115299a5c8cbe58389058b424c1219004834f268451295f11205004e00581a700250b0e3be97d0834f09ac13d89368027002c0094115a3e6068c7498ea9048a1bac5094013934e09a44a1400b803a045400589f100260dd4c3e4013803228b40d281a10ce2004c34f8a090b220dd411880a3034e239442f9669141d069e0d381a10f161e141b187192d3e271a009c0190bce17640d281a10d4e02cc1ba82308017006400e81a3034a004c0d0800b06d22a1497582308017045400e85e70bb206940d0890906ea61f411880b30d4e250c2f081a30016004c03b80850586077c48a95e31f150b0e0d181a11efe3ddc37a8a18822b00740d181a50342045418c8307070a00641ba987d046219c4059832b058a0b0c46e432b864e24b218cc5e70bc217640d181a50bd6069c0d0801906ea61f411880b30d4e0c6412c890d0dd63aa218cc01906fe0c641af892d2be2281208ac01d04f606940d0837530fa08c4059811506be0cac4fd89648657179c2ec832a822b06940d08375046202ccc3e85e70bb20454195c0190d4d04560d0837513f65d7c1bf8319060e04544e1431983460c62162c1a703421e1cbf687190b220b14195401d803a1e7218cc9f7070d0b6e8d398c684c712ac73141e38f7254da00cc3790632279447e801906fe28c450a81e28033279447e8263138e00643fa965f141d098e4f288fd13de1334510825f299a609c1314019902e26f438c89e511fa0de42d28019140225cc504969930fa13344f288fd1442162451384b7137a27bc0d1878f2c86613c849889b05b648524b9c9e511fa26f438c89ef050e560407c8972940327944f782872b0203e45008973a34a25cc1b0830d054928061bc85a5003228724dec3790b4a00643cf89bd2e3a278a4dec8fd13ca28024c9c309050e5fc247ec993099a0a0447e8aa09327068c135828111fa264c4de91a51456298c2c498312eb64a3247ec27506f216942ec85eb00322854b1f81e32e3a23f48cf825f0e752876b4c8a158d3a61f24fdc3771c85279600c89e50f5662641b685a51c925a624f2c31906fa27944de827f126d279618c837d2f96179c2f086c9034624a605e8fef048a3ffa3ced86104f609c44b944cd8032165c1bc84cd29d239f2266c79d063227944fd837f05021334af8892893f727ec3ce49e58f3a27944fdc26b050226f24f2c31906fe1e74ac38379233e27944fd82811515279614089e493f71e741bc8a430e4e17ac2f0875921e60a04519479d86320de42f085eb0f3a1ea43d689fb2b0e467c52189c7142a1c9c51b837f143a1d648794a378bce17844d397cb0d9228dc05e902c93f71e743d687a906322424af88a3106fe27ba3ced59706f21df43ce89fb011e290c51fcee906751e761bc921d0f3a28fc18c4a438bb217acac3980c947f289c2f085eb04da269c1bf89ef0eb21d2487b4a1d8346069c3a087490e8e27bc50e813f14770dfc1824a37944e1aec4d3479d8f521e72519c749099928c64d396e7144d28ae25884b714c52896199811493870c7418889c2942706940d38ea306ad04560d381a1022927de41882c3a37246bc4a9411585860454b9149f38b1626324f4c73f0b2652ca4ebc22304423f2a4e6c21f283925be2c596ee92d7605c4184953832a5d6c3d248fd91fa57c44b7493f8b4e14d249dd1bf2aed24ce2b088fb8b1616ca39ac555319917ce1b898a484c7619c50a41f98b4a38aa0e1c365248100762f581f906f617843ac89330be60df40d18013003a1cd41998145038624dc47d8749024e417412182452a91070e0d181a10e92070c481812720b6077c82e41c38346098c0e188fd024e417239ac1a103f20d0c2f981a705860b142ec85eb0e6a07e41be954113e609b413c896a926707e41bd896f126624fa39ac11b0e6924ce1bd837d04c62682354c58b051917ce2f9826504d224ca2f9c1f906fa25ac4cf837b06fa26842f085eb03421d643a49081035624da2efc6bf018e552a123c247048a4022195c725139907e62ec800b0bd600644fb877d0aea0d242c0832b0e6e07e42f983910f62047436986a913ae24ec2ef86e5016924ee19589f70efa17642f5873703f20d241c885f30f621b4c35485e70842289449d46e5897a59da354c11d07e21df42f381a303423aec768821f0442391479994350842112c2398f2b1dee188c55745f393ee0d241c881f9065617644fb877d0bce1ebc08e86a907e2284c4f4895324262aac37285f2942717642f5877d0e6e3ccc13c8a1292a7))) (q (ReplayFast.packedGroup 6 0x420410f803d00524404848402f8c2e012401390e101ae3dcc1248063005e1d1485f863d00ae43bc244985107e24d0406a884d1faa230caff913f21d1092606b8f730c2e009c8709091265220344278249217e2104866842d115e110222ac9a921b1087e06b8f72804f009c801821f219a5194220c0d51fa9087e013814b81b6400a013c02700be3dcc069c14b0199009e86c9277217e087c84084551ee6249484881e92082058401395e90882100c82a851303d2013c03f87d50d9e4d1c1679495047a034a22ac049085e5b6210fc21f219a51942158fd501ba3dcc01e96d8843f00a484888d9134100b60b790408053087c85880291ee600b485f8409807a26f21a0c5911319087e1a0821f21990d061a0900300523dcc01690bf03be1024877948d07e210a422690e11faa188c37393fe88130d0480180291ee600b485f81df0c521b7c204844d1faa00dc9ff90e108522712204c02d217e00a47b9806507e2102493590e0843f0d04801803500523dcc01690bf03be51443b990e121de087c44a926f116a4e64227c40d21b1087e10c8221043e43a47ea8471264d0d0601690bf00523dcc03280d51faa00dc06d90cd084e02220d4c77321dd024e8669451035900a601481a921c100a601490b10c06013c01690bf0c46104429680931196038c874823d21de1b2c8664029809e00b485f81df03524384311802926624ca48779003291a107c066402980522024367926f138e51dc2fe83f11faa477c87441ad81ae400a0d4c02d217e035c8019451019b038c866409383be188c20893fd0d9e271a016c093005a03347b983ff07f24334858814ba8ca04aa066c02d019a42c41fa90d8819b00b406690cd07f64362066c0930c1200b41f8805d03be5734a3290e91faa06b43ff86cf2662511c877402d812618bc02e81df035203347b9802d219a10c40a590b12b9a519487482351faa275c0d687ff0d9e4cc40e390ef04da1bc4625414b812603347b9802d219a10c41e881df1386052c22a90a0819b038c86680cd025703747ea40cd8052024c0ef94652162180c06687ff107a035c2fe92a928b6400c8748219089626ba066c62f00ba1b3c99881c721de08f4af54093a1c204ac0668f7301c6037404990cc819b43842fb812b2bba18bc0ef802d219a0334a3b89430ffe200c37186cf255e2114874932925be4b6cae690b10682586422c844f13b6133ca45412ba1c218bc0ef83f1080a0ff41fb8f73219a42c4066803d011251dc02f87ff20061b3c9e740cda1c2024c20090d881273f542fb862f00ba077c3748f730052271c36788a527fa400c11e8095019a019c82a812b012601fa4e3c0290bee1ffc45992a904f2193a374c5f70c5e077c30087ff107a22cc32786d30dc643a487b95cd216200d4b079619035e08642728727265e43ca300c6cf26ce4ca4801402d8c5e077c9049003005a43842fb944b039222cc9b38fd4805b077c904900300be00b47ea803726ce1ffc41e9467280e42c2016c1df27f643bc317805d0352028c226821f216210bc4e3802d0ffe1b3c0e3823d26a208d462586ef21ed00b601686310bfa180487490f30dd246da4e3c62f0392438431881df089a42c43048bbe83931b9c4a1414b82964104a1290d8829718bc02e82251012212c0e4814b25b527169c796d11387077c86c89bf8a6e0f5c5e2496d893625b24dec065084602224d7c6f7260256d435649a98ee242824d3c16102b641044a090549343038c7b9499f8b2210fc2b6497386f2621a4b2c2b92875253e2079384928707dca1549378c9a01ec2ab8fae85bf0d6c16f46e58b361b92287c35b0a1d0a76011829c877700cc1dd4675880619d2496c0632e4924960119462922b008ca0d4909809e253a37fc0390dfd120e2c9848290830ff442049038b425d1247ec60720511e7601194308d271a4cb334773884e4ed22f5c0231d69179e0118e4e8127077c04943a18efa5b8a1c2c37f30210b7e18482de852b0704a02426786e2249208cc3612fe9045ea668116803300641c281510b5604642c3829517c6099c0949624852b53340a8833f0742158484c4019870a04643ce81150032161c14a8115299a05442d5833f0742428c3dc871d3092426214acbb50bce0a045f341198f3a04542c398990bd61dcc08a83850f3a0db42c297450232626400c8bdf096e62a444d91b9235e4a7cb468ba316fe06540c987a50f4602dc09086b30e825dec10991f7039a073c010852f052a14723cec589179a1dce0d38385822a16241c287730f3a2f4455e96cf2c8e1ccc5d88b91063a0d6c1c388312372597c5e6479d8ee6045400c879d0d366264ba588fd0e3a240c5d98bc1172612d42ae838c920704543ce8773003223f438e9899120660acad34903817e12943ce8773022a006447e871d0ad2569cb2f98490ff2044419587df0f9e07e424680a301ca09d42018b6691fb1dcc08a879d31320e145618bb7065609d45b7479d8ee60e143ce8ac317da591c1408bb68f3b04543b985ab0f3a07e44e2964b2c8e11cc0f1479d822227123b9c1150b0e60ec2f385eb97ce03445ec45e786f26264b8e8bb504ea2db4b6b947d17b227ec36c8b80870b16241c285472b4e2f321c2c3850b0e151cad38bd88bc30de4b409536870b0e142a395a7157d0e1608a83850d365d2c1bc81192e3a) (q (ReplayFast.packedGroup 6 0xb4043404d805242040269853217d013601390b10062438431185f5009a193c45a923107b23f5430088b2809b00c437190e0806300c4848861721b20134820945f00b5013603f863121de01347b99409217e00ec028808b219a10c4b6c865b20061bdc9c495c521d1022e03f863121de01347b99409217e01440189091004e42c424092df109648c49ee845108a643a4aff8fd480ff01347b99409217e00ec02880312122009c858807f28be0e4c82090f327a220f495792db281e0f5a03fd0a1009a3dcca298431219a502485f860b00a200c4848865521ee1bbc877848103ce44c202dd0a128fa1162028c04d1ee6009c85883f121b20fd49c790be809b009c858804d081e4362026c031212207a401390b10062424486c804d20820144027829b0bf6016a026c04d214200c4848945f0c2d016e9a790e880a300c484881e921de436402690a10062424402780512102517c82093a10faa1b3c484404d8062424401390b10056013402d880d060601fa026c027009a42c202dc0312122009c858802b00b6211c3ed807fab96436202dc051210200c484881ed009e009c858802b00b642fc03f905500de43649369649219a43cc04985c90bf6071c04590e88127009c85883b728461144229904121d264f47ea407f80b642fc018909103da013c01390b100560b4ca1f85cd038a18a41db823d21de4d4487484510125016e018909103da013c01390b10056228ca4a934720aa08f4167805b10a21f6c03f8151019206b202dc031212207b49a382d1292a08f4451805121024b6c96f805b21d24d44b8b405b809e009c858802b033617ecc6183b7099e163421f805b10e21f5c44295cb0a4d022e11e803121224d44b93405b887e41540d0802721620e5c26783ad0b1a21c444285272846410402d80450f7e024406280012005016e26980eb2c4d014601882ac809b0fe42058093217d00c606690810116016c0268f73004e42c401890410066035c0fa900328a242fc1fc80510ce6584487490f30dee1382066c04d1ee6037406b8fd520060104034891481170134024405b809a3dcc018904102be054c850934520a901360268fd500b60354801405b809a3f5401390b10f3a420430186370062410483d90ef01c24334218865721d2116c45688bf108a4c941dd90f2809b009c858879d2102180c03195c30c6e5bec1bf82cf0062410401b80cd009a41ec12588e12816440404290bf07e204dc86c905500b6022a066c431289101368018063219a01340669381217d033682a8053004e42c43ce90810c0618dcb7d82cf006241041e883f321b2022e1eb87e6809b00dc01390b10f3a420431b96fb00c600c482093452142022c85f83f3004e42c486c81f3284900c60188513009a3dcc0c190d90dfe0f5a026c0cd006218dc01390b1009a3dcc01580d307e2109486c90bf07ae01449a2806d21420a740ff81652102253c03f90f30fae181c93781c90ca9034e86c804d1ee600c428983ed03460f5c06b900301ba17f2026c0310a2610c40c190d926fa0f5a018c03128be4204069804d1ee610c42ff404d804e42c401a934520aa013409588470fb64364207815b03ea01fa0e4c02721621bdc87481f512a904ae09586fb21ed04ae01390b109c24364b2490f281a7034c4ad95c300c624e2069c03101a63dcc031803902ea0212069c0310c6e3a9c06990032d36092c17480dd03023f52069c0d9219900c6069812b00623dcc8508637004e42c4034907b053a43bc0ff908101c64334a288657217e43a41fc80510c4e255495883da825700c47b9812b217e1094066412b80623dcc02883f12142009c85881ff01a601a483d829d21de420431383db01ba212c7ea923124de0bf2069d003043e00c637f80632b8618dcb7d837f0f3a420401c90a10346009c85882ff0522008401883f10862433406d9003012a3f540f9844c806300e4880402781a63dcc01890e1004e236484840278256009c01890e121b2034c7b9842f26fa0f5c29b905500524204a2f90a103ce0a52018c0312102034c7b985cb085a433486c83f1025642fc3108027040a22cc957923f1082415480180292122068c4a081c91fa90816018908101a63dcc2e5842d219a04ac10290be8257034c7b9961b0846172c87040d38256034c87044598ede43ca095c02702564fa422c412b819a11bc0954617805242022fec9411fa9172e01393bf08b343cc220c76b21b10ab60149090853f496c8484249a1b226a41c980578ed643ca024c0cd1ee500be87b82ad21e5009e01390e1005e4204018c04921b21dac3b890f312ca4282017c02f2006009c8709041006207dc02b845921d2092445a926f28ee22547ea8219008611cc98042499ee600a484890e103ee092485f829f01ba1b747ea90ef012a252a124c029212243840fb86430882092432182530cc61b4222ccf730052424487081f700621b8c2fe926f116a0a7c85f86430882172c30e907b21dd11061f882cc853f101435740578052424487081f7007a015c93788b5053e43a43718441217e18842e583f12db111060349428853f00a484881f70bee5734866944b217e190c14f405783ee51dc44a85fd1faa08648748473264d00be01390e1005e42042fb81f700ae035c7b98423085a42fc86688412666512a124d0ef0c3a1b742e54057805e) (ReplayFast.packedGroup 6 0xe741cd882b1026237447796ef0ec21e8a2e4ca7f0b92169c76f8a9c8b93044c97b4525a20a064a089c39b09260e6405f848d0f9e23cc26091c71559037e1cb852301be172454e85a70a4a164c26b8a7f0c360f8430e8eef2b66160c089809d017e405230ec41f0e7d186e2d3859314fe135c1cb83991dfe53ec8a28583027a04e41de83c12b1e027405f90188c2f0e741cd87af155a530c8e345258b922a4c2918a9d0b4e037c2928397073a0e641cd90b7215215b443884230ffa21ec0c9952109e11736169910e8b93037c29185c90a5a173454185992632124c25d85ca8b9b148c06f85c90b9a185c30d859101924c6c52d461b8b9a0e741cd882911ce486c98d958713b9185e2e485cd07064c222e6c4bb098217342c8828114c917361af839d073620a447396ef24361c642e6955314b626444e745cd953226444f345c9873a0e641cd85cd0bfa124c25d964714221724505460187320e6c2ffc0bf091917f6b23931b143d173629780c5092612ec27a85cb873a0e641cd8a5714de17262c88567817e526c42c452f89ea2a0a06fc523123e037c497452d872e0e74391858f257e588a06fc4f512360e5c1cc90b72152107c98d40d9872e0e6485b90a9083e108c8618f6b01be03647e988db1ff1149e1af98a08a4b16142c6925314d5145e28b83d483470e741cc839b1026068a27ac58f09e9148e1ce83990a3b1d1c28b85228a370e5c07387192976115228bc88511e2542227ac397073a0e6c39184e1a98221c2236c39d073204a429241a39106068a22dc077063e05b222cc36725b1115627a856709f1114e05e80bf1989089e11382b288a31c64146444f8ac22c82165c28b29060b2a226c20b068a0a4411991f100820082220c89907490fb617e85691de90f662c8880087af0e6c1ce881287ab159c0d1c7470a4503261de859b0222563406493c109b613640d180a90106194421e43bba9c6239c43e8734876f0de42d297ea876b0c4418b830d15f50e861af91e52ddd0e562cb879e8727162c8ff40d3806a034a181c35f3146162c1c387690ede532c3d142fd894a0b4635f928c859b162440042ad86f261a214fc51b0a2e417a14ec2a919fd0a6e010811f014e602a14ac08d2de1099e82f90650a2e418a005c00b1281020e00580828003002c000424b801611b2124c00b04cd08960058920843f002cb3f420580162472100c00b123107fe00583a083db002c48341c980161a320e3c00b0fb1044e0058112835b002c3de41a980161c720d1c00b0d2d0686005866a8337002c315418380161f920afc00b2901052e005852e8257002c1ca40eb80161472010c00b0041034eb0c86030f9103369af879a81931b942be976e818b166498c4093a1c60794849408b8b16150a043c4b7319501fe3a4802680b7162ca7394e280af15742db40558e8e009a028d4cb2a11013e0d5907e8093169cbc7403182ba05647b5402f8b421e7a016c7050cc61c1a014c761004f00c487080272162113c0149091005a3dcc06b900300d203749758fd48057156ca0e4029804e42c40168f73009200c487085f50c46013c46590ef005642fc01492ef2bee1b4caec90e8805300b47b98027216200c487090d9005242040d0804f009222cc45c86cf06064ca4a3880dd2006269c7ea402b805a00c4013802b07a210e2016c03121c200b4848802904924202016c049005600c487080272162018c016861b0c4242fc21390cd21b2015401790e908a23a3484087450c2a015a017c03121c200ac0168621217e109c86c861d21de00c4870876b005d00b601890e1005a1b4c36e86e30dce43bc87490cd21ee198c86c876b21e618343c783b50d4d00b601390b1009200c4870802d0bea193c02890cd270e3f5445a923121b21dac879809321024ffc0a54051804e42c401890e10bea22d491883b909ca22cc95780490056109c86c90bf0ed6508c91f90f3208241540b7822501da2014840402d8062438401390b1006600d4820908128fa43cc0169192809300c4870820303ee08047b99081214200b61c990f300621104870402b8062438422a8051217e021c01390b10062438401590e9005a14b4840402d80a242fc01390b1006243840168f73018a43cc02d92313266139415c95a9011500ae06290f3009200c48708027216200b47b9802b00b648c4b04844b3266139487b86f900fd03160168f73004e42c402d92312c924362045c2cd0359021e01890e10c460a7a024c02d0091014601890e1004e42c40168f730406014203fc78f2659016e45a8027216200b47b9803121c2080c9cc80d721de400ca4690bf00a3497c86c402da1b20154016803121c201444df9433135100b601890e1005a07dc840402d80a200b4848803121c2009c01d8201214243641c994330bfe0f5c28683d50a6e36e202ac03121c2009c8588037007200ec7ea9041210213a44e64051805a0a7a026c2912ae100b601890e103d600a48408027216200c487085f5009a43a4308802d217e5774877866300a243343768055200603547ea822d16ed015601496712101014601890e10c46009c85885f528961b9c45993870c023f52016c051005a400a028c027216200c487085f5259a015486688cb035100b60328029210200ec01890e1004e42c42fa948d21de232c9cc8059116a415491890d92846)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16649e280f90b4e16fca4c87ad01b212b451a8a6b072e1a9c3de86490ac61e5a256c5a70b3212b42df47bd94ae591c4894797a152519486845c9905e23522e1c45f10be0e7442c44ef8b2e1eb42e044e184f225d2256c0d9023a124c2ca85a70f5a52649e2846701f2160c26b85c914fe1a9c537449f895a127c27087bd09dd127e27084ef234a127c13b89848a5b218422a44e189c213bc2e1852d0f0612b406c879b0f2e1f5c25f8a5714b65b3cb2593790c2622ba3ebc3830f661f5c54647978b3213bc98c879689c313bc2e1852d095a1384489892b123612fc98d879b123d138627780d909c11f5eaa18a988b871f5c8d285c304ea26523cec72708a9170e2cc84ef097e170c3d4879b26322a722e1c4bf0b3213bc2e185a715521e723ebc4ef095a2994535879b14b6169c2e5452d8aae14b23cbc79714e513be06c84ad146a1f5406c85a7148211b453e84ee8fab165490985be8f931ea444947bf8b4e4caa3deca53093f127c2e4473f8fea1cfa3cbc4a1022519ce08e85828b930e641cd85c889c30544270466b87ce0fa42e88005079517fe1e584828a1b01bc93344ad895a0a0406c866b0a1a29243cd931b15311436335850d0bfd19ae3358673050212b42ff889313ce54d4aa1892b0a1e2a62339c5b90cd60a042ff84ad09ca54d4ac0892b0e3a26044b5867289c3158c270466b892617fc25687a929d2044c4c280a511260e5ca9b867108c2216c43191b91072597cbdc89d28bff12b43cb87bd09261efc2c8839d07320e6c40988670cd617fc48b47bda63603643de85910faa290453986cb0f911f5630d85228f2f1e5c25647c9892a430a3cbd379249e028c3cb87bd0f7f124c39447bd81b2293498d879d953a1e6e2a585228f2f164406c8397073a0e6c414885911ce217c94b845f12f212544c2473facbe245a394c11314fd1b2e2a58563123d172e2cb873e89c30e5c1cc80791ed642a40cc90b6895b138436580d9147a0a04546844b0a962a0c2d384ad0b3217043d485cb15251b2e1cd839d0b1a20ac41880d90aae156cbdc84ef921e561c4e544e18502138454683970b1a0e741cd882b10ee13c407c84ef0b32594cac089e70e522ab2270c4e101b228f4256811314dd13862c680d90a5a1b2c2708a4c8d971e5c296858d072e0e741cc839b09c220ac409892f10a621dc47784ef09e21e8c36580de8f2f14b42c6958709c227ac39c875f8e4e435a39fc7a90b8113861cb839d07361ea4acb871909c11b9e1e398550c261e5a365c75f02a61072089c0bf0225066601e81988d5f03fc3f742eba6320bac2e2469781f203fcb2989ea8a4b471c43485248c571c643c586712d5115b63d797b28a4b0e641cd86b92f59044e1cc839b0ad9036606c862b0f521eb41cd8113017e1494514827b12c1149635c84a729a1044e08980d90c561eb42cb8a11263229cc23685248227036431587a9022612ec3574525922e29f429246738f5219cc2368a990c2f0e641cd86168ce711b45394617893217268e386b929b5044e06c8113098214363d485c48227112c1cc839b0ce61434089856d891a21ac3fe81948a4b561c4e9450d817e044e53d80d9050228443d6862a81b30e5c1ce839b0b92036424984bb09821abc2c8882b0ada216c3fe97c108bd036606c85c481bf0e741cd852481b3037c06c811308da2a72089c0d90a1a044c53f450d81b229fc06c850d145e185c2c293188cc7130498c450d87061ecc26080c481b3037c06c85990f5e0e0c286866308da29cc54c86a7238e2a0c477869707ae164452d46638b4e4c6431384930cc61abe53280d114a511b61cc854f0a2e11b206cc0d901bd19ae1ce839b1056195e41886e281b31b9c33583d70b220e6c1ce897d0cae1b9c33583d70b2203641af86af024204a40ae868d106246e48d7965f0d961ba4539471d951a046c4f3466b8fea20cc0c9868d02ba05641cb83990cd51b9e37383d70b22282c374970f143d1ba625d80c48dcf1fd4b2f8a108dc70c9c346450d873a0e6c07c86e32976064c3fa91bf12fa0f5c2c8850d06be1abe193899c8a1b285c3578a0b09760ef4bb780b30a1a15f44ba87192d760d94b6a46e3872e0e640ab81530cd742dc33590a88dbf02a4057806500411b2e52d80490f451abe50b899714151a361af83868cd7108c7b5446d873a0e6c2a78813110611b230ec327306917f68dc87fb106223d41c387690f45037e2e480df0c3a19ac26085c50f5e242c34685fd142d1a362a080c5143d17f6346873f0bfa15dca84976f11de282c2c883d68d1b03e43538111142d19ae2e4861d0cd61a34a5c91a501f21a5c353898904f22a32353c397073a0e6c2c7872329251a5e8d286270af212eca6683bd2d7649244f4468d8b92187433584bb261119ae33586738ce6126c2538a648ce7294c2598a7a8cd70e741cd86631416294c48996470c02172c4be88668cc70e5c1ce839b0b2220ac42d845d08be19e405194991451187630e862b8b8a0e5c1cc90c1083e42ca313c59524a518761c185c901be1ecc260861b0b0a16442c793190b7e15dc30e86270ce24ad446e91af2a12198c48f46278af2130431586268cc7296c0648a828c5715e4315865794ae469413a89888c571b94927827512fd189e48996bb1235187638c87250c3a244cbaa891a8c3b561c98b89d88c37) (ReplayFast.packedGroup 6 0x27643a081dd13e90f56063856107a911ae2a9891a87ab162c1ce839b10261cfa063c0c7093e0f5222ec59f2381106e67e85b287ab148c256841b123e2a7406383d515065d0c36543d588ba296c1ea8a9931321a6c50f974b13ba0d6c30b945687ab0f5444d886514e61ae430043d58da60f54c54445d89ea172220dc0c7083611ac22e98992b4e0f5453d85b72dce226c4d891b9235e06543d280b70d664be413c898488bb1174ad38a5288d7146c063441b895a031c2358a2f125e106c22e8a6a8837125c549841b023627ac1ad8981063620c441b91ef237221f42db8195090a29fa20dc5a3072e0e64b618a4d14fe12742db88a110aa106a24bc5a30d2e1b2a235c4ad018e560407c849708d613c436586d7094a0f5425a81a9147113c61cb839909e2139430785b71136228445391af10aa20e4bdc890513a6471c38e841b0352272a278c5b701f2227443c84f11236229c41c898113b2226c8d787a50d6621942d28399073629bc3cd91c7091a535c54680b7136a1a6c1098967044913c61cb839d0b0e13c23cdc8a71072226c43291af07320e6c48d8a6f13021234a6b89d9016e26d4bbd820089c3011c9df952712e511ae07c839d073611ac27085891cc1138648986cb0b6e295c453860f107226044e7446b81f2117448986cb14ae183c4e7831b06b626048f78831237211ac529445d8b12117224bc0c709c2282c2e48497142117262c485c889c34874ac080f906f2031c1cb84e114525c7420e86cb142d138605984e08c2f129453944ad818e12b43cd8617018d1e6eb2381112b0201f4b8c46d7894a29ba365c397073a161c36b98cc89eb125c53940c78a46031a268c7cf11e6535a063c07d152e031c26884f50d96248a27ac5a5018e01f427a91d713c113d603e832112b9134603e8a97154e13443cd892309ea01f4b2388bc8f37031c03e86cb86522572268c07d152e031c26886cb12460c5c4fe832329422782365c07d2c8e13d2268c07d144601f453b807d073a1b644dc84d114be267c3fe965e89a301f400e8275131d031e03e80c714461344553868d106246e424844d189a201f40638a230c1e27841ad86cb23de2a8c35c8a768d9701f40638a2309a21e6c41a87ed106246e40ca80b70d960e5c20e95808d9701f436589732b2e5b3c07c86f9124605b43cec07530b91e6e03e83872f720d744f09711131d134603e80c714462a1c2688aa7055256044f080f90f3513461ce839b0d1a25f441940c780fa0e5c1b580c71246591c3ce8aa70b4a560490e825f215242644988175234a2574a4f84d08f3b01f427ac4f5150d031e03e879d150e031c07f87288f3b4bcc07c879c8f7b29dc24d81128f3b01f453b807d2cbe1fdc3f6970912b9149603e98991546149453b40c780fa0e5c3ce82a9018e27823cec07d10fe1fc40b6807712b91e6e1cb852c8f2f5a144b9472985522782296c35b0e4e14b41c346cb8b4a470230bd5a714dd183e2d284d70e66046c285448b87320e6c245460187320e6c251848a8b930e741cd8e608b8722742d8453f80fa162c2c88a5e8a3b01f428e8a870b1a297a28ec5870b12295a28dca7f094a1ca2256c58708b9127e1cd839d0b164fd2248d65f14ed11761ce839b27e9107628290a887ab12dc2528a7a83471edcb9040d986f2169449881f9008e4fa41e7860f12e5031e07f879c80fb127c0d18595278a03e4063845d0b9201f406c8397073a13ac43b84f10a7e12b20d1c0c708ba01f406c81a3146a14fc2cc841c8347031c2e4849f072e0e6ca4c80a30b85031e22e851d00fa163c2c681a3093e0e641cd83d50c02185c53584c30a3626ac43b80c70d7e21942484617893e01f42c783d5034662648d284c3133609944e0460194fe626452943d580fa163c2c681a30b92127c27280d9072e0f5453f8a5306da039cabf95a122a90f562e483d510ee219430043d588ba147403e858f0b92127c1cc839b07aa221c3e7848b0d72146c556451d80fa163c2c681a301b214fc2e28a4d2afe28d21eac45d07320f5222ec1a300fa117428e858d0b1e296c54e852faafe171228ec45d0b920f5c433860114e5068e0d1851d00fa139422e80d90a5e29020d1c07d0a3a163c0d1451d893e1eb422e80d90a39172624f807d08ba03642e4858f0ace1eb428ec51d153917262b3849f0f5a01f4272845d01b217245208a9d0a5f155c29745c980fa068e2a081a28acf124c2e2441d893e01f41cb839d278a03e427884eb10ed01f622e80d9072e127c2b38a411506591ca66891f0d9627741918617153a1c944ab8397073201f4326841d0b921dea30bd4990f5a55548ef91588acf127c06c85670f3628f22b3c0d92c8e1e6cb87890e8a3b1e6c526449f88ba127c50f839d07320364503854b0a3913ae1ce839b105512b651c8495873a0e641cd856688d712140ca445d893e11ac2d3845d092a282c24f8a290c2e284224ac49f0b2a16fc3cb8a1088bb11ac2d3849f08ba282c22fc595097e16fa22ec46b093e169c2e58a2f01b2281c1ce839b0b2220ac42d845d092a284222ec591093e0e5c1cd845d08be1a0c051925112e911ae2cc85a72aca16fc3d7846b08960364263446b895a169c06c839721b642cc2e095430b8a11ac1e3929314ae184c82184eb21e912b62d387af095a29942ca85bf14f61e5e2498112895b)) (q (ReplayFast.packedGroup 6 0xf6638e858b31922d1438e83d90f161a5c499478b8b16119623285b48d2f226c24bd1b9092d0f662e486970e3a162c59283d91b3a12dc04385b51872226c105879687b32c9411e878b1872082c3cb889b07b246946c0462b8c561e223cbd1b92f764a7c1bf8d308f171b4c50d87618e7e12946c5472980fa0d9444d889d235e46fc39487a48e7f01f41b2858b0b6a4a3444d889d237246bc8df965f0e531e8c146878b0e1218942fc867711551c762e486d79b3e09ec5f746978d2e162c36b8c9d2d1a46e444d808b1b151b5ec64826b19811a5e6cf826b19a9186e36c8d8a8c0309d4c1c45c98b9218041be8e010552347c302820b2f7623748d297e31bb11816635827117d5180634b8cd08b9318142e486008c0f46bc3d187412372064c0908301039a5274148849e8c030dac1be8e3e8b930df42e48b5706d648643008adb04164694bdd8b3b11360f62300c3650c0213ac8dc91af2f762d344a98211299a167caa8819b031117261be85c90416186c4db89328c0b181c5ab860515e11a9e05e86a68c0f181c365ccd50db237b2353c5612b351a5e36c8de88d03380c0688dec8ccb12dc6f5461b803a0df41058ddd2f76226c16646078c0e185c8dc889b1265185eb46929f1919181e2c58933113622748dc91af237e5a340c987a3243604843a081dd18fd1816b1b86019136022c5a245c98da6172430086052be201f41b2858b13f21584acd98972c56569c37e86250e8619dc340935d11824faa302d5f11acd1806af88c288b931724196828b2f2e5d8444d984d0e6a16cc2c58df68b9318041388bef172e04542e4460198de305c2fec58b0b9333f449945578aae300c1388b828aaf09941348b6e8a7f192caae8321103514968d796e88a475604005921c889b0724226451da98a533a11fc7f50fee1f0c410823e89ef0cfc1804013864e004a275d4cf2456633a232c465060512b62da8495914e20e4bdc44919062226c46e838711f61dbc4b7448b90621214b52446d819e401216fc74905bd11ae0e3977687af0d7c16d43d584160dfc12897012d1e39e40e781c8873b1ebc261439b82165dba1ccc7ad29f90e5e3ad807e854b0d34a4e424786f60cb437041ed857246aa0ccc32d2f01044e332923281bf052cbab40c78ec21e2203ec0df00fa031c089892303322a9c0f68a2306be17f4248419980fa037c08989230332031ca9b82a5148a152c2ab8a97150e592c0888246854b066403e80df2b2e1c64a9b83790b4a044c49180c7072e0e641528a232c8e475c543921d2b02510c2a0968501f2040c4fe97a3152e0e6c3a4851d22960f8424f42a580fa037c152872901be01f453b80df00fa0c741ad81992f7247bc41886b909d62a8c554851c854b037c03e83d70227066406f807d018e156c2a78563150e2a5c522811314460c9c1528aa72b2e54dc449872b13c20d6cbdc91ef133a20c409091af0f461d0453b85370d720f7c0d68aa2854b037c03e81131446031c2ad8a870ac629140cc83970c3614fc1de90b2822701f406f815106d60a940898aa6854b01f406f839d01be14920ccc0df00fa031c0cc8aa7054a11ac54b83d52a6a248c2b18a45035214943dc446b854a01f406f8199154e11b41ebd53512450f5606f807d073b297c06f807d0f790a9603e80df03322a9c0638a870ab615044918a972b02097c15280f90206278425187270a3a0e6a152c0df00fa031c5438557148a150454b855b12460664553921d2b02097c07c810313c21c9c1cd851d234a127c256898f07c205f41b08537060e1d043d188ef102e0e741528753050e27f21cec07d01be2a1c4f08727018e155c52283790b4a0e5c1cc839f0872452424e873a87370e5c1ce84eb09ed066603e87830f6a07b41b5811380fa037c06389230ab62a1c2cf8399299a062c0c489e10332044c29f84eb2a0d044e03e80df018e248c2ad8a87022629da0f6c0df00fa031c1ce839b2c8e2a1c2a08a970d4e25f407c88ef278a52d43d185710ade54444fe41998302002c0f6806b00be413c0ad8f6682270e5c1cc80bf02263fcc7fa8493077a0664c2e435986b6631a06fc0c7091611ac063848b07aa031c1ac848b092a037c2c3851d0b5a0f5c1cb83992b024874081849f07c2429423790b487af157451e40df81be0f5c3fa889d2cbe16d425a8a3881bf0d6424584950a46037c1eb812111de5ba429b4523ab02040cada921d072e0f84010849f012a03641eb8ff3113a02fc4008a52892b2a4c2c38a7f094a125228dc63309eb127432a44f188de0362270c37909c256843cb81f8894704f425144ad8102128e90e849f815202bc010449d8c0e18144b9448b8b3e0d64063849d091615742b08a4d125e0444b618a6b0b12591c517839d0736533492789eb26220c74ac48386891754d40638359093a031c2ae8561121e0e741cd848b12261624415889b1c6a245a245c1a91256245c8e386b9094623cc3e7848a893b12742b085472a6a247a24ec547153911ae2b0846a892f036c0ca43d58a8e125a1acc0c706b2151c1ea40c9897a032224bc55315050f562c5839d073620ac44d808b14e50d661ea858b073a0e6c24b919f2d9e0d6438c87891056237224bc0c70aa6125a1d0c3090741125e2c5839d0736125c50b95890605125e1ce839b01be20ac409812111ba23bc90d87a3296a) (q (ReplayFast.packedGroup 6 0x136c1cb95b52b02040c2d292250f56475c1b6877d0f2e0df4105835711c2185e9039490872f068c2d284db072e155e72597850aad16a6a96833a872f1cf40d184db06da0e5c271c391011e0dec51f43978346136c8d295b52b021694912836d0efa1eb4340864506fa47ec105839729420e14174835704b203bcbea829b2d9201ac26485a9240a51cc2818f3f11be10d44218ed917890e5e3d68681072e185c1be820b09c5210617487ff038e0962415c011000a047a40dd4b51629138e4db84e28c2f1a0430b91b91136138a30bd68d0c2e2bc23f8c4b7096a36fa34bd28708b51a0634086971bfd1d8610582b523f519963d48aa889b7068c26d866529d21d823f4c1cf14751f9619f949c8f7b0ef421a47b7839a47da38ec0bf0daf597c35c91cc89b7136c6cd866503461ef42d2837905521a743cf826b19a227ecb9c91f08a5b0c6c2ad80ff0a591806c2690da89b71edc8d284db0c021b5c2c4827518a51b5e38e85b51036226a300c66503461a741bb89730c0247c438e86d7041616d4946889b0d6646e48d79777296a0dfc3f846d786ee1a748f889fb00821b5cb88943a8f6f210426d46d78b0e16246e945c98ac23fe2271c2cd0b6e158459d44db8cca138c26d8d8b2b4e610c2ae80c91ae9138e59285612b4e362a26dcd81059a226c8dc87e4826b02b40104003826a1fa4001439b89b60e6a07ac71101ea138a2b6c7b9219d05ae03b831f02d50f66351869101d5068e0d183d918de09c45f743d983460f642b6836927ca17222b6c6d70347068c2b687610aae0e742b6873c8ec31edc3b047d78e9234c23dbc27b04e230e23b0cb6f04ea2eda2b6c1a307b21d843db837d0ada555c105836927ca591ca4c94b90cae219c39c810311c23a9443547d1a40e0a5a3dbc7610c8a0f640d191f50666591ca5c88670e7205d430247978eb6009c3cb826d0e9235923b0c6010346082c1ec9587234a493c928886710d21d8413d96ef11d220e4bdc8b968ec3068c1ec958719e6486c46e91af296a1e9469886b306fe5dda332c82b0fad18167b880d7019e4002300c601176e09ac5c1460184f609a464e41a38c0218141ec81a30c0219941be964706d6558c8fc88670e721d6cc09802720fe214c1388221174e4acc5f1473d8e7a2dbc13c8bec8e7b09fc1388c6c8ccb1994635826519a11996b23956310aa1cf2322c645170609fc669464584da09a45f646018c0237a41ec81a3234a376424d95632c8e195c1b486650c8a3342332d1a509a23762300c3d90346469438e86572ac6591c1b486010c8b0df4aab94fd10ce1ce4865861b90c61322300c1a307b246943e841a383461b4c300823d0c3619146cd8a1b0ec230e2322c27518d6316c2c598c88c37186c13d8beb0c3618040d1801d0b161c74232461b8c02068c00e8d9b0c8a3602300c3d90c02186c1af826b19a2300c92784eb1991068e33281a310e9199613a82791b39068e8d284c903461edc33290ce90eb30e41408c6c8ebf154c3af48738b2a16e425d867290e3528cbc3486ba40e551a434c58f0b22374a433c7250e46345a17ac37505e91cf64338c5309621cf2433c36510ce1a0c1328cc925663232433cdd30a3a352a39ecc630e7a30a2432c49f244d218e10586f30df2111411985d103791f163e285ce90c333f42a146458c8a30e442b8d8a8c8b12c42c585b5113622748d791bf243633cc1ba94b50c89216e2c585b524564a5a42ac85518060d942759647199121561b5940327ca162c42a8859ac72486a42ad73719c5214e3a48c28909b192c190877a90970d9427547d1aac61d6c01387972d1a46e43fd889b11ea0b34a5a8d4a8f2f1d24c8546cb8fa25a32340c4b72dc9195e08680ad26e511b605e846c87b3195c36b865707b21b2c1ce86808caf195c3cb827b1585195e32b88410f2d206e8dc881a908309d413d8b6e903709d440d467f8cbe1894384867f0d82230c420482b850209ec5f647ff8efe49ea32bc7971056082c32b91b90ffe211e1bf97ba905720ac3cb407d80fa234a3e0c07d0f81000e03e80028f8f01f43e3484180fa21ca2e7c07d0b9d20f603e935c905f01f443a47c580fa1f12415c26b06be3304b2f83272be920a63a48d548f2f0f643cb8b25105220ac1ce8b55234a2b6c1b2867b0fa62d12415c8290f2e2c941ec8b3b10560df42b68b4510ae2b6a415c79716aa0f645928b3b2932028c3f38b4490531e5c5788b4509a22cec8d2826515b5206eb2f8c5a900b0df41b4820b26d247ea3ffd29f0fe3597c6aa47e5acbe362a3cbc3d90f2e1fc41ce80cf0f5e1f9480247f18fe246943ff8c6d04e22fb23ffd1a501a2316c1398bda8ffb10ac28347f187b2526405187f11bb637ac05f849b0fb201dc5f647f181a209fc5ed47ef82b6415a3f3c6790b2259a4a94885a8fcb02f405f8cc08fb3065447680e48f2f1f5c3ec861b003a1e5c61c47db81c23f123ecc7d70c3636042c88d8b017e215cb2f91b318721fd41ba91bf0e92486c679864587aa34c20e9c65103a6191230dc61b19391f5e6ce80d11b151f0ea3c929323411ef613a8c6a8f371a7c05996b88f2f09c45db478b816659e21cbc3971ac5134626897de8e3b12942588dca8ccb12943324697896e12c46ed43ed894a0fb22e4c3971acd0f662e483d916a6366c1548d1f130220c48dc965f1bd1) (ReplayFast.packedGroup 6 0x274a23ec5a123d21a94212842b26ee5b6c9ba853708fa04e448f49ef8aa61b2c57749eb8ac260ca0f3c0cf03cd27a60ac906a83d70f7c319853683cf113c4f481e7094a12c48d281ea844f15bc99b41eb84d232ca0f3c369254a617401b8227210e079c84b838903d5089e031967b27ca02120f5c1df03d641dc862860b044e06f24f4c9e9094a12c48d28bcc93d3113c00c83691fee61744f493e52cf6421c12189ce93d325ac86140f786a203dc30f49e7822a25bc4eb47e192fe1f824f2d00b01aa3f624e9c31913a5273e05f8b7e92d715844b549ab819e16ac4d589ce93c300ec19983a313bb06f44edc5d52415273e22789cf011a0da49f2967b13963fdc4ed87ab0cb61b3422990c50dba43224e5c4a5096a272c1348ca693b74a947fb90870486275c0f381df03d6425c83b90c513b30cccbce49d7822a271a4e9c6cb138d273e2d5985d1e8602cc26249cdab5632224e5c4a5096a2f024e3d8c916fd2716b0e98530469270e97d81348fc316dc3f080e493831d5418049bf89ba1d624ded2a1277e1e7a4dcc03d007214224dac06100ca53ea4d8c3e100e526be92d94ab060101360a0804c9357469426249a9a57643124d3d00101ae3dc24d0c4b1094a2cdcaf88d46933f1d74285499b901e02fc3ec49978a6e1374901490f817a243a4cad79f046d264686881eb2111263e1ab8715300214d24c6c8cb203d25f6802897d219d262601e9890930b082c1b49505244105360a68f531ec6058c7b5497f84fe114a4bec4b708a525e62e893e692eb162c2c48b40805b1c1401686d092df29e4b46447788ee387a3e8c37d06d24be454287d1240e481496885ec8fa30df4105974f25f200443e8496b8d962aca308c2370c2208c243dc4d710f5259608e83568e2b15fc38a835692c3162c2c48cbc814308340504697896e12c465d45b181fe155434b85b092bb10642068f9692b762c4160924492af03445904955acbe2eca37cc6f92b4607224a7c4a5096a35c24a5c4c92185250e25284b71b1d248605f8920886710cc01e843a928315c4b2e493982860504456492f89ae14c4037932a925716ac26288ab219d2496140826b04f62e1a491c6350a6d07fe2d082248227044c0ff4921817a326248fc0b11159247625284b5096e36d2456c8ad0156008248dc43b086a18241e7491986ea04d430f810d03190ce619c83b52131242e0339254920f02f405f8cbe8d231a44a378972813b027422443b592160ed448348878a8616d4258888692170ed448549178286050401049158672428a489c3e10871243e05f8cc692170c9c18e8af8920f2c2c1918cdc920b4c2c67c872319e10c5e18b8b9e91f714dc479806b026a468a474c8e92c9523ce2b8943891db56cc810845c91d3545cb6748db8ba218cc1e7843891b30a2c18248ad915a008246ac01d019d234ebcd94170871232e06d80d51fc5230e8b69115231a07ac95148bf896e12942588dce917b01ac29b48b98aa63332457c0232e050b1e1638582915b187c9d748ab896a12942588da6914b00e40fc45ad8b5a362244ac7412ec9220e0538863827a218a434c37f1a5504d6053813490a31a748f845ada9c63642227c5ab2dda4694434844f0b5a533445598c9299a469444a889b113e46e43f6968d032a203cc5195ab10a20c9c06b816d01f2560466382511ab5214657682511621203e2b08553168516b645285852346029c0518375031216248d288ab033616b4ad38d05063a220a2d6c5890ad216b44078561166d203e0258513017e597c8d987d929a21fe43a086250f9e12341e8840307b614dc428806d00ce203c4848fee915716242c38b39034e3722452d8c9234a22941938561110522965808495166d228e105837f2faa178e14882c2889f21a42d596ed234a113ca66982730ea566cad380bd2b56178a227d1a5089e162458f88a18ac2569c6be444fb192113c6778b210646220e19f909890d346941ba919f10d2097c8eb85710ade60a4c6488952c8a226a434c375233e469444188690b0e162468397b9106246e4b2f8dc890d30bd4434958102064874053802131920dd48cf91a5112a226c2d588ff00d60f840328899898a617244ac2cd0b66221e2a98dc890d30dd48cf91a50b561ed439c90f5319221a42da889b110e23fa434c4b11ba221a468248878b5616d4867889b098a46bc21291e70f45220e17a8375233e46944419581243a040c0538021027a61d4c64886b1b124a342a986b32c56566cad58741016e02f469687b71931220e8d28375233e61d4c6485ab0f6a36444348cee90ff0f4429b487b86ea15c426f91a3031202b408f48019afa03446c245e39a5a094464c4495892a20022edc4490bc6176c3ac4877894a12c459b4875ab2e25cc34e87b885fb2cdc17e8aea90d712942588d7c90d31e0c14c88678e4a5f92431c1390041215605382308fe304e4081817a8e7b0084041958a8d030f8429940a1814e02842b991a28c8b2b9c2688b208aaf02f42a9959a872f068c26d85a50aae068c340959709b61694ab583972c8e475c39e86450f2f14bca43464589b61a04a7e86448e7b565c2d2956b0c1a591c8eb95a92b020db4a2192252d0a5c8439e94872afe1e5c1be838f0caa05d421e87f10bc11cf61b6944329fa1e5a340c6810346136c3d5873c8d03136c1cb95630346)))) (q (q (ReplayFast.packedGroup 6 0x1162234c37710a111960068396889f017cb9243b19322616207ec6310a71030e2b9846880a70ddc34e879e802703f42b08012804b030c0068053004a09d46274025894a00921d7c4a5166d0b460a58972818712c4012405390d60096168802500a6258406185b5114e20e422783030e063022092c6792fd9030e2328af680a7009416880c300a61624c39860f0ac20e3463c40538186009416885b5114e20e44c080530da20d742278bf680a7030c01282d1089e014c3818bfc80a70b4401280c30c1e113c02986d101fb0d745ff4053ac5216d444e843f10261c2c44d91b90326048cc18805310f2217494686250ac21b441ae8c0112d20eba061c02505a22bac4808589095a16d4c18928d2c522b8c44d889d0c4a1d0c30791b910ba21e457781930aa6014c576843f075e134c409402585a2325c0128ca310b6113c5fd402585a22b9c64b85890b6a226c8dc81930246049444f87ed113a58a494686253062269428985610e861f1463b8323193221e442e8589087e030c35e83af102613543ee87c7105e03f41d8816d004a22423e2c2d1192e1624b14874315ce15842da889d10ba21e444d91b90326048c092928d0c4a60c44d2860f193632641d7c58901861af41d69523112219c4051897303f21c6407c84f885a30b442b0963717850eb61d783ad0f891b8e36c8b3685a309ac168420f8dc6356a106c20d041e11223ccd83f0b6a226c8dc8799113a46fc3b9929f1a6e4a5c60f4799963e4a7c6954773963e2cac42d8ad08e0f16242c38b388e070d74368c561064e626a168cb2115ce2c7c2c482d08d27099456846538e922c2a31ec63d194209e45fd463d84da099461e45c797f6029464b45158d76363a244cc250e9258a2222c28104d609d460342b9840207e20dfc0dd1ec501160df8045008207e2113c03711490416105810483b7082c15c8444822b44d48c440b194da4312055d2712c8208ca01dc49d0ca50036227803b29fa0032016c20303d2445a006c03b089e0da4244800d00be4964016971f2a765e62006c44f0076003424481150b8e1a7c25e87070e06076c214842f016202ac11385150c7a218c9ec80828c7b50849d585368b8f00ec802897f123d0456244800d0076113c1b4808d2886045434f863d138a171a31ec03b1396433a244c0cf00765ef208ac03b0b56132c4be400d889e00ec1b4839106f6023c00690f1022a033c495900507e2036c06a80d7247a433c7eb8f75212658744f0843121824ab446241158076113c1b4839106f6023c006833b019e24ac4d0900507e2433c06a80d71fae3dd4b0e967b08623ba4a66982913a6409c08a9191091245b230dc9bf0a6d08de0f58654801b033c006402da54e4c0c118400d8076113c1b4861b001a18c49a886d1041e08dc11989d9011d0036227803b0c360034047836928861b349d5802d07450036227803b0c360da4a2195150d6600322e3c08f06d227842e3461b8076113c1b4952d0c350036c2e800d09260064946461b889e1b34896861a805b1dcc31d802c8c371acc4d0861b0ac24a2c2db461b92ea4a3223ed4b51621104606b841107f2406a235c37b0ffd079e7d680e301b63d3a0edc8cb0fb6263208ac8c3204d00ee8d2803a820b07340828356807700ec0ed844f131604520edc44f00760454aab837d04160da42d581db300e4a444c2977703ce0a5c2ea9207057306f4375823283b70da4aab820b06fa4be4542974f0c7a5bec002861b30b904560ed844f007616ac08a922104160df48fd977705721bcc235825306fa5c02235ca85125a617215cc1152442082c1be977701620da411987b1240a1e640de41db889e00ec1be820b06d216ac15c91fb2942076c1719807252226cc4c282e710825ddc01386990de61bbc1199787282e5dfc45589a885c74be454282e303cd076e15c844f007647ec1be820b06d216ac3d884c90efa0b0c0ed82e7100a0a4447d444d839e270215cc44f00760df410583690b5647ec15c844d05665a3cb28846b24e9113619d91fa857347ec1be820b0f621df419d82b52b01079e1be820b0586079c36287b083cf0df4105836925a20d5c36386eb1cf1076e97c81db30b9045634f92fc820b0a4c0e7844c8077113c1b489ab03ce124c15c803b0f561bec25e93e5247a04144c896473052221c44d91af04d26324a5a8c88820b045436589d68077113c15c80cf1356079c1b485ab09921ec448f91e908fa4f9491e92ad001a00eca1d8081020a22b2182cf5703d2412a15cc9ab03ce0ae425e86fb089e1eac1b4869306f652841c58305289e4e941768536860b124c182800d255a26442168427007650eca0785370e825cd44b098b713a51a4e91e81e70926113c15c87ab135612f418286fb001a4ab42139421007614dc3a089dd13225cd44b094cd13a50c1608a896b13cd0ae606781e70b561324227836905720deca50838b0d9a1ec448f86930d4a47a4be1835111720c14a2793a50a6d0c1618287530eaa4ddc0758615255922e60a1893901623d0cc0282348573113c0f385ab099226ac3d8923d05711f8635c8aec8573247c8f486a509260da415c838b282a0d3405197c32e9622e403a899b0fc122e625c880f07da034445c42b9923e124c19d82b92e964ab411a8431014612e4407899b07da01dc0688af493a715844f7491f8032) (q (ReplayFast.packedGroup 6 0x2c82220c20b06fe1e841ea8afa87af11a422083d704f62ada220c20b06fe5eec41884410d1911a6a748468888311041eac36f07a911a613d8ac888c31184575826b163d1186322826b04f62aca102d1b92cbe2bb20f1c341037211a410281e315a908163498ad1040a149a165c34704225a62102c69315a202943d483792a6e19c43448b21087e126cb2f80bf0fea1fe43ec885d0f9e59a4230848d0b1a0fe45918b1d040a1304165469384ea1dca235c7e107cd11a6234982115cd11a61358692868306e41a0846908d65e145ad8b3d0b220aa4582820b06fa1e82385d2f92eee601c4c2446b967a230c579446988d20aa45824469967a11a456e8b5b0e4a1e34472885f2cd62d1a234c1b906825e1456e826515e50d065938b3d05522c14234834116b511a623582a9160a2c9c23497f3162d11a60dc82a9160a0d6c18e85e306fe5dd4105977708d1178e35991ee88d72c9c1358af2858723dc3d141b9915a1c2c0dc872911f62bcc1be820b05860a141548b052e0207042358b170e9253da235c20b06da178c23581cf039a04d41ec922091f71c2c59e88c389a22d1a394c70b25fe2d62385c1b9115a1c2c1cc872915ea559c5a4837b11861e9a385c72911f61c2c57a472991f61eb439448fb8f5a538247cc0d115ad228e12888a291971d2458748c38e922c6245cc5330a6e137490196bc847351d411c4847a2a245d42078faa8fcf0cfc3cc833c8fc324f431a45e384160dfc2f147298d9a1f84878463bb1161d344dd46358c76496c12d422f887a18d421a41dd96220c4459041b9837207743d841b983ba2cf45ad8b590cf222b42618af30d7606e20eec8ad108e07743948b3e83bb22b442386ad11721f9c56f87c70d0623748dc91af03265424a5a87a302422d5458c87410f7e07745a78739045d1f9e45c8847293209e405187e715ad211e42388b911f6164446588c315e9232ea4c80a729720df410597bb23f65c0446e921b160e232c15d88f9056906e687581b921e123ee47d826d04fe2aca3f0c6bb0fc123ee105837d117219e42c897012f762374bdb8785293252e4053872311970df490c88cb2aa2066c58148cb86fa48641058369299a0ad410d8ac0918b3cfc11948c38db22d2245ccb5d16821c745a548ad915a22e44ab48bf826a494245cc281115922beb1d819b2a1e0082456cb2904f62b1a455c4b71a9d2296c449773028d11b63a3846c910f0094436d70f072d20be10880208d8700941cb456d80ee5bca144c289105d12463a3962a875f49a408f4303804a0e5c2c4855885a30bc402a420f8eb601520f1c275163d009610783af004a2c7c006827515a9031e1af98a30606124441991af237e031c3d140258ac20b44107886d004a0c9c00681e306ba2294611860f110e56aa0f1c3870da220c48d794b5094a351a012c5ab075e0094168921d03c659f445f856c85a30ebc4504025804a0dfc2d583af2dda003445085a506f24874b4c988904221ffc3cc97d510a21b1436181ad05a122961ae835b182122862d587b50ac2436a443c58718a121b61d7820f11411ca613c8ad4875f1ca410783af108f2cfc0688b368e53083c1d7872904f200340688c4e8e53069c6e7447f926648ac23f43af841e1ca41d788468e530094bc28025041e003442386d3047a1ca242dc93b11391ca62528728908f211c2618024908f1eac107884712ea632459b4847841e00343d586d3004a08f4394886d31511ca66e88a51189e162c39489328e0b131438245279642215c595420f8962083c293800d0b1216d444d91af0d56471c56b8273157d1aaec648b488a4f083c3558527001a00942588589251a58a43598851108e09d4329485186fe0eda423cad10ee709ec5584527801a162425885b52c521dcc44e88a7237e20e4293827515c11aae10780252f0a1aaa3cfc4b110b51aae00680250b121aac258885b31922d2a355c58915c212c41669629113622743a491bf159e486cbcb832d159912268d791b90326254c09096de841f1aac258879f0b121224107479986fe4b62244c00d113646e494f80250f32226c8dc965f001a34b413a84888f3348741bc85a52d32025c423420f8b561e7c3da889b23724a7c4538839235e00340128193032a1e943d18121016e1acc3a0965f10a2083c3cc4851a3ee0e940e683712e565ef23cfc025113600341be97bb042246bc3d187412372064c090836b11e65a62165c6c50f3d0ae61378b9a820b008c08242258efa0de41bf828b06ae084496885a5039e073411281a10572080434a82ca874b0cfc851831f874a0c7c98642a7902e0a9a355c5890d551e86bdd95068e17099456f46a7ab021df41b5837b08b249a4bea44fb90ae2bb2236c4fb0f410bf677c8ad6804b1c2c0128aeb0ac2569c65940258e1600941f696e71b9d0096012870b05fa162c1f68dd10f5611b217ec70b0d4e0bf2420d813255920162b0855315b11f76ad58c2e8fb75334577466d8cda11223e3cadf252e2d723e2c5610aba2ba23cfc6510e091c2e2588589001a16d444d91b90e161e7c13889c68f3f1c7c0ca470b8b121b2a336c66d06ad1c0e2b0855d0aa62cba35ec55315dd18f602389bc83a70f8c0e940c38afa030a222c4450c7914e61ba89c2857b0af445744d5866653e2256c53d3199128e09c84a288830e0c220445986f6) (ReplayFast.packedGroup 6 0x6ee18c90871ed241dc86490b5214e24241fc93b3101100be14c87dd06fa0d9c1c885ab0f6216849a482990fba0df41b38229005e1a8414796b1065a0d5c10896cb0492489c32f81bb08e6093412d81d12df66172126c8df049a4ab44f583b0845316ac3d8878f2d5a16ac14c87dd06fa08a231dd88b0c761d3433a88b6937749949cd49b387fe458a4d5c5ab09962474867402d805a3eda4b3c513041d1a1636289668487090c3da465fa44e11c4b56461b8c3614ca2fdc5fb0cbe62cc34249a989ae5be23e3c7c7167d26862528b4a910339cc7ae47dd840a11443edc7472e691b2e2c38240810f2ca456880871655180698e8b0e8aaf16ac3dc855688a311441cb455791261802228c55708a11b0e44087dc8aaf24b4102445188a208143ed940323ae591c2c286d90aae3722248c55d165911463ed82050d860814248802531325a348dc889b08a2162c4b4801b0db236dc08d977088a35a348dc889b0fea46fc0129899001a1b2c2a184b50236135cbb893911b6e11446214491840a0094c4c849113411b0e36185ab019e1ec44d2c0bd20091b0e01285ab019e1b0c23c891d099602f47fb46c39342161cb7386c29343623c4cdd8c9101d2646005817c8fb71f6c26d497f910e2cea496c58913191f6e49687db12fe58bc012497f8fb60814c3a897f131b12c4365497fb0ea155c6bf496f896a25ba4bec6d91bcd25a636c8b4a89231b6424847db8fb624b6135820491ab157462148818aa631a240fc09500411f6e102881f299a1f6cc318556903f16ac12187db0b0e155a3edc6d91b111e7e2ae8d7a8f1736446c4884b18691b864438b548d871b646f246bd81f25dba248c58b0b0e379a152d8cf1b2d0816063820517ee119406391a512c631e2102c0c704ea31dc102964718fa161c15240c78922162c063824108c9031e1028491018e591c35e8c010aa6569c5ff46bd86ca13ac3cf9403196912be2a381a2818f12442c580c7040a1244b17810f0f0625a464d96d708ca24b464b4491840a124412f85532c5e333a248c49104be0812160d899110d0a96c648c7a840b08145718561040a569c63d42058fb6081444386c3048f258c5754205854a62641238af7040a2b2c006965b11aa5b5c440878b15de1264160872320450816c4c8af706ca13ac577811b103e162c2d982051135091e15284af1266226c12384af0ac2162cc6489cc895f1584c4c8491ab4e331a152c2a5110e1b0c22cc4af09990a961528459001a1194b2d888108fe124222cc6bd0ac257c422c837b05160cb4a4e889b126616dc25b8cda8d7b2bd4565808715ed11fe2c58587199d11666498bf908fe3242152d4cd0efa1af422c8aef319a226c8d787a30e920a9457244598d7a116439a85b7096e333222cc77d113646e494f86e10b0e322c152c32d054a1162370c89b0d7a46e494f86e1065a25f2370d1b9253e1b844bec97d19211b861bd86e092fb03444e6496b86be13aa4b1c5890481207e40f88808fb7258cc12846512fa25ac4438af715d612c4c4f87da92fb6094232971112d625eec39824092d74694c1249699936328cc0f84ea8d7b158435e4963888a16ac232821d0a2622024b0c5dd2f1925761328c0c895712dc2554953922250347c0493d896a129467d493b9b1e36440438c348a2b1afc28a47d78e8e1f5a49cc265186924b6258989e842f160410b492ba96e2c2a466d50908c911b62a3846c910315842a38af0903f5dc43e241dd87060c9c0ee455f86225392255c4a51a250c4e2d086a50625090e1b987332d06224a120c4ab2e6108fe2c580c68037157c00d418f824e08fc0c782430482207a3bbc7250eee23344678881237e5df2465c9011195247e1a293cc920324044ae88469203101c20984151f3523ee81e903302b63d4a47bcfab30ae10047cf48cbb1263ea2398c047079508e6c2a8238841b08342c146a38d461cbc4b9444d80da05f20ffc3732e3a1cb4398869b038e113410981fe91871d1c4b1483f82965c723f0c6ef04b518d631a9266820f0a44083950c8f8318b49ed47738eb62984013447b8d765ed223cc7332ead0c4e1b98312878b11e423d83c5088e008206fc21323ee073c06f925a833f0c740cf47298e4e2f92371c6a103fd01161bc85a52a7a0112349d6cd252a065a329c74729925422147c351051e20fa292c6950e7512262928488854b0d441524645860e1de2293c5a523ae54d4a9b94872b2d067e1928b98833b06740cf882689f709fc55f4499817a02fc576446981f21792208c72506830d8c02842fda96e078e8d8819683733a3ca8441318b1a25ea060c6bb087e1264060412d83720d040f1812d02621ebca7e413182621b8c575413186d21ebca4c80a32f660d341bd80cf02622bb4b9b8b10826310fc24d965f017e3fdc3fc87d909821f3c05597df091a3fcc1fc8ae8825b078c1a081b9073a04b457587af24762cdc1bd88cb0f4d04b6a4c859906d65a6404897732d8a52e43d783d724aa04c4096846904ca13ea096c03f06d654dcacb92f52b0a04b2098cacb15ae126c17e412d814609944808aed15ca02fc3a4849b1fda3f947f9802704e23fdc3ec8131025a00d49c1863f0dee10443e0446984ca2bda230c74715b511063a38b5687af1ebca5341e3868206e40f1846107ae2c7ca748b2b0b22110432991b3017e))) (q (ReplayFast.packedGroup 6 0x162425483a90aa2170c42e88790ad5015e06f80570452226c09b8c3f011630d209bc13709b608a444d80df00ae128c0cc8c34826f08a444d813701be015c2568545186e0324618422981be015c8dc965f186904de06f822900af037c063813700ae0a2415280c9129e16d42db858b0f3d0a9606380df026e015c14498630a861e2a144c6d30896226c44e91b9235e46fcb4681952cbe1e8c3d280b90c4a09dc14482a52d9e1c643548d90854b46bc8dc81930f46136c28f88130b163642144d1bf0b5a33ba13bc6610d82110c463405781be04dc13b82890946633c0cc8d89019235c44a78056833302fc252965f0a8646cc3fc85690e821f3c0cc428989b612b4a6f84a5096a36240648d7084ef037c44d91b92cbe08ee1388bb2826f037c09b82771b4a162c11d427781be09dc09bc5ab0f72037ca9b813705120a9415884db1286537a144c4b70b6e16d42c380d10a8e136c1588d88826f037c44d91b9026e037c0688273176509de068893a826f597c6c740df826e09d418280df05b6032418c82c90511037e13a8137060a1e0c13b80c906320d6c18988312372597c53e84db11aa037a18cc0c70592303a189c387064a5ee40638b6084ef09d409b85ab0f7254dc15884db2f5e031cbdc8276826f09d41828137106246e4b2f98cf18b104debdc80c7026d0c1644d88a7107246e4b2f8275018e5ee460942db84f60a045b940df82225dc48dc8195016e064c090965f235e09ac2db84b51b6e329c3d187a511fe0b6c3a086b301be34ea15cd1b910620d62158c1112c9611cc0fc428f86865eaa09bd8cf1829041e09b8106851b216c2da428993e63132129c25304ef306c13e8b6084a709dc15c424f980209d464d424daa120e5a124cc9b0487099461b41c3af2a538a0ccc87f0919031e14c802f03325b740e18451018e144c25740c78532070cc4780c68477632449d4229987a034461a4225893e0632100c58b0b0e31a20ffd8c918bd0746c648c34838700bc12f94cd03a200bcaab986303850746a6681d083db09ec13a8b6a83a309ec13a8b7512d62db20e1d8c90f15066612f802e82d363245d941238086545a069d37f01a64d6a074c0672ecd02c615f823a805f00bc14c87dd0b5602c4b768251005e259c23240b1805e119414c87dd0332259a043c887005e0dbc14c87dd0416021c34f84651cf202c2043c887005e0dbc14c87dd041616ac04387b129fa1194b7680b18f32259a043c20b062647a435281ed2f0100bea66802f0162221c14c87dd047a1b4c012984d01d21c1c0438225312e58acacd951b2b31021e01280870b1216ccb15889b0e8e46bc40d40b1a99a048c0178169016207fc4cd40b18e0612f414c87dd06e65c7434d80b10e5a071c10996ab034105a6a66816881d307fc2d9889d237e625cb1595992b361894220846106ca1bf43c488250cee17e438485cf107a2304360848727ea03a428f94cf0fc505a6091816903fe0a643ee85b3113646e48d78193032a1e8c09080b70e825004bbd8201038607fcad581d083ff162c2c38b5083a32c6c589884b159d05a601782990fba0dccb8e80b10e5a071c0b4940105620aec1cb81d12a62259a0b4c373005e5c7414c87dd0e5a02c40e382130342048ca0082bb03fe0dccb8e871902d20a643ee872d0162071c10981a103a208a42c3855f162508a61f295992c5604843a0853683ff0dfc112822882d36264092d5a71641048e2b0812305321f74af881250b1624ccc5195992b3658ac44e8121016e1d048df96cb299a5004bbd81090042070c60f8d2f0e461aa2092d5f12e1e00bc14c87dd024a0c9c1b894cd280203e40b481210486161c124801904de31a4b8e82bb03fe318a124c3272be2309c1ae838723de1b442458d5284870c9c2d9959b113e1fb406b816c824b048c01782990fba0dc4a669401024a161cc318d2f1b261df4b8e80b1044a0dfc145872d057608a44864125a8020424b6582990fba5664acd962b024202dc3a0977b004204940e1c37f039a2362092d8c91a59048e2b094a1024a0a643ee858b2b560df409198c91849048e2c585b3113646bc3d18743113a46fcad58365051a1bf43908677235e46e4bdd81930f4a1e8c10381230c4a20941448826824b00bca5098990ac257c4ad38d5a810f221c012860112fd00be0178249110e25d40e19731113a46fc12180870f8e09dc570812515a9070e443802516761b8456d81c316ad092601780250aae090ea50802f110e009403fc9670eb601fc58a42298eaa40aa0f9d37f2df6034e3208536816317442e986e2805f00bc27282990162224c11485470346135c4d583f12eae0ef4bb890b312b60aec84190a303e6034a114c0b121b5080e9489808816300bc2d587b12e961ccc101888f2ab216ac12187b1294206ec2d584790996247432d80b13091080e2d5802f048652840dd802f0b561ec423c84cb123a023432d8f690b6e431444d8203235e62bc36e87a483a3168c3588248805f16ac01787b921b6609c13a88048377259c1cb402f85321f741be8367072200bc14c87dd0b564d24b65929103760df41b3832d308220bc3cc41bb85321f741be81bb24fe094cbbb922683774a44b6597070b561ec49a482990fba0df4bc092272b02197c29196ad25d611ccaff82b500d6093c0dd83051db2272409384b70505) (q (ReplayFast.packedGroup 6 0x82c1bf87ff038e0416105837f0ffe48440e78105039208ca029c69d00a6082cbc341d599421ae464c40b9968a06a424840138172004c0ea824f040a07fc2c598c90bfa2bb20ffcaf7034e331a0eac7db03aa119406780b92d1a000c3fa91bf0db207fc05e85c883ff2c04abb89688173004c05c81ff049e091c2328397004a06a4c4c87c52b4e326413a8bfe848f0b241609899048d0b2628982052e1e0d9a127c20500060cacb23846514fa258c64b41ff86f21e0c00984e501721b4cb46892d017a1fec47a87a5049e07fc46680450fb60e5c16481a90d365c740678ffd1fda56049df8ff304ef00d42fd424fad1a1fec47a84788027004c13b847f3192093c65f8205198e0eec576424f8626093a13bc013049e0fb418981ff04ee25f42c5880f311d09de189968d2372226c3fa91bf07da1cd44b494e31601093e01281a330520902009c27701721a6cc4c89730e320eac22880130b0e093a009c00331922bb40098c9888a3000cc4c968d07da46e4407889b319a09ac6c443ab88ca5b5c07c84510fb6081453e8c9a84ef00941cb87db12f502e62308473075602e4232800315ea069c66240b9889602e4666832b2e1e2bd205cc5870a7a133cc64962b2b36625c9fa874f017209da1d5c4730bb211941d54473ad1a1fec47a96e707da02f423c8473019e3fe223cc8cd000511ce2b08b4886570cac001446188c21a5c0128473099a32da239c02512c60e5a230c025017a24b4b7391b30e8e376a22ac375026a47c2221c58b08862caa228c587095a133c29e84f2842f0a1410b4025804a00340014443b07e0cacc31428d8b160a32220c20b0e15106e2328002878b48ac49943b18b3e603a1d6c26d075709e413f8b5e86e701840a34187a61e527c0c3436f90c655cc010436795e229f457343598b3a142c31e850686331dec33898228627469400143058b360f1211cd47904710c0e1bf93ba85b7163ca9240cd8af20332160c15105810b26012897e851321dc096421b92ea04b2100c2051901021e0a8808683ff0a643ee41d5853211420e8c44b060506760a8888682270dfc30340fb8b3e23b206fc5870b6103362b98112818f18fc46d40bb8efe0332048c349043501f6b3a976f09b21cda02bc30d050e5f64b2f400380ae591c001405b8106472c010404f8ec643a2001c003009e016c1008c69018e30544308c5880b7016c001804f00ae1eacc4c8c510b1226342618c0080b7000c0278c6701a23162027c00300ae161c027855300b6633c44e91bf29c6558c361405b80ae031cab195ab1815013e02785870006015c063836d0f56626490e84c32b2e510cbb981d52f46154cc479093004e57b4acc404f8006031c03e804f18ea306c1b184ea809f154c03e8003009e1c9c25b98cf00b6227c3e6884d16e901f62c3800303fe154c02780572b0203e42d2836b0b0e000c393807d2d320244c6498cf312e566cb15889d0d6e1ad405d874310f203ec27c8c4f13060eb203ec5870e4e560407c88eb072e040c90e80c7008a16ac24f804b096e633cc4b959b2c56227435b86b501721d043a188792db603ec27c807d2f21013e2c380df0007031c02b8003033a074439c804f2ac60a242c5921b07262374b1b8c8a85130d84667956f1ac1013e1b0836b06fa558cc09882d1ac22e94392804e83a334742c598c91a1d06760ce80570006031c02287ab31325e141569083200a02f410281ab17010676001819d04e22f9a0cec00301a209cc5ec419981a2343a001c057018e000c39c81990ebe161c2a998cf311e226c10295630911066600186cb0345024ec648d148007161c02b80c700061eacc4c804509860ab48419005319202f4102808b83562dfa001c003018e011404585530e4e436c83c90d7265e0884869408b8b0e022cc648d12811716ac90e95810206161c25b85b5113646bc2a996292a121d041cb96db093e252a001c0030116633c44e91bf2e7e09c45e5408b8006015c1b580c70b4a011490e808b0f566264bc295372b2e510c84197730d2a1a24ad481d50256196404985e9004d022eac080f9319e227440b808b0e4e557413c8bc8811709e4680400380ae0dac2c380c70aa212d400187390b5e22748df808b2e7e066439390cb302625620ccd563129a33a2045c4b50b56022c39397a0811712d42c385510b5e22748df973f018e09e469340038aa2015c2c380c72b02487407c80a3011625bc138800331325e145be4003896a161c2a885af113a21e444d91b92b0203e40a8819906c21c9c8f080fb08aa0eac4a6819503260674001419984e209e45cd4169932205fa09bc63709e9015e09b816900ae30cc2c481d082d304dc0cc858902d106660cc82c9022204dc02b80c719da151c2ae84db1ade5b3cb2583bf07820a246c282db307e361cabb88e710d660f216dc1f90e564c0405a80971afa099405f8c972366071c3a4886904b90a260688d7c83330b2409b8199014a12c42db889d10ba0a24b2583a7112208ea144c19909620a242db419980ae0b2406381372a6a0662164c13700ae61d40b4c27102d10ac61388bb4800702e405d800281f71c9c26980fb2a710a961388bbc8513226c8d78229aa12136a0ccd83f19da106c6c34137826e162424a858904ea037a09bc27500ae031c60897b9106246e4b2f8c4e81bf031cc648c128117) (ReplayFast.packedGroup 6 0x14ba06fc0930182000c2d193c501f24694b2387db19ae332c60285410e4e14fc5c240c18126591c06f94b901f2044c0608ccf026232f2060c09301be044ca5c80f92c8e04946fe8dd70182379a092c5410e4e23ac329858d06422f5a089d4b92c8e0a643d680e72ada033c36695a9011e13d40eb8175097206943668541197e33344378b8081bf000c04980df1c0a09b466c40df8006591cac080f901be32e40988cca81bf000c06f826d1bbd037eac080f90262000c1368df88127024c8d280df022619940928ca28227000c04991a52e65037e8d284448127024c0898ca301be493c092c265187d044ea9a921d0146044ca7487a92a6e19c40928c971936014c64c4125824a052e1328c32824b090c2c688c91271044e001958101f2360c0988d948127024c651826d1b49037e6c38d990b1a23246c84093aa6a560407c8092817352441c04093810e09b464b81311935021e6c281311b2d014e267896c803f000cb90401980063632009c51503a9003613a8c1c8007000c2b080030032004c0ce801f003a003404395a700a5006600c80130006067400f801d0da60034043823d0126162cc648c1313a20d9439f8493127a0f1431540938006158400f800d0006021cad38cef0582345200cc003034e00640098003033a007c00e800d010e014e13a8c128033004c001819d003e007400680870032162cc648d0f1096304a00cc01f001a000c0438019058234742c3809280330034001808702a233e467895812faa161c2aa80ef2b56006466e401f800615840018087001a12ac00f85b6804b066468d401f8006021c006889b2372597c689827f1725003600f80250026000c0ce800d06b60c6cc1680b72ef60e1c418850f07060e5c8f786b311425604109819b00a60f9447f405386f220fa00fc00d00060c6c1ad8387106e21f439a982d08ea02e4006800306360d6c1c388310706021c0ce8151002616ac00f8053243a1ed205cc0bf1aa5014e19f8112804b000c0068383010e16ac3dc8383003f05441d2400d8172004c001819d001a0094160801d034e318400dc27117c1003600185610006003400d95f10505006e00f8025001a014c001819d06d6004c06f95a70fd6226c5ef9709003603e4bb88db480a721b4001400d80a6000c0dd800d096e16dc44d91b901a24a7c13c8c2480a7004c00f8003033a009425b85b711360dac02980dfa35e46e42d1819503261e943d180b702421acc3a0977b0f6e066c026822480a7000c25b85b7113e1f3444d91af072e0c8c3a392990dba1de200fc0030ac2000cad3801f08ca014c6f280ff0e6a227c3f6845b17bd014ead38003096e09e462c80df16d5007e2ac801f2c5a04a42c384b70fee1fb40b58be6805f5dc4bee9756804b02e400180250ac2569c6c84025805e004c001819d004a0074369808702a207441bc869b2e3a0114481872b038e1584ac084e5083a41e4869827721a900be017800302a2609c0438338805f000c0178d990aaa03fc39a889f0fda116c5de402f805e000c0a898270e6a16dc2528d88805f000c04381512faa0a4444d91b90032597c6c4402580a61194012802e80a7000c2a485ab043900be6d28279187d0096001819d0b561ee44a185e08033004c1bf808702a21cd43f2889a80070064001802f004a2c242c598c916010096012823f004a014c00180192fe62c6a012c053024a1294012800307262c42092c28d004b00640018b2b1342000c00c805300260df458d80252fb62b82012c0250032000c0098465003a1d4410d962880a7014c05cc28d2aee125c46e405380a600640018ae104e22b22029c01306fe009400c80030416007410d8289136e16d2012c00300a6272400c800316ba009456f8927002608f439f4053804a000c1274025a34a081200cc003005e004c00c80251346014c05c8831237246bcb2f847c80a7004c01289a30032000c0178273017220c402991af094a12d4092824d03522cb2092c003005e00640098025134602e402984a5106e21f440798cd168502e613a97b91599014e1bc802504e65c74029801312061cac0e3821302961a6c0018831106e46e48d7887d0f4616dc3a081251662144cb2f80b8824b5ae40e9839b093d014e009802513460064001802f00a609d45664053804a004c4d18019000609d4402838c804b00640018025072e00bc53e82410b122bfa00cc273003262640018053024a06a45908b1d0aba569a092c00304e60064c4c98270249014e001827300326264017801313462b44022869b072e151c869822120f1006613980192f0a004a00cc003163e12c42c48025072e0064017827306f21694009846d0d66014c428801284e7081413980030026268c56f802f160e2b1c0d583211392000c0178b070026268c56f8361008a16ac2669077072e0b242658b492eae5dc4b2f871901f20a9c3fa42c980062d3c2c386aa84e7081400180131346093e47c827301a2000c55f40199256006458f4205804a0e5c001845883ff48440829777039a073c00392750c221d1200cd2890599000e189841b000607fc2c485870b164c7400c8d491aa2591c69582052e2229f4670420588364c740ff85891156133200cc1ff003209ec10242479a16034468242058026000cab181ff0b120dd4221987507621a8c05381c9100107fe120841a8393))))) (q (q (q (ReplayFast.packedGroup 6 0x104606805b262633e4a8488ef11ea46fc3fd94cf19e233bc05f8279032e33dc05d8cdc80b70104045802500a25d4428995352b0248743328cf1020633dc2a08747093e1e8c47888850f9a5b3466e8b8d0c9619140d340258082016c012827b04ea2d82029c26104ea3052012c05b00820304020805b181a33b40528051004a54d43d48cf12a6e33bc338805280b7022c02885130192083a012c04100b6041c09880412a6a1384012410780b6010404583750416493c11c8025898e009412381072b06344a083c71d04c633ea02dc04100b6041c098c6ad0e361ecc875410780b60104a9a810701b3010412940c199f233b467788571819016e02885990116144c1ba820b01821ecc2e0857b00aa1d6c173805a81830144045851301b2030410740d98a26022c0288183249e03643488131010210d4117917b00d62a6a098d24f24a2029c34884490efa060c00885990a2616e42c1954f00a9041e6768cef2b0633c202dc18324a20bd4053801100b503061bf859906f254d4acb95370c1a1cec3ff820b0a5e0b2a020c0412c8e022c02880e7297203e41ce9563020e0d8c39280c102620a0c13f8ba482630a1c186957b0e95041ea8488f110421f343a58283175a358432583210e4e15043bd40e7ac8e0e743d6955501ce53f43cb40418082259a064c37f0192060a020ca7d008102ee0888599020d021e1ba9251014e0412020c0bb01160144020837f010e16642088591026204449278107186609c45d841318e4a10442c7859902620ac461b410788be041c2bb97c88177022c028804106fe021c05d924f054a30fa05dc7471b3224142a094c706422ef2043c59906f254d4a7486650f520b2c05d95970a4a54da020c7470a2601043ad802680830144045808700821e0c3d9886682630d8c1ba91a5031203e4060816b1afd021e1bf85992a6a04448cf93790f660d1c2e085770a124c5c3098737240e5dda020ca7d00a21664020953502224de43d98da5261217042bb85091b2211bc38e8d86808301040438da51b2e487439385410261021e020808704f230da043c0410e4e1504043921d0263560408195b50116144c098849f0276069e1bf9673302a0d4414993a911c104c602883790efa022c1bf85990a265a5c16583b704ae0e143ff93a9039e13d408a946f0d8d021e3d9873923290106028859901160dd40c19251234a062407c808706ea0624020827f1769010607c91a50e4e01040988d8680830734008837f06ea082c3ff82f5234a5b244708257016e4814020873b141a2ecc36b8bb082770c1c32940518006014476f8d1080a3000c02885130ee50146ab1805081930734b80405194fa000c09d83630f06022c392819d034e30ec0d48d8300a2163c6ca80c91aee152c28b83d31b1906a600196a6834f000c00e816b1b0506763dd801e808306f4020810d03f104ee09d8a7d00060de43a3919f1b2a1c9c2a094c703330c845dc413b800629f46d1408b811604ecac381990e8e46cc05f8c7a8333144c0cc9563041d066609d808b033209ac2cc958712ba0dd4927818908d233c20ccc13b011609acac38cf912ba561ca9a8cf1234a33b44cc8cee8277022c09d8119040104ee001808b033204ecb23819d1aba542405e81e2833b066400180bd0d2650da0ccd563029f000c8ee413b80060aa4001826b19e9046600182a88227000cb3640df9b0613446c6408b94fa044c08c80df2c8e0a6404587830e72033c09d89070e4a1ebc818413b8232044c06f80cf297247d40ba85410971046608980df01161e0c14c8119033204ec0ce814f192d06761b1872500a216440a5413b8b32044422f8577262e1d7402a4107a6f2467c0888107093e04ec0bc8063123d066608c82490386022a08cc08b234a493c08c8d7f029f164420841198116163c92782990f0624141a041138232044a099c0032d11046600185132ac61dca089c003193e022c1b1872500a2163c6ca924f2e51037e0a780df011604ccb2394b901f20664089808b297203e4b2380c1180254248fe81188227044c04541998bca3332089d1a52c8e0d8c0898199196904ce0a780df0116111492781331935053e06f814f2c8e022c0ce826d02260994633419dac8e0d8c8d2826d022637540ccc72502d716440284113822652e20a7c0df011611142cc8375249e062407c826d0bca365a099c59906ea0624089c0f90181037e001808b0f060a82060c4cf0a8207c2049c58d2cd1022e53e800301260dacb2380c10116037c66c8ccf0f5e243ca2186931925037e04980c10116037c067836b0f5e510c48781130266177c143819704123182099c265185d044e1b587af288652e4b238513234a1d6c8fa8171022635446ad89991ac1037e05e80032c8e37ec34995631ad5022eb23836b0532144c2d29899243a5604ada87ab225a028c0819537288606dcb4b97730ce2053c06f85130eb605ac0cc81330ea2044c82d80bf011506666458c8700a632220b5c71f02262fe2092c0032c69037eac0836b0f56510c90e9899225a5dcc0818513029e0dac3d594430a261d6c2d29899225a5a5cb2380bd0226099406f411382661d447f540df984630944cc8c268183024cb2380c10b4646949e280f901be044c0928cdb199e30242a087270a7e2e22092c0930182037c08991a504da099463a41138f5a) (ReplayFast.packedGroup 6 0x1274a9a807d01ee565cad4865881ef011407b89730dea1ee207bc04500fa54d4ad4849d0cb101f6ac081032a6a0114043921d06f21694006839700fa565ca9b95a928de04acb6d849f25d6149c37b81e680fb00341cb921d2b02040cada8045093a021c1bc877d0f721bd43778651116225cc075870d0e1e5b6c975836f02be025c1ab850104b603da022c00d072e01140dd807d020a05cc0ba81990b3e5b3c26b919f26f2592c4dc83450c2640841e595710dbe14da082c07d001a0e5c0cc80fb82225b3c9bc964b02465d440bc93c30152218a03ec1bb008a021c0068397033204448cf93792c960efc07d807d07820d0c1a39301020a108c1d1410582f204fc07b8257038204120ccc045033206d20e8c00318765db46d141bd8b3e044426b9379137223a43f8817b027a127a0ddc08b0332428a0dac0031a325f920ccc7b5008b560402281752a6a06d40438198836b00341cb9581020656d4a9a8087243a0de43be804502ea060c1f0849f00420ab404b8337070a03da083c765004d011604380450116067c0839072830710ec2788438807754dcacb83790b4a021c006839723be592cad4946f007604ac55485372ee6499a082c105030506a62379478834f000c67f97f31a8106660cc819f80065a820ccc0031b2a35dc49b8bb88307000cabc416b8076483c491413b9196240409d88470816455a09dc417310504e6ad4873b0e1a0fac29b41318ca210a421785372c964e0c3a9873a820f000c61d97ef19e90416001827518320b7c61540f780065a72064c0032ed1022e001819f033233d2043c0510cae00341cb8375010e082c1be956329fa261405388630882032404586eb240639e41198105055e0d5a064c37d0e2a481c0649203127d03269a487b106ae185cac0408b8baa17740ed408780a2195c8d2800d072e021c2d385992632060c2e087af0116131a050c0a117d21c945ca40a18e461c9c5ce408b801a0e5c09e8011001e5b6c1f080810e7a033c064408780a2195c8d280a1010e03dc0db956313b606f4083808b27924eac3824107801a0e5c04481c3020604e40bc408b8006021c08e80512c8e00341cb80f7234a06dcab180a113b648f468c873906ea0044025980101164f241c48357019e4eac26287010cce4a92045c6572ac6276c0de9647234a0f241ba9219069a08cc0b59607011503de00180870142014432b800d072e591c1ba877d225a560490e86910a3606d407b97a3247a276caa689732b2e04c40de866706ae0e240d340f780061d54364813a810f000c05080510cae469400683972c8e0dd4ab197a3247a276c1e781bd035234640db80872f660d2c1a68231014e218c1b78081019e26c2043c1bb060e195c8d283750712041c04381c3020604e49fc80f70df208ca0e1c3750c3e04d411841bb8cae0dd43f892190e7a0d3442a41b780060a820d4d12d2b02487428d8103014e04d40418912820f000c09e8107010205e450680f917a62ea45cc8bf30b2254720d3c9110e522e620cbd0cb01c63dc2050c0510cae00341cb8105020602848d2800d072e04f4b6d853700ca01ac44c416b8dea265209dd70521b9028601080cf014104c600181b50cb6437a083c3e10102234a082c2f506ea06240c2888311e5037e0018cd91bc253646f840c9a74a01ca043c3750ae2137c48c871480a30dd4006839700a2169c2cc93190306467c8d282f50b82012c09e80c90416021c035806900be5ff429b85330afe137417392030c365e8c2e88633018e5b1c31d84c70f52175c045c0df21bd021e0648051001a0e5c2d385990b82060c09e931901161ecc3798685010e096c038861a81cf170433187b281bf423c85790d72c2643b206ccd71192a13446b740c9801a0e5c0288375233e16640c485a70b82022c06493190df61ce406780d9060e05d405dc0bb019e12e4073876b01be3fea073c0cf2002037e4879835120d036639c865c819301440458599001a0e5c2d3957c818302fc80040bb8e7224144909000811700341cb805103060dd42cc82f5234a467c92893190b4e53a449886910efa003c0068397098e1124b6d83e10102031c21c849d043d0146001800d072e014404587b5033a007405d97a501825b3c68c8337228103061ba87392c760ec4b2588e9014e408430996db2f8a0dba05dc00300a2022c0ce87b504160dd4006839706fe1ffc05d819f01825b3c68c91411e7a0ba4b8040c18e6e1a64bc340bb80060144045819d04160dd41bf801d1b06363421f849b017e534435982f5020a5ddc12c800f24ea18440e787448117000c028820b06ea59b443a869d2f0d0146045804123760142045c003234a037c64f405b8b22257a029c0032d290146bdc826b04010106001965f2d1a330a012d58702310036001800d2b0e0aa2006c08b00a201040068025234a039ca5c80f92c8e0e74029805b04f2179468d40258116014400680e7297203e4b23839d0082009438d805300b60d9405d87d30372342a05dc5e51a1d016e2f28c1480a7349c13c8c1c804b022c028800d06d60df4a5c8103021a5264b23839d0a26082cab191fb02ea23843e889bb240e48149f18297079e10e44b2400d80820144012805b018203248d2800d0a26014c05d820e8193009402d8041234a094a060c051004a469402d866501b1016e0288025234a)) (q (ReplayFast.packedGroup 6 0x36141d883a31bc6591c6ea858f23fe558c6a743b182e236141d88d4f2ada378c6ed94b92c8e03e42f28dd48763376c3a5882311125b34b238dd487570e0c07b438d86460e321d2c4d709be047a1d1c5a709dd0e7e21383ea8737010c9e543958e8e20a21c9c52b0bb6160a1c6c7470a9e1dda113c5930b8107f6b7d844d26b504de1138945026e07f2113d581044e1bfc488851b06010e061b598132c8e41cc0928739068a41fa1b3c67b0cf22ff20b1c367110205940b18f5086cf3d64831816120690d063d794bc824b0dacc4c87ab024a0d04b2385a8824b049410d826504250496134812486830dac2d2949731125f5418ec00d0b82169c1cb4227844e513215bc271037d0a2e1348212836b00e401b937282ef0adc0c3410f897a06da045c1d302ce0c2c0af404d8f6a06d201dc03b02320d0201dc08b06ce00ec18e811904c100ee01d83070099022e1b383070526022c1028315054e0136145800d021e0dc492b955b249e475c12f8397009a5b042b8856f027e04d429d806502ed0dbe1b2851c86cf0c9c191811904a50d863928260869710bc01e83cc8593103441d888b0591000e001847a825b000c096429d80060a721a2c0031a310d0600197a48673000c838432b80062b72189c00318090bd60018af285bf000c66c42cd80063732164c0030ac90b060018c8e8563000c67242af80063532154c0031a810a9e0018d32854b000c6b542a18006332a149c003164d0a3e0018da2851b000c6c14289800635da13bc0031b4109ce0018c1884c7000c684426180062c12129c00319e9093e0018d248493000c58b424780062d62121c00316b509060018b32847f000c6154239800631ca11bc00318b908be0018c54844b000c638422180062b1210ec0031731086e0018b848427000c5b8420980062ea2102c003177107e60018bf283e3000c5f241e780062f4a0f1c00317e1076e0018bc683af000c6f841d5800637ba0e9c0031aad06fe0018bdc837b000c65c41bb800633420ccc00319ad060e0018cc282e7000c64f41718006377a0b5c0031ad1059e0018b4682bf000c688413980063712098c0031b6504ae0018da88247000c67f4115800632b2082c0031891040e68980030222348c05f965f0ff21f7c08181052932028c2b380e48207040c5838077173504460818b0702225c3c6904111820a000c0818b071a461eb4af88ce702222e6c0018d230b4e135cb2287eb06f652e407c836b02062c1c194826900ee09c4b7a8c8302ce306c3ea820b2e02048404882f3265504466938d1b0e72156c40841038206003469041038006348c2d38103020a346c04384ef1836349cb9f88dd2372597c68941038206591c67b4107801a0e5a082ccf7020709ec5cd40fb9eea1fbc86d40f78b32475c02240eb8efe1e0407540e7837e3f3a05dc00321323d8c826817d02b604b205cc06b27ad018e0018c1918e6538c63240458076166400683970b4e011405c80bb08be018c26b89b911d1018e01d80b9001a0e5c2d380bb08be018c39c85990b824c6437d8045010e19740ba91a12ee65122022c063001a0e5c01d80b901f61ce42d385990b8204740229319010e02ec22f86fb0de65a5c3e180cf06860d1c12c806924b648a431d85830bae137408295d10cb902ee00683970076018c2d385992af9011600683970076011403185a70b32170422f87b2808b011401d8599001a0e5c98c80630b4e3a142e0404580c600ec00683970b4e16642e09319017203ec39c80e70de6011432e830702e246840c4828f017501167a1803b001a0e5c0bc810d02fa166498c85a70b82039c37980b9010e060405a8097066e0474043804481cf00ec05c800d072e1664a8940b980c600ec00683970b4e1664073407d82460452031c03b2b0201f40ba9535243a166400683970b4e4c6404381030b9602e4238849f116225ccbfe80632b521b1c07b40b98076560403e816f06f248742cc800d072e169c3be9319010e56d4947858309ba172c1569699012e041c05c8111098d045608a913522721da48cc41238e32225c89a918b0ede44ea088c4271171041e043800d072e00ec2d385cb2b0201f40b782ad243a1df41bc859926325a6404b8111072a131c043862d001a0e5c2cc9319084e49740834111810e00341cb803b0b4e172cac0807d02de0ab490e877d06f21664b4c80972a6a56a4a379513001a0e5c2cc9319010e109c36381078a6e0bcc07bc25b088901f600683970076169c2cc877d2632021c90e95b5251e160c26e85cb2a6a0de403e849d0e760e5423887c080fb01f400683970076169c2e5837901ee0e5490e8599001a0e5cb069318820b435c08390de81ef00eca9a8379243a166400683970b4e1df498c80872b6a4a3c2c184dd073e56a4a37807d2b02166400683972632487408185a70b961b1c26387d5093e18ec035807104b6609203ec03b2a6a00341cb85a70b321df498c8087243a56d4947862703060ab429484b9004e5a2c3b280d71ed901164249824807700341cb804500fa00ec07b81b52d9e592c47e842f2c360e8c0de40f7808a01f43da803b801a0e5cac0921d093a54d40b780f72b2e00ec098823681ef127407b86f512e604c409c40f7893a08dc0b5407d801a0e5c03e811102fe05e409f833680fb000c03e8d190e7243d43da807d808a) (q (ReplayFast.packedGroup 6 0x65405f8dae848f0c9c1928aba832309ac5744049848e064c0c880490896591c09683a30525091e0c981910092112c12387af2c8e04b4aa18292848f0a840c980490896091c6268c4b0d5a19e4b23812d16ce02347b74247832606442258295195e371c1be820b0b221e8408e824704a2040a14ac1930322164c024844b0e3a091cb23812d0526169c26b964511ba0a5415497b71b6d0a561b4844b05290aa613f8b8e854301240c881930896091cb23812d0526169c26b964509de23742c996e71b8e47242c8921b02060da414ac32d30b6046c9f84293ae1e068c14994e9073236fcb738caa848f06ec98d82472a85064e0c8844b052a08943a4931d0f46136c47a85a709ae1fec0c981210f7e14cc4ed863f2706105a14ac295089608f413580d8852b0a5464a827b16f50a56024811d052a0a84675825118610a8608e827b171e09445b34295832201240dc88312f7230c40c881b9023a112c07b812d10625ee41058baf06ea0c843f38294837346e48d781930f4654240d3c1210e821efc26d41918092041414e829903220a24bdc81a704d620c4930811483230a740c881390b22486c46e91b9235e0654b4687a5016e25c408a41919ca6044609b80c384fe076a024c049013309c40ed404982221fd40c98121106623bc2258049054202640619535102a04b4b1683970b4e605a024c1b90f4601241cb41118432112c8df9297022246e441880990322112c1568131098a577cb484191889646fc94b8111237220c404c81910f5a550c77381ba832304448dc8831089646fc94b8099299a54d415487fb11ea54243d183970e821efc49a812107a206446b842a986ba47641c34099843204e42cf94cd1a065ee46bd836b293252e4b23969901f204b404c8323303237042d384d70ce5044608891bf252e0a96b2f8db6822309e440b844b01860336b2f813081870de43be81930242167ca669535025a58b494f8397044a169c26b87bf0eaa160c1ac80c3019a1c6407c87a9022255745e442a1832604848e387a32a121d0409887bf1b610a4eb878c4682a7054c09642779f7e3ee428c8fc284bf15e42e042478f5e131a028d58700a108961128d290552091c8d28d3904be350c1ce8d3b09a23212123cc21048e350c12fc0d11a75091e1128d2905520e74aba4225844a097c6a283831a72091c2c8835f306a0e1c69e8833299a46fc90d8cde84bf0aa413a8c2129d20a046a1424791a203dc15442259a761b6464280d11a8609d400e8c2084372c74af88d28842f0f2cc6883c883771d6c69f8026836f085c0dd82f52be20b043c181b7019e04cc0179004842f05ccbdc8041906246e402041bbac8e558c15094f1058100be08c8201030606543fa91b9102e46fc418898102e60dec3d582df06d60c8cb8783630e4a486ca7181bb0f0e16441508671037a086c2508115005e1e6c10b86e48437086c03b8119040206548dc8831130205ccb9e87d883b3076410d42078cae021c006955b072e029c43184d483ab1ea44bb419988b2040a092c13703320754092812d31320a4c13a91a50655049609b81d504be021c12f80450f56130c092808e83c7078c132823f061a09ca0f1c2c1061a08020eac1f90332090c0ea81e306665e0413482de83c70664121808703f209c411c41d583f209ec147419f8232011204fc09f06ad03260cf80c8833304dc0ea81992f0a0464c4c81e305c21d2410087a702bd078e15782c12d1a1fe43e797df03a50756af881d5054e054408c82b1063624520eac1d52be20a9c08c82b1130220c48dc965f03a5075609b87ab033357c4152416b904e081c40e4137833204dc0b595f1048d06660cc81d50666078c043822483ab0ff40ce419985ce06640ea82b9250209da15cc13702d604640ca82b90205075605f81d485cf09a40f141378232040c09b8277130e075209bc3cd06da0dec1c581130662091c0db801f03c6560407c82e7026e08921e6c7b1294d0896138822485cf1eb43d581e30f5a1eacaf8816b06f61c6408c810303aa597c05f86d90fea46d40cc88170d6655742208224826f1eb43d5807702320ca41b681510efa25cc3c992250312029c99d822b01f25fdcb87973b02d60e5c090837b0ffe1a9c09b82e707b222bc1f28536878b0d4480843c18b3e046402643bf877e0f141e083cd1f41116e3a3885288b31c943938dfc88a31bbc3d8444d889a0c8c1908220889b0874194826088871924ab4442f92c24c9220ec41d085e62b45eb442f8cf619e45b4441d82e22dcc3418bf4883718e43aa9531201d105e20885fe882736b433e8c4c8823120c02395bc81e724d407994fa861f0c3c18d82b08247048c39281388517099414543fd84be0112164c4e905910fb68308f8d02b644a21f5cb490d762bb21e6c3c507fa3eba1e2c3bf0782104c1fd8fa28783105c20a89b2877f23dcc2b8419080645721ddc571284d0c5e1938316853f236427b4161853e449a0abc16520a1054e47d815702a6058482841579ed6055c7ab43b191e64c620b8c1711a9e0ec41dbd5f1025905c61db8d8506f646b41d8812d07760edc6c281710252376ca5c9499007e0e941d8812d02e204840948ddb0b4e14d444a8dce8777040c1db8d85076204b40b88323297203e4b9d807717a90ede13d8bd4876305c41d8958702050ec60b883ab02e2) (ReplayFast.packedGroup 6 0x97e2b9825e84db03dc1614179866e05e41368b78866f05e45dd42c380c60a76198832f008907de3a382c280c7046419b829d06da0c1c103833304e2061c139812506c61c9403188e310321f3415181f70ee9018e3c182072c8e018a14ec29d06da0a9c1038271047d0a7608c829c86db0db41b7c119066d0db6199821d041205d4ac093c503f216148ff435987e2193a1a5c3f107710d061f883da801b103c0064321881a003203dc07b00190c7e250800c8637102c0064317882a003218ac54d00190c3e202800c861b100c00643098802003217ec3ff00190bd61fd800c85cf0fe400642e187ee003216fc3f500190b2e1f9800c8573106400642ad8c9a00320c9d265032508361aa820c854b082c165405d8c5e0172049d655012503ce2d380f28543054418f429d8706011207ac52b01e90a563e48118852718241a5421f81d6087a02ec05d07ba072a144d3bd2ec604ea126c6090e61091e203800c81b30c3c06c4241a34a04b20d3c1a707d908b603395928457082c1b4837d06ad0896336858283eb02f44e741db8d722f6203cc079001901fe096807f097e08945a480bf03ea076c17e839683b704b403f84bb023a12fc112949908e255545ae91a515be07d42d381db06de2d3a112c12d234a09fc13c8ab080ff07d416785990b7e169c03f41f583ea04b48d288f904f207d60fa821b958e04b48d2827115bd07d609691a5073a0f5c567826515c9076e23392788247048c7a241c3851a09d411741bb84ea61b20dbce372f7105e613d8178835706ac5b48275176106ae138827b186505e613f82691941058e0bf814d0259055622b815502c5054e0bc8152834f069c0b289e8827704ec21e800c82bb230c5da415582aa05740ac8f54834f3ea40ae8f5a832745ec9cd825683230f4c006418784f209fc109417783ea084a09cc1b705bd04c656888c3186d04563ad81150fae09d422d412b9fb60384897412381c603747ec4115a25e038c7c9411182220ca419283151615044618b984a820b279406d80e11f790366124830904c1033621d83bf0019030e21b88430019029631d800c81330ea40064093a44a0112028c563001901262cb8190801b01242d180510126029404c800d2ada068c9099318813301440498099019a1ebc06140cd80a2024c04c8049234a2b4c052837b29720dac2d1838f1b8605dc57e97fb1575030e59a80d1165902660498049013221b2052c049012606ec04cc5a70fa9024e088804903b6024c00e82710209024e028829d03b60c8408c8099010e024c1c040998092076c1208077011a046414e85a3234a061c7af809383560412028c0cd1ae2597c3fd88f5049a03340248051019a0a242d38d7101ee012413c8d790cca04740498d7324f2111c10d80bf23661d0449a959d125e245c933841113522582049c049019a0a2413c8d790cca35ec6b8973f0f962372028d1a51861012606680c31ade01246b880cd09a23252024c0c30132033407b80511af235bc6b88049186253a46bd85912cbe1fd48df80cd1af6486c08e821b04a233aa024c0cd018635c404c80511af235bc2cc80a52cbe1fd442e966b1af61ea41bc9233009219c40498d72818703641b5809901860d0406787af1349036604c80c306d60d0406787af128e329a061c09906d616640288dab01860864b4c969704ca32bc1be95b12ace1acc7618dc6818701446d580992972312c0618caf06fa0e6410591fb1b8e164408e82b50f423402061c0511b565a343fc87cf2fbe36d204cc0cd0512030c08a837d02560a7404c859101b2041410587a081b3046434180a50b221e0c091878d11ca217cb348130813303341448051026e04e489680990209030e02881370256030c132810481870334144829d225a04e42c8885880a3030c1129499297200fc1b5805101b20474369819306fa069c02482470e72175c87386ad045608b48fd808724d25c04aa881c2848f036402882250326069c12385990da6475c0968bcb0cb6110c04680771ed9091e1be94b9023a164412392970f0a1c8c02494eb0ec23112123c5912932028c472885f08c609fc5e041a781a2369a0c9c26d04fe2dea028c0cd034e1eb445481a70f5a03346b78051239d03660c981a70f5a03346b7867d18620364028c051023a033410d80491145064e338811d03260dd412394b9052a19e4b73829319490a561ba811d2dce32c4149c37d041647ec934970108aa0ad40439550848f03346b786791af50896066827f175d069e36994ec8327104c33c867b188106463d484bf11ad033613a82b9019a064c0c88d030502371c08e81a71962007412882950449069e0c994ef019b0644066827b171d0336066838300a2091a0c8c0cd070603dc0c98191130220c48dc82a50322277c4c0883123720d6c06681a7052506461408b35025a00740c841a7930220c48d7831b0706143c3d181a71339064e0c980cd06b60d743be8281055a0a541358225054253a415c42a19896040c1288cae83270a041c182ad05c236ac0c98dbb05422cd4193855b070e20d43f68bc92e865c22170c0cd29d209d415cc27b16cd0ab614080cd0cca46948f642a98e8e136a150c3ab01990a5606683832be203dc09640cd853a0e0c08c80450482260441891b90199091e14c829d06be091c1c38831306a46e41c181b90527)))) (q (q (ReplayFast.packedGroup 6 0x1fb405f807709ae0ca48d987410f7e04842b6973b0d7a0142073c0bb00920b1406480af16ca0d94b8784db0b4e039c5da81b911ba4a5c0d584bf176602fc8d987410f7e24bc0a0849f2cde0c145c686712fc1039e05d804916ca0d94a6788dd2372255205dc049019209d413d80bb15620c9c3469835106206e45b640bb81ee0322024c2c50192012413a827b16ea02ec07b8ab081771ea40a8970f09b6075404680791ee9012616280c9304a02bc024809902a202ec1388c3f186e165c3d48295067e52a4acb95370e5e1cac0e381ad039e24443198302817705441bf8bb5177a1ea414a833f0cca0de4acb95370e5e1cac0e381ad039e096c12c830306a20f1420d8755002a4c04c524099819202ec13880988177039c06440498192012405d827101cf03dc56840bb8092032404cc0f71571012627282c50192054405d8bbd0b2e1ea40ae84db03aa023403c804917621b9c04c40bb82a2139416280c904e201dc61f813109b60754046866509c202640d540af833e0cf408080af01ce067c26080bb03c604447f840bb833e0cf405d80af0202039c2608179058a082c0cf84bb025a06c4948970b2e0e0ec41d440bb815e0404073819f076a601c948970b2e0e12ec05d40e786de04140cf833902565c1c7b180e700d2019c842904d03d20884093820881cf04140cf8339023204acb8380e71ec6053c064820b020202bc0a6812d00ee14e41028209043a07c414080ff05b604920a6d7c3097a0672095c0c9033e0ce40028375015a5cac073410586de053c0cf8339020202bc11e8ff101ae03547b18fcf2c3a10c4a1080372e4a425484d9099209a513402586210a3242141a09339305d04060cf8101067204141b78ff101b6425a082c12b033e041422783ac8257067c08081ec820b067c0808339300e5c1c1b781228203067c0a68101020a5c940954105833e0cf40824115840e4072082c14d00be040426d819f02220a2a080c14d033e02bc2d3810102d207540d3925902220414b928061136a019429b81150c365abc0f5912a834f05a42d3814d033e08b4b928511034e0d1cc52422d80be018434280650c35069e0b480af029a067c042803d2b465bec0d3980704b5069e0cf814d2e4a040408881a704aa04120d3c14d033e0e620b4c0af029a067c1628179041605a40d380852e4a6014219823107664f8c1a18258834f017c0f183be82d3082c9bf83e107be5c94c028231046a0d0c92e9210829b067c116833d30ba05a40d3814d0016611a116c22d0b4e067c096845f115908b60cf833d02d2136c0cf811104590efe0cf833d0222045480543ad822205a484b428b8eb61d1c80980db225d08b63ad8747225d04ae0cf8111067a136c3ad8747025504560cf8111067a04540b441ed82320cd20b4d84503da124c0b4985c83db038c0888f62822b036c145811509265efa08ac44f1fe10406145833c815f0a2c19e80ae813302647b240af851602bc096807907620eb47b140af815e469406440c3a12e038c7b140af85160cf405782c507620eb405980e6815f0eb425f985d015e01ac1d8828b067a4bac09140af877e0eb425f859507620a2c057868b0d360cf408a812323be030c21088d6815f0a2c19e83bf075a12fcc2e83b10246025408a85a7015e199498d81010e02030c83d88071f02427c11681ed063e425a116cbb50e462ef2080d8651282032c080822c877f0eb425f83b105160cf4059812287630a2c08843ad811a0a2e031817701ed081e80b85191fcd078e103828104f6078a103c0bf176609fc6c741e3817e2f7a0ccd0252d5e40320bbc17700c60a2c01383ad07620e8cb23819903c65d04103419980c60e8c19981750e72066430243b185160ec21d6c31300c50a2e031828b06271ebc18e428b82ee018c1d6875b13b659941d1924f246a0a2c32e83330712066487a428b875a0da48fc838b033205d43024207a3d6427c3b490d683c7009c34787690ece43420bbc06306fa559c8fc964729725264083839d021a48640438739018a169c0ba81770333028413f819882ef3dc486b89a72602189c237800d215d018e0cf820706261b4c14583bf024a1e0c08c81e306fa591c90c83450e72018c0cb8f71293e25640bb907e83c70c4c36983bf024a1e0c0cf9647079a078a189c19f040e0ee2145c19f2ac61b4c092819f05160c4c13893c50232161410491ff04390c4e103831306fa5e14ab193c523f208e411f858523fe09ca145c19f040e0a2a1e6c20706660a2c09c43bfaac6067a1dcc187026d078e08c86d3024a1e0c39c8345040e427c94081e2833f03dc0cf437786ee1e3cbc340dd9ed603747e94179924a05e21d6c3ad0772301c1388b86877309941348b72827304e410043b1804e1d1c1cb42c5858a09ec13f827118790e869a2816286230abc08c831106be098c3928387074220cc2c2881706ea52fc4c943ab86b61aba133c1b9106105861338161223a148489b41618a3205821d4cf632132056c8264399ae9a5bf20eac4c103a90e3eb8781a280f701ec03c8220863b166418e42c38b821bcc2df426d8a6e109c1d8417584da05d4a5c82c2864323cca5842e185c242e486882df21550b86170830906424292170d0b705c242a21c0c5a70b8a170421396e086db3f7c7f085191f8d0b5e2c982d6866f169c1dd88bb0761) (q (ReplayFast.packedGroup 6 0xbc449a400b812a032c0058680828352e4a4c84bb01526174065882b00d61ef209bc1a3025201d42a790510016153c25c413580ea0ea40ac81568243041c1989362822700fc39c94a309fe044c947841d1d42160a089c20d10e1030602883b900a23a0a020c36b00061e0c1c8837b0082007c36981248083000c18e836b09c5000e00180c10226082c3be822b0f5a08f402086a506fa1eacac0921d243203bc09a84c901b20484b64806b0c620332089c7ad0f560ee2060c0cf00071eb43d58137000608f4020818725f2576c54240038f5a1eac3668137000604cc7ff4021a44e4f8444680a901da4c14010813d020d016e26f8948805b00b402d80930f66011409f817d04da4fbc9b7409386621eca02dc7b1005b007c2e28045003e04fc0168425129215c4a58402d8d9a007c06780450b4e04fc1138381064205f4177832f005a069439c80a101822dfa022c0630226016c09f85a70b7605040ba89af29f6561c02280931dca06a432d82e0829b076c5f341138226550c031411380b60c7426597ff0031016e0a685c500b65b3c08997ff029b053409f815f0a6e05b4066875500b6135ca7d856f26b2141a0a6c13f02be05b4066865b02fa0cc40a69319003105ce18b82f5048e3e520b6c16d06f605d490c416d82da0ff43da416d827e0cda0afc13f028205d44d74141827e0a740be405b80c6067cab6805b00c6561c39c41138032044a095d32312a20d343d9866f034103de2ad83270e4e14b41d581b7074e01d4323813a81cb099cbdc405ba636169c09f8331316a4cac0be863f073d01460178049097e014409680790f5e124c1b5949929720e748fa8391014603e4183837b0fb202f405f97f719110146189804980c6046402d9899005e039402887f5119e597c0eb965f02ce06fc226804881cb046402d989902be02fc8da86d90d6604e40a0812a80a3016cc4c802f0926039412181d700f202fcb2f805106461f643fb80a30fda03dc0b640e5a37e03941a8817281cb016cb31819d237e00bc24980e4833b00bc03d4173805e01ec017849302e603961b18119089a067405f965f0ff21fdc3ef87cd01ca069c10982232fc1069e138832b009301443928048833b0adc11b417386aa046402d9899045604e413486d9037d03de07c836b2d45021e3d680f6809b561c043403180623e3a00cc119008a067402695812fae05cc02086d90031067602680452b025f5c0b9826b008105ce1bc85a50d36278a006c00d22b205cc7d9409f813e08920c7c08d00f63d8a0c1c02f0991052e0dd814a801b060c186800d2299060e7d382df1f3905ce173916c82d705ac8a78f97061a450a0b5c16b001a0b9c8ad416b9f3e0b7c7d441698b7619ca0aec48509023fd20a7c5d1029e003c93340278eb60e54013409f813e160a027c41d009d053e2e983c3089105362b7857125da14c2024c2ad0ef501063c19537008205343d58048829b01041dc4131856257c4130404192e60de42d281190f0604c43698e4b024a00ec90e80a7029a08040b9835b00820e1a0a6c9fb0c2a0722098c137026203440c14131841654dc4b9811906ed048692e80d8820b01fc07fc241065609c411040df84160dfc12883ae81b30df4105836925f25ddcc0391f104620acca8140c986864dc202dc02f0989014e9bd9372805f016c07f84bd098200bc1bd923700a6046409580c904e208e411b822f2cbe1fccbf140c9842607e40f38857037d014e08c8493028244b409c813301be06543fa91bf00a6486c2b485911dea0b32029c15f1df2098a017c4c1097a016c07f802f01920dfc1ba820b03fd00be031812d019e04cc802802f04d6014a02dc4c1020a0e0c3698125097a016c18881c280b7041426086d3024a0d7c08c806301b2016c0af83870f9620c202dc4c10232018c08280d90da6016c092410589820464369812501fe12f42498121026204140e982af087e05341608141294a08fa0a6c4c1020a074c25e82af09263be2082c12109820464369812501fe12f4082815f04c602fcb2f87f50ff221743e7966b091e09cc0a086bf040105061be8440820b130425e80ff0da6049409081310282018c096830b050e0d8c093965f031e1fd43fb881710ba2084151810505ba07040ef81d90425050625e84c100c604b418582870da604941b1813102420464166808b030616441be816b2e9104c626081190262130436981250e4a0ac2098c4c1097a018c1db41218982046412986d3024a1c9403184bd025a0a9c185828d0b221e0c1e081d12a3a0dd4a5f408b83a6057c045828706c6063a07fc6b3097a130424980ff026209a40de8121030503fe07f86f3098504c60f38121037d04ae10e827104e5048621f89ec820b09c40df966b03cd03fe37986ed09820464a9b803b0d6603fc127828f06b6178a07fc0ff0032040605f91b481ff0d7c8f740e786fe082cb64409981ce02ec04c40e78176012416280c901ce09c407f8c37020212fc2c783290ab61c8c61a80bf2cbe46d43fa87f70d6646fc3e683190f0904060738271017603fc61b80c9009206ac61a858f00ee02fcb2f849b0fea1fdc3ec91bf0fda028c90d855b181a5c2407c85f281ff032405d80e704e201dc02480ff0356164461a80bf2cbe126c3fa87d9237e028cb37921b181903fe61a965f0ff623d4114965f0fee) (ReplayFast.packedGroup 6 0x2f46594007814204d400382c682af129c0b8405b80b605c42538d7c80b712cc24d8d8e8033016c00c40e581ca0062043c087003101360268018829b05a400c4145858600620a1c3810031050618e8018827362d400c41379292006209ac2d7003104ce3748018826306e400c412784be0062092c2170031031606280188243235c00c411987460062089c3bb0031043e331801882031f0c00c40ff88be0062079c39d003103be175801881d7189c00c40df926a006206cc4830031035ea5c8018818f62ac00c40c3a6320062060d4e9003102e6a4b80188167526400c40adaa860062054d1a10031029e98d8018814b169c00c40a18b26006204ac7a90031024e3d78018812312fc00c408b8b8a0062036c5c1003101a62df801880cf16f400c40538b720062024c599003100ae2cb80188047165400c401fa73645ec12d40118d0e0062005c0190afe1df42ba857b0b0217044398169005e062c0c4803f00225a5c356801f0d9a1114011800b1c1e3934750944d211a243c1b38452804700642bd85750b8216042bf887302d200bc0088189031601241a7877d06aa561c8cf80930129007e00c834f0b0215fc2bd85750b8205a4017878106aa1dfc12b825d240a17b2008c019009215d42bd85810afe17040b4802f10e61df400f80111cf2587c06c401f803215d42c0857f0af617040b4802f0efa1ecc00c85750af616042bf85c102d206240c5803f005e21cc01183550efa08cc2f893952d0a0064067804d025a086400f81f51cb6179c72a802b1cb9007e00c804d001611dca26801e80930d3c90c801180321df42bd85750b8216042bf8169005e1eca004d78b0ff9000600c859906ea062400c800100220dd4105806706fe49a445f400180320134024833f00120044807800106a60d3c9cb82ff076a3a52008c019009a012400081cd076a0cd4038805f001300641ba859903120064000804d00120014038806d074a2522004c019117e00640008049009a0dd400480112f12137c077810b01da01a49ad837f01be008cc6282ef00a649d2034c0190b4e1904321853a80a7006402680b300a604b2000c00100cf0124057406388d6017202fc4db02921d6c0b0400180320dd42cc80010311017621c80a480af096405c8256806304d40184053826a02a2025d2510031000600c8001015a4942000c019009a012419f801906ea16640c580a704160dfc3ff804d04b2095c000830105f60d4c14880df053601ac07993a8809300641ba820b29720df41ce91fb234a559c024804b0e2e481496988c4809700641ce837506fa559c8d2820b009221c4a4c80a723f652e40e682e903363a9404880a0809300648fd804d067500ee4bc93da803f139c36d85ea80330464024806301fe007c3698019008204e401d81250db2022a01dc019009204cc067836b27ca012c0da944d1fde09a4122803a8097006402480cf00425c4a024c019047a04640249291300e018c02992eb0096017c035806900ce015c02e82cf018200640108f671ec23d5c7b4862f03962034427941f1ed5017600c801f0232018c01086d3024a04c43928f7080af046400c80410e72167c9e28505018204ec21a842e8093018c00c84c302320dac971804905c60cea024c01f0032130c08c836b009261740da944d04b61acc3778841007704040df40198186007c00c859f033e046407f803b067e5e2402e805709b5017628984d713720214b83944d00ca01847f89085212a413405e80bf024e0172061c19f023200ec00f833f031e00bc061405786e604a4826401f803e015c3dc403180623d72054cf5714060ea204ac107007e00a438a807b82de5cba03ac54f20a100860058021020e03fc02081a30252002c010810701fe01dc02081a3023208741c681f880af01043d8402180f601dc02b80b70042002c03a8041023208740fc80c10e4a065c39c91b304961d040a188bc80ff01ac914407b8042002c03a812101fd015e005807501826172010c00b008200840318075025a01e40c1805700f6033ca7e91fb01b2611c97583e108a2033203dc07903061e7202bc12d00f2060c0968075308e6224bb9814525d60252010c36b00ae01fc9f080a900424954037800b00ea010403d83bd021e10d2054c00b0231015e005811900fe0dac44693e1244e002c0208056812b01d425c815b01ad015e07c80a9012a1c6439c819b018e0f8403c824304c209240b3836300ad031ebf38536812b0e9403a8095134e4a4408f98b108de065a04ac3452eae01e41b0824280ff018c005c075001601fc090817680531ce494796990d5a131c04b87150b060d4c01180c70a6210941ef841f0c3203aa005c59900f2044c37486630b4e025403b8151293252e403a8041001600a409a921912160df425c86cd02ca42742ad814c801701e40a8807509ae002c9ca84b902b6035c92a800f125e5dcc73c8392805301e408985990b4e17041c486e90cc602540a89499297200fc03a836b026e0aec15580c700524b44152977706ae4b742bf8530805301d406784b90052269a063c9db018e03ac3ac8711013d04de982811f074a03bc29a880b013d044e04a80410225035e06b8fe48227083c0d14095aa8a0cb403c859900ee0544a4c94b9007e01d4020836b028204dc98c85a70cc60e94089800b134e0284283841f29f6))) (q (ReplayFast.packedGroup 6 0x3602580f3009600bc006803124b6014403f825a80a302440179365001e19a2018c00d0062014402e86fb024d0036018805100c6017437d802f00620144006806380c6012c017804900da160c052846a80db00bc08e406380c6021c07885770ae200c4028804b005e031403681450df6017492d825b300e01ac97591d480c7021c0188051009600bc04484d709fe031c37d80628113026c04e80a10111027600780a1010e00c4028802f0aee02940298507013a5d8c006409d80ba0f9c08d89ff12c1026e050803100a200bc04d8089014a014c1f4800c811300bc044409b805e135c1f480eb00b9021e02580510062021c04e80c5012203a405480cb25225c2c04d837f04b20bb40b140a9810e012c0288031013a03a4048802f04b618d41d0805c813b00bc37886c50a1a0172043c0510122054a03dd24704ba56c41a380b5030901e622e902101bd00c6028804b012200bc06280ad0202045c1e580010ba601e427e8031014a021c03d928f017101ee1a483430122012415281450b06027412e403180a2136c018802f018a0244096831501b900c601780c5012204b418a866b0096045c0008079015a4f2c02482a526020604bb9800b201e00c41c2807a80f302b409280a9114a054a028c02f018a0232025c051018a0244096802f00f2124c025811306ea03043ec80a30171030606080c5025a1b4c05e8921121e26b4659859101b620c441991af237e1e943d196ef0cfe5fb206dc92106be036c1c34113809601440898c3504d62ffa089c27504ca3262025c0c5012204b401780790092124c05f965f0fb246e40518831009609ac13a91a301720dc44c08bf6809701440628091025a00bc03c8493017e1f64051804b0b8e3be40a540078276001c06640e1abe234b206dc327124103564ea842301aa0db406d827681ab0354070811481ef0c940fb40eb8df6003203dc75b0e8e03ac03d40ef807a0e6c06640c58282024c0cf40838eb618e43ab871305f5016e024810e80570124049812080070314089812d000600acb878dea80570314089812d0006020c020805b09261df4af8826b050633140158de501ee040c072c251058900ae02080e50c1e040a001c4b3018a044c0418493025a00ac00181212e1e372a001c12d00065c3c0778396818b126c0ab4083892603140d184932e1e020a089c49301010116bc9927d06660112056c043015903ae0758fa506123ed2075c30d057245ca058c00727960332056c047015102260a6806c810f029405684d70299020e0968081818a041a03dcfb123160c3c8b5400780ca19ac08e84d7014a02842c1814f07961cc4002800680cb4a141e381b307921744b0a80cc80c3023401e4059862a06448ad403d82d605cc0b5803d1f320b2c7d04045a3a260da01ec16b05fa0c6c8a24039814a03ac01a4033810200ccab180d28067558c00c83d106fa00cc8de403780320f440528431022614cc298813f2cc900d60cf804502ed00ce4cb8136803300cc00c80c4806700f40308065010201140ac82e08033006401c80370151006604484270862006485c81510a2605d401e816f006a00cc3b89144806705442898175007a05bc01a813f011201ec3b8904700b2443c31181ef00665104881876d22d20094a1d4033806617d4401926f108a22d41a5835909da1d9c8b4916b22da4d3498391650daa459a02cc16f02a2144c0ba803d006a1dc417c82d4806b446c88e911f0592411200cc0890862109c0ba817b003251f401a911d02c2447a01ac15b0256458a00cc0890862109c0ba90ff007a022401a80190ba2050c2138537005e01ec0ba808700b2447488581e50ed644949a691212706442c311905f0bde0b3c98f92050d9e448c45980b08033109c00c8083026e15fc0a1853702ea05ec01780a501d610c403d81f327de0844179815f0c321e54356898b0f65057e15f879080b3109c0af80590ee2443a02cc143084e006404181370afe14dc0ba817b007a01ec0f993ef05ee08440ad805905e5057e0fd85ef0286109c29b802f007a01ec0e0862302ce1dc41679067263e48140ad86cf22ce4d34459916501631b541ac40878112109c21890b880b302c43c84035884e0064041813709ba15fc29b802f007a10c403d817502be021c8a39163223e41a4301803500b244440f993ef05ee08449d1812b8ede45c202cc1e100b20b4c095943f038a18a411e86cd22dd04ae404926f035e516414c873b22e1021e0a184270a6e00bc01e807b02ea05940958167223a1dac89280872469059e09b84dd0a6e480c0fd877122ce059c5d5876d0daa45a49a6916482cf1734833412b8286109c00c8083026e13742bf857d0ae214dc01780a5007a01ec0ba82cf0eaa087c10a816702b64d349d1873b02560dfc36641678bee446c88e905f221600d40f2931f0ed62024892926f29121cea0b2c4270032020c09b84dd0afe14dc01e807b02ea07cc9f782f704224e8c0ad81612239056e3b8815a82bf109c218817521fd01ee05280a1014e135c4da89b927a601ec044403d814a00f405389b5282500f601e815e82c31dac892415f881205d484a403d8526102485c87710526102401e916302be411c0b78137022610b4403815a82bf0294204829322c600f40ba80f92da603ac4c4815b8eda45a20acc5370c66029430d4135817e) (q (ReplayFast.packedGroup 6 0x9c40194003800209e413f8b6a8003002c3c180230002001c01080b3234a028c0018043001200a400640078046000401e800b005a0d7c193861d070e011400a4001804613ec0058783050200040678035000e00ac4908013205d001e00083750092002c3c1802101ae02cc8d280f90146000c004801b0fb202f409a8c7b2be25c3c2c883230e4a540464481a3050a0dec00f80068037000401a80cf00161e0ca508027034648f449495f11911000600587830416000400d80d701660df48d2972d02120af4b2c803f11c1006e140827f1765002e01280231696006c630800b234a57c4b7380031ab6331c004802e804b006c0208025008e012c00782811869012e3be802f00960a04070404babe200ea023c047005a09ac0064047adce0a0464c4025804604b456b89a3004a12648da401b803609d411d401b8082006a022c1311061010e05e87d880631df40154005800a00c2001c005000500fe002961e807b001410d4007800e027a009c005002500ee0028282807300140814037800a30f201ac0050d990046002800709260042014c005000e012415280d701660dac1be838b2eee00fc9348357056a481c9029473023e000439b82970a065dcc06c972b00520b9401b402f84a20002015c0050f6500a607e805c804b00ac1f5401f809a21ea00ec383017500660028bf4802f00145dd401580563792007c02b18bd00360158cc4801700ac6f9400980163a6a003c0a5072e005c0038009014a00340078053000e0064a5380148033003c0298019014a109c9de4017801e014c0478006802b001c00480a50292003c02980fb0051003e00380290252001c00480a5001e080cc2e8007014a00d2007c00700ea00a2003c0a5020e001405284db2e1e001c10d895704fa02fc55f4007800e46ca006c2d10291001e05282a8800b00f4079803d018a012400e800f011a005c00a820b01560034003800524d6009200bc02b003a003c18f80c5011a04b4006837906e2005c003926b00c20164032824d00f2136a00bc01d001e03140468049000a00f200ac01d0092623400a4005800a003400380b1004a0a2492d806b014a1f840334015818a003c046801d001a001c935806101de00ba007c0af007a01240078017002a043c8bd924327ae0c0a00bc015001e00f4062806f07c601c41f0801f015e0dfc041829e802b003c00e8049007a031419e837f002a01c41f082a500ad0056062833d067e0dc401e800f003a0124087837f006e01241018015028e403c1768257002e063410580b4801f003c006808a801f016c26d80c5003a04b401e800d001e011401280cd06fe1bbc0258043123600e40e680730e2e5fa401d4043b00e010c06a4039807a007402d804506fe003400780cd0dde012c01280c5025a246c027807b02aa4a4401c8046809f031400e812d007a066c085821111c200ea025c0c504060054074900f00f5003e062974d00b600f4022837f001e1bbc12e9633068e5caa007c05b008a0314ba6801d009200f40068433289a021400780c901ce5a62022c0c50089011eb37833e803b00f400e8098808b0cf4088805e807b033c015800d011600f437780bf1fee3ffc18f815d0852038c7a4403d807a0314096800d011602540248069014a0e3a01ec00d0116024c01e869f304900f6006808b01fe1c0404a80a503464cd49d4805480770034062966f067e0a8409140398086207a01bc37f07de490c0c983510fd100d616c80d6806700ac5ef402d8056363a014c0090209009621a803c804700240cf4019a1b6430428c90568023000c01180688013041c00c80c50cb6006408c80290142009405384d7084a10ac00480110e1a0362014c019018a00dc019802d06620ccc0998119014a0124059836b010205040268389005100ce08680d6805b0064062803702fe043400c80330c6618dc0628119026600ec01b8045009a50bc0164033809a006406286550c16175401b817d027e07f408c8133007601143ac802d928a013a00cc035008e0dac026804900725a6405980972ee6035c0b7969702ea1fc401281190032012c052802d01a6263c1be895303ea0662016c119018a00b409f8032803300641e880a50142009426b93b9027205bc4cf4047808e0cc40bb4047804a011c0be817f00960464052873901660204026810d251e04bc07a807c808f011c0be813d02fe03b44324047ac9605f409f817f27d201f42959317008e276c1e7404b8aea002c061403181ca05e2013c513004d00ae01580c5025a0414590826b15da0074025402b80620034062805100560dac1c8837b02921d6c1ca8397025241ba028c031001a0124090970f09b5012e13a8ad68063012c04a8093018a00c2025c00d014e012c04a80c500c609ac028406380c6025402580c516960c9caf88d5b06fe01b41c391ef10621acc8dc819517c202dc923826f18c101b604a835b06ba34541ea8c6080c7012c00680a7012a03141af8063306a533c036830703ba2374bcb805080c7012c00680a700c632fc1af800d014e03145a18327070e20c48d791b92be206543d28d53016e1acc1bf924717b209bc62c406d86be58e4a67406384d6012a028caed198e187465f404b81260124062800d0186012c6c54031872e00c4025d70f164100c6b878b4b06be03dc55f402f849a0612005c3490015) (ReplayFast.packedGroup 2 0x4400080bf00060344b8d803b000a007400180050002034401b8271002d0016011800101a200f405f91b5000a004c01780170062399c03b98072e0e38a2002c0012cbe46e4418802301a200f4193868d2f7200e4003877d0009001e13d800101a20062001c001017e008405980a30fb100060008003001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37791 : (runProg 6 (evenMask 217) (s37791,get4 s37791 0) p37791).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1.H1 := by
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4281 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4437 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4489 := (m.poolC true [26, 42] [16] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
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
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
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
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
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
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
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
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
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
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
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
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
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
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h15 h16 h24 h60 h63 h64 h78 h79 h80 h84 h88 h103 h108 h124 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u29 := Z1466
  have u93 := Z1467
  have u31 := (R u63 (R u29 (R u15 Z1569 15) 29) 63)
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u15 Z2398 15) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s37791 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3489,(R (R Z7079 u16 16) u80 80),(R u1 Z3 1)⟩,⟨(R u24 Z1007 24),Z4498,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1826,Z5424,Z1826,Z1826⟩,⟨(R u49 Z2531 49),Z5855,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z176,Z3716,(R (R Z7409 u16 16) u80 80),Z176⟩,⟨(R u24 (R u8 Z1221 8) 24),(R Z4644 u103 103),(R u24 (R u8 Z1221 8) 24),(R u24 (R u8 Z1221 8) 24)⟩,⟨Z1983,Z5516,Z1983,Z1983⟩,⟨Z2752,(R (R Z6236 u16 16) u80 80),Z2752,Z2752⟩⟩,⟨⟨Z483,Z4065,Z7516,Z483⟩,⟨Z1410,(R Z4983 u103 103),Z1410,Z1410⟩,⟨Z2179,Z5613,Z2179,Z2179⟩,⟨(R Z2889 u88 88),Z6580,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R u78 Z714 78),Z4336,Z7805,(R u78 Z714 78)⟩,⟨(R (R Z1604 u79 79) u127 127),(R Z5333 u84 84),(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨(R u109 Z2325 109),Z5719,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6807,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3575,(R Z7152 u108 108),(R u65 Z34 65)⟩,⟨(R u24 Z1108 24),Z4534,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1847,Z5444,Z1847,Z1847⟩,⟨(R u49 Z2578 49),Z6012,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z244 u77 77),Z3761,(R (R Z7442 u16 16) u80 80),(R Z244 u77 77)⟩,⟨Z1327,Z4694,Z1327,Z1327⟩,⟨(R u8 Z2037 8),Z5538,(R u8 Z2037 8),(R u8 Z2037 8)⟩,⟨Z2777,(R (R Z6332 u16 16) u80 80),Z2777,Z2777⟩⟩,⟨⟨Z512,Z4100,Z7700,Z512⟩,⟨(R u60 Z1428 60),(R Z5004 u103 103),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨Z2209,Z5639,Z2209,Z2209⟩,⟨(R u60 Z2957 60),(R Z6644 u108 108),(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4374,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5353 u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u109 Z2363 109),Z5743,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R Z6849 u108 108),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3635,(R (R Z7200 u16 16) u80 80),(R u65 Z67 65)⟩,⟨(R u24 Z1151 24),Z4567,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R u45 Z1886 45),Z5464,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u113 Z2616 113),Z6084,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u8 Z310 8),Z3820,(R (R (R Z7460 u16 16) u64 64) u80 80),(R u8 Z310 8)⟩,⟨Z1353,(R Z4945 u84 84),Z1353,Z1353⟩,⟨Z2073,(R Z5560 u103 103),Z2073,Z2073⟩,⟨Z2810,Z6408,Z2810,Z2810⟩⟩,⟨⟨Z554,(R Z4268 u84 84),(R Z7731 u64 64),Z554⟩,⟨(R (R (R u29 (R Z1483 u13 13) 29) u31 31) u61 61),Z5027,(R (R (R u29 (R Z1483 u13 13) 29) u31 31) u61 61),(R (R (R u29 (R Z1483 u13 13) 29) u31 31) u61 61)⟩,⟨(R u60 Z2245 60),Z5667,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z2999,Z6713,Z2999,Z2999⟩⟩,⟨⟨Z936,Z4415,Z936,Z936⟩,⟨Z1753,(R (R Z5374 u84 84) u103 103),Z1753,Z1753⟩,⟨(R (R Z2484 u80 80) u108 108),Z5777,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨Z3320,Z6893,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3677,Z7345,(R u65 Z116 65)⟩,⟨Z1200,Z4604,Z1200,Z1200⟩,⟨Z1947,(R Z5486 u103 103),Z1947,Z1947⟩,⟨(R u49 Z2693 49),Z6156,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u24 (R u8 Z369 8) 24),Z3875,(R (R Z7477 u16 16) u80 80),(R u24 (R u8 Z369 8) 24)⟩,⟨(R Z1383 u31 31),Z4964,(R Z1383 u31 31),(R Z1383 u31 31)⟩,⟨(R u109 Z2128 109),Z5589,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2852,Z6516,Z2852,Z2852⟩⟩,⟨⟨Z580,(R Z4299 u84 84),(R Z7775 u64 64),Z580⟩,⟨(R u29 Z1505 29),(R Z5314 u84 84),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u60 Z2261 60),Z5691,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨(R u60 Z3055 60),(R (R Z6780 u16 16) u80 80),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z991,Z4451,Z991,Z991⟩,⟨Z1800,(R (R Z5395 u84 84) u103 103),Z1800,Z1800⟩,⟨(R u113 Z2514 113),Z5809,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3399,(R Z7009 u108 108),Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3500,(R Z7106 u64 64),(R u65 Z21 65)⟩,⟨(R u29 Z1044 29),Z4518,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1830,Z5429,Z1830,Z1830⟩,⟨(R u113 Z2551 113),Z5960,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3722,(R (R (R Z7416 u16 16) u80 80) u108 108),(R (R Z190 u72 72) u84 84)⟩,⟨Z1278,Z4656,Z1278,Z1278⟩,⟨Z1996,(R Z5524 u103 103),Z1996,Z1996⟩,⟨Z2762,(R Z6268 u108 108),Z2762,Z2762⟩⟩,⟨⟨(R u78 Z491 78),Z4078,(R Z7550 u108 108),(R u78 Z491 78)⟩,⟨Z1414,Z4989,Z1414,Z1414⟩,⟨(R Z2184 u108 108),Z5620,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u49 Z2895 49),Z6596,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R u78 (R Z720 u77 77) 78) u80 80),Z4343,(R Z7820 u108 108),(R (R u78 (R Z720 u77 77) 78) u80 80)⟩,⟨Z1639,(R Z5338 u84 84),Z1639,Z1639⟩,⟨(R u45 Z2331 45),(R Z5725 u103 103),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R (R Z3181 u61 61) u64 64),Z6816,(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3591,Z7160,(R u1 Z38 1)⟩,⟨Z1128,Z4539,Z1128,Z1128⟩,⟨Z1854,Z5448,Z1854,Z1854⟩,⟨(R u49 Z2588 49),(R Z6028 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u78 Z282 78),Z3765,(R (R (R Z7446 u16 16) u80 80) u108 108),(R u78 Z282 78)⟩,⟨Z1335,Z4704,Z1335,Z1335⟩,⟨Z2041,Z5544,Z2041,Z2041⟩,⟨Z2782,(R (R (R Z6348 u16 16) u64 64) u80 80),Z2782,Z2782⟩⟩,⟨⟨(R u15 Z519 15),Z4106,(R Z7705 u108 108),(R u15 Z519 15)⟩,⟨(R u60 Z1433 60),Z5008,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨Z2229,Z5653,Z2229,Z2229⟩,⟨Z2965,Z6660,Z2965,Z2965⟩⟩,⟨⟨Z883,Z4386,Z883,Z883⟩,⟨Z1723,(R Z5358 u84 84),Z1723,Z1723⟩,⟨(R (R (R Z2433 u79 79) u103 103) u127 127),Z5756,(R (R (R Z2433 u79 79) u103 103) u127 127),(R (R (R Z2433 u79 79) u103 103) u127 127)⟩,⟨Z3304,(R Z6856 u108 108),Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3642,(R (R Z7293 u16 16) u80 80),(R u65 Z71 65)⟩,⟨Z1167,Z4575,Z1167,Z1167⟩,⟨(R Z1920 u103 103),Z5468,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u60 Z2645 60),(R Z6100 u64 64),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z3830,(R (R Z7464 u16 16) u80 80),(R (R Z347 u72 72) u79 79)⟩,⟨Z1357,(R Z4950 u84 84),Z1357,Z1357⟩,⟨(R (R Z2080 u72 72) u103 103),Z5566,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨(R Z2835 u127 127),(R Z6424 u108 108),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R Z561 u79 79),(R Z4276 u84 84),Z7738,(R Z561 u79 79)⟩,⟨(R u93 Z1488 93),(R Z5032 u103 103),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2249,Z5673,Z2249,Z2249⟩,⟨(R u63 (R u60 Z3006 60) 63),(R (R Z6733 u16 16) u80 80),(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨Z960,Z4428,Z960,Z960⟩,⟨Z1760,(R Z5378 u84 84),Z1760,Z1760⟩,⟨(R u49 Z2490 49),(R Z5789 u103 103),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3328,(R Z6925 u108 108),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3684,Z7364,(R u65 Z126 65)⟩,⟨(R u24 (R u8 Z1207 8) 24),Z4614,(R u24 (R u8 Z1207 8) 24),(R u24 (R u8 Z1207 8) 24)⟩,⟨Z1957,Z5492,Z1957,Z1957⟩,⟨(R u113 Z2719 113),(R (R Z6176 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u1 Z421 1),Z3879,(R (R Z7481 u16 16) u80 80),(R u1 Z421 1)⟩,⟨Z1391,Z4969,Z1391,Z1391⟩,⟨Z2151,Z5596,Z2151,Z2151⟩,⟨Z2867,(R Z6532 u64 64),Z2867,Z2867⟩⟩,⟨⟨(R Z588 u16 16),Z4313,(R Z7779 u108 108),(R Z588 u16 16)⟩,⟨(R u93 Z1528 93),(R Z5318 u84 84),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2299 45),Z5698,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u60 Z3062 60),(R (R Z6785 u16 16) u80 80),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R u24 Z995 24),Z4462,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R Z1813 u103 103),(R Z5401 u84 84),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2518 113),(R Z5823 u103 103),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3427,(R Z7061 u108 108),Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3547,Z7125,(R u65 Z25 65)⟩,⟨(R u93 Z1082 93),(R Z4523 u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1834,Z5434,Z1834,Z1834⟩,⟨(R u113 Z2555 113),Z5976,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z194,Z3737,(R (R Z7421 u16 16) u80 80),Z194⟩,⟨(R u93 Z1292 93),Z4666,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2003 u47 47),Z5528,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨Z2769,(R (R Z6296 u16 16) u80 80),Z2769,Z2769⟩⟩,⟨⟨(R u78 Z498 78),Z4084,Z7599,(R u78 Z498 78)⟩,⟨(R u60 Z1420 60),(R Z4994 u103 103),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R Z2188 u108 108),(R Z5627 u103 103),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u113 Z2933 113),Z6612,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47),Z4352,(R (R Z7829 u64 64) u108 108),(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47)⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z5343 u84 84),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u45 Z2337 45),(R Z5730 u103 103),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3197,Z6833,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3614,(R Z7171 u64 64),(R u1 Z43 1)⟩,⟨(R Z1142 u88 88),Z4548,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1863,Z5454,Z1863,Z1863⟩,⟨(R u113 Z2602 113),Z6048,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z292,Z3773,(R (R Z7451 u16 16) u80 80),Z292⟩,⟨Z1343,(R Z4937 u84 84),Z1343,Z1343⟩,⟨(R u8 Z2045 8),Z5549,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z2786,Z6368,Z2786,Z2786⟩⟩,⟨⟨(R u15 Z529 15),Z4116,(R Z7712 u108 108),(R u15 Z529 15)⟩,⟨Z1445,Z5015,Z1445,Z1445⟩,⟨(R Z2236 u108 108),Z5657,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z2990,Z6676,Z2990,Z2990⟩⟩,⟨⟨Z926,(R Z4391 u103 103),Z926,Z926⟩,⟨Z1731,(R Z5364 u84 84),Z1731,Z1731⟩,⟨(R (R Z2457 u16 16) u47 47),(R Z5762 u103 103),(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩,⟨(R (R Z3311 u124 124) u127 127),(R Z6867 u108 108),(R (R Z3311 u124 124) u127 127),(R (R Z3311 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3651,(R (R (R Z7300 u16 16) u80 80) u108 108),(R u1 Z92 1)⟩,⟨Z1192,(R Z4589 u103 103),Z1192,Z1192⟩,⟨Z1936,Z5474,Z1936,Z1936⟩,⟨Z2660,Z6120,Z2660,Z2660⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),Z3860,(R (R (R Z7468 u16 16) u80 80) u108 108),(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨Z1362,Z4955,Z1362,Z1362⟩,⟨(R u45 Z2089 45),Z5572,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R (R Z2839 u103 103) u127 127),Z6440,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z565,(R (R Z4284 u84 84) u103 103),Z7742,Z565⟩,⟨(R u93 Z1493 93),Z5040,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2253,Z5678,Z2253,Z2253⟩,⟨(R u63 Z3018 63),Z6748,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z981,(R Z4437 u103 103),Z981,Z981⟩,⟨Z1765,(R Z5384 u84 84),Z1765,Z1765⟩,⟨(R u113 Z2506 113),(R Z5794 u103 103),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3339,(R (R Z6938 u16 16) u80 80),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3703,(R (R Z7398 u16 16) u80 80),(R u65 Z130 65)⟩,⟨(R u24 (R u8 Z1213 8) 24),(R Z4624 u103 103),(R u24 (R u8 Z1213 8) 24),(R u24 (R u8 Z1213 8) 24)⟩,⟨Z1966,Z5499,Z1966,Z1966⟩,⟨Z2734,Z6200,Z2734,Z2734⟩⟩,⟨⟨(R u65 Z441 65),Z3883,(R (R (R Z7485 u16 16) u64 64) u80 80),(R u65 Z441 65)⟩,⟨Z1396,Z4973,Z1396,Z1396⟩,⟨Z2158,Z5601,Z2158,Z2158⟩,⟨Z2872,Z6548,Z2872,Z2872⟩⟩,⟨⟨Z594,Z4324,Z7784,Z594⟩,⟨(R u93 (R u78 Z1532 78) 93),(R Z5322 u84 84),(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u109 Z2314 109),(R Z5709 u103 103),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u60 Z3072 60),(R (R Z6790 u16 16) u80 80),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z999,Z4476,Z999,Z999⟩,⟨Z1818,(R Z5408 u84 84),Z1818,Z1818⟩,⟨(R u49 Z2523 49),(R Z5830 u103 103),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3439,(R (R Z7071 u16 16) u80 80),Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3566,(R Z7138 u108 108),(R u65 Z29 65)⟩,⟨Z1095,Z4528,Z1095,Z1095⟩,⟨Z1838,Z5438,Z1838,Z1838⟩,⟨Z2574,Z5996,Z2574,Z2574⟩⟩,⟨⟨(R u65 Z227 65),Z3756,(R (R (R Z7437 u16 16) u80 80) u108 108),(R u65 Z227 65)⟩,⟨Z1307,Z4679,Z1307,Z1307⟩,⟨Z2033,(R Z5534 u103 103),Z2033,Z2033⟩,⟨Z2773,(R (R Z6316 u16 16) u80 80),Z2773,Z2773⟩⟩,⟨⟨(R u78 Z503 78),(R Z4092 u103 103),(R Z7629 u64 64),(R u78 Z503 78)⟩,⟨Z1424,Z4998,Z1424,Z1424⟩,⟨Z2198,Z5633,Z2198,Z2198⟩,⟨Z2946,(R Z6628 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4362,Z7840,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5347 u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 (R u78 Z2359 78) 109),Z5736,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3206,(R Z6841 u108 108),Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3619,(R (R Z7191 u16 16) u80 80),(R u65 Z63 65)⟩,⟨Z1146,(R Z4559 u103 103),Z1146,Z1146⟩,⟨(R Z1868 u108 108),Z5458,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u113 Z2612 113),Z6068,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u15 (R u8 Z302 8) 15),Z3799,(R (R Z7455 u16 16) u80 80),(R u15 (R u8 Z302 8) 15)⟩,⟨Z1348,(R Z4941 u84 84),Z1348,Z1348⟩,⟨Z2051,Z5554,Z2051,Z2051⟩,⟨(R u63 Z2795 63),Z6388,(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨Z542,(R Z4260 u84 84),Z7720,Z542⟩,⟨(R Z1462 u124 124),Z5022,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R Z2240 u108 108),Z5663,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R Z2995 u124 124),Z6696,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R Z931 u84 84),Z4403,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1736,(R Z5368 u84 84),Z1736,Z1736⟩,⟨Z2469,Z5768,Z2469,Z2469⟩,⟨(R (R Z3315 u124 124) u127 127),Z6885,(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3668,(R Z7313 u108 108),(R u1 Z102 1)⟩,⟨(R Z1196 u88 88),Z4596,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1942,(R Z5481 u103 103),Z1942,Z1942⟩,⟨(R (R Z2678 u84 84) u124 124),Z6140,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨(R u8 Z360 8),Z3866,(R (R (R Z7472 u16 16) u80 80) u108 108),(R u8 Z360 8)⟩,⟨Z1374,Z4959,Z1374,Z1374⟩,⟨(R u109 Z2115 109),Z5579,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u24 Z2844 24),Z6500,(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨Z573,(R Z4292 u84 84),(R (R Z7753 u64 64) u108 108),Z573⟩,⟨Z1500,Z5047,Z1500,Z1500⟩,⟨Z2257,(R Z5683 u103 103),Z2257,Z2257⟩,⟨(R (R Z3047 u124 124) u127 127),Z6768,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R Z985 u84 84),Z4443,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1788,(R (R Z5390 u84 84) u103 103),Z1788,Z1788⟩,⟨(R u113 Z2510 113),Z5802,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3357,Z6984,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3708,(R (R (R Z7404 u16 16) u80 80) u108 108),(R u8 Z159 8)⟩,⟨(R u24 (R u8 Z1217 8) 24),(R Z4632 u103 103),(R u24 (R u8 Z1217 8) 24),(R u24 (R u8 Z1217 8) 24)⟩,⟨Z1973,Z5512,Z1973,Z1973⟩,⟨Z2748,Z6216,Z2748,Z2748⟩⟩,⟨⟨Z459,Z3946,Z7490,Z459⟩,⟨Z1406,Z4979,Z1406,Z1406⟩,⟨Z2162,Z5606,Z2162,Z2162⟩,⟨Z2880,Z6564,Z2880,Z2880⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4331,(R Z7799 u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u93 (R u78 Z1536 78) 93),(R Z5329 u84 84),(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨(R u109 Z2319 109),Z5713,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R (R u60 Z3077 60) u64 64),(R Z6799 u108 108),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨Z1003,Z4489,Z1003,Z1003⟩,⟨Z1822,Z5419,Z1822,Z1822⟩,⟨(R u49 Z2527 49),Z5843,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3464,(R (R (R Z7075 u16 16) u80 80) u108 108),Z3464,Z3464⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3495,(R (R Z7080 u16 16) u80 80),(R u1 Z18 1)⟩,⟨(R u24 Z1008 24),Z4500,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1827,Z5425,Z1827,Z1827⟩,⟨(R u49 Z2532 49),Z5858,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z182,Z3718,(R (R (R Z7410 u16 16) u64 64) u80 80),Z182⟩,⟨(R u24 Z1223 24),Z4651,(R u24 Z1223 24),(R u24 Z1223 24)⟩,⟨Z1984,Z5517,Z1984,Z1984⟩,⟨Z2754,Z6244,Z2754,Z2754⟩⟩,⟨⟨(R u78 Z486 78),Z4066,(R Z7532 u108 108),(R u78 Z486 78)⟩,⟨Z1411,Z4984,Z1411,Z1411⟩,⟨Z2180,Z5615,Z2180,Z2180⟩,⟨(R Z2890 u88 88),Z6584,(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨(R u78 Z715 78),(R Z4337 u103 103),(R Z7807 u64 64),(R u78 Z715 78)⟩,⟨Z1606,(R Z5334 u84 84),Z1606,Z1606⟩,⟨(R u109 (R Z2328 u77 77) 109),Z5720,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨Z3158,Z6810,Z3158,Z3158⟩⟩⟩,⟨⟨⟨Z35,Z3578,(R Z7155 u108 108),Z35⟩,⟨(R u24 Z1111 24),Z4535,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1848,Z5445,Z1848,Z1848⟩,⟨(R u49 Z2579 49),Z6016,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z247,Z3762,(R (R (R Z7443 u16 16) u64 64) u80 80),Z247⟩,⟨Z1329,Z4695,Z1329,Z1329⟩,⟨Z2038,Z5540,Z2038,Z2038⟩,⟨Z2778,(R (R Z6336 u16 16) u80 80),Z2778,Z2778⟩⟩,⟨⟨(R u15 Z513 15),Z4103,Z7701,(R u15 Z513 15)⟩,⟨(R u60 Z1429 60),Z5005,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R Z2210 u47 47),Z5643,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u60 Z2958 60),(R Z6648 u108 108),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4376,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5355 u84 84) u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z5745,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨(R (R u63 (R (R (R Z3234 u31 31) u47 47) u61 61) 63) u64 64),Z6850,(R (R u63 (R (R (R Z3234 u31 31) u47 47) u61 61) 63) u64 64),(R (R u63 (R (R (R Z3234 u31 31) u47 47) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3637,(R (R (R Z7201 u16 16) u64 64) u80 80),(R u65 Z68 65)⟩,⟨(R u24 Z1154 24),Z4568,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1894,(R Z5465 u103 103),Z1894,Z1894⟩,⟨(R u113 Z2617 113),Z6088,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u15 Z315 15),Z3821,(R (R (R Z7461 u16 16) u80 80) u108 108),(R u15 Z315 15)⟩,⟨Z1354,(R Z4946 u84 84),Z1354,Z1354⟩,⟨(R Z2077 u103 103),(R Z5561 u103 103),(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨Z2817,Z6412,Z2817,Z2817⟩⟩,⟨⟨Z558,(R Z4270 u84 84),Z7733,Z558⟩,⟨(R u93 Z1484 93),(R Z5029 u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2246,Z5668,Z2246,Z2246⟩,⟨(R u63 (R u60 Z3000 60) 63),(R (R Z6716 u16 16) u80 80),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨Z941,Z4422,Z941,Z941⟩,⟨Z1755,(R Z5375 u84 84),Z1755,Z1755⟩,⟨(R Z2485 u80 80),Z5779,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3323,(R Z6894 u108 108),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3679,(R Z7346 u108 108),(R u65 Z117 65)⟩,⟨(R u24 Z1202 24),Z4606,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z1948,Z5488,Z1948,Z1948⟩,⟨(R u113 Z2708 113),Z6160,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u24 (R u8 Z372 8) 24),Z3876,(R (R (R Z7478 u16 16) u64 64) u80 80),(R u24 (R u8 Z372 8) 24)⟩,⟨Z1388,Z4966,Z1388,Z1388⟩,⟨Z2133,Z5592,Z2133,Z2133⟩,⟨(R u24 Z2853 24),Z6520,(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨Z581,(R Z4300 u84 84),(R Z7776 u108 108),Z581⟩,⟨(R u29 Z1507 29),(R Z5315 u84 84),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u60 Z2262 60),Z5693,(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨(R u60 Z3056 60),(R (R Z6782 u16 16) u80 80),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z992,Z4452,Z992,Z992⟩,⟨Z1801,(R Z5397 u84 84),Z1801,Z1801⟩,⟨(R u113 Z2515 113),Z5812,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3410,(R Z7015 u64 64),Z3410,Z3410⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3503,Z7120,(R u65 Z22 65)⟩,⟨(R u93 Z1070 93),Z4519,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1831,Z5431,Z1831,Z1831⟩,⟨(R u113 Z2552 113),Z5964,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z191 u84 84),Z3726,(R (R Z7417 u16 16) u80 80),(R Z191 u84 84)⟩,⟨(R u93 Z1281 93),Z4658,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z1998 u47 47),Z5525,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨Z2763,Z6272,Z2763,Z2763⟩⟩,⟨⟨(R u78 Z492 78),Z4079,Z7579,(R u78 Z492 78)⟩,⟨Z1416,Z4991,Z1416,Z1416⟩,⟨(R Z2185 u108 108),Z5621,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u49 Z2907 49),(R Z6600 u64 64),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R (R u78 (R Z721 u77 77) 78) u80 80),Z4348,(R Z7821 u108 108),(R (R u78 (R Z721 u77 77) 78) u80 80)⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5340 u84 84),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u45 Z2332 45),(R Z5726 u103 103),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R (R Z3182 u61 61) u64 64),(R Z6817 u64 64),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3594,Z7161,(R u1 Z39 1)⟩,⟨Z1131,Z4540,Z1131,Z1131⟩,⟨Z1856,Z5449,Z1856,Z1856⟩,⟨(R u49 Z2589 49),Z6036,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z283,Z3767,(R (R Z7447 u16 16) u80 80),Z283⟩,⟨Z1336,Z4714,Z1336,Z1336⟩,⟨Z2042,Z5545,Z2042,Z2042⟩,⟨Z2783,Z6352,Z2783,Z2783⟩⟩,⟨⟨Z522,Z4107,Z7706,Z522⟩,⟨Z1434,Z5010,Z1434,Z1434⟩,⟨Z2231,Z5654,Z2231,Z2231⟩,⟨Z2978,Z6664,Z2978,Z2978⟩⟩,⟨⟨Z894,Z4387,Z894,Z894⟩,⟨Z1727,(R Z5359 u84 84),Z1727,Z1727⟩,⟨Z2435,Z5757,Z2435,Z2435⟩,⟨Z3305,Z6857,Z3305,Z3305⟩⟩⟩,⟨⟨⟨Z88,Z3644,(R (R Z7294 u16 16) u80 80),Z88⟩,⟨Z1186,Z4576,Z1186,Z1186⟩,⟨Z1924,Z5469,Z1924,Z1924⟩,⟨(R u60 Z2646 60),Z6108,(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),Z3854,(R (R Z7465 u16 16) u80 80),(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨Z1358,Z4952,Z1358,Z1358⟩,⟨(R (R Z2081 u72 72) u103 103),Z5567,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨(R Z2836 u103 103),Z6428,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z562,(R Z4277 u84 84),Z7739,Z562⟩,⟨(R u93 Z1489 93),(R Z5034 u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u60 Z2250 60),Z5674,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R u60 Z3009 60),Z6740,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z962,Z4431,Z962,Z962⟩,⟨Z1761,(R Z5380 u84 84),Z1761,Z1761⟩,⟨(R u49 Z2491 49),(R Z5790 u103 103),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3331,(R (R Z6932 u16 16) u80 80),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3688,(R Z7370 u108 108),(R u65 Z127 65)⟩,⟨(R u24 (R u8 Z1209 8) 24),Z4615,(R u24 (R u8 Z1209 8) 24),(R u24 (R u8 Z1209 8) 24)⟩,⟨Z1961,Z5494,Z1961,Z1961⟩,⟨(R u113 Z2720 113),Z6180,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z429 u13 13),Z3880,(R (R (R Z7482 u16 16) u64 64) u80 80),(R Z429 u13 13)⟩,⟨Z1393,Z4970,Z1393,Z1393⟩,⟨Z2152,Z5598,Z2152,Z2152⟩,⟨Z2868,Z6536,Z2868,Z2868⟩⟩,⟨⟨(R Z590 u16 16),Z4314,(R Z7780 u108 108),(R Z590 u16 16)⟩,⟨(R u93 (R u78 Z1529 78) 93),(R (R Z5319 u84 84) u103 103),(R u93 (R u78 Z1529 78) 93),(R u93 (R u78 Z1529 78) 93)⟩,⟨(R u45 Z2306 45),Z5700,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u60 Z3066 60),(R (R (R Z6786 u16 16) u80 80) u108 108),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R u24 Z996 24),Z4463,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R Z1814 u103 103),(R Z5403 u84 84),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2519 113),(R Z5824 u103 103),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3432,Z7066,Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3559,Z7126,(R u65 Z26 65)⟩,⟨(R u93 Z1083 93),(R Z4524 u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1835,(R Z5435 u103 103),Z1835,Z1835⟩,⟨(R u113 Z2556 113),Z5980,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z218 u13 13),Z3738,(R (R (R Z7422 u16 16) u64 64) u80 80),(R Z218 u13 13)⟩,⟨(R u93 Z1293 93),Z4667,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2030,Z5530,Z2030,Z2030⟩,⟨Z2770,(R (R Z6300 u16 16) u80 80),Z2770,Z2770⟩⟩,⟨⟨Z500,Z4087,(R Z7612 u108 108),Z500⟩,⟨Z1421,Z4995,Z1421,Z1421⟩,⟨Z2189,(R Z5628 u103 103),Z2189,Z2189⟩,⟨(R u113 Z2934 113),Z6616,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R (R (R u15 (R Z747 u13 13) 15) u16 16) u31 31) u47 47),Z4354,(R Z7830 u108 108),(R (R (R (R u15 (R Z747 u13 13) 15) u16 16) u31 31) u47 47)⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R Z5344 u84 84) u103 103),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u109 Z2356 109),Z5732,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3198,Z6837,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3615,(R (R Z7173 u16 16) u80 80),(R u1 Z44 1)⟩,⟨(R Z1143 u88 88),Z4554,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z1865 u108 108),Z5455,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u113 Z2603 113),Z6052,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u78 Z293 78),Z3793,(R (R (R Z7452 u16 16) u64 64) u80 80),(R u78 Z293 78)⟩,⟨Z1344,(R Z4938 u84 84),Z1344,Z1344⟩,⟨(R u8 Z2046 8),(R Z5551 u103 103),(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨Z2787,(R Z6376 u108 108),Z2787,Z2787⟩⟩,⟨⟨(R u15 Z531 15),(R Z4254 u84 84),(R Z7713 u108 108),(R u15 Z531 15)⟩,⟨Z1451,Z5016,Z1451,Z1451⟩,⟨(R Z2237 u108 108),Z5658,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z2991,Z6680,Z2991,Z2991⟩⟩,⟨⟨Z927,(R Z4392 u103 103),Z927,Z927⟩,⟨Z1733,(R (R Z5365 u84 84) u103 103),Z1733,Z1733⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),(R Z5763 u103 103),(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩,⟨(R (R Z3312 u124 124) u127 127),(R (R Z6868 u64 64) u108 108),(R (R Z3312 u124 124) u127 127),(R (R Z3312 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3652,(R (R Z7301 u16 16) u80 80),(R u1 Z99 1)⟩,⟨Z1193,(R Z4591 u103 103),Z1193,Z1193⟩,⟨Z1937,Z5475,Z1937,Z1937⟩,⟨(R Z2675 u124 124),Z6128,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z3861,(R (R (R Z7469 u16 16) u80 80) u108 108),(R (R Z352 u79 79) u103 103)⟩,⟨Z1368,Z4956,Z1368,Z1368⟩,⟨(R u45 Z2090 45),Z5573,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2840,Z6444,Z2840,Z2840⟩⟩,⟨⟨Z567,(R Z4286 u84 84),Z7743,Z567⟩,⟨(R u93 Z1495 93),Z5042,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u60 Z2254 60),(R Z5680 u103 103),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3041,(R (R Z6749 u16 16) u80 80),Z3041,Z3041⟩⟩,⟨⟨Z982,(R Z4439 u103 103),Z982,Z982⟩,⟨Z1770,(R Z5385 u84 84),Z1770,Z1770⟩,⟨(R u113 Z2507 113),Z5796,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3341,(R (R (R Z6939 u16 16) u80 80) u108 108),Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z139,Z3704,(R (R Z7400 u16 16) u80 80),Z139⟩,⟨(R u24 Z1214 24),(R Z4627 u103 103),(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨Z1969,Z5501,Z1969,Z1969⟩,⟨Z2736,Z6204,Z2736,Z2736⟩⟩,⟨⟨(R u65 Z446 65),Z3884,(R (R Z7486 u16 16) u80 80),(R u65 Z446 65)⟩,⟨Z1401,Z4974,Z1401,Z1401⟩,⟨Z2159,Z5602,Z2159,Z2159⟩,⟨Z2874,Z6552,Z2874,Z2874⟩⟩,⟨⟨Z599,Z4326,Z7785,Z599⟩,⟨(R u93 Z1533 93),(R Z5323 u84 84),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2315 109),Z5710,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R u60 Z3073 60) u64 64),(R (R Z6791 u16 16) u80 80),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R u24 Z1000 24),(R Z4484 u103 103),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1819,(R Z5410 u84 84),Z1819,Z1819⟩,⟨(R u49 Z2524 49),(R Z5833 u103 103),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3460,(R (R Z7072 u16 16) u80 80),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3570,Z7139,(R u65 Z30 65)⟩,⟨(R u24 Z1096 24),Z4529,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1840,Z5439,Z1840,Z1840⟩,⟨Z2575,Z6000,Z2575,Z2575⟩⟩,⟨⟨(R u65 Z232 65),Z3758,(R (R Z7438 u16 16) u80 80),(R u65 Z232 65)⟩,⟨Z1321,Z4680,Z1321,Z1321⟩,⟨(R u8 Z2034 8),Z5535,(R u8 Z2034 8),(R u8 Z2034 8)⟩,⟨Z2774,(R (R Z6320 u16 16) u80 80),Z2774,Z2774⟩⟩,⟨⟨(R u78 Z504 78),Z4095,Z7688,(R u78 Z504 78)⟩,⟨Z1425,Z5000,Z1425,Z1425⟩,⟨Z2199,Z5634,Z2199,Z2199⟩,⟨(R u60 Z2947 60),(R Z6632 u108 108),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4363,(R Z7845 u64 64),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5348 u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 Z2360 109),Z5738,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3207,Z6842,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3620,(R (R Z7192 u16 16) u80 80),(R u65 Z64 65)⟩,⟨(R Z1147 u88 88),(R Z4560 u103 103),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z1869 u108 108),Z5459,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u113 Z2613 113),Z6072,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u15 (R u8 Z305 8) 15),Z3810,(R (R Z7456 u16 16) u80 80),(R u15 (R u8 Z305 8) 15)⟩,⟨Z1349,(R Z4942 u84 84),Z1349,Z1349⟩,⟨Z2067,Z5555,Z2067,Z2067⟩,⟨(R u63 Z2796 63),Z6392,(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨Z546,(R Z4262 u84 84),Z7721,Z546⟩,⟨(R (R Z1463 u84 84) u124 124),Z5023,(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨Z2241,(R Z5664 u103 103),Z2241,Z2241⟩,⟨(R Z2996 u124 124),Z6704,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R Z932 u84 84),Z4404,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1737,(R Z5369 u84 84),Z1737,Z1737⟩,⟨Z2475,Z5770,Z2475,Z2475⟩,⟨(R Z3316 u124 124),(R (R Z6886 u16 16) u80 80),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3671,Z7318,(R u1 Z103 1)⟩,⟨(R Z1197 u88 88),Z4599,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1943,(R Z5482 u103 103),Z1943,Z1943⟩,⟨(R (R Z2679 u84 84) u124 124),(R Z6144 u108 108),(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨(R u24 (R u8 Z363 8) 24),Z3868,(R (R (R (R Z7473 u16 16) u64 64) u80 80) u108 108),(R u24 (R u8 Z363 8) 24)⟩,⟨Z1380,Z4960,Z1380,Z1380⟩,⟨(R u109 Z2116 109),Z5582,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2846,Z6504,Z2846,Z2846⟩⟩,⟨⟨Z574,(R Z4294 u84 84),(R Z7769 u108 108),Z574⟩,⟨(R u29 Z1501 29),Z5049,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u60 Z2258 60),(R Z5685 u103 103),(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨(R (R Z3048 u124 124) u127 127),Z6771,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R Z986 u84 84),Z4444,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1789,(R (R Z5391 u84 84) u103 103),Z1789,Z1789⟩,⟨(R u113 Z2511 113),Z5803,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3359,Z6990,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3710,(R (R Z7405 u16 16) u80 80),(R u8 Z160 8)⟩,⟨(R u24 (R u8 Z1218 8) 24),(R Z4635 u103 103),(R u24 (R u8 Z1218 8) 24),(R u24 (R u8 Z1218 8) 24)⟩,⟨Z1974,(R Z5513 u103 103),Z1974,Z1974⟩,⟨Z2749,Z6220,Z2749,Z2749⟩⟩,⟨⟨Z469,(R Z4058 u84 84),Z7495,Z469⟩,⟨Z1407,Z4980,Z1407,Z1407⟩,⟨Z2170,(R Z5609 u103 103),Z2170,Z2170⟩,⟨Z2883,(R Z6568 u64 64),Z2883,Z2883⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4332,(R Z7800 u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u93 Z1580 93),(R Z5330 u84 84),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2320 109),Z5715,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R (R u60 Z3078 60) u64 64),Z6800,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z1004,Z4492,Z1004,Z1004⟩,⟨Z1823,Z5420,Z1823,Z1823⟩,⟨(R u49 Z2528 49),Z5845,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3465,(R (R Z7076 u16 16) u80 80),Z3465,Z3465⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3496,(R (R (R Z7081 u16 16) u64 64) u80 80),(R u65 Z19 65)⟩,⟨Z1009,Z4506,Z1009,Z1009⟩,⟨Z1828,Z5426,Z1828,Z1828⟩,⟨(R u113 Z2549 113),Z5864,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R (R Z188 u72 72) u84 84),Z3719,(R (R Z7412 u16 16) u80 80),(R (R Z188 u72 72) u84 84)⟩,⟨Z1254,Z4652,Z1254,Z1254⟩,⟨Z1987,Z5522,Z1987,Z1987⟩,⟨Z2755,Z6252,Z2755,Z2755⟩⟩,⟨⟨Z488,Z4071,Z7533,Z488⟩,⟨Z1412,Z4986,Z1412,Z1412⟩,⟨Z2182,(R Z5617 u103 103),Z2182,Z2182⟩,⟨(R Z2891 u88 88),Z6588,(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨(R (R u78 (R Z718 u77 77) 78) u80 80),(R Z4339 u103 103),Z7808,(R (R u78 (R Z718 u77 77) 78) u80 80)⟩,⟨(R u24 Z1617 24),(R Z5335 u84 84),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨Z2329,Z5721,Z2329,Z2329⟩,⟨(R (R Z3179 u61 61) u64 64),Z6812,(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3585,(R Z7156 u108 108),(R u1 Z36 1)⟩,⟨Z1114,Z4536,Z1114,Z1114⟩,⟨Z1850,(R Z5446 u103 103),Z1850,Z1850⟩,⟨(R u49 Z2586 49),Z6020,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u8 Z263 8),Z3763,(R (R Z7444 u16 16) u80 80),(R u8 Z263 8)⟩,⟨Z1330,Z4696,Z1330,Z1330⟩,⟨(R u8 Z2039 8),Z5542,(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨Z2780,(R (R Z6340 u16 16) u80 80),Z2780,Z2780⟩⟩,⟨⟨(R u15 Z517 15),Z4104,Z7702,(R u15 Z517 15)⟩,⟨(R u60 Z1431 60),Z5006,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R Z2211 u47 47),Z5645,(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨(R u60 Z2959 60),(R (R Z6652 u64 64) u108 108),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4377,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5356 u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u109 (R u78 Z2365 78) 109),Z5748,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨(R (R u63 (R (R (R Z3235 u31 31) u47 47) u61 61) 63) u64 64),Z6854,(R (R u63 (R (R (R Z3235 u31 31) u47 47) u61 61) 63) u64 64),(R (R u63 (R (R (R Z3235 u31 31) u47 47) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3639,Z7239,(R u65 Z69 65)⟩,⟨(R u24 Z1155 24),Z4571,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u109 Z1905 109),Z5466,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2626,Z6092,Z2626,Z2626⟩⟩,⟨⟨Z316,Z3823,(R (R Z7462 u16 16) u80 80),Z316⟩,⟨Z1355,(R Z4947 u84 84),Z1355,Z1355⟩,⟨(R (R Z2078 u72 72) u103 103),(R Z5562 u103 103),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2820,Z6416,Z2820,Z2820⟩⟩,⟨⟨(R Z559 u79 79),(R Z4272 u84 84),(R Z7734 u108 108),(R Z559 u79 79)⟩,⟨(R u93 Z1485 93),(R Z5030 u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2247,Z5670,Z2247,Z2247⟩,⟨(R u60 Z3002 60),Z6720,(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨Z957,Z4424,Z957,Z957⟩,⟨Z1756,(R Z5376 u84 84),Z1756,Z1756⟩,⟨(R (R Z2486 u80 80) u108 108),Z5781,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,⟨Z3325,(R Z6900 u64 64),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3680,Z7351,(R u65 Z118 65)⟩,⟨(R u24 (R u8 Z1204 8) 24),Z4607,(R u24 (R u8 Z1204 8) 24),(R u24 (R u8 Z1204 8) 24)⟩,⟨Z1950,Z5489,Z1950,Z1950⟩,⟨(R u113 Z2713 113),Z6164,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z3877,(R (R Z7479 u16 16) u80 80),(R (R u8 Z375 8) u16 16)⟩,⟨Z1389,Z4967,Z1389,Z1389⟩,⟨Z2136,Z5593,Z2136,Z2136⟩,⟨(R u24 Z2856 24),Z6524,(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨Z585,(R Z4306 u84 84),(R Z7777 u108 108),Z585⟩,⟨(R u29 Z1509 29),(R Z5316 u84 84),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2264,Z5694,Z2264,Z2264⟩,⟨(R u60 Z3060 60),(R (R Z6783 u16 16) u80 80),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z993,Z4454,Z993,Z993⟩,⟨Z1811,(R Z5398 u84 84),Z1811,Z1811⟩,⟨(R u113 Z2516 113),(R Z5819 u103 103),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3417,(R (R Z7053 u16 16) u80 80),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3505,(R Z7121 u108 108),(R u65 Z23 65)⟩,⟨(R u93 Z1076 93),Z4520,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1832,Z5432,Z1832,Z1832⟩,⟨(R u113 Z2553 113),Z5968,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),Z3733,(R (R Z7419 u16 16) u80 80),(R (R Z192 u72 72) u84 84)⟩,⟨(R u93 Z1286 93),Z4659,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z1999 u47 47),Z5526,(R Z1999 u47 47),(R Z1999 u47 47)⟩,⟨Z2764,Z6280,Z2764,Z2764⟩⟩,⟨⟨(R u78 Z496 78),Z4080,Z7582,(R u78 Z496 78)⟩,⟨(R u60 Z1417 60),Z4992,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R Z2186 u108 108),Z5623,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u113 Z2921 113),(R Z6604 u108 108),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u78 (R Z722 u77 77) 78),Z4350,(R (R Z7822 u64 64) u108 108),(R u78 (R Z722 u77 77) 78)⟩,⟨(R Z1654 u88 88),(R Z5341 u84 84),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u45 Z2334 45),(R Z5727 u103 103),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3183 u61 61),Z6831,(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3596,Z7167,(R u1 Z41 1)⟩,⟨Z1140,Z4546,Z1140,Z1140⟩,⟨Z1857,Z5450,Z1857,Z1857⟩,⟨(R u49 Z2590 49),Z6040,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u78 Z290 78),Z3769,(R (R Z7449 u16 16) u80 80),(R u78 Z290 78)⟩,⟨Z1337,Z4715,Z1337,Z1337⟩,⟨(R u8 Z2043 8),Z5546,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨Z2784,Z6360,Z2784,Z2784⟩⟩,⟨⟨(R u15 Z524 15),Z4114,Z7709,(R u15 Z524 15)⟩,⟨Z1440,(R Z5013 u103 103),Z1440,Z1440⟩,⟨Z2232,(R Z5655 u103 103),Z2232,Z2232⟩,⟨Z2979,Z6668,Z2979,Z2979⟩⟩,⟨⟨Z906,(R Z4389 u103 103),Z906,Z906⟩,⟨Z1729,(R Z5361 u84 84),Z1729,Z1729⟩,⟨Z2446,Z5759,Z2446,Z2446⟩,⟨Z3306,(R Z6862 u64 64),Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3645,(R (R Z7296 u16 16) u80 80),(R u1 Z90 1)⟩,⟨Z1187,Z4583,Z1187,Z1187⟩,⟨Z1930,Z5471,Z1930,Z1930⟩,⟨(R u60 Z2648 60),(R (R Z6112 u16 16) u80 80),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3858,(R (R Z7466 u16 16) u80 80),(R (R Z349 u72 72) u103 103)⟩,⟨Z1359,Z4953,Z1359,Z1359⟩,⟨Z2083,Z5568,Z2083,Z2083⟩,⟨(R (R Z2837 u103 103) u127 127),Z6432,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨(R Z563 u79 79),(R Z4280 u84 84),(R Z7740 u64 64),(R Z563 u79 79)⟩,⟨(R u93 Z1490 93),Z5036,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2251,Z5675,Z2251,Z2251⟩,⟨(R u63 Z3012 63),(R Z6741 u108 108),(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩,⟨⟨Z979,Z4434,Z979,Z979⟩,⟨Z1762,(R (R Z5382 u84 84) u103 103),Z1762,Z1762⟩,⟨(R u49 Z2494 49),(R Z5791 u103 103),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3333,(R (R Z6933 u16 16) u80 80),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3690,(R Z7381 u108 108),(R u65 Z128 65)⟩,⟨(R u24 (R u8 Z1211 8) 24),Z4616,(R u24 (R u8 Z1211 8) 24),(R u24 (R u8 Z1211 8) 24)⟩,⟨Z1962,Z5495,Z1962,Z1962⟩,⟨(R u113 Z2726 113),Z6184,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3881,(R (R Z7483 u16 16) u80 80),(R u65 Z434 65)⟩,⟨Z1394,(R Z4971 u103 103),Z1394,Z1394⟩,⟨Z2156,Z5599,Z2156,Z2156⟩,⟨Z2869,Z6540,Z2869,Z2869⟩⟩,⟨⟨(R Z591 u16 16),Z4318,(R (R Z7781 u64 64) u108 108),(R Z591 u16 16)⟩,⟨(R u93 Z1530 93),(R Z5320 u84 84),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R (R (R u45 (R Z2312 u13 13) 45) u47 47) u61 61),Z5703,(R (R (R u45 (R Z2312 u13 13) 45) u47 47) u61 61),(R (R (R u45 (R Z2312 u13 13) 45) u47 47) u61 61)⟩,⟨(R u60 Z3067 60),(R (R Z6787 u16 16) u80 80),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z997,Z4464,Z997,Z997⟩,⟨Z1815,(R Z5404 u84 84),Z1815,Z1815⟩,⟨(R u113 Z2521 113),(R Z5826 u103 103),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3434,(R (R Z7068 u16 16) u80 80),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3563,(R Z7130 u108 108),(R u65 Z27 65)⟩,⟨(R u93 Z1088 93),Z4526,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1836,Z5436,Z1836,Z1836⟩,⟨(R u113 Z2557 113),Z5988,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3739,(R (R Z7435 u16 16) u80 80),(R u65 Z221 65)⟩,⟨(R u93 Z1299 93),Z4668,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2031,Z5532,Z2031,Z2031⟩,⟨Z2771,(R (R Z6308 u16 16) u80 80),Z2771,Z2771⟩⟩,⟨⟨Z501,Z4088,(R (R Z7617 u64 64) u108 108),Z501⟩,⟨(R u60 Z1422 60),Z4996,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2191,(R Z5630 u103 103),Z2191,Z2191⟩,⟨(R u113 Z2939 113),Z6620,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R (R (R (R u15 (R Z748 u13 13) 15) u16 16) u31 31) u47 47),Z4355,(R (R Z7831 u64 64) u108 108),(R (R (R (R u15 (R Z748 u13 13) 15) u16 16) u31 31) u47 47)⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z5345 u84 84),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u109 Z2357 109),Z5733,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3199,Z6839,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3616,Z7177,(R u1 Z45 1)⟩,⟨(R Z1144 u88 88),Z4555,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R Z1866 u108 108),(R Z5456 u103 103),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u113 Z2604 113),Z6060,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z296 u72 72),Z3794,(R (R Z7453 u16 16) u80 80),(R Z296 u72 72)⟩,⟨Z1345,(R Z4939 u84 84),Z1345,Z1345⟩,⟨(R u8 Z2048 8),Z5552,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨(R u63 Z2789 63),Z6380,(R u63 Z2789 63),(R u63 Z2789 63)⟩⟩,⟨⟨Z536,(R Z4256 u84 84),(R Z7715 u108 108),Z536⟩,⟨(R Z1460 u84 84),Z5017,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R Z2238 u108 108),Z5659,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z2993 u124 124),(R Z6688 u64 64),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z928,Z4395,Z928,Z928⟩,⟨Z1734,(R Z5366 u84 84),Z1734,Z1734⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),(R Z5764 u103 103),(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩,⟨(R (R Z3313 u124 124) u127 127),Z6872,(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3656,(R (R Z7305 u16 16) u80 80),(R u1 Z100 1)⟩,⟨Z1194,(R Z4592 u103 103),Z1194,Z1194⟩,⟨Z1940,Z5476,Z1940,Z1940⟩,⟨(R (R Z2676 u84 84) u124 124),Z6132,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨(R u24 (R u8 Z356 8) 24),Z3863,(R (R (R Z7470 u16 16) u80 80) u108 108),(R u24 (R u8 Z356 8) 24)⟩,⟨Z1369,Z4957,Z1369,Z1369⟩,⟨Z2107,Z5575,Z2107,Z2107⟩,⟨Z2841,(R Z6448 u64 64),Z2841,Z2841⟩⟩,⟨⟨Z568,(R Z4288 u84 84),(R Z7747 u64 64),Z568⟩,⟨(R u93 Z1497 93),Z5043,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2255,(R Z5681 u103 103),Z2255,Z2255⟩,⟨Z3045,(R Z6757 u108 108),Z3045,Z3045⟩⟩,⟨⟨(R Z983 u84 84),(R Z4440 u103 103),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1786,(R Z5386 u84 84),Z1786,Z1786⟩,⟨(R u113 Z2508 113),Z5798,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3351,(R (R Z6944 u16 16) u80 80),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z141,Z3706,(R (R Z7402 u16 16) u80 80),Z141⟩,⟨(R u24 (R u8 Z1215 8) 24),(R Z4628 u103 103),(R u24 (R u8 Z1215 8) 24),(R u24 (R u8 Z1215 8) 24)⟩,⟨Z1971,Z5504,Z1971,Z1971⟩,⟨Z2742,(R Z6208 u108 108),Z2742,Z2742⟩⟩,⟨⟨(R u65 Z447 65),Z3885,(R (R (R Z7487 u16 16) u64 64) u80 80),(R u65 Z447 65)⟩,⟨Z1402,Z4975,Z1402,Z1402⟩,⟨Z2160,Z5603,Z2160,Z2160⟩,⟨Z2877,Z6556,Z2877,Z2877⟩⟩,⟨⟨Z605,Z4327,(R Z7797 u108 108),Z605⟩,⟨(R u93 (R u78 Z1534 78) 93),(R Z5325 u84 84),(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u109 Z2316 109),Z5711,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R (R u60 Z3074 60) u64 64),(R (R (R Z6792 u16 16) u64 64) u80 80),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R u24 Z1001 24),Z4487,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1820,(R Z5413 u84 84),Z1820,Z1820⟩,⟨(R u49 Z2525 49),Z5839,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3462,(R (R Z7073 u16 16) u80 80),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3572,(R Z7145 u108 108),(R u65 Z31 65)⟩,⟨(R u24 Z1106 24),Z4530,(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨Z1842,Z5441,Z1842,Z1842⟩,⟨(R u49 Z2576 49),(R Z6004 u108 108),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3759,(R (R Z7440 u16 16) u80 80),(R u65 Z233 65)⟩,⟨Z1322,Z4687,Z1322,Z1322⟩,⟨Z2035,Z5536,Z2035,Z2035⟩,⟨Z2775,(R (R (R Z6324 u16 16) u80 80) u108 108),Z2775,Z2775⟩⟩,⟨⟨Z505,Z4096,(R Z7698 u108 108),Z505⟩,⟨(R u60 Z1426 60),Z5002,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2203,Z5636,Z2203,Z2203⟩,⟨Z2952,(R Z6636 u108 108),Z2952,Z2952⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4364,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5350 u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 Z2361 109),Z5739,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3208,(R Z6847 u64 64),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3632,(R (R (R Z7195 u16 16) u80 80) u108 108),(R u65 Z65 65)⟩,⟨Z1148,Z4563,Z1148,Z1148⟩,⟨(R Z1870 u108 108),Z5460,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u113 Z2614 113),(R Z6076 u108 108),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u15 (R u8 Z308 8) 15),Z3813,(R (R Z7457 u16 16) u80 80),(R u15 (R u8 Z308 8) 15)⟩,⟨Z1350,(R Z4943 u84 84),Z1350,Z1350⟩,⟨Z2068,Z5557,Z2068,Z2068⟩,⟨(R u63 Z2801 63),Z6396,(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨Z547,(R Z4264 u84 84),Z7724,Z547⟩,⟨(R (R Z1464 u84 84) u124 124),Z5024,(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨Z2243,Z5665,Z2243,Z2243⟩,⟨Z2997,(R Z6708 u64 64),Z2997,Z2997⟩⟩,⟨⟨(R Z933 u84 84),Z4406,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1749,(R Z5371 u84 84),Z1749,Z1749⟩,⟨(R Z2482 u108 108),Z5772,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3318,Z6890,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3672,Z7330,(R u1 Z104 1)⟩,⟨(R Z1198 u88 88),Z4602,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1945,(R Z5483 u103 103),Z1945,Z1945⟩,⟨(R (R Z2680 u84 84) u124 124),Z6148,(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨(R u24 (R u8 Z365 8) 24),Z3873,(R (R Z7475 u16 16) u80 80),(R u24 (R u8 Z365 8) 24)⟩,⟨(R Z1381 u31 31),Z4961,(R Z1381 u31 31),(R Z1381 u31 31)⟩,⟨(R u109 Z2121 109),Z5587,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u24 Z2847 24),(R Z6508 u108 108),(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨Z575,(R Z4295 u84 84),Z7770,Z575⟩,⟨(R u29 Z1502 29),Z5052,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u60 Z2259 60),Z5688,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R (R Z3050 u124 124) u127 127),(R Z6772 u108 108),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z988,Z4447,Z988,Z988⟩,⟨Z1791,(R (R Z5392 u84 84) u103 103),Z1791,Z1791⟩,⟨(R u113 Z2512 113),Z5805,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3366,Z6993,Z3366,Z3366⟩⟩⟩,⟨⟨⟨Z161,Z3713,(R (R Z7407 u16 16) u80 80),Z161⟩,⟨(R u24 Z1219 24),(R Z4636 u103 103),(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨Z1975,Z5514,Z1975,Z1975⟩,⟨Z2750,Z6224,Z2750,Z2750⟩⟩,⟨⟨Z473,Z4062,Z7498,Z473⟩,⟨Z1408,Z4981,Z1408,Z1408⟩,⟨Z2171,Z5610,Z2171,Z2171⟩,⟨Z2887,Z6572,Z2887,Z2887⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4334,Z7803,(R (R Z616 u80 80) u108 108)⟩,⟨(R u93 Z1581 93),(R Z5331 u84 84),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2322 109),(R Z5717 u103 103),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6803,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z1005,Z4495,Z1005,Z1005⟩,⟨Z1824,Z5422,Z1824,Z1824⟩,⟨(R u49 Z2529 49),Z5848,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3467,(R (R Z7077 u16 16) u80 80),Z3467,Z3467⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3498,Z7091,(R u65 Z20 65)⟩,⟨Z1042,Z4515,Z1042,Z1042⟩,⟨Z1829,Z5427,Z1829,Z1829⟩,⟨(R u113 Z2550 113),Z5956,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z189 u72 72),Z3721,(R (R Z7415 u16 16) u80 80),(R Z189 u72 72)⟩,⟨(R u29 Z1255 29),Z4655,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1993,Z5523,Z1993,Z1993⟩,⟨Z2757,Z6260,Z2757,Z2757⟩⟩,⟨⟨Z489,Z4072,(R Z7549 u108 108),Z489⟩,⟨Z1413,Z4987,Z1413,Z1413⟩,⟨(R Z2183 u108 108),Z5618,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R Z2892 u88 88),Z6592,(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨(R (R u78 (R Z719 u77 77) 78) u80 80),(R Z4340 u103 103),Z7815,(R (R u78 (R Z719 u77 77) 78) u80 80)⟩,⟨(R (R (R Z1629 u16 16) u31 31) u64 64),(R Z5336 u84 84),(R (R (R Z1629 u16 16) u31 31) u64 64),(R (R (R Z1629 u16 16) u31 31) u64 64)⟩,⟨(R u45 Z2330 45),Z5723,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R (R Z3180 u61 61) u64 64),Z6815,(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3589,(R (R Z7157 u64 64) u108 108),(R u1 Z37 1)⟩,⟨Z1127,Z4538,Z1127,Z1127⟩,⟨Z1851,Z5447,Z1851,Z1851⟩,⟨(R u49 Z2587 49),Z6024,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u78 Z281 78),Z3764,(R (R Z7445 u16 16) u80 80),(R u78 Z281 78)⟩,⟨Z1333,Z4703,Z1333,Z1333⟩,⟨(R u8 Z2040 8),(R Z5543 u103 103),(R u8 Z2040 8),(R u8 Z2040 8)⟩,⟨Z2781,(R (R Z6344 u16 16) u80 80),Z2781,Z2781⟩⟩,⟨⟨(R u15 Z518 15),Z4105,Z7703,(R u15 Z518 15)⟩,⟨(R u60 Z1432 60),Z5007,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R Z2212 u47 47),Z5648,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u60 Z2962 60),Z6656,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4378,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1712,(R Z5357 u84 84),Z1712,Z1712⟩,⟨(R u109 Z2409 109),(R Z5753 u103 103),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R u63 (R (R (R Z3237 u31 31) u47 47) u61 61) 63),(R Z6855 u64 64),(R u63 (R (R (R Z3237 u31 31) u47 47) u61 61) 63),(R u63 (R (R (R Z3237 u31 31) u47 47) u61 61) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3641,(R Z7258 u108 108),(R u65 Z70 65)⟩,⟨(R u24 Z1158 24),Z4574,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u109 Z1906 109),Z5467,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2628,Z6096,Z2628,Z2628⟩⟩,⟨⟨(R u15 Z320 15),Z3824,(R (R Z7463 u16 16) u80 80),(R u15 Z320 15)⟩,⟨Z1356,(R Z4948 u84 84),Z1356,Z1356⟩,⟨(R (R Z2079 u72 72) u103 103),(R Z5564 u103 103),(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨(R (R Z2834 u103 103) u127 127),Z6420,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨(R Z560 u79 79),(R Z4273 u84 84),Z7735,(R Z560 u79 79)⟩,⟨(R u93 Z1486 93),(R Z5031 u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u60 Z2248 60),(R Z5672 u103 103),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u63 (R u60 Z3005 60) 63),Z6723,(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨Z959,Z4426,Z959,Z959⟩,⟨Z1759,(R Z5377 u84 84),Z1759,Z1759⟩,⟨(R (R Z2487 u80 80) u108 108),Z5784,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,⟨Z3327,Z6924,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3682,(R Z7363 u108 108),(R u65 Z125 65)⟩,⟨(R u24 Z1206 24),Z4608,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z1954,Z5490,Z1954,Z1954⟩,⟨(R u113 Z2714 113),(R Z6168 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3878,(R (R Z7480 u16 16) u80 80),(R u1 Z408 1)⟩,⟨Z1390,Z4968,Z1390,Z1390⟩,⟨Z2150,Z5594,Z2150,Z2150⟩,⟨(R u24 Z2859 24),Z6528,(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨(R Z586 u16 16),(R Z4308 u84 84),(R Z7778 u108 108),(R Z586 u16 16)⟩,⟨(R u93 Z1527 93),(R Z5317 u84 84),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2298 45),Z5696,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u60 Z3061 60),(R (R Z6784 u16 16) u80 80),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u24 Z994 24),Z4455,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R Z1812 u103 103),(R Z5399 u84 84),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2517 113),(R Z5821 u103 103),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3422,Z7060,Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3506,Z7122,(R u65 Z24 65)⟩,⟨(R u93 Z1077 93),(R Z4522 u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1833,Z5433,Z1833,Z1833⟩,⟨(R u113 Z2554 113),(R (R Z5972 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R (R Z193 u72 72) u84 84),Z3735,(R (R Z7420 u16 16) u80 80),(R (R Z193 u72 72) u84 84)⟩,⟨(R u93 Z1287 93),Z4660,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2001 u47 47),Z5527,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨Z2768,Z6284,Z2768,Z2768⟩⟩,⟨⟨(R u78 Z497 78),Z4083,(R Z7598 u108 108),(R u78 Z497 78)⟩,⟨Z1419,Z4993,Z1419,Z1419⟩,⟨Z2187,(R Z5625 u103 103),Z2187,Z2187⟩,⟨(R u113 Z2928 113),Z6608,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R (R u15 (R Z745 u13 13) 15) u16 16) u31 31),Z4351,(R Z7824 u108 108),(R (R (R u15 (R Z745 u13 13) 15) u16 16) u31 31)⟩,⟨(R Z1655 u80 80),(R Z5342 u84 84),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u45 Z2335 45),(R Z5728 u103 103),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3195,(R Z6832 u108 108),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3613,(R Z7169 u64 64),(R u1 Z42 1)⟩,⟨Z1141,Z4547,Z1141,Z1141⟩,⟨Z1860,Z5452,Z1860,Z1860⟩,⟨(R u49 Z2591 49),(R (R Z6044 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u78 Z291 78),Z3771,(R (R Z7450 u16 16) u80 80),(R u78 Z291 78)⟩,⟨Z1341,Z4716,Z1341,Z1341⟩,⟨Z2044,Z5547,Z2044,Z2044⟩,⟨Z2785,Z6364,Z2785,Z2785⟩⟩,⟨⟨Z528,Z4115,Z7710,Z528⟩,⟨Z1442,Z5014,Z1442,Z1442⟩,⟨Z2235,Z5656,Z2235,Z2235⟩,⟨Z2989,(R Z6672 u64 64),Z2989,Z2989⟩⟩,⟨⟨Z907,(R Z4390 u103 103),Z907,Z907⟩,⟨Z1730,(R Z5363 u84 84),Z1730,Z1730⟩,⟨(R (R Z2456 u47 47) u64 64),(R Z5761 u103 103),(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩,⟨Z3310,(R Z6863 u108 108),Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3649,(R (R Z7298 u16 16) u80 80),(R u1 Z91 1)⟩,⟨Z1190,Z4584,Z1190,Z1190⟩,⟨Z1931,(R Z5473 u103 103),Z1931,Z1931⟩,⟨Z2651,Z6116,Z2651,Z2651⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),Z3859,(R (R (R Z7467 u16 16) u64 64) u80 80),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨Z1360,Z4954,Z1360,Z1360⟩,⟨(R u45 Z2084 45),Z5570,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R Z2838 u103 103) u127 127),Z6436,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨(R Z564 u79 79),(R (R Z4281 u84 84) u103 103),(R Z7741 u108 108),(R Z564 u79 79)⟩,⟨(R u93 Z1492 93),Z5038,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u60 Z2252 60),Z5676,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R u63 Z3016 63),(R Z6747 u64 64),(R u63 Z3016 63),(R u63 Z3016 63)⟩⟩,⟨⟨Z980,Z4435,Z980,Z980⟩,⟨Z1763,(R Z5383 u84 84),Z1763,Z1763⟩,⟨(R u49 Z2505 49),(R Z5792 u103 103),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3335,(R (R Z6935 u16 16) u80 80),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3691,(R Z7397 u64 64),(R u65 Z129 65)⟩,⟨(R u24 Z1212 24),(R Z4623 u103 103),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z1963,Z5497,Z1963,Z1963⟩,⟨Z2731,Z6192,Z2731,Z2731⟩⟩,⟨⟨(R u65 Z440 65),Z3882,(R (R Z7484 u16 16) u80 80),(R u65 Z440 65)⟩,⟨Z1395,Z4972,Z1395,Z1395⟩,⟨Z2157,(R Z5600 u103 103),Z2157,Z2157⟩,⟨Z2871,(R Z6544 u108 108),Z2871,Z2871⟩⟩,⟨⟨Z593,Z4322,Z7783,Z593⟩,⟨(R u93 Z1531 93),(R Z5321 u84 84),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2313 109),Z5708,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u60 Z3068 60),(R (R Z6788 u16 16) u80 80),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z998,Z4470,Z998,Z998⟩,⟨(R Z1817 u103 103),(R Z5406 u84 84),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2522,(R Z5828 u103 103),Z2522,Z2522⟩,⟨Z3437,(R (R Z7069 u16 16) u80 80),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3564,Z7137,(R u65 Z28 65)⟩,⟨Z1091,Z4527,Z1091,Z1091⟩,⟨Z1837,Z5437,Z1837,Z1837⟩,⟨(R u113 Z2558 113),Z5992,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3741,(R (R Z7436 u16 16) u80 80),(R u65 Z226 65)⟩,⟨Z1304,Z4675,Z1304,Z1304⟩,⟨Z2032,Z5533,Z2032,Z2032⟩,⟨Z2772,(R (R Z6312 u16 16) u80 80),Z2772,Z2772⟩⟩,⟨⟨(R u78 Z502 78),(R Z4091 u103 103),(R Z7622 u64 64),(R u78 Z502 78)⟩,⟨(R u60 Z1423 60),Z4997,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2197,Z5632,Z2197,Z2197⟩,⟨Z2942,Z6624,Z2942,Z2942⟩⟩,⟨⟨(R (R (R u15 (R Z750 u13 13) 15) u31 31) u47 47),Z4356,(R Z7839 u64 64),(R (R (R u15 (R Z750 u13 13) 15) u31 31) u47 47)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5346 u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2358 109),Z5734,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3205,Z6840,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3618,(R Z7181 u108 108),(R u65 Z62 65)⟩,⟨(R Z1145 u88 88),Z4556,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1867,Z5457,Z1867,Z1867⟩,⟨(R u113 Z2605 113),Z6064,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z300,Z3795,(R (R (R Z7454 u16 16) u80 80) u108 108),Z300⟩,⟨Z1347,(R Z4940 u84 84),Z1347,Z1347⟩,⟨(R u8 Z2050 8),Z5553,(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨(R u63 Z2792 63),Z6384,(R u63 Z2792 63),(R u63 Z2792 63)⟩⟩,⟨⟨Z541,(R Z4258 u84 84),(R Z7716 u108 108),Z541⟩,⟨(R (R Z1461 u84 84) u124 124),(R Z5021 u103 103),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R Z2239 u108 108),Z5661,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R Z2994 u124 124),Z6692,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R Z930 u84 84),Z4396,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1735,(R Z5367 u84 84),Z1735,Z1735⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),(R Z5766 u103 103),(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩,⟨(R Z3314 u127 127),(R Z6873 u64 64),(R Z3314 u127 127),(R Z3314 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3658,(R (R (R Z7306 u16 16) u64 64) u80 80),(R u1 Z101 1)⟩,⟨(R Z1195 u88 88),Z4595,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1941,Z5477,Z1941,Z1941⟩,⟨(R Z2677 u84 84),Z6136,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R u24 (R u8 Z359 8) 24),Z3864,(R (R (R Z7471 u16 16) u80 80) u108 108),(R u24 (R u8 Z359 8) 24)⟩,⟨Z1370,(R Z4958 u103 103),Z1370,Z1370⟩,⟨(R u109 Z2110 109),Z5577,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2843,Z6496,Z2843,Z2843⟩⟩,⟨⟨Z569,(R Z4291 u84 84),(R Z7748 u108 108),Z569⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5045,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u60 Z2256 60),(R Z5682 u103 103),(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R (R Z3046 u124 124) u127 127),(R (R Z6764 u16 16) u80 80),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R Z984 u84 84),Z4442,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1787,(R Z5388 u84 84),Z1787,Z1787⟩,⟨(R u113 Z2509 113),Z5800,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3352,(R (R (R Z6945 u16 16) u64 64) u80 80),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3707,(R (R Z7403 u16 16) u80 80),(R u8 Z158 8)⟩,⟨(R u24 Z1216 24),(R Z4631 u103 103),(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z1972,Z5510,Z1972,Z1972⟩,⟨Z2743,Z6212,Z2743,Z2743⟩⟩,⟨⟨(R Z455 u77 77),Z3886,(R (R (R Z7488 u16 16) u64 64) u80 80),(R Z455 u77 77)⟩,⟨Z1404,Z4977,Z1404,Z1404⟩,⟨Z2161,Z5604,Z2161,Z2161⟩,⟨Z2878,Z6560,Z2878,Z2878⟩⟩,⟨⟨(R Z612 u80 80),Z4328,(R Z7798 u108 108),(R Z612 u80 80)⟩,⟨(R u93 Z1535 93),(R Z5328 u84 84),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2318 109),Z5712,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R (R u60 Z3075 60) u64 64),Z6793,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R u24 Z1002 24),Z4488,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1821,Z5418,Z1821,Z1821⟩,⟨(R u49 Z2526 49),Z5841,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3463,(R (R Z7074 u16 16) u80 80),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3574,(R Z7151 u64 64),(R u65 Z32 65)⟩,⟨(R u24 Z1107 24),Z4531,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1845,Z5443,Z1845,Z1845⟩,⟨(R u49 Z2577 49),Z6008,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3760,(R (R Z7441 u16 16) u80 80),(R u65 Z239 65)⟩,⟨Z1323,Z4688,Z1323,Z1323⟩,⟨Z2036,Z5537,Z2036,Z2036⟩,⟨Z2776,(R (R Z6328 u16 16) u80 80),Z2776,Z2776⟩⟩,⟨⟨Z509,Z4099,Z7699,Z509⟩,⟨Z1427,Z5003,Z1427,Z1427⟩,⟨Z2205,Z5638,Z2205,Z2205⟩,⟨Z2956,(R Z6640 u108 108),Z2956,Z2956⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4370,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5352 u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u109 (R u78 Z2362 78) 109),Z5741,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3209,Z6848,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3633,(R (R Z7199 u16 16) u80 80),(R u65 Z66 65)⟩,⟨(R u24 Z1149 24),Z4564,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R u45 Z1873 45),Z5462,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2615 113),Z6080,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u15 (R u8 Z309 8) 15),Z3816,(R (R Z7459 u16 16) u80 80),(R u15 (R u8 Z309 8) 15)⟩,⟨Z1352,(R (R Z4944 u84 84) u103 103),Z1352,Z1352⟩,⟨Z2070,(R Z5559 u103 103),Z2070,Z2070⟩,⟨(R u63 Z2807 63),(R Z6400 u64 64),(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨Z548,(R Z4266 u84 84),Z7730,Z548⟩,⟨(R (R Z1465 u84 84) u124 124),Z5025,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨Z2244,Z5666,Z2244,Z2244⟩,⟨(R Z2998 u124 124),(R Z6712 u64 64),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z934,Z4414,Z934,Z934⟩,⟨Z1752,(R Z5373 u84 84),Z1752,Z1752⟩,⟨(R (R Z2483 u80 80) u108 108),Z5775,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3319,Z6892,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3675,Z7344,(R u65 Z115 65)⟩,⟨(R Z1199 u88 88),Z4603,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1946,(R Z5484 u103 103),Z1946,Z1946⟩,⟨(R u49 Z2682 49),Z6152,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u8 Z366 8),Z3874,(R (R Z7476 u16 16) u80 80),(R u8 Z366 8)⟩,⟨(R Z1382 u31 31),Z4962,(R Z1382 u31 31),(R Z1382 u31 31)⟩,⟨(R u109 Z2122 109),Z5588,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u24 Z2850 24),Z6512,(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨Z579,(R Z4296 u84 84),Z7771,Z579⟩,⟨(R u29 Z1504 29),(R Z5313 u84 84),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2260,Z5689,Z2260,Z2260⟩,⟨(R u60 Z3054 60),(R (R Z6779 u16 16) u80 80),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u24 Z990 24),Z4448,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1799,(R (R Z5393 u84 84) u103 103),Z1799,Z1799⟩,⟨(R u113 Z2513 113),Z5807,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3395,Z7001,Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z165,Z3715,(R (R Z7408 u16 16) u80 80),Z165⟩,⟨(R u24 (R u8 Z1220 8) 24),(R Z4643 u103 103),(R u24 (R u8 Z1220 8) 24),(R u24 (R u8 Z1220 8) 24)⟩,⟨Z1976,Z5515,Z1976,Z1976⟩,⟨Z2751,Z6228,Z2751,Z2751⟩⟩,⟨⟨Z475,Z4064,Z7513,Z475⟩,⟨Z1409,Z4982,Z1409,Z1409⟩,⟨Z2172,Z5612,Z2172,Z2172⟩,⟨(R Z2888 u88 88),(R Z6576 u108 108),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4335,Z7804,(R (R Z617 u80 80) u108 108)⟩,⟨(R u93 Z1590 93),(R (R Z5332 u84 84) u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2323 109),Z5718,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6805 u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u24 Z1006 24),Z4496,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1825,(R Z5423 u103 103),Z1825,Z1825⟩,⟨(R u49 Z2530 49),Z5853,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3488,(R (R Z7078 u16 16) u80 80),Z3488,Z3488⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37791 ok37791)
