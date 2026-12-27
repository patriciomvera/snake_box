import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1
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
private def s24740 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 3383707) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3691421747) (lf 9371864818334892130348) (lf 3691421747) (lf 3691421747)) (node (lf 6510223433) (lf 9002650693891923230728) (lf 6510223433) (lf 6510223433)) (lf 140203907735727)) (node (node (lf 5167489029) (lf 954862082686738484) (lf 5167489029) (lf 5167489029)) (node (lf 8120705081) (lf 109963242962996) (lf 8120705081) (lf 8120705081)) (node (lf 8120868937) (lf 6124985643284297842702) (lf 8120868937) (lf 8120868937)) (lf 2023543)) (node (node (lf 117657878806662) (lf 963882476215304259) (lf 117657878806662) (lf 117657878806662)) (node (lf 516143) (lf 116561655005256) (lf 516143) (lf 516143)) (node (lf 843877) (lf 114359276273686) (lf 843877) (lf 843877)) (lf 2089087)) (node (node (lf 15637733513) (lf 1144050653250650179) (lf 15637733513) (lf 15637733513)) (node (lf 57729259986953) (lf 9150666042126304673878) (lf 57729259986953) (lf 57729259986953)) (node (lf 13282196226605860044872) (lf 134154378182736) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 3547567))) (node (node (node (lf 872488965) (lf 1116978477548462108) (lf 872488965) (lf 872488965)) (node (lf 99517816152213) (lf 9372080991117006307372) (lf 99517816152213) (lf 99517816152213)) (node (lf 14295916691) (lf 9002758780282980319240) (lf 14295916691) (lf 14295916691)) (lf 132507192107241)) (node (node (lf 918828892453707908) (lf 12214362166) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 516147) (lf 9371900851529957670964) (lf 516147) (lf 516147)) (node (lf 2056413) (lf 7305658328797149446158) (lf 2056413) (lf 2056413)) (lf 140204310421719)) (node (node (lf 1269899) (lf 14362001475) (lf 1269899) (lf 1269899)) (node (lf 12953575609) (lf 9372081006510169096264) (lf 12953575609) (lf 12953575609)) (node (lf 8929278100447367282850) (lf 8560172045895129923620) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3383707)) (node (node (lf 11745452171) (lf 7527172387765978988572) (lf 11745452171) (lf 11745452171)) (node (lf 128106595147913) (lf 9530466318) (lf 128106595147913) (lf 128106595147913)) (lf 16712016073) (lf 3408215))) (node (node (node (lf 2617319431) (lf 810743601377476654) (lf 2617319431) (lf 2617319431)) (node (lf 65424767508519) (lf 9298059828740921819182) (lf 65424767508519) (lf 65424767508519)) (node (lf 1098999269653364932) (lf 8560226073697495678984) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 9224480056519836713138)) (node (node (lf 149538950201352) (lf 12885450816) (lf 149538950201352) (lf 149538950201352)) (node (lf 1400987) (lf 136351656640566) (lf 1400987) (lf 1400987)) (node (lf 6241820749) (lf 9002947934765865107470) (lf 6241820749) (lf 6241820749)) (lf 8121147497)) (node (node (lf 1573020) (lf 17047249022) (lf 1573020) (lf 1573020)) (node (lf 97926681115941660810297348) (lf 117661971955796) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906676933) (lf 8707800052675719594040) (lf 15906676933) (lf 15906676933)) (lf 3490079)) (node (node (lf 11611185293) (lf 7895990184446622285868) (lf 11611185293) (lf 11611185293)) (node (lf 1053954476615417994) (lf 16845668388) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 68727060930637) (lf 3228003))) (node (node (node (lf 13356032135) (lf 1116988376039227438) (lf 13356032135) (lf 13356032135)) (node (lf 135801968320663) (lf 8855446057362144362542) (lf 135801968320663) (lf 135801968320663)) (node (lf 122609976533143) (lf 7305550241306580729868) (lf 122609976533143) (lf 122609976533143)) (lf 139104933028069)) (node (node (lf 117108525670533) (lf 13422362691) (lf 117108525670533) (lf 117108525670533)) (node (lf 12953559197) (lf 7822338327135587500096) (lf 12953559197) (lf 12953559197)) (node (lf 1826911) (lf 107762072190996) (lf 1826911) (lf 1826911)) (lf 2072827)) (node (node (lf 125906229436549) (lf 1135024762163740739) (lf 125906229436549) (lf 125906229436549)) (node (lf 118210990497927) (lf 138554572243056) (lf 118210990497927) (lf 118210990497927)) (node (lf 16577798375) (lf 129755526299716) (lf 16577798375) (lf 16577798375)) (lf 3408175)) (node (node (lf 16040583343) (lf 105564659515436) (lf 16040583343) (lf 16040583343)) (node (lf 130306155323589) (lf 15570526312) (lf 130306155323589) (lf 130306155323589)) (lf 130307497500845) (lf 3539313)))) (node (node (node (node (lf 1335429) (lf 810737553593761820) (lf 1335429) (lf 1335429)) (node (lf 12282388627) (lf 131952938975276) (lf 12282388627) (lf 12282388627)) (node (lf 123709085556937) (lf 8707529810309797806088) (lf 123709085556937) (lf 123709085556937)) (lf 9372026984762366017710)) (node (node (lf 42334217805837) (lf 1080962874132160564) (lf 42334217805837) (lf 42334217805837)) (node (lf 12953526455) (lf 9298059832039456702516) (lf 12953526455) (lf 12953526455)) (node (lf 794697) (lf 8559955861018387841038) (lf 794697) (lf 794697)) (lf 69827109511223)) (node (node (lf 1543675913) (lf 1117004868713644108) (lf 1543675913) (lf 1543675913)) (node (lf 17114341567) (lf 136352864600136) (lf 17114341567) (lf 17114341567)) (node (lf 1990885) (lf 130851950936086) (lf 1990885) (lf 1990885)) (lf 1148555360443678942)) (node (node (lf 15637717129) (lf 7379472334386467536924) (lf 15637717129) (lf 15637717129)) (node (lf 7047028805) (lf 9298240000213807661152) (lf 7047028805) (lf 7047028805)) (node (lf 136904835915977) (lf 130857453863016) (lf 136904835915977) (lf 136904835915977)) (lf 3342661))) (node (node (node (lf 2483200005) (lf 810742501865848876) (lf 2483200005) (lf 2483200005)) (node (lf 103915996881045) (lf 7896026214343152943150) (lf 103915996881045) (lf 103915996881045)) (node (lf 1744981) (lf 9002839845076273135624) (lf 1744981) (lf 1744981)) (lf 16175194321)) (node (node (lf 385039) (lf 963870381587324982) (lf 385039) (lf 385039)) (node (lf 11585104751533025017898) (lf 9298276004821570879540) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 1826971) (lf 8707691943194918322190) (lf 1826971) (lf 1826971)) (lf 140204310323383)) (node (node (lf 1279072875734867988) (lf 16107462768) (lf 1279072875734867988) (lf 1279072875734867988)) (node (lf 565315) (lf 136353133035596) (lf 565315) (lf 565315)) (node (lf 7047258181) (lf 114360215797796) (lf 7047258181) (lf 7047258181)) (lf 3490065)) (node (node (lf 1417261) (lf 7822338307344378200092) (lf 1417261) (lf 1417261)) (node (lf 128107132035209) (lf 1130493676355878932) (lf 128107132035209) (lf 128107132035209)) (lf 16040960235) (lf 3391835))) (node (node (node (lf 4764852231) (lf 900815593925050414) (lf 4764852231) (lf 4764852231)) (node (lf 93696104730989123407855638) (lf 117659421818926) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9003002017000365523092) (lf 114358336749576) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 68727597867093)) (node (node (lf 14161191059) (lf 963875879145463872) (lf 14161191059) (lf 14161191059)) (node (lf 4362575925) (lf 9150548930943806783542) (lf 4362575925) (lf 4362575925)) (node (lf 6241755165) (lf 129751902421006) (lf 6241755165) (lf 6241755165)) (lf 8121032761)) (node (node (lf 15033958556) (lf 1080980471888609364) (lf 15033958556) (lf 15033958556)) (node (lf 125908377215173) (lf 138552693194836) (lf 125908377215173) (lf 125908377215173)) (node (lf 1892455) (lf 130854232637496) (lf 1892455) (lf 1892455)) (lf 3260709)) (node (node (lf 15906218125) (lf 9371729710346070769708) (lf 15906218125) (lf 15906218125)) (node (lf 59928820162573) (lf 1130537659237564472) (lf 59928820162573) (lf 59928820162573)) (lf 68726792233005) (lf 3211625))) (node (node (node (lf 598025) (lf 1144009973803499566) (lf 598025) (lf 598025)) (node (lf 9076626847213796245654) (lf 9298239972726016966702) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 999917328870719638) (lf 9076464693983683182604) (lf 999917328870719638) (lf 999917328870719638)) (lf 136905641205941)) (node (node (lf 954862087519248530) (lf 963880277192015939) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 16980091061) (lf 131954281152576) (lf 16980091061) (lf 16980091061)) (node (lf 8523604055) (lf 129752305074196) (lf 8523604055) (lf 8523604055)) (lf 2072701)) (node (node (lf 10847144912192639614982) (lf 1117024659922944112) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8486466154191170060422) (lf 139654889193596) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040911015) (lf 8707800060372300988486) (lf 16040911015) (lf 16040911015)) (lf 3424565)) (node (node (lf 1433773) (lf 7527172396562072010796) (lf 1433773) (lf 1433773)) (node (lf 8707854109071898132676) (lf 15973179502) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 8855504637150434525356) (lf 3342711)))) (node (node (node (node (lf 1335431) (lf 900805692213452828) (lf 1335431) (lf 1335431)) (node (lf 29140480991253) (lf 8855401020266358947884) (lf 29140480991253) (lf 29140480991253)) (node (lf 123159329734856) (lf 7674521149379438624776) (lf 123159329734856) (lf 123159329734856)) (lf 1144045712696983726)) (node (node (lf 95118293049477) (lf 1135006070465912884) (lf 95118293049477) (lf 95118293049477)) (node (lf 136902151184565) (lf 7896125296833490157620) (lf 136902151184565) (lf 136902151184565)) (node (lf 778333) (lf 6789077437138304417806) (lf 778333) (lf 778333)) (lf 136905775538391)) (node (node (lf 188425) (lf 1135019269370642508) (lf 188425) (lf 188425)) (node (lf 1144019871287656622) (lf 8855392028460266979400) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 1990887) (lf 91270471270436) (lf 1990887) (lf 1990887)) (lf 9408965512754617893054)) (node (node (lf 15637880969) (lf 7379508363183486566428) (lf 15637880969) (lf 15637880969)) (node (lf 5436416009) (lf 9372081028500401651824) (lf 5436416009) (lf 5436416009)) (node (lf 132506789388489) (lf 134156257230956) (lf 132506789388489) (lf 132506789388489)) (lf 3342663))) (node (node (node (lf 10000343173) (lf 900827139401121836) (lf 10000343173) (lf 10000343173)) (node (lf 9002857885867424759972) (lf 105564793733166) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 7852433429) (lf 8560172030501967134728) (lf 7852433429) (lf 7852433429)) (lf 1990771)) (node (node (lf 11678113930) (lf 1116992774085738550) (lf 11678113930) (lf 11678113930)) (node (lf 1548443) (lf 109963377180726) (lf 1548443) (lf 1548443)) (node (lf 2056395) (lf 101164599672846) (lf 2056395) (lf 2056395)) (lf 9372063017957968363702)) (node (node (lf 12684861581) (lf 16644333688) (lf 12684861581) (lf 12684861581)) (node (lf 1614019) (lf 9150539935839179931724) (lf 1614019) (lf 1614019)) (node (lf 7852564549) (lf 101166210285606) (lf 7852564549) (lf 7852564549)) (lf 3440925)) (node (node (lf 11068532857727317475340) (lf 131951865233436) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1044945627757707400) (lf 1130537656821645332) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 16040943787) (lf 3318163))) (node (node (node (lf 9597689991) (lf 11677491246) (lf 9597689991) (lf 9597689991)) (node (lf 105015777091735) (lf 138550143057966) (lf 105015777091735) (lf 105015777091735)) (node (lf 5839052823) (lf 129751499767816) (lf 5839052823) (lf 5839052823)) (lf 68727329169461)) (node (node (lf 1220629) (lf 1135012670153392192) (lf 1220629) (lf 1220629)) (node (lf 4094074925) (lf 109964048269376) (lf 4094074925) (lf 4094074925)) (node (lf 16980386013) (lf 82473304375316) (lf 16980386013) (lf 16980386013)) (lf 136905641238713)) (node (node (lf 1368227) (lf 1135023667417153620) (lf 1368227) (lf 1368227)) (node (lf 8412634141899923931268) (lf 136353804124246) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047274535) (lf 8560181070686570725444) (lf 7047274535) (lf 7047274535)) (lf 3260711)) (node (node (lf 61026049777679) (lf 7822230229749414133804) (lf 61026049777679) (lf 61026049777679)) (node (lf 100344827885064449117683724) (lf 13154607172) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 139104127639725) (lf 3211631))) (node (node (node (lf 9597722763) (lf 900818886352986164) (lf 9597722763) (lf 9597722763)) (node (lf 35737953558581) (lf 100067638165556) (lf 35737953558581) (lf 35737953558581)) (node (lf 9076798001593970114710) (lf 101164465455116) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 139104664330421)) (node (node (lf 188435) (lf 1135017065582231619) (lf 188435) (lf 188435)) (node (lf 1564735) (lf 8855392024062220468288) (lf 1564735) (lf 1564735)) (node (lf 17114603743) (lf 91269531746326) (lf 17114603743) (lf 17114603743)) (lf 14020088513050138345532)) (node (node (lf 100617059360903) (lf 1135039060579942512) (lf 100617059360903) (lf 100617059360903)) (node (lf 4899528773) (lf 8855446078252865290324) (lf 4899528773) (lf 4899528773)) (node (lf 1908841) (lf 129755660517446) (lf 1908841) (lf 1908841)) (lf 3391803)) (node (node (lf 1974447) (lf 8265042159511796252716) (lf 1974447) (lf 1974447)) (node (lf 8707854107422429315212) (lf 6789032397843495747592) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1957999) (lf 3375485)))) (node (node (node (node (lf 1597579) (lf 954848888547205148) (lf 1597579) (lf 1597579)) (node (lf 64324987297813) (lf 8855446056262632734764) (lf 64324987297813) (lf 64324987297813)) (node (lf 1728595) (lf 7305649318299359805448) (lf 1728595) (lf 1728595)) (lf 62129856913489)) (node (node (lf 918820095354028164) (lf 900819991971561526) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 516157) (lf 131953475846196) (lf 516157) (lf 516157)) (node (lf 12765696389844770111562) (lf 8781325797102559870990) (lf 12765696389844770111562) (lf 12765696389844770111562)) (lf 140204444672183)) (node (node (lf 466953) (lf 14227767363) (lf 466953) (lf 466953)) (node (lf 1441187619047702584) (lf 9298122893429356281928) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1925315) (lf 9002839860469435924516) (lf 1925315) (lf 1925315)) (lf 3449251)) (node (node (lf 7181017131) (lf 7896017197248293535772) (lf 7181017131) (lf 7181017131)) (node (lf 128106595147973) (lf 10403020812) (lf 128106595147973) (lf 128106595147973)) (lf 15638241481) (lf 3457357))) (node (node (node (lf 13221601413) (lf 1080971124496269356) (lf 13221601413) (lf 13221601413)) (node (lf 9002857885867424645268) (lf 7822320302841473335342) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 134704470319253) (lf 7674737322161552801800) (lf 134704470319253) (lf 134704470319253)) (lf 16443662515)) (node (node (lf 5435940873) (lf 900825489529700416) (lf 5435940873) (lf 5435940873)) (node (lf 1564827) (lf 116560447045686) (lf 1564827) (lf 1564827)) (node (lf 6510321749) (lf 8560181040999756775438) (lf 6510321749) (lf 6510321749)) (lf 9372058511608756486326)) (node (node (lf 157236471513110) (lf 16912449603) (lf 157236471513110) (lf 157236471513110)) (node (lf 1613893) (lf 9372026965513663807564) (lf 1613893) (lf 1613893)) (node (lf 16443580645) (lf 8707908129171172032550) (lf 16443580645) (lf 16443580645)) (lf 3359007)) (node (node (lf 11611234445) (lf 9371909845535072895004) (lf 11611234445) (lf 11611234445)) (node (lf 12175328511995280900106) (lf 10403102742) (lf 12175328511995280900106) (lf 12175328511995280900106)) (lf 68727060930667) (lf 3490145))) (node (node (node (lf 11208351879) (lf 954870335063883822) (lf 11208351879) (lf 11208351879)) (node (lf 135801968418983) (lf 8265105211006091182126) (lf 135801968418983) (lf 135801968418983)) (node (lf 135804116164807) (lf 5460875833932270125068) (lf 135804116164807) (lf 135804116164807)) (lf 136905641320629)) (node (node (lf 46732801187861) (lf 918844280247222339) (lf 46732801187861) (lf 46732801187861)) (node (lf 8389107757) (lf 8855337980866691924032) (lf 8389107757) (lf 8389107757)) (node (lf 14832803997) (lf 9076536755975767752724) (lf 14832803997) (lf 14832803997)) (lf 136905708339384)) (node (node (lf 10773348923200854310916) (lf 1080981565829988419) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12027736550504451858498) (lf 136354475212896) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7986798663) (lf 8707800059272789360708) (lf 7986798663) (lf 7986798663)) (lf 3391789)) (node (node (lf 11745452175) (lf 9150404810258172526636) (lf 11745452175) (lf 11745452175)) (node (lf 114912724082885) (lf 13288824902) (lf 114912724082885) (lf 114912724082885)) (lf 139104396091597) (lf 3375473))) (node (node (node (lf 13624270987) (lf 12080021539) (lf 13624270987) (lf 13624270987)) (node (lf 8120639543) (lf 105565196386356) (lf 8120639543) (lf 8120639543)) (node (lf 712777) (lf 127552744914956) (lf 712777) (lf 712777)) (lf 9298276040563618382004)) (node (node (lf 5838921751) (lf 13690830915) (lf 5838921751) (lf 5838921751)) (node (lf 8523358271) (lf 7822338331533634011208) (lf 8523358271) (lf 8523358271)) (node (lf 1585320401457348688) (lf 8560117995003019984918) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 1139548161054703804)) (node (node (lf 1515687) (lf 1135043456478969976) (lf 1515687) (lf 1515687)) (node (lf 57729796874311) (lf 9372062998708729348180) (lf 57729796874311) (lf 57729796874311)) (node (lf 108807751488355205487820872) (lf 8707908152260916215888) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3440961)) (node (node (lf 16174817453) (lf 9371846803936382615596) (lf 16174817453) (lf 16174817453)) (node (lf 5436448841) (lf 5534662808028219293704) (lf 5436448841) (lf 5436448841)) (lf 13503521126143666995246) (lf 3473789))))) (node (node (node (node (node (lf 1106053) (lf 3408255) (lf 1106053) (lf 1106053)) (node (lf 12282405043) (lf 116559775957036) (lf 12282405043) (lf 12282405043)) (node (lf 7583965257) (lf 9076437670186895654920) (lf 7583965257) (lf 7583965257)) (lf 140203773485231)) (node (node (lf 3020136461) (lf 963869287243235380) (lf 3020136461) (lf 3020136461)) (node (lf 106115288719541) (lf 7822320306140008218676) (lf 106115288719541) (lf 106115288719541)) (node (lf 696393) (lf 6789068429939049660430) (lf 696393) (lf 696393)) (lf 69827109511283)) (node (node (lf 117659959222418) (lf 1080976071694614604) (lf 117659959222418) (lf 117659959222418)) (node (lf 8523341871) (lf 117661166649416) (lf 8523341871) (lf 8523341871)) (node (lf 106994141370981130044981282) (lf 8707908120375079010326) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 14093884496544902398014)) (node (node (lf 1515685) (lf 1144052854756982908) (lf 1515685) (lf 1515685)) (node (lf 5436416069) (lf 9298239994716249522262) (lf 5436416069) (lf 5436416069)) (node (lf 13282196226605860028488) (lf 135253889826896) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 3178821))) (node (node (node (lf 2483101701) (lf 1116999920441557020) (lf 2483101701) (lf 2483101701)) (node (lf 134702322573461) (lf 7379508373079091216430) (lf 134702322573461) (lf 134702322573461)) (node (lf 16309215443) (lf 91268592222216) (lf 16309215443) (lf 16309215443)) (lf 132507192107217)) (node (node (lf 1171471) (lf 954863187500105782) (lf 1171471) (lf 1171471)) (node (lf 516139) (lf 9150548929844295155764) (lf 516139) (lf 516139)) (node (lf 1827027) (lf 7305739393590442262542) (lf 1827027) (lf 1827027)) (lf 140204310421687)) (node (node (lf 1286173) (lf 14362894422) (lf 1286173) (lf 1286173)) (node (lf 1581247) (lf 116561923440716) (lf 1581247) (lf 1581247)) (node (lf 1876069) (lf 107763145932836) (lf 1876069) (lf 1876069)) (lf 3375377)) (node (node (lf 15772016811) (lf 109961632350236) (lf 15772016811) (lf 15772016811)) (node (lf 128107132035269) (lf 16845488142) (lf 128107132035269) (lf 128107132035269)) (lf 9150666052579048063176) (lf 3424599))) (node (node (node (lf 4764803079) (lf 819750800632234030) (lf 4764803079) (lf 4764803079)) (node (lf 30239992635415) (lf 9371846805035894243374) (lf 30239992635415) (lf 30239992635415)) (node (lf 990909030104334484) (lf 8707800026287440527368) (lf 990909030104334484) (lf 990909030104334484)) (lf 2007157)) (node (node (lf 149538950184968) (lf 13087801408) (lf 149538950184968) (lf 149538950184968)) (node (lf 2056363) (lf 138550679928886) (lf 2056363) (lf 2056363)) (node (lf 8389369941) (lf 9076734911060837531662) (lf 8389369941) (lf 8389369941)) (lf 66528440295481)) (node (node (lf 1835164) (lf 963886874261880899) (lf 1835164) (lf 1835164)) (node (lf 97926681115943859833552900) (lf 123159530176596) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443547845) (lf 114361557975096) (lf 16443547845) (lf 16443547845)) (lf 3522847)) (node (node (lf 15906218149) (lf 8264925065921484406828) (lf 15906218149) (lf 15906218149)) (node (lf 1679437) (lf 11141341222) (lf 1679437) (lf 1679437)) (lf 68727060930605) (lf 3260771))) (node (node (node (lf 1122313) (lf 1116999921649516590) (lf 1122313) (lf 1122313)) (node (lf 7010591510958326464662) (lf 9150593962542034059310) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804653068439) (lf 8559928838321111941132) (lf 135804653068439) (lf 135804653068439)) (lf 139104933028053)) (node (node (lf 117110136348821) (lf 13423370312) (lf 117110136348821) (lf 117110136348821)) (node (lf 16980123837) (lf 116561118134336) (lf 16980123837) (lf 16980123837)) (node (lf 6510338135) (lf 8707800032884510294036) (lf 6510338135) (lf 6510338135)) (lf 2089211)) (node (node (lf 8412526040113556504708) (lf 1144031964036055126) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1035945575462789314) (lf 139654083887216) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15638257863) (lf 134153572876356) (lf 15638257863) (lf 15638257863)) (lf 3457327)) (node (node (lf 16040452239) (lf 7822284272944942678060) (lf 16040452239) (lf 16040452239)) (node (lf 114912724033677) (lf 16846225512) (lf 114912724033677) (lf 114912724033677)) (lf 139104127393965) (lf 3277173)))) (node (node (node (node (lf 1597573) (lf 819744752848519196) (lf 1597573) (lf 1597573)) (node (lf 16308953267) (lf 136350985551916) (lf 16308953267) (lf 16308953267)) (node (lf 132505178579145) (lf 9076464691784659927048) (lf 132505178579145) (lf 132505178579145)) (lf 1080995317913796782)) (node (node (lf 95118293049483) (lf 1080971125033140276) (lf 95118293049483) (lf 95118293049483)) (node (lf 136902151184567) (lf 9371846808334429126708) (lf 136902151184567) (lf 136902151184567)) (node (lf 991329) (lf 8707529813608332689422) (lf 991329) (lf 991329)) (lf 69826975031351)) (node (node (lf 3825393685) (lf 1117004865827602499) (lf 3825393685) (lf 3825393685)) (node (lf 12819292335) (lf 138551887888456) (lf 12819292335) (lf 12819292335)) (node (lf 1876163) (lf 134150485868566) (lf 1876163) (lf 1876163)) (lf 1148555360443678910)) (node (node (lf 1515657) (lf 94568469331996) (lf 1515657) (lf 1515657)) (node (lf 4899512329) (lf 9372026976508780085344) (lf 4899512329) (lf 4899512329)) (node (lf 16712016103) (lf 134155988795496) (lf 16712016103) (lf 16712016103)) (lf 3162439))) (node (node (node (lf 4630683653) (lf 810742495423397932) (lf 4630683653) (lf 4630683653)) (node (lf 134702859460757) (lf 8264961095818015064110) (lf 134702859460757) (lf 134702859460757)) (node (lf 6241820741) (lf 101164197019656) (lf 6241820741) (lf 6241820741)) (lf 16175177961)) (node (node (lf 95667109314694) (lf 1008906383028650038) (lf 95667109314694) (lf 95667109314694)) (node (lf 1564861) (lf 9372062981116543303732) (lf 1564861) (lf 1564861)) (node (lf 1728715) (lf 8781478919489890746382) (lf 1728715) (lf 1728715)) (lf 140204310192311)) (node (node (lf 1279072875734867980) (lf 16107044931) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 581699) (lf 138552156323916) (lf 581699) (lf 581699)) (node (lf 7047258149) (lf 9076843009546522525732) (lf 7047258149) (lf 7047258149)) (lf 3424537)) (node (node (lf 59926403915789) (lf 7896125283639350624284) (lf 59926403915789) (lf 59926403915789)) (node (lf 1044949476249747652) (lf 1130494775867523092) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 15906726091) (lf 3473755))) (node (node (node (lf 2617434119) (lf 918829992434565166) (lf 2617434119) (lf 2617434119)) (node (lf 101717107957927) (lf 123156980039726) (lf 101717107957927) (lf 101717107957927)) (node (lf 1098999269653250196) (lf 8707908112678497615880) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 68727597867061)) (node (node (lf 12013723795) (lf 1080969474624847936) (lf 12013723795) (lf 12013723795)) (node (lf 4362575917) (lf 8855446061760190873654) (lf 4362575917) (lf 4362575917)) (node (lf 8389369885) (lf 130851414065166) (lf 8389369885) (lf 8389369885)) (lf 136905775554793)) (node (node (lf 303139) (lf 1117009266760155220) (lf 303139) (lf 303139)) (node (lf 125908377247941) (lf 139652204838996) (lf 125908377247941) (lf 125908377247941)) (node (lf 7449944167) (lf 134152767569976) (lf 7449944167) (lf 7449944167)) (lf 3309861)) (node (node (lf 8707709974640019669132) (lf 7084360466799689891884) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 59928551661581) (lf 12349300792) (lf 59928551661581) (lf 59928551661581)) (lf 139104396091627) (lf 3260777))) (node (node (node (lf 13490004103) (lf 819754099167117364) (lf 13490004103) (lf 13490004103)) (node (lf 9076653869361651826838) (lf 9372062977818008420398) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1108007568553951382) (lf 81373255860236) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 136905641074869)) (node (node (lf 954862087049461892) (lf 1080973869248479299) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12684992669) (lf 136352327729216) (lf 12684992669) (lf 12684992669)) (node (lf 778327) (lf 130851816718356) (lf 778327) (lf 778327)) (lf 14020088513050675347548)) (node (node (lf 12282355879) (lf 1117024657037197379) (lf 12282355879) (lf 12282355879)) (node (lf 1035945575395639430) (lf 8265105231896812109908) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16577781959) (lf 9002947965552190685254) (lf 16577781959) (lf 16577781959)) (lf 3359031)) (node (node (lf 12953444525) (lf 109962706092076) (lf 12953444525) (lf 12953444525)) (node (lf 8117504253868195217548) (lf 16846274670) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 9298240007368015970476) (lf 3449251)))) (node (node (node (node (lf 1597575) (lf 918820090991370268) (lf 1597575) (lf 1597575)) (node (lf 31339638464533) (lf 9150548925446248644652) (lf 31339638464533) (lf 31339638464533)) (node (lf 131955422757064) (lf 8707538817509052563464) (lf 131955422757064) (lf 131955422757064)) (lf 1974385)) (node (node (lf 112710479093893) (lf 1144013272338382900) (lf 112710479093893) (lf 112710479093893)) (node (lf 16711622837) (lf 116560312827956) (lf 16711622837) (lf 16711622837)) (node (lf 761931) (lf 7305586271203111387150) (lf 761931) (lf 761931)) (lf 136905775538359)) (node (node (lf 466967) (lf 1144026466477916236) (lf 466967) (lf 466967)) (node (lf 1581121) (lf 9371900862525073948744) (lf 1581121) (lf 1581121)) (node (lf 1892547) (lf 7231952429390097743908) (lf 1892547) (lf 1892547)) (lf 3187075)) (node (node (lf 1044936279761125512) (lf 7527082315773431414812) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 57729796874249) (lf 1130533257969762312) (lf 57729796874249) (lf 57729796874249)) (node (lf 16175145189) (lf 135255768875116) (lf 16175145189) (lf 16175145189)) (lf 3293515))) (node (node (node (lf 13221568645) (lf 918841537910636588) (lf 13221568645) (lf 13221568645)) (node (lf 9002857885867424759956) (lf 9371810776238875213870) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 64327135043605) (lf 8707745983091911983112) (lf 64327135043605) (lf 64327135043605)) (lf 7986913395)) (node (node (lf 11678113926) (lf 1135007172595253302) (lf 11678113926) (lf 11678113926)) (node (lf 2056381) (lf 7896107283534492270646) (lf 2056381) (lf 2056381)) (node (lf 1663131) (lf 8781532962685419290638) (lf 1663131) (lf 1663131)) (lf 9372063017957968232630)) (node (node (lf 8117414155484147122316) (lf 16643981379) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1630403) (lf 9298113888429124780108) (lf 1630403) (lf 1630403)) (node (lf 7852564517) (lf 107763280150566) (lf 7852564517) (lf 7852564517)) (lf 3473693)) (node (node (lf 11068532865973856059404) (lf 136349911810076) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1044949476249747592) (lf 9933119508) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 15772246187) (lf 3375457))) (node (node (node (lf 10134560903) (lf 13087653934) (lf 10134560903) (lf 10134560903)) (node (lf 135802505339063) (lf 139649654702126) (lf 135802505339063) (lf 135802505339063)) (node (lf 7986667543) (lf 130851011411976) (lf 7986667543) (lf 7986667543)) (lf 112434528969722038816768052)) (node (node (lf 3557007381) (lf 1135012667535679552) (lf 3557007381) (lf 3557007381)) (node (lf 4094074909) (lf 7822320312737077985344) (lf 4094074909) (lf 4094074909)) (node (lf 15101304989) (lf 6125057704176870785044) (lf 15101304989) (lf 15101304989)) (lf 136905708437736)) (node (node (lf 1400995) (lf 1144030864524427348) (lf 1400995) (lf 1400995)) (node (lf 8412670170696942895236) (lf 138552827412566) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7986864231) (lf 9002902928456405270596) (lf 7986864231) (lf 7986864231)) (lf 3309863)) (node (node (lf 11142112669538808283150) (lf 7084369473998944649260) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 100344827939109294114947084) (lf 13154345028) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 130307900154029) (lf 3244399))) (node (node (node (lf 11476770955) (lf 918833290969448500) (lf 11476770955) (lf 11476770955)) (node (lf 3825655861) (lf 7896026217641687826484) (lf 3825655861) (lf 3825655861)) (node (lf 712789) (lf 8707800028486463782924) (lf 712789) (lf 712789)) (lf 134705544077493)) (node (node (lf 450583) (lf 1144024267454660680) (lf 450583) (lf 450583)) (node (lf 4362592311) (lf 9371900858127027437632) (lf 4362592311) (lf 4362592311)) (node (lf 17114587351) (lf 7231952421693516349462) (lf 17114587351) (lf 17114587351)) (lf 114852565098911132447113276)) (node (node (lf 127005875364007) (lf 1144046257687216240) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729259987013) (lf 9371954912317672259668) (lf 57729259987013) (lf 57729259987013)) (node (lf 66528037642343) (lf 130855172161606) (lf 66528037642343) (lf 66528037642343)) (lf 3350935)) (node (node (lf 16174817455) (lf 8855337969871575646252) (lf 16174817455) (lf 16174817455)) (node (lf 8707854109071898083468) (lf 9076428662987640897544) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 69826572574827) (lf 3391869)))) (node (node (node (node (lf 1335443) (lf 954870333855924252) (lf 1335443) (lf 1335443)) (node (lf 93091568025198314593337364) (lf 9371954890327439704108) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5839167571) (lf 8707601867903835865096) (lf 5839167571) (lf 5839167571)) (lf 62129722695761)) (node (node (lf 918828891447050372) (lf 918834384642531382) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 499763) (lf 136351522422836) (lf 499763) (lf 499763)) (node (lf 1827037) (lf 82472901722126) (lf 1827037) (lf 1827037)) (lf 136905775440087)) (node (node (lf 1261038683465875464) (lf 14228676692) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 175926223028284) (lf 9298167929425630068808) (lf 175926223028284) (lf 175926223028284)) (node (lf 1925283) (lf 9076626836764408348708) (lf 1925283) (lf 1925283)) (lf 3482023)) (node (node (lf 11745468587) (lf 100066027552796) (lf 11745468587) (lf 11745468587)) (node (lf 110514274869385) (lf 16845471756) (lf 110514274869385) (lf 110514274869385)) (lf 136905372803273) (lf 3490125))) (node (node (node (lf 11074183301) (lf 1135001675037114412) (lf 11074183301) (lf 11074183301)) (node (lf 1499191) (lf 7896107279136445759534) (lf 1499191) (lf 1499191)) (node (lf 134705007206597) (lf 8560181037701221892104) (lf 134705007206597) (lf 134705007206597)) (lf 16577880275)) (node (node (lf 5435924489) (lf 900825483422752832) (lf 5435924489) (lf 5435924489)) (node (lf 2056383) (lf 117659958689846) (lf 2056383) (lf 2056383)) (node (lf 6510321741) (lf 8781541969884674048014) (lf 6510321741) (lf 6510321741)) (lf 2039929)) (node (node (lf 157236471513102) (lf 16913031292) (lf 157236471513102) (lf 157236471513102)) (node (lf 55531042086981) (lf 9298276018015710412876) (lf 55531042086981) (lf 55531042086981)) (node (lf 15638241477) (lf 134151559610406) (lf 15638241477) (lf 15638241477)) (lf 3408159)) (node (node (lf 15906218155) (lf 9298275991627431346204) (lf 15906218155) (lf 15906218155)) (node (lf 15772262603) (lf 16845553686) (lf 15772262603) (lf 15772262603)) (lf 68726792478797) (lf 3514795))) (node (node (node (lf 13355835527) (lf 963865988708352046) (lf 13355835527) (lf 13355835527)) (node (lf 135801968418967) (lf 8855401021365870575662) (lf 135801968418967) (lf 135801968418967)) (node (lf 118211661586583) (lf 6051171644292049518604) (lf 118211661586583) (lf 118211661586583)) (lf 139104664576213)) (node (node (lf 99516339626131) (lf 918844288233209928) (lf 99516339626131) (lf 99516339626131)) (node (lf 8389107741) (lf 9298059838636526469184) (lf 8389107741) (lf 8389107741)) (node (lf 16980353229) (lf 7231952420594004721684) (lf 16980353229) (lf 16980353229)) (lf 136905574121656)) (node (node (lf 10773348927598900822020) (lf 1117010363385823299) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12027736542807803314182) (lf 138553498501216) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7986798631) (lf 9002947964452679057476) (lf 7986798631) (lf 7986798631)) (lf 3440941)) (node (node (lf 11745419407) (lf 9297978762848117375020) (lf 11745419407) (lf 11745419407)) (node (lf 130306155323595) (lf 16845946950) (lf 130306155323595) (lf 130306155323595)) (lf 139104396091565) (lf 3408241))) (node (node (node (lf 13624500363) (lf 12080930868) (lf 13624500363) (lf 13624500363)) (node (lf 4362543157) (lf 7822284277342989189172) (lf 4362543157) (lf 4362543157)) (node (lf 991319) (lf 129751768203276) (lf 991319) (lf 991319)) (lf 9150688575524852891828)) (node (node (lf 118209782145171) (lf 13691805772) (lf 118209782145171) (lf 118209782145171)) (node (lf 4228309039) (lf 7896125307828606435400) (lf 4228309039) (lf 4228309039)) (node (lf 15101321425) (lf 101165136543766) (lf 15101321425) (lf 15101321425)) (lf 1139548161054572732)) (node (node (lf 1368201) (lf 1135043453861691459) (lf 1368201) (lf 1368201)) (node (lf 44535120453641) (lf 9372081013107238862932) (lf 44535120453641) (lf 44535120453641)) (node (lf 13282196226605860044900) (lf 127557308317776) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3473729)) (node (node (lf 1974465) (lf 112161729380396) (lf 1974465) (lf 1974465)) (node (lf 62128917192781) (lf 6051171642093026263048) (lf 62128917192781) (lf 62128917192781)) (lf 13503584176538450182190) (lf 3506557))))) (node (node (node (node (node (lf 1138821) (lf 3506559) (lf 1138821) (lf 1138821)) (node (lf 12148170899) (lf 117659287601196) (lf 12148170899) (lf 12148170899)) (node (lf 7584096337) (lf 78074452492296) (lf 7584096337) (lf 7584096337)) (lf 140203773452463)) (node (node (lf 5167620109) (lf 1008913530995081268) (lf 5167620109) (lf 5167620109)) (node (lf 12416639157) (lf 7896107282434980642868) (lf 12416639157) (lf 12416639157)) (node (lf 991317) (lf 7305577264003856629774) (lf 991317) (lf 991317)) (lf 69827109511271)) (node (node (lf 963870385950048390) (lf 1080976068271767619) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1040447) (lf 123158724870216) (lf 1040447) (lf 1040447)) (node (lf 1892581) (lf 127553416003606) (lf 1892581) (lf 1892581)) (lf 14093884496544365527102)) (node (node (lf 1351817) (lf 1144052852273938499) (lf 1351817) (lf 1351817)) (node (lf 57729796874309) (lf 9372026971011221946454) (lf 57729796874309) (lf 57729796874309)) (node (lf 136905372803303) (lf 9003074085033454960744) (lf 136905372803303) (lf 136905372803303)) (lf 3195205))) (node (node (node (lf 4630585349) (lf 1134992876326379548) (lf 4630585349) (lf 4630585349)) (node (lf 103916265447573) (lf 98967723868206) (lf 103916265447573) (lf 103916265447573)) (node (lf 14430134419) (lf 7305739390291907379208) (lf 14430134419) (lf 14430134419)) (lf 16175194349)) (node (node (lf 122891) (lf 954863182198366262) (lf 122891) (lf 122891)) (node (lf 1007679) (lf 9371909858729212428340) (lf 1007679) (lf 1007679)) (node (lf 1827019) (lf 7674674275065304383502) (lf 1827019) (lf 1827019)) (lf 135805995245751)) (node (node (lf 1279055281468375052) (lf 15033172035) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 1581245) (lf 117661435084876) (lf 1581245) (lf 1581245)) (node (lf 7315726437) (lf 8560181053094384680996) (lf 7315726437) (lf 7315726437)) (lf 3408145)) (node (node (lf 15771984011) (lf 7822320292945868685340) (lf 15771984011) (lf 15771984011)) (node (lf 114912455598217) (lf 698140415546802196) (lf 114912455598217) (lf 114912455598217)) (lf 7449976939) (lf 3277145))) (node (node (node (lf 1543626759) (lf 878301994572759086) (lf 1543626759) (lf 1543626759)) (node (lf 65424633159703) (lf 112161863598126) (lf 65424633159703) (lf 65424633159703)) (node (lf 1098999269653364884) (lf 9002947931467330224136) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 68727329415253)) (node (node (lf 10134659219) (lf 954868679756505152) (lf 10134659219) (lf 10134659219)) (node (lf 9224227824150015983770) (lf 139650191573046) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6241820701) (lf 114358739402766) (lf 6241820701) (lf 6241820701)) (lf 8121147449)) (node (node (lf 15033958556) (lf 1008922877850550356) (lf 15033958556) (lf 15033958556)) (node (lf 117111747322053) (lf 131955623329876) (lf 117111747322053) (lf 117111747322053)) (node (lf 16443547813) (lf 127555697705016) (lf 16443547813) (lf 16443547813)) (lf 3178789)) (node (node (lf 12684992653) (lf 9150368781461153497132) (lf 12684992653) (lf 12684992653)) (node (lf 59928820162635) (lf 16845684774) (lf 59928820162635) (lf 59928820162635)) (lf 62129722466349) (lf 3309923))) (node (node (node (lf 73733) (lf 1135002774548742190) (lf 73733) (lf 73733)) (node (lf 9076653869361651925158) (lf 9298167915131978907694) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804116066455) (lf 9002650696090946486284) (lf 135804116066455) (lf 135804116066455)) (lf 139104933028021)) (node (node (lf 810733704834072708) (lf 954873077803057219) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12685058221) (lf 117660629778496) (lf 12685058221) (lf 12685058221)) (node (lf 8523620447) (lf 114359142055956) (lf 8523620447) (lf 8523620447)) (lf 2056435)) (node (node (lf 1368103) (lf 1144031961552699459) (lf 1368103) (lf 1368103)) (node (lf 963880284776317062) (lf 138555109113976) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16577847527) (lf 135253084520516) (lf 16577847527) (lf 16577847527)) (lf 3506479)) (node (node (lf 131403384971431) (lf 9298023798844391161900) (lf 131403384971431) (lf 131403384971431)) (node (lf 130306155323533) (lf 15838961772) (lf 130306155323533) (lf 130306155323533)) (lf 9298240007368016167116) (lf 3252619)))) (node (node (node (node (lf 1138823) (lf 819740898585133084) (lf 1138823) (lf 1138823)) (node (lf 8929043885775664726162) (lf 138550008840236) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 132506252353741) (lf 81372987424776) (lf 132506252353741) (lf 132506252353741)) (lf 1144046262788374702)) (node (node (lf 112710479093899) (lf 1116991674574110772) (lf 112710479093899) (lf 112710479093899)) (node (lf 16711622839) (lf 112162266251316) (lf 16711622839) (lf 16711622839)) (node (lf 991305) (lf 8781316789903305113614) (lf 991305) (lf 991305)) (lf 113038991888536552793096246)) (node (node (lf 188437) (lf 1135019267223158860) (lf 188437) (lf 188437)) (node (lf 17114325175) (lf 139651399532616) (lf 17114325175) (lf 17114325175)) (node (lf 1876131) (lf 135249997512726) (lf 1876131) (lf 1876131)) (lf 1148555360443547838)) (node (node (lf 1908921) (lf 7895981168451274506268) (lf 1908921) (lf 1908921)) (node (lf 57729259970569) (lf 9372063005305799114848) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638257865) (lf 135255500439656) (lf 15638257865) (lf 15638257865)) (lf 3211591))) (node (node (node (lf 4630814725) (lf 819749701120606252) (lf 4630814725) (lf 4630814725)) (node (lf 134702322458773) (lf 9150404811357684154414) (lf 134702322458773) (lf 134702322458773)) (node (lf 7852433477) (lf 7305793433487435923464) (lf 7852433477) (lf 7852433477)) (lf 16175177937)) (node (node (lf 9597698182) (lf 1080963977066709046) (lf 9597698182) (lf 9597698182)) (node (lf 1548467) (lf 105565330604086) (lf 1548467) (lf 1548467)) (node (lf 2056403) (lf 9002839848374808018958) (lf 2056403) (lf 2056403)) (lf 135805189939383)) (node (node (lf 10537312397) (lf 16107724912) (lf 10537312397) (lf 10537312397)) (node (lf 614467) (lf 139651667968076) (lf 614467) (lf 614467)) (node (lf 7852630117) (lf 129753378816036) (lf 7852630117) (lf 7852630117)) (lf 3375389)) (node (node (lf 11068316684945203691532) (lf 116558702215196) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 936859236700815496) (lf 828747553519894548) (lf 936859236700815496) (lf 936859236700815496)) (lf 15906726059) (lf 3490139))) (node (node (node (lf 4764917767) (lf 11677319203) (lf 4764917767) (lf 4764917767)) (node (lf 101717107957911) (lf 131953073193006) (lf 101717107957911) (lf 101717107957911)) (node (lf 1761367) (lf 127552476479496) (lf 1761367) (lf 1761367)) (lf 66528305913909)) (node (node (lf 14161207443) (lf 1080969471201927232) (lf 14161207443) (lf 14161207443)) (node (lf 4362575901) (lf 9371954895824997842998) (lf 4362575901) (lf 4362575901)) (node (lf 15101305045) (lf 6789077440436839301140) (lf 15101305045) (lf 15101305045)) (lf 136905775554745)) (node (node (lf 319523) (lf 1117009263874179139) (lf 319523) (lf 319523)) (node (lf 8412670172896167502018) (lf 123159664394326) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7986815079) (lf 135252279214136) (lf 7986815079) (lf 7986815079)) (lf 3326245)) (node (node (lf 1433647) (lf 7379508371979579588652) (lf 1433647) (lf 1433647)) (node (lf 100344827939109294114947140) (lf 16845832248) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 132507057873101) (lf 3309929))) (node (node (node (lf 13490004101) (lf 864790095440904244) (lf 13490004101) (lf 13490004101)) (node (lf 9076653868811560468630) (lf 9372080992216517935150) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1108003719927611542) (lf 82472767504396) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 139104664461525)) (node (node (lf 954862087519248516) (lf 1080973874818842696) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 16980091053) (lf 138551351017536) (lf 16980091053) (lf 16980091053)) (node (lf 1040479) (lf 7305649325995941199894) (lf 1040479) (lf 1040479)) (lf 14020088513050675347516)) (node (node (lf 12282290311) (lf 1117024662070427760) (lf 12282290311) (lf 12282290311)) (node (lf 1646665) (lf 9150548947436481200212) (lf 1646665) (lf 1646665)) (node (lf 16577781927) (lf 114362497499206) (lf 16577781927) (lf 16577781927)) (lf 3424567)) (node (node (lf 16174669997) (lf 7822320301741961707564) (lf 16174669997) (lf 16174669997)) (node (lf 8707800064226900869260) (lf 16846323828) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 9298226494919463764140) (lf 3187075)))) (node (node (node (node (lf 1204363) (lf 10469531676) (lf 1204363) (lf 1204363)) (node (lf 64325255864357) (lf 9298122878036193493036) (lf 64325255864357) (lf 64325255864357)) (node (lf 131956429430988) (lf 9002686722688942260232) (lf 131956429430988) (lf 131956429430988)) (lf 62129856946281)) (node (node (lf 112711552966797) (lf 1144013269854871604) (lf 112711552966797) (lf 112711552966797)) (node (lf 16711688377) (lf 117659824472116) (lf 16711688377) (lf 16711688377)) (node (lf 778315) (lf 7674521152677973508110) (lf 778315) (lf 778315)) (lf 140204444672231)) (node (node (lf 172041) (lf 1144026463994478659) (lf 172041) (lf 172041)) (node (lf 1441187619047702584) (lf 8855401035659521736776) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1892515) (lf 7305739405685070168100) (lf 1892515) (lf 1892515)) (lf 3293443)) (node (node (lf 1400875) (lf 98966515908636) (lf 1400875) (lf 1400875)) (node (lf 7047028745) (lf 10402988040) (lf 7047028745) (lf 7047028745)) (node (lf 136904835899593) (lf 135256305746036) (lf 136904835899593) (lf 136904835899593)) (lf 3375437))) (node (node (node (lf 10000375941) (lf 11544059948) (lf 10000375941) (lf 10000375941)) (node (lf 9002839869819446395028) (lf 7527172397661583638574) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 134704470319301) (lf 9002893888271801679880) (lf 134704470319301) (lf 134704470319301)) (lf 16577896691)) (node (node (lf 1006739465) (lf 1135007169977540662) (lf 1006739465) (lf 1006739465)) (node (lf 1564851) (lf 112162400469046) (lf 1564851) (lf 1564851)) (node (lf 9224371956932425629850) (lf 107761669537806) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 9150697582724241866934)) (node (node (lf 157234323701774) (lf 16644595832) (lf 157234323701774) (lf 157234323701774)) (node (lf 1663171) (lf 9371900864724097204300) (lf 1663171) (lf 1663171)) (node (lf 6778560549) (lf 108862791794726) (lf 6778560549) (lf 6778560549)) (lf 3490077)) (node (node (lf 11068532865973856010252) (lf 138548935098396) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 1044949476249731208) (lf 16845537300) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 9224444023324234301610) (lf 3408225))) (node (node (node (lf 13355786375) (lf 954858789453594670) (lf 13355786375) (lf 13355786375)) (node (lf 135802102669479) (lf 8265096203806836424750) (lf 135802102669479) (lf 135802102669479)) (node (lf 65426780905495) (lf 134149546344456) (lf 65426780905495) (lf 65426780905495)) (lf 139104933028083)) (node (node (lf 5704491029) (lf 1144019869408149568) (lf 5704491029) (lf 5704491029)) (node (lf 8389107765) (lf 7896107289032050409536) (lf 8389107765) (lf 8389107765)) (node (lf 14832804045) (lf 6789140490831622602772) (lf 14832804045) (lf 14832804045)) (lf 136905708437688)) (node (node (lf 1466531) (lf 1144030862041055299) (lf 1466531) (lf 1466531)) (node (lf 8412670172895966150788) (lf 139652339056726) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7449927751) (lf 108864805060676) (lf 7449927751) (lf 7449927751)) (lf 3326247)) (node (node (lf 11142328850567594852366) (lf 100067101294636) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 100344827939107644646129676) (lf 16845930564) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 139104396091621) (lf 3285391))) (node (node (node (lf 13624254603) (lf 918833285130903604) (lf 13624254603) (lf 13624254603)) (node (lf 4362543159) (lf 9150404814656219037748) (lf 4362543159) (lf 4362543159)) (node (lf 794711) (lf 9076734909961325903884) (lf 794711) (lf 794711)) (lf 9298276040563618513108)) (node (node (lf 712727) (lf 1144024264971190339) (lf 712727) (lf 712727)) (node (lf 4362592303) (lf 9372081002112122585152) (lf 4362592303) (lf 4362592303)) (node (lf 139653010940118) (lf 7305739397988488773654) (lf 139653010940118) (lf 139653010940118)) (lf 139104664527037)) (node (node (lf 8486322024707295297670) (lf 1144046255204073539) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 40136939708425) (lf 9150666041026793046100) (lf 40136939708425) (lf 40136939708425)) (node (lf 66528037642341) (lf 134153707094086) (lf 66528037642341) (lf 66528037642341)) (lf 3375425)) (node (node (lf 1581229) (lf 9150485875051465343020) (lf 1581229) (lf 1581229)) (node (lf 1712209) (lf 76974940848136) (lf 1712209) (lf 1712209)) (lf 69826572574823) (lf 3416479)))) (node (node (node (node (lf 1597587) (lf 963856087936163868) (lf 1597587) (lf 1597587)) (node (lf 101716973740181) (lf 9372026947921477763116) (lf 101716973740181) (lf 101716973740181)) (node (lf 14430150867) (lf 90169080578056) (lf 14430150867) (lf 14430150867)) (lf 1657386792662171728)) (node (node (lf 918828892453707914) (lf 12214255651) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 499755) (lf 138550545711156) (lf 499755) (lf 499755)) (node (lf 1810643) (lf 90169483231246) (lf 1810643) (lf 1810643)) (lf 136905775440055)) (node (node (lf 1286299) (lf 14362001443) (lf 1286299) (lf 1286299)) (node (lf 175926223028280) (lf 9298239987019668127816) (lf 175926223028280) (lf 175926223028280)) (node (lf 1990851) (lf 101166076067876) (lf 1990851) (lf 1990851)) (lf 3514795)) (node (node (lf 11611234443) (lf 7896026204447548293148) (lf 11611234443) (lf 11611234443)) (node (lf 128107132035271) (lf 1130533258372415502) (lf 128107132035271) (lf 128107132035271)) (lf 16712081641) (lf 3539277))) (node (node (node (lf 13221666949) (lf 1144008871808360492) (lf 13221666949) (lf 13221666949)) (node (lf 31339772796967) (lf 8265042160611307880494) (lf 31339772796967) (lf 31339772796967)) (node (lf 121510330671253) (lf 9002902895471056437256) (lf 121510330671253) (lf 121510330671253)) (lf 16577880243)) (node (node (lf 149534520999944) (lf 918839882200670272) (lf 149534520999944) (lf 149534520999944)) (node (lf 1466539) (lf 123157516910646) (lf 1466539) (lf 1466539)) (node (lf 8389402717) (lf 108861181181966) (lf 8389402717) (lf 8389402717)) (lf 66528440393833)) (node (node (lf 1288081174635397134) (lf 17046986878) (lf 1288081174635397134) (lf 1288081174635397134)) (node (lf 46734412128261) (lf 9372062994310682837068) (lf 46734412128261) (lf 46734412128261)) (node (lf 15638241445) (lf 107764488110136) (lf 15638241445) (lf 15638241445)) (lf 3440927)) (node (node (lf 130303739125901) (lf 7379481350381815316524) (lf 130303739125901) (lf 130303739125901)) (node (lf 13758980235) (lf 1130504672546062372) (lf 13758980235) (lf 13758980235)) (lf 68726792478765) (lf 3162467))) (node (node (node (lf 11208417415) (lf 963877534318641198) (lf 11208417415) (lf 11208417415)) (node (lf 135802505322663) (lf 9298122879135705120814) (lf 135802505322663) (lf 135802505322663)) (node (lf 135804116164759) (lf 6789041407241773760524) (lf 135804116164759) (lf 135804116164759)) (lf 139104664576181)) (node (node (lf 117108525670547) (lf 13422362659) (lf 117108525670547) (lf 117108525670547)) (node (lf 12953559221) (lf 9371846814931498893376) (lf 12953559221) (lf 12953559221)) (node (lf 14832738461) (lf 8560117993903508357140) (lf 14832738461) (lf 14832738461)) (lf 1024123)) (node (node (lf 12148121765) (lf 1117010368419266646) (lf 12148121765) (lf 12148121765)) (node (lf 98531217821732469624815622) (lf 139653010145376) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 6912794663) (lf 114362363281476) (lf 6912794663) (lf 6912794663)) (lf 3457325)) (node (node (lf 16040452263) (lf 7379562415175108132908) (lf 16040452263) (lf 16040452263)) (node (lf 112713566560397) (lf 16846028880) (lf 112713566560397) (lf 112713566560397)) (lf 139104127590605) (lf 3457393))) (node (node (node (lf 7453250302387237781643) (lf 12080144436) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 66524816023605) (lf 9150449850652492824628) (lf 66524816023605) (lf 66524816023605)) (node (lf 8120967253) (lf 134149814779916) (lf 8120967253) (lf 8120967253)) (lf 9298262528114529304756)) (node (node (lf 118209782145159) (lf 954875276826345539) (lf 118209782145159) (lf 118209782145159)) (node (lf 516151) (lf 9298077857433082495048) (lf 516151) (lf 516151)) (node (lf 15101305041) (lf 107762206408726) (lf 15101305041) (lf 15101305041)) (lf 1139548160517701820)) (node (node (lf 1908903) (lf 1135043458626453624) (lf 1908903) (lf 1908903)) (node (lf 7047028807) (lf 8855446079352376918102) (lf 7047028807) (lf 7047028807)) (node (lf 13282160193960349040712) (lf 129756331606096) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3506497)) (node (node (lf 131954281660588) (lf 7822338316140471222316) (lf 131954281660588) (lf 131954281660588)) (node (lf 6510223437) (lf 6789041405042750504968) (lf 6510223437) (lf 6510223437)) (lf 140203907735787) (lf 3539325))))) (node (node (node (node (node (lf 1204357) (lf 3539327) (lf 1204357) (lf 1204357)) (node (lf 16308936883) (lf 123156845821996) (lf 16308936883) (lf 16308936883)) (node (lf 12396716473473078755400) (lf 5534689829625983565832) (lf 12396716473473078755400) (lf 12396716473473078755400)) (lf 1144046262788374758)) (node (node (lf 5167751181) (lf 1080962877555081268) (lf 5167751181) (lf 5167751181)) (node (lf 136901614297269) (lf 8265042163909842763828) (lf 136901614297269) (lf 136901614297269)) (node (lf 8120967241) (lf 7674512145478718750734) (lf 8120967241) (lf 8120967241)) (lf 69827109511255)) (node (node (lf 117659959222406) (lf 1080976073842098252) (lf 117659959222406) (lf 117659959222406)) (node (lf 12953575607) (lf 131954818023496) (lf 12953575607) (lf 12953575607)) (node (lf 1925349) (lf 129752439291926) (lf 1925349) (lf 1925349)) (lf 115457101795695841518534718)) (node (node (lf 1908901) (lf 1144052856904466556) (lf 1908901) (lf 1908901)) (node (lf 44535120437257) (lf 9150666047623862812768) (lf 44535120437257) (lf 44535120437257)) (node (lf 132506789404873) (lf 129757942218856) (lf 132506789404873) (lf 132506789404873)) (lf 3293509))) (node (node (node (lf 4630618117) (lf 1144000075715338268) (lf 4630618117) (lf 4630618117)) (node (lf 134702591025301) (lf 100067235512366) (lf 134702591025301) (lf 134702591025301)) (node (lf 8929188018558074372242) (lf 7674674271766769500168) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 132507192074449)) (node (node (lf 122887) (lf 963870386754863158) (lf 122887) (lf 122887)) (node (lf 417835) (lf 9150666023434607001652) (lf 417835) (lf 417835)) (node (lf 2056415) (lf 8560117990604973473806) (lf 2056415) (lf 2056415)) (lf 140204310323415)) (node (node (lf 1279072873654419468) (lf 15033983072) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 1581241) (lf 131955086458956) (lf 1581241) (lf 1581241)) (node (lf 7852597349) (lf 108862657576996) (lf 7852597349) (lf 7852597349)) (lf 3457297)) (node (node (lf 8633859947400709554314) (lf 112160655638556) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128106595131529) (lf 1130485979774369812) (lf 128106595131529) (lf 128106595131529)) (lf 7449960523) (lf 3359067))) (node (node (node (lf 2617368583) (lf 864786796906020910) (lf 2617368583) (lf 2617368583)) (node (lf 93694038668630720082395158) (lf 116559910174766) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1098995421161226388) (lf 9076734907762302648328) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 64329148440629)) (node (node (lf 12013707411) (lf 963875884313002048) (lf 12013707411) (lf 12013707411)) (node (lf 1548349) (lf 8855401025763917086774) (lf 1548349) (lf 1548349)) (node (lf 8389369933) (lf 127552879132686) (lf 8389369933) (lf 8389369933)) (lf 8121131113)) (node (node (lf 1835200) (lf 1080980466318344259) (lf 1835200) (lf 1835200)) (node (lf 125907840344261) (lf 136353669906516) (lf 125907840344261) (lf 125907840344261)) (node (lf 15369543845) (lf 129754720993336) (lf 15369543845) (lf 15369543845)) (lf 3195173)) (node (node (lf 15906349229) (lf 9297942734051098345516) (lf 15906349229) (lf 15906349229)) (node (lf 44535388872717) (lf 1130533261190987832) (lf 44535388872717) (lf 44535388872717)) (lf 68726792429645) (lf 3178857))) (node (node (node (lf 4899020805) (lf 1135014320159031342) (lf 4899020805) (lf 4899020805)) (node (lf 9076653869361651925142) (lf 9371954891426951331886) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1108007568553951430) (lf 78074720927756) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 136905641205973)) (node (node (lf 954848892909928580) (lf 954873085252239432) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12685058205) (lf 123158187999296) (lf 12685058205) (lf 12685058205)) (node (lf 794719) (lf 8707908119275567382548) (lf 794719) (lf 794719)) (lf 2056427)) (node (node (lf 10847144907794593103878) (lf 1117015865977405536) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1035937878814244998) (lf 139654620758136) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16040911047) (lf 8560226107782356140102) (lf 16040911047) (lf 16040911047)) (lf 3391797)) (node (node (lf 8781505959233624260750) (lf 9371810775139363586092) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130305886822541) (lf 16846258284) (lf 130305886822541) (lf 130305886822541)) (lf 9298240007368016167084) (lf 3277175)))) (node (node (node (node (lf 1204359) (lf 864780749122306076) (lf 1204359) (lf 1204359)) (node (lf 1482805) (lf 139649520484396) (lf 1482805) (lf 1482805)) (node (lf 132506252353737) (lf 6789077433839769534472) (lf 132506252353737) (lf 132506252353737)) (lf 1144046262788341934)) (node (node (lf 112711552835723) (lf 1135006073083625524) (lf 112711552835723) (lf 112711552835723)) (node (lf 12953526453) (lf 7822338320538517733428) (lf 12953526453) (lf 12953526453)) (node (lf 12691900407449786155080) (lf 6124994650483552600078) (lf 12691900407449786155080) (lf 12691900407449786155080)) (lf 140204444672243)) (node (node (lf 3825393673) (lf 1135019264605519939) (lf 3825393673) (lf 3825393673)) (node (lf 17114325167) (lf 7896161336625625464904) (lf 17114325167) (lf 17114325167)) (node (lf 1925351) (lf 6789149506826970382372) (lf 1925351) (lf 1925351)) (lf 1148555359906676926)) (node (node (lf 1908873) (lf 95667980976156) (lf 1908873) (lf 1908873)) (node (lf 7047094345) (lf 9372081019704308629600) (lf 7047094345) (lf 7047094345)) (node (lf 136905372803301) (lf 130857722298476) (lf 136905372803301) (lf 136905372803301)) (lf 3293511))) (node (node (node (lf 9463472261) (lf 864785697394393132) (lf 9463472261) (lf 9463472261)) (node (lf 6936804533563976614036) (lf 7379562416274619760686) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 5704818709) (lf 7674728314962298044424) (lf 5704818709) (lf 5704818709)) (lf 1085498367919587536)) (node (node (lf 95667109314694) (lf 1080971125167358006) (lf 95667109314694) (lf 95667109314694)) (node (lf 1548459) (lf 9150449851752004452406) (lf 1548459) (lf 1548459)) (node (lf 1728667) (lf 9076626824669780443150) (lf 1728667) (lf 1728667)) (lf 9372063017957968363734)) (node (node (lf 12684861589) (lf 16643981347) (lf 12684861589) (lf 12684861589)) (node (lf 680003) (lf 7896161338824648720460) (lf 680003) (lf 680003)) (node (lf 7315693605) (lf 134151425392676) (lf 7315693605) (lf 7315693605)) (lf 3391773)) (node (node (lf 11068532865973856059428) (lf 117658213859356) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 8560226109437932765320) (lf 1130504671472320532) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 16040943819) (lf 3539291))) (node (node (node (lf 4765048839) (lf 11678277678) (lf 4765048839) (lf 4765048839)) (node (lf 135802102669491) (lf 136351119769646) (lf 135802102669491) (lf 135802102669491)) (node (lf 7986667591) (lf 9003074032256896827400) (lf 7986667591) (lf 7986667591)) (lf 68727329300533)) (node (node (lf 7748434236364146507923) (lf 1116998268757762112) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8389140541) (lf 9372062982216054931510) (lf 8389140541) (lf 8389140541)) (node (lf 15101305037) (lf 9002686729286012026900) (lf 15101305037) (lf 15101305037)) (lf 136905775456441)) (node (node (lf 1351843) (lf 1135023665269669972) (lf 1351843) (lf 1351843)) (node (lf 7822338331541218279556) (lf 131955757547606) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7047274567) (lf 7674737355146901635140) (lf 7047274567) (lf 7047274567)) (lf 3162407)) (node (node (lf 25841409253391) (lf 98967589650476) (lf 25841409253391) (lf 25841409253391)) (node (lf 100344237589254090412032012) (lf 1130533261996294212) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 139104127639757) (lf 3342697))) (node (node (node (lf 109960357789828) (lf 864790088998453300) (lf 109960357789828) (lf 109960357789828)) (node (lf 1515577) (lf 7084369478396991160372) (lf 1515577) (lf 1515577)) (node (lf 1108007568553853078) (lf 7674674273965792755724) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 139104664461493)) (node (node (lf 1237015) (lf 1117002666804314179) (lf 1237015) (lf 1237015)) (node (lf 16980091037) (lf 139650862661696) (lf 16980091037) (lf 16980091037)) (node (lf 15101321431) (lf 90170020102166) (lf 15101321431) (lf 15101321431)) (lf 14020088513050675216444)) (node (node (lf 15503646887) (lf 1135039058432458864) (lf 15503646887) (lf 15503646887)) (node (lf 44535120453701) (lf 9371909876321398472788) (lf 44535120453701) (lf 44535120453701)) (node (lf 15503777959) (lf 127556637229126) (lf 15503777959) (lf 15503777959)) (lf 3359035)) (node (node (lf 1581231) (lf 7896107278036934131756) (lf 1581231) (lf 1581231)) (node (lf 8707854109071898132620) (lf 16846340214) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 9298240007367613317292) (lf 3219847)))) (node (node (node (node (lf 1335435) (lf 13087506460) (lf 1335435) (lf 1335435)) (node (lf 64325255864341) (lf 9371909854331165917228) (lf 64325255864341) (lf 64325255864341)) (node (lf 131956429430984) (lf 82472499068936) (lf 131956429430984) (lf 131956429430984)) (lf 62129856946257)) (node (node (lf 774704907278172292) (lf 864791194952532022) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1116998273120780468) (lf 123157382692916) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1007711) (lf 8559964868217642598414) (lf 1007711) (lf 1007711)) (lf 140204444672215)) (node (node (lf 466965) (lf 14228414548) (lf 466965) (lf 466965)) (node (lf 1441187619047702584) (lf 9150548940839411433544) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1990891) (lf 8560118002699601379364) (lf 1990891) (lf 1990891)) (lf 3350935)) (node (node (lf 3154485291) (lf 7822230220953321111580) (lf 3154485291) (lf 3154485291)) (node (lf 114912455614661) (lf 16845438984) (lf 114912455614661) (lf 114912455614661)) (lf 16712016101) (lf 3391821))) (node (node (node (lf 11074117765) (lf 11543273516) (lf 11074117765) (lf 11074117765)) (node (lf 9002857884217955877012) (lf 109962840309806) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 117112149942421) (lf 107761266884616) (lf 117112149942421) (lf 117112149942421)) (lf 16443662547)) (node (node (lf 5435940877) (lf 1144014371850010678) (lf 5435940877) (lf 5435940877)) (node (lf 1564843) (lf 7896125297933001785398) (lf 1564843) (lf 1564843)) (node (lf 1810525) (lf 7674737325460087685134) (lf 1810525) (lf 1810525)) (lf 9372063017957162926262)) (node (node (lf 157236471185422) (lf 16912769148) (lf 157236471185422) (lf 157236471185422)) (node (lf 1728707) (lf 8855446073854818779212) (lf 1728707) (lf 1728707)) (node (lf 15906709733) (lf 114360350015526) (lf 15906709733) (lf 15906709733)) (lf 3522845)) (node (node (lf 11611234469) (lf 139648446742556) (lf 11611234469) (lf 11611234469)) (node (lf 1663051) (lf 828747553654112278) (lf 1663051) (lf 1663051)) (lf 1941613) (lf 3473761))) (node (node (node (lf 10134610055) (lf 954858784151855150) (lf 10134610055) (lf 10134610055)) (node (lf 135802102669463) (lf 8855392014166615818286) (lf 135802102669463) (lf 135802102669463)) (node (lf 103367511432038389123694614) (lf 135249057988616) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 136905641320661)) (node (node (lf 5704687637) (lf 1144019866924638272) (lf 5704687637) (lf 5704687637)) (node (lf 4094009373) (lf 8265042170506912530496) (lf 4094009373) (lf 4094009373)) (node (lf 16980353237) (lf 8560027921910960783380) (lf 16980353237) (lf 16980353237)) (lf 1121531563521933496)) (node (node (lf 1351717) (lf 1080981569252753494) (lf 1351717) (lf 1351717)) (node (lf 1630279) (lf 131956428636256) (lf 1630279) (lf 1630279)) (node (lf 7449927719) (lf 8560226106682844512324) (lf 7449927719) (lf 7449927719)) (lf 3375405)) (node (node (lf 11745452199) (lf 7896026213243641315372) (lf 11745452199) (lf 11745452199)) (node (lf 100344827939109294114897932) (lf 1130533262130511942) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 132507057823949) (lf 3309935))) (node (node (node (lf 11476787339) (lf 918841538447507508) (lf 11476787339) (lf 11476787339)) (node (lf 66524816023607) (lf 7379562419573154644020) (lf 66524816023607) (lf 66524816023607)) (node (lf 8120885321) (lf 114358605185036) (lf 8120885321) (lf 8120885321)) (lf 9298276040563618513076)) (node (node (lf 5838921751) (lf 13691543628) (lf 5838921751) (lf 5838921751)) (node (lf 532543) (lf 112163608428616) (lf 532543) (lf 532543)) (node (lf 1843297) (lf 7674674279463350894614) (lf 1843297) (lf 1843297)) (lf 1139548161054703836)) (node (node (lf 1368229) (lf 1144046259834699888) (lf 1368229) (lf 1368229)) (node (lf 5436416071) (lf 9298276022413756923988) (lf 5436416071) (lf 5436416071)) (node (lf 66528037642313) (lf 135253218738246) (lf 66528037642313) (lf 66528037642313)) (lf 3408193)) (node (node (lf 1974445) (lf 9298059827641410191404) (lf 1974445) (lf 1974445)) (node (lf 62127843418185) (lf 5460875831733246869512) (lf 62127843418185) (lf 62127843418185)) (lf 69826572574767) (lf 3441021)))) (node (node (node (node (lf 7158066364012550996100) (lf 1080949679992627228) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 134702591025331) (lf 9372062976718496792620) (lf 134702591025331) (lf 134702591025331)) (node (lf 16309199059) (lf 8707610875103090622472) (lf 16309199059) (lf 16309199059)) (lf 1657386792527921232)) (node (node (lf 7527046286980775231620) (lf 12215148598) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1007677) (lf 139650057355316) (lf 1007677) (lf 1007677)) (node (lf 1810635) (lf 6789149494732342476814) (lf 1810635) (lf 1810635)) (lf 136905775308983)) (node (node (lf 1269907) (lf 14362632278) (lf 1269907) (lf 1269907)) (node (lf 175926223011896) (lf 9372026963314640552008) (lf 175926223011896) (lf 175926223011896)) (node (lf 1990819) (lf 7305793448880598712356) (lf 1990819) (lf 1990819)) (lf 3547567)) (node (node (lf 15772000427) (lf 105563585773596) (lf 15772000427) (lf 15772000427)) (node (lf 114912455614601) (lf 10403037198) (lf 114912455614601) (lf 114912455614601)) (lf 16175145161) (lf 3178833))) (node (node (node (lf 13221798021) (lf 1144021519279570988) (lf 13221798021) (lf 13221798021)) (node (lf 31339772698647) (lf 8855337970971087274030) (lf 31339772698647) (lf 31339772698647)) (node (lf 134704470204565) (lf 108860778528776) (lf 134704470204565) (lf 134704470204565)) (lf 16309182643)) (node (node (lf 149538950201356) (lf 12886237248) (lf 149538950201356) (lf 149538950201356)) (node (lf 2056371) (lf 131953610063926) (lf 2056371) (lf 2056371)) (node (lf 6510321693) (lf 8781587005880947834894) (lf 6510321693) (lf 6510321693)) (lf 8121147509)) (node (node (lf 15101075613) (lf 17046683715) (lf 15101075613) (lf 15101075613)) (node (lf 97926681079912863791333380) (lf 9372081008709192351820) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443613413) (lf 108863999754296) (lf 16443613413) (lf 16443613413)) (lf 3473695)) (node (node (lf 12684992677) (lf 95669054717996) (lf 12684992677) (lf 12684992677)) (node (lf 15772246155) (lf 1130537657895387172) (lf 15772246155) (lf 15772246155)) (lf 62129722662989) (lf 3195235))) (node (node (node (lf 13355901063) (lf 1080971124630487086) (lf 13355901063) (lf 13355901063)) (node (lf 135802505322647) (lf 9371909855430677545006) (lf 135802505322647) (lf 135802505322647)) (node (lf 135804653068487) (lf 7231763265011608305676) (lf 135804653068487) (lf 135804653068487)) (lf 134706483601589)) (node (node (lf 99516339626117) (lf 13423108168) (lf 99516339626117) (lf 99516339626117)) (node (lf 12953559213) (lf 112163071557696) (lf 12953559213) (lf 12953559213)) (node (lf 16980353181) (lf 101165002326036) (lf 16980353181) (lf 16980353181)) (lf 1040507)) (node (node (lf 125906229502117) (lf 1135024764781297750) (lf 125906229502117) (lf 125906229502117)) (node (lf 127008023060679) (lf 136355548954736) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040927463) (lf 127556503011396) (lf 16040927463) (lf 16040927463)) (lf 3359023)) (node (node (lf 12819226767) (lf 7527136367765052981292) (lf 12819226767) (lf 12819226767)) (node (lf 130305886871693) (lf 1130533264412213352) (lf 130305886871693) (lf 130305886871693)) (lf 139104127590573) (lf 3482023))) (node (node (node (lf 1155085) (lf 954862087988478004) (lf 1155085) (lf 1155085)) (node (lf 8120639541) (lf 7527172400960118521908) (lf 8120639541) (lf 8120639541)) (node (lf 794709) (lf 5534689832924518449166) (lf 794709) (lf 794709)) (lf 9298276040562678857908)) (node (node (lf 100065692762246) (lf 954875284275494988) (lf 100065692762246) (lf 100065692762246)) (node (lf 8523341879) (lf 9371864833728054919240) (lf 8523341879) (lf 8523341879)) (node (lf 123709958095056) (lf 108861718052886) (lf 123709958095056) (lf 123709958095056)) (lf 9335178535360133824700)) (node (node (lf 12416508041) (lf 1144050655733727352) (lf 12416508041) (lf 12416508041)) (node (lf 4899528713) (lf 9150593984532266614870) (lf 4899528713) (lf 4899528713)) (node (lf 13282196222757368004680) (lf 130855843250256) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3522881)) (node (node (lf 1466419) (lf 7896125292435443646508) (lf 1466419) (lf 1466419)) (node (lf 7583965261) (lf 7674485120582419595272) (lf 7583965261) (lf 7583965261)) (lf 140203907735783) (lf 3359103))))))
set_option maxRecDepth 524288 in
private def p24740 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb9411b4eeb8c6a1aba774c55506b53b9e28b860a9dcb00c403743678666158c1d083668fd31a343f4875488971a7c1344447888e12742254ee38d3e11b21a9c33106a53b86283860a9dbf00bc0374edd847e05a276cc33100723b62112c25702050876112821d058909060a682409db704b40a04ebb9d761e3a76cc3e706a1076622c84b4837707640dd8077034d3b5e347852084bb010c2ac425984b2097416247e98ee61fa272ec7ef0f7e140a37ac5e50bd21bd472e41b9806a04b403981b9012d3b5609680e68483156c1204ed38b5217a2768c329004a0d02767c5a90c151886310855f0c153b36226823b02093b2e3108e149d931cbc39d4ec783460b12762c0251d553b0e0a6855b048a05a2760c14d0aba05a22acc32b0ab2113c1ae47cf8f9e1d520e2c1c503720b1275fc7850f193af635986b50aca0f5a75dc7b10ea53ae625283e89d6f07241f3809a9d6b159435c8eb38a2e1842758cead0afd3abe2bf835b1d5b1fb43e34eab865214c4216834088df1ac4301852088db11b4251846e9c2701847094ea9883a11aa753c6350a861482752c42f06811ef619887bc9cf700d40968e7a9d47091474e47cf8ee61f3c2bd426b864e0502134c269056a09aa72dc14b1cb53a760a68e9c9d43001c00180fe9d3f000c0804e9d8aa2012c0b4436386660d8a74dc05b06cd08e634b8699020508d611c82ad046938d66cf8138820f0e8c29d85a28207041c00781028cff1a6471a4679818a03922f7c67f0a1219e22f5c5ef0a0e17aa74cc409099e0fca74bc6dd098e021c72685c903661fe43aec7df0eb93a562a7857e9d27065c0ea4e91886e12d2747c253049e0b12639c08718e53a3618582629d1703140804e898a820f9c2f74e8784460392742c0c501d53a0e07182328d6f01c405546b38d66144435b4e8182a205d62b681749cff0cc426684cf06a91db63f5876c9cfb1ac4357826108d139ee03880989cf3048408e8098883f107c3204e7780e202b2120c24102d139d600885209ce715741adc32b06b539c6195804f06b91d263a487e38faa1f8a737c203058939b60a885690a4139ae30787c697931fb43cf4bb19792084c5d84e6985ea0c5a733c2cf0dd90cfe194833e8fdb1fb43c5415982960562376c6dd0dd93996029806e9cc71b7416a86ec9cc3157c2d146378dca18da72fc3290a520e1419f4e5d83760b1231bc6370969396e109852b0052056a72cc529071215fa72bc6710df5028606280e6813b027400280a09cab13541a283ea9ca71b8c27986ab0e19394617e80f3027138ae17a8e2a9c9f19b432d85209c9b0b642e486f08dfb13e418d87b90f761df2249c6e3061213c4386856505c6134437e85a901d90f5e2788e4a87a30f4424983d69b5f131c2e08dae9c971b8c184870e9c9310c40944e4789b61bf2076c6e10df61bf431a853f0a4103a6074800701d9391601e834e9c87005400780ac9c8316bc1e0436b80be0daa71fc6e30d1e1c3425186409c7b13e43828d9d0f651cae3f5872a86d70ccc232856b06d538ee18787109c7314ec1a64e378a56056271ac30d0e1510ee31480b2886b10d421d84b49c67051c26981409c6313541f74e2f84060992716c03d01d538ae167831a9c531fb43e347a3823a1e8a388c6e30e21389e20e84b49c4b15fc711c7470f9138861cb8e189c3f151c01f83508f0f1ec43c34e1d81fe005405547478fde1d1a70dc39d0e9b158c70c47178e2e1d3203ec12100f91e963ea87a48f4712d415981328e731e8c39c436586660d9270cc33306cd384e1998e129c1b383439c47218e421ce2375c6dd0dd5385e056801501fd38562d486069c2715bc1b34e1182a205d2707c0c501fd383640087b29c17038406e801e9c13048c0a14e078a2e19da702c4d50885380e2b58e0186660daa6f9cdf309f137fe199856f06d537f6267840907d537ee2f8861c9bf3133c1f54df789a20ba46fac6e10df91e163f787848eb31fd43ac47218e421ecc27c4df38fe61ed23d1c8010fe11c6638c87a29be31e1c3d8874a9bdf1da43f587309bdb0a542d086d88e171b8c3854deb8f0a1fbc3e44de9824202b26f3c64b05aa1bba3ffc7ff0c391fde3b487eb0fed37962b085a29bc714143584de18a22145c3034ddf8a0a141c3034ddd8e6a1fea6edc5650d611ffe3ff88010fb11f7630e871b8e361f726dec2d71b7937461698dd09bb309b46ebc2bd03cd37560a981550589374e1de84b49b671b746d94dd18dba132c32586ee9b9f1c6c39380be9b9b1ddc397c7f50e5d372e6da83168e531df405f871d8e3a1ca26e4c2cf059627da6e3c21b0eee1d9e3fa87669b8b0cd419b84b49b87034432184449b830ccc2b3805f06cd36fe2e181b29b7b132c2e186f09b77080c0cd82e5058936e626581289b6f1b7413e864b062e1bb46dac7f30eed36ce26586ee8f7b150c1a9477f8e8a183e3f6874e8c1b366c14c40b38c1a143c30740b181620034059471f8e3e1dfa389c7130f7a140a3b1c7df0ec51d7e400875e9b6310742224daf8c3a1bc43ed87f38fea1fca6d6c051015936ae17b8da98636369e09d8da58eea368e40087389b4304ec6cfc8050e831eec3a04d9d90021ffa6cdc7ff10021dd239ac71d0e690c7e041812b017e0c7639787f50e490a6618f82990639366625f82cd0251365e13a82f30639) (q (ReplayFast.packedGroup 6 0x190c1194daf87fe36ba7adc5db1be93d6611385ee9eaf017c70747ff8ffe1c127aac3051b421c0a7a9c56b06c53d4606981288fef1fdc10d4f4f898619243774f4d892a0f4a7a5c6491b653d2634587029e8f0bfc7a2c6890e053d0e1e787990e651e6e3cd87fa9e830f0425a4d2b807a34aa79fc0ef0d02099a79ec05f06c93cee393873e84970c2c12581e69dd30e847744f398aba059a130c67b0cea080c1304f37818e0832795cf2b05893cd602b81008c4f0ffc3134f2789e21c32773c5111dcd189e19f8ebf1ce5151e2a38f26820f189c08343f38a6a0fca799c2c50c7318e41064f3180720d3a230c4611c0100fe2a3803f06a93cbe03a8e409e5b069c1624f2b8b62069a794c0c9084d3c9e01f83529e4b076c35b4f018a9618647804f238a760e8c1f14ef7807a3bda1f1c03907c53c861e987990f4d3c6e10a8f1a9e3f017c3a64f1d8a6a0cfa78dc53302b53c6610182669e033c041ad4e95867e37ac2be4e23805a0dcc0ad8e231d293c5e101830b04cd3c5624d846a9e27141470c4df18a6a05646f8834086cf01541b34ef580aa1d323b9c01501d50fce016834102b610a43b943ed87da127c1f9404d809a3bd268cc6550a4106f60de85ad1a313bf638a87b49dbb080c11741a383461482757c4530d1916060bd85809d0f10fc1aa4e4d8a9e14a47574e498a1e179270ec5b11a3301cc0d34d138916344a68bc66b0881344e23a8b809a23133c27f4d0f89ee050a676c0f31575336626886f699af13dc0a34cd580a63a2a669c5671c011b160258edc8d871e4c3964581831e160235ac4cd088516062c0818b022634722c0cc9d19de16041b686b51a2233b402386c31c9a3be2361c7530f1e39cc69346b583161604035836d07361b0c68780471d16345c2a88d1319aa1b143c08f050ad61e0c35d86c70c1e346477c863504761ad2361c6c3022e3a2c66b46c38d86045c66946c3808e045c69185291c3a1b0c11d8105018a0dac66c4cd39d16334a70ec5290d9205a2013c0271d0d349607a80f31565160676c8cef0b0203d45814d158a760d42676c5510aba34922c0cd290b02346c0c88e488b0334a476c858119da044c68a45818b023486019805500dd1b166898cd51a2e1b147824a27949203e45134d1f8ac21b2c7754583888612ac1f545819a3e015470e8d208a03160c28085809def10fc3de4d1b80aa0d92362c6c51a361b0468b4ee980aa387268ac3771a2933b61bb8cec80fb0ef403e4dd98616376276cc0531cca001c0804d21871e0e0c6904ebb9b4604e2753c54f06b53a962a881669d2f3aec7584e87878e397a73ec6db0c6a1b62695c54106a11b1636286c91a5539862a78f049caf377c7304d1f87060ddc68f4e4d8476040a724c38f06ee349271bc56f06d138762b183688deb14fc37a4e17897e39226f3cdc51df911be2b2846e9b7f15b473e4daf8dba36ba18fc2d7063d36f601a8ed88d871544361480185b23a5a3fac0571c391fae02b8e168fcf0b646df43e386620f8a3efc37d1ded1f561988ea68f8b031c74347c3829638da3e0c6dd1c991eee3708e568927124c1eb46f38dba1bca0adc14b02b50d0e194834286bb0cac1ae4167829a059a383c6df0e0d1c0e36f87028f731b746de47b18dba379a377c6dd0ddd1bc636e86f08e0b1b7c382478187123a923a1c7810e851cde3c087368ee31eec3b847af8f761ee23cdc7bb0f350ee63d883b880031ec4000478f8f621e3a3ccc7df0f311c9e3ef87268ed31fac3b447158fea1c52154c7f505511e5e3fa87968f2720043c9476b90021daa3d6c7d50fcd140e3e285028f571f0c28147a98f82140a24cc7af09311e9e3d584988f271e9c24c47718f5a126238ac7a909310ee63c983b885531dc415440018e2a0002760c0491dd13ac60278ec084bb0dfc12e4e9b86663a6a20fc6e5083d39ce0278e729c830cd47204e478dc2391a722c3311c8938e61988e38819f047c06746418dca19020d3c153034d1c2637187088e1b1b8c386470f8dc61c3a1e0c335078104ce08e813282c7053c0b1434f86620d3a1aac33106a916d637385b48df71b8437d46f98dc21be237bc6e10ded0da61998368841b05541064427866e109a37fc6e10dfd36ce16d8db286a30cc41a8434d86620d323f7c56b0fdd06ee0a981ba9ca70c347294e1f8662387a1f1c3e306a10ade15e82b704c90d662a7832b1d620d62788c41d08cd3c161c48f049e0718d435c41698aa2053478181689e1f088c1624f0d80aa3862752c02b1d493b660968ecd81ca005404b4e298ace38623a7c54f0e9e38a474a4dbb8a823b623c5c30b1b751dce10780ea8eab1dcc3aa474f829a0cac3a7878b02d23b341ae4f0b80623992125c24b05893c26028806e9e0f39ac2be4f05805639646f58ea48d871b0c1208f039cd615fa780cead0af93a9619485291d493bfe6e683149deb0cac77a4efd8c6e12d406684269d1307247444e91887a3a4277dc14d03a2059a1a0c32906813be60a681689dbb05342a88edc837716b40dd426185d20b120bac05d02a209840ba4ef78a4e1b1c74a4ef588a20d72779c05b1c013bc62d584b49bff01846ff41d988be07623f7c33300be11941b447bf8bf2140c3e887ef0f7d38f62728e3c9ddf0c1c13347e5862605023e9c7e50fa53bb6019806e8edf20043b782a8846f) (ReplayFast.packedGroup 6 0x6ba84fc095213d36a62758da89f3708bc26e81571f3604ca6e7cdcf0e7d43068598314a17f07fc3b750bd860204ea85dc73b098642e63f986f0a16f132c16d90b7025141de054830120ed42de6ee8db2a16b1d743994fdd868a3f7206dc0db01be007a859cda5026942c66e6831aa107135484150af9b4a0c6a856c2f70502402c8174e8385ce3a0a855c0a902693b862828ee0a1530d1c84250a787660f841d850a589861bc2320c2070c81428e842909b06a90816102801ea14313541a290650881090e0e982430269427e26e8132a0fb1aa483e509d858a06540d9509ba10a000c0198e0107651c7638e877ca1330b9c08e8203061e1b8c35486a3034737540d182c4a12f016c1d850958c861bb2849c2070589424619883330755423e054813aa11b0b146ea819f0a41422e0548a4aa113402c728508780720d52842c3b5075601547005083868a0fa2840c0e3026541fe3028520a0fb1a8c290504b8b92412a83dc71f063141e66d980d10c86111a83bc4eb027541d66d1907385ee04ea838c72f204d41be054906d81e604d2835c2cf0f8220043fe82a320d31c7c18d506781f213ac09c506589560fa2831c2e501c602540994f998b823e6282fc0e320bd41862658fcca0bf0d14223505d8f72132c6ee8fcca0b71484829817304c9416611081caa0af1b9c82ac5ad0589414e349869d0a41412e04381b2a06f055c0ff82308c4f100c3134e3d8dbe38f2780c3791e013fa61678fe89c4714d47114e4d86e639327edc66b1fb53f3e2a18fce9eff0c0c7bf502b89b240da810c53320413fb62758fec9eab13b47aa4f5185a63d427b0c2e51ec137c60168df09d6f00e475b43b9865a0ee22ebc2d70bad4096276904a9e930bfc7a44f2585b640aa02cc0591e493c760168f1c9e73013c79c4f8389863e0a762c38b1d8911862b384609b6f0b3c6db422384464092743c5431d0d3eb61718fac9f8b137c7e24e3780c238da828c6e1023a0bbc37f85dd0b9e12d42118520a09f0c146d18d9d09da412c09c868101de11aa826c4bb07f613e22ebc4c90bad3f6e10180e31fb5412e18287029ebb0b6c265872f0fe604a47ae8db2a09303bc75d50478986035416d8128a08b05ac7464f4989d23d22821c6930d3a1732820c4e905f21a1c7d89032a07f13c4186870ca07b133c20684fea0770b2c18a4fcf869a13747e75039898a3f32813c4c9204d40de07190358cd61112819c281053140c609d8f3b018140be27580f5027140b61678f4ea057132c095502987fe02fa7a6c4c9010a1c9605f87230e4a368c3cb8f4d0275178e2f18e46a04f02140954ed78d2a3b5a3d3c2a705e60c5411ec23d03a50a7e14f87a6a04b031c31c4ea580823a921f9c7850e8e0fca743c03d1d0d3bd61d38ef4a04716a42b38606a04308640ad4f01809e3c0280fc0031c313c1e7838166a03b02a451b4159805a14d40ac4e75802639d280dc4a905721c3a80cc0d702b53fe635584709be70e5c7fc46259be61bc20eec6250ad207747675017823a09aa80ac5650c15404e01880e6a0231dfc0ac402f805e02620f1c1e30161403e276813aa01b132c16d86f0a017369418c5009823a05027bac4ed1eea367c72850078d2e119a7fac54100660e947fa46218b521882802c21910f5400e32a8640a003195437d4e079c0e179a7edc287046500ee01d8fda9fff00f433c4ffd80860d727fdc11917293fe62a08ff49fef1534360857e9feb0f841a84ff38cc61bea7f8c50f0bd926264c4808513d13fbe17b83189fdb03d409b47bb89ae0ba43dd45d7811204aa2e6c5cd0bae14827f5c5410a7e11027f4c4bd1b961bc27f3c2ef09be3f146fa86551fad3f963738fe38b5e12d27f0c4bf1ea13f7e27286df097e1c527eec41d08853f6e1168fbe9fb30cc419a83e89faf17542e585209fab197433785209fa71444282867a9fa312fc7e64f4585fe3d122c3c58706be0eaa7e7c5431dee0d4c0498132836b12ac252846a836306d414e81b09f9b0b5c041812a9f97355c62083751acd3f2626c86631f893dee36e8f7a9f8f16ac1e04fc585de1bea09ec30502793e3e26f8f8e9f870b2c7c84fc18a7e179c28b867c9f7f15140b14fbd861e3eee34b84f30e193ee60b582688c0318047d94f7b9ef61bc27dbc71f09313ed62788fb3861e1c3a18bc3171f63366c3814faf82f2079a7d6c4d11be93eae3af81d2819f10940674fa9810e31ea7d3c2e31be93e9624e846a9f4717dc7d0c30509da1c127cfc71b0c3d3e762798e4a9f3701fc0d64f5d81a23d727ccc4c70de118f631e8f36827b367c09e4f978eca07527cac6990e193e4e36f86dd16411d963a087649e8b13947a24f91832e06ca7c7c2ef1be91f0626387c08eb70b2c7c68777062e0a8c15081b304361da43ad4f8d8eb21d9c0d982a704353e2e33286fa9da714fc7694f898002140a7c3c2f91ec713a47b14f8585f21c0a7a5c7fd1e953e0e16a86510ddd3d9e26882ed09e20c346fa870d0e1e17447b34f6985da3da27c0c15d045d3dfe2fb87049efb12941f74f7b8ee21fea7bccdcb0ddd3dde34080ef04d13dd62768f469ee736d43784f71888a3dbe25583ee9edb0bb426886fa8f371e6c1e647f785aa1fdc3774f6b8eda1cf27b4c4d11eb53d9e2b280ec9ecb1fcc3774f638d0e1c0a7b0c15d04613d7e20e84689ebb))) (q (ReplayFast.packedGroup 6 0x41f67158dab0eee124485c4ecd806a3b32703c53f1c0d0ade1058657083d075e0eb82b6a0f7368c5c6506f8d021b62833cb370956395282bc5390cf940de2658f5081b30b4c26280d90251403e17983189f5700c40724f9fa23637747cc4f9785fa419a7b5c5050ced03e607c84eb04923dac09c4f958cce148279fc4cb05b644447924f1d866e0cc42204eef806e00d41174ec798de309c05a8ca49d07180c83f4e278006039a6d0c00d0006026a5c7c4ed060a04e25c6c305201d112626a83f1095611225c5cb5708062c125c4c36d1e392e1e7508e6496fb0c646d290e482cb051c0f7816496e71c6c39f4b719f3e1cfa5b5cf3b02692d6e395873c9687107459bc3451c09058629f85e681bf037c0b08234959b41ec3824acb9f420c142768da08cb3080c334865920b5299e3738ec694cb1074531c4d5068a1102530c50f0bcd2966372909294ab0ba47c54a2b89aa389a50cc48516d505960b2828f028d281e21284b493870b2c18d47618cd6199626c8b428b5b13b41828da31b3a3cfa2a2c30d1f2909861178545046506be1fc8b0482cb051c0a182e7023a05947e287610dc20c246ea91210f763e3c13080b1035e281c0cb89c32261098632e86650a7e1b8413085ad034e006483e49c381520c0455e80f320de09e439f8c910ec6040c0ea84f30be2392a3b0d1210ec207ec0b281431f8a19943dd8a190602065c4e18a2b090a2dca515d0fb21dd270e0548b8d170e1d947cd476182ca050c7e281af8cca1eec52a848514c505965ad814303f605944e1913f14960b9c184908b05b21b740cb86e3023a0c043af87570ec21cec15481ff035e170c56547618602296409d84e10ec1286e35e8248835f08c41628157032a06ba4e1c1fb2242270c50d8a65171e2e240cb81d3860202a40e94a1b82860b9c0fd816514360c0489089c3032e0b6436e832316ae28ac39d8759055240dc8614a2b81522b3409a820301de08c40bb9116943744840a182e703f6270c16c816514ce298427685c314362cdc51591011ca21cec3f986f1096e130c52a8b4381c636c259bc203223a05dc1184a1b856a0c1c7418a2b14aa42ec728416596b6050c0fd8165227e286c0cb82d905ce0c2432180a90ebe1d5c3f88acb0b863e44379807f098642045a14acb832e02a418082d914b21cec39f8b370ec6038c0ea8b710be2392c23984f316f92966180906f20ee2b2c7298b7c94370b640a182e714c2170c84a87f90eba286c15182fd036628ac03f8e53210229642398a54943742543f88da3211640bc09a8a5901e6394c5154165a24207ec4e186431dde065c18080a9064605945c78b8903a73e5c7cd416581520c0489089c3032e190c0a182e7023a415c1018fab0e761cfc3f9876303a60594132868114363d545c54a1b85b2190c50d4fab85b202a40cb8f9b027604d45c5849101de170c88b86f302ca3eac3f8505793860b6436e80a90602065c56690fd0e7603cc11e82a903fe450c29f90570bcd450e67d87f51952170c5ab4eef94ca299c53082d909da0c142e186ed0fe2368c6ce90e50272409451580ef0d023bba4e1ca19138545064028706a27f44845034acd9f3641bc566513d9e7602f2392c0a90e4944ee4028741205d443685a81b28ec30c0418482dd0dba0b640cb875f1c961d5c2f890c303aa055c3b0910d046144e617c831aa26f166c36d51359b6a0c6a899cdb51b6544c63328b58970f2e345c383030bee0752897c4d507d144b620180c2a20f15dc30f50f581aa441a3afc3011b461d7c09d81d509c243d2777c2031ddd44ae2b686b09437170c3764a19943643ec50c423d8e761cfc15487630479444639b9110a25302ec5fe51278606368c7cd50ef890a2dc283ec30d040619bc7ea907d21dd449618e80c2a247131406a8128a24307d40a3511f9f1e050a88ec4ed060a080c1329117218b1a0407790c49e9b0ffc7a64127810a049a88dc2db204d36e616d8db88c83108c34886590c8138d618284ed1c6a3e823eec5b70fb944661b98c38a22f080c131511587fe0f4a87bc07f21ed423e16d84cb211d444e0868c0ca2231ff4379510b81e6442a887c05301fd44360ff82a8a21709e4648506389b2418a884cb9f172a02d45cc50d3a1a631c2883c2db1b723d2e39b8f4aa20b03cc67d50fda1fa28aa881c741100a4092880ca2b14b2299c87fc4eb060a3d2407c8e34a1fb2b2c56690fb8602367a110c221058943e60598ccaa1ef1cd479250f58be21c3a879c36d0afd43c618981469b3f17dc7cd8d9f1f4143be0b78264a1db10b469e50eb81e60922874c5f103a9420626c9080a1cf1a04077826ca1cb13b472850d7898e0f24378415f8406057c3c586e521ad438e17982750631436606890d89ee313547b847498e92194a870c2cf0ddd1c463558710a1bf19947e250dd81de04e27cbc5f71f2d436e3ba8298a1b301fc09250d784061e2c18586e720b5435614e8314a1a702d46154e3b8c0a38ea392c3ff09821c92868d0b1204d433e6e280eca19b176472350cb859a409a864c16b04c9431e2d086daa0f741ec40350c59c6a409279fd0251e7e04e2847c6f11bba3c927bec49b1ef9412e373819f0589057e172815f0cd208c2121cda30ebe090c3b74f9b89da423a38ec71d01812cde17386dd0eb20aa482581ff1f362cda861c5c3032e) (q (ReplayFast.packedGroup 6 0x1ac4226823b1d2d3cd67218f34827b13b409e4e979d2e157284ac6e70dca0ccc84a457b979a04640c28b968a4b149430a857aa1a7150c8d44f8b8f3a1cdc2eb4f078aa215fa77ac5511e0d073e17b82c904020c540e787749ce717dc71e4ce1880a02a4670462585b2170c3124ce189ce12f45ff46cb85d213447c5453184ee403a27ac3090e19118e73990d3187d10de3678717086e118c1b691af0226045c67e8f0b19c1118e36587170b3a10dc1b6838b06e2118c3f78789187e35d40c48531085a46b40168f1b0e961e1c1a183c30825118e38b838b0226063c60b4437886e118c0c790ec88c71c5c21b836d0fde044c68083911dea305a22fc45f1ea510de0c78436887b044c64d44378b2e1c5c1b68c0d007a0d4c1a88437087a0f6408c8b97172a044c25a8c1709f6118c11c84f4a37b08ec75850eda1da0dfc1c88d6ca1db31241bb8c3e981b046408b8c0c8f131e246b683831aa9434e1c58d549e47044c60b4e7386e20dfc61b478986ae0ddc8e147178e2e1b3c1b6818f18560dfc69f87ef0f111c5e3678717031e30aa38bc6cf0f121c5c3678e731a7e0e643f74ec58d3e03fa739c6cf02fa34c438b86cf1d8a1e447394ec59d8a32c479180b91a853c8e79180b518e13b1602b8755022a3ac466f8df18476383a3c4c11119f51c5e3678d3d0d96352c0c78c2b1d8a1e2438b87830fda00948de853121da16840c3817d1a3a37c4810815b1a6206a466f820f022233ec6de87ef018a434c69f8f35089a1572738cc2b022a337a2aec55d1ce146f63678d3d0ac20db48de51c39aba0dc46b651c18aaa1c4a8dfd0b11b313ec617c84e91f6244e2876d0ed1a9546f61b8838b18563c3469f51bb899a11028dcc4ab093e11028dbc4ef1ebd46d626684412367128c27f51b19a52360410a8d429c4f003c71351afa35e04641c58d3ca35f30dc6158371022630fc3f78c169d73133c75c84fea35b349c1b88d228df30b8c37c51ab89a604ca8d4c4cd1b613bc67f585e50dce3bc2764cdb91d9204e28d3cf511d9240ba83dd07b0531469616785c31ee6270a8d1c2e321994686187870aa33f158c1b1519d860a3d8a8cdc2c9223906be1fe81ae824f1324093505f8cd6417a8bbc2ed22ed3f6e1738fdaa04300a48104fe185a63f82230c05f08c11d3e027874ea0a3137c8284f7b859e3dea7c6c2d11f19189625e8624a32b0b348ca519985b21bba8cbc2d70255465677f812aa3271cbc82351918a860d526eecddd0f81463e17b902e80bb017474550bd815242f28c6c3110589462e0068003012d3e561f38f94834b06942da51898956127c222518785d21bfa8c2c4e51f09460e15a82ab04611bf627282f90df9460600a8007013545fe06480e6a2fb137c37f508185ce420289cc2cf227145e629d8352a26b13741f450db829e05440c9509389ce1c8409b508d9f2e231a7f8c5051fe1422e17b831aa10f0b948464f958a82421a795c3cb13d1369e17b8da69da7368c86d483b85960b3c41d4e0d9b463942102c2e7023a375410282c49b970b3c89a90e0995f40b41678dca97ff13e4706813a96db11d4245847f16d91c7638e8298839f0c040e74bfd8cae3e525c5c5d71b9a270a5aec4d721251dbe7e28ed31f1d1dae29f85e8848f135c72786fa839f368c3b5876f026a073c1234b59883a413a55ec20105512a5e17e8b5c82db05940a3816d03de0c9c84580b116b232c413f8a9694970b3c6d542e1998e1b24658425da2ae45e4290416d828e292c18481ef1f7605b405881032116326c0798abc82db050c1708a4b06120a540f781f5023a1b8c34c867f04ba05b4134875382fa1b6212ec01504123caa0b6ca4b06123eec080816d00a6017c525829504761a640f780b1211609740f78a4b211602c434c8ded082e2e2c08c8bfe84bb32bc64f8bfd19463ac43a9878f04b945ee26c8442999331ec05a8cc8a1a7434c6584f4d860202a47a651799cea006405551778bbe198437c40f985fa03e28bac53f0cf9427e175909e96b7046c5ad8134a24b02148929026a2e702a48184f9b86063e6a8b8c07f213945be34f8100a2db0b8c7f94eb38b863aca8b5c2c9043545a62e18db6a2cf07240fe4a4ba1e2292a8b2c2cf0de1458e348842308cd292e525916183f6051a8afd0e50d122d7639e876d16b90aa60cb82d1055143ae26387b09d67192c3764b5d840209cc875403b807604ca573c5111d65292e5258ae696af03bc6ec4a4b83de2d745ab90fb149544ee182913b1ec54576139821a8ee700143b950c58b161b62822c30b02d60c142769045218a09928adc69f0da9456631b867c8bc70bb42f1500185da40028abc017002202aa8aac6971d51454e13982489bdf37bc7a84f9f85b63e7a8a8c03501c92df61828b7c8417082c1324acd85f22b32781c6d91e061b6a8a7cc4919ca0424680514d8a2a146c303514b802a001c04c5149802a02628a3c2c92241434616690d0a28b0b547cc514381b237747c1513f84f63bfc7a851318d3e1b627f9c4d71fe541ee83d8774a2430be488ec27d063144463ba8d9d1ec544066d18d9d171a3e8405191008e531ca414c50b989b642e2880c5f103cd43f631a86b0a1df05cc6ec50c385c61bea85cc5dd0cc21bda388c30d0e21346626d8e470df6173c2ee8d18a12b158c29050938cc61bda83fc16b1bb1) (ReplayFast.packedGroup 6 0x218c00c85190bc6069c177811d0dc2007428e80aa8077479c2f18163003214640d382ef023a1b8400e851d007602ae86f820d06460b1201dc1fb23ce178c49381630156371401d90fb107e13cc4ae403b83f6479c2f1892702c602ac0cb80130a26384400c8f8f0a32069c2db8dc505de0474370801d0a3a0c8401d820d058a0c240e9403b9f8a371427084df05de087c18080a900763cec09d403b860210140549031017e018c03f803b032502ae0098019015614640d38dc509c20bbc08e86e1003a22bc42f883905fa02a409d873b04b2437c10f80ff221625b212cc8af003a1474106888b058a080418482a90dbe25da0b1cf8f124e479c1778289060e1b8408e84df0bc6476c005801d003214640d382c5040645b4075813307ca47a4285816311ce064c12c86d891cf16844a2847f11cd47a6199801300160cc4037818f075545ce180917296e3368c85e48638916218a190c57109c20c0420280a916e204ea10fcfc505de0474370821f06420b128f3c1fb1f1e146428591e583ea17a28f1c13b23c302a442945d98bb23e3a7adc2ed1eb5477e13d8318a3bb176c7d351d79b6a3fba888c2f9222145ee198833722f5474e1778132a3770b3c856511985ba4462890c4db14a94446164911122413de61678f789b8b1b8408e84df1b8937366e68128a32735741e58c76a233080c1418232a0f30b3c8714e7984060a0c5cec30704c5246e149815d0469206e4a8843310351e261fe84f8805f446448d9079005e44641d48b9d20f2446420480131cf21e246f491088f131b843c44e798dc2002c73c8788a2870b2c8565079928a41e447141d3925a25040e98852a0f30ccc19883ad031e00ba5ebc4d1178f13c427f4b9d928a238c4a2802f173a0ccc198818f07592e7628c850b173a2f1c2f24b9d973a1e245f28bc717ad2e765ce8bc78812238a5cec8fb125a24ec2e08be6902f241c5e3402f86620ccc88c83b10316446483c833106660eac204802f102e1e243708b9c902f047440b402f86620ccc88c83ab09fa41e420485190a16048c01786e10f120ac46fa85e9122307d40a0402f86620ccc88c83ab08120ec400c8123005e10cc488808517322e6c3c45119928a238a83cc3330662103c1d54e4d8cfa1b6a5e3c971178e2442483ce4d120e172441c4e4d8b82170c4194b9d8a32142c2f28013003202b45ce8bd7925a23ec5e3c5c112752e761998331173a2f5c5e78bdf178e01243648e4ca0e313bc234500789a22f4627784fe928b25145e84f8186fe0e541c58d509c1313cc25a4bd986e20df46184bd186620ccc2314789866a0cdc7c04433886638245e88333200e1e241b88bd8a00f2f44199837117b51e26199833506620cdc3c48f8189fa3d0e27d84b497a30ccc1988bd107ea1e223bfc77f1e353cfe1ba8c489bbb0e3488c4ce187060dc461c496784060b947c0494586da1cd247fcddd0bad221678e911a8e6b004c005806e8ceb0c04670444989961e6c8064433886619d422489452286221233ac73523a6002c091801911c63cfc04c84490cea23fc4b38085081e31da4b3cf9f1291246e1998331081e138e2cf83aa889310cc8dd8926886719d426584e312ce23ec39a83310f6a1cbc3f984331b723c946d9900d01a201fc32185b70892246a4b3c73512ce1ed439787f31e4a0f2c80649678cea132c271c4f923b613842714935892a13e239ac9350cea2f44265833112ce1cd483c87b52326249a78ec0851e851cd639a900712ce24d433a8bd105b6132c4a288ff09c641c427c4735a00e259c49a867517a2238c26583371e3a36cc3fd87350f5e36e40688b37128a464e27184f89e3b401c321891b09aa3c72803c967126a19d45e884cb2286221427184f923261ed24b3c6750996126c270896709f21ed43979047066a0cc427086750996126c4b384f90f6a1fcc80685b70e5e3c9403f83f120f2021447f49678cea2f441988337110a450c4a291d71e39138e199833709c613944919007128124d649a867517a2122c4b34bd1a3ba13f45e851dd866235724b3c96709961ba4285851d066222140b291430f6219dc4a287fb088e1cd47ecc0d11b713cfe2048fd88ceb19d4471487785f20c6233ac3f506620ccc1d5859f1e7e0fd4198833307560eb409186e90a160074005851d23be06440c4867502ca221433b80e52286111c4a2467587ea048c374850b003a002c28e91bb01ce19d411a8fd923ba23fc8a18876a3bf0fd419883330b420eaa7ecc4cf1fb147767cf892c910b0594442495d891611d44ae4f3f87ea0cc419983ab08fe246c79f91d90b36476e2458934a3b323ec1fd892ca0f31cbc3f990791b7110ce39787f31b7210cc6d951bb86620cdc26691bb23af110c8eac64301a242da8ddc331066e46ea838d0710f693f6619a83311fb20fac2db908f80fe423a8e9c42d085e42da5e8c33117a22f5427d8dc49e7f0cd4198833709aa110489783eb0c8616dc03f8f3ea3a31b4433b51cf8a0a143c2f451cd8a5615f28e5c02d0681472626890c28fab15ac3ea51c388a22eea8d6c39b1a353aae37386e30ace470a752c1cd1d4937ae7558deb2359471e0248ea6a123166c84846b18dca1b8c2b682550d61471658685f7160d470e3148606a35f15b435751ad8d8e3962768c529071a3b422bdc1830af543b637286e30d5e)))) (q (q (ReplayFast.packedGroup 6 0x12860058520803f002c00f443786564702217ce190a1e0f02215c4f30d2e1c221f9c2871c5d0d66430884710b6410443442c384ea2df210bc57b05862ef45df821717510b0e5d8821504322eba159d0f5162509560378031026505a65aa8a490bee2d3a02bd1c5146d01360268be3031a0b0a026c2b317b615ec5e0852b06fa01345f7844f0d820d62026c16917d60acc5ed837d05861b8c02686b1178a43b428280570d6608ec12b91c31d2d015e1598bdb02d22fac1be857b1782153c161844d0aba062c1f98023172d01361be854f0af62f0429586bb0d9a15fc5f687c90f8e1d1c3f69021009a3b045da8bbb1746031412b80570e9e04145e2844d02fe3ff45cb416985662f6c1be854f05861b9425386e3095a05a45e28569085636fc12a817f0d9a1ae45cb8bed089a3ff475687de8857002c37286e705662f6c0b48bc51cda15a40a8837d0ae20b0c13784a70dc212b45f78467089e1b0458c8b170da619a43218bfd0a862a145878bd5085610bc3fb8201051a2aca0b4c37d0af62f04295804f02d22fbc7fb8ead0ab105a6027857b17820df42a7852b0aca43b435d8f0702d21f1c11d87ed086d0fce2bd8bc10dce1b843c6878f0e8e1f343e191cd0352184c30a85e717cd0ace2588bef094e0aec15f84ad09422f541598bbb08d6114c71b8bc504da0914559838907162f8c7748b96856712842588bef05663c7c5f142b38af62f045ea8535005a0b0c37286e10a9a1b041c48deb1e0a39645f68bb50f92089c062878507e6472c01a842922ea0aca250c4b10a3215bc2b18be3094214941ca8b970e6b00cc7324525896214642b785630942017c5e287890e6a2e5a250cbef17c61b045e284a705760afc2568bbb08d609b422982451592043425086d28a3312c45f7857b1782129c256851917c614ac2928ff70f8e183c40b8bbb08d63a8c71b8bc4902f12c428c85250586017c39a8b970f1205e45e247898af62f045f78be30a563fdc3e3860f0a9a010408a8ef91be22ed239ac05f1dd914962588bef0a322f8c360854d05860e541c78b9717ba01547148ff51d362fac5f38ba30a4a05fc3e38bc50c1e074402381668a331b9c372853b1cea3862258c56b09623c345cb44b18fde04445dd44a19dee2ed2161cbcd058604645cb44378aca1b943718ddb0d7211341ae837d086e2f8a161c2c3031e2f8c25083891dda2f52250c18f17c60b0c02a837d17b50b0e16184a1031e2f8a250cbcd0af62f0429585510d9215fc3e487c70e8e183c72d86c5176a3c2c5dd42c382f62f12159cbd517ce15ec5e082c309620acc2508b9b03960fc40d58f2a8a1709ec3db4433883a11021eec1330886111401c854307ba0d4219bce2b1b4a3e6a19ac0071d3d0cce0a58535005a3e22005c00b11f5074e3ba8fee801713dc005814682c70b248ef403b89e21c22017c2cd10ed004e186870e801700bc49388630016004c01d81630bc625f425e83328077002c0f5802f028600bc49381d300760ccc25e8334802700bc49381d323b207bc20a8012866b261c4b890fb10cd00ee017803a8667074c005802f124e10cc27384f903d61ecc6d1833523c213e43d98da306660cdc8f1909306020bf407788451fda21742798ff8843f0c1c10f44e3850638ba26ec4e51efd0e061818e72866b002c0f589411f36214a198c4e50f11002e017800b0285087e1418f1880170e0400581d3805e074c493400b83de00bc005892708fe2162055c305205d002e055800b005e07ec20a40ab870207ec26c85190a160cd419885e707e204b48bd409f897a466200ec59b0db10066184870a8017027c00e802f124e0cd4198800b07d6395405584dd09b6087c40d400b813e002c199833109c5002e0058019012e0cd400e8331226a146428585e7070300bc0f7803a81570cd419883eb10be0fb204fc8e3005e249c200873506660cc4457401d805e249c05588e70702063c198801d102e35641998d690156310c1ba809e902f14642858816870314642858381102f07ec2f44381803a02ac19983311ad235646bc8373013f236c418800b0032026c639401d815600742db809f0c5e0e04419409f8b6e07ec40b8187013e34a2419c83111b6171447640ab86660cc40558833075e222c0c28d289117146428581fb0bd202ac04f81fb0156222a419c1fb0156222c05581fb06620ccc1d681891a52146428585e9013f002c19880191f1e35f404f9193106631da057cc77189202d466240138032004c05791e1198902ae01780ab124d20ce0d58832803b007447dc02f124d239e1fe840111b522be6ae8f3f1ad90e0639a838088fb01a461b88af187d087e23e9091043d00760e9801c91870bdc4e148af86e6313242fc5190a16217c2f4488b8a32142c2f4893b120e35f2289c2f50635007628c8513003a181a42cc94910b219d44a84863805e122c493485f89b6179a00ec02f124e058c199833712ba13cc233802f124e058c199801d00260cdc4ae84690d5603fa41fc2f7059a0c6a41cc2cf1f31208e164827b201d1ede8c78da51fdd14761468fb882c7096446183091f76058a219c40512590e06199833108663f2c1b98381185d10ce19983311a9e37746b343218f321eda0e9c1d304b30c4c66b421f904610cc4be41d383f6230a0b1c475124502ae1fe88fa8077249c8f381630076) (q (ReplayFast.packedGroup 6 0x5540a782e5045d24261728287175122c614088b0911b190c44649039f4a13fa47bc4c511c5212e054884a846f05540a78236918f08c48ea822e916309d445848b989e240f2453c4f10c01228e167827d23ae1ec244cc4bd21c1224e286851f050a0a3433b488fa2660c6242fc2cd10bd223606891a8910f0b24165882890ff020c092487b85ce46aa439c0a9204a21a2435c4df23a5216e5d2885a905b20bc13a882c90b721ac13d8896908322c4325886a901721cc3258908901320244b785c5121920262e485c3120519463288979111e19344a746518ca221fc324888c8e4b0e1474a46518c9619444a542bb910e25a4325896e84d71dd42778b58842f216c42040f982a2054c0088017229a02b40f3830b113d0396135850d0012054c00d851f02aa03e409f80e5057619f419383250646202c16286e3042e224c43f888f10120c1427687251d9203bc07988a310d50aee00d800901f204fc072801b00220aec080813f10f60c9c19288a312e2229c23c889890f7006c00882bb020221ea451c15102aa2e72441cccd022a303a43dc51b0a2a054428f8155052a37b40fd832303de405413183d70d710aee26684ef083a22e427f8883088503e6135887b01f213bc451887f099a0aea451c8bf04f60b2407c84ef10f609ac28680110036147c71988c7129e19f427f88a312a61a6434b80ff0da6386c23648a382a2054c19b8b7d1fde21544518bdb0ee9231e07c84ef1c6609ac15dc141117213fc20e811d09de146c28a850d02a2054c008814f002e220c4638443025a04bc0568e19081217941e081cb096a1b8c15d914d03ce07f2463c5150022103c70c48b989de004400d8f5f1d8a1fda441c51500223882436cb37025a395242dc01b002204040a882c904f60bdc18c87751b46367428589631f422e345be90250be2028c453868112be376419b885a8a170b24285484180360044080815102aa21b4447888311260b3c3db833721fe210207cc01b0022040413588b901f221b444180f5231e368c3a08775100a231c47b9025112523de436869920f221aa463c86d059e1a04463889309e21a64386886b061e2e944c348c7859e05440aa83370d163fbc420c84110d609bc74640f980360044080815111ee231c07a80f911aa0c145c7873d0e821db4402821b112e4094340828d04d1086e345895c81f323dc463814101ea09ac45c82d50036004408084d309e21a6427f8897176a0fd45d282010e761cfc07c87670e4e1a04386830f22ae211c0548c910182063408a86d30c86086a47bc26b11720b5447b48b9911e25b4468895f05921eda43dcbc90012006c21480eb0a1a147c135867d002221ec5ee88d10ca22f545f78ccf02021a7c24188b917fb0a342d086d697df054407780f5118e0a342254bd58022006c07f8bd5112d2f765ec893697b70c2c8804bad85f22eb25ecc2f7175b2eb47c14bd581e6333a5e4c0d710f5261e17b89872181245e26684fe8e4b035406b880884d709ac5cd8fc91f1e3f14177887b09a2002400d80eb027e04cc5df8917117e0b2432184d10e4a13fc27788f78a16247a392c27b01ae0b2403f85b705e20f945e4916b0e4a23da5e4c7670eee0c52392c2f10402227c494830b0e4a213a5dfc009002e3da4866809a84d71b840a082e3028209ac191880b1ba92ef620484fe976f03bc5c74bb5a11a225a5d8c6631b6125c64b8801b002203fc8824baf85a644fa5d6c7fd17571c7c0b14ba789e645524b8c01b002203fc4b84ba584e609d44364971803600245d480e5101605440a98155022e25c4162827304ea0c8c4364971975608fc5d3480b8012004400d811d175203944b880ff101603cc5db81171749202e00d801112e203fc004811d17520394405886b01a62eb40898ba492e30ae40a88011003605544b84ba98012006c0aa814f046208bc33580e69737047437082ef1ba92ace28a81510a3e05541318269061a1aba4c3c0a9108125f63ba84911d7525de6d3829892e3098c8b7826492db223c13d88d092bb08048a9468f8d2a1a3c2ae8b5c92a31a9c44549498ac63bca4a2cf8119c22f646164099801a000c04c4941a01604e249dc6dd09861c52496c2f7215e42f2493c2f7059a41a440349239f1a1cea483c8450e1923ee35386a1094123b627390bc91cf0b3c7b9831a91c70b3404190b1232d236e17c816289eb13c427a402f859a373401748af888a3ffc220432186420f32445c4f30e111dae26f8f8f1f8a214c3b5487785023fba433c72f0fe636e46e186ee90c713c4268870d108a1c3a42fceff22452176011804120223be242cc379080e2f2475346b18a1e0a1c10185110a0a1ac2429c2ed200245dc6fa85d1094121162b28df50b5203b234cc699207d20ce2d48567094120c62cd86d290373fcc5ae82ad055638fc38585ff0ab9205e1678f4f1b6a41e23fbc4ef1e2100e601c8f9506aa150c37f40758b5601d41e0400b8016421a102c00b0409091e005824681b7002c06d47cd80162ff23c7c00b1a31196600586588f1b002c74141a38016068a0afc00b02bd1e2600590988e9f002c76b46b38016410a358c00b20b5173600590508aff002c829456980163f9a2aec00b1fad156600585cc8a4b002c7ea45218016382a28cc00b1ecd11be005846e8963002c72744938016124a076c00b01d9) (ReplayFast.packedGroup 6 0x85c08e850d0a36179c00d85150012054c008851f02aa053c00b80f9046e068c102812f0262039433b824319be352c68e8c711a8e08640d5882884870554822885a846f143428d85e717ce2f3402684a7042e134c11b8bbd101108de0aa90451059085e3f2880f105e232c82e88d083a307bc00dc24303ea006c0e8889f048604cc10b8897116e22cc42188ad1c5608dc3ba88ab1b3a137210bc133113e006c28d85150c12085c0b682bb05be0d64432898312de17dc13a8d4886b325b425e82cf129e372c18d86430eea367449e84e5230a3d1437e87050d02185c36a896885bf006c44f8217026605b415d896d048609bc0c682990eea1ddc6ce87f305be0b3c7f488990b6e190c21e89731f32244c1ac8148887b0b3c25e84e5230a3d1437e87050d02185c36989688577227c00d88d50576232c4238303097a257216fc865130613744b742178266227c00d81d1048608dc424401b842e074444f8243026608dc00d81d1048607d444b401b8266090c44f81d1042e08dc45f801100360c9c192893105be03fc5e5823f17710aee121813303ea234211bc2f7046e219445980a904bb365c07990b2846f1f9417b8313059e0c6c3ba87771b461fcc11b8491098e130c12e82bb20c624b442a42bb9096292a12ec51f0a1a146c28a825d01ca216c33b8297057632b4376884b0b6e0d6604a8bb6857739444204237859e0c6c3bb87f30fca239c6e585b70c862edc0968095046e039415d8f991015085e0a381f50485074612181f5028e08ec44f8243035204cc0a88153029e10f40e8826f064e062c4498285031a050408e82eb08c6179441d8dd51d1e094410b8d3b18aa362c697852b0c55085e4b6865106b23aa410b483b972e2f144c38be317da149c315c55110b91796371830d1ba9118e424862b0dc6213a0e8c1510022006c0aa81d1061a2efa0e8c43d113e118c09f88490a3e143428d851504ba25b40e88861050232c2231c51b0a2a227c28f850d04ba1f9441d8848887b227c12180e5050e243448484d3025a2edc21e84ef0d3e1434099851b0bca004427f86d908120f840c78e1b08c6237a21ec51f0a1a146c28a825d050e004400d810103a210f4658489f83ee090a427c11d05d63752121c51f0a1a146c28a825d048620ee191832503a22e7c5d18dd4848722fc099883b0486074444f4243826620ec28f850d0a36145412e870105ee0c6c3ba81d1109e2e84121489f85ee0c6c3ba8da3171a24f2121cda320ee02a449e8835123e065c1218e53113d2f06273892c977f099413186ab020103e607c8133177e22fc178893d061a20ec18d877503a224dc427889f106a1b740cb8242977f0c3c49e40f9917e03e4099883b05e20c6c3ba870102a20c445d8cd9d1b4613b45d8813881f307c4099883b0e020b0c07c4625880a18925dbc153029e0bac0e54bb59b4636745c78bb19eee40925d4c2cf05852e96171878e838b071404d40cf8412033a083c55f020d2e7625284a31caa436459b441f89ae198c5ae85d50b961bec36982ad0b0a107c250497d881244ba082c2ef22f9001e00380030209206e17b89c312fa4692347c68f0cc6206a32cc2870cb12e6e29c91d096fb13345e84ab389ae2ec2271c30709c510ce266843287bf0de48e3407587be01d24c3c57b178108f617d823c84870bec121497f8dc2433a3d3c29b0f4d1966185865892e30b44759496385fa457a0afc28702bd257e27988fb0e19255e27982e30612241e4838e4a92970c247dd493182a605543718309058923ce18782c4910f0a4c072487389924652306c60d1f4521264b8895683a302a4427413382660742315c2f1112e0c2c1868956826704cc1918b9b02850da6169902683a3051c099c4d112be258c5cd82ef05e2261c0e88f69177e43340998fc51f1e21cc185830d1d0e18ac3168369031613fc00884ef1d162aca1b4c51502a200440a7819304de089c27f83b5110e13bc1b48315128a1dd44799127109121ce4b181d11f1e261c5cd8873116318b45eb4873862607c418841d192c62e6c4af81d110d30c3c49e80f91eea24c20e8c96310d23e3c4c3895f17360c345be82ef09a2146c28a860b0036004407f88b122ae0c4c0e88297044e459c09941d182a234c46a48cb119f60744079884290d3261c189896317360bc44af831110c20a0414c87751b3a21a41ac868104a6097c67d811112f20fd4439871c90d3261c4af831312c62e6c178886105020c440a8894b04d203bc14c87751b4625fc855886892ff0a643ba8da3176d21864b4897f1b3e21824a5c9631736261c1898311050a257c4b18b9b05e2261c1378b9d06b30c4c27084ef06b20a643ba8da31b3a252c7bf893c973b2df44af850d0a3e19ec4b18b9b130e0c4c18882511d52261c189896317360bc44af826f06b20a643ba8da312961dec38d84d1173a16dc27f83f50c3a17dc49e4b9d9f1e258a5becfc512c52d661138296930f258c09f88be92c71f944b188be92e30c04423496392e20c9c4c3895f0a2a1434004801112c610242d1806f21b5261e0a986e105c6055419182c5095225e626884fe92e307ec3f288be92db0be417a886892c7146c28691e51f59257e36580e492bb10147394957908e232c6cf88d492a702a44bb494f897a239a4a5d02f12ad0b7e0a882df06462f145e18dd4921b))) (q (q (ReplayFast.packedGroup 6 0x3edc405410b8dfa0bdc276878d12720b1c26082f107fe042c472806921f640c442b80a304d61dd46d18d9d171e43947d0902501de2034452426b82c640cc44086cb1299042e37e84ed0f1a24e41e1826b02150b1e19486fd0dbe0cb419784ed0f261e541ff83cd0b6e1dd43c6893909a20bdc18d82c71be91e36197832d0f19211e0548b6b01811bf61ff86fd127220ec423848d1265211e3f282ef07fe0bdc178832906561b2c7e48fc50caa3e3c7e7853f0b6e355428d8847007610ac7a9484786520cb444a895509820f345d5879c90770bc447046fd86520cb441d43f786520cb437e410b87ee23e442288151272211c17b84c90f7621243b5810a90931b7c5d78894908f184c178841317ad2116178879b91c2120c48c477d8d962252085c4c9059a0bdc197832d0ee21e4c416877d0e5a3fbc085812888930c3c25843f78e9e0b3c1788329065a112440888131f3217041fb879a88930bc422485c111f1112647088f906520cb41fb844890770b3c263883a908706340c583b4907717043cd8f988b070d142c18643214246e42db908f1ca90f563cc83d48d17190c37885b721410bc6178883b0d1604cc460483b85e21a2c5eb83f5081220ec05488f910a220d4187881510830bbc258483b85ee23e441a881505de1ac412e88a0906b0ca419690cb09923c72345c68b127d207609181408d171a2c40e840911f1207640e82f109a213fc27784731241207617884d109fe1294251868b103920ce8d1882fa19a0bbc0a0481d91f224642f187bb166e36f472a480f81de20362f887d58d0241fa345c2f109a21a2c20784ff09de248427683050dbe03d441684c90982205448c8fc90f1f11ec499468b8faa0f0c3c7870106520cac495868b0166214405885f7197632fc1cb8cb28fab0f0c3c780a910a21a2e27686df05e21a2c4608fad0b6e1c643a4c13f10291c66197832d09920214790468b860a434440a868b09822464135cfc9126611ec819826b12411a2e27683050dbe0cbc19687930e2a20b43ba880301de03cc0b18299204a228443e826f0d023c5a178c32f065a24e436e82f107ea1024207868b0ed624fc18288f9098e1d243c982cf0eea0c6a345c2f1081223e4178840f08120fd449c8329065a131c34584eb12561f542e083cd0f3a1c7c39b911b102a04fc83c88c08d17131c36e832f065a1d2424c82f70e8640bc72887d485e30bc434589390e32133427f84f1127d1c6638c89210dba0cbc19684eb01ea11cc4aa8819099611ec3c9882d129a1cb417e869910191c6636e84d3027e13fc27084f112aa259446b84c301ea0bdc416468b85e21a2c07a89208d1713b418289390dba20b4265881509da2e3c39e871905e224e436e8305105a132c26384b709fe128c252882f103a1a2c3a088051ec604fc436880f1179207640e886d12011a2e197832b0d16115a407c50b1216203c43a482f92721b742768305105a130c48c42f189de13fc26984b7093a2df41788919090a24ca178c4ef12721b74197832d05e21dac3c984990e5a1d0c728880d0d3e11ac0778b8f12aa411c413480d901a411c45242f19ca6252c7dd82f11182205448c88a104ea217a416c32f065a12643a181389053038c8d4480f9fb6417c44d480b859e3fba404c281195d1f564908e5311411f362678bbc8f1f23e41ff892a8e931b74194832f065a131c3c98795079a1704466813f0e911e3626385c11ef51dae276893e8e931d243a7c4cb098e204a3a4c6dd065e0cb424c873711f2446c40a46fd8b821122359c64314c91ac618684b08d1f0b7473741d782d60a3418581d703cd19660548a4c8ca3021485e80a91b9d18ae196832f0e29160e26a90b71b6603443fd90f70b0518262e780f88bcb166c20583b481cf09cc13a8a7c806b00d48a480e6866312ec19844db86120b8c26d85248b9b0594543457f856a375a008c5c1002115762ae80d301ae26922aec99101aa2a0a10cc2190ab915a631986bf1d5d15763a4815a8ab314fc2d580f8801300245d2441f8012107a297c0090d1d149600489068a4300244ab451f8012257a28dc0091065146600488fa8a2b0024422450d8012214a26ec0090ed512c6004886289430024358449380121f52237c0092129091e004824681b7002406d446380121f3221ec0090f1d0d66004865885bf00243c6415f8012057a15dc00912fd0966004874e8487002435942378012173210bc0090afd0816004856883a700242ae41d1801215620d5c0090a490556004852082a7002428c4151801211ba0a7c009096104ce004849281db002407640f98012128200fc009003d012e0258ec2803713bc70040179ca236946cb4011898e239a004c01b03e2002409989368013004400b8009003607a40f7882f01cb139c3124017803607bc465401184b2002600d816d01f207bc00d830f0dc6006c09988bf0a361454286800902a6004428f8155002e1f9408e884f040a068c2f380e5025e20d449489370a1a147c33b814f0b863644696900519d103e649e816d003607a409981d10036073428d85150a1a05442f380f90316063444381ab009a261c5e28be7172e2f8c1b6852f00823bd430a860717d506ae1378869042e047428685150a3e05540d182c7035605440a99101060a1dd44e188be835705440a9882f2202074a07cc13303a2) (ReplayFast.packedGroup 6 0xcb436f84e5091211fc2ed8fdf0f6a13e43b887fb10061c1414f83f711ca23ac8b68617201a23c21fbc29f0f360cbc196810505e23f7c40184e50e0a12fc36f847f0f1e1cdc7a887b508ea176c27c87710ff6182c30b900d07ee13748b6896087ef0bc408284bf0f1e1cdc7a8847f0f3612241fb89190cd621f2305c959111224144a3866b14c90a7e3cd832f065a04141788fdf100613943818681097e1b7c244878f0e6e3d442ed83130ee21fec309860b0c8636cc14f801d05223f440fc882a8f370cbc196810505e23f7c3da83308c17041417884bf09121e3c39b8f510bb61b5436982910b3621c22edc10509ca0bc425f832f065a3f7c3da84f90f1e1cdc2ed860b08ea122c7a884891192233c43788bb0cd629941fe88bc8bb70414178832f065a3f7c3c787370eee0b3417c8319022e36621eac2f1020a12fc194832d0b6e176c1ea414f89ae053c37b47958cd644623c7c2f1020a12fc197832d0dbe139424c43d5907a02242eb83d50e65107e5ae841f0baa172c3bec69b0d2203e2361c2f1065e0cb4361474f8992022417b91948e931b8c387901b05561c6615d84b50e2b16ac6fa46ff8bbe1bfa33bc2f521a10bc6082881505e211fc48c432b93860cac3ba460b88fe23121fdc42b1f1e159c1fd44dd88fe11d44a143fb85de10ac21e82050b521372049c5190a3e222c18785670c1502360468093003d0bc633b82f11f9224e2190c329065a12ec1fd832120991bf68dc83ea8cef122c499466788fe122c4a6465788fe11d44aa894b12850bc6178810b028e122c49f893308ea252c4904587859e422a178c4751242122423f848b09ca12f436e832f065a0bc477e84f885e3246420e83f505e224cc47083fd11f20fdc1a2886d0cae199c2c3876a8c47468c0a3407580ea3e3a2a0cf8f1f8a172c0a785ff12a1115e26f841d0ce2038c22243f791f2246453288e0879b25844a588d286ab17fc215432b82d62ec2124c7a704910bc6202892a820b042c492403985de137c01c886b007a3a1c1aa854102090a7e45d88eb11b2468c478410b8dfa042c46082f1027e24fc0998939053e248427a868109d61b74197832b065a03d422b87a10e2a132c40a42f1853e042c17883cd117611e446443cd8e920f341fb829f05e219dc311878f11c919de14f82f1106a23ba311d16d0c46132c49c46238dbe0a7c197832d09da1c5439d8305205e24821fbc47b053e0bc447486bb10690f3e054902885f70bec0798846879b042c460429f8216230409f874f10260f34311881509921e6c2648329065e0cb404283cf0f3a1e6439b9027053e0fdc276898487ef04cc41b43cd90261d3c17883cd07ee19dc47881331f5a23d42db86df09da1c6233bc4c906520cbc1968085079e1e743cc8737204e0a7c33b84ed091a25ec09989808cef0cbc19684c9065202141e787990f3a1cdc813829f06d2252c276877d13090f36409874f05e2204433b83cd104a1234241882122da20621e6c329065e0cb436e84c7079a1e543c984ed104e12344a5882090271d3c1788812906f3eb42db88370dbe13b438c8814906f0ca4196882712ea13247b483cd1f1620f2311c2f10c46204e1fc88e08c4704cc1e18623127220543cdc329065a2212076c2e30b9e03b23b5c3bb01f11d3e27782f1027e1d3c68882f10f3613f427782f1009a10743b580d1022e38141ec84b5202e2f2a3b5c83b091a04fc2778933083a0cbc196894b22da204c4c288270dba1dac361cdb909961b0a409d04f12721cb46dc88148e9f2364409848d0906242c47e894b083a45b448a890f0c461b7c2768305209e20b4396810d1b7119de2db85c11f5a2092311c74f104a132448744698fe61cbc6dc888d1b65042e17888e1091a042a135c4ef1d51042e13582f111c2042c47c903d09de11e4490426b92560c4c4998141023a11a445082f104d623840348479098224fc179892101e63eec187884710a11306276801688d31a6449f82f921f6214423488c302c620dc0af887c88d31dd46d18d9d171e409407786810a3909ae20188e082170bc41e1810b04d6130420984d3178d0f761b183650a0a000c1a8426b821609ac72984f10dc60f0c17884c1023a134c27f8845083a12d431183dd0bfe3904006801508d10f76371811d09a613c420e84b51ca600ec4a8870f08561a8415583dd01c6038406e86770a0e0f04006846981fe386423446778cee207e1a884328c473f147c7866d0b96188c28c803a89830bc4260426b85e209ac470878f890611e44a1452f9c8a3cc48d544c191c2130440a426b924209ac49c86dd098e0bdc27580f5105909ae085852f0f1d042e49f8849103e09ac42284cd02160f0c17884ff16fa1eec2518959111244444b5866316ba46d46958444909321141358f6905e223841fc8848903f212c178810b11d609ac42284c1103e3f244b582f1091a23aa425c3f504d621141788f69109323842608837010e20543dd83291f923e3c2db893307a21e7438f914710f909ae18982f102822384422893f1272123423c8933059e09ac3b08fdb058622a2135c6dd10fa13b413d826a906b11e4246895a8f1b0d3c1a680031e251bf6178848311c113061fc8834858f141c1e041ab89a604742778fc51f1e14fc2e58519007617fc0e981ab0c6e01d41e0877310d509ae197832d098e)) (q (ReplayFast.packedGroup 6 0x1b7606b827b0eb51a56104826c8123024400f468d859a0b244cc4653a2ee143480082df0d2a468206ec42101b918ee04385c5036516fe31d80cd084d15d62ba85bf0c3d15b62b686b88c7f12d431f84268a3f0be428f452d85ea14b2327c8ed1491171e2019106837f000428141b7836e06fc16245bb8b76021c042898c8b7727fc04189aa8667139c39088ec8493034c169887e83ab092409a86810e7e368c01d87630eea17c40ea424985ee09d407981350e7e1cf46d187630eda1dd4124425d85ee097217dc2fb16a50c3627682f70022131c16788e71b960c6c2e385bb0eea36747c28fa10aa618cc36e42fb8ca60c3417d80190dde2814199864f05ee270c3ba877716aa1fcc38782f10f1d0cce199864f83e22d3a199c6bb05ee270c3ba87130eee1cbc83089af16aa1fcc6ce85c30ebe17cc2fa870f09da005c812891d1cce3f6c3198a950d1a193c19946ef859e281484587770e5e1bbc83089ae8ddf229c5a782cf140a422c3bb87f30dee1d6418786e30dde1d7c3b8878f96a225c454a4771823a0b9c8408203058a01fc0ca87e68ddf0b3c502908b0eee1fcc2e186ef22c91bde4538699169e170c37b475f8b862d0426191648e9f16942a986330b8e1b762fc87d30db91d0e140827b15451c4e6ce87128ca707a418645658ca61f8c2b247139f422d52387cda30d151bde17b88e70ddf124433fc01715750cce3d68564861b0c3417d801914920ccc19b8b54866718941998b03091a2d42199ce2b0eea368c33f430d80320bec1868b2520d62812082c10506651b7608287a88a070414281466d820a39722b2c1050f551516082871280030414000430d862620742b280b1149238ac3ba8da3135e02a43368545061a3c9c18686e31c561dd408e82eb16a202a43af8281196206547474657850209d4564462b84ea402a2f2c40f178d15965248e2b0eea368c33686990bb6151225fc2cf015241f217dc5e50c560bec0f9865700320bec4d788b903f2176c2a2873b0e5e418450242fb85f607ac25f42fb8cae26bc00c82fb01621b7426784f1177a13d41eb90150a0e15940588f530b46176c65e8cc7064e0b841be8b1685f70bec05886dd816605a42ed8cca8a8b2e345aa42fb89e2151431282fb1e4a1cb4361cda30cd90bee2a2808303ea28444e089d705f627ba32bc1fb0cad1a2e5aa90e5157519fe27885450cdb176c5248abb060241b2333c5c12229195e4d78b251f3e2d3a315c5e5028118962678409178d182e034912c8bcb006409f8ae48bb702a452445bd9b9e2e322c3c3ab0ad6421217dc06908060bea298c3450bc914b61798a288a3f0bd452f44dd8b92021c3fc87fb0f321ebc49a83d283ab43540ea44bf935e2d3c82e8a04803300640a344b184ea4222243c68b0ddd0fde08282d9060a12f427c8e3d0f661ed46ce87f3204a466437886330aa614b42de87be87ab0b3c5e0432d84063d7211ec283065900665a681ef03f60f545a983f7064e07d411e80191a2508f627386750c4a270200cc6dd14b6284447680a906020b640cb873f0ec607542f880190cfe08e40588ac701e608f464843f794be19d45c243d5969a0fdc24381eb07aa12c43d98da31f362922258c4bd09ca13e424cc405169d121e0fc83f7969a07ec0f784e507aa0fdc3128b4e87ef270487d8a1087ab297487d8b82843f03cc564405d843e017427143cd8d2a00ea1e4c2ed09610cbe54b8e5082bb0b940ae8203118d0cb616e82031eba0a7a178c203050a4112158c2cf054b3d1c6cd853081bb037459b429f8e76200c8128b8f0d0203bc10f410b859a438a082c10509ce0bc425f832f065a042c1e486dd05b612643b887370ff636cc70b82a509ba2312085c10b0dba0f22085c10b05e20cb41978105097e139c3b887fb053e0ac43218db312710a7e178810509ce12fc196832f09321cdc14f810b01a21b0c6cc847509160f344bd42b185e2041425f84e7065a0cbc24c874302160ac416682d305b6234c44891191ca222d2158c2b105e20cb41978105097e139c3b887fb0b6e40341e4c10b12710ac61788105097e139c196832f09321cdc095807f231218ac3da84f907ea1dc43fd810b1c620ac4806893885630bc408284bf09ce0cb419784990e6e04ac31587b509f2042c1e4890f054a22f415882fd113644647f0887485630bc408284bf09ce0cb419784990e6e04a4086882c854b0bc4196832f020a12fc27384990e3e161a14fc10b020a139c14f82f1097e0cbc19689850dba0b6c36184990ee218ac06887370ff61ed40958db30de213e403f90d70c86385c2db83f5122a3dc44aa410b87ee042c20e84d7054a13cc1908feb05621bec32d8329111625443a443298a2a146c23342b189e60aac158870f1fca147a190c4f3083a135c37086f71bea19b415582b10a3e3f8c38742a582161eec26b83f7020a139c14f82f1112a176c4c0848711ea0a940688fdd122a0c847d38df511ae0bb413e874f10790c8614f81050b6e0f541908974854b0bc414f87bb112a0b4c26b8105097e0ca4197832d02521cb439787930eee0a945e98bb3223a10fc86188d68bb70bc414f810b0f76225416983f7020a45b455988d701a20bdc8df41458a860d32085c2f10246042c0a284dd853e041432b866687ef041423a8920853f04142458933060a041417884bf065e) (ReplayFast.packedGroup 6 0x4141e8438189760e045af45b38b660b121c0ca4f07022d9a26fccd70a42137c687450f883a143a114c4c70ccd08061698200844308a411042e585ca1782347c3070d1d0bfe1a2897c84370bfc10d44a187363482138c30b0941073e13881ce8e4b14a4392482d859a223a231c2f71281086e07b821a867b0e246f5433b88560d542fe8462837f0cf419d81be9057394c55a4827859639a2412ca1d0b822882410c5f715d10efe320866901f106961df81a48d4b1a9410540c7818e33ea40cc0a9149d20562458b668fcf1b8c704471189e61c42067c5091bc501be20e87e7019e01ba3f3c0330062110a067c05300aa3d7a045c08b025a03ec06740999d4202643f3481381522942408c0a914a51fee233846a8fcf452407f47e387560ecc3eec0332321119e78f84668fab141472447d3852a43123dfc3a50f5f303473847ab9cfa39323d4c77d0db11e9e24e86711eae119a3d0c1f519ad18de31b905682e305c407e844a84030804069915c8f3b0e541c48c2e8e470bdc3ce446388c61c8a3ced00b11d91e6e20e8d168f271004568478f875600cc1d94771893a41922b0c56b0ac20eca3afc51911151d6e20e846700be3aa23a1c48b16791c8e34b86d30b361c8a38ac56308d90aee38a82ba8e4710742798697174e222c6e084668e4302a4518450f85da127421186fb0a1e37d2389cd7b0c2a35f2387c11f140d1bfe17686610dfd1bde371819b11e51b0e17b919a8d5f139c5ff468d8152291a344cc75188e02d4661467b880a100458340e78d12039c33d8aae807f064c01f83b08d13039c344468b81fa03ec00f4689850209ec53a467f84ea2b0233dc27f14dd19c624e8f1481cf09e407345e1857a41622e9c5e10ba603e21dec3bd02a9195e2958f008c9f10141fe8b268c731b4c11386d8844315ec110460588022c322ddc48908fe2c4a2c6c3fd165914b667d811118551496211846a8a3f34040888c48839710041fe8af6833f067c0e54091802a10947a0408b81160242287c5df0cf5140e245847f16f10c5625c83148933122c23f8b46862b12ec59a42f386c20eb20e1c4f70102050a0a7c5170a1e1aba076c00f000603aa040c00103f60202063c10919bd020600081ef05f6031c435813f02da01fc04085db017e1c8c6d1864e818f00040f780010646176c05880c702d243e2063c1c3018e02c42ed812d000204fc17d84df05c6149486184a501da053c21f83eb082e2d44193858d05c103b67d380ed1d9e1c2a063c2fb09be047400082e30dc245b486f8fa7001242e42f18fc50b9e031c0758005066a069c16286390516085c0b78268838702c42ed8001027e020420a8cc4818f00540638f2c829f2db450c8b7e810312645a6400185f60004417814105f6051c0008f6905de3e3c7e285b70b962b940a781c301010a8613e875a8103190c15087430102091c17b8b55140a40ec3ba8da31b3a1c4c2f8868b171a2e3c81280a30bb603bc34090ee854319c45a0848516a1070e17d80011f1e0bec4588146829f2b940a3800105f63f243658fc50c863e3c2db8f6901030bdc5028a9504f640ec5928b410eee021c032c0d71f1900065a78ae50002051c17d806501020bdc2f181fd029e26bc1668b51140a2d5418d88e30eea12446d18d9d0e2604ec09c8f850be2028c07786810d1241fc55d414f85f61b2c34689af05f628140a78b411fe60abc15582f716aa0c6c4718775092236748808f8502fa05e4837414f85ee23da040c06515ca00040a382fb09e2178c4d781fd03863ecc30280810be2180c41f814f0fba1dea0e1cae500ca000417d85e3135e20fc3bb872f140a40e45a0408187ea2f5a032cae505f6051c032800101022d5417b81c316a21bdc14087751b46367438787130be205a483d8b8f204a028c07787d48387178c17d40818d962d54177843d0a1e178c85c82f709a2020420484ff09c2281454a82cb21f636ac33f827b159a2924051821702e625042f88b5681033f2458184831681019617d82ef0002051c22485e303f900065a78141164a02040328ae516aa2d4417b891d0001020617d82ef15ca01940a384491f8a1ac47c780b10bb6459c4358b590cae32c2032cb4f05f6051c572808100ca2c94365868d0a5a0a8c15082f913722a9486580d304f61ccc398875d0ed218ec8b58a170c863db2032c2fb028e2b94040869903862adc17980648387051c17d8ae50102140c26886530d321b2c346851f0d321a340e183150eee1cbc86589ae8a3f0a8c179899d13ae432c85a863a8a07140c592851f0a5b43444d745038d321b2c296868d0386140a040cb2515ca0bec0a382ef010211247c785b71f923f1432a86610c86047436586e107fe0bdc5aa8b41152a13b406b82c904f6058c33f87ff1b5625043ba8777061617c405180ef1b3a1d9c812916b0d0207fc6ec81730345020659282fb028e176c0588fc900723e3c26883ff0101140e18a86c30ee9070e13a827b14e5020635d8cb5198a07f420981a90a1a070c1b685890a92327466385351c4a0562032c6cb152226ac1668baf01a609ec2628315165e1ddc331872f1eda16ec092400189da0ffc140903320f61dd43bd80a7014a368c6ce87270e362e3c38290250aea03c42fa85f30d06140c00080650102030a12cd17704b11bde4e182990502284a377c28112a5))))) (q (q (q (ReplayFast.packedGroup 6 0x1fcc00e8271038612240a184bd0916282c8cc86b31611070e687886701ca09c420288ed0e761fcc0e1847f08ea1e840408b49097a0f54199849908022b8c4428b01152601140e58ab8880b006423f8b4a84e309c431180e590de121c52684f7060a121c3d0850310ca1014357881301ca26fa281c503090e335c8b685b28a07121c43344f7890e12e600c8a52890f13dc87d8487097a2d844768741100a13dc87d848709723e8454c86fb091620848b68b5e897312e45a2448791da13dc87d873b0fe609c419983f50a0611d42dd885f16c219ec16a84868b7716ec33d848b14ca198c43b45bb9a2645b40004503a1f61aa227bc4f700322d8a27bc271003221b433a84b908ea13dc2818aa089ef00645b4801909ee051c8b688148a0712e400c8b7b16de16ec28186fb15e60a5400444db8bee20da197c68b08d50c26077851c83cb03d40004171861e1b8c35581e50e21006666b81ef0031050e2458b648033006413884f70286136c279817080330cbc1848019038607ec32784bd10da122c553464f89162aa2184c7a106120cbe4a5864e8613343c18481711ca63e7427985f10e1a1a0424584e70eca0cbc516476589ce1d9419789d8877b166c2058531068a03741d58055011a39541de90668ecb23b405483010ec904de05f8f3b026d1d2602981008e473e5c56046fb859209ec39142679f760ad420f82ab0d2e10ac28d86710cc21bea0b7c26704d20ab40b7843c8e130d2484241d183a23df2328c82115dd0aee25282ba8bf30ffc32841ab8bb206aa0dbc57b036d162617b8880883f1a4420f41c3841e216a0cec20f0385023e047819c87ef13b41fb4329865237d224fc49b0f4d0aee24f82ba8123047c04842198e921c22014c0290431002617180092172391c2e785890f51083610681a28b4f170c59f43b98b4e17e41dc87d6910b273c7c18a0291030c141808a3290fb277c2e089e48b2314142c84825904a280243bc40516bd08ae1158f0e90eb34042298d828c4713dc31148718046056a437c4f7028e083c0f7885a90d334042288d6c8cff12747b741a1850219fa03ec1a100f9142628485050d71216e23a81c282ef138c0bb822e88af0c9c67d41c388ae070a3b0d039141d17f642d89b088af335c00c81fb08ae13dc0a185fd0ec221a443686a88bfb02c400e84f70932038c5a1867b082e02a4662445789ee050c22b801d224212621e2c3c51275163e143913086ab190434b8355085617f41df80f90b1e1b4a436c405066521a625e84b91691006651285b309ee09c4890801909ee050c3b0886788fe291a432c4bd14a1218e356816f09c521862888f6a90bf101454c40c7981a031a42ec401150116462c890a884670a3c119485b96be2d1487a8b6090af0dac36c48558b0e1b4a429d083039239523b5cb45234a280a0cec19d00f90ade34982b68d5311fc5a245ada17e16b2351c6a90d4607443b5482985ee132c8d2476b87da38c41a5876a8f3b214c3ce882890a70e0c1c7839118612146620837d1871213e01e83509097426c8c8484980be0402423cee71dc219f2422c4c71145001e00386788113065c16b8088907b10743f3483b883a22ba41bc0f51c691d963b28e928ca704e46d187751385079616281e504d9125e3ba84971c19183613d8dc702c5180e140860c837b06f4799451b88da19c428d8df484b30c3c329849b1f661c3430182588977107425d483585da0c842e88246905f170463d482b8c9a0a822ffc4cd0889150616d886683a7074c6fa43cd8bfe0f320d5c541035520a66ab838b18810f1e69e8c71078e350a3dac64310511bde08e82eb0ded1d0e34b803a8a6703bc135401988ea006210cc5330431199e8c08da10201193e23a82fa8c5b17d44c980d7135117d606980d5151d17864028741015516362db8f908a4345b417d432d850e0cb226fc66b0db50d661429116862b0a0c76e427188ea00740e142218c1e012a0b8c4750101037e34f830b023a0b9c14382710406190418a817114ce03e407d835904c2037c00f823103420882258c2f70961137616588768977135c7f58320896f17141658b8b0546022220fc42320050e064a58146803b007427b81ef028d0cc61858e6e862b0a1c78b43038b922e42044c5d701124432022c3030dbe2af200ec045148a007425e804519ae0cc41c08315096e107c2908742883f12f42458b3a87fb12ec5954381a1f62c9a198ccd7008a007425e84b916462cac20f87bb01622ca454680a904fe0c9c65841cb8d3e0cc200ec04519ae00743278332803b00741fe858d12960e0200ec3330152072c7aa848b0d022ca4193801c862b252c18a916d167d12ee8b68b2287fb139c27c87b3165a368c728882a8703122c594433185160072022c3fd0f42011425d8cd7070217844a5833114da137c26e89c8866301143d0838106621ed43f989bf0f8229422f0c3810b67122c52744e589122c8226fca6d0f822722063c0c7185510562d983c0808b0ff466b804522da12ec23f8333148d011627b8d0f1f1e1054022438189760cca022ccd709be1e846878f8f0bc207ec0588cc50976139427c87b50f2e1d643d98d9d1b4602cc1c086591afe3e6c02245e1816213dc4088cc5082b18b420a4105810a021c4c540458be617d45c78b8d204a02944df804501e21a0c04385c50362) (q (ReplayFast.packedGroup 6 0x3db437f82ed080240040f582590c862b743d38473171a2e3c5588ad5014603bc34e81730a3637622f9ca7f01b22be22eac6cb1501161609f855c837f27bc89d89f4803b0c4c5868001003a06fa125c9cd05e226f20dfc58504ea2ac4182902f0e8220147b18da30eea230c584824b21f606fc2e5c9cd03d2288a0dfc1bf0d962902125c5cb049607dc58e424b8286178c12545cb93e627d40a189f68b0b0c14769902e865b04fc4d1410b8e76368c196877502162ac224ecb1f014e2bfa1e6c49d236508162778902828707ec0a141bd813a125c63541a7820a26a404189fc828705042c287a11ed21b2c2ec8f8f1f8a08147e4813f0b9619541e681f105de04743708311037a21ac3b981a7028506f68c081bc8b0b17cc2ea85cb042e1a0c102858509151a0e0fd81408c0b18146fa45f38be61816268911e8be73e9c7c781408a5f212c84244978eca26220a4cf8f0df233640a4424b964e2c1c053c0a705ee004458541bf823a184c06f828702be09c424b40a78fb2029c30982f721a2268c21387d9014e06fc365861306262a2c28580f181e200020dfd0fb05ee43444d182ef023a029c370861309822ac40df827b00321b2c511824b03d218120dfc2f706260a643ba8da3205e00040a380f18826401a053c61302da2c2442c831305ee43444d1828105321dd46d1902f000236741ff801108262c3458588dd16fa13b45c68b8f1f0a3e84177852f1602029c05280f10d0a1a0c2f981be90b30bdc86889a300222144187884190822c2a428cb0902da0a0451b8837862620a64a9881f09d60002125c4ed07fe0bdc16585c5118609c46d587ff0eee028c2f887590496065431d47b7937a3da452046778cee28da314c3cd09e2180434c8ab109a608145e3842b0f6e0754520442b8c5210aa3dbc699156209d404082cf0f6d109e06488210d322ac413a8a371f7a02040f48dc90f6d03262698bc7023a1a6427886e30d963f147e48f8f0caa104c1ed83e5096a21ac06480ed084e03fc133482596162c1c41489ea889703bc079844b1561208e7298ab0903f394c40f48218d32207e0ea8ab0862f13a418b48158fee1d6c71447db823a080c17391712101125e34c849713f11f3e189800105ee0b3c857918e837f06fc6ae4431886200a21a7c35121a60d3a362c7cf0d891f66309816c862b0b7418a47d789960b3418d8dcb0eee190c3978fd912351ece7ec87948f53016c669407b80f60b123d3cdef04011e868b0816c834710140d14793a20602aa3b2c1a9020a020c4d045a98b523fc430847138dca207a388c5571df51bee369818d0da91b96219803d23511abe628861518a51946147822e8c13194438986170c32361a2eec5dd0c111aa614289668a07040c69285028d4f33dc0888c268d171a2c1c8838f06ee30ea345c851072a0dfc6b346758cea2c9a33dcfe501250f7e3f683de8ceb2cb42fb8a448ca3363c6c4861b1afd027e04f86511465112e145869f0895198e88783b0862f0a0434382f9062d193e20e842501d5112e3a9844a8c572df48e4865b083a13bc2688fa70dc212d41ed85590d5a1fdc1af841281b70b3c405846301b61dda311c2930db1182e4f58b0b12e22a02302c2f1139d17363658fc901d5171e20489788b770bdc6d444db8c563e5a24bca09092e05943658a1509b643fc17889da89b705943658a1509b6271a24bc3130002007689c801d0ee906ee0dd82c4839f03cc4118497039d16ce16c90a4863b030c18e81248a1b0ffc892400983f605b40f785b314a207bc099800914a616ec0f78a45010e14341ff813f131e175c39687331b461c9c5c784778222030a0b4cfad0b9e472429f82e3087a1df43e9400983de07ec2dd850d001204fc4c740098266294c0418fad0b6e04cc18284ed0012293c2e68a37080611dc2e387ff02d21f643ed8da31b3a1cbc5c78703207203bc340826b148d173620484d109fe13bc89d8a4880133eb42e791c90a7e0a543658663144a291c06c872d0e66368c3938b8f0c1628dc0048a27042e37b22ddc1f503de26fa2d9c1ef03ea26fc28681ef027e41744c745a78a0a2982299c7bb153114360f781fb1499140e4418119022e301a181c825060617142d3430386062ce210ecffb1795036e2488f6480ef047406d807704390e9e1d3803306a5006600c85cc89f3006442c448f8032123a27bc01915ad101e00c840689cf006458d44e580322c1225ec019147912e600c89f089330b5c43f448b851a1b620eac27501e60bdc05481d489130c14276846910061cec81281390d0214ca243c051212d0cbe355832e88ff1a9c71d42f3868a2d0c0628e0f221e0bca23ac74109da4502202c6e50dce03e2200c4d10a190fde8818b8e87ab0d8c7a985630db1072e00c81ca82db00640b6433389864692195c0870b8a06c2138c2f90655072e7ad816c82cb00640b241c385ea402c83b419d8bee2d820a1cf372319039634f90c8813f2084518404599a60eaa00ecda30155006666b81ef1a1e09c40e180e50c2600643d084750102007402285b3077a29444df884d146e10041fb40458972006613881c309ce039423a819d0f42020400e88ed0e76368c3f987b302860ef400c81cb097a0f5419984010f2621744f58045013e2ac4321832722b5072e2448b0a8033006430284f9097a13920a1c8ed0e76) (ReplayFast.packedGroup 6 0xbc58680012376463c6d1877520761edc8c7873f0ec643c427882f7015207540e18ab1053a43a4009402f85ee2c2414080a7003a06fc0d58a4315fe03c4590802f13f20b2c04388270ef61d742c68f8e81e32c2487886e9098e03c43da8f7883570a0405390f10356394c40f8ab1148203cc40b80db0f6a28e20ffc15d014e00744288b1e837f007458680a721e206ac40f8a351482211451141af9ca600020cdc0a70cee2bda0aec7e5014a029c0cd815d147d066e052882121e1057631490f081e3029c00e8a4316422c4c17a8808814f43c405288a7014e06a407886e902ba20944d1415d81e2029c17b82cb06260574000819b09b62ac20cdc0a521e21a648dd8b0882bb03c405282f71f7a2c244048b0105ee029c07880a521e23ef458489c30eee1fcc3ac86e9114e06a418786e305962c1c40d85c30c1603cc3ed8ab081e3029418790f110821f92053c9eb21e2029445380a713462c1c878830f07922c2c17b82cf00220c6c3ba87771b461d9c57b86f705d60474878830f09e2066c189909f012a03c452c82e5231e174c23f800081e303440ff90f109e203c458486990c7a1c32078c28101e2192c54040f1a2d62a02053d0f1014a0c3c1e480a70f9e2c2a053d0f1107e1ddc0788469014d03c68788fbd16121ddc3f980a7205a2c02053c30f07922c2a052c01d161900be00e90f10bc63da424e401d805e007481288070e3e230c4f5402fa1e21a0401780f1003a372405382f909da0cdc0ae906b22721dd43bb8a371b46367404582c3171a2e3c38284ef1562028c05280ef0be2154c6ec83b904d6384c5808471083224ea0aec01d13d500be0788b0a803b03c4585815d059e43c401789a3037e0bac08e804d035e06a405384ed125a12c400e8ab109de40f412c41bf805e268c17c815d17522ac410182850d523d8407186431b96130c2638af882bb06bc0d483370b9500be0fb815d156200bc58481af014e0be43eb8a98805f132c17c90f1062609dc158882d005e32bc274864301a200048d48b0082bb07dc0d780a715320a140ae41af81e22c2c5ec82c921e22c04085c2f902c61dd46ce827b062613b42859025035e118a00ec2cf0626000418b8b0905f21c04878902f021600744d140f1837e0b344d190f1023a0b2416586e1014e13b415480f104e22c243778ab104b23da4125425993e62a643c58a3e837f029c58390f11ed206fc07884d10dc209641748df50b6e0be44f58af709da09c449688c3010e2e2c5588a370eee268c101830b0eb2047484e4259a1e23da40df80f116120af47e28f8f0c8616dc54089eb15ee09640438b0101ae0a8215ec4971502268c17c827d10e62bda0dfc833037d0aa62ec81bf960e029e05382a90bc627ac17c89c30eea36746d184ed21f643948398139204a3e8451b81bf15610aa65858ba9156244e43ba8d9d1b460be4276833720e604e48128fa1146e06fe051880e814f0af40538afd059e0aa489c87751b460be43e784ed037e0cdc09c869f061228d215ed0f101e206fe5848271156206fc30180a7146906fe0f481be84e33dd458441bf89da0be418582f102d609c40df87751b4636748808139204a0af4873427184de09f413889cc85530b0c5584259a1e203c400c42118422362c3608d9484231b1c35f8d8c83db1b5431b86d8837f3fbc8a382cb1399065e4e68f691531022e0558b02803308440458019032e13b40df84ef083a413c39681ec8423022c00c8197161606fc244832c83db1eec09f89a309923d444e681eb1ed2288c2fc8a98837f2c2489d82fb037e3da40f58b1521f628ea045cb0901163dd4558408b961200640cb81cb0fe21dd40f6808b228e277487d8ad91ed243ac56d408b89da02a47aa86810d0e0004277875b0dde29dc4ee8141011642020f6cb090032065c0e5877503da28bc33b89bd0d86268c51180e30d5107b60cb81ed05e2172a0f6c019032e2c240e58775228e07a44ee41cb89da0c146d18d9d171e1c0c8ce81af81de1a0413580008033065c2768b09097200640d784f702da0b2449681ed097906be00c84ed035e139c26387b10fe2368c85e81eb097906be26b81ca832f13b458481970e761ddc0d78019228e42f400484f6835f065c39d8b8f01de200c276830516124674381868104d6000485e81ef1475065e1e1872f0bae268c58487f30f8209646d18775063206a42008019228e021c27b827f12c62ac40d7886b1b4200641688759060a1b7c14481ef097a1adc0548197055206b41088c82835f2c2439785d713460f0c12c8da30eea100400c914709ee258c558827f010e04b420881af051231ba200c72f0bae268c09f8b0904b2368c3ba84dd15a10c6618284e7027e270c56d425984b21fcc3e08b0a84b31cbc2eb89a309ca0bbc3708b8f01de136408e80ab21ca020455884ef083a09ac3568718837b17141ff861c82e702a41809077026a0bec079882281e30be418985d5059209ec18c87751b46050c81780f08253268c365855d01d205cc5698a8315f204cc16984c9162604a4182872d234e368c20081eb037905ce4d1817304b22b4406c872d1b46050c7d681330b6e11cc200844b963e290c7a68afe88033e6c5c7844b147509663658143153229dc53f8a2302662a2c27685f882e71b2c0b981ef14ed05ce4d184c509a203643968da3037a))) (q (q (ReplayFast.packedGroup 6 0x1a5c0df80130b421b4c0d68846837f0e0427981b709a613fc1b68412836f252c0a041ad87023eec15c8fbd0e8613cc34b833b099a1fdc20e8ee10cf506ae1c18012830f061c0b2419b86ce3c7c053c0a70d4d065e754841d08cd061e27986970d32061c0cb849f09fd065e34b81870c720d542d087431f760aac15a8fbd09e61b8c20984cf1dc2190414986230b161b5431080f90cd63bdc2d783f10e1e3bbc76a41879f760aac15a86970526188c0c3822e82e7120c009416f80023e9c17d413d827a3e820b4c6910a4905761fb830282af17147d440c5882a12d2034c06910ae055c36d406980a6031407f8e8b051a44c2003c0c50b42001c14a813f1f56137c8094007800e01a40abc3b1011210247434069818a0dac02f86d9051603fa003c6db05160a4409f80e9000e133441d406180d2004a00dc56f00c2006a045cec7011644a462e41519906043464841298bee26da093ca4f0bee2d9a053c119014d041e6a0811719c503663ce83b50025029e0898c10814b13440b240978af6387c2a383d91455022e05c80b717e102261d9868b0025015e02f8cd2806f0ebc4a28012803b11f400940198d4640fa009c01d09ca015c099808922da004c7b485e304960062009c0a71346004c27280571f5a16dc0838097026600dc04589cd23460da44f4409785ae020c7e68f9109222dc43ab408b93e643ec4fc408989ca015c01b8013014e268c2c28127093217cc2f189ed01b2273200ccb09161a006423d8afa80af00dc5408013014e268c81b8b0a806f00dc00984e5014e268c02b813301122c4c06a9039024e27e42f18afe811313942688a55161212142728013014e268c0448af90bae27b47b481eb162243ec51c408989ca134452a8b09239219747d685dd1eea44ec5588863161d015e01b80a71346004c5859047160100de16e805704060a0c01b866b00e71b6c0c38230806f022c02b87bb0026029c4d1803700e60c5201bcb0900ae1eec0458013014e268c01b808900e7034424c80a4806f15ec01b81c1012e0484039868e8113015c88c865f05ba0a0c101826101161eec27280a7134602245908129010627dc0f581f9148243ec58e41298116015c3dd8b21060a3e4c2bd81570506080c18380a7134604a44fb82d717321a3c0ca81ad0b5a1d5a094cb99036d02960fa89f68117015c141820305ba004c05389a31b721ecc0688b0922320c54130865f047a1394586808987ae0b7c0c381e3203a0b8202bc0a71346004c02b80d11b721eec585405795620bf4272808b00ae1eec17d8f970e8220140448b0d1ec62c2202bc08b09ca46a432f866b099a107422191a909de2df4052812921fa44ac2b58f5f1d420d3c81e83d90fd6013451582b905822fa40f3805682532df4266841d088613bc135875b1d4203fc1a7811f07b2013451540a589de376c40a408b89ca133427884f507ae022404591a916fa1074350806f0ce6110c28c815107c602c48848fe4811713d416e8ebd0cbe081c1194089899a19ac14887951b621b6c11a81890a05004e0f784e5011604cc397812902862c2400987bb014a12145894013811604a48d1861309ca3eb42db8013014e268c5118197011229fa094c4e5011604cc009872d1b4604a45458f9b144504a6272808b09a229545848fad0b6e04cc39780a7134604a4052844a825313940458fad0b6e04cc399875d014e268c2f1812905ae057452180831f210576272808b09a22954584872f014904a6272808b09a2295458481330e5e02944fc408b96161cdc3fe80a7134636cc3968da301160bec83b810783de28da045c64309ca05741eb812901162c240538b7d1ca610cc8d486e51562041c13c80f30d8e3514682828f0cf10576586815d0252022c58480130e5a368c39784e5014e268c0558489014a2a120aec15d164104a609481690e5a368c0b981ef147105a605389a31616022c7a58b088253022c58480130e5e029c4d1812902ba43d40528a8282bb022c58480130e5e02945444129814e268c1598b20811713943968da302521cb46d182fb1296022c0ae8ab081170a2c34f86d9011605f4271408b8d3e252c27280130e5a368c5458b8f01de09ac0d540138e5a368c27281690116004c17d81299f2e02ac55886991619004e04581690e5a368c2728133161a45b417180a700262e3c0778d2502520c1c145843d0d3a05ba045c16909ca2c240df819b02662c343968da3011506fe39b87fd014e37444d1419b88f62c620b4c0a713461cc43b481691562066c584820109ca190c32591c91615066e4a5816903362ac20b4c4e509de07ec10781c305161a7c36a86d90a7207fc26781bf095612bc20e816922b107fe1458307041e07fc145869f0ea507fe34f86d90daa14e435281ff0497104c5be41ff814e004c094867c8387083c05381c301d213942c28b0904fe0a2466f41c3883a394c27284ef0e5a413c58641bf85161a7c3fd86d8835713bc145869f08d606d433884af03d9066e3968da302bb439458640f1a2964542052cf750149029e00e813f09c9029614f8ab0805f1074778401d95a2004e00e8b0d0fca004c30990f1084e2c24140802f106e43c2017c0a7146d004e05390f10026029401788b9147d00be18990f102ba029458482811051004e0ae8b09062643c40cd89a30502029c00e82f703fe) (ReplayFast.packedGroup 6 0x1e820a9c1530f41112e73f87a0887b3a643d0413382661e821ebc3d70f4110de27787a0885713343d0442789e21e82206c40d0f41102620487a0883f13fc3d0441989fa1e8220bc4fb0f41105626987a0882313443d0440f899e1e82205c4ed16a9101e5be87a08807100c2f341d18f4240f420681d0880714dc29f86d688033b6c06343fb8a5a046479143ed87da444c60b43ed822a044466843c1890e39da1d8c05519a500761d8801c874f114c0868c0a872b39ac87943858f42134c08e83db1e850d7667d84511a7d0d0e3358a62867701042d1420b8d26082a17ec1f90e750b86054913d20ed04fe09f87a080e301e40388dfc85430184818429f884a41c2093c12716bd0a2e1c2828f0026357a12ac0411bc9074e6fa81d30bba104a039c28b05ba19ac101807284830e9c0be858e847f0bdc329423d99fe114c6bb41b587de19fc1f681b50776124c838423b820a27ec04189a683e70bf48364187830e051e45381f3028d061e3d08683027e0e2c0c380c91ca608ec16f8aea84770b7c52781d51581074e26881d2830f1e840c3838b057506066a28d3d053e34fa0b6cedf04a9031621c8f2880f701ec062416787b200f47489178829b00ac3e480cf8f0a1d1c80c832e814b14a43a587470f0e1f2472f83ff0675019e030917280830294020853b0b2616640b680670302384c1ac40678082063405285930b32165c29e8d290a7614e428285231aba34dc8d8802d02b61d143078067019e3b840e68f391ada3c341d740cf9f6a35fc05880471989019e30785391b0214dc6be853d1a52052c28285231cae35fc2ab85a5008e151466286331d36360c6b691bd019d010629d85990082019c0a68e130701053661180131a65019e2cc80410a7614140c08f0d1a660a7469a40418a0a16641708e9b0b2e164c11f8e57082e14dc29c8cd9029a104c1e1818d0a7a14ec291804100ce063c1e08c2b18a630dc60e8c3f0b4a00b478d87450e96183c21b8787047a3ce2033c18f18a901060318067078201046b182a11ae90106020852302ce34f46918d551e361d1430782411d62359411d80ce82cf01040a682a11ae634fc69385570b4a3c6c3a2874b0c1e15143c38167047b0d0c322823c85c3165c2cc8593047e395c0c6818f06ba14f429d853900c230ac6298c55186e3074023802d0efd08fe11f818d0b32063c29d82e0870f204c3908caf0d190b8669e8013185508fe0c785930b3214e429d8597070e467c78f8e53082e10cc1ca823f15820b8455c439599fa004c60b43878b32063c29d8381870e0ae40098d5486eb156c1ba4359872a30bc15c8d4e84ff07647a940a587f6164c2cc80a505ca2c9a052c53b0b321414052827f1e1a018461b427f8a7616640c782b2842b0aec17d40a58b320a4416485970a6e14ec1fa859307f62d7c1e1853d0a72141429180a5042a063c60c40a5859205b478683631c263c7c2198b45031a029454c864d04fe30a2052c0a523060d645b08abf0c9230a4610823f18290856016818d031e30941c082151e362a643a580a50f0e2d84324834287f71664168427d84fa3fbc4518775092241d21fcc3b916561714506434b909e3a44282834b001a38621fbd04f16590fce575848515c50fc630b8e3487c714142ca870887931c8c5a842b387920a441598c36879330fc1648d5487030e046b58c450542356a1e0cc511ae20a846b043b98b8617044fd43b5964e2d842e48a0880f701ec25a43818702354c1598c3487030b241c0434b8a0e0d2c1e042cd859a0b2c4c543af875e357415e8c36875f06ac0098c48874f1a7c1f9439187060ae41c8439598920a846b6407d88120d1406e83ab01b20154036808d003e395403c807c87270f647484391987e0a3c6b7438f84ce35ea1c6c4d50df90e2e2079160871332dc2288c94870f30dc14e8c3e870b31341748c368707313415a8c3e870330f41488c4486ff089c076437d89de28aa1bdc03306a214147864379879a41c2078c12d01e10dde2a5872486eb012c12287e886e7000c1a943719532034481a436f818e3a1c06c436d816e02ec5fd435d80c230121adc2db05b2262a1aac4091ca90d062f08706867f0db42bc433b86da15f2197c36d06810cb61b6833e86330db4247431786da0d7218ac36d06b50c361b6850086130db420340138716004a17ac38d00250ba61c4801280cf019c00942e587f2004a170c48100250b7e246801285a3100c00942c9870e004a160c38500250af61c88012857711e400942b986fe004a15ac37d00250ace1bd801285630de400942a986ee004a150c37500250a7e1b98012853b0dc4009429186de004a147c39500250a261c9801284e30e3c00942678aee004a130c5510d89039618580e484b313cc197424b8816164211ec19d16d108d616e8650846712cc15d4047808e1c42118c45d0b7d081e29d83a6814b02948c341658d9605920ffc2c90c1907e6265854083870cdc186400b880a002a0e0cd1b233e03620dfc53b109d06de19a8678835b14840004187800204cc17d40c98d2e061c1c087431f7a06dc0df88b90c4a06b47738ee1019219f437d41bf870206dc2698fbb05560ad47de87430d3213cc0e081bf1fe63f147c7826701920fec20f8661065200e431084250cc507061c084f3036e134c21584fe837f0e047de8743030e)) (q (ReplayFast.packedGroup 6 0x7dc2f642618b36050c35d838b0c261b6473e86810662059c17d8f031d6a15b42b0856b03f6040c05881850b020d2c1c4835106ca114465c8ca10a5609821b2c45119450d466498c99192e195c6474331882a1a0a17cc10d19f10b565ce90391695094e12984f11aa9094e14e84ee849f093c34480b70176300a127cbf3022a31a20afc15f028207ec1a6421b890a2d220d9c2d31539057e0af8415086e0fd420f415f827e020427483f5082a04741a6815f15be0b940d981430b36107c1e68aed094e131c05583050e761cf43a087f30eda201417c902b07c629e410d82d5155a0cc438385f10c5e16dc37986430db61b4c222824f04a6085c097905486630b942cd868109150be62398ae2836744ec575415f810213a408e834d0c260be40af80f5231e1cec6d187410eb21fcc3ba88051f0e2ca4497835116ca1b8422e82ef1f1e282c2db8087059640ec7e181b302c60684527819506622a6a0afc34d01020fd40558da30eea0f3417c811d02be40ac1b2816315190d960558741100a368c3ba873b0fe603d40a182f909d2184c0b18879153a0d46263833722ca438471a874f1f09057e0558741100a1cec0a1835106ca11cc5a48b231e9241ac19b8ab91406057c52343658fe613a45468a9d1526131c8b2841b07890d460558da30eea236a1a6c3f505fa0d3423f8b6306a226c41b28b4f22762d7c7e4837388e62d121b2c2fd07ea12ba1a8c34d07ea0bf4208835102ce2d3a1a8c34d164e13241fa82fd08fe2d8c2398305168a469c299434d87fe0bf41fa8351134e04fc26e847f069a13b487d8017148a2ad41b28b2902ca12bc546850b16490d9627682f7050240cc4bb87750146368c6ce8b8f1f0a203c382435182460d44596813302810d4609184110dd2059c592913b08e62ca41fe8140869b0ffc59642fd85fa0ffc1a882fd07ea2d844d882db204e1cb46d1834d05f611cc0558b4516c610ac243434d85fa2d841a889b105b6409c3968da307ea0d945b1848921ca2e3c1a68abf01de1a7c102436581922d7c203848516890d461fa8415069e0d441fa813f09ba0bdc5b082cf082a463c6d184870eea2d8c0b1833705862a6452682f1157d0d461ff82fc869b0bf41ff85fc85fb0d3426e82fd16520fd41a8840706a71214591435185fa2ca423d82fa85fb2cac1fa813f079a269c1a88b230856101c24382fb165a0bf4055435196560b6c891872d06a211cc17d4351886e03241fb434d96560fd4167834d082a0bdc84587751b4640bc1a7c16705f50d365938b2b059e269c1a682f721161ddc3978f25016e16ec17d80c908d2137c4048b22869b0ffc17b89a716562cb426584ed11ce249c30b87048697204c4088fb10e41012e735804a858303d40798ac6852334041608d0484ff2ba457685c313c109162af8eca837f0a4467f41699032049c6654167886e107a002c00518a20ae46b84145882e00a60b381be800b00140098c50800b00140148351028a35840b48e131a72103c5f282bd1af20f6413f8d93048a3cf40b784531a0509162ad8be5086e12d422d8d03048a012c3a887ad021215a46738ef71b0905a66b0800500520d445f2919f0e9a000c8bc837d07b2101a07cc43702d20eec2cb80f8800b00a41a88be51ac20f7421b834b069e00140018e19085e14141a6843509650d465ef8bcf0a7611ba0a2c0291866312c29d8563028a407c1a84145881e14ec5c98be5233e1d3421b800306a60df41ec841e80532f940308c33172609c46218029189e3bdc6048145081e0f6413f8d9306ca10dc25a845b021a304a0a2c543028a0d44002800307ba10bc26a402984e2310c5c98be50052364c1b1c45f04fe15ac7a9834b1c32000c1a7427f881e0f6413f402984e2310c5c98be50c6600a420783d91c26307c1b2844d086e12d422d836318250d960b78f3d08a6304a014c6c717262f9470f8c1b0f1a10a40148c0907ba10dc1a543638d7a0dd21a5c34b1c8909e61b283630a0a0dca0d0c1a115d609e455644f5883a45fa279c4f3057a0ae46b644f3987e0aa462443758c660dd2272c55f06750a4667e82911a010d66719841e80df10dc215806e85670acc1ac44e399be043467d41ab835609c427141ab89ca0aa40d58d5089cb13946ab44f185d235ba277c2b51abd139e0548a4489cb0a746b344e3856a0ba46a744df96522d945af8f9f1365048620781211ba5137656f83ff15d100be21b802e89b7107426644d98676095438a402f885600ba26bcc65198202ec60044d5886e10d21e5c3cb164d01c603887a0853f0a7c3d041d383a61e820dac1b50f41134e6fb87a0803300643d044d1a36e1e821bcc3790f4101f603e87a0899f41c43d0435586aa1e82266c6b50f410df61be87a08037006c3d04007800e1e820e5c1cb0f41042e08587a080d301a43d044c59bf21e8225ec5ff0f4112e63e687a0879b0f343d0434f869e1e82259c7130f41081610287a08963245c3d044afa00e1e8224fc5cd0f41127631587a0892f171c3d041d583aa1e82249c9790f41122624487a0891f17943d0403b80761e82246c6b10f41112622487a088d311a43d04487978e1e82135c26b0f410bfe17f87a0890721ec3d044818d321e82219c4330f4111fe5eb87a088fb46a43d044799d721e82238d1c90f41119e8d587a088c73eb43d0445d9ed2) (ReplayFast.packedGroup 6 0x2e464d87a906ee3422023c3f5052205640d38d050a520ce425c83ab0b0e421400d83b11a1a15241e08cf11a121b0464d80471cd60cfa0acc0190699031605c87a9193501e630d8d068043305c08a8cd1182e0a3c0ac8d0d072e33f420480f118da00845dc8bbb07f6105c20c817919e2154419e8d0b0c6a01e40ec80c5096901e61238079016a326a078c1f7042a33c46ff8c17051e10241cb81591a1a11640788419025a110401a41f7825a15c406c8c171a020a2414e81a7068a0f9c71380e91c06341c66986391a1a186c31786c103ee2e0214ecc171cf609e605c8c9a842b305c1478c170aa210241cb8cfd004a0cf468580f187f6089c0784159873a34141cb8cfd0a520e7c60b80250812153436083ed02b231b487987c90f0a0cbc214821482b30e74682839f072e33f460b80250a52153436090f30f921e141968747010e0fec0ac818319dd092e0ec8e02848f03047208fc71a12341c30a83ca8483017c7454215825a00d2109c421099907ee000847105f5069e20481a683ef11ec2398b74834f103c0b3407180e236b20abc3ad056504ae1838240824b030409285eb02460274082814718f50496091809d020a049421580c10dc2118c17184710f762e648e78247082e16ac25a843918d6034c4e741258856030416b81250dc2118c17184710f762e648e78247082e16ac25a843918d6034c08a850d1531049647f80c10bd6055c5b04109821202741fa81a7024a27f416b832718e2046408b831c824b280c26483f5063e07bc346410995c6069c1fa82cd03ee0a643bb877b0e5e1c9c813812b024a030c4fe8491021208fa0fbc2cd034e0854813812503f62a3c10981f6842b0fd439987270232030a0fdd0271e4a2ccc0b28281166107de0d380c103ee0b4c0fd83690bea04920fdc0c10e661d7413d8af115c20cac4f141f7953229ec5478997096e27420eac52b10e1074632784ce83830954272803a8357158c19d415f8d3a1b620a3c3f9076904a64d88129131d002e3ea800b0bd5050e55c8caf1585042e07a8cec817b44ec0004067890a26b200cc0c10d06105409f8167000211ec00c81230d05006600c81430182019c20a841f058a006400682ba8067113400680bd04f21674060800d011200cc3de818b0db502f600680c1038216740d54067828200340a1813f042a0034060840702e626b200cc01915d6019c09f89b280cf019c08580bd0e76034c3978a9b0f762d9483081f7141502f605e801915d6042c39d872f204e36e459491a316c9042e0608067080e2d440558fed16ce051c40c4067817a2d1c891872d1b46042c0af806716cd057e00c8aeb168e02f4891872d1b462e340f7881882172b041e490e503e610dc5b38601103102f600c8aeb05b60b5c5b28a0b0822477200cc10b16ce051c5278019168e019c0ea8ac080cf394c2398b508033042c5b38147149e0744060840716a2463c275873f0e4e2064030806703aa02f41728ac100fe0064594410b862605040858b6508ba282c2ec8b2902be021c2de81f11031042e16781fb15362eb40858b4683f70b3c1618ac1066e0bc452741ad94a220245234181a2762bba0a8c16501d101be1fd817305760b7c0c08033035a054403787bd0db62d1a0a8c2bb00663c2400082fb03de11c477b85db02a106b6103806f035a2d420c0c18105d20a740fd810d05f20d9c67a41fb83020a741748d3f00aa3b941b38cdc830333cc0868cdb1dca01540c78180830f104c060c1f1071601841fa81fb030e092c408833101822bbc5298a0f0e4e0b2c1504331830e092c40881fb071601841fa845d01822bbc5298b690e4e0b3c150c77b0a25092e0c381fb0b1210341c583f509da092c150845d01521c84409884d03862912125c4ed030e07ec2c4840d071601841fa91730542213439089bf148a070c04388130186050c393824b0ef640ea162c43705f509b68cf8380849720641408720843f03d410f422f815e02dc05c8bf4801b00340e8c331091d00360fd800d03a208bc1469136845f0e2c2588141077a00347ed8407035a1384006859b02860e2c14686d90d021a742c381f103ee426c74380b11f7e092c1b7839b02f608ba125c68109c20dac0ba8089045f1604117834b0486092c08b8ca5193e329c32b8ca28497321c6448c810cae3212121cc8d022e32aa117c5f10b52092c390822f15da098412189e684c30c1423a80aa849716a42f882f704960d045b4424b9f6220441178a0f04871724596422f9952045c64541d1801a050c2cd828d22621b6434e8e7d226e0e2c0a08e3304c2047420f824b03ee07c412181d1094e1eac3178edb02623874101822f058a061412f80c684c3166c1c58e3302ce14ba127c4372145003e00d8e0100be09b2006c1f1071607ec006800f020500361c5800d01620814130829302860bec2cd838b04c200341a8818b011220c42a183650a6219f42888ae71c0218bc0768f95049e114c8a7847306da1a345fc43659d0e453c1b2836d17f2057c408436d822a02e463f436582220e9a1a8c2610716210a007ce3302cd00361c5800d0662059a006ceb50716166c31781fb0b0e14240a182fb04c21b3434086bb020602c41a5818b0112158435c8e010a2e18c4006800f1d6e135c1a885310526060c716914f06ca10c41b68c5a86cb2fdc05d8c5886a3)))) (q (q (ReplayFast.packedGroup 6 0x102405291910da6095c36d40cb813602e420b83ac817310dc19a8ed90172105c0ab40b9a2f21ef4057409b882e02e47e4843702060cd400084a9094600340678cd50e9216841468b37099a005406583a506921b64340825f042e03dc233904b013503de1a68427094a0abc17585eb0b6a17c41308303020d03c625484a70389033e21b8103056e3f24251902b0936033c222841707662e6c3d740cf886e040c14685a100d1031614681028177022401a8868817310dc018ced9006102de2d0807c815f009436d40a5874638e204bc0f500e3040c00940419db60fb2014c029045e02bc05d8c04805308bc633402580520094020804f84a61cd40014041804a00a41c84025804a3cf40014025886e0a541ac818b005203042098437081e107c02680030516116c1ec8025096900a60278437052a4024020858b080a0a34368835900e200a423e91791d42000a038c19100d5013e146804e80d7000c78f8380803f01b4035801e80cb10443708437035201c404b81a7136e04747e28f8f0a7e17a42d584b5083a2d2c7c785b71f8a190c2428065010e2cb2032cb67118605943bb8a9f04f6019204bc0710626050403cc2ef1f8a3e3c03c8dbb1dee119a03cc4370822107c7c782ef0dc2104c001838507ca116c2338f0b070101c606084ae80df0c2c34a405989ea133a028c535019d013e0818002808f0064574404388ca089201ac035005a01446f480030f1e004c0c5811306f22f341ae808100020bec0fd8045064a0c8c23187c5037500d6009802d06f2000c1d5803502f61e3c0278043064e00042288d350aa203dc23d81830b0214ac023404f8226004a021c37900260d74040800103f6011419187c504c6042a01ac02d0026331c6b784510032000417d834d016e118c1f38c78805b000c1cd80350026044c69e839f1a860e846a28045004e06140bd8d1d1a6200b42a8804f01ea0204021404f9a8a34f42948003002610a419785870f0608846a64043805a14a4074820f014a056a01ac003073e0e6c42140278026000c1cf83a10736101c0d38167082a013c01384110226043424286c700b2010c01a818b078d01664d490b71665009e00183a10026009c027c11303163512013c003073e059c20a8411040a069c203844d0736000c0098113004e010e0c584e2804f00d40218529004e43cc18685510c260bf46a1817f1a6d009e3e487cb0f0a1e9418c842d004e36046a186cd1eb1009e1a68027001a31c47ac8c7c80930d3443a4047872a3a72022c0130226138a021c18b1a7900de07a80128007000c0098113031601ba001c003006313cc1d78045006235ec15e8c4c80630a3c1388c48804b2e541478be08007000c14580c1009a004c1f68ef7007a0aec0b982df022207ec6268383172a315421b809706c637cc2938c1d18ae1b4c2358ea9000a05240a5854d0c662dd45bb864f0b72083c2b2400380060d5c1c083ed1dee00f48bc84d1057607ea001c013006200940018e1a804b03040128381035609b421b83ed07f61b3c23582930c9d0096060853b1a2a0f8422580250356136412a823d02dd009600980250063044461f40259a2a45e41ec804d233e10dc0cb837d0e2e043c5ca401397762ee40128d010182008420480311a0a00dc67f85631c3606ac1b3919f0006305c21b80f91456004c8bc8cfc806f00946808021081200dc15c8c16806f00c40c78d0480630094680802108120ba415a828f19fa33fc2508c168043009468080430042305c1d28cfd006e34141cf8cff0a9e00c466887810f0a1f2472c8021182e00dc68280251a02010c1d28cfd022e33ec3c087830fda0e7c67f854f08f60c5c027817f19e100c60108c170062011c6778043004a34041cf8cff074a33f401b8d0500921b240c58cfa809300b42a785291cb2388c3e4820f0f0a0744197842908e6020407440478042061460b402180c60fb401b8d05004a3404031802119fe00740608e871a16011c677802302321f7c1fd87c90f8e1d1c30787c30352115c0bc81fd1d4a33c2023c119030633ea021c0371a0a0ba415a828f19fa33fc1bd8c16806f009468080c1006e0ea42094037831a0fea012c019069a00dc01282a919fd00960218037004a33f41fa80458e9a467c001840722f1010e01b802519fa341414482b1182e348467f40378786009467e81a7068a00dc68283f5008634240228c17018a0222022c02519fa46b467f81e3193602dc0248c6d09f23e5403c40439a0a01140218c9a808b18640128cfd0172305c18491ad0f3e0f7c67f40439a0a18640128cfd0162076c6788043182e46b467f804f09f1010e68283f500c602ec08a808918da03c46684037804a33f41a282070732305c67f8043006e34242aa80b901760c5464d8c6d0f220164058875519e2073479c4037804a33f41a28207182e02e40f18c9a804b00dc012833907ea0b240df8367182d00de01b8c1702b2069c012833907ea055c4a48278806f05641e1802506720fd41d084b908f233fc213824500e206246848c9b19de15540248b891d7e0c52012c15907ea0a4419c8025098a129425c402587ea0a440d38d050a520ce4012861b0c32341c68481c9006e334401581dd19e2189c67f87a90762326c05c8c16806f0fd4096918b008900961fa82911a0a0ce40ac83c3034e011c60b8037004a) (q (ReplayFast.packedGroup 6 0x26408f869b09ce009c0fa80310dc2104417187188063196440985eb105d009e0078033006a00dc25c813f09ce015436c800d047202cc0138085025200c201bc00f00aa1b6401a8175004e1b6c01984b9001a002409f836b007e1f741b586bb047202643fa80b3048604a433a808518c231646318e6118bd00d6022802780aa1b6436d8033001204fc0748e27045a07bc740819300da001c01b813f006a009c02c40558b4200ce09f80331c4e00247078002806700240018b870f5d002600780090d3e1b646f6819700121a7c36c817d001e002434f86d91bda04ac2cb87d30daa0c1c105867d064a10440e98492801300240198035006f04fc8b68150806b00dc17d4033808a002601a800f00ae015425c800d006612040318749074a0ea40fa8ded03de431c08f80cd0412057c2668009030a08d402d86e108220b8c1198de680b702cc09f82fb00b618b433a8cea80b704141704057801e015425c84b1006a014c6f685a1218e380c3f140559db200d63d78033866a04fc0db8073014100c667581171a91006e25c8002801f003c02d8307003210dc24d801b02de07ec17d84270952129c01a8a9502ca00cc101865d082e015c7758d1f235e1bd42b58e79006201548534035803610dc01a800f00ba1cb46d18f9b00df07bc524405d886e006c04089af01a60bec1b48499164a178c502405b886e006c0fd864301020bec01a84e1021626bc55d830502723dd439d8b510ece05941008a948037006420b801b001e10dc1938d430232044c08b8c4900263354672401b869a016c007813f00ba0b4401a80ab0e761fcc00d806f08e626b2037c00f094a128c8b682ff0686298c4da85b7132a190c731401b806a003c055873b0fe61cbc07a82d1094601dc037916d00360d0c0d9407787e24032037c03501561cec39784731692178c0b28a0304922a4a02ec035136203d4055873b0e5e0dcc01a8305001e138424d84a322da2d8481b83711d91016e007813f006a126c251847b136602ac39d872f057611cc5a3805b15361eec0fc8b6480b70b4c1b4801b1651015e21b8427029d01560078437030a335411a4035806a109c024c01916c500d6213800f086e2d5409f89b7082e184c2528035069a0b440248fed0e761cbc02a8a0f0bc6214c5b4904716950156213800f027e26dc20b82d705a901260078427086e2d54191813f0952129c252849b094620440f5847316960d5459b834503723b341158440806b003c01a80a9001100d6213800f086e2d5409f89b701ea138409b808303ea283a019c00f086e017410182dd050605da00dc4091739003e00c801b001e00d40198437000243fc560400f806a10dc000800f0f25006e01a84370179003e01a800f006610dc00084270d021a1c024801b04d203bc424820904ca0c2c09388190279012602a80ef009200d421b80010d0e00cc27084a9094e2bac11f850b14161e2c54d4049806a10dc0008687009200cc21380b3024e20642278cba80ab00d421b80010d0e1a04024800f0066109c7dc80b3024e206402a84551975015621380b3024e206464c4049886e3cd402140419da6463a01ac427006610dc000847b16cd003e0a0800f082e00c621b8031000500a604b8000801f109c02080330092105c01a800f086e062c0c6817910860224744902300aa00a414b805708ce0aac15781c703fa169c77981e680af10dc213803d1d0a03b40758e031c8601bc10881688053129c24180290162077c02d807680ab3d6424185ee8093105c01a800f006610dc7e2818b0092210c7ca886b044e0dfc7e98e00809306340444041882e00d4007818b108607c47ca80b1082e00a201ac035082e3e3c020859f0c5e062c23080888083105c21b810304ae003c01982850bde062c0c680890422015c3048b5e806b0124204849b094a0fbc1f4800f086e000476d83ed0082081c01a4049801e109c20b80490b3e07c4317818b0112159c3088507049d012621b8001069a147c020c02d10d1003e0c58049031a10dc0078055068a3cf4020400f80aa10dc251800f097a3a2c02f804080ab10dc24d84a30886090400e400f887e003c020c4170111003e21b83350206095c126825100662124007801502820a14078886b10c100ce21b80a50082026c21b80331a3646b41cf85870db100ce02080330136215c36d80c7087e105c06c40418066026c21b84a50936128c2b18367233e0e64700800d073a110402f86d10802029c72a834c8067026c21b8033008201542b183670da20e64700805f0171015604d80330952129c252849b015e092c1b586cd00aa0fea057c6d9086e02960628049886e010e01b8000808310dc01283d48067026c21b8033233e02ba019c09b014a10dc0008033082e010c2b183991c02017c05c86cf008210dc00084a509360fac02440b9886e00040198417094a126c20080a707d60d32021c09b086e000436d86d3008600da052c417086e346c1b391ad10a9026e20b809b086e000405d809b086e0004052801308a208f2052c09b0026044c38b409b8282105c04d80b9086e168419a83ab019602948c840cb813602e421b85a102060a3436d40a5886e029404d80b90b420eac1a38103051a10dc66a86d91cfa085c065867d0b9e3e3a065c2e7030a3b72052c09b017210dc0818335019602942d08088814b) (ReplayFast.packedGroup 6 0xa643bb87f300fe4604394801f83d2139c41c881280271054370886b00ea0392006c0c90902040a005c0050626004c00580c903c9002e083801b000a001c016800b073e0fb409783fb0026047420a8313051a0a4c01080ed0ee604445cb8179003e390421d81e10172159c66980b701ca0032010c1e508661b34135401f820e006c003802d00160e7c1fd829307da04b4009804d023a10540768773015a009c0888c530d5e152c7e3824b186e308c62b804b1cb1002e0028007020e006c016804d023a0c4c00e806d0042010c771829f099e035c23684d1003e12b434d804f03161b6c022822303a2127c33483bf034a02ac00581e90621013e08e80f100fa02d42d880b71f1e062c0f086db008a08ac3d5402181920084000404d8b4200b61688187005a0134012819a809b063c1c0402d84a6013c016828a801f0c4c007401b820e001400d8313001e03e4012804d023a013c0c7806b028a1eba085c11d082a1b9c1dd8098820f1f94002404f804a013c3f786d8803339047558098801f003c1ac400b8032002a082c00f024100be00c802e81fb00640e040fb8032057203dc00f00f503e600784b881ef006424e409f8032027a07ac019060503c600c8e1481d7003c3ad40e980323b9a072c00f0e1d0246007809081bf003c10c40938032024a06ec0190cb1036600c91ce81af003c8b140d38032381a065c01902c1031e007904e8183003c11b40bd801e1e8a05cc0191bc102de00c8dde816b006430340b3803217a2055c0190bd5026600784b4810300640fe407d803202ca03cc019164d01ce007841e804f313466380b518f1001e0028027000e1f9400c807d05ee01e4039803f009200c416588c309da0cdc1618775006a2afc6d18d9d02763e1438280a30d0217c40eb407d80322c9c03e8019007e02e404382ef02ca3f247e286051532015432185b70db901f617b803f171600ca003c313000e0502039c0190192120408182c10025001e00c8313000e1dd46d1918f000203240248b8d03d21962003c01905ee058c54c8165000e2afc83c8030800f006417b81631532059424081e904060a1c7ed8659009200645658b8d0e763d843f98643000e0cdc0ce4007803229a452b84c321c100160028073000e009a039c141000a04fc0234005817a04fc0608005019604fc87d8a30800b006406080bd027e00141a6800f07ea124c20a848705a22bbc57681e90b422784040807d05b22b8c06984c3051a05ac3788bb50fe1001606080bd027e02dc002800121fe2ab405e80c1016e00140f48099017a04fc00080c100f22784576808101560b6415d873b0e821fcc40286ed204a190c3408bfc800b07a404c8079027e0014063841d00e61474069c9e1155a2bb40408ae321ca0b6485d40c7801e11ac039c6810d3e4094402874101a5001603c813f01de2e3c39d87410fe62014812868100e63a8406b800501ba031a002c00f003201e409f8415009a0094732870f07760204201800481af003c07f875b018f278457680810b662b8a039c0ef171e1d0440290250d0201e409f80df01fa03ec046808100e61d0440290250d021cec3f98aed14f2398c3218bfc80e704fc03c808101be0134039812f01c901ce0398466816f02f406081e9013201e409f80c70902279c57a85c3016e037c34f80d701b203f402680e500e70ab403940e58032003c012811d082a05b400284030b5628ac0f640d98032035c06f869f08120a342d08bfd00d201f47e0810681af1a7c28e40b7890204fc00082bb08e602dc57940798032003c08e84150dc2124c7e48fc5092e3e3c00d807907b6379a04cc13f0132032e06580c7818e2bba065c48115dd02660f480cb027e026456f80cf13c213b418280870ffe16f42f880a3051a05ac2bf904481330064185811d082a0bbc7e48fc51f1e1dbc32a8661239e15640d1820901321a7c4f08adf010e16f405181d6819704fc07280d91f923f147c786430b6e27840658aad15be29e45718087171e035c139892281b32b7c57680d913a6272c8728739228903960b28adf15da278406cc7c10fe2368c069d0e51559033e2e2887c819703cc55640c7819200a2060c0bd027e2baa05ec141017a001c5b390fb03de293a04dc013013603d45a840bd800e04cc0fa8b6513664174505403b8076013a05dc89d15862b140e18ab4817300c4835803e815f105420890d1002226ea053d0cb0e5e1ddc41f40a5801e0bb420e8411106a12ec288832912a10286887801c8077006c1b5805f1c5200ea027c04f0721006e007801a812f102404b409b834e000a04cc00f057e18fa04bc2f30205016602c851a8113103c0da40858a6a0532028c4090b0500ae01580508103006413f40778032051a039c28d01c90176215883c80b713ac20540598822145202bc081135d015600c8b44807f0064504403780322afa01ac019149900ce00c89b0806300645b0402780322d7a006c4050419002600c876a800f0a54007813f0012003401381031d42001c25c8b87001e12e4258842b009a08743d783930f3619e2003c00f001a12c40608009004e040c0038412804f003c00684b10006009c268839f07f5009e0078003097200348b682fb004303d40104007800e1efc26d400d83de003c02a86d9006a0024019836b046212e4006813f02ea00dc01f910f0206))) (q (q (ReplayFast.packedGroup 6 0x283c14082991eea13b44bb877513aa028c6d18d9d171e3e144078fa08017001400584ed001e011c06e828112ed003e00290fb14620a0414c877503961214523400b82820204002800b0b122bbc408828105321dd46d18135000a0a042f1815902221c72005c2ef0dc210442f18e53014a00e47c785d10bbe0244049875f01d2188400740038006005c002802300160b7a011c005002a015c00e899f03020bbc010c48d005100768a180048017069c009800b002a267c08e86e1082206a400e8021013100767e28f8f0a7e0072010c41d07e5002e00288c30eea1dec6d18d9d0e4e0084016800b004613b40638b8f1f0a12ac212842301de1a04236835f06c200ac23b808706a500ae20480c10bba02340444023805a002c1778021034e230c3bd87270056021c01180bf0092112406e402b86a60012011c00511861dec38d87270eee1e5c3ac82cb0b8a021c195863b07a20f3c0de85750c3e030c01181990ae617ec3e887850e8e00ac197882b02b5002e00288c30ef61c6c39387770eb20b2c0d48015006600d44db8e53001602744cd823b134e09dc05f863b037a020463880a3032a17c41878fae806b001400a88c30eea36746d182cb09da0a945c78b8d1f363e147d0899b01de028c406898e805b0fd42088072804300144618775002a072c0a080210812101a010c41d0dc210440d4811d0132019425d8321003b16ac0594017800a000c0d4801515da26d416588c3082a04743ba87770f2e42b40008021003a072c20e8b690fce0edc016800b1ca601dc5958ac3010e0f4c2488016805f004c371841d14ca2d0c08280e104b22d62016c41d02b2007e1a28a651686042c76d80cb0879007610d80048007005400d801f003a001400a813f08c626dc01980030b6e099c16880ef0c3e2dcc5c7401f800a005400f8027827e019a012c0150039007e07c8005002a006c0d4801d027e26dc04e823b22763dd45cc805701ee266a00ec13f1369006e09f813313690056091801b002a00745068083004203e404e801e80430b7c002401d800a007400d8025007e23fc0108078804b001400d801d20ba3e7c4fd802180a20b7a00ac01d103a006c00284710cb6118c370842b0246005404e823b02b203645cc8c770ab2049404c847b083a2c9200ec0050036048c00e809d0476007c2088073090a042200fc077015631ea00ec0050036103c00e8021004a40e400f840908f60d3a012c00521ea2832010c055140641745a4401f800a1ccc39b87270ffa007c16d8f4f00aa1ee4501401f80620084506401d903a04cc00f800301de00743968da3171e05cc5a5401d803600745c7873f0e4e05cc02a8a030043018416880830185007e002881d0266006c20484af004211ec06a801f09322812010c005169644ec5a0401f800a016c40e872d1b4642f423d806e803b1d845a5401b8246244200cc03501ba41dc0f982fb1ca600da005c01301f2002a003c013000a03e400380fd05a20e3a00ac00501f20b7a009c6bb0009003e0508058801b02ac0678c7a800f10240054005800a0c4c0038140801703f401d4007800e0bbc00780050626002c2f184490101002e003800f0016178c006801301de026a009c00b000a13b411f8a0a800f003c0058005000e0bdc5b282cf21162d9c04d877509da4122003c0050626004c000800b000e0bdc5b280151416206c19980ef01e62d1c56086ab04d50056002800b00260054560825d03d2206200ac005062606ba009c00505ee002c8c78da30eea0c6c1678b64801f002c59480050016029c4d9800505ee001c008800b16ca001417b8013002a002c177800f13b2097426080a9143e11244e2400f800e0ffc00a800b000a003c00d80190fc21c7c6cb8ac0803700540058ac1001600142608b66801f001400582f7000e02bc1ff80150626039c0f482990082003c3bd80010e36006c5358acf039e2aaa00dcfc5014a3e3c2878fd30b6e37ec06f40198016001c7e2866f09a616dc2e8861d0be21d7c10f8070802b002c594800505ee002c003801116ca00540a9800b03d22d9c007c00b001e001a00ac00b1652001417b80130016282a009c00707fe001416589c30b8a021c3bb877b0eb21e5c393871b036218ec1e880c3037a187c0a582a7033214a417a854b21e61f2404287850e8e19b476881d50c8e07fa007d0fb149d00365b3800b800e0014083801b0016003c00a800d074a1cd2006c013002a0fd40c383a3001a01a43d740139f9200e2006c26f05321de439587751b46009400680ef023a03141468ea10fd60a4c0c18019002603440978e851c1e046c0758349005e3324340877d033e03ea00cc2990eee1fcc03f80210e5203fc00f8da08027119c17580ab0026332462840158626000c1cb83a507f60fb401e804305260742007c00f0009004e5c780f4801700140078005000e041c00d804d005a047420a831300160064029818b0db201a400e82750026040c080869d002a033410980270dc20bbc1198098804f1b64081825f04b63cd40008681001a047420a80270262199c03d81e906962e8a013c415090602f416387aa8027003434f910f002602ea00ec39f1a8a34fc69e8e6119bd0066026801d06d61b64146826f00be0fd408e84150626040c7ab87eb01fe116c00a80190026008423382ab055e0bac7d780808043) (ReplayFast.packedGroup 4 0x4c3748409068a006476d80e3071a034c21e4019868a102459b84470ee2190c2db8e668017244409f800b03d2001402382f70006202402a8281059e3fbc3ba81cb0092368c37480188017002c00781e9016201f409f8721013e332a007c00500060c4c17b8281001e202c657801100021dd40108b2d03962c8a010c005034e0b7a005c1e90015006e00282f7195e2c8c55a866501e6190c06d400b800a004c09f80030162002c00d81a100421c8455680f303e61cec39f873d0fe61c6c3b682df0046025484f840901a211ec5ad800100c60fcc017808a804700140ac8adf0b823e64263861f0dd60a6c50d4021802606840058003001e202c00880010eea368c01084e703e62ad2010c0050026068400580b10dd2427c0478021070e0b7c20e8155012e0d842674021800a0b3c37481f304fa050c0718a708037001400a8e53002f11ec02b400b85ee0c045184003800a002c00b8aed0502003c14c80010eea368c00d8b690006204c0f98e531585000e005800303d2283200dc005002e002c0188aed05020a643ba82f70006283487d81cb03d206b200bc0250017000c00a80170016006c09f89b70066262c87d81eb131d005e17782ed1315002e0058005002a015c00780210301003e00282810081002e002814105de002c22481e913c2)) (q (ReplayFast.packedGroup 3 0xbec077868104d500060058003001200fc023906b003a01e40108000801300140a0811d0016000c00483b9001a0bdc1678011097e36dc85682811012003c5928b23148a2a3402e830f21021994339801b1e5e1e24385400d828200240ac800b00061ba44f08adf0f82021c400800d0fe21fe4151812d1b461c9c3cc80c30452018c24a90dd07d9002600281410016000c37480090026107400f82de8027001400a80168013002400a8ae3004211cc02b4009800a050408e800b00060bdc167908b10121ddc3f980132376280c0048281001e000440d91690922254c07780f31526291c55c82e7040605c2009c00505be) (ReplayFast.packedGroup 2 0x540008003027e00ca001c001002a000c0138004800700540058001027e000c1ad8009136e0f5c2f88daf000e269a004c005000600540058001027e262c2e1835b0dd244ec00482fb0fe20b7c3e086ed0d66269a004c0051b3a368c89d8b8f204a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24740 : (runProg 6 (evenMask 217) (s24740,get4 s24740 0) p24740).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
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
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4437 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4481 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 59] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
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
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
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
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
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
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6167 := (m.poolC false [6, 63] [60] 0 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6231 := (m.poolC false [9, 63] [60] 0 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h12 h15 h39 h44 h64 h72 h76 h79 h80 h84 h88 h103 h108 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have good : Claims4 f s24740 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z3881,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u29 Z1255 29),Z5480,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u8 Z2048 8),Z6745,(R u8 Z2048 8),(R u8 Z2048 8)⟩,Z2822⟩,⟨⟨(R u8 Z260 8),Z4443,(R u8 Z260 8),(R u8 Z260 8)⟩,⟨(R u12 Z1432 12),(R (R Z5609 u39 39) u103 103),(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨(R u44 Z2256 44),Z7040,(R u44 Z2256 44),(R u44 Z2256 44)⟩,Z2999⟩,⟨⟨(R (R Z560 u76 76) u79 79),Z4599,(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,⟨(R u29 (R u15 Z1567 15) 29),(R (R Z5761 u39 39) u103 103),(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u49 Z2490 49),(R (R Z7376 u64 64) u128 128),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3211⟩,⟨⟨(R u84 Z1025 84),Z4727,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1828,Z5857,Z1828,Z1828⟩,⟨(R Z2653 u20 20),(R (R Z7816 u64 64) u128 128),(R Z2653 u20 20),(R Z2653 u20 20)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4179,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1341,Z5508,Z1341,Z1341⟩,⟨(R u109 Z2116 109),Z6815,(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z2867⟩,⟨⟨(R Z299 u72 72),(R (R Z4483 u39 39) u103 103),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R u29 Z1473 29),Z5637,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2316 109),Z7098,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3037⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4627 u39 39) u103 103),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u80 Z1638 80),Z5788,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2521 113),Z7525,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3341⟩,⟨⟨(R u93 Z1082 93),Z5148,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1854,(R (R Z6167 u64 64) u128 128),Z1854,Z1854⟩,(R u84 Z2674 84),Z3718⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4370,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1369,Z5549,Z1369,Z1369⟩,⟨(R Z2183 u108 108),Z6857,(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z2942⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u24 24),(R (R Z4523 u39 39) u103 103),(R (R (R u8 Z378 8) u16 16) u24 24),(R (R (R u8 Z378 8) u16 16) u24 24)⟩,⟨(R u93 Z1496 93),(R (R Z5684 u39 39) u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2334 45),Z7149,(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R u44 Z3060 44)⟩,⟨⟨(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80),(R (R Z4648 u39 39) u103 103),(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80)⟩,⟨Z1736,(R (R Z5817 u39 39) u103 103),Z1736,Z1736⟩,⟨(R u113 Z2554 113),Z7707,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3465⟩,⟨⟨(R u88 Z1133 88),Z5425,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R Z1920 u103 103),(R (R Z6400 u64 64) u128 128),(R Z1920 u103 103),(R Z1920 u103 103)⟩,Z2748,Z3769⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4410,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1406,Z5577,Z1406,Z1406⟩,⟨Z2233,Z6892,Z2233,Z2233⟩,Z2983⟩,⟨⟨Z503,(R (R Z4559 u39 39) u103 103),Z503,Z503⟩,⟨(R u93 Z1529 93),Z5718,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2382,(R (R Z7256 u64 64) u128 128),Z2382,Z2382⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z929,Z4687,Z929,Z929⟩,⟨Z1800,(R (R Z5833 u39 39) u103 103),Z1800,Z1800⟩,⟨(R u113 Z2603 113),(R (R Z7762 u64 64) u128 128),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3538⟩,⟨⟨(R u88 Z1183 88),(R (R Z5456 u39 39) u103 103),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z1962,(R (R Z6670 u64 64) u128 128),Z1962,Z1962⟩,Z2779,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4138,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u93 Z1292 93),(R (R Z5484 u39 39) u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2067,Z6759,Z2067,Z2067⟩,Z2835⟩,⟨⟨Z267,Z4455,Z267,Z267⟩,⟨(R u84 Z1444 84),Z5615,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u44 (R u12 Z2260 12) 44),Z7047,(R u44 (R u12 Z2260 12) 44),(R u44 (R u12 Z2260 12) 44)⟩,Z3006⟩,⟨⟨(R u12 Z567 12),Z4610,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 Z1583 93),(R (R Z5765 u39 39) u103 103),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2508 113),(R (R Z7394 u64 64) u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩,(R Z3258 u128 128)⟩,⟨⟨(R u84 Z1031 84),Z5092,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u44 Z1832 44),Z5864,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2662,(R (R Z7839 u64 64) u128 128),Z2662,Z2662⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4318,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1350,Z5526,Z1350,Z1350⟩,⟨Z2136,Z6836,Z2136,Z2136⟩,(R u88 Z2876 88)⟩,⟨⟨(R u15 (R u8 Z308 8) 15),Z4491,(R u15 (R u8 Z308 8) 15),(R u15 (R u8 Z308 8) 15)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5650,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u109 Z2321 109),Z7123,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3043⟩,⟨⟨(R (R Z694 u13 13) u16 16),(R (R Z4634 u39 39) u103 103),(R (R Z694 u13 13) u16 16),(R (R Z694 u13 13) u16 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5793 u39 39) u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2525 49),(R (R Z7545 u64 64) u128 128),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3397⟩,⟨⟨Z1095,Z5158,Z1095,Z1095⟩,⟨Z1863,Z6180,Z1863,Z1863⟩,(R u113 Z2708 113),Z3735⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4382,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1383,(R (R Z5560 u39 39) u103 103),Z1383,Z1383⟩,⟨Z2187,(R (R Z6862 u64 64) u128 128),Z2187,Z2187⟩,Z2958⟩,⟨⟨(R u65 Z441 65),Z4531,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1501 29),Z5695,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2338 45),(R (R Z7166 u64 64) u128 128),(R u45 Z2338 45),(R u45 Z2338 45)⟩,(R u44 Z3072 44)⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),Z4660,(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨Z1752,(R (R Z5821 u39 39) u103 103),Z1752,Z1752⟩,⟨Z2575,(R (R Z7729 u64 64) u128 128),Z2575,Z2575⟩,Z3493⟩,⟨⟨(R u88 Z1137 88),Z5430,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1940,Z6524,Z1940,Z1940⟩,Z2754,Z3794⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),Z4418,(R u12 (R u8 Z159 8) 12),(R u12 (R u8 Z159 8) 12)⟩,⟨Z1410,Z5582,Z1410,Z1410⟩,⟨(R Z2237 u108 108),Z6915,(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z2987⟩,⟨⟨(R Z508 u76 76),Z4567,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u93 Z1533 93),(R (R Z5728 u39 39) u103 103),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2394 45),(R (R Z7286 u64 64) u128 128),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3158⟩,⟨⟨(R Z960 u20 20),Z4710,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1815,(R (R Z5837 u39 39) u103 103),Z1815,Z1815⟩,⟨(R u113 Z2614 113),Z7771,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3566⟩,⟨⟨(R u88 (R u84 Z1228 84) 88),Z5464,(R u88 (R u84 Z1228 84) 88),(R u88 (R u84 Z1228 84) 88)⟩,⟨Z1971,(R (R Z6698 u64 64) u128 128),Z1971,Z1971⟩,Z2783,Z3857⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4151,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1315,Z5495,Z1315,Z1315⟩,⟨(R (R Z2078 u72 72) u103 103),Z6771,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,(R Z2839 u103 103)⟩,⟨⟨Z290,Z4463,Z290,Z290⟩,⟨Z1452,Z5619,Z1452,Z1452⟩,⟨(R u45 Z2297 45),Z7057,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3028⟩,⟨⟨(R u44 (R u12 Z574 12) 44),Z4616,(R u44 (R u12 Z574 12) 44),(R u44 (R u12 Z574 12) 44)⟩,⟨(R Z1604 u79 79),Z5770,(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u113 Z2512 113),(R (R Z7500 u64 64) u128 128),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3263⟩,⟨⟨(R u84 Z1035 84),Z5117,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R u44 Z1836 44),Z5871,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2666,(R (R Z7847 u64 64) u128 128),Z2666,Z2666⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4332,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1355,(R (R Z5534 u39 39) u103 103),Z1355,Z1355⟩,⟨(R u44 Z2152 44),Z6842,(R u44 Z2152 44),(R u44 Z2152 44)⟩,Z2893⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),Z4502,(R (R (R Z350 u72 72) u79 79) u103 103),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨(R u93 Z1487 93),(R (R Z5664 u39 39) u103 103),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2325 109),(R (R Z7127 u64 64) u128 128),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3047⟩,⟨⟨(R u80 Z711 80),(R (R Z4638 u39 39) u103 103),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5799,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2530 49),(R (R Z7587 u64 64) u128 128),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3454⟩,⟨⟨(R Z1118 u24 24),(R (R Z5168 u39 39) u103 103),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R Z1868 u108 108),Z6224,(R Z1868 u108 108),(R Z1868 u108 108)⟩,(R u113 Z2720 113),Z3756⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4391 u39 39) u103 103),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1392,(R (R Z5564 u39 39) u103 103),Z1392,Z1392⟩,⟨(R u44 Z2198 44),(R (R Z6877 u64 64) u128 128),(R u44 Z2198 44),(R u44 Z2198 44)⟩,Z2965⟩,⟨⟨Z459,Z4546,Z459,Z459⟩,⟨(R u29 Z1505 29),(R (R Z5709 u39 39) u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2358 109),(R (R Z7187 u64 64) u128 128),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3093⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4668,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1761,(R (R Z5825 u39 39) u103 103),Z1761,Z1761⟩,⟨(R u49 Z2579 49),Z7735,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3503⟩,⟨⟨Z1167,Z5436,Z1167,Z1167⟩,⟨Z1947,(R (R Z6566 u64 64) u128 128),Z1947,Z1947⟩,Z2769,Z3820⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4431,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1414,(R (R Z5590 u39 39) u103 103),Z1414,Z1414⟩,⟨Z2241,(R (R Z6991 u64 64) u128 128),Z2241,Z2241⟩,Z2991⟩,⟨⟨(R u15 (R u12 Z513 12) 15),Z4583,(R u15 (R u12 Z513 12) 15),(R u15 (R u12 Z513 12) 15)⟩,⟨Z1553,Z5734,Z1553,Z1553⟩,⟨(R u109 Z2411 109),(R (R Z7331 u64 64) u128 128),(R u109 Z2411 109),(R u109 Z2411 109)⟩,(R Z3182 u64 64)⟩,⟨⟨Z979,Z4716,Z979,Z979⟩,⟨(R u44 Z1820 44),Z5843,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2628,(R (R Z7790 u64 64) u128 128),Z2628,Z2628⟩,Z3591⟩,⟨⟨(R u88 (R u84 Z1234 84) 88),Z5468,(R u88 (R u84 Z1234 84) 88),(R u88 (R u84 Z1234 84) 88)⟩,⟨Z1975,Z6720,Z1975,Z1975⟩,Z2787,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4163,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1327,Z5499,Z1327,Z1327⟩,⟨Z2083,Z6797,Z2083,Z2083⟩,Z2846⟩,⟨⟨(R Z295 u72 72),Z4474,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u29 Z1468 29),(R (R Z5628 u39 39) u103 103),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 (R Z2312 u13 13) 45),Z7064,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,Z3032⟩,⟨⟨(R u44 (R u12 Z585 12) 44),(R (R Z4623 u39 39) u103 103),(R u44 (R u12 Z585 12) 44),(R u44 (R u12 Z585 12) 44)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5777,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2516 113),Z7519,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3333⟩,⟨⟨(R u29 Z1051 29),Z5121,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1847,(R (R Z6098 u64 64) u128 128),Z1847,Z1847⟩,(R u84 Z2670 84),Z3675⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4356,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1359,Z5544,Z1359,Z1359⟩,⟨Z2172,Z6848,Z2172,Z2172⟩,(R u113 Z2928 113)⟩,⟨⟨(R u8 Z360 8),Z4514,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R u93 Z1491 93),(R (R Z5680 u39 39) u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2330 45),Z7139,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3051⟩,⟨⟨(R (R u15 (R Z747 u13 13) 15) u16 16),(R (R Z4643 u39 39) u103 103),(R (R u15 (R Z747 u13 13) 15) u16 16),(R (R u15 (R Z747 u13 13) 15) u16 16)⟩,⟨Z1712,Z5813,Z1712,Z1712⟩,⟨(R u113 Z2550 113),Z7618,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3460⟩,⟨⟨(R u88 Z1124 88),Z5182,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨(R Z1894 u39 39),(R (R Z6290 u64 64) u128 128),(R Z1894 u39 39),(R Z1894 u39 39)⟩,Z2736,Z3762⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4396,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1401,Z5572,Z1401,Z1401⟩,⟨Z2229,Z6884,Z2229,Z2229⟩,Z2976⟩,⟨⟨Z478,Z4555,Z478,Z478⟩,⟨(R u29 Z1509 29),Z5713,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2362 109),Z7213,(R u109 Z2362 109),(R u109 Z2362 109)⟩,(R (R Z3103 u108 108) u128 128)⟩,⟨⟨(R Z906 u20 20),Z4679,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R Z1786 u39 39),(R (R Z5829 u39 39) u103 103),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2589 49),Z7743,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3528⟩,⟨⟨(R u88 Z1177 88),Z5451,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1951,(R (R Z6598 u64 64) u128 128),Z1951,Z1951⟩,Z2774,Z3826⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z4437 u39 39) u103 103),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u12 Z1423 12),(R (R Z5600 u39 39) u103 103),(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨(R u44 (R u12 Z2251 12) 44),(R (R Z7026 u64 64) u128 128),(R u44 (R u12 Z2251 12) 44),(R u44 (R u12 Z2251 12) 44)⟩,Z2995⟩,⟨⟨(R u15 Z531 15),(R (R Z4591 u39 39) u103 103),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u29 Z1557 29),Z5754,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R (R Z2459 u16 16) u64 64),Z7347,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,(R Z3206 u128 128)⟩,⟨⟨(R u88 (R u84 Z1020 84) 88),Z4722,(R u88 (R u84 Z1020 84) 88),(R u88 (R u84 Z1020 84) 88)⟩,⟨Z1824,Z5851,Z1824,Z1824⟩,⟨Z2649,Z7803,Z2649,Z2649⟩,Z3616⟩,⟨⟨(R u88 Z1242 88),Z5472,(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨(R u8 Z2043 8),Z6732,(R u8 Z2043 8),(R u8 Z2043 8)⟩,(R Z2810 u39 39),Z3877⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3882,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u93 Z1281 93),(R (R Z5481 u39 39) u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u8 Z2049 8),Z6746,(R u8 Z2049 8),(R u8 Z2049 8)⟩,Z2828⟩,⟨⟨(R u8 Z261 8),Z4446,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1440,Z5610,Z1440,Z1440⟩,⟨(R u44 (R u12 Z2257 12) 44),Z7042,(R u44 (R u12 Z2257 12) 44),(R u44 (R u12 Z2257 12) 44)⟩,Z3000⟩,⟨⟨(R (R Z561 u76 76) u79 79),Z4606,(R (R Z561 u76 76) u79 79),(R (R Z561 u76 76) u79 79)⟩,⟨(R u29 Z1568 29),(R (R Z5762 u39 39) u103 103),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2505 49),Z7383,(R u49 Z2505 49),(R u49 Z2505 49)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u88 (R u84 Z1026 84) 88),Z4730,(R u88 (R u84 Z1026 84) 88),(R u88 (R u84 Z1026 84) 88)⟩,⟨(R u44 Z1829 44),Z5858,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R Z2654 u20 20),(R (R Z7817 u64 64) u128 128),(R Z2654 u20 20),(R Z2654 u20 20)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4180,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1343,Z5511,Z1343,Z1343⟩,⟨(R u109 Z2121 109),(R (R Z6817 u64 64) u128 128),(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z2869⟩,⟨⟨Z300,Z4486,Z300,Z300⟩,⟨(R u29 Z1474 29),Z5640,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2318 109),Z7119,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3038⟩,⟨⟨Z671,(R (R Z4628 u39 39) u103 103),Z671,Z671⟩,⟨(R u88 (R u80 Z1640 80) 88),(R (R Z5789 u39 39) u103 103),(R u88 (R u80 Z1640 80) 88),(R u88 (R u80 Z1640 80) 88)⟩,⟨Z2522,(R (R Z7530 u64 64) u128 128),Z2522,Z2522⟩,Z3392⟩,⟨⟨(R u93 Z1083 93),(R (R Z5149 u39 39) u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1856,(R (R Z6168 u64 64) u128 128),Z1856,Z1856⟩,Z2675,Z3719⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4374,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1374,Z5550,Z1374,Z1374⟩,⟨(R Z2184 u108 108),Z6858,(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z2946⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u24 24),(R (R Z4524 u39 39) u103 103),(R (R (R u8 Z379 8) u16 16) u24 24),(R (R (R u8 Z379 8) u16 16) u24 24)⟩,⟨(R u93 Z1497 93),(R (R Z5685 u39 39) u103 103),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2335 45),Z7150,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3061⟩,⟨⟨(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80),Z4651,(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80)⟩,⟨Z1737,(R (R Z5818 u39 39) u103 103),Z1737,Z1737⟩,⟨(R u113 Z2556 113),(R (R Z7711 u64 64) u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3467⟩,⟨⟨(R u88 Z1134 88),Z5426,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1924,(R (R Z6446 u64 64) u128 128),Z1924,Z1924⟩,Z2749,Z3771⟩⟩,⟨⟨⟨Z141,Z4412,Z141,Z141⟩,⟨Z1407,Z5578,Z1407,Z1407⟩,⟨Z2234,Z6895,Z2234,Z2234⟩,Z2984⟩,⟨⟨Z504,(R (R Z4560 u39 39) u103 103),Z504,Z504⟩,⟨(R u93 Z1530 93),(R (R Z5725 u39 39) u103 103),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2383 45),Z7267,(R u45 Z2383 45),(R u45 Z2383 45)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z934,Z4690,Z934,Z934⟩,⟨(R Z1812 u103 103),(R (R Z5834 u39 39) u103 103),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2604 113),(R (R Z7767 u64 64) u128 128),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3540⟩,⟨⟨(R u88 Z1184 88),Z5457,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1963,(R (R Z6672 u64 64) u128 128),Z1963,Z1963⟩,Z2780,Z3847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4142,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u93 Z1293 93),(R (R Z5485 u39 39) u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2068,Z6762,Z2068,Z2068⟩,(R Z2836 u103 103)⟩,⟨⟨Z281,Z4456,Z281,Z281⟩,⟨Z1446,Z5616,Z1446,Z1446⟩,⟨(R u44 (R u12 Z2261 12) 44),Z7048,(R u44 (R u12 Z2261 12) 44),(R u44 (R u12 Z2261 12) 44)⟩,Z3018⟩,⟨⟨(R u12 Z568 12),Z4611,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u93 Z1590 93),(R (R Z5766 u39 39) u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2509 113),(R (R Z7396 u64 64) u128 128),(R u113 Z2509 113),(R u113 Z2509 113)⟩,(R Z3259 u128 128)⟩,⟨⟨(R u88 (R u84 Z1032 84) 88),(R (R Z5094 u39 39) u103 103),(R u88 (R u84 Z1032 84) 88),(R u88 (R u84 Z1032 84) 88)⟩,⟨(R u44 Z1833 44),Z5865,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u84 Z2663 84),(R (R Z7841 u64 64) u128 128),(R u84 Z2663 84),(R u84 Z2663 84)⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4319,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1352,Z5527,Z1352,Z1352⟩,⟨(R u44 Z2147 44),(R (R Z6838 u64 64) u128 128),(R u44 Z2147 44),(R u44 Z2147 44)⟩,(R u88 Z2879 88)⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z4494,(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨(R u93 Z1484 93),Z5651,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2322 109),Z7124,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3044⟩,⟨⟨(R (R Z695 u13 13) u16 16),(R (R Z4635 u39 39) u103 103),(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5794 u39 39) u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2526 49),Z7555,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3434⟩,⟨⟨Z1114,Z5159,Z1114,Z1114⟩,⟨(R Z1865 u108 108),Z6184,(R Z1865 u108 108),(R Z1865 u108 108)⟩,(R u113 Z2713 113),Z3738⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4386,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1388,(R (R Z5561 u39 39) u103 103),Z1388,Z1388⟩,⟨(R Z2188 u108 108),Z6869,(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z2959⟩,⟨⟨(R u65 Z446 65),Z4538,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1502 29),Z5698,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2339 45),(R (R Z7169 u64 64) u128 128),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3080⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4662,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1755,(R (R Z5822 u39 39) u103 103),Z1755,Z1755⟩,⟨(R u49 Z2576 49),(R (R Z7731 u64 64) u128 128),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3495⟩,⟨⟨Z1146,Z5432,Z1146,Z1146⟩,⟨Z1943,(R (R Z6530 u64 64) u128 128),Z1943,Z1943⟩,Z2762,Z3797⟩⟩,⟨⟨⟨(R u84 Z177 84),Z4422,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1411,Z5585,Z1411,Z1411⟩,⟨(R Z2238 u108 108),(R (R Z6916 u64 64) u128 128),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z2988⟩,⟨⟨(R Z509 u76 76),Z4575,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u93 Z1534 93),(R (R Z5729 u39 39) u103 103),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 (R u15 Z2395 15) 45),(R (R Z7289 u64 64) u128 128),(R u45 (R u15 Z2395 15) 45),(R u45 (R u15 Z2395 15) 45)⟩,(R Z3179 u64 64)⟩,⟨⟨(R u84 Z967 84),Z4711,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R Z1817 u103 103),Z5838,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2615 113),Z7773,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3572⟩,⟨⟨(R u88 Z1229 88),(R (R Z5465 u39 39) u103 103),(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z1972,(R (R Z6700 u64 64) u128 128),Z1972,Z1972⟩,Z2784,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4155,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1321,Z5496,Z1321,Z1321⟩,⟨(R (R Z2079 u72 72) u103 103),Z6774,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,Z2840⟩,⟨⟨Z291,Z4466,Z291,Z291⟩,⟨(R u84 Z1454 84),(R (R Z5625 u39 39) u103 103),(R u84 Z1454 84),(R u84 Z1454 84)⟩,⟨(R u45 Z2299 45),Z7059,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3029⟩,⟨⟨(R u44 (R u12 Z575 12) 44),Z4618,(R u44 (R u12 Z575 12) 44),(R u44 (R u12 Z575 12) 44)⟩,⟨Z1606,Z5773,Z1606,Z1606⟩,⟨(R u113 Z2513 113),Z7512,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3318⟩,⟨⟨(R u84 Z1039 84),Z5118,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1837,Z6012,Z1837,Z1837⟩,⟨(R u84 Z2667 84),(R (R Z7848 u64 64) u128 128),(R u84 Z2667 84),(R u84 Z2667 84)⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4336,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1356,Z5541,Z1356,Z1356⟩,⟨Z2156,Z6843,Z2156,Z2156⟩,(R u49 Z2895 49)⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),Z4506,(R (R (R Z351 u72 72) u79 79) u103 103),(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨(R u93 Z1488 93),Z5666,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2326 109),Z7133,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3048⟩,⟨⟨Z722,(R (R Z4639 u39 39) u103 103),Z722,Z722⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5800,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2531 49),(R (R Z7596 u64 64) u128 128),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3455⟩,⟨⟨(R Z1119 u24 24),(R (R Z5169 u39 39) u103 103),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R Z1869 u108 108),(R (R Z6231 u64 64) u128 128),(R Z1869 u108 108),(R Z1869 u108 108)⟩,(R u113 Z2726 113),Z3758⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4392 u39 39) u103 103),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1393,(R (R Z5565 u39 39) u103 103),Z1393,Z1393⟩,⟨(R u44 Z2199 44),(R (R Z6880 u64 64) u128 128),(R u44 Z2199 44),(R u44 Z2199 44)⟩,Z2970⟩,⟨⟨(R u12 Z471 12),Z4547,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u29 Z1506 29),Z5710,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2359 109),Z7202,(R u109 Z2359 109),(R u109 Z2359 109)⟩,(R (R Z3099 u108 108) u128 128)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4670,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1762,(R (R Z5826 u39 39) u103 103),Z1762,Z1762⟩,⟨(R u49 Z2586 49),Z7738,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3505⟩,⟨⟨(R Z1169 u24 24),Z5443,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1948,(R (R Z6567 u64 64) u128 128),Z1948,Z1948⟩,Z2770,Z3821⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4434,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u12 Z1416 12),Z5592,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u44 (R u12 Z2246 12) 44),Z7011,(R u44 (R u12 Z2246 12) 44),(R u44 (R u12 Z2246 12) 44)⟩,Z2992⟩,⟨⟨(R u15 (R u12 Z518 12) 15),Z4586,(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,⟨(R u29 Z1554 29),Z5737,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2420 109),Z7343,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3183⟩,⟨⟨Z980,Z4718,Z980,Z980⟩,⟨Z1821,Z5846,Z1821,Z1821⟩,⟨Z2633,(R (R Z7793 u64 64) u128 128),Z2633,Z2633⟩,Z3613⟩,⟨⟨(R u88 Z1236 88),Z5469,(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨Z1976,Z6729,Z1976,Z1976⟩,Z2789,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4164,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1330,Z5502,Z1330,Z1330⟩,⟨(R u45 Z2084 45),Z6801,(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z2852⟩,⟨⟨(R Z296 u72 72),Z4479,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u29 Z1469 29),(R (R Z5629 u39 39) u103 103),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2313 109),(R (R Z7067 u64 64) u128 128),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3033⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R (R Z4624 u39 39) u103 103),(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5781,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2517 113),Z7520,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3335⟩,⟨⟨(R u93 Z1070 93),(R (R Z5130 u39 39) u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1848,(R (R Z6100 u64 64) u128 128),Z1848,Z1848⟩,Z2671,Z3677⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4362,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1360,Z5545,Z1360,Z1360⟩,⟨Z2179,Z6850,Z2179,Z2179⟩,(R u113 Z2933 113)⟩,⟨⟨(R u8 Z366 8),Z4515,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R u93 Z1492 93),(R (R Z5681 u39 39) u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2331 45),Z7141,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3052⟩,⟨⟨(R (R u15 (R Z748 u13 13) 15) u16 16),(R (R Z4644 u39 39) u103 103),(R (R u15 (R Z748 u13 13) 15) u16 16),(R (R u15 (R Z748 u13 13) 15) u16 16)⟩,⟨Z1729,Z5814,Z1729,Z1729⟩,⟨(R u113 Z2551 113),(R (R Z7631 u64 64) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3462⟩,⟨⟨(R u88 Z1125 88),Z5190,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨(R u109 Z1905 109),(R (R Z6292 u64 64) u128 128),(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2742,Z3763⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4398,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1402,Z5573,Z1402,Z1402⟩,⟨Z2230,Z6887,Z2230,Z2230⟩,Z2978⟩,⟨⟨Z491,Z4556,Z491,Z491⟩,⟨(R u29 Z1510 29),Z5715,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2363 109),Z7238,(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R (R Z3104 u108 108) u128 128)⟩,⟨⟨(R Z907 u20 20),Z4683,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R Z1788 u39 39),(R (R Z5830 u39 39) u103 103),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2590 49),Z7745,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3530⟩,⟨⟨(R u88 Z1180 88),Z5452,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1953,(R (R Z6600 u64 64) u128 128),Z1953,Z1953⟩,Z2775,Z3827⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z4438 u39 39) u103 103),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u12 Z1425 12),Z5601,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u44 (R u12 Z2252 12) 44),(R (R Z7030 u64 64) u128 128),(R u44 (R u12 Z2252 12) 44),(R u44 (R u12 Z2252 12) 44)⟩,Z2996⟩,⟨⟨Z554,(R (R Z4592 u39 39) u103 103),Z554,Z554⟩,⟨(R u29 Z1564 29),Z5755,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u80 Z2470 80),(R (R Z7352 u64 64) u128 128),(R u80 Z2470 80),(R u80 Z2470 80)⟩,(R Z3207 u128 128)⟩,⟨⟨(R u88 (R u84 Z1021 84) 88),Z4723,(R u88 (R u84 Z1021 84) 88),(R u88 (R u84 Z1021 84) 88)⟩,⟨Z1825,Z5852,Z1825,Z1825⟩,⟨(R Z2650 u20 20),(R (R Z7807 u64 64) u128 128),(R Z2650 u20 20),(R Z2650 u20 20)⟩,Z3617⟩,⟨⟨(R u88 (R u84 Z1245 84) 88),(R (R Z5473 u39 39) u103 103),(R u88 (R u84 Z1245 84) 88),(R u88 (R u84 Z1245 84) 88)⟩,⟨Z2044,Z6734,Z2044,Z2044⟩,(R Z2813 u39 39),Z3878⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3885,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u93 Z1286 93),(R (R Z5482 u39 39) u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u8 Z2050 8),(R (R Z6747 u64 64) u128 128),(R u8 Z2050 8),(R u8 Z2050 8)⟩,Z2831⟩,⟨⟨(R u8 Z262 8),Z4452,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨(R u84 Z1441 84),Z5611,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u44 (R u12 Z2258 12) 44),Z7044,(R u44 (R u12 Z2258 12) 44),(R u44 (R u12 Z2258 12) 44)⟩,Z3004⟩,⟨⟨(R Z562 u76 76),Z4607,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 (R u15 Z1569 15) 29),(R (R Z5763 u39 39) u103 103),(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u113 Z2506 113),(R (R Z7387 u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u88 (R u84 Z1027 84) 88),Z4731,(R u88 (R u84 Z1027 84) 88),(R u88 (R u84 Z1027 84) 88)⟩,⟨Z1830,Z5859,Z1830,Z1830⟩,⟨Z2659,Z7834,Z2659,Z2659⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4183,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1345,(R (R Z5513 u39 39) u103 103),Z1345,Z1345⟩,⟨(R u109 Z2122 109),Z6830,(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u88 Z2870 88)⟩,⟨⟨(R u15 (R u8 Z302 8) 15),Z4487,(R u15 (R u8 Z302 8) 15),(R u15 (R u8 Z302 8) 15)⟩,⟨(R u29 Z1476 29),Z5642,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2319 109),Z7120,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3041⟩,⟨⟨(R (R Z692 u13 13) u16 16),(R (R Z4631 u39 39) u103 103),(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,⟨(R u88 (R u80 Z1646 80) 88),(R (R Z5790 u39 39) u103 103),(R u88 (R u80 Z1646 80) 88),(R u88 (R u80 Z1646 80) 88)⟩,⟨(R u49 Z2523 49),Z7533,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3393⟩,⟨⟨(R u93 Z1088 93),Z5150,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1857,Z6170,Z1857,Z1857⟩,(R u49 Z2682 49),Z3729⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4376,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1380,(R (R Z5551 u39 39) u103 103),Z1380,Z1380⟩,⟨(R Z2185 u108 108),Z6860,(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z2952⟩,⟨⟨(R u65 Z434 65),Z4527,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1499 93),(R (R Z5686 u39 39) u103 103),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2336 45),(R (R Z7151 u64 64) u128 128),(R u45 Z2336 45),(R u45 Z2336 45)⟩,(R u44 Z3062 44)⟩,⟨⟨(R u80 (R (R Z826 u76 76) u79 79) 80),Z4656,(R u80 (R (R Z826 u76 76) u79 79) 80),(R u80 (R (R Z826 u76 76) u79 79) 80)⟩,⟨Z1749,(R (R Z5819 u39 39) u103 103),Z1749,Z1749⟩,⟨(R u113 Z2557 113),(R (R Z7722 u64 64) u128 128),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3488⟩,⟨⟨(R u88 Z1135 88),Z5428,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1927,(R (R Z6448 u64 64) u128 128),Z1927,Z1927⟩,Z2750,Z3773⟩⟩,⟨⟨⟨(R u12 (R u8 Z152 8) 12),Z4414,(R u12 (R u8 Z152 8) 12),(R u12 (R u8 Z152 8) 12)⟩,⟨Z1408,Z5579,Z1408,Z1408⟩,⟨Z2235,Z6898,Z2235,Z2235⟩,Z2985⟩,⟨⟨(R Z506 u76 76),Z4563,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u93 Z1531 93),(R (R Z5726 u39 39) u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2385 45),(R (R Z7271 u64 64) u128 128),(R u45 Z2385 45),(R u45 Z2385 45)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z936,Z4691,Z936,Z936⟩,⟨(R Z1813 u103 103),(R (R Z5835 u39 39) u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2612 113),(R (R Z7768 u64 64) u128 128),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3542⟩,⟨⟨Z1187,Z5462,Z1187,Z1187⟩,⟨Z1966,(R (R Z6686 u64 64) u128 128),Z1966,Z1966⟩,Z2781,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4143,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1304,(R (R Z5486 u39 39) u103 103),Z1304,Z1304⟩,⟨Z2070,(R (R Z6763 u64 64) u128 128),Z2070,Z2070⟩,(R Z2837 u103 103)⟩,⟨⟨Z282,Z4458,Z282,Z282⟩,⟨(R u84 Z1448 84),(R (R Z5617 u39 39) u103 103),(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨(R u44 (R u12 Z2262 12) 44),Z7049,(R u44 (R u12 Z2262 12) 44),(R u44 (R u12 Z2262 12) 44)⟩,Z3023⟩,⟨⟨(R u44 (R u12 Z569 12) 44),Z4614,(R u44 (R u12 Z569 12) 44),(R u44 (R u12 Z569 12) 44)⟩,⟨(R u93 Z1592 93),(R (R Z5767 u39 39) u103 103),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2510 113),(R (R Z7397 u64 64) u128 128),(R u113 Z2510 113),(R u113 Z2510 113)⟩,(R Z3260 u128 128)⟩,⟨⟨(R u88 (R u84 Z1033 84) 88),Z5096,(R u88 (R u84 Z1033 84) 88),(R u88 (R u84 Z1033 84) 88)⟩,⟨Z1834,Z5867,Z1834,Z1834⟩,⟨(R u84 Z2664 84),(R (R Z7842 u64 64) u128 128),(R u84 Z2664 84),(R u84 Z2664 84)⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4322,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1353,Z5529,Z1353,Z1353⟩,⟨(R u44 Z2150 44),Z6839,(R u44 Z2150 44),(R u44 Z2150 44)⟩,(R u88 Z2882 88)⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),Z4498,(R (R (R Z348 u72 72) u79 79) u103 103),(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨(R u93 Z1485 93),(R (R Z5655 u39 39) u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2323 109),Z7125,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3045⟩,⟨⟨(R u80 Z708 80),(R (R Z4636 u39 39) u103 103),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5795 u39 39) u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2527 49),(R (R Z7560 u64 64) u128 128),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3451⟩,⟨⟨(R Z1116 u24 24),(R (R Z5165 u39 39) u103 103),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R Z1866 u108 108),Z6190,(R Z1866 u108 108),(R Z1866 u108 108)⟩,(R u113 Z2714 113),Z3739⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4389 u39 39) u103 103),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1389,(R (R Z5562 u39 39) u103 103),Z1389,Z1389⟩,⟨Z2189,(R (R Z6873 u64 64) u128 128),Z2189,Z2189⟩,Z2962⟩,⟨⟨(R u65 Z447 65),Z4539,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1503 29),Z5701,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2356 109),Z7177,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3082⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4663,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1759,(R (R Z5823 u39 39) u103 103),Z1759,Z1759⟩,⟨(R u49 Z2577 49),(R (R Z7732 u64 64) u128 128),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3496⟩,⟨⟨Z1148,Z5433,Z1148,Z1148⟩,⟨Z1945,(R (R Z6532 u64 64) u128 128),Z1945,Z1945⟩,Z2763,Z3799⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4426,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1412,Z5586,Z1412,Z1412⟩,⟨(R Z2239 u108 108),(R (R Z6931 u64 64) u128 128),(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z2989⟩,⟨⟨(R Z511 u76 76),Z4576,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u93 Z1535 93),(R (R Z5730 u39 39) u103 103),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 (R u15 Z2398 15) 45),Z7311,(R u45 (R u15 Z2398 15) 45),(R u45 (R u15 Z2398 15) 45)⟩,(R Z3180 u64 64)⟩,⟨⟨(R u84 Z970 84),Z4712,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1818,Z5840,Z1818,Z1818⟩,⟨(R u113 Z2616 113),(R (R Z7775 u64 64) u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3575⟩,⟨⟨(R u88 Z1231 88),Z5466,(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨Z1973,(R (R Z6708 u64 64) u128 128),Z1973,Z1973⟩,Z2785,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4159 u39 39) u103 103),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1322,Z5497,Z1322,Z1322⟩,⟨(R (R Z2080 u72 72) u103 103),Z6776,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,Z2841⟩,⟨⟨Z293,Z4467,Z293,Z293⟩,⟨(R u84 Z1457 84),(R (R Z5626 u39 39) u103 103),(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨(R u45 Z2303 45),Z7060,(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3030⟩,⟨⟨(R u44 (R u12 Z580 12) 44),Z4619,(R u44 (R u12 Z580 12) 44),(R u44 (R u12 Z580 12) 44)⟩,⟨(R (R Z1627 u16 16) u24 24),Z5775,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u113 Z2514 113),Z7513,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3325⟩,⟨⟨Z1042,(R (R Z5119 u39 39) u103 103),Z1042,Z1042⟩,⟨(R u44 Z1838 44),(R (R Z6026 u64 64) u128 128),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2668,(R (R Z7852 u64 64) u128 128),Z2668,Z2668⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4338 u39 39) u103 103),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1357,Z5542,Z1357,Z1357⟩,⟨Z2170,Z6845,Z2170,Z2170⟩,(R u113 Z2921 113)⟩,⟨⟨(R u8 Z354 8),Z4507,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u93 Z1489 93),(R (R Z5672 u39 39) u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2328 109),(R (R Z7136 u64 64) u128 128),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3049⟩,⟨⟨(R (R u15 (R Z745 u13 13) 15) u16 16),(R (R Z4640 u39 39) u103 103),(R (R u15 (R Z745 u13 13) 15) u16 16),(R (R u15 (R Z745 u13 13) 15) u16 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5801,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2532 49),(R (R Z7604 u64 64) u128 128),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3456⟩,⟨⟨(R Z1121 u24 24),(R (R Z5170 u39 39) u103 103),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R Z1870 u108 108),(R (R Z6232 u64 64) u128 128),(R Z1870 u108 108),(R Z1870 u108 108)⟩,Z2731,Z3759⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4394,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1395,Z5567,Z1395,Z1395⟩,⟨Z2209,(R (R Z6882 u64 64) u128 128),Z2209,Z2209⟩,Z2973⟩,⟨⟨(R u12 Z472 12),Z4550,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R u29 Z1507 29),Z5711,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2360 109),Z7204,(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R (R Z3101 u108 108) u128 128)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4671,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1763,(R (R Z5827 u39 39) u103 103),Z1763,Z1763⟩,⟨(R u49 Z2587 49),(R (R Z7740 u64 64) u128 128),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3506⟩,⟨⟨(R Z1172 u24 24),(R (R Z5446 u39 39) u103 103),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1949,(R (R Z6568 u64 64) u128 128),Z1949,Z1949⟩,Z2771,Z3823⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4435,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u12 Z1419 12),Z5595,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u44 (R u12 Z2249 12) 44),Z7014,(R u44 (R u12 Z2249 12) 44),(R u44 (R u12 Z2249 12) 44)⟩,Z2993⟩,⟨⟨(R u15 (R u12 Z519 12) 15),Z4587,(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,⟨(R u29 Z1555 29),Z5752,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R Z2433 u79 79) u103 103),Z7344,(R (R Z2433 u79 79) u103 103),(R (R Z2433 u79 79) u103 103)⟩,Z3202⟩,⟨⟨Z988,Z4719,Z988,Z988⟩,⟨Z1822,Z5847,Z1822,Z1822⟩,⟨Z2639,(R (R Z7795 u64 64) u128 128),Z2639,Z2639⟩,Z3614⟩,⟨⟨(R u88 (R u84 Z1238 84) 88),Z5470,(R u88 (R u84 Z1238 84) 88),(R u88 (R u84 Z1238 84) 88)⟩,⟨Z2030,(R (R Z6730 u64 64) u128 128),Z2030,Z2030⟩,Z2792,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4167,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1336,Z5505,Z1336,Z1336⟩,⟨(R u109 Z2110 109),(R (R Z6805 u64 64) u128 128),(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R (R Z2864 u24 24) u64 64)⟩,⟨⟨(R Z297 u72 72),(R (R Z4481 u39 39) u103 103),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u29 Z1470 29),(R (R Z5630 u39 39) u103 103),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2314 109),(R (R Z7094 u64 64) u128 128),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3034⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4625 u39 39) u103 103),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5784,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2518 113),(R (R Z7521 u64 64) u128 128),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3337⟩,⟨⟨(R u93 Z1076 93),Z5132,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1850,Z6152,Z1850,Z1850⟩,(R u84 Z2672 84),Z3679⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4367,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1362,Z5546,Z1362,Z1362⟩,⟨Z2180,Z6853,Z2180,Z2180⟩,(R u113 Z2934 113)⟩,⟨⟨(R (R (R u8 Z374 8) u16 16) u24 24),Z4519,(R (R (R u8 Z374 8) u16 16) u24 24),(R (R (R u8 Z374 8) u16 16) u24 24)⟩,⟨(R u93 Z1493 93),(R (R Z5682 u39 39) u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2332 45),(R (R Z7144 u64 64) u128 128),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3054⟩,⟨⟨(R u15 (R Z750 u13 13) 15),(R (R Z4646 u39 39) u103 103),(R u15 (R Z750 u13 13) 15),(R u15 (R Z750 u13 13) 15)⟩,⟨Z1730,Z5815,Z1730,Z1730⟩,⟨(R u113 Z2552 113),(R (R Z7696 u64 64) u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3463⟩,⟨⟨Z1131,Z5421,Z1131,Z1131⟩,⟨(R u109 Z1906 109),Z6360,(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2743,Z3765⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4400,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1404,Z5575,Z1404,Z1404⟩,⟨Z2231,Z6890,Z2231,Z2231⟩,Z2979⟩,⟨⟨Z492,(R (R Z4557 u39 39) u103 103),Z492,Z492⟩,⟨(R u93 Z1527 93),Z5716,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2364 109),Z7242,(R u109 Z2364 109),(R u109 Z2364 109)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R u84 Z920 84),Z4684,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1789,(R (R Z5831 u39 39) u103 103),Z1789,Z1789⟩,⟨(R u49 Z2591 49),(R (R Z7747 u64 64) u128 128),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3531⟩,⟨⟨(R u88 Z1181 88),Z5454,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1957,(R (R Z6628 u64 64) u128 128),Z1957,Z1957⟩,Z2777,Z3829⟩⟩,⟨⟨⟨Z244,(R (R Z4439 u39 39) u103 103),Z244,Z244⟩,⟨Z1426,Z5605,Z1426,Z1426⟩,⟨(R u44 Z2254 44),(R (R Z7035 u64 64) u128 128),(R u44 Z2254 44),(R u44 Z2254 44)⟩,Z2997⟩,⟨⟨Z558,Z4595,Z558,Z558⟩,⟨(R u29 (R u15 Z1565 15) 29),Z5759,(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u80 Z2476 80),(R (R Z7361 u64 64) u128 128),(R u80 Z2476 80),(R u80 Z2476 80)⟩,(R Z3208 u128 128)⟩,⟨⟨(R u88 (R u84 Z1022 84) 88),Z4724,(R u88 (R u84 Z1022 84) 88),(R u88 (R u84 Z1022 84) 88)⟩,⟨(R u44 Z1826 44),Z5853,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R Z2651 u20 20),(R (R Z7811 u64 64) u128 128),(R Z2651 u20 20),(R Z2651 u20 20)⟩,Z3618⟩,⟨⟨(R u88 (R Z1251 u72 72) 88),Z5474,(R u88 (R Z1251 u72 72) 88),(R u88 (R Z1251 u72 72) 88)⟩,⟨(R u8 Z2045 8),Z6737,(R u8 Z2045 8),(R u8 Z2045 8)⟩,Z2815,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3886,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u93 Z1287 93),(R (R Z5483 u39 39) u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2051 u39 39),Z6748,(R Z2051 u39 39),(R Z2051 u39 39)⟩,(R Z2834 u103 103)⟩,⟨⟨(R u8 Z263 8),Z4454,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1443,Z5612,Z1443,Z1443⟩,⟨(R u44 Z2259 44),Z7045,(R u44 Z2259 44),(R u44 Z2259 44)⟩,Z3005⟩,⟨⟨(R (R Z563 u76 76) u79 79),Z4608,(R (R Z563 u76 76) u79 79),(R (R Z563 u76 76) u79 79)⟩,⟨(R u93 Z1580 93),(R (R Z5764 u39 39) u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2507 113),(R (R Z7391 u64 64) u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3237⟩,⟨⟨(R u88 (R u84 Z1028 84) 88),Z4732,(R u88 (R u84 Z1028 84) 88),(R u88 (R u84 Z1028 84) 88)⟩,⟨Z1831,Z5863,Z1831,Z1831⟩,⟨Z2660,(R (R Z7836 u64 64) u128 128),Z2660,Z2660⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4187,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1349,(R (R Z5524 u39 39) u103 103),Z1349,Z1349⟩,⟨Z2133,Z6831,Z2133,Z2133⟩,Z2872⟩,⟨⟨(R u15 (R u8 Z305 8) 15),Z4490,(R u15 (R u8 Z305 8) 15),(R u15 (R u8 Z305 8) 15)⟩,⟨(R u29 Z1477 29),Z5647,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2320 109),Z7122,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3042⟩,⟨⟨(R (R Z693 u13 13) u16 16),(R (R Z4632 u39 39) u103 103),(R (R Z693 u13 13) u16 16),(R (R Z693 u13 13) u16 16)⟩,⟨(R u88 (R u80 Z1649 80) 88),(R (R Z5792 u39 39) u103 103),(R u88 (R u80 Z1649 80) 88),(R u88 (R u80 Z1649 80) 88)⟩,⟨(R u49 Z2524 49),(R (R Z7538 u64 64) u128 128),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3395⟩,⟨⟨Z1091,(R (R Z5157 u39 39) u103 103),Z1091,Z1091⟩,⟨Z1860,Z6172,Z1860,Z1860⟩,(R u49 Z2693 49),Z3733⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4378,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1381,(R (R Z5559 u39 39) u103 103),Z1381,Z1381⟩,⟨(R Z2186 u108 108),Z6861,(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z2956⟩,⟨⟨(R u65 Z440 65),Z4530,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1500,Z5694,Z1500,Z1500⟩,⟨(R u45 Z2337 45),(R (R Z7162 u64 64) u128 128),(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R u44 Z3066 44)⟩,⟨⟨(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80),Z4659,(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80)⟩,⟨Z1750,(R (R Z5820 u39 39) u103 103),Z1750,Z1750⟩,⟨(R u113 Z2558 113),(R (R Z7726 u64 64) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3489⟩,⟨⟨(R u88 Z1136 88),Z5429,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z1937,Z6516,Z1937,Z1937⟩,Z2751,Z3793⟩⟩,⟨⟨⟨(R u8 Z154 8),Z4416,(R u8 Z154 8),(R u8 Z154 8)⟩,⟨Z1409,Z5580,Z1409,Z1409⟩,⟨(R Z2236 u108 108),(R (R Z6900 u64 64) u128 128),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z2986⟩,⟨⟨(R Z507 u76 76),Z4564,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u93 Z1532 93),(R (R Z5727 u39 39) u103 103),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 (R u15 Z2386 15) 45),Z7278,(R u45 (R u15 Z2386 15) 45),(R u45 (R u15 Z2386 15) 45)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R Z959 u20 20),Z4700,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R Z1814 u103 103),(R (R Z5836 u39 39) u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2613 113),Z7770,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3564⟩,⟨⟨Z1200,Z5463,Z1200,Z1200⟩,⟨Z1969,(R (R Z6688 u64 64) u128 128),Z1969,Z1969⟩,Z2782,Z3855⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4146,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1307,(R (R Z5487 u39 39) u103 103),Z1307,Z1307⟩,⟨Z2073,Z6768,Z2073,Z2073⟩,(R Z2838 u103 103)⟩,⟨⟨Z283,Z4462,Z283,Z283⟩,⟨(R u84 Z1450 84),Z5618,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u44 Z2263 44),Z7055,(R u44 Z2263 44),(R u44 Z2263 44)⟩,Z3026⟩,⟨⟨(R u12 Z573 12),Z4615,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u93 Z1594 93),Z5768,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2511 113),Z7490,(R u113 Z2511 113),(R u113 Z2511 113)⟩,(R Z3261 u128 128)⟩,⟨⟨(R u88 (R u84 Z1034 84) 88),(R (R Z5107 u39 39) u103 103),(R u88 (R u84 Z1034 84) 88),(R u88 (R u84 Z1034 84) 88)⟩,⟨(R u44 Z1835 44),Z5868,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2665,(R (R Z7845 u64 64) u128 128),Z2665,Z2665⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4326,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1354,Z5532,Z1354,Z1354⟩,⟨(R u44 Z2151 44),Z6840,(R u44 Z2151 44),(R u44 Z2151 44)⟩,(R Z2887 u128 128)⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4500,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u93 Z1486 93),Z5660,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2324 109),Z7126,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3046⟩,⟨⟨(R u80 Z709 80),(R (R Z4637 u39 39) u103 103),(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5796,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2529 49),(R (R Z7565 u64 64) u128 128),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3452⟩,⟨⟨(R Z1117 u24 24),(R (R Z5166 u39 39) u103 103),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1867,Z6192,Z1867,Z1867⟩,(R u113 Z2719 113),Z3741⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4390 u39 39) u103 103),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1390,(R (R Z5563 u39 39) u103 103),Z1390,Z1390⟩,⟨(R u44 Z2197 44),Z6875,(R u44 Z2197 44),(R u44 Z2197 44)⟩,Z2964⟩,⟨⟨Z455,Z4543,Z455,Z455⟩,⟨(R u29 Z1504 29),Z5706,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2357 109),Z7185,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3087⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4666,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1760,(R (R Z5824 u39 39) u103 103),Z1760,Z1760⟩,⟨(R u49 Z2578 49),Z7733,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3498⟩,⟨⟨Z1160,(R (R Z5435 u39 39) u103 103),Z1160,Z1160⟩,⟨Z1946,Z6552,Z1946,Z1946⟩,Z2768,Z3800⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z4427,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1413,Z5587,Z1413,Z1413⟩,⟨(R Z2240 u108 108),Z6984,(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z2990⟩,⟨⟨Z512,Z4579,Z512,Z512⟩,⟨(R u93 Z1536 93),(R (R Z5731 u39 39) u103 103),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2409 109),(R (R Z7319 u64 64) u128 128),(R u109 Z2409 109),(R u109 Z2409 109)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u84 Z971 84),Z4714,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1819,Z5842,Z1819,Z1819⟩,⟨(R u113 Z2617 113),(R (R Z7786 u64 64) u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3589⟩,⟨⟨(R u88 (R u84 Z1232 84) 88),Z5467,(R u88 (R u84 Z1232 84) 88),(R u88 (R u84 Z1232 84) 88)⟩,⟨Z1974,(R (R Z6712 u64 64) u128 128),Z1974,Z1974⟩,Z2786,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4160 u39 39) u103 103),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1323,Z5498,Z1323,Z1323⟩,⟨(R (R Z2081 u72 72) u103 103),(R (R Z6778 u64 64) u128 128),(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,Z2843⟩,⟨⟨(R Z294 u72 72),Z4470,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R Z1462 u76 76),(R (R Z5627 u39 39) u103 103),(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u45 Z2304 45),Z7062,(R u45 Z2304 45),(R u45 Z2304 45)⟩,Z3031⟩,⟨⟨(R u44 (R u12 Z581 12) 44),(R (R Z4622 u39 39) u103 103),(R u44 (R u12 Z581 12) 44),(R u44 (R u12 Z581 12) 44)⟩,⟨(R (R Z1628 u24 24) u64 64),Z5776,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2515 113),Z7516,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3328⟩,⟨⟨(R u29 Z1044 29),Z5120,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1845,(R (R Z6028 u64 64) u128 128),Z1845,Z1845⟩,(R u84 Z2669 84),Z3672⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4339 u39 39) u103 103),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1358,(R (R Z5543 u39 39) u103 103),Z1358,Z1358⟩,⟨Z2171,(R (R Z6847 u64 64) u128 128),Z2171,Z2171⟩,(R u113 Z2927 113)⟩,⟨⟨(R u8 Z357 8),Z4510,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R u93 Z1490 93),Z5674,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2329,Z7137,Z2329,Z2329⟩,Z3050⟩,⟨⟨(R (R u15 (R Z746 u13 13) 15) u16 16),(R (R Z4642 u39 39) u103 103),(R (R u15 (R Z746 u13 13) 15) u16 16),(R (R u15 (R Z746 u13 13) 15) u16 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5807,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2549 113),(R (R Z7611 u64 64) u128 128),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3458⟩,⟨⟨(R u88 Z1122 88),(R (R Z5171 u39 39) u103 103),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1871,Z6250,Z1871,Z1871⟩,Z2734,Z3761⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4395,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1396,Z5568,Z1396,Z1396⟩,⟨Z2215,(R (R Z6883 u64 64) u128 128),Z2215,Z2215⟩,Z2975⟩,⟨⟨(R u12 Z475 12),Z4551,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u29 Z1508 29),Z5712,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2361 109),Z7209,(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R Z3102 u108 108)⟩,⟨⟨Z883,Z4678,Z883,Z883⟩,⟨Z1765,(R (R Z5828 u39 39) u103 103),Z1765,Z1765⟩,⟨(R u49 Z2588 49),Z7742,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3527⟩,⟨⟨(R u88 Z1175 88),Z5448,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1950,Z6584,Z1950,Z1950⟩,Z2772,Z3824⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4436,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1420,Z5598,Z1420,Z1420⟩,⟨(R u44 Z2250 44),(R (R Z7015 u64 64) u128 128),(R u44 Z2250 44),(R u44 Z2250 44)⟩,Z2994⟩,⟨⟨(R u12 Z522 12),(R (R Z4590 u39 39) u103 103),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u29 (R u15 Z1556 15) 29),(R (R Z5753 u39 39) u103 103),(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨Z2435,Z7345,Z2435,Z2435⟩,(R Z3205 u128 128)⟩,⟨⟨(R u88 (R u84 Z1016 84) 88),Z4720,(R u88 (R u84 Z1016 84) 88),(R u88 (R u84 Z1016 84) 88)⟩,⟨(R u44 Z1823 44),Z5850,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2645,(R (R Z7796 u64 64) u128 128),Z2645,Z2645⟩,Z3615⟩,⟨⟨(R u88 (R u84 Z1240 84) 88),Z5471,(R u88 (R u84 Z1240 84) 88),(R u88 (R u84 Z1240 84) 88)⟩,⟨Z2042,Z6731,Z2042,Z2042⟩,Z2796,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z4175,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1337,Z5507,Z1337,Z1337⟩,⟨(R u109 Z2115 109),Z6813,(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R (R Z2866 u24 24) u64 64)⟩,⟨⟨Z298,(R (R Z4482 u39 39) u103 103),Z298,Z298⟩,⟨(R u29 Z1472 29),(R (R Z5631 u39 39) u103 103),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2315 109),Z7096,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3035⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4626 u39 39) u103 103),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5785,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2519 113),Z7522,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3339⟩,⟨⟨(R u93 Z1077 93),(R (R Z5140 u39 39) u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1851,(R (R Z6166 u64 64) u128 128),Z1851,Z1851⟩,(R u84 Z2673 84),Z3689⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4368,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1368,Z5547,Z1368,Z1368⟩,⟨Z2182,(R (R Z6855 u64 64) u128 128),Z2182,Z2182⟩,(R u113 Z2939 113)⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u24 24),(R (R Z4522 u39 39) u103 103),(R (R (R u8 Z377 8) u16 16) u24 24),(R (R (R u8 Z377 8) u16 16) u24 24)⟩,⟨(R u93 Z1495 93),(R (R Z5683 u39 39) u103 103),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2333 45),Z7148,(R u45 Z2333 45),(R u45 Z2333 45)⟩,(R u44 Z3055 44)⟩,⟨⟨(R u80 Z819 80),(R (R Z4647 u39 39) u103 103),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨Z1735,Z5816,Z1735,Z1735⟩,⟨(R u113 Z2553 113),(R (R Z7704 u64 64) u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3464⟩,⟨⟨(R u88 Z1132 88),(R (R Z5423 u39 39) u103 103),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R u109 Z1917 109),Z6392,(R u109 Z1917 109),(R u109 Z1917 109)⟩,Z2746,Z3767⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4408,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1405,Z5576,Z1405,Z1405⟩,⟨Z2232,Z6891,Z2232,Z2232⟩,Z2982⟩,⟨⟨Z502,(R (R Z4558 u39 39) u103 103),Z502,Z502⟩,⟨(R u93 Z1528 93),(R (R Z5717 u39 39) u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2365 109),(R (R Z7247 u64 64) u128 128),(R u109 Z2365 109),(R u109 Z2365 109)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z927,Z4686,Z927,Z927⟩,⟨Z1799,(R (R Z5832 u39 39) u103 103),Z1799,Z1799⟩,⟨(R u113 Z2602 113),(R (R Z7758 u64 64) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3536⟩,⟨⟨(R u88 Z1182 88),Z5455,(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z1960,Z6656,Z1960,Z1960⟩,Z2778,Z3830⟩⟩,⟨⟨⟨Z247,Z4442,Z247,Z247⟩,⟨(R u12 Z1429 12),Z5608,(R u12 Z1429 12),(R u12 Z1429 12)⟩,⟨(R u44 (R u12 Z2255 12) 44),Z7037,(R u44 (R u12 Z2255 12) 44),(R u44 (R u12 Z2255 12) 44)⟩,Z2998⟩,⟨⟨(R (R Z559 u76 76) u79 79),Z4596,(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,⟨(R u29 Z1566 29),Z5760,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R (R Z2482 u108 108) u128 128),(R (R Z7369 u64 64) u128 128),(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,Z3209⟩,⟨⟨(R u84 Z1023 84),Z4726,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R u44 Z1827 44),Z5854,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R Z2652 u20 20),(R (R Z7814 u64 64) u128 128),(R Z2652 u20 20),(R Z2652 u20 20)⟩,Z3619⟩,⟨⟨Z1254,Z5475,Z1254,Z1254⟩,⟨(R u8 Z2046 8),Z6740,(R u8 Z2046 8),(R u8 Z2046 8)⟩,Z2818,Z3880⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24740 ok24740)
