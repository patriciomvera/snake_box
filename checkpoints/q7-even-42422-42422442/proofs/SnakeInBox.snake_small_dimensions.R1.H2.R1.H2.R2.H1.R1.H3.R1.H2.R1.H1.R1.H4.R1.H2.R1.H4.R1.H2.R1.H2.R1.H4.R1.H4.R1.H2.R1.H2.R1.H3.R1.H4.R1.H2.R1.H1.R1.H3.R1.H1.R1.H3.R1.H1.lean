import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s33713 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 878297596391964716) (lf 6124994653782087483412) (lf 57349)) (node (lf 130304812884133) (lf 131951865004060) (lf 130304812884133) (lf 130304812884133)) (node (lf 5839167571) (lf 112162400534604) (lf 5839167571) (lf 5839167571)) (node (lf 9372058511608756486326) (lf 1130534358420930582) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1122313) (lf 117659958689859) (lf 7674593222366639472676) (lf 1122313)) (node (lf 9002857885867424645268) (lf 123156577386580) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 8389369933) (lf 963882476215304264) (lf 8389369933) (lf 8389369933)) (node (lf 3293455) (lf 1130533261190987832) (lf 3293455) (lf 3293455))) (node (node (lf 3557007381) (lf 5637783619) (lf 130856380121136) (lf 3557007381)) (node (lf 12685058205) (lf 1080987067414741036) (lf 12685058205) (lf 12685058205)) (node (lf 6778560549) (lf 9372081014206750490710) (lf 6778560549) (lf 6778560549)) (node (lf 3342663) (lf 972854494452875272) (lf 3342663) (lf 3342663))) (node (node (lf 1466531) (lf 774704902646890524) (lf 1466531) (lf 1466531)) (node (lf 57729796874309) (lf 918834391621926964) (lf 57729796874309) (lf 57729796874309)) (node (lf 1957999) (lf 1098963530625744908) (lf 1957999) (lf 1957999)) (node (lf 3441021) (lf 972859992279531532) (lf 3441021) (lf 3441021)))) (node (node (node (lf 1597579) (lf 1135014320024813612) (lf 7305739396888977145876) (lf 1597579)) (node (lf 91277957943849737030778894) (lf 94569274916908) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 65426781003847) (lf 1008923976489762902) (lf 65426781003847) (lf 65426781003847)) (node (lf 2072827) (lf 137999849750566) (lf 2072827) (lf 2072827))) (node (node (lf 42334217805837) (lf 105558351282211) (lf 972886382169604132) (lf 42334217805837)) (node (lf 106115288719541) (lf 7527055302971760164908) (lf 106115288719541) (lf 106115288719541)) (node (lf 8523604047) (lf 131956428505160) (lf 8523604047) (lf 8523604047)) (node (lf 3522847) (lf 1098986071620747332) (lf 3522847) (lf 3522847))) (node (node (lf 5838659603) (lf 123151745450051) (lf 936856481612562500) (lf 5838659603)) (node (lf 17114325175) (lf 100067235659822) (lf 17114325175) (lf 17114325175)) (node (lf 7986798631) (lf 1130485978969063432) (lf 7986798631) (lf 7986798631)) (node (lf 3424597) (lf 972859992011096072) (lf 3424597) (lf 3424597))) (node (node (lf 8412490009117514285188) (lf 9297942725255005323292) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 59928820162573) (lf 98961281581108) (lf 59928820162573) (lf 59928820162573)) (node (lf 1144045712696983726) (lf 936833944174329870) (lf 1144045712696983726) (lf 1144045712696983726)) (node (lf 878307490923020316) (lf 8707754992490189996044) (lf 878307490923020316) (lf 878307490923020316)))) (node (node (node (lf 10000343173) (lf 1135014320159031342) (lf 1062968269248233492) (lf 10000343173)) (node (lf 11289920812058490978322) (lf 1144013272673927220) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 9076798002144061472918) (lf 1135012667535720512) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 115457101795695841518534718) (lf 1130537658029604902) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1171471) (lf 1144019866924638272) (lf 9076861023945032040484) (lf 1171471)) (node (lf 1564861) (lf 1008906383632629804) (lf 1564861) (lf 1564861)) (node (lf 876645) (lf 1080987069562224716) (lf 876645) (lf 876645)) (node (lf 3506479) (lf 118761215713360) (lf 3506479) (lf 3506479))) (node (node (lf 153935386165256) (lf 1135024762163740739) (lf 8781587036667273412678) (lf 153935386165256)) (node (lf 1613893) (lf 9298023799943902789678) (lf 1613893) (lf 1613893)) (node (lf 7315742795) (lf 85221278810120) (lf 7315742795) (lf 7315742795)) (node (lf 3440993) (lf 7674728314962298044424) (lf 3440993) (lf 3440993))) (node (node (lf 8486322024707362447522) (lf 1008906382558887964) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 130305886822541) (lf 1008905279020630068) (lf 130305886822541) (lf 130305886822541)) (node (lf 68727329415221) (lf 85222083657748) (lf 68727329415221) (lf 68727329415221)) (node (lf 131951864864796) (lf 6124994650483552600078) (lf 131951864864796) (lf 131951864864796)))) (node (node (node (lf 2617368583) (lf 131953475477556) (lf 972878684648570902) (lf 2617368583)) (node (lf 93091568025198314593337364) (lf 11274928200) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 2056415) (lf 1008911876090396736) (lf 2056415) (lf 2056415)) (node (lf 3326211) (lf 130852286480432) (lf 3326211) (lf 3326211))) (node (node (lf 1155209) (lf 139646433034307) (lf 1062940778773151782) (lf 1155209)) (node (lf 1548349) (lf 918828887218683948) (lf 1548349) (lf 1548349)) (node (lf 1892547) (lf 138554572243022) (lf 1892547) (lf 1892547)) (node (lf 3522875) (lf 138004682965102) (lf 3522875) (lf 3522875))) (node (node (lf 4228046863) (lf 1144052856904466556) (lf 1071971067906293840) (lf 4228046863)) (node (lf 98530627489893313900199942) (lf 131953072914478) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 139104127639725) (lf 747682759690207244) (lf 139104127639725) (lf 139104127639725)) (node (lf 3309933) (lf 9002947931467330224136) (lf 3309933) (lf 3309933))) (node (node (lf 11611234443) (lf 131951864905756) (lf 11611234443) (lf 11611234443)) (node (lf 100949364644900102929432590) (lf 105565330718784) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1684411689229664342) (lf 747682760361295894) (lf 1684411689229664342) (lf 1684411689229664342)) (node (lf 11274879011) (lf 936826793187737614) (lf 11274879011) (lf 11274879011))))) (node (node (node (node (lf 77978150488493595035746308) (lf 94568939323436) (lf 7305586274501646270484) (lf 77978150488493595035746308)) (node (lf 1062944631225090188) (lf 9298122869240100470812) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14430134419) (lf 1135019268498227276) (lf 14430134419) (lf 14430134419)) (node (lf 16443449529) (lf 828752501791981604) (lf 16443449529) (lf 16443449529))) (node (node (lf 11342520455) (lf 16107618467) (lf 891802890870849572) (lf 11342520455)) (node (lf 100617327796375) (lf 131955758006358) (lf 100617327796375) (lf 100617327796375)) (node (lf 16980386013) (lf 1144026463994478664) (lf 16980386013) (lf 16980386013)) (node (lf 3490073) (lf 1130512371275055172) (lf 3490073) (lf 3490073))) (node (node (lf 99516339626131) (lf 117660831105102) (lf 882806689014251576) (lf 99516339626131)) (node (lf 16980091037) (lf 1144046258291195948) (lf 16980091037) (lf 16980091037)) (node (lf 16443547845) (lf 1144052859924365436) (lf 16443547845) (lf 16443547845)) (node (lf 3440973) (lf 5534689829625983565832) (lf 3440973) (lf 3440973))) (node (node (lf 10773348927598900822020) (lf 7895981168451274506268) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1663051) (lf 1135007173736103988) (lf 1663051) (lf 1663051)) (node (lf 13503516619794991923246) (lf 698139315632504846) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3383707) (lf 972867688861040652) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1089541) (lf 864786790463569966) (lf 9002839851673342902292) (lf 1089541)) (node (lf 1071952929991475342) (lf 95668786495534) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 12618104422856248672278) (lf 131956429209696) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2072701) (lf 1130512369261789222) (lf 2072701) (lf 2072701))) (node (node (lf 9887797121271134789642) (lf 105558753960000) (lf 9076689887159191650340) (lf 9887797121271134789642)) (node (lf 12953526455) (lf 9297942734051098345516) (lf 12953526455) (lf 12953526455)) (node (lf 17114603743) (lf 139654083887176) (lf 17114603743) (lf 17114603743)) (node (lf 3260709) (lf 936857584546742342) (lf 3260709) (lf 3260709))) (node (node (lf 117657878806662) (lf 16107724884) (lf 9076734940747651481668) (lf 117657878806662)) (node (lf 4362543153) (lf 963870387493060654) (lf 4362543153) (lf 4362543153)) (node (lf 16040911015) (lf 85221278351368) (lf 16040911015) (lf 16040911015)) (node (lf 3408215) (lf 972867688592605192) (lf 3408215) (lf 3408215))) (node (node (lf 1324083581831888902) (lf 810733699665920028) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 100344827939109294114947084) (lf 1144013269854912564) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132507124990160) (lf 137998239596558) (lf 132507124990160) (lf 132507124990160)) (node (lf 918820090991370268) (lf 9002947933666353479692) (lf 918820090991370268) (lf 918820090991370268)))) (node (node (node (lf 11074117765) (lf 864790095440904244) (lf 6125057705276382412822) (lf 11074117765)) (node (lf 12282388627) (lf 12215189588) (lf 12282388627) (lf 12282388627)) (node (lf 761939) (lf 7896125303430559924288) (lf 761939) (lf 761939)) (node (lf 1148555359906676926) (lf 107762541953072) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 5301723143) (lf 112163272884296) (lf 7674728331454972461094) (lf 5301723143)) (node (lf 2056381) (lf 7527136367765052981292) (lf 2056381) (lf 2056381)) (node (lf 843811) (lf 1144046260438679628) (lf 843811) (lf 843811)) (node (lf 3244337) (lf 1062963871671484496) (lf 3244337) (lf 3244337))) (node (node (lf 1269899) (lf 1144031966183538774) (lf 1062968272603676742) (lf 1269899)) (node (lf 97926090784102505085681668) (lf 1008901980485648430) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15906726059) (lf 1071941932593037320) (lf 15906726059) (lf 15906726059)) (node (lf 3162467) (lf 9002893888271801679880) (lf 3162467) (lf 3162467))) (node (node (lf 101716168335525) (lf 864776895194464284) (lf 101716168335525) (lf 101716168335525)) (node (lf 8707854109071898132620) (lf 8265105214304626065460) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16980549875) (lf 1130512368053829652) (lf 16980549875) (lf 16980549875)) (node (lf 1135014318951071772) (lf 6125057700878335901710) (lf 1135014318951071772) (lf 1135014318951071772)))) (node (node (node (lf 4765048839) (lf 1144013269854871604) (lf 882787997316579350) (lf 4765048839)) (node (lf 134702322573461) (lf 16107503688) (lf 134702322573461) (lf 134702322573461)) (node (lf 1728667) (lf 8265105220901695832128) (lf 1728667) (lf 1728667)) (node (lf 3514795) (lf 135250333057072) (lf 3514795) (lf 3514795))) (node (node (lf 114358739894408) (lf 112155823800387) (lf 118760409694256) (lf 114358739894408)) (node (lf 8389140541) (lf 9298077842039919706156) (lf 8389140541) (lf 8389140541)) (node (lf 1925283) (lf 1144031961552699476) (lf 1925283) (lf 1925283)) (node (lf 3506497) (lf 130852286480488) (lf 3506497) (lf 3506497))) (node (node (lf 1288081174635397134) (lf 864783497901375516) (lf 9076861048134287851600) (lf 1288081174635397134)) (node (lf 127008023044231) (lf 8265105211006091182126) (lf 127008023044231) (lf 127008023044231)) (node (lf 139104396091597) (lf 1130504670935449612) (lf 139104396091597) (lf 139104396091597)) (node (lf 3482023) (lf 1071975467697684488) (lf 3482023) (lf 3482023))) (node (node (lf 8633859947400709554314) (lf 7896125283639350624284) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 53331750412365) (lf 131954281726016) (lf 53331750412365) (lf 53331750412365)) (node (lf 17114783975) (lf 1130504671606538262) (lf 17114783975) (lf 17114783975)) (node (lf 11275624532) (lf 882783599270068238) (lf 11275624532) (lf 11275624532))))) (node (node (node (node (lf 1335429) (lf 918841537910636588) (lf 738671705970737172) (lf 1335429)) (node (lf 1433647) (lf 9371954881531346681884) (lf 1433647) (lf 1433647)) (node (lf 64327135043605) (lf 123157516910670) (lf 64327135043605) (lf 64327135043605)) (node (lf 135256306548920) (lf 936838890701586468) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 9597722763) (lf 138550679928899) (lf 7305739405685070168100) (lf 9597722763)) (node (lf 9076653869361651925158) (lf 1135030262674980960) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16980353181) (lf 123151745450056) (lf 16980353181) (lf 16980353181)) (node (lf 3473693) (lf 118760410144836) (lf 3473693) (lf 3473693))) (node (node (lf 98966516703378) (lf 16107724878) (lf 9076861034940148318264) (lf 98966516703378)) (node (lf 8523358271) (lf 810743595270570030) (lf 8523358271) (lf 8523358271)) (node (lf 1892455) (lf 129752774959212) (lf 1892455) (lf 1892455)) (node (lf 3408207) (lf 7305577260705321746440) (lf 3408207) (lf 3408207))) (node (node (lf 125905692598437) (lf 9371720694350722990108) (lf 125905692598437) (lf 125905692598437)) (node (lf 13758980235) (lf 864790089736650804) (lf 13758980235) (lf 13758980235)) (node (lf 132507192058031) (lf 747682759824424974) (lf 132507192058031) (lf 132507192058031)) (node (lf 878297595318222876) (lf 118756651433996) (lf 878297595318222876) (lf 878297595318222876)))) (node (node (node (lf 4630585349) (lf 95668451000366) (lf 882786897804951572) (lf 4630585349)) (node (lf 35737416622125) (lf 131953073651758) (lf 35737416622125) (lf 35737416622125)) (node (lf 135804250415303) (lf 139654084345982) (lf 135804250415303) (lf 135804250415303)) (node (lf 139104664527037) (lf 138003206160422) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 13758472325) (lf 963877535526600768) (lf 8781587017975575740452) (lf 13758472325)) (node (lf 12416622761) (lf 8264952087519248678956) (lf 12416622761) (lf 12416622761)) (node (lf 1585320401457348688) (lf 1135019264605536332) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3211559) (lf 108862053875782) (lf 3211559) (lf 3211559))) (node (node (lf 963870385950048390) (lf 139648916504660) (lf 1108004268743245892) (lf 963870385950048390)) (node (lf 565315) (lf 1144014372588208174) (lf 565315) (lf 565315)) (node (lf 1108016365720617126) (lf 882790748243132424) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3359067) (lf 936823494652854280) (lf 3359067) (lf 3359067))) (node (node (lf 100617059377319) (lf 9297969746852769595420) (lf 100617059377319) (lf 100617059377319)) (node (lf 112713566560397) (lf 1080976072835170356) (lf 112713566560397) (lf 112713566560397)) (node (lf 7986913395) (lf 1098963530759962638) (lf 7986913395) (lf 7986913395)) (node (lf 89620667334684) (lf 9076861010750892507148) (lf 89620667334684) (lf 89620667334684)))) (node (node (node (lf 13221798021) (lf 107214463893556) (lf 738672809240461334) (lf 13221798021)) (node (lf 1482805) (lf 105564391145536) (lf 1482805) (lf 1482805)) (node (lf 12765696389844770111562) (lf 9371864829330008408128) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 8523620417) (lf 114359611818032) (lf 8523620417) (lf 8523620417))) (node (node (lf 11745222791) (lf 13086916680) (lf 891803992664358950) (lf 11745222791)) (node (lf 2056383) (lf 1080969475228434476) (lf 2056383) (lf 2056383)) (node (lf 106994141370981130044981282) (lf 139646433132622) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3391797) (lf 1130537660848177232) (lf 3391797) (lf 3391797))) (node (node (lf 1279055281468375052) (lf 1135030264486920288) (lf 1098987168515031110) (lf 1279055281468375052)) (node (lf 125358017388738) (lf 918829986730311726) (lf 125358017388738) (lf 125358017388738)) (node (lf 1941613) (lf 1107970729612066824) (lf 1941613) (lf 1941613)) (node (lf 3211625) (lf 891787499989942280) (lf 3211625) (lf 3211625))) (node (node (lf 828755251310133384) (lf 7896071240443822080028) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 44535523106831) (lf 1080987067951611956) (lf 44535523106831) (lf 44535523106831)) (node (lf 16980549813) (lf 138003206012948) (lf 16980549813) (lf 16980549813)) (node (lf 1144021518205829148) (lf 7674584203072756809742) (lf 1144021518205829148) (lf 1144021518205829148)))) (node (node (node (lf 13355786375) (lf 12214403139) (lf 972891878788300822) (lf 13355786375)) (node (lf 103915996881045) (lf 131955086917708) (lf 103915996881045) (lf 103915996881045)) (node (lf 1810525) (lf 1080987068756918336) (lf 1810525) (lf 1810525)) (node (lf 3227913) (lf 891813891691561016) (lf 3227913) (lf 3227913))) (node (node (lf 12013707411) (lf 1008918477656555596) (lf 108858631045168) (lf 12013707411)) (node (lf 4094009373) (lf 1135001672419491884) (lf 4094009373) (lf 4094009373)) (node (lf 7315726437) (lf 138554572243028) (lf 7315726437) (lf 7315726437)) (node (lf 3195205) (lf 135250333057128) (lf 3195205) (lf 3195205))) (node (node (lf 1843393) (lf 1008898685977493532) (lf 1108015265201700972) (lf 1843393)) (node (lf 1035945575395639430) (lf 1080987067548958766) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 139104127590573) (lf 1130512367516958732) (lf 139104127590573) (lf 139104127590573)) (node (lf 3277175) (lf 1098953083654569992) (lf 3277175) (lf 3277175))) (node (node (lf 59926672416805) (lf 9371864809538799108124) (lf 59926672416805) (lf 59926672416805)) (node (lf 1513262256791076936) (lf 12214452296) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 16577781943) (lf 1130512368188047382) (lf 16577781943) (lf 16577781943)) (node (lf 123158389915744) (lf 972891878251429902) (lf 123158389915744) (lf 123158389915744))))) (node (node (node (node (lf 1335431) (lf 107213927120940) (lf 891794094777827348) (lf 1335431)) (node (lf 34637904994319) (lf 783720904437121068) (lf 34637904994319) (lf 34637904994319)) (node (lf 12544308434414017740820) (lf 123157516910676) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1024123) (lf 1062939682415673380) (lf 1024123) (lf 1024123))) (node (node (lf 1155085) (lf 105564055601216) (lf 7674728330355460833316) (lf 1155085)) (node (lf 9076653868811560468630) (lf 1144052855092527228) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8523620447) (lf 1008923970718318664) (lf 8523620447) (lf 8523620447)) (node (lf 3408159) (lf 1062957274601717828) (lf 3408159) (lf 3408159))) (node (node (lf 1237015) (lf 139651063988302) (lf 8707755023276515573828) (lf 1237015)) (node (lf 12953575607) (lf 1080962878292787246) (lf 12953575607) (lf 12953575607)) (node (lf 7047274535) (lf 1130481580922486792) (lf 7047274535) (lf 7047274535)) (node (lf 3211601) (lf 9076464691784659927048) (lf 3211601) (lf 3211601))) (node (node (lf 99517413499013) (lf 783712102304301084) (lf 99517413499013) (lf 99517413499013)) (node (lf 44535388921925) (lf 1080969475765305396) (lf 44535388921925) (lf 44535388921925)) (node (lf 1144046262788374758) (lf 882790748645785614) (lf 1144046262788374758) (lf 1144046262788374758)) (node (lf 100066027659292) (lf 882782499758440460) (lf 100066027659292) (lf 100066027659292)))) (node (node (node (lf 2483200005) (lf 1008901980485607470) (lf 972891878654083092) (lf 2483200005)) (node (lf 167130062790702) (lf 98967321378868) (lf 167130062790702) (lf 167130062790702)) (node (lf 9076798002144061571270) (lf 105558754000960) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1139548160517701820) (lf 1130533259983028262) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 95118293049477) (lf 131954483134528) (lf 1062968270321975332) (lf 95118293049477)) (node (lf 516139) (lf 100067101442092) (lf 516139) (lf 516139)) (node (lf 15101305041) (lf 1144026463994544204) (lf 15101305041) (lf 15101305041)) (node (lf 3326247) (lf 1071965573368102982) (lf 3326247) (lf 3326247))) (node (node (lf 3825377289) (lf 1008923977362178134) (lf 9076861041537218084932) (lf 3825377289)) (node (lf 1614019) (lf 864786791604420654) (lf 1614019) (lf 1614019)) (node (lf 1621353597059760200) (lf 936833943771676680) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3539291) (lf 7674674271766769500168) (lf 3539291) (lf 3539291))) (node (node (lf 127005875314855) (lf 918834390011314204) (lf 127005875314855) (lf 127005875314855)) (node (lf 114912724033677) (lf 1008905279020580916) (lf 114912724033677) (lf 114912724033677)) (node (lf 16577880275) (lf 1130485979774369812) (lf 16577880275) (lf 16577880275)) (node (lf 963856087936163868) (lf 7231790287708884205582) (lf 963856087936163868) (lf 963856087936163868)))) (node (node (node (lf 1543577607) (lf 963869287243235380) (lf 118757322522646) (lf 1543577607)) (node (lf 31339638464533) (lf 131954281611328) (lf 31339638464533) (lf 31339638464533)) (node (lf 2056413) (lf 131954280874048) (lf 2056413) (lf 2056413)) (node (lf 3187075) (lf 10402725936) (lf 3187075) (lf 3187075))) (node (node (lf 14026924173) (lf 123158389325896) (lf 8781587019075087368230) (lf 14026924173)) (node (lf 1400987) (lf 94563235069996) (lf 1400987) (lf 1400987)) (node (lf 1876163) (lf 1144031961552699470) (lf 1876163) (lf 1876163)) (node (lf 3359035) (lf 16846094440) (lf 3359035) (lf 3359035))) (node (node (lf 10478164998020038557708) (lf 138554572824700) (lf 1062968273274765392) (lf 10478164998020038557708)) (node (lf 1026932878448541828) (lf 1080976072432517166) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 139104396091627) (lf 1130484879725854732) (lf 139104396091627) (lf 139104396091627)) (node (lf 3342697) (lf 972891877848776712) (lf 3342697) (lf 3342697))) (node (node (lf 101166412513416) (lf 918820090991411228) (lf 101166412513416) (lf 101166412513416)) (node (lf 61028197523471) (lf 1144046258828066868) (lf 61028197523471) (lf 61028197523471)) (node (lf 2023543) (lf 1130533258775068692) (lf 2023543) (lf 2023543)) (node (lf 12215189539) (lf 9002749776382260445198) (lf 12215189539) (lf 12215189539)))) (node (node (node (lf 11208417415) (lf 12214452291) (lf 1062931982680129558) (lf 11208417415)) (node (lf 9002857885867424759972) (lf 16107503694) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6510321693) (lf 1144046259633373248) (lf 6510321693) (lf 6510321693)) (node (lf 3195149) (lf 138003206307896) (lf 3195149) (lf 3195149))) (node (node (lf 7748434236364146507923) (lf 131955087138892) (lf 1062963868517138480) (lf 7748434236364146507923)) (node (lf 12953559213) (lf 8265105209906579554348) (lf 12953559213) (lf 12953559213)) (node (lf 7315693637) (lf 9298167937122211463254) (lf 7315693637) (lf 7315693637)) (node (lf 3162439) (lf 1130537662727225452) (lf 3162439) (lf 3162439))) (node (node (lf 417827) (lf 6420241642551826022428) (lf 9076897092324469669996) (lf 417827)) (node (lf 40136939708425) (lf 1144046258425413678) (lf 40136939708425) (lf 40136939708425)) (node (lf 8855504637150434525356) (lf 85221547245580) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3219847) (lf 6051171644292049518604) (lf 3219847) (lf 3219847))) (node (node (lf 90673421238059478307651620) (lf 1134992876326469660) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 16174948557) (lf 16107618376) (lf 16174948557) (lf 16174948557)) (node (lf 140204310323415) (lf 137998776467478) (lf 140204310323415) (lf 140204310323415)) (node (lf 139649252352126) (lf 1071975468100337678) (lf 139649252352126) (lf 139649252352126)))))) (node (node (node (node (node (lf 155653) (lf 878300894926897196) (lf 675621311187435540) (lf 155653)) (node (lf 130303739076749) (lf 1134992876326518812) (lf 130303739076749) (lf 130303739076749)) (node (lf 5704933395) (lf 963882482657837132) (lf 5704933395) (lf 5704933395)) (node (lf 16577896665) (lf 1130537656955863062) (lf 16577896665) (lf 16577896665))) (node (node (lf 4899020807) (lf 123157517459552) (lf 972868789983297572) (lf 4899020807)) (node (lf 101717107859607) (lf 16107503700) (lf 101717107859607) (lf 101717107859607)) (node (lf 6241755165) (lf 1008918473160097864) (lf 6241755165) (lf 6241755165)) (node (lf 3375385) (lf 1071957876786708536) (lf 3375385) (lf 3375385))) (node (node (lf 5704491029) (lf 13086916686) (lf 1108015258624950320) (lf 5704491029)) (node (lf 16980091061) (lf 9298167914032467279916) (lf 16980091061) (lf 16980091061)) (node (lf 16443613413) (lf 1135039062526099552) (lf 16443613413) (lf 16443613413)) (node (lf 3162443) (lf 630578721601978376) (lf 3162443) (lf 3162443))) (node (node (lf 1351717) (lf 7527046286976412385308) (lf 1351717) (lf 1351717)) (node (lf 44535120437257) (lf 963870387895713844) (lf 44535120437257) (lf 44535120437257)) (node (lf 69826438324303) (lf 1130537656284774412) (lf 69826438324303) (lf 69826438324303)) (node (lf 3473789) (lf 6125057699778824273932) (lf 3473789) (lf 3473789)))) (node (node (node (lf 1335443) (lf 1144008871808360492) (lf 7674674278363839266836) (lf 1335443)) (node (lf 131403384938639) (lf 1008900885806055468) (lf 131403384938639) (lf 131403384938639)) (node (lf 65427317907527) (lf 131955758121046) (lf 65427317907527) (lf 65427317907527)) (node (lf 2089211) (lf 882796796832153638) (lf 2089211) (lf 2089211))) (node (node (lf 9887652997285959254020) (lf 105558351306816) (lf 891802893152731172) (lf 9887652997285959254020)) (node (lf 101717107974313) (lf 783720898397323308) (lf 101717107974313) (lf 101717107974313)) (node (lf 778319) (lf 1135030259721961544) (lf 778319) (lf 778319)) (node (lf 3178789) (lf 1130537660042870852) (lf 3178789) (lf 3178789))) (node (node (lf 118209782145171) (lf 123158389325908) (lf 8707800059272789360708) (lf 118209782145171)) (node (lf 17114325167) (lf 918834391219273774) (lf 17114325167) (lf 17114325167)) (node (lf 6912794663) (lf 738675560167014408) (lf 6912794663) (lf 6912794663)) (node (lf 3473749) (lf 675614717875765256) (lf 3473749) (lf 3473749))) (node (node (lf 8412526037914533249156) (lf 9371729701549977747484) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 59928551661581) (lf 98961684234292) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507192107217) (lf 1130517865209397262) (lf 132507192107217) (lf 132507192107217)) (node (lf 85766739091484) (lf 972891878117212172) (lf 85766739091484) (lf 85766739091484)))) (node (node (node (lf 11074084997) (lf 100067639058484) (lf 1098997066267262996) (lf 11074084997)) (node (lf 12282405043) (lf 105565331456064) (lf 12282405043) (lf 12282405043)) (node (lf 9076798001593970114710) (lf 1144019866924679232) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1148555360443678942) (lf 1107976778201088038) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 3154239499) (lf 1144021520621748288) (lf 936839987327270950) (lf 3154239499)) (node (lf 1548467) (lf 131953610555436) (lf 1548467) (lf 1548467)) (node (lf 827427) (lf 9298167931624653324364) (lf 827427) (lf 827427)) (node (lf 3522863) (lf 138003206504528) (lf 3522863) (lf 3522863))) (node (node (lf 153935386148872) (lf 1135024766928781398) (lf 9002947965552190685254) (lf 153935386148872)) (node (lf 46734412161093) (lf 9371810776238875213870) (lf 46734412161093) (lf 46734412161093)) (node (lf 109412288176133265261412394) (lf 137997836943368) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3490145) (lf 972885280778911752) (lf 3490145) (lf 3490145))) (node (node (lf 8486285992611741450374) (lf 131953610424348) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8707854109071898132676) (lf 131953475616820) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 68727329300533) (lf 882790749048438804) (lf 68727329300533) (lf 68727329300533)) (node (lf 131954482839580) (lf 675618012652552206) (lf 131954482839580) (lf 131954482839580)))) (node (node (node (lf 4764852231) (lf 1135006073083625524) (lf 7305793441184017317910) (lf 4764852231)) (node (lf 93091568025196665124454420) (lf 11274977352) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1826971) (lf 131954280923200) (lf 1826971) (lf 1826971)) (node (lf 3350935) (lf 138004682096688) (lf 3350935) (lf 3350935))) (node (node (lf 14026907785) (lf 139651063988296) (lf 9076861025044543668262) (lf 14026907785)) (node (lf 4362575925) (lf 918828887621337132) (lf 4362575925) (lf 4362575925)) (node (lf 1892515) (lf 139654083887182) (lf 1892515) (lf 1892515)) (node (lf 3350935) (lf 138005219836022) (lf 3350935) (lf 3350935))) (node (node (lf 157236471185422) (lf 774711505353801756) (lf 1098992666073170000) (lf 157236471185422)) (node (lf 98531217785703672605851654) (lf 1008901980485746734) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 139104396091621) (lf 1130494775330652172) (lf 139104396091621) (lf 139104396091621)) (node (lf 3162479) (lf 9076734907762302648328) (lf 3162479) (lf 3162479))) (node (node (lf 15772000427) (lf 1134992876326420508) (lf 15772000427) (lf 15772000427)) (node (lf 100949364644899552838074382) (lf 105565330767936) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 17114783987) (lf 1130494776001740822) (lf 17114783987) (lf 17114783987)) (node (lf 11275624520) (lf 118756785651726) (lf 11275624520) (lf 11275624520))))) (node (node (node (node (lf 1106053) (lf 107213927022636) (lf 7674521155976508391444) (lf 1106053)) (node (lf 1062952877763674252) (lf 9371909845535072895004) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 16309182611) (lf 1144026467752984652) (lf 16309182611) (lf 16309182611)) (node (lf 16510779608) (lf 882795697320525860) (lf 16510779608) (lf 16510779608))) (node (node (lf 11342520453) (lf 16107618371) (lf 936838887815643172) (lf 11342520453)) (node (lf 135801968418983) (lf 1135024765116842070) (lf 135801968418983) (lf 135801968418983)) (node (lf 15101304989) (lf 16106766408) (lf 15101304989) (lf 15101304989)) (node (lf 3375389) (lf 936856485035114564) (lf 3375389) (lf 3375389))) (node (node (lf 99516339626117) (lf 123151745400899) (lf 7674737348549831868472) (lf 99516339626117)) (node (lf 1564735) (lf 9372080991117006307372) (lf 1564735) (lf 1564735)) (node (lf 16443547813) (lf 85221278965768) (lf 16443547813) (lf 16443547813)) (node (lf 3457357) (lf 6124985639985762959368) (lf 3457357) (lf 3457357))) (node (node (lf 88255274414894044026257412) (lf 8264916049926136627228) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 5302231115) (lf 1144014372990861364) (lf 5302231115) (lf 5302231115)) (node (lf 140203907735787) (lf 698140415144149006) (lf 140203907735787) (lf 140203907735787)) (node (lf 3506559) (lf 738667311682322444) (lf 3506559) (lf 3506559)))) (node (node (node (lf 872488965) (lf 878307492130979886) (lf 7305793440084505690132) (lf 872488965)) (node (lf 1071961176664260750) (lf 918829992770109486) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 12618104422856248573974) (lf 1135030263614505056) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8389566573) (lf 936839992360697894) (lf 8389566573) (lf 8389566573))) (node (node (lf 11610988683) (lf 107215269298240) (lf 972891879727824932) (lf 11610988683)) (node (lf 12416639145) (lf 819754099771080748) (lf 12416639145) (lf 12416639145)) (node (lf 17114587351) (lf 1144052852273938504) (lf 17114587351) (lf 17114587351)) (node (lf 3309861) (lf 1130517868967493702) (lf 3309861) (lf 3309861))) (node (node (lf 117659959222418) (lf 138549404860500) (lf 118760409989188) (lf 117659959222418)) (node (lf 11806208975238779568176) (lf 1008906383766847534) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16577781959) (lf 137997836484616) (lf 16577781959) (lf 16577781959)) (node (lf 3424599) (lf 7674593206973476683784) (lf 3424599) (lf 3424599))) (node (node (lf 1324114368627269666) (lf 7896017197248293535772) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 100344827939107644646129676) (lf 918833285667848244) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 132507124990160) (lf 1062934733740933134) (lf 132507124990160) (lf 132507124990160)) (node (lf 918841536836894748) (lf 118756651892748) (lf 918841536836894748) (lf 918841536836894748)))) (node (node (node (lf 13221601413) (lf 864790088998453300) (lf 738672805482364950) (lf 13221601413)) (node (lf 16308953267) (lf 117659959361622) (lf 16308953267) (lf 16308953267)) (node (lf 761931) (lf 8265060184905422045248) (lf 761931) (lf 761931)) (node (lf 9408965512754617893054) (lf 138001863180336) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 5301985295) (lf 10939383880) (lf 972885282792177702) (lf 5301985295)) (node (lf 1564851) (lf 864785691690139692) (lf 1564851) (lf 1564851)) (node (lf 942187) (lf 9372081008709192351820) (lf 942187) (lf 942187)) (node (lf 3309873) (lf 1071971070926241872) (lf 3309873) (lf 3309873))) (node (node (lf 1286173) (lf 131956428505155) (lf 1071975471858434118) (lf 1286173)) (node (lf 97926681079912863791333380) (lf 131953072865326) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040943819) (lf 1130534357481406472) (lf 16040943819) (lf 16040943819)) (node (lf 3309923) (lf 9076680864566774104072) (lf 3309923) (lf 3309923))) (node (node (lf 92919941079177) (lf 7527136358968959959068) (lf 92919941079177) (lf 92919941079177)) (node (lf 8707854107422429315212) (lf 1080981570393391156) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16443662517) (lf 936833944576983060) (lf 16443662517) (lf 16443662517)) (node (lf 1144000075715076124) (lf 6789140487533087719438) (lf 1144000075715076124) (lf 1144000075715076124)))) (node (node (node (lf 9597689991) (lf 1144021519816441908) (lf 7674737329858134196246) (lf 9597689991)) (node (lf 101716973625493) (lf 138549740404808) (lf 101716973625493) (lf 101716973625493)) (node (lf 2056395) (lf 1080981571198697536) (lf 2056395) (lf 2056395)) (node (lf 3547567) (lf 138005219033136) (lf 3547567) (lf 3547567))) (node (node (lf 1204243) (lf 112163272949836) (lf 107759119401008) (lf 1204243)) (node (lf 4094074925) (lf 9371864818334892130348) (lf 4094074925) (lf 4094074925)) (node (lf 1990819) (lf 131956428505172) (lf 1990819) (lf 1990819)) (node (lf 3522881) (lf 138004682096744) (lf 3522881) (lf 3522881))) (node (node (lf 1581213) (lf 92369446305820) (lf 129756868477032) (lf 1581213)) (node (lf 126458200121538) (lf 1080981569990737966) (lf 126458200121538) (lf 126458200121538)) (node (lf 139104396091565) (lf 882790748511567884) (lf 139104396091565) (lf 139104396091565)) (node (lf 3277173) (lf 1108004264716713992) (lf 3277173) (lf 3277173))) (node (node (lf 1417261) (lf 8265060165114212745244) (lf 1417261) (lf 1417261)) (node (lf 53331750412361) (lf 1135012671428460608) (lf 53331750412361) (lf 53331750412361)) (node (lf 17114783959) (lf 882790749182656534) (lf 17114783959) (lf 17114783959)) (node (lf 117659019796566) (lf 7674737325460087685134) (lf 117659019796566) (lf 117659019796566))))) (node (node (node (node (lf 1597573) (lf 94568939372588) (lf 7305649324896429572116) (lf 1597573)) (node (lf 26941189349391) (lf 1135039057962696732) (lf 26941189349391) (lf 26941189349391)) (node (lf 12544308438262509879364) (lf 16107618382) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16510550200) (lf 118758262923300) (lf 16510550200) (lf 16510550200))) (node (node (lf 11476770955) (lf 138551552819324) (lf 7674674287159932289060) (lf 11476770955)) (node (lf 9076653869361651925142) (lf 1144037461929738336) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1826911) (lf 16106815560) (lf 1826911) (lf 1826911)) (node (lf 3490077) (lf 138003206406212) (lf 3490077) (lf 3490077))) (node (node (lf 98966046916740) (lf 138546787237955) (lf 7674737355146901635140) (lf 98966046916740)) (node (lf 516143) (lf 7527082325669036064814) (lf 516143) (lf 516143)) (node (lf 7449944167) (lf 698134917183275016) (lf 7449944167) (lf 7449944167)) (node (lf 3457359) (lf 7674512142180183867400) (lf 3457359) (lf 3457359))) (node (node (lf 99517145063557) (lf 819750800162406428) (lf 99517145063557) (lf 99517145063557)) (node (lf 15772246155) (lf 864790090139303988) (lf 15772246155) (lf 15772246155)) (node (lf 140203907735727) (lf 1130494775464869902) (lf 140203907735727) (lf 140203907735727)) (node (lf 810737553593761820) (lf 7305793435686459179020) (lf 810737553593761820) (lf 810737553593761820)))) (node (node (node (lf 1409392645) (lf 107214061289518) (lf 7674737328758622568468) (lf 1409392645)) (node (lf 1369129474381430828) (lf 1135002774884286510) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 119311441649815) (lf 1144052856032051324) (lf 119311441649815) (lf 119311441649815)) (node (lf 1139548161054703836) (lf 91269867831334) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 11611119757) (lf 1008911876090257472) (lf 9002947946860493013028) (lf 11611119757)) (node (lf 12953526441) (lf 1080962878158569516) (lf 12953526441) (lf 12953526441)) (node (lf 15101321433) (lf 1144026463994495052) (lf 15101321433) (lf 15101321433)) (node (lf 3227943) (lf 138001997692998) (lf 3227943) (lf 3227943))) (node (node (lf 1543675913) (lf 139646433132611) (lf 1062957271447568452) (lf 1543675913)) (node (lf 581699) (lf 864786790799114286) (lf 581699) (lf 581699)) (node (lf 1621353597059760200) (lf 1130511267736879112) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3391835) (lf 118756382998536) (lf 3391835) (lf 3391835))) (node (node (lf 96218610196615) (lf 9371756723147742019612) (lf 96218610196615) (lf 96218610196615)) (node (lf 130305886871693) (lf 9298077846437966217268) (lf 130305886871693) (lf 130305886871693)) (node (lf 16577896691) (lf 1107970730014720014) (lf 16577896691) (lf 16577896691)) (node (lf 85767544659996) (lf 5534689832924518449166) (lf 85767544659996) (lf 85767544659996)))) (node (node (node (lf 7231862348606289805445) (lf 918841538447507508) (lf 747680004737122326) (lf 7231862348606289805445)) (node (lf 31339638579237) (lf 105564391243840) (lf 31339638579237) (lf 31339638579237)) (node (lf 1827037) (lf 105558754050112) (lf 1827037) (lf 1827037)) (node (lf 8389402689) (lf 138002668585008) (lf 8389402689) (lf 8389402689))) (node (node (lf 95667109314694) (lf 117653516124195) (lf 972891879862042662) (lf 95667109314694)) (node (lf 1466539) (lf 9298023798844391161900) (lf 1466539) (lf 1466539)) (node (lf 1892581) (lf 1008923970718318670) (lf 1892581) (lf 1892581)) (node (lf 3506485) (lf 1107999867945271376) (lf 3506485) (lf 3506485))) (node (node (lf 1279072873654419468) (lf 1144037459110920259) (lf 1107994367903989830) (lf 1279072873654419468)) (node (lf 112163408068740) (lf 918829987132964910) (lf 112163408068740) (lf 112163408068740)) (node (lf 68726792233005) (lf 1130538755527983112) (lf 68726792233005) (lf 68726792233005)) (node (lf 3228009) (lf 8707754990291166740488) (lf 3228009) (lf 3228009))) (node (node (lf 101166412513444) (lf 1080969474154692636) (lf 101166412513444) (lf 101166412513444)) (node (lf 61028331806735) (lf 9298167918430513791028) (lf 61028331806735) (lf 61028331806735)) (node (lf 16443547829) (lf 85222084116500) (lf 16443547829) (lf 16443547829)) (node (lf 94569275613228) (lf 972867688995258382) (lf 94569275613228) (lf 94569275613228)))) (node (node (node (lf 10134610055) (lf 13087719496) (lf 936831192845123606) (lf 10134610055)) (node (lf 134702859460773) (lf 1135019267558703180) (lf 134702859460773) (lf 134702859460773)) (node (lf 6510321749) (lf 9298167925027583557696) (lf 6510321749) (lf 6510321749)) (node (lf 3293449) (lf 1130512370469748792) (lf 3293449) (lf 3293449))) (node (node (lf 14161191059) (lf 1008918473160097859) (lf 1062958370958917680) (lf 14161191059)) (node (lf 8389107757) (lf 1144008871808450604) (lf 8389107757) (lf 8389107757)) (node (lf 7852597349) (lf 139654083887188) (lf 7852597349) (lf 7852597349)) (node (lf 3227973) (lf 138005219033192) (lf 3227973) (lf 3227973))) (node (node (lf 15033958556) (lf 131952670900252) (lf 1108015258624950376) (lf 15033958556)) (node (lf 1035945575395639430) (lf 9298167915131978907694) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 139104127393965) (lf 936833944040112140) (lf 139104127393965) (lf 139104127393965)) (node (lf 3342711) (lf 1107960283043528712) (lf 3342711) (lf 3342711))) (node (node (lf 59926672416781) (lf 963856087936253980) (lf 59926672416781) (lf 59926672416781)) (node (lf 1513262256791060552) (lf 12214501448) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 16577650871) (lf 936833944711200790) (lf 16577650871) (lf 16577650871)) (node (lf 16107724968) (lf 936826794798612494) (lf 16107724968) (lf 16107724968))))) (node (node (node (node (lf 1597575) (lf 1008900880973979692) (lf 936830091722620948) (lf 1597575)) (node (lf 61026184060943) (lf 810742502201393196) (lf 61026184060943) (lf 61026184060943)) (node (lf 102762974726246480931749908) (lf 16107618388) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1040507) (lf 1071946881670430756) (lf 1040507) (lf 1040507))) (node (node (lf 24740957888523) (lf 107215269199936) (lf 972885282657959972) (lf 24740957888523)) (node (lf 1515577) (lf 819750801236148268) (lf 1515577) (lf 1515577)) (node (lf 794719) (lf 131955757334600) (lf 794719) (lf 794719)) (node (lf 3440927) (lf 1130533261996294212) (lf 3440927) (lf 3440927))) (node (node (lf 188435) (lf 117653516222499) (lf 9002902928456405270596) (lf 188435)) (node (lf 12953575599) (lf 9297969756748374245422) (lf 12953575599) (lf 12953575599)) (node (lf 7449927751) (lf 698139315229851656) (lf 7449927751) (lf 7449927751)) (node (lf 3244369) (lf 7231799291609604079624) (lf 3244369) (lf 3244369))) (node (node (lf 125906229502117) (lf 7895990175650529263644) (lf 125906229502117) (lf 125906229502117)) (node (lf 42336231399437) (lf 9298023803242437673012) (lf 42336231399437) (lf 42336231399437)) (node (lf 1080995317913796782) (lf 1130511268139532302) (lf 1080995317913796782) (lf 1080995317913796782)) (node (lf 107214598799388) (lf 7674737324360576057356) (lf 107214598799388) (lf 107214598799388)))) (node (node (node (lf 4630683653) (lf 1008913530592428078) (lf 936830093333495828) (lf 4630683653)) (node (lf 167130062790700) (lf 98967321477172) (lf 167130062790700) (lf 167130062790700)) (node (lf 8191327264458147414166) (lf 963875879145504832) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9335178535360133824700) (lf 1071947981182058534) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 112710479093893) (lf 1135012670153392192) (lf 1062939679261524004) (lf 112710479093893)) (node (lf 1007679) (lf 918834391085056044) (lf 1007679) (lf 1007679)) (node (lf 15101272273) (lf 1080981572004003916) (lf 15101272273) (lf 15101272273)) (node (lf 3391789) (lf 1130534361642156102) (lf 3391789) (lf 3391789))) (node (node (lf 1261038683465875464) (lf 131955757965398) (lf 972891882009526342) (lf 1261038683465875464)) (node (lf 1630403) (lf 7896071250339426730030) (lf 1630403) (lf 1630403)) (node (lf 197919140266056) (lf 1130517864806744072) (lf 197919140266056) (lf 197919140266056)) (node (lf 3318163) (lf 972878683709046792) (lf 3318163) (lf 3318163))) (node (node (lf 127004935774343) (lf 100066027749404) (lf 127004935774343) (lf 127004935774343)) (node (lf 130306155323533) (lf 131953475567668) (lf 130306155323533) (lf 130306155323533)) (node (lf 16577880243) (lf 738675560972320788) (lf 16577880243) (lf 16577880243)) (node (lf 1008895937198424092) (lf 7674512145478718750734) (lf 1008895937198424092) (lf 1008895937198424092)))) (node (node (node (lf 2617319431) (lf 963869282075697204) (lf 1071939182068629526) (lf 2617319431)) (node (lf 64325255864357) (lf 1135012670488936512) (lf 64325255864357) (lf 64325255864357)) (node (lf 1810587) (lf 1135012667535769664) (lf 1810587) (lf 1810587)) (node (lf 3195139) (lf 16845176880) (lf 3195139) (lf 3195139))) (node (node (lf 1171593) (lf 16107462728) (lf 118758396723238) (lf 1171593)) (node (lf 2056363) (lf 1008900880974020652) (lf 2056363) (lf 2056363)) (node (lf 1876131) (lf 131956428505166) (lf 1876131) (lf 1876131)) (node (lf 3391803) (lf 129756868862060) (lf 3391803) (lf 3391803))) (node (node (lf 10537312397) (lf 139654083887171) (lf 1071975472529522768) (lf 10537312397)) (node (lf 1630279) (lf 9298077843139431333934) (lf 1630279) (lf 1630279)) (node (lf 132507057873101) (lf 698140415009931276) (lf 132507057873101) (lf 132507057873101)) (node (lf 3391851) (lf 936823496263729160) (lf 3391851) (lf 3391851))) (node (node (lf 101166412497032) (lf 85767142047772) (lf 101166412497032) (lf 101166412497032)) (node (lf 100949364644900102929465414) (lf 9372080995515052818484) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 69826975260759) (lf 1071941933398343700) (lf 69826975260759) (lf 69826975260759)) (node (lf 12215189667) (lf 7674593210272011567118) (lf 12215189667) (lf 12215189667)))) (node (node (node (lf 13355901063) (lf 12215148628) (lf 9076861016248450646038) (lf 13355901063)) (node (lf 9002857885867424759956) (lf 138549740404814) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6241820749) (lf 9372081002112122585152) (lf 6241820749) (lf 6241820749)) (node (lf 3244301) (lf 101165472481336) (lf 3244301) (lf 3244301))) (node (node (lf 1220629) (lf 1135019269370642508) (lf 1071971067906097200) (lf 1220629)) (node (lf 12953559197) (lf 1080981569856520236) (lf 12953559197) (lf 12953559197)) (node (lf 7315693605) (lf 9371954913417183887446) (lf 7315693605) (lf 7315693605)) (node (lf 3211591) (lf 1108015261108060268) (lf 3211591) (lf 3211591))) (node (node (lf 1351843) (lf 6641602571436743295004) (lf 1351843) (lf 1351843)) (node (lf 57729796874311) (lf 9372080992216517935150) (lf 57729796874311) (lf 57729796874311)) (node (lf 9298240007368015970476) (lf 137998105378828) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 3375485) (lf 5534689831825006821388) (lf 3375485) (lf 3375485))) (node (node (lf 90673421238059478307651596) (lf 1144000075715428380) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 16175079633) (lf 138550679928904) (lf 16175079633) (lf 16175079633)) (node (lf 140204310323383) (lf 1062934734277804054) (lf 140204310323383) (lf 140204310323383)) (node (lf 139651064332414) (lf 1107963581578412046) (lf 139651064332414) (lf 139651064332414)))))) (node (node (node (node (node (lf 286725) (lf 864785690951942188) (lf 6789077440436839301140) (lf 286725)) (node (lf 846771849111306380) (lf 1144000075715477532) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 5839151123) (lf 1008918478931624012) (lf 5839151123) (lf 5839151123)) (node (lf 16577896633) (lf 747687708499165220) (lf 16577896633) (lf 16577896633))) (node (node (lf 4899020805) (lf 123157516910659) (lf 747687705076613156) (lf 4899020805)) (node (lf 135802102669479) (lf 138549740404820) (lf 135802102669479) (lf 135802102669479)) (node (lf 8389369885) (lf 131955086164040) (lf 8389369885) (lf 8389369885)) (node (lf 3408153) (lf 1130534360702631992) (lf 3408153) (lf 3408153))) (node (node (lf 5704687637) (lf 117658683621454) (lf 7305793459875714990136) (lf 5704687637)) (node (lf 12684992669) (lf 9371954890327439704108) (lf 12684992669) (lf 12684992669)) (node (lf 15906676933) (lf 1144046261780856928) (lf 15906676933) (lf 15906676933)) (node (lf 3375437) (lf 7674485120582419595272) (lf 3375437) (lf 3375437))) (node (node (lf 10773132750418740527108) (lf 774704903049543708) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 57729259970569) (lf 1008906384169500724) (lf 57729259970569) (lf 57729259970569)) (node (lf 69826438324271) (lf 1107970729880502284) (lf 69826438324271) (lf 69826438324271)) (node (lf 3506557) (lf 7305649320498383061004) (lf 3506557) (lf 3506557)))) (node (node (node (lf 1597587) (lf 1144021519279570988) (lf 972878684514353172) (lf 1597587)) (node (lf 855780147877691534) (lf 131952939434028) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 65426780905495) (lf 1135024766056366166) (lf 65426780905495) (lf 65426780905495)) (node (lf 2056435) (lf 1130511269750145062) (lf 2056435) (lf 2056435))) (node (node (lf 9887797112474035109892) (lf 107215269249088) (lf 8707755005684329529380) (lf 9887797112474035109892)) (node (lf 12416639157) (lf 8264925065921484406828) (lf 12416639157) (lf 12416639157)) (node (lf 1040479) (lf 1144037459110920264) (lf 1040479) (lf 1040479)) (node (lf 3195173) (lf 1107993270875504708) (lf 3195173) (lf 3195173))) (node (node (lf 118209782145159) (lf 16107462740) (lf 8781587035567761784900) (lf 118209782145159)) (node (lf 1144019871287656622) (lf 100067235708974) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 16577847527) (lf 747682759421771784) (lf 16577847527) (lf 16577847527)) (node (lf 3539285) (lf 7305649318299359805448) (lf 3539285) (lf 3539285))) (node (node (lf 8412526040113556504708) (lf 819754098697338908) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 100344827939109294114947140) (lf 1008905279020531764) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132507124990160) (lf 118757658837006) (lf 132507124990160) (lf 132507124990160)) (node (lf 89620667236380) (lf 936825695286984716) (lf 89620667236380) (lf 89620667236380)))) (node (node (node (lf 13221568645) (lf 100067638272052) (lf 1062930883168501780) (lf 13221568645)) (node (lf 12148170899) (lf 112162401222732) (lf 12148170899) (lf 12148170899)) (node (lf 15101272279) (lf 918839882334961728) (lf 15101272279) (lf 15101272279)) (node (lf 1148555360443678910) (lf 1130538757541249062) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 5301723147) (lf 112155286896675) (lf 118758396264486) (lf 5301723147)) (node (lf 1548459) (lf 1135007173199233068) (lf 1548459) (lf 1548459)) (node (lf 876647) (lf 9371954907919625748556) (lf 876647) (lf 876647)) (node (lf 3178801) (lf 114359612014672) (lf 3178801) (lf 3178801))) (node (node (lf 1286299) (lf 1144031964036055126) (lf 9076734941847163109446) (lf 1286299)) (node (lf 55531042086981) (lf 918829986596061230) (lf 55531042086981) (lf 55531042086981)) (node (lf 16040960235) (lf 1062934733338279944) (lf 16040960235) (lf 16040960235)) (node (lf 3514795) (lf 882780300735184904) (lf 3514795) (lf 3514795))) (node (node (lf 8486322021408760414342) (lf 1135007172125491228) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8117504253868195217548) (lf 1135006070466052148) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 68727329169461) (lf 1130511268542185492) (lf 68727329169461) (lf 68727329169461)) (node (lf 1134996726765027356) (lf 972859992413749262) (lf 1134996726765027356) (lf 1134996726765027356)))) (node (node (node (lf 2617434119) (lf 1135014320561684532) (lf 7674728322658879438870) (lf 2617434119)) (node (lf 93091568025198314593222676) (lf 117659019165768) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1728715) (lf 1135012667535818816) (lf 1728715) (lf 1728715)) (node (lf 3449251) (lf 134150821412912) (lf 3449251) (lf 3449251))) (node (node (lf 1712269) (lf 112163272900684) (lf 891820483057057840) (lf 1712269)) (node (lf 4362575917) (lf 8265060173910305767468) (lf 4362575917) (lf 4362575917)) (node (lf 1990891) (lf 1144052852273938510) (lf 1990891) (lf 1990891)) (node (lf 3375425) (lf 129752774836328) (lf 3375425) (lf 3375425))) (node (node (lf 157236471513110) (lf 810740302372831260) (lf 1107999865462128720) (lf 157236471513110)) (node (lf 98531217821732469624815622) (lf 131953072963630) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 132507057823949) (lf 85221546786828) (lf 132507057823949) (lf 132507057823949)) (node (lf 3244399) (lf 118756383457288) (lf 3244399) (lf 3244399))) (node (node (lf 11745452171) (lf 1144000075715379228) (lf 11745452171) (lf 11745452171)) (node (lf 1712209) (lf 963875885588070464) (lf 1712209) (lf 1712209)) (node (lf 16577880279) (lf 85222217875478) (lf 16577880279) (lf 16577880279)) (node (lf 13087604808) (lf 7305793436785970806798) (lf 13087604808) (lf 13087604808))))) (node (node (node (node (lf 1138821) (lf 918828887084204067) (lf 972859992816402452) (lf 1138821)) (node (lf 8707709974640019669132) (lf 1080987066340999196) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1089988771729391762) (lf 12214501454) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16510779576) (lf 891802896575283236) (lf 16510779576) (lf 16510779576))) (node (node (lf 92368171745412) (lf 16107724982) (lf 118758262046756) (lf 92368171745412)) (node (lf 135801968320663) (lf 1144031964371599446) (lf 135801968320663) (lf 135801968320663)) (node (lf 16980353229) (lf 138546787237960) (lf 16980353229) (lf 16980353229)) (node (lf 3391773) (lf 1130517868833275972) (lf 3391773) (lf 3391773))) (node (node (lf 810733704834072708) (lf 123158389325902) (lf 891813888269008952) (lf 810733704834072708)) (node (lf 4362592303) (lf 819754099905298478) (lf 4362592303) (lf 4362592303)) (node (lf 15369543845) (lf 85221547401228) (lf 15369543845) (lf 15369543845)) (node (lf 3539277) (lf 666607514862911496) (lf 3539277) (lf 3539277))) (node (node (lf 99517413531813) (lf 1080958479038251036) (lf 99517413531813) (lf 99517413531813)) (node (lf 99740291179273090748661770) (lf 864790089333997620) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 132507192090799) (lf 1130485979371716622) (lf 132507192090799) (lf 132507192090799)) (node (lf 3342721) (lf 891789696731316236) (lf 3342721) (lf 3342721)))) (node (node (node (lf 1409359877) (lf 95662343831587) (lf 7674728321559367811092) (lf 1409359877)) (node (lf 1071961176664227982) (lf 95668786544686) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 119311441748167) (lf 1144037462869262432) (lf 119311441748167) (lf 119311441748167)) (node (lf 8389566525) (lf 1130517866820010022) (lf 8389566525) (lf 8389566525))) (node (node (lf 13758472331) (lf 963875884313002048) (lf 936838889426518052) (lf 13758472331)) (node (lf 106115288703145) (lf 7527082324569524437036) (lf 106115288703145) (lf 106115288703145)) (node (lf 1843297) (lf 1008918473160114252) (lf 1843297) (lf 1843297)) (node (lf 3326245) (lf 118760544624710) (lf 3326245) (lf 3326245))) (node (node (lf 963870385950048390) (lf 138546787287107) (lf 1062968272469459012) (lf 963870385950048390)) (node (lf 12953559225) (lf 131953610571822) (lf 12953559225) (lf 12953559225)) (node (lf 16577781927) (lf 828747552714588168) (lf 16577781927) (lf 16577781927)) (node (lf 3473751) (lf 972868788104249352) (lf 3473751) (lf 3473751))) (node (node (lf 10847144907794593103878) (lf 8264952078723155656732) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 114912724082885) (lf 7896125296833490157620) (lf 114912724082885) (lf 114912724082885)) (node (lf 16175186128) (lf 1071941932995690510) (lf 16175186128) (lf 16175186128)) (node (lf 85767142006812) (lf 1062968268711362572) (lf 85767142006812) (lf 85767142006812)))) (node (node (node (lf 11074183301) (lf 878307492533633076) (lf 7305649325995941199894) (lf 11074183301)) (node (lf 16308920467) (lf 123157517500512) (lf 16308920467) (lf 16308920467)) (node (lf 778323) (lf 1080976073640476736) (lf 778323) (lf 778323)) (node (lf 8523849825) (lf 108862053597232) (lf 8523849825) (lf 8523849825))) (node (node (lf 9961593105863866925062) (lf 13086867528) (lf 7674737338654227218470) (lf 9961593105863866925062)) (node (lf 1564843) (lf 864785692092792876) (lf 1564843) (lf 1564843)) (node (lf 942147) (lf 123151745450062) (lf 942147) (lf 942147)) (node (lf 3326257) (lf 1130534362313244752) (lf 3326257) (lf 3326257))) (node (node (lf 33537050976269) (lf 131956429316192) (lf 1108004268877463622) (lf 33537050976269)) (node (lf 97926681115941660810297348) (lf 1135002771931070510) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040943787) (lf 1098963530357309448) (lf 16040943787) (lf 16040943787)) (node (lf 3342691) (lf 7674737322161552801800) (lf 3342691) (lf 3342691))) (node (node (lf 101716168335497) (lf 864776895597117468) (lf 101716168335497) (lf 101716168335497)) (node (lf 8707854109071898083468) (lf 9298122882434240004148) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104664576181) (lf 1130517865612050452) (lf 139104664576181) (lf 139104664576181)) (node (lf 1144003926019784732) (lf 7231862345302922264590) (lf 1144003926019784732) (lf 1144003926019784732)))) (node (node (node (lf 10134560903) (lf 105565331415104) (lf 972886381230080022) (lf 10134560903)) (node (lf 134702591025317) (lf 139649252048968) (lf 134702591025317) (lf 134702591025317)) (node (lf 1663131) (lf 9298122889031309770816) (lf 1663131) (lf 1663131)) (node (lf 3178761) (lf 882806692436803640) (lf 3178761) (lf 3178761))) (node (node (lf 1543675923) (lf 963882476215304259) (lf 936857579513495600) (lf 1543675923)) (node (lf 4094074909) (lf 1008900880974069804) (lf 4094074909) (lf 4094074909)) (node (lf 8929278100447367282850) (lf 1135030259721961556) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3547567) (lf 134150821412968) (lf 3547567) (lf 3547567))) (node (node (lf 1843357) (lf 92369446404124) (lf 130856380121192) (lf 1843357)) (node (lf 117661100425350) (lf 9298122879135705120814) (lf 117661100425350) (lf 117661100425350)) (node (lf 132507057627309) (lf 1130511268005314572) (lf 132507057627309) (lf 132507057627309)) (node (lf 3162487) (lf 1062924286098735112) (lf 3162487) (lf 3162487))) (node (node (lf 24741897609229) (lf 1080976071224557596) (lf 24741897609229) (lf 24741897609229)) (node (lf 53331750395977) (lf 1144019870683217984) (lf 53331750395977) (lf 53331750395977)) (node (lf 17114783927) (lf 1130511268676403222) (lf 17114783927) (lf 17114783927)) (node (lf 123156577935456) (lf 972886380693209102) (lf 123156577935456) (lf 123156577935456))))) (node (node (node (node (lf 1138823) (lf 107213927071788) (lf 7674584206371291693076) (lf 1138823)) (node (lf 26941189316623) (lf 1144046257217454108) (lf 26941189316623) (lf 26941189316623)) (node (lf 12544200348022960848916) (lf 138550679928910) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 16376332472) (lf 90170356203556) (lf 16376332472) (lf 16376332472))) (node (node (lf 13624254603) (lf 139650191876222) (lf 828752498369429540) (lf 13624254603)) (node (lf 9076626847213796245654) (lf 138554572603516) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510338135) (lf 138546787287112) (lf 6510338135) (lf 6510338135)) (node (lf 3522845) (lf 107762542248004) (lf 3522845) (lf 3522845))) (node (node (lf 810733704834072708) (lf 138551552344142) (lf 972886384317087812) (lf 810733704834072708)) (node (lf 8523341871) (lf 7896017207143898185774) (lf 8523341871) (lf 8523341871)) (node (lf 7986815079) (lf 1130480481410842632) (lf 7986815079) (lf 7986815079)) (node (lf 3539279) (lf 972858892499451912) (lf 3539279) (lf 3539279))) (node (node (lf 125906229469349) (lf 7084333436405832597532) (lf 125906229469349) (lf 125906229469349)) (node (lf 1053954476615417994) (lf 7896071253637961613364) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 140203773485231) (lf 85221681004558) (lf 140203773485231) (lf 140203773485231)) (node (lf 810733699330375708) (lf 7674728317161321299980) (lf 810733699330375708) (lf 810733699330375708)))) (node (node (node (lf 2483134469) (lf 95663149309998) (lf 972886381095862292) (lf 2483134469)) (node (lf 167129056133164) (lf 1144009974139043886) (lf 167129056133164) (lf 167129056133164)) (node (lf 135804250415255) (lf 918839882200711232) (lf 135804250415255) (lf 135804250415255)) (node (lf 1139548161054703804) (lf 137999850209318) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 13758603405) (lf 1008913531800387648) (lf 9076734923155465437220) (lf 13758603405)) (node (lf 864792845495992488) (lf 9297969755648862617644) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 15101321425) (lf 131955086229580) (lf 15101321425) (lf 15101321425)) (node (lf 3260711) (lf 1062958374113345606) (lf 3260711) (lf 3260711))) (node (node (lf 3825393685) (lf 139651063988308) (lf 1098986069003403332) (lf 3825393685)) (node (lf 614467) (lf 7527136368864564609070) (lf 614467) (lf 614467)) (node (lf 197919140266084) (lf 891797947497889800) (lf 197919140266084) (lf 197919140266084)) (node (lf 3440987) (lf 7231952413996934955016) (lf 3440987) (lf 3440987))) (node (node (lf 127005338443943) (lf 864791194482769948) (lf 127005338443943) (lf 127005338443943)) (node (lf 121510062301381) (lf 9371864822732938641460) (lf 121510062301381) (lf 121510062301381)) (node (lf 16443662547) (lf 698140415546802196) (lf 16443662547) (lf 16443662547)) (node (lf 107212853379100) (lf 6051198666989325418510) (lf 107212853379100) (lf 107212853379100)))) (node (node (node (lf 1105927) (lf 98966985932852) (lf 972868789043773462) (lf 1105927)) (node (lf 31339638579221) (lf 963875884648546368) (lf 31339638579221) (lf 31339638579221)) (node (lf 1810643) (lf 963875879145553984) (lf 1810643) (lf 1810643)) (node (lf 211114554818624) (lf 14496784432) (lf 211114554818624) (lf 211114554818624))) (node (node (lf 9597722761) (lf 117658683621448) (lf 936839988938145830) (lf 9597722761)) (node (lf 1466523) (lf 9371810775139363586092) (lf 1466523) (lf 1466523)) (node (lf 1925349) (lf 131955757334606) (lf 1925349) (lf 1925349)) (node (lf 3227961) (lf 1130538760359821392) (lf 3227961) (lf 3227961))) (node (node (lf 1279072875734867988) (lf 1144037463741677664) (lf 9076861042636729712710) (lf 1279072875734867988)) (node (lf 1026932878448541828) (lf 7896125293534955274286) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 13429720636300764741676) (lf 698136016963354636) (lf 13429720636300764741676) (lf 13429720636300764741676)) (node (lf 3260777) (lf 9002902895471056437256) (lf 3260777) (lf 3260777))) (node (node (lf 92919873962120) (lf 9298023790048298139676) (lf 92919873962120) (lf 92919873962120)) (node (lf 43435743043599) (lf 9371954894725486215220) (lf 43435743043599) (lf 43435743043599)) (node (lf 139104664461493) (lf 137998642249748) (lf 139104664461493) (lf 139104664461493)) (node (lf 94569274826796) (lf 738668411193950222) (lf 94569274826796) (lf 94569274826796)))) (node (node (node (lf 11208351879) (lf 112163273752652) (lf 8707800033984021921814) (lf 11208351879)) (node (lf 134702322458773) (lf 1144026466813460556) (lf 134702322458773) (lf 134702322458773)) (node (lf 6510321741) (lf 9371954901322555981888) (lf 6510321741) (lf 6510321741)) (node (lf 3326217) (lf 936849887965347896) (lf 3326217) (lf 3326217))) (node (node (lf 12013723795) (lf 1008918479804039244) (lf 118761215098928) (lf 12013723795)) (node (lf 8389107741) (lf 1008900880974118956) (lf 8389107741) (lf 8389107741)) (node (lf 7047258181) (lf 1144052852273938516) (lf 7047258181) (lf 7047258181)) (node (lf 3293509) (lf 1071986464089030764) (lf 3293509) (lf 3293509))) (node (node (lf 303139) (lf 1134999475544096796) (lf 1108019656671527016) (lf 303139)) (node (lf 44535120453701) (lf 9371954891426951331886) (lf 44535120453701) (lf 44535120453701)) (node (lf 9298240007368016167116) (lf 1130517865075179532) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3449251) (lf 9076861008551869251592) (lf 3449251) (lf 3449251))) (node (node (lf 59926403915789) (lf 1008892084881047580) (lf 59926403915789) (lf 59926403915789)) (node (lf 132506252353741) (lf 117659958689864) (lf 132506252353741) (lf 132506252353741)) (node (lf 140204310421719) (lf 1130517865746268182) (lf 140204310421719) (lf 140204310421719)) (node (lf 138549740724348) (lf 8781587005880947834894) (lf 138549740724348) (lf 138549740724348))))) (node (node (node (node (lf 1204363) (lf 1008913530458210348) (lf 81370840170516) (lf 1204363)) (node (lf 61026049777679) (lf 94569274867756) (lf 61026049777679) (lf 61026049777679)) (node (lf 12544308438262509764628) (lf 138550679928916) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 1007731) (lf 1107975678689460260) (lf 1007731) (lf 1007731))) (node (node (lf 42333143932933) (lf 918839882200670272) (lf 882795693897973796) (lf 42333143932933)) (node (lf 4362543157) (lf 7084333445201925619756) (lf 4362543157) (lf 4362543157)) (node (lf 6376054863) (lf 1135024762163740744) (lf 6376054863) (lf 6376054863)) (node (lf 3473695) (lf 1071964473856475204) (lf 3473695) (lf 3473695))) (node (node (lf 188423) (lf 117658683621460) (lf 9076689904751377694788) (lf 188423)) (node (lf 17114341567) (lf 9371756733043346669614) (lf 17114341567) (lf 17114341567)) (node (lf 7449927719) (lf 1130484879457419272) (lf 7449927719) (lf 7449927719)) (node (lf 3375445) (lf 7305586267904576503816) (lf 3375445) (lf 3375445))) (node (node (lf 125906229436549) (lf 8264925057125391384604) (lf 125906229436549) (lf 125906229436549)) (node (lf 59928820162629) (lf 9371810779537410097204) (lf 59928820162629) (lf 59928820162629)) (node (lf 1144046262788374702) (lf 891797947900542990) (lf 1144046262788374702) (lf 1144046262788374702)) (node (lf 864780749122306076) (lf 972886380558991372) (lf 864780749122306076) (lf 864780749122306076)))) (node (node (node (lf 4630814725) (lf 131953072824366) (lf 8707800032884510294036) (lf 4630814725)) (node (lf 1466419) (lf 1008905283852566580) (lf 1466419) (lf 1466419)) (node (lf 9076798002144061571222) (lf 1008911876090298432) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2089087) (lf 1130534359494672422) (lf 2089087) (lf 2089087))) (node (node (lf 112711552966797) (lf 1135012667535679552) (lf 1098968476817358884) (lf 112711552966797)) (node (lf 417835) (lf 100067101491244) (lf 417835) (lf 417835)) (node (lf 1013431976714764496) (lf 9298122895628379537484) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3457325) (lf 1098987171132375110) (lf 3457325) (lf 3457325))) (node (node (lf 153933104447496) (lf 131955757334595) (lf 936857581124190278) (lf 153933104447496)) (node (lf 1663171) (lf 8265006131814288850990) (lf 1663171) (lf 1663171)) (node (lf 197919140249672) (lf 118757658787848) (lf 197919140249672) (lf 197919140249672)) (node (lf 3375457) (lf 828737105206640648) (lf 3375457) (lf 3375457))) (node (node (lf 100617059360903) (lf 100066027798556) (lf 100617059360903) (lf 100617059360903)) (node (lf 130306960629957) (lf 1144013269854961716) (lf 130306960629957) (lf 130306960629957)) (node (lf 9224480056519836713138) (lf 747682760227078164) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 1008892084880957468) (lf 666610817155891214) (lf 1008892084880957468) (lf 1008892084880957468)))) (node (node (node (lf 4764803079) (lf 1008905279020490804) (lf 7305739397988488773654) (lf 4764803079)) (node (lf 64325255864341) (lf 1144019869743693888) (lf 64325255864341) (lf 64325255864341)) (node (lf 1827027) (lf 1144019866924728384) (lf 1827027) (lf 1827027)) (node (lf 3219847) (lf 129752774836272) (lf 3219847) (lf 3219847))) (node (node (lf 14026924169) (lf 16107724872) (lf 1071975469710950438) (lf 14026924169)) (node (lf 2056347) (lf 1135001672419442732) (lf 2056347) (lf 2056347)) (node (lf 1925351) (lf 1135030259721961550) (lf 1925351) (lf 1925351)) (node (lf 3473723) (lf 138004548747372) (lf 3473723) (lf 3473723))) (node (node (lf 14832345229) (lf 139654084452478) (lf 1108004269548552272) (lf 14832345229)) (node (lf 47834058006599) (lf 9371864819434403758126) (lf 47834058006599) (lf 47834058006599)) (node (lf 132507057873069) (lf 1130485979237498892) (lf 132507057873069) (lf 132507057873069)) (node (lf 3195245) (lf 8707800026287440527368) (lf 3195245) (lf 3195245))) (node (node (lf 3154485291) (lf 85767544700956) (lf 3154485291) (lf 3154485291)) (node (lf 100948774286038799349235726) (lf 105565330669632) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 13798732086116386390102) (lf 1130534358286712852) (lf 13798732086116386390102) (lf 13798732086116386390102)) (node (lf 13087719592) (lf 972868788506902542) (lf 13087719592) (lf 13087719592)))) (node (node (node (lf 13356032135) (lf 12214501443) (lf 7231871364596804927524) (lf 13356032135)) (node (lf 9002839869819446395028) (lf 139649252048974) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8389369941) (lf 112155421147208) (lf 8389369941) (lf 8389369941)) (node (lf 3162383) (lf 138001058168888) (lf 3162383) (lf 3162383))) (node (node (lf 1946329107) (lf 1144026463994478659) (lf 14496366640) (lf 1946329107)) (node (lf 16980123837) (lf 9298122878036193493036) (lf 16980123837) (lf 16980123837)) (node (lf 7852564549) (lf 1135039061855010902) (lf 7852564549) (lf 7852564549)) (node (lf 3227975) (lf 1130538762238869612) (lf 3227975) (lf 3227975))) (node (node (lf 1368227) (lf 819749700650762268) (lf 1368227) (lf 1368227)) (node (lf 44535120453641) (lf 864791196093382708) (lf 44535120453641) (lf 44535120453641)) (node (lf 9298226494919463764140) (lf 1062934733606715404) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3391869) (lf 7231790286609372577804) (lf 3391869) (lf 3391869))) (node (node (lf 90673421238057828838834188) (lf 963856087936303132) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 131956429430988) (lf 139650191573064) (lf 131956429430988) (lf 131956429430988)) (node (lf 140204310192311) (lf 1130533258909286422) (lf 140204310192311) (lf 140204310192311)) (node (lf 783720896249823267) (lf 9076861011850404134926) (lf 783720896249823267) (lf 783720896249823267)))))) (node (node (node (node (node (lf 548871) (lf 878307491996762156) (lf 7231799298206673846292) (lf 548871)) (node (lf 1062952877763674276) (lf 1080981568782778396) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 16309215443) (lf 131955087032396) (lf 16309215443) (lf 16309215443)) (node (lf 16577667257) (lf 90170355744804) (lf 16577667257) (lf 16577667257))) (node (node (lf 1188989884648439812) (lf 123158390030432) (lf 9076545771971115532324) (lf 1188989884648439812)) (node (lf 135802102669463) (lf 1008923975550238806) (lf 135802102669463) (lf 135802102669463)) (node (lf 15101305037) (lf 1135019264605519944) (lf 15101305037) (lf 15101305037)) (node (lf 3424537) (lf 891820488761327684) (lf 3424537) (lf 3424537))) (node (node (lf 46732801187861) (lf 117653516173379) (lf 7674728341350577111096) (lf 46732801187861)) (node (lf 16980091053) (lf 1135039059036438572) (lf 16980091053) (lf 16980091053)) (node (lf 15906676901) (lf 9372081019704308629600) (lf 15906676901) (lf 15906676901)) (node (lf 3391821) (lf 972855593964519432) (lf 3391821) (lf 3391821))) (node (node (lf 10773348923200854310916) (lf 774704903452196892) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 57729796874249) (lf 131953610620980) (lf 57729796874249) (lf 57729796874249)) (node (lf 69826438094895) (lf 1130538755796418572) (lf 69826438094895) (lf 69826438094895)) (node (lf 3539325) (lf 7674584201973245181964) (lf 3539325) (lf 3539325)))) (node (node (node (lf 7158066364012550996100) (lf 100067236405294) (lf 828743702276407316) (lf 7158066364012550996100)) (node (lf 1071961176664260774) (lf 100067236446254) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 12617996332616565440534) (lf 1144031965311123542) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 2056427) (lf 891803996086911014) (lf 2056427) (lf 2056427))) (node (node (lf 9887797121270128132100) (lf 105564055699520) (lf 9002902910864219226148) (lf 9887797121270128132100)) (node (lf 106115288719529) (lf 1080959579623637036) (lf 106115288719529) (lf 106115288719529)) (node (lf 15101321431) (lf 138554572243016) (lf 15101321431) (lf 15101321431)) (node (lf 3227941) (lf 1130538759554515012) (lf 3227941) (lf 3227941))) (node (node (lf 100065692762246) (lf 16106815555) (lf 9002947964452679057476) (lf 100065692762246)) (node (lf 1581121) (lf 100067235758126) (lf 1581121) (lf 1581121)) (node (lf 16040911047) (lf 1130494775062216712) (lf 16040911047) (lf 16040911047)) (node (lf 3359063) (lf 7674584199774221926408) (lf 3359063) (lf 3359063))) (node (node (lf 1368103) (lf 7084360458003596869660) (lf 1368103) (lf 1368103)) (node (lf 100344237589254090412032012) (lf 131953475518516) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16175186156) (lf 85221681463310) (lf 16175186156) (lf 16175186156)) (node (lf 107212853280796) (lf 8707800028486463782924) (lf 107212853280796) (lf 107212853280796)))) (node (node (node (lf 10000375941) (lf 107214598996020) (lf 9076861015148939018260) (lf 10000375941)) (node (lf 16308936883) (lf 12215189582) (lf 16308936883) (lf 16308936883)) (node (lf 15034163414) (lf 918839882737614912) (lf 15034163414) (lf 15034163414)) (node (lf 1148555360443547838) (lf 101165472088112) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 3154239495) (lf 112161125400648) (lf 7305793449980110340134) (lf 3154239495)) (node (lf 1548443) (lf 1144014372453990444) (lf 1548443) (lf 1548443)) (node (lf 843843) (lf 1135039061183922252) (lf 843843) (lf 843843)) (node (lf 3211569) (lf 138002668781648) (lf 3211569) (lf 3211569))) (node (node (lf 1269907) (lf 1144031961552699459) (lf 118760544206918) (lf 1269907)) (node (lf 46734412128261) (lf 95662746697774) (lf 46734412128261) (lf 46734412128261)) (node (lf 15906726091) (lf 1130533257969762312) (lf 15906726091) (lf 15906726091)) (node (lf 3539297) (lf 8707745983091911983112) (lf 3539297) (lf 3539297))) (node (node (lf 8486322024707295297670) (lf 1144014371380248604) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8707800064226900869260) (lf 1144013269855010868) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 13724904574675183108148) (lf 891797948303196180) (lf 13724904574675183108148) (lf 13724904574675183108148)) (node (lf 1134992876326379548) (lf 8781325797102559870990) (lf 1134992876326379548) (lf 1134992876326379548)))) (node (node (node (lf 4764917767) (lf 1144013272338382900) (lf 972885281718435862) (lf 4764917767)) (node (lf 99517816152213) (lf 123156577386568) (lf 99517816152213) (lf 99517816152213)) (node (lf 2056403) (lf 1144019866924777536) (lf 2056403) (lf 2056403)) (node (lf 3482023) (lf 138005084799024) (lf 3482023) (lf 3482023))) (node (node (lf 1712265) (lf 112161125466188) (lf 936856480001851440) (lf 1712265)) (node (lf 4362575901) (lf 1080976072298299436) (lf 4362575901) (lf 4362575901)) (node (lf 1925315) (lf 131955757334612) (lf 1925315) (lf 1925315)) (node (lf 3408193) (lf 138004547862632) (lf 3408193) (lf 3408193))) (node (node (lf 157236471513102) (lf 100066833694748) (lf 9003074071839315427408) (lf 157236471513102)) (node (lf 98531217821735768159698950) (lf 1144009971320127534) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 132507057823917) (lf 828747552983023628) (lf 132507057823917) (lf 132507057823917)) (node (lf 3285391) (lf 1062968268442927112) (lf 3285391) (lf 3285391))) (node (node (lf 15772016811) (lf 918820091528314908) (lf 15772016811) (lf 15772016811)) (node (lf 44535523156041) (lf 1008911881861857344) (lf 44535523156041) (lf 44535523156041)) (node (lf 16577880247) (lf 137998776008726) (lf 16577880247) (lf 16577880247)) (node (lf 13087604814) (lf 972885281181564942) (lf 13087604814) (lf 13087604814))))) (node (node (node (node (lf 1204357) (lf 918828892922937388) (lf 675621314945531924) (lf 1204357)) (node (lf 1062952877763625100) (lf 9298167905236374257692) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 64327135158341) (lf 117659958689870) (lf 64327135158341) (lf 64327135158341)) (node (lf 135256306548920) (lf 1130512369127571492) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 1006739467) (lf 138550680248444) (lf 90166933192740) (lf 1006739467)) (node (lf 7010591510958326464662) (lf 131956429095008) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14832738461) (lf 139646433083464) (lf 14832738461) (lf 14832738461)) (node (lf 3440925) (lf 118760410406980) (lf 3440925) (lf 3440925))) (node (node (lf 85771907383428) (lf 16106766403) (lf 936849884542795832) (lf 85771907383428)) (node (lf 532543) (lf 7084360467899201519662) (lf 532543) (lf 532543)) (node (lf 1099008066820014244) (lf 90170356359204) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3359055) (lf 7231790284410349322248) (lf 3359055) (lf 3359055))) (node (node (lf 95119098552453) (lf 9297933718055750565916) (lf 95119098552453) (lf 95119098552453)) (node (lf 15772262603) (lf 7527136372163099492404) (lf 15772262603) (lf 15772262603)) (node (lf 140203907735783) (lf 738675560569667598) (lf 140203907735783) (lf 140203907735783)) (node (lf 783712101566103580) (lf 936825693676109836) (lf 783712101566103580) (lf 783712101566103580)))) (node (node (node (lf 2483101701) (lf 918841538044854318) (lf 972885281584218132) (lf 2483101701)) (node (lf 8781505959233624260750) (lf 1008901985317683246) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 122610110881991) (lf 138554572718204) (lf 122610110881991) (lf 122610110881991)) (node (lf 114852565098911132447113276) (lf 118758397141030) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 11610988677) (lf 963875879145463872) (lf 8707800041680603316260) (lf 11610988677)) (node (lf 12953526453) (lf 810742496564248620) (lf 12953526453) (lf 12953526453)) (node (lf 6510321745) (lf 131955086180428) (lf 6510321745) (lf 6510321745)) (node (lf 3162407) (lf 138003206422598) (lf 3162407) (lf 3162407))) (node (node (lf 117659959222406) (lf 138551552344148) (lf 1071975471724216388) (lf 117659959222406)) (node (lf 106115624304824) (lf 1135007173333450798) (lf 106115624304824) (lf 106115624304824)) (node (lf 15503777959) (lf 1130504670667014152) (lf 15503777959) (lf 15503777959)) (node (lf 3539287) (lf 891787497708060680) (lf 3539287) (lf 3539287))) (node (node (lf 1324114368157466630) (lf 1080962877084827676) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 130305886871749) (lf 8265060178308352278580) (lf 130305886871749) (lf 130305886871749)) (node (lf 16175169744) (lf 1130534357884059662) (lf 16175169744) (lf 16175169744)) (node (lf 107212853329948) (lf 1062926485121990668) (lf 107212853329948) (lf 107212853329948)))) (node (node (node (lf 13221666949) (lf 98966985834548) (lf 7674584207470803320854) (lf 13221666949)) (node (lf 8929043885775664726162) (lf 16107618472) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 680011) (lf 9298077853035035983936) (lf 680011) (lf 680011)) (node (lf 8523849793) (lf 138001997414448) (lf 8523849793) (lf 8523849793))) (node (node (lf 11745222795) (lf 10939433032) (lf 972886382303821862) (lf 11745222795)) (node (lf 1564827) (lf 8265006130714777223212) (lf 1564827) (lf 1564827)) (node (lf 942115) (lf 16106815566) (lf 942115) (lf 942115)) (node (lf 3195187) (lf 1098992668690514000) (lf 3195187) (lf 3195187))) (node (node (lf 51129237020685) (lf 1135030259721961539) (lf 1062958370959196230) (lf 51129237020685)) (node (lf 97926681115943859833552900) (lf 1144009971320029230) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 9224444023324234301610) (lf 1130537656016338952) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3178857) (lf 972886380290555912) (lf 3178857) (lf 3178857))) (node (node (lf 101716168319113) (lf 864776895999770652) (lf 101716168319113) (lf 101716168319113)) (node (lf 61028331806791) (lf 9371909858729212428340) (lf 61028331806791) (lf 61028331806791)) (node (lf 16980549861) (lf 118757658886164) (lf 16980549861) (lf 16980549861)) (node (lf 1144000075715338268) (lf 7305649321597894688782) (lf 1144000075715338268) (lf 1144000075715338268)))) (node (node (node (lf 11208302727) (lf 105565330628672) (lf 891795196571336726) (lf 11208302727)) (node (lf 134702591025301) (lf 1008918477992099916) (lf 134702591025301) (lf 134702591025301)) (node (lf 9224371956932425629850) (lf 9371909865326282195008) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3211529) (lf 1130511270958104632) (lf 3211529) (lf 3211529))) (node (node (lf 10134659219) (lf 963882483530252364) (lf 118760543928368) (lf 10134659219)) (node (lf 8389107765) (lf 131952938696748) (lf 8389107765) (lf 8389107765)) (node (lf 1876069) (lf 1144037459110920276) (lf 1876069) (lf 1876069)) (node (lf 3178821) (lf 138005084799080) (lf 3178821) (lf 3178821))) (node (node (lf 15101075613) (lf 963862689703706652) (lf 135254426697832) (lf 15101075613)) (node (lf 126457193447558) (lf 9371909855430677545006) (lf 126457193447558) (lf 126457193447558)) (node (lf 139104127590605) (lf 891797947766325260) (lf 139104127590605) (lf 139104127590605)) (node (lf 3252619) (lf 1071931485487693832) (lf 3252619) (lf 3252619))) (node (node (lf 26941055082509) (lf 9298077833243826683932) (lf 26941055082509) (lf 26941055082509)) (node (lf 1513254010252525640) (lf 112162400469064) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 16577781975) (lf 891797948437413910) (lf 16577781975) (lf 16577781975)) (node (lf 123156577386563) (lf 891790798524825614) (lf 123156577386563) (lf 123156577386563))))) (node (node (node (node (lf 1204359) (lf 94563637682220) (lf 738671709728833556) (lf 1204359)) (node (lf 61026184060967) (lf 9372080982320913285148) (lf 61026184060967) (lf 61026184060967)) (node (lf 12544308438262509879316) (lf 139650191573070) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 2056315) (lf 90168208719908) (lf 2056315) (lf 2056315))) (node (node (lf 7453250302387237781643) (lf 139651064447102) (lf 7305793448880598712356) (lf 7453250302387237781643)) (node (lf 9076653869361651826838) (lf 139654084231294) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510338127) (lf 139646433132616) (lf 6510338127) (lf 6510338127)) (node (lf 3359007) (lf 138001863475268) (lf 3359007) (lf 3359007))) (node (node (lf 98966516703364) (lf 139646433083459) (lf 891820485338775620) (lf 98966516703364)) (node (lf 1040447) (lf 8264952088618760306734) (lf 1040447) (lf 1040447)) (node (lf 7047274567) (lf 698136016694919176) (lf 7047274567) (lf 7047274567)) (node (lf 3178833) (lf 666607518621007880) (lf 3178833) (lf 3178833))) (node (node (lf 125905424130181) (lf 783712101901647900) (lf 125905424130181) (lf 125905424130181)) (node (lf 1679437) (lf 8265006135112823734324) (lf 1679437) (lf 1679437)) (node (lf 140203773452463) (lf 137998239137806) (lf 140203773452463) (lf 140203773452463)) (node (lf 100066498150428) (lf 972885281047347212) (lf 100066498150428) (lf 100066498150428)))) (node (node (node (lf 4630618117) (lf 963865988708352046) (lf 891794097059708948) (lf 4630618117)) (node (lf 1369129474381430828) (lf 100067639099444) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 135804116066455) (lf 105558351347776) (lf 135804116066455) (lf 135804116066455)) (node (lf 1139548161054572732) (lf 1062940781927301158) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 13758734477) (lf 131954280783936) (lf 118758262505508) (lf 13758734477)) (node (lf 516157) (lf 9371756731943835041836) (lf 516157) (lf 516157)) (node (lf 15101305049) (lf 1135019264605585484) (lf 15101305049) (lf 15101305049)) (node (lf 3309863) (lf 1130533262130511942) (lf 3309863) (lf 3309863))) (node (node (lf 3825393673) (lf 1008923970718318659) (lf 1107993268392362052) (lf 3825393673)) (node (lf 680003) (lf 864786791201767470) (lf 680003) (lf 680003)) (node (lf 1621353597059760200) (lf 1130512367248523272) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3473755) (lf 7305739390291907379208) (lf 3473755) (lf 3473755))) (node (node (lf 100616656707719) (lf 100066027700252) (lf 100616656707719) (lf 100616656707719)) (node (lf 130306155323589) (lf 963869282075787316) (lf 130306155323589) (lf 130306155323589)) (node (lf 16443662515) (lf 675621316220600340) (lf 16443662515) (lf 16443662515)) (node (lf 963859940924637212) (lf 6789068429939049660430) (lf 963859940924637212) (lf 963859940924637212)))) (node (node (node (lf 1006706695) (lf 98961684193332) (lf 8781397859094644441110) (lf 1006706695)) (node (lf 64324987412517) (lf 1008911880922333248) (lf 64324987412517) (lf 64324987412517)) (node (lf 1810635) (lf 1008911876090347584) (lf 1810635) (lf 1810635)) (node (lf 3162371) (lf 16846094384) (lf 3162371) (lf 3162371))) (node (node (lf 1171597) (lf 117660831105096) (lf 8707800042780114944038) (lf 1171597)) (node (lf 2056371) (lf 918828887084433452) (lf 2056371) (lf 2056371)) (node (lf 1990885) (lf 1135024762163740750) (lf 1990885) (lf 1990885)) (node (lf 3277113) (lf 14496784488) (lf 3277113) (lf 3277113))) (node (node (lf 1279072875734867980) (lf 138554572243011) (lf 118761215295568) (lf 1279072875734867980)) (node (lf 125357547602052) (lf 8265060175009817395246) (lf 125357547602052) (lf 125357547602052)) (node (lf 13429788191944442740780) (lf 698139315498287116) (lf 13429788191944442740780) (lf 13429788191944442740780)) (node (lf 3309929) (lf 9076689871766028861448) (lf 3309929) (lf 3309929))) (node (node (lf 828755251310133384) (lf 9371810766343270563868) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 52232104501263) (lf 1135039059573309492) (lf 52232104501263) (lf 52232104501263)) (node (lf 1135041812513980596) (lf 1062934734143586324) (lf 1135041812513980596) (lf 1135041812513980596)) (node (lf 98967322124340) (lf 8707601871202370748430) (lf 98967322124340) (lf 98967322124340)))) (node (node (node (lf 13355835527) (lf 12215148622) (lf 118757322981398) (lf 13355835527)) (node (lf 6936804533563976614036) (lf 123156577386574) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 8389402717) (lf 1135039060378615872) (lf 8389402717) (lf 8389402717)) (node (lf 3178765) (lf 1130517868027969592) (lf 3178765) (lf 3178765))) (node (node (lf 14161207443) (lf 131955086164035) (lf 114356189265968) (lf 14161207443)) (node (lf 12953559221) (lf 131952938745900) (lf 12953559221) (lf 12953559221)) (node (lf 7047258149) (lf 1080987070233313366) (lf 7047258149) (lf 7047258149)) (node (lf 3342661) (lf 1099008061853302892) (lf 3342661) (lf 3342661))) (node (node (lf 319523) (lf 1144006674798854172) (lf 9076870070726705397868) (lf 319523)) (node (lf 57729259987013) (lf 1135039059170656302) (lf 57729259987013) (lf 57729259987013)) (node (lf 9298240007368016167084) (lf 118757658820620) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3187075) (lf 5460875833932270125068) (lf 3187075) (lf 3187075))) (node (node (lf 90671650296583557193433100) (lf 131951864954908) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 15101206733) (lf 123157516910664) (lf 15101206733) (lf 15101206733)) (node (lf 140204310421687) (lf 85222218334230) (lf 140204310421687) (lf 140204310421687)) (node (lf 138551552704636) (lf 118756786110478) (lf 138551552704636) (lf 138551552704636))))) (node (node (node (node (lf 1335435) (lf 131954482970668) (lf 7231952420594004721684) (lf 1335435)) (node (lf 91277957943850287122169870) (lf 918828893258481708) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1761367) (lf 139650191573076) (lf 1761367) (lf 1761367)) (node (lf 1007723) (lf 91269867372582) (lf 1007723) (lf 1007723))) (node (node (lf 42334217674757) (lf 918841539252813888) (lf 7674737337554715590692) (lf 42334217674757)) (node (lf 171528109367348) (lf 783720897994670124) (lf 171528109367348) (lf 171528109367348)) (node (lf 778327) (lf 1144031961552699464) (lf 778327) (lf 778327)) (node (lf 3490079) (lf 1130534361507938372) (lf 3490079) (lf 3490079))) (node (node (lf 712727) (lf 117653516222531) (lf 972891881875308612) (lf 712727)) (node (lf 12819292335) (lf 864791195690729518) (lf 12819292335) (lf 12819292335)) (node (lf 7986798663) (lf 698140414741495816) (lf 7986798663) (lf 7986798663)) (node (lf 3391829) (lf 7674521149379438624776) (lf 3391829) (lf 3391829))) (node (node (lf 8412526040113757855906) (lf 1080959578549895196) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 44535388872717) (lf 918833285130944564) (lf 44535388872717) (lf 44535388872717)) (node (lf 1144046262788341934) (lf 1130512367651176462) (lf 1144046262788341934) (lf 1144046262788341934)) (node (lf 864776894858919964) (lf 891789699013197836) (lf 864776894858919964) (lf 864776894858919964)))) (node (node (node (lf 9463472261) (lf 1135002771931029550) (lf 118757188763668) (lf 9463472261)) (node (lf 7717953587) (lf 1135006073419169844) (lf 7717953587) (lf 7717953587)) (node (lf 9076770979996205891734) (lf 131954280824896) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8523800687) (lf 1098969578946330662) (lf 8523800687) (lf 8523800687))) (node (node (lf 7527046286980775231620) (lf 1135014321366990912) (lf 1107975676206317604) (lf 7527046286980775231620)) (node (lf 11585104751533025017898) (lf 963870387358842924) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 843877) (lf 9371909871923351961676) (lf 843877) (lf 843877)) (node (lf 3457327) (lf 1130537660177088582) (lf 3457327) (lf 3457327))) (node (node (lf 153935386165268) (lf 1135024764781297750) (lf 8707800060372300988486) (lf 153935386165268)) (node (lf 1728707) (lf 1080969475362652206) (lf 1728707) (lf 1728707)) (node (lf 7449976939) (lf 138003205914632) (lf 7449976939) (lf 7449976939)) (node (lf 3408225) (lf 7305793433487435923464) (lf 3408225) (lf 3408225))) (node (node (lf 127005875364007) (lf 963870386285101084) (lf 127005875364007) (lf 127005875364007)) (node (lf 121509793800333) (lf 963869282075836468) (lf 121509793800333) (lf 121509793800333)) (node (lf 2007157) (lf 1130494775867523092) (lf 2007157) (lf 2007157)) (node (lf 1008913529384468508) (lf 6051207674188580175886) (lf 1008913529384468508) (lf 1008913529384468508)))) (node (node (node (lf 1543626759) (lf 1008913530995081268) (lf 7674674279463350894614) (lf 1543626759)) (node (lf 64324987297813) (lf 112161460944968) (lf 64324987297813) (lf 64324987297813)) (node (lf 1827019) (lf 963875879145603136) (lf 1827019) (lf 1827019)) (node (lf 3293443) (lf 138004547862576) (lf 3293443) (lf 3293443))) (node (node (lf 1712271) (lf 138551552344136) (lf 1108004266729979942) (lf 1712271)) (node (lf 9224227824150015983770) (lf 1144008871808401452) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1990887) (lf 1144037459110920270) (lf 1990887) (lf 1990887)) (node (lf 3506491) (lf 130856380489838) (lf 3506491) (lf 3506491))) (node (node (lf 8117414155484147122316) (lf 1144052852273938499) (lf 1062963868517335120) (lf 8117414155484147122316)) (node (lf 56630687948871) (lf 1008901980485697582) (lf 56630687948871) (lf 56630687948871)) (node (lf 139104127639757) (lf 738675560435449868) (lf 139104127639757) (lf 139104127639757)) (node (lf 3244397) (lf 8781587002582412951560) (lf 3244397) (lf 3244397))) (node (node (lf 11745468587) (lf 1008892084880998428) (lf 11745468587) (lf 11745468587)) (node (lf 100949364644900102929465358) (lf 918839889314283584) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1684415537856004198) (lf 738675561106538518) (lf 1684415537856004198) (lf 1684415537856004198)) (node (lf 105564391891008) (lf 891790796242944014) (lf 105564391891008) (lf 105564391891008)))) (node (node (node (lf 7305658333200028598407) (lf 117659959320662) (lf 7305658340891777351716) (lf 7305658333200028598407)) (node (lf 9002857884217955877012) (lf 117659019165780) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6241820701) (lf 112155823800392) (lf 6241820701) (lf 6241820701)) (node (lf 3244303) (lf 1062950677531951160) (lf 3244303) (lf 3244303))) (node (node (lf 46731190509587) (lf 1144026468625399884) (lf 129756868476976) (lf 46731190509587)) (node (lf 12685058221) (lf 9371909854331165917228) (lf 12685058221) (lf 12685058221)) (node (lf 7852564517) (lf 1144046261109768278) (lf 7852564517) (lf 7852564517)) (node (lf 3293511) (lf 1108016360619688046) (lf 3293511) (lf 3293511))) (node (node (lf 1400995) (lf 7084324429206577840156) (lf 1400995) (lf 1400995)) (node (lf 57729259986953) (lf 100067638313012) (lf 57729259986953) (lf 57729259986953)) (node (lf 9298240007367613317292) (lf 1071941932861472780) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 3416479) (lf 7674512144379207122956) (lf 3416479) (lf 3416479))) (node (node (lf 130303739125925) (lf 1008892084881096732) (lf 130303739125925) (lf 130303739125925)) (node (lf 1728595) (lf 112162400485452) (lf 1728595) (lf 1728595)) (node (lf 135805189939383) (lf 1071941933532561430) (lf 135805189939383) (lf 135805189939383)) (node (lf 783720904101576748) (lf 6051207677487115059220) (lf 783720904101576748) (lf 783720904101576748)))))))
set_option maxRecDepth 524288 in
private def p33713 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x14ea94cd2990e3d4be62799256850b14b414252f79e4e42b40ea81db0c0e182415590b52166145427985350e9e1d5c3bb873b0df219cc97a9279213d4bd6856851506660dfc02e836524da107c8278079025a03bc979d2f32029476e19d852f23b54bce02e90ad06fe00b404352f180624bbe3ab92ed8e7619cc04352eb80fa46f2926c675249a14da974d24d0ce94b9e33982350e761b2a972c6b909a21b8c3a6436f867601f41b752e38ef21d7233ec7770cf91d963b78764a5c307cc27c83a3256d4b7e9148234a5bb034c1088234a5b7007406952bb82ee4aea96bc04101194a5e0f992d68d8b1b1494b46d98f121b6415f52d9826e413a96bc0e11f0d2ba63158ae8a5ab488484c52d38a9a166a949c17725254b4628d83d906c54b3e0659224a59b05f48d952af8bc24abc35c52cb8be60a52964c211252d4b1e19c8356a58b0d8c961c0cd0cfe1bf2960c4d50b354afe1698224a57b036c7e852bb835a08e4914d2290d5d4ae61628224877f0ce41df52b78a7e155295ac4e109c6009a959c33324da4a6c944d2890dfd0efe02583c106a90ec61df83b108dd4ac62f184eca55f1b8c3b941c582fa0712956c7770ed94a760bb805b25394aae2a28578850b0a140e252a9866200c41a652a78a8a166a952c1eb0af1487e19c921ea5471a3434c52a183ce0b7a94fc177253b14840d7529b82ee148c0d752998efe1cfc2585297865208e294ac41f02554a4e10a81aca5230844069528f82b6011c9085271a4e21ae23a4c00b00361d22946c00b002e043a945d1b50df54a2639d86b6a5071bfc9418532a50f13c429c528589ca1682941c73b0ead4a0629c927f86c649f690d874ea4f7085c0d64441a46208e221fc43f08ba110293cc07d239149de2d9850909d949d62849220a4e70ce43a452718dc61d6429a526f805e00ac7c3526d8a3e10941b2526b8e7619ca934c06d01190a5e295807106e10a5614a82cb052d484e0ba9212a4bb05dc92e526784221672932d22b0a75498e359867f8ede19fa930c00f0016049a92fc00b0251497628c8065035d0dae19d836a850301dc1b7427d85020b0c13e51b380fa46ca92dc43106d5496692c86530ca22a6292cca910c9e2a4a097c45908a60c84323412b825e005c095457f8bda47e22bdc57f09aa15ea35ec7690d79495e28b8538a4ab077410f52538a1a0692143c28d050e074a928c31f051d493e0778128a49b1b8c3ac524b8a0a46a2924c5170a3243320c3c175006a07d40c3524781de044a922c17d038f14b40e35243863647021acc339090e0d62370c2bf0dda1b82920c17f03c2009a912c05d244948fe291836386660d8a3b5c33300d20d92354c6a90ece1daa91ec24305bd48ee16382d9040948e6027810ea46f05f429484eca1a3016c02e90d0a46b167c3365233810e1a9635287790cdd48c63a9922f8ede1b22916c537035a48ae2cf874ea4531ddc3625227a4361c5a912c33306c6021c37c87770cd9488e1c3837b1a6d1dd63c087218eea1c82910c339008a0d5a2dcc4ed0c4a16e4237521f809e0d5a1a5c3310695487601a803d1ef9486e3bb86f8a43305d40c352158c4a485290bc33109ea0e041a552158b6a11ba909c25909ee00e40c4521181de043a2fec623095617f4323520f8c8a0a14116520d8626032c0b3520b88524826332869aa40f31c4682864f1a0518e62468638822f188431b86390b66140c27641118222003c08b520582f6010c285826d039e068a901c04f06a51976004865d0cb5152e2a5839486e701ec1b952018c46178c323845d0b791a1e3ba868686e70cec21b852b06e547fe191864aa3fb13dc0c351fb8676476a8fcc3210c8947de289853aa3eb092c16f51f384860a428f8c04f022547be00e81288e57051439551ed81de04b2325c6230c95477619d91dca3d70ce40bd8051004d47a628283bd06a1479e3a787638eee1d8a8f2cdaf1b5a11ba8f1d1df0ea14786286805106a91bd639d86f4a3bf1de435251dd88660db28edc43306e11ab6077804d04ea044a331c6630d59025e0a480968e5711bc164815e8d2f1cac34b51d986760db28ebc33b06dd47562978226a3930cec8e451d38936128c57651d186360cba8e1d1c30d2d473e1ee91cd8cce1a72324c6230c91472e2a28598a39314bc1b751c782fa071a8e2c0ef024d470e3c4873ca383077c11551bf86760dca8dec33b0a5e0dca8ddc6f30cf71dbc33d470f8f121c3a3afc76f0ebd46e624383c4a36f188431c51b58ef21bc28d9c52f03891c9e3c487268e271a3439f46678cce1c4a35dc77f0d751cae3c4877a8ccb199439551b18dea1cec35551af85f2467a322c6230c8946b637887790ea146ae1888315166546a62a28576a34f077c11351a589a613542cc51a38cd21e128d0c17f03020b7a8cfc1df04154676060822ea3371b9c346c77f0d1946660c682ff04091b463bf86d0a32f0cf419f846ea32b100421451938676149c03d836ea323090c8c6518f85d20b9c4f1518d83be0bfc16f518b890a05528c4c3ff08dd1d2628483568dd71a8c2cfc7770d5d16762ce84dd0b3d19ae33586ea8d8719ac36146598cb21d2426846bf8ed21afa3bec77f0ef9461e37291858f121a5a34fc7450d3d460e1618290a3030bfc10346698cd21a4a8bfc47905ce05528bec49b061e05928bdc38f0785) (ReplayFast.packedGroup 6 0x485a0a6c14d096e111a70bc0e120263e147c380331c2e0a1e143812a9c2f428c14d90a90a2a14ec3a891b5242e425c469d2750c191dfe211806d23b21dfc85083d11fa51e8e30a85b30c251dfe8ec877f21411dbe1bd83752139108e14d81d30ede0dec1ba909d24ea108c14d860c8edf01b48ec829b21460e0484b92750c1a108e146812a8433133c7e9908d2106084e291821502f31dbc36b414d9fa20ccc08c908f1faa385c85f8f8b202e018c28f808f00660d8c37e87010cfe03341098219025203ac330817911a6108c0b286990cae0b840a6815f0f453f4628b853b0e9e1d4c90d871b06c60fbc03183971ef20e7c1d08fcd0f123f5a7c3c397073e0e8484b90a50f1314141aa477fa16e145c29d874f24360d8c0318fd28ef342247e7907f1f0a0854030808f019a19fc35981a88edb1db429182150edd1dde066926303591dc6850837b216d1dbe3808769a5ee06b23b3c52903851d6e8cb91b28e9b0c84907474b8a3248b21b6c33906d91d1602b92f08e87016c949473b867249da39cc06925651cde199926c8ddb05d48fe462f8c3218ba0c5c175031506160ba8184831305d40c4434986620d221a7c331069d06a60bb81a886cb0ccc1b241ad82ee06b20d5c1770355190630d864086c30ccc1b0436786660d9a350c6ed0d411a5637686948dc71d143a146898e8a1a22330c6e30cc11b3637186cc8ceb1b8c33a465f8e76197a37fc73b0dfd1a0639d86808e171da438545438efe150a36ec77f0db9195e3bf86568e0f1dfc38346df8f121b7a39ac7670ee11c6e3b7871a8cf31de433c438d8eee0e32004c7770011150e3ad854289a31d3426847338e961342228c73908a11cc639a84508e071cdc22846df8e62114236ec73308a10e36381838c857f1b7c15f46db8dba0afa32bc6db057d002632b80088cbf197c00446618cc20022708c4e50aed1db6291806907a20d8a3aec52706d51d6603192d08df301a494d429786760a5a140c33b05011bc60bd9252830f13ec0c346d780d248fa367c0392439152e19e854a8c73188431c46c98946483235cc33924051abe03d91dc8d270ce48f4465b80f647ea07cc14701f116f631285bc83d305fc0f446438c46190a323c6230c8d070e0be81c2838305f40e04395867a0e520afc14502bd06960bd81a4834705ec0d1419f82f6067a0d0c17b03410d4e19c83528a9f189c2a746378c4218da31ac6210c6918ce3108632849f0604127440d867e103231dc6210c750d5619c835486a30ce41a845fd864217f22abc33923c1133e03180691f910db61dc8354841f0b4c16682908007083c84f800300c6133a107c33b06e2083c036836d086642aa267d25b1fa106be28c817725b206ba107c371209e133c03780db1fa2017c8e4800284130824162820e899f413c267908089ab14ac8eb44cfa15a146492e86b90dc61d6496a85352159132e3a8874f0ef21ddc32d876d0012133c2f0444180e2475a1dfc07106af149c8eb434d867610c414b42418a8a15d2054c505077d000e00190ad21160dc484f80a906ee4264022833925aa05dc28b835709a6135428285350e9e1ddc35781ad0422085c85885af0b3502a6845837125aa000c0bb90ad213e145c95e9256800b0c7c8c84003a15a427c28b8371210201bc1a6837721324b540229275011a0734849908b0006405409a904f212642b43068329038e14d4108844080070dc4022833925aa42b470880fb06ae0d4c2828397215e14d43a887530ef21dbc07080db0eba19e436786c91f0e3f4494b808f03e6086410980a90476029c2ab8555090a0b9c14e80050006132c0aa82410d260afc3a286de869b42041a686d70de21bfc39d8757215a427c28b90b48daf42ac845901525aa424c856909f0a2e0ccc92b874f0eaa1ddc3b386f90dae0d9420f8329053e0944223816d02210d3684090ad213e145c1a686f10dfe1cec3ab90ad216b4b5429946f186e24bec85a90ad213e145c199836524da107c827828302550d368498135209e42ac1a6828d086a04aa1a6d08b212642b484f851706660dc4306832924ea14ec84c87510eaa13d401d87790ece1bc436b834d020a0a7a97dc06f039a0a1297bc6e30d714a5e1b8929704694bd61c883c8a5ab0dc485684ef09ea4b5295ec74f0eee1abc0d68215257948b60bb821724594bce0229268a3ff12ac8ff52d9a45614e292dc0db06e10a160be8284a42b14ac92d471f8efe1c7a8cdd19b065546ce90a846f01ee10321b8c371211542ce198834c9e4f05dc0d741c780f205f414681c68ce705f48d943719e4e42b485592f70ce60cec96c86070c124bcc85a90b30a2a13cc2d885350e9e1ddc357876d25ea4bec1b8841f0bc14bee2978527210242c493dc17724f54b6633990ab1e4e424c97d843325b14bee84986731e4e04dc09c904f202a01ec92752f5a15a01f403b908125e23f42979c05b25e605f484052f380b60164840904f23670a0c8d952f18a324a4a937c4f50a2614da339d0ab1e4e42b484f837f24de182485992f90eae1cec33992f300ba0ccc30390b5215a0dfc30490b325f21d3c3bb86f924da413c28b8365083e1d5c39d86730d5e03bc9789099009e044c15292f5025a420403992931fa149be793909302723c9c84f9093026e413c02e90ad06fe145c80a928f24de021c33a86e30eb2)) (q (ReplayFast.packedGroup 6 0x48ae1c7854ea44f090c149521d8dee19d4043520f843a444604392350359427e1e79224884714bc0e140e381c2108c0719111039a438c881920f20f601948b98519039e43047d8803503de1bb4351859f25263ff403581ad042e45dc8ef8751213e0d5c8aa909301ba45a2849c37b0a6d108e8498fb1084602347d89103008a010c89c90c1041207bc90e4423a2060154038806f00d6455487184231ff9483e7d8920f25e644e488192690086430410481ef212648761f2839f078e287a907c0e3222245c488181cf039a43048b990e309ee07bc28c876f0d461a9c8ef859f245e1d448458ffd01ba45a429b823506f6085c8aa917723c710cc3ae40e381c645ca3b7c03503de48620d7c0651e4d038e88180e321c645c428c81af22aa01c484f85350e9e167c3b7806520f6460e21990bea13f13d4279913924ea45e23b7c519035a085c3b741afa41e06bc89c927522f213cc07190e30a32440c8c18538835f038c871806909ea0ddc0d7425d8e421cc2071c25d03964304071825b22f249d489c917301ce45a41c0853d0ea246d47eb909e81c745cc12e81cb218213dc03780e2a17b144429a425da3c601bc96b9047217a097412c91792182010c901c50b034542f60379173011a01140219139217a43028f1d173243a49d489c825100de42f490190c0a17b13d403791e321794876128806f22f2483486084ff01c742f4860917301c6483e1bd909281c7145c92b87510e9e477c90d8189000200d41b18fb101aa038c7fe83d122d1478e01e83770312478c92b520d80de480e02181cb011947f6121831f052547a611a92310a7946ee229843ca35b134c8eb5191808602328c1c74f0b3e422c8c147798e361de42ab518381b63ff280ad1df202942f68e49154a1571d5c29e4e1787a2385a84fc0e11f61424e0739168a1230ee48b45087859a082a842c50d03411dbe1ab9176879b14643b743c7878e115c1e641798a4601a410b83cf02f141fe111907d8a52471a828c2230ecd3f2e7e58fd6a09b1724276504b8ea214f238cc319065d1c5e01b839f0e2d1b6e35e86da8e2f0fbc38c8717236a486c855504980c61d6410d92c28eab178439a8754a02f079c27650158ea214ca809c21b0b113f5628b84f525013f4e26e85748127153404981e89fa346447eb4fcd89f2023c01b81f3014e46ec1a54fc9895a05ca7c3c39d242d3de619082de8fc3122431947718dbe1a2a3b6c0610ed91dbe3b7908a87e7056c08843f1890e0f0a109c5450e7505360018771029a3f5429e87510ea646d438d8fd301c23de47eb8fcd008a111c1a984ad072e0fca0a6c21300de46f43b8814d00063f241f8808d0052011401f80411f06017c85190971f0a404c1988fd7011e03b437787e100110fc6001814d0ee2084c7e4806f237a07347c383d1011603847e883d100be047c1b086fd0e363f641f84fd19fa242da7c5c4f30a713e1e8518f8b008242840708f851f0e14f43a9871b07e63f6625684469faf00dc7eb4fc980de46f4826806307a241227dfc32f05860a3a7c1c3d114c11b5e27e90b28433047c5fa42138ee205341098fbf1f923f5403285191e4e167c8c142138ee2053400190bf04323f3c1094219a17e1dc40a6800304320f4484f90a28433084c02f81d3011603847ec821906c21bf490d871b0e9e1b5c8428f830a2e46b483e83ef0a6e0e5c8254219884a086436b8607210d3f66851907f21123e1428c9050842741341e882129f173e2c8484fcf823e29927dac4f50e951dc600187711f6a3f2403791bd1f9d3ed60a687711f7e000c7ea8fb50a3249d47ec84f324e249727c5c13520251dc6849806f237a1dc40018287008a02340e69017202a3e2c1e88447244205c428285af065231627c5c00301c23e2c80a9017050e0ca4223922102e2141410490a50b5e07cc56850b185820a62828c08f20a1429e08f8366a12742fc00190bd23d2000c1439275214e0534858805f01c23e2c80a808f042a41440d683d10b3e428c3a79092a3d3146429190a2a17b41fc1bd9084a14f42f41bd90a69f173e2c1bd8f84a0a308543bb4771800642fc3b8504b89de0d52824d0510a2e0d8c93e853c84274124030904d0426412a8f0c45d097946ce25f834aa35b00dc28b8fd725160d928c8c71b0de5460e3a7853d8a7a12fc29d50bf80e2476285ac4a90979383e7068e0f08dd42c6828837b209942be32f86b6a15b0e7c1a550ab869612fc1b1414d829a003c84ac06d02513f2e8d690808edf48ac84042878ede428c1c09096829b01b4046806d23b20534001828701c242ac0e68fcb212a42441e88fd0a157074c854c2ab0255427e83f9089213b1464932908aa133420427a803b0ea246d4859428780da47640a680030ee23f3c80b9015039a038414383d1214641fc84585190b3e18243a790a7212713cc29a4779872e0fba143cfcf202a1de41bd84cf210a0a1c7c5508f8a2e0d8a845c06125e1420e28c81aca10313d429b504f8a4e46fa80bd09506f642427e7cfd506f63f3a80ad08906f6423a7dacfd507023f3270bc51706c6489c1f8414d829a000a36bc6d711a74a2437c477fa3060cba211c3d1050f085404785230eed0536036808d00da493c143806d23b2108c3bf8e1701c20a6c0a683d11faa3de47da8517006614ec3a891b51fae234c7e64fd7873e) (ReplayFast.packedGroup 6 0xce474384fb0a2e1bb49ccd1df0ea214d29cbc4d906760ce49cb81f310220e8c7058e870342072c6988e9506fe202a9cbc147028a357c0d081c90396359c6898139021e355a9cacd7f1afa13c416382d9041635940a382cf029235841138217272607c46af817b23d6009c6b5833b1ade01a41bb874aa727051c0a488010ffe009a9c8c1f11abd4bb60a4814723d635ac289817d271a009c19d84d91ade06841bb81cb0a6e344c3ab803100ba4bb29c6c149028e47ac6b58043009a344c6ab8385213210446c0850b0272359c0e4938ca71f047c0b1538d84da067a9c5c0a102ad156e2ad856509d94e261f484750142055c96d933ea70f0c24248936f236e17242ea538582fe05f4112538388f24c1a9c0c4990c3611e436e427584ea4d9a9bfc339067a0f0a99fc475267d17562b1855909d917362e685d509d94df62849263258e02ee05d815ea6f7119422f843ca6f344847ad837922794dde2d192aaa6eb07bc1325373836208a29b8c40f07551dd623e85c50c5e1dd49b6536f861218da9b6c401082d4d0e248934283f70b9411881faa6d71c8420e536989ca175a9b3c50b03490e66227839908294d96191822d8bd612ac3234229845a0b3411441fb83ba07ea9b1c56907854d8620086dea6bf06c414a535d8b264d529adc1b126b3083c113535789524d561918648838314b40e0535385fa46da9a8c45508791b0e28381a0843f087c36183de8b770bc438a85c50d2a1e1c9a2424f8b76093a9a7c5d104f11b06360821ea69b141c0cf534b8bda191a360c69f0d814d260d88226a68f142c283863aa68b154c240862ea6870c248db533d8d761b4499e53418b2615fa99fc38b07514cf60fd82bd04c14cee2e88636a673140c95553378bb20a5299ac5670aba13b298ec307263902ae05780aaa667063413b40ab8156009a998c18d03a14cbe2f9843ca65b090c13d532b88be0f22994c7210712104c1a083c4a64f077c0695325878a4c8e28292c6a6430c1c2448636a63f0e2c1d2531d89124c4a98dc52903814c6634a8724a62f128c0658168a62b063413c53138ad646da988c1cf23214c3e2b680b704154c368e683dea61714ac1b5530987162eea983c10102a94c162a883a4a607154c50952ff8e42104a131c31b045507b60f6826284af095c0fe471585d611ec050810702b11b0e36187148277455409d52db8e161a428b9c52b088145c61ca846ea2ab1a343425139809e1e22860c1b104492a9e553858716113dd65778caf014227da53cca79019628c229dc07b23b10eb6280876e86df48cc3b740e386de0eb40718f750a76017483d91548a7714ec8b89154849f03c4127453ba5fe43040718f750a7600a4018929b227115362a682de8ea701d483f413180e64b6c098453b81c63dd48b9837f0ea649ac3ab917301c63dd41bf85170a754c060179233252d4bfe0718f7522e2455402e917722e54b6602c8086a2e30eb4293828106dd440e28c84f70a6d438e528817114cd42462548646a0f701dc1ab46d788221b5a828c05b208f4bb435b4ffd8cce1c0a7d8c07520a10dbe1b790e322e2411c0718f751ffa015c7d891390062021c336859f06de41ec87150479f6244e40718f75070a45ca7d8d04706de438c0718f751ffa015c8818fb122e64b64860802f25fa021c1c390910d714bf628c80570cda4bc62cf8f26a5b3411c8bcc04f2535440e8b99047009e49cc8bc84f306de438c28c80e31eea3ff404792c706a614341cb90c125b21ac488152d981c63dd4015867923be02940c4814b23c7094408851038e86440a8b8c51922e541ee9499102a08f411c8b9910306de438c0718f75005a3ff402b83ad21161adc935808702660dfc83d917123c6455296ac5b7049d4b46026850b04ea068a961c04b06a54af6018928b810e49ac3ab908086df038c7ba8ffd00ae45cc945836f22aa038c7ba805722ee4304959c05125371434963436f875a14a41b7529789ee1dba945c0e31eea44e41c29289806249f604390aba4d642aa932d22f046945de28b837f005e45a627b83b4a02707a416f454d8a9a07a23bcc0f3081919ce27b8513202a1dba260c02b00ae021a1d6c4c107590ee60e48672875b1de483d80e31eea0eb402a805b00ba438c8aa91db22e10eb61d680e31eea0ee49324efd8056021a3bcc3ad01c63dd41dc8fb10056016404384c1a4d61d5c1d6917723ee45ca1dad24d010d0eb61da83ad20f50ed68b980e31eea0dfc8aa86af22e10eb68b980e31eea0e1c8b4837f22aa45c41c291391dfa3bec099904709761ae422383ad076a10be217842d08dd0ee68b980e31eea13041c3838522d244e402583b906a51d8e1cb834a8ea7038c0438f7489831d4c0718f7501ae3ff402b808701ae3ff48bb91730a2619b493587630eae440c840853722721304277901306da0f4c8b44753a2ee038c7ba8031227200bc860850d06da45a43a983d301ae3ff23a9d1730052038c7ba802f218200c489c802d208e49f48bc84f322ee144c29b87790ea54a06135810ca4fb143413a8355016e069293dc4f524b549de286836ca4db144c1e79280a4cb021c0158fb0a4c7013c939436d80960db292dd0b3069611ec20083a90e161c0a929c4ff0edd48fe28e927aa463107c8df522d8a3a1d0a907c51d0056483a856c5012159427e28d802b213d))) (q (q (ReplayFast.packedGroup 6 0x1a8c2cf880f1ac2258e02d923e901f357c27d80292432477c3a88d790a2614dc1c2837f1ad635bc6bb804f23b6355c0998d5a8fab0b1c16c820b098a192c06393910faa357c27d80450a7e00a490c86a70ebe48bc2aa929101ba20046aa47d588b611b4262804507960b1c16c820b0c96031c29f93910faa13ec0c386a70ebe48bc97085552522200406e8d989003086c11a47d5808a382c3c8c3a30ecb022c50f40c7a722386c3b281751afe00a4236814508b6061c3ea8a1912c61a9c355867b018e376c02783cb1d3a0e8c50f40c79afe1e4406f8dad011e031c07e865e8f2335fc236845b0f211d9627d8d7f005211b422d81870d4e1aac33d86f50eca01140278d491bb620043c8c3c91d960e843c84801828e051409c81331d063b7c6ff84bb024e0a9c0b9479188da118c22d846902922a8405380c301a647923b2cd7f005211b40a2845b07963a741d1898306960d3c3b28d490082040c6ed4765870a3ba2325c4c5058e0b64105846d028e051422d814923d601341e5864b1d3a35fc6ed83a303e6260c50f819302022ab2325c45b08da05240a391eb079613140268043058e0b64105853f0f22192c6898d570eca35840e18511271a35e2325c14903e620041d18aa10c96034c9d2464b9542118c16781c30a5a192c575858715c120060f98d311002388c0e1852f1d0e3a541bf8a1c9003085c50c4791809a010c0a4814723d600a40c9879103e620046988dc3101e388c409c2170a3a016c11a92290359203e0a4814723d6072409c8e6c900307cc0a283a309f24b844c18aad0ec21bd41a5834f020e346c1c28dd28f2314fc02680431a26355c3b28d611af2144c9c647658292085c28e805b035a1acc3b285891aee034c6aa83d91ade04cc3578d5a898b0b1c16c820b08da051c22d8149098a20040bd818323d61f4c9cd80270796203c3c881f3272e4e546bc47918676116c23683cb05b205141678d7d1dea3a6475a8813044e38dc10b882f01421e42409c51b006e072c6a28ee506f20174945480f858e0b6410588010292051c22d846d23d60f2c9cd84c5059e203c4098d7d1dea3a641cf8ec9273a4e4c06f822aa73b086c688c0df1b55204e16382d90416116c2368149028e20048f583cb02f6009c9cd8183098a0b3c9cb82271a21200626282c705b2082c0a382cf0292204c4009391101e4e9c115822702fa009c19c939f27224e729d3d391028e05249c98d111dea085c71b817d273a009a688d3930292034c0a38149274a05f401383391a214e469d393911af9200640984c5058e0b64105846d028e0b3c22d814907960ce4013817d044e4e8c9d29393274e20046be53a783de07cc70c53a5a74a086c10a8e3aa74b11b4231845b08d2364410b91e4a74705240694813898a0b1c16c820b08da051c167845b029239746b28e611c0e4e8c0fa83cb0672009c0be82271c3e4e4c10e80d31b29131616382d9041611b40a3845b0292131472e8d652736381c0fa93a307960ce4013817d09c6387c8eb81871c9a1a8c29180690b3e06b410880d31026032c6ca53a39c0e07d40a38149101e0e8c7248339004e136c1aa539b9aca3974236814708b605240bd91eb004e0f2c724833b0746393446483771cb1210671182151b3120066b08d551abe08540f893928fa7051c0a487d2898b200416382d904164e6c236814708b6052426281f103e6357c0bd91eb004e0f2c6b5833b1ade21049488d7306ea2322420c1f3067635bc0a4814703e2357c8f58d6b08b611b41e58d6105b20b3c9d182251aaa210410a8553105d4e8e034852301ba344c0188379222121066b082d9058e0b3c22d82251aaa08548db8840a2230524069821122211f4e0d0817b09b2009a262c2c705b2082c9cd8801098a116c23683cb0fa6203c9cfc0df2521203e0a38149101e20440135291a5220e841ce8d6aa52335cc1d18e8a8fa70b640a382cf029208949c98d11004e204c3e9880e9a23205440887d3819636641d18d54898b0b1c16c820b0292051c19c802709b647ac400939b08da0b3c22d835507924a443e984c51ac2075406e93851a223552948c149028e47ac70280df0292051c19c802723d60b3c9c28d8f1a2308549c944c58292051c19c80270fa6136c1aa8397102647ac16784fb030e1a9c8ef875f0ea2075406e93852726032c2aa8da7098a14d2400c2c705b2082c9cd8147029235f471b8801004e05ec2718e1923ae3ad468886b123be4a5c7724d118292148c0348d1090030b1c16c820b273638dc6be858102920ce419d8e991d6a00dc2918069100238640f7850124324a44351480189b206840d288011dc94a462cf8d11a52606b49488daa900338dc19d8eb500d2148c19c8e99006e344416c8145059e0ddc27a939f27461bd437f90b306963f5c1b1836508f60e6c200849d0dba1c441ef80c1042a08943c880a110014e8e29186b70eae422c8498dab01ba3b229cfc3391d320cec75a83771c6e01a401b8d4503b209ac13680871bae3bdc33791b50dad4e6e0a3814902fa009c19c833b09b24e6c6be8e991d6a00dc9cf8e190342072c6a28ee5070a4e8602e851725154e7e0f7939d9dca0cec75a83391d320ddc405539b88b611b419c83cb06764e5c0f884fb10224e6c6b58d6f007a35e428b8377202a1bb29cdc339006a0e8c74a81f10676) (ReplayFast.packedGroup 6 0x51c0a2810e8fc7031c2a089631c9239643f1838501ce34a23f1c17b02fa039c0ea87e2943f051c0a286091c8e039c6948139021e37024b1c505101f0edc1aa45419cb2031c0a381490a82009c0be8e1f0a324c8c7288d651c9220361c08fca8a83394472c8d6508da116c19c8e49078a0e04262c39f11910e360a381492569067e26e857c831718dc2bd4187828e04a2063c4c5018e39746b2818b1c923954028804f1b8201140148e591c0e061c355926b1a520e340cf8e4d00ba0dfc043419f8cb6067a1c6ce591c0e061c8ef875109f642f20cfc1331bc9062e0638d651cba131416382d9041611b422d834109f20e8c1e5818b03ea381c72a804d1b82010c6948029028a0e342a0834b0dde167c406819f0a1639942088bab0202279a406c04d1b82010c6948147026604e46f28e47025207242198e1f0df239321c6c0431a520e342a0c3851cb10e360c98a5e8317116c23683410796031c6b28e5d0746131416382d90416062c0218d29273639620c5c45b08da0d041e580c71aca39741d184f9098a0b1c16c820b0316014c2a0838d04de18ec5748e648a830e8c0ed8a1e871b0514088418b9c0e05144c1802900823704080814503161aac37a880d069d031e26282c705b2082c236845b018e35f41c683cb1d3215046a280432722203c75a89631b560374764839f06ea2b5a4b1c0e71d6a3b241ba83d115b1203e1ab80c7098a15046a280431c324e441c68e991afa00a477a83ad101e1a9c9178ee507023b2440080dd1b55203e1d686ab0dea42b43b2c0e71d91150606384c5071a3a640148ee5070a15043b28eb5101e3bd493782810e9e14bc2cf89631c6d203e9d1822324ca38da3b2c3850292017428b808724d6034c88887571c6e49bc1118ef48a83031c262838d1d3235f4772838509ea36ac260866d24d63b6c2cf8757211638dc29b85150a2e3bec75a843123790e360148051008a013c9c88e191a8a375c76d81331bf63b9437686a30b3e051c09c9261025239fc21982831d6a1be471b40c7898a0b1c16c820b018e49341c6854108b60114020846d07964e5c0f9876507462b8c6e78145101b040c4c14765808a3a3a2a0c38d249a34f2201c08f014d0e3616382d904161314063924d272e07cc236845b0eca0e341e48d39074203a456b907b1a6a0dec6a0438da49a0b1c16c820b098a031c3b28d0b272e07cc014846d028a116c1f2880f06820cc427c83a3079620344c184bb01be2b9468b849b08f212c4047873d014e19dc33d83570de634d41a793a70012100c36f854107aa0e32407c2c705b2082c26280c7249a1d949cb81f30052203c6988175009e061c1ab8d3506664e9c06f8d17011e4a429d3c0630ebd4a469d38d1a8ecb4e5c236845b008a0f2c073804503e64a443b2539d828a260c0818ae2a72f00a46898045008635ac9c88d5f1af213e437691df0ea20d5c6b7837724ad4936063924d272e0d5c6b75397a49a131401483b51af1493606384c500520b1c16c820b272e017492683b51b4e4e8c10882231c66148c0d691110d620de48ef8e95030e014470a43b580ba13c41bf85170769493602e833303e600a4047924d273a3a54028804f1c2a374c0ba8187274f1a8c35380090cf603f4051539d86f21f52926c4f106fe145c92684c0a72f00a41ab81f31d624e5c35886c7046a08449ce804f1b8e4e8c6ce908b1c4e04cc09c8529238e37bc9cfc2831ce14e76236845b07963a1c1d1939b870a2b5a9cbc4f108da051c231845b08d205248da91df030e383c8f58e87272b0e8c1c2834aa71b3a549328e22a5db42ac260526580b614648885229870e41ec758521d8b5e2b9a7e6d21d06952bae0a48ae18446034a3eac3a31f991d863b086f506951e4606d822a818f0b640638211098a0b1c10587d500521e445758d13008a010c6b593911abe13e45704f75a3be1b1a575c1f3046a1b1c97191df25c2061c407c80f00a20114691480f9a62010c705479188da116c6bf8d4903e601141e587911d391f5616c82cf018e089c10884c50052203c9c887d509f62b8690c8aa1a4ca1a9a407c2d9059e031c113822b098a0b1c105804d0292051c8f582110052203c5508aeb15c207cc11a86c725c64b846e18133027239b66f58e6d1c130a0c9304ae19ad60de45704aeb8292051c8f580870ce248bc11a81f31ad613e49768d78954308446bf8e9d03e63ba41c291e8901f05240a391eb00ba2b84550880f1d712b864078d6e954307cc11a86c725c64b84743880f8a5e0a023ead3911abe386c11a86c725c64b84705864b809e36ec2aac147027204cc7048ddf0506049a063c4c5058e0b64105864b2722031c3ea85551a46203c4098e04901f192c3ea85551a460b1c16c820b098a031c9c88029101e2a848e380291a462a840ed8e150506377c02c8ae1010e0e140998e0b009e36ea570c51309e211b4231845b08d219c4935922f0eae200429b8d8f06fe0a047074aa18a2214bc7068e1500ba13c41bf83b4901f052450c821b01a6363a3afc0df1a2d155640782c705b2082c262864b018e14fc9c884fb030e1a9c3af8555074248bc400823b072e4e440a48aa101a63682550c2c705b2082c5508327028a2a9e1fd81729543051423182cf1eea1924553480f8faa0b1c16c820b098a192c06393910052357c68984fb2432)) (q (ReplayFast.packedGroup 6 0xcec013804d1b861abc0998dea85070b64167814901a647541404193828e05242998193050647ac339802b14d2265c3f1851700ba021c336926b24361d5c06f8da51cab49bc3ac8d989b4b420474e499794d2265c0a782d9059e05248eb852f044e034c9d28b4a953f015c02c8da50cb6362a3f1c02b0292051c8f58eb91d0e49bc3ab926b010e016c02c87e31c4e37bc6e3812702724e7a534c193050629a4299814f0ce6031c4cb8149028e47ac70e84f50a8a00ac2838357153e144428c859b1c4e08441118d9d098219bc33891b5245e0d2c11a8397254938761ab8e8694d314cc14186730056017493e4673a37a35da325c5051ca90a0e0c98997029e14cc063864b005619cc1418a69162347240ea46738a2e01745a2808724d61d5c29b908109de342c705464b9aee357c27b802f1cca0d5c6bf85130a6e4ba477a4193829e14cc0c98d77162246f46af84f7005e3bd493587570a6e144428a8e691c39064e299864b032611b422d8149028e192c8f583c5018e141c0bd89970676009c33985450af2063c534507f84224e8a339c46d08b605240a3864b23d60f1429989970ce641fc747839f190941fe299864b0292051c0bd833b004e01348f5818324ae370c74e926523ed236e50f8dea8ce705240a391eb1d82495c745464b829e14cc33982830c96493495a464b829e14cc33982830676265c0a38149000641fc70d85131f96382c46d8a69004e192c0ea507f829e14cc33982831c2741ec07446738056052428b805d244a4c04001909f0ce5265e0a785330292265c8f1802b1c26064c141851700ba2d149128003079e19ce1e88e1b1b1e444406982231c090a0e236846308b611a470793010ce6016c02b80591d72389c6ce8def1f6241fc14181da95c33a1c5a28e0a832700ac236814708b605248f583c503263a1c7458517244a427c1e88e9d1b322b849c641938056064c9d08ea8832705ec0a3814502920e7c7e588c914be276428b8027032601345cf81011b8d384e299814f132e478c2368147028a116c0a4833b21563b0495a8e1302f647ac0138e8f078a01341cf8dcf13b2040c63f52b5a60219cc02d80571dbe38bc5758da4a15714cc4cb91e3215616b2948c4e50af949963a891b50266287c93252578676495c3a891b525223f5c0998a1f1be5495e93790810a2214547348efea15742ac92b5291828e05240bd91eb004e01346e58fd71b8549960a381491bbe37cc8f58fd71bd5495e01584c1010e016c02c8a1f1bc22bac6c5524d83de4a5c98086a700ae016491782350422287c9d18d8aa3c735dc58891bd1abe00bc8558ef5810e016477a51bd96220cec0a3814902f6009c02691779aae04cc77aca1f1ab52c460a381491ade399428b805d23d64af46b549978a66265c06385a3029e11b4231845b08d22c447328ef51c1e19cc75c4ef5805601745a280871c3649ac3ab91f69ccb357c6b78b4580ba45da588c0c70b46053c0a3814923d62c446b58d7f1ade00c4937805d25dd2c460a4814723d62c4474e8eb90a2e2a7a588c149028e47ac2898a9f1d0e3bec06f8d98953f00ac840875724d61304043805d01be36724cbc0c70b46053c2a882d9028a0b3c0a483fb07f2475c1c6852f044e034c9d2899714522d245a28b4703aa064c0c78b11153e0bb49c44533829e0b6423182cf1a7a3bd46a491bd067614cc06f8d170456192410d8b4f0c7e48546a845338a663bd42d645339dea053c7328d311a7a344c8f185331a71478e06f8d4905b20b3c68b822b04362d2a8dec14f1dea35247328d131a6a3bec68b80df1a6a35246988d1308da116c69c83c5073e0f3c63e50bd81be34e2824c0690e953bee04783d920913bd606385451a263994698803709ea34f40a782c708b614cc69c83570b4634d428b90810ea21d3c8da91df0b3e0d2c94b83971a46141c2ba86370c06145c23182cf0c8e16642ce85290422349403481ac8a6713d47eb91b50ea214cc28885150a2e354469a8e69886246fa732cd13029e051c0a491eb1a464a5c33991df1a921d440a4814723d6348c27b925706ae34d272ac3b726ed38766c28e1d260219cc02d80571dfe390c5758db29c8f391c29485251c85391e77f852d1c752ba602e83648fc7051c0a2804d021d15062a29236898b0f14262414f9cb2053c2a080c70fc62ba46948385070e39247288d0b876e0d42574c0451c920e040738e50943f051c21981288fc739640a78d0b00523594236814508b61f8c02280430082039c7248e071b8239441e28fd7073e1bdc3318189020227623f1ce59029e342c0148e551a521f8c0438a1f15d2391a685c4f509ee39240288e0695d32ba43038e6895d349ac3ab8ae38a2a14e250fd26b0eae19bc8ef8a1f1c9213d429c85130a2e39841ab8e4c943f01440278e07242637023f1c05d00b601647268e1f1bca14bc32d4541829e00a472a80c709de134c28285070a0639242a080531cb234a41c28e07028a1f8c35591e303111f8e935808700ba0164726865b1bc915067328e071c920b1c16a80411b8209fc208825f011628ea0a7ce550a82396406389631c9205240a387e3004e359450f8e65067639341bb85170676393472a80e71a52017401b83e5028a12ec56c8dc108221b5c3da89230dde1bdc0a7849b0962486c33a873d06ca13048c2938e95b3) (q (ReplayFast.packedGroup 6 0xd40f788c5252e1a9c355867b0dea20c47eb8840906314140228355072e100c6ce8045106123166d382151c6520be70282151b1d1ffe0a78a2b059e0b6411284cf058e20cc102882f09c61ffc0f791d71c1920be1a482cf05b20894267809b08da051c22d81491b4a0f14462882f004d36960a38149067201140134a2b859e0b6411284cf0692026c0a78d6f1ac2355410a882f10630e348eb482f88da116c02283c5011628b451483e71455133e1a4809b029e0b640a382cf029220bc7348225099e35846aa83d1042a28b441888098116009a267c2cf05b239a4112846d105e0b1c41982050692026c0a780c708b6434440483c521560e7c6d28e05099e363c29183d1011e08549624809859e0b6411290d1028e052402280271012232c0f7913987a2363a868c375215642b60229322a157382c6cc8e2303de0f4410a8aa2905f39a4417507f83de382a417c2d908da116c19c83c50692053c167882e90670d2404d814f08da0b640a382cf08b605240bd91eb00860f1401388c51cd220be112907f105e20cc7198d911c460dec1e880630e2d20ce29182151b320dd47e58da6905f20bc419839f07a2366283fcd611aaa3f361e88215106539a606d809a918b0cec04d814f1ade3a1c1cf80db0676389c16c82cf044a367410a882e8693026c0a3814906923aa419d88c5162305ec0218026918b38ac6b9809b029e0b6416382cf040a000c0f780db044a368410a8a1901164e4a1a4ce2b01360d2446249d981b63682462cd730136053c29180690292034c6d0821525261acc1dcd22f046a08e40f581ef0652000c73a8043039e1f4a1a4c2d9059e064e06d8224830f0d246b7409b829e064c0c383b901350d261e78d7e83333a746cc8fb11c4503fe1e783ee813711b40a3814508b605246bc8d411d8a3ac4015837d06660174588819903de38540bd91eb078a3a544ec88c51192026c013804d1ba603fc337808681ff46d432e80ff069106666bc8d411d8a3ac4588837d08da051c0a2845b029239a470a817b23d60f144ec8ad71192009c02681991ba604045cf4e69962201741be802b0292427c043836f1dd219bc25f86790806369c88880d3044638ca588c05d06fa00ac0a38149073e3a548f58e1503de021c1b78671097e48bc91283d125ba369a1dcc193162235041dc8149028e0cec0be8027009e374c0998df723b63b5a1dcc14f0326061c7628d411af205240a3833b162205f401380291d2a39a470a804d1ba60ee40998df6877305240a3833b02fa009c0148d791d8a39a470a804d1ba60ee409c8e7a9cd30e0c73483ac9eeb17242de4ef5810e48d491f4ec18b9218da734d1b1215936960f78ad696230d6c0c38193029e051c0a48d791a823b14719802b00b62c447748da51d2a47ac70a80e924520dbc25f91109b4b016c015839f0706021c337866d236a167c1a584bf0e8606b483f8da69623016c01581470292085c91f86b30d6e48bc9358235010e07bc1c18e1523d63a520c3c193029e061c6bc8ee91a82369458891c91c66016c91f86b123be475c1c6804f009a3a541d68e14962336940c9814f1af2061c77482d9028e0b1c1678149050608ac6d3821b1cd247ac1028e1503de2c4450c4e69829e064c6a08da5030e0a0c6bc8da71dd2374c74a8e69239238ca734c331011e015c0158177247e1ac476b865d0d5e03b46fb4da5832636947584e13828e051402692809b4b064c6a081871dd235e40a78da51d2a0de477d80df1b4d36964cb80c68ce7358471d8e271df636422bac02b006235aa265c02f0056357a0c3c0c7030e192c0c9814f1af2350474a802b099638541d685010d5649ac2ba836f0982016c6d38aeb1c6515d61bc83571d61132e6a084cb0aea1444293852921a238cc043866d222208ca2bac6730aea015c5758da68aeb141c2a285a30c963a5423182cf1dae16642ba86469a17013413a46739c66016c1ab80871d6219b406f85230467167c3a18da6830f031c0c9814f05b20b1c10286731af207ac2658ed700560d5c758805d046614441c6804d1ba604cc0438df70cda061c90d841f15d108ce1ab8eb11b4a017401580871a1619c4108922f046536960a28327097605ca685c5a3254d15d6163845b0c063bb431b84fd0aea0e5c7e6467383263502265c149028e47ac1ab8d411d2a0de47584193818e0b640a382c70292064c26586731a1647ac102864a9a170d5c534838506fe3872534cd3506ee34c2339c4cb032619cc69c837b1c2634d2339c19309960e1c1bf8e131d51132e0c981470292132c33991eb100320041c283871d15200669c83811a6119ce2658193029e19cc0a38149070a0e1c1bf8e8b1d8235cc76580031d520ce40f792970d4e48bc11a82171c5605f48ed80271be6013c3f1c1331b95132e0c9814f018e132c3f1838506fe20046bb8d6b1ade0edc89c9176900314cc40089971d39286e12f8a1a90030a0c4cb8e0b100236624cbc5051a1520060f792971eea2002299c46d08c6116c2348e0f0a663ae23f1c4cb029e19ce6898d491a4614ce28984f727324a5a265c193028e05248f585331a263524698851306ee34d469e82831a2e05240a3817b0676009c0268d1b011e47ac698803709ea0cc490a86af23b2354468f841f00be03b426585348a6705240a391eb02f60e141bf8e8f1d0e) (ReplayFast.packedGroup 6 0x3932379ce5906fe3932361c3851d1d1a8e53080cb145119fe6d3837b1b3919e6261867787a60f4475c44c388da118c22d84691b4247941e78d9c88070dec70b43fd8c1218da1dcc2c705b2082c2b582cf013601f403b822508c6168c9d28649146628d41fd864d145d0ed67328d78831700ac1da40fd826e39fa051c21725be48fa01ac09b006a345c03b8d3500ea349429180731a3e344c69480191a82028c10b8d4901fa34e41bd87391f96354469885250316151439d8d4d09e6424c3a782378b3e1be20c5c0fd1a7234a4689846d05b20b1c22d820b1a8a0f240f983a1243903f601a875e8147345c03a8d251a52350403b8d350a4601cc02a8019001606b435886b30b3e46d4917874f0146351406880fd031642f4291909302f23f5c2798d491a6235342a285250e75062e69a837b14d2258c69c40fd9a3e34d423182cf05aa11a46a882990886109459440359a2634a404d800b006a34d403e8d25042a03f46a0908b0d6648bc0518d450cfe08d207ec09b006a34d4694807d1a4a0854689805500160b1c0a2845b1a8207540ec851921161acc91782370146351428392bb046a0c9c0f58173034a0fdc1fd826d0315028e0f98234806b030407480fd1a52028c10d8d490a5208441998d13011e026c00580351a824a6c1ad8d31080629a41dc4035813601e468f8d131a5201540058d23006a2b6468d4035806a05d407680090d464a5c6a040a781962882051c2370146026c07e81b31a260ff46988037014d0ff66898d290136002c16c82c7028a0b544b1928d0e92082c6a28d1b1a9a07cc8428d2304fe286a053cd291a2634f405182d901820b3c1158237014e0d6c20184bb07f9100e69885a31a8a350453487d4814f34c404d8d291a260d6c07e80791a3e028c0d9805502360ccc047800b08da116c1cb83cb014e19fc20186770012130c33c834a8cff07ac3e940a78dde1bcc004867b02ea029c69181eb0d8508de06080e8814703040748d3d0976026c07e80791a3e344c0478055028a05cc19380a3019a19fc37e82371a92146c853423781360154689808f019a1a0436580fd1a5214a411b92a71a52344c16c82c7041635140f98aa2814734f425d814502e60c9c04d80fd00f2347c1998d13011e34a402a82d9058e0f646a485290fce346c40485a3046e082c6a286c703e61ff405148099a2634a416c82c7254e082c6a281f3026a2a6c1548d2c8fcf002c56c42378b4608dc0f98d448cf329a46a040fd9a7a0304694809b00aa05146928523042a03a425d8173064e4aea051c6790066197407e80a3014a07ac0f981ef072e3514691850726ed1f4e0f786c31a451dbe2f5843887734a9c3ea8d448693051c0a2802d09964a046ab41878652226a0a7c505008a203a04dc11501ce026a08ac1151d8a026c1a4817d1b4a0454745814702921dbc0a78043004e0cec75483770fc9053e08a8d73029e0d240c3876f0a52070c108809b00064a5c1dc86a68edf026c1a4817d1b4a045474584f51ae6053c0a381490396000c3b791df0ea2022c013833b1d52198e1bb81998a2e420208ac09b069205f46d2814f028e052408a81990396198c19d88088cc7198c74a8e151d620e7c01b81ef0a0248641ba91b10695198e236846308b611a426287d31fae3f2c37b85170cc64a5c70747d39d0e382c28b838da52e13dc80a419981360d240be8da5071a1f9c0cc84c586f60e0474341998fce0e341a481870a52070c10881150b02026c0be8da5034e131474381990a2e018c04783d1258913160a48147069205f43e98027022a11b422d809b1b4a13123e9c7e7029e0e341a4809b02fa36940c38fb1022a0b641638043040a1f4c1cf8fd70de61bdc38d866307de4a5c6c783d11c191f9e1a481870a52475a3e9c0430ffe28721c6c34908da116c04d817d1b4a0f140c38fb1029e045416c8147058e052474a839f071a0cec01380430082081470a8dd303de4e721c6cda71b4a3a54758837507a231f208acd790692061c08a8fb11aaa026c0be8da51ad6051c0a48381071a010c013833b1ade108e1e888cc871b05f46d28d6b070235540a38149071a009c19d8d6f07a21f9a1c6c17d1b4a35ac0208d57071a0a146c28515213210446c086091aed0e360208d571abe0b1c16a8d6704ee096451c411581360d240be8da51ad607340e58d791ace357c045803d09ea051c0a28149004e0cec6b7851721261d448ef81892426094408a8d56830f11b404d834908b605f46d283c5030e0b1c16c81cb040a031c0458830830f026c1a4817d029e051c0a487d3030e35cc762838d0676108c01382110086000c3c8caa1252d0e360c38ec51d96026c1a4817d1b4a3a2c6b9814f1d520ddc77d89d8830f026c1a482d9059e061c021838d0f21061e0a7809b06921f4c0be8da505b20b1c10291c908da116c1e28a21030e20cc1cf8ad706ea0e0475848339d0e0f3c74e4831828e052401384d909ce16b42bc47d383d61f4c41988308fa7010c3e9483382fa36943ff8833070221066bc81ef1c2920ce0be88332392133a419cda50ffe0d6c419818714c120ce0f7839f1c2a386c7e880fe8f231e440e148319ae607bc00147ffa0fe35aa3bac5f305251bd60828774869339a41a444cf88da118c22d84691ade07bc7074349899e20cc1a4809b029e031c51587ff105e))))) (q (q (q (ReplayFast.packedGroup 6 0x29c04081d503760154265803d07720ed4043866d2436084c28b9225075a2d1442043ad810200f42a2859b0b462d1489c83708427026c04081d5037601e402a84cb007a0ee41da80870cda486c33791df0032396470a8d791b4e37dc1d6836f1df61cdc74a84ff1dd23bc41098eec876b48ec04d800b0de60ed41bf851d94560df476243b59d6235bc1c383851d523a1c3258532814f132c91d83b90136002c040803d01d214743ff83b51456133c6ce80a7143128ae1bf837912c63a521dac3b90996147423684630136015422d8469010e19b490d8a29076a210470743b589961ffc91d809b00aa0ed498081ef014e369a420cd8f0eb2386a3ffc6f31c9a365472c8e610a260f64912451d81020ee407484cb2476026c02a803d0a8a168c325851d0de63964724808709ea19bc8da834b0b360e5c26993768a3b02041dc80e9007a168c91d83b5144a07bc53c8d8e8773026c040807701d2020404d807d07720754167807705b2089402a800b007a28cc4b1851d1c66381470f8d610ffe388a28ec09b00aa14747308ee91c3635fc74e87ff870a4c0228ec4cb2476026c02a851d0d6e49ac0438a2b043a286451087ff070a2102510ce59070a392228ec51d247e06b450dc21d1b290ee6167809b00ee0b6403e822500f601540058081007a0ee40ec8a2114660edc50d8e611c92387c6ca8e591aca0e149074a1b94362b5c6d68da71b223ed46cc4ad7933219b4935859f0eae2a8c3a2922d1dd12a8e7198e3b24de388a519c5450a4e168c2cd4a1b807a0edc50d83851bd6384c0998dc29437286c6fb4a2b9b4e0e146cc4a218102026c03b80e89437384c0998dd293b313cc2d98db09333021c26083488773026c03b8081077239640748d65013601dc6ca807d1c3e0154040803d13b2483c4cc8e6093b30e141db8e488773026c005803d0a0e0684167807705b201f4112808113324e9407483b914610ede1db855693330b3c04d807705b201f4112803d0a8a149c2cd882d8b4603a2404c2a502551ace02486b28ecb013c56c46b38a0e080c0d0467b821e09fa264c2c708b615ec2bc85030c6d045607380e102290d862ce864701ab14942cd403d81aa0d8401e8dab00ee01ac264403d86c2035401e8dfb00da01ec264403d807a035400580891a8a04cc56c8dd6807b030433d8e370d663a6406a800b007a3b2416c82c7059e3974112821501ca082c8429391143119ee1b080d500fa01bc264ceb51a8a0dfc77243618d663a6406a800b007a3b2416c82c70cf635143b2807500fa01e46d58eb51bf6039472e820b1afa00ac260808f0cde19b490d8361143a42149c84361866601540db81b306c2197426492cf10590d860908b2101960d823b2c03d1d92344471b867b1a8a035402a803d1d92039472e8d7d042a202426046b381aa1d9403e8eb50d66145c77246b381aa1d94359806f1a8a00c402a808724d61d5c8408ee48ecb397435980d500aa38dc33d8d450062266475a85230eca00f4764811901be01fa4ccce5d1c6e19ec6a280310d66035402a80771b560854043880993b219b23b2cdfb00e636ac82387428d6719ec6a283851dc919ee01e8764814b029433d867087df14241a840d5807a3b24063c0e5013500f601e80c701c235f201ecd451436031c6be803d0096035470c8e5d101236ac02b802f0672021c336859f07de3ad42118e37042a06a2211c147029205f403e802687df035470c802f101236ac02b80870ce21c6c0a480c71afa00f4025814505b20b1c10380bf072e0f441f7403d81aa386474c803d07ca116c23683c3101236ac0638d7d028a05242118d450706015c04380fd0cde07ac8da80bf008e375c09c86d71cfe3b6c3048ef688470b641638145029200fc10380be81fb140401e9233243103560638d7d028e05240bd804901fa38dc21186b323d6009c74c833b1d6a01a4291899901aa351401891109333031c6be81490092051c3598e5d02f6009c19d8eb501fa38dc16c82cf1b5608947e646b38d663ad421180fd1c6e20246d58e5d05b20b3c06083d1042a08945a346b3884603f471b80771b561acc74c8e5d079a3b92359c07b00ee01c46a280551b5637ec21180fd1c6e031c6be80491dca04dc73f8e5d042a1d1435986b7245e49ac11a808703d600b4378826b1bad108e515842300e23ad41bd8ee48847031c6be804902f6051c0a491eb1332009a07ec147029203f42118d4500de28848f5899986763a641ba8eb4884703f40a3814906fa0e0c75a8e9900fa47aa07ec42300ea01bc03e80791b5635146fd80fd1f063ad207ec1c901f9108e0638d7d009205ec0a38149004e0cec75a8809084636aa404c0c701ae35f2063c099133236ac5198aa3101235144cc8dab0132031c015805b010e19b42cf80770df23ad2551ce3700ea026a519c8091457286c6a24809933236ac04c88089443051c0a48b10933302645108d4513320f4475a8071018d26665158e3701820f94236845b01320f2416c82c7028a0b3c1058e5d044a08544cc8b5101422a8a515ca211a8a026403780c6944303041f28099010203a250dc3871dc91dde10e851d07a61dda4ecc59f035120ce1c3851922d120c6068809a901f12940b3480980d6031a3fec07727451f9e1be92288fab14ac8df47d390024a2c745475f859e19223a4ce51079e) (ReplayFast.packedGroup 6 0x36cc1469260875b412c27a90b323be14f43ab926b010e015c6c783611b110dbe2a285b30a0648da1b0c10503110d26109800b036606641a4808700b601646f08a1f1c5d0d2603f82130092011c025801103660664935875706920d8402d883286c349ac3ab866f236a0cec01e8e23154636f42a285270dae420471f85150a06390c2d984ec8693382c70284f50a3214da109c1b303320cec03f803d028e05242118349072e0f041b783ad010e19bc33691b50b3e0d8490b8e0b1c4605ec3a2802700ee084a1d6c1470292015402d802702f638121b7c07f03660d240cc833b08460dbc01e83c1072e19bc93591b50eae485c8818e228693066419d8423036601fc0a28149017e07ac1a486ed0d5649ac1b7c08700b6015c06b8d90869300f40a48145017e080c19d84231c0e381402d8519010e19b4935859f0eae1d148419081069106ce0cc833b00fe020401e8145029200a4018802f005a06cc2118275078202fc0f582031c0a42748f48349842608443fe42759c16370c28386b30406069413581d8833301fc01e8349000200a4018802f005a066428b836f075a0f045708dc3040609d475080d71b323e2c1e8927e875b05140a480bf040602a4705436f810200f40a28149046e02fc10183d706e10d261d6836f007a0ee402e80870cde46d41a48397024208da1a4c05d010e19bc8ef91b5007a02640a28149017e07ac10186ed0692000c1ebc9631c150ee601e814502923aa41dd80d9017e36740f5820300ae383404386a50dd90eb61b783ad0cde021c02e805701ae36721d6c099007a11b40a2846308b611a40a491b523be0ed41d69217072e02fc0f582030dda0d2470743b5815200f21d6c03d15c23a1c0c18517244a035c1e8821286df0124023804b01320dbc337808700ba016c02c8dc71c4e37bc09c8e091ce10dbe57091b50692371c09c86d71ce23af43048eac869313d4198805d0a2e021c912866d24d6486c3ab83650692187430f8d0f02ea19621b0c39707760f0472892171c9106ce0a2814903650d2624e851709ea424c1a5838b24b508de1dd83c11d150666236814508c6116c23481491c1e06647434213828a05246cc81991b1d06ce0148031005e392470381998782080c05f40a780b6002c014911080ff00f404d800b00aa0ee403f8075014e06640d98d611c4e38ec015909f010e38ac935875712c62a8a0d9c09b00fe01d4053803d077206640d98073046e00ac6b28d6f1ab6084c6bf9049026e13cc6b386051b0108de28c809b00aa002c01e80870cda49ac2cf8757210608dc10b8e4d244a1d244b190811c9108de04d80731d7237fc76f8739026e3bfc3038e828367026c02a8e591af238cc774802b1de9066604d800b076a066428e8eb083330dfc0cc40a780fe037c053803d0a8a026c03f807300ea0ee411b883103663ac47198df70e72035477841b3877201fc11b809b00aa002c0d986b724d6021c015802d15b2355a0d9c3b900fe029c418803d0a8a026c039807501aa06cc713925d1bdd06ce04d807f00e601d402a800b036508de3f38ec506fe3aa20d9c03d042600ac0d9851d1c6637dc39c8ef0842735e46ad8d611b0a0dfc39c40a7813601fc039800b014e00ac6ad81370692359a053c09b00aa0ee403f8075007a168c053800b042614747198087046e19b2109c09b00aa06ce1bf927c814f3ac46b78ea900560e1c93e407f8772026c02a8081007a029c03f8eb11c9a36746b7808f03321304336859f0cfa422c71381b3019a084410d8eb90a52084a0d9cd9d1c9a35bc01e8199098219b42cf908b1c4e19c491785070136002c04083610a8a14a40d980e883330e1c0cc8ea886c335bc6ce803d0cee3aa49768199870a0edc743407f807a029c1dc809b00aa002c03f837f0a2e0d8403c836f0056021c912866d0ce249ac90d922f0eae0eb40cc84c31b5a258c72a419980aa01e46c587371b66145c01e8507003616042a28199246e276484943ad813601e401e850700160f441ec81991bca37cc6ff85450a5206ce2d1859b042206cc0d081eb0469066602a803d0a0e006439b8199075a069c723803d1d163b2c76985450e764be476743ad834e391c005801b007a258c74e8ea50a8a168c2cc85e3246d0dbe28b837f007a34346aa836f0cde19b48da921b06c60d941ea83d707a235cc4b1857524f635aa1b7cd5b133204dc6b3436186fe026c005803d06c215d40158d651aaa35843b689631ae50d8604d837f00aa021c336859f06c21be46c8436186fe026c02a80870cda167c16782d9044a0d8437c8e1e86c3145c1bf922507a200f423182cf211619cc71585450b460d82090c4f5069501fe04d8055001600f472c8d791b4e00ac28e80870cda167c03f8df700f238cc291874280ff00f472c8da71af2026c005851d1df63ba405383b90102046403f852902420844109c82d254d048601e800b0a3a3bec77485290a8a015401580870cda19f40478507019a04841e881eb1d8a06842d181b30b35048601592e7010d029e1dc809b00aa00f416c82cf09960ed4043866f0cda477c90d82130666029c11281bd00f206cc1d68e591c2a35e46d38df702ea0dbc047865d097e04841b243ad8666026c02a84cb010e19b490d851706ca2d146c78d5f1bbe023c09087d90011084e7588e4d099e1bb470640a78136)) (q (ReplayFast.packedGroup 6 0x1b0e17786f48d570fa499f46a5893e4e3a351c2ed260d19fe17f93148c3f018494945438c3e150a33ec2f10a650eee18183ba87730bd41dc467780761b5a339c06d249d196617993448c3b0cec90a458980ce1cda1a4c3d90a36086c29f858884d3141c1a4423784d208da119c509046516ce02890848aeb12449b7457380a21bc22aac3230b2e06d48d3453389064e2a28ec48323364e2a280c47d02060bd40aa44cf83624942265c5e70be2156a264c4a90642191a262c48707ea12f2236c351091e4df2211d20b02c90f5e24f811f02c90f0618f90c0877b0e2c23d84508777174431a43b9890a055a1dac5730c710eb619185930c890dc625186470c860c2c2c0930d02cd0dbe2f492b086c302cc182818d056246640ed82d30112022c13b810924810d26024820303490a161d783bd08dd0a0e0e4828484eb140c2a0423781e24b52119c04f06a905e612f8188806b002c8eb402f805e00d40bc8d3c806b00d40bcc17900e2045201ac02f1a8200bc01a803d015208cc0728800846700bc6a0802f007a00d40548d311a5205e419d82330846349406b83cd1a2d08ce27a800b04ea1d4493785371a92145482784311aa105e60178179006a03940bc802f046e00f401a80a914d234c427a8d350a2e34e484987510e9e486c1198275a3be46d427a8029008e01248598d1b06c2348a119c02f006a09d402a823306c509d613a823387a208ca0bcc179022909d60a3814911962334013417981ce08dc01e82d9059e01bc035822502f23aa46ce8275215a13120bcc23701ce0a0c167806f05b201ac112846308da01b400c801b007a116c16a84690a2e0d246d08d911b160dec0bc873923ca36cc2a285250b4203846aa8fcb1b32141493a920109d90d2611b80e7059e01bc16c806b044a09d401e837706f642b47454283859e01bc16c806b044a39347288d9506f609d604486a2846f00bc6a080e71d6200bc6a08e5905b20b3c762811500de01ac11b867f044a23141e88089145908de037806b1c661db46d3423381ae345a109c7e31be506ce1ec8ea8833318fc59840a781ae026a03fc127087900be040803d00fe029c0548a2103320dfc1c3838510021b0c11b8e87005e002c0238dc30266236a017c33b007a05140a48423017e388c06c81eb040614646cc8e0b0e8600bc37586ec8333029c03f803d01523a541c180e51d89029e03f81991cb20ed474a8031042638cc13a8eb10366148c02d8087014e08cc33641b38332084c719805b00fe0ed474a8031010200f40d980871c2a19bc28386b3040606948da81d904d609b46e986d71dd909d60cc82131c66016c03f8e59076a3a54018803d028a052413a800b00ee06cc6d380871c2a19bc3368203236a167c05f9293072e46ca13ac33b033201fc0a3814904ea38540bd8049004d09d603f8213033238cc02d83b51d2a00c4043866f23be46d428081b32166062402381051ba5084e0cc807f04ea0cec21180471ba604e41098e7b00b238246fb4213833201fc1da8e9504ea0cec21180470426374a13ac3b51d2a00c401e814502923ac402e82751c2a080c02480bf072e0eec0438ec50cde46d41a580d7097e369c1e8922484eb01741da8e950366011c6e9805d042700c404381390cde39ec8da86d71dda182476b41b3876a3a542808031028a052404380fd0cde07ac8da8763017d066603f8081007a05140a48199067606cc1098029006200bc0168423046e09d405f83d704060dc2109c1b3033201fc01e821306920dbc141834906760d6c211804b1c390dbe03f819904260cec1b784230096011c02483ac86df01fc0cc81b304260d2401e814702920dbc8f583d700063b2c7288e2b09ee0ee21b7ce2306de016c1e0808687af14141b643c19c924e941e04349807a002c02a807d00ee0f5c4b180871c464bf46cc42138366066403f803d05b20514167814906820d24109800b00aa01dc11283d7077628cc05f81eb0406021c07e8e07105e0f021ebce51099238aa109c3490366066403f803d04260a0e1eb8e2b00b60a0a1ebc2d9059e28cc06c822485070f5c28c8283222213266d090470e890a0e01e82d9059e0a0a1ebc03d05b20b3c70f8e5100b61464141ca3322220892109c34909ea0d040d98199067601fc04082d9059e089c1098e1f1ca2398402d83d7009207541418a1b14510f5e01e83bb028e05140a48027017e05ec0f580fd1c0d084e1b793a50426015c04383c18cda49ac2cf875721062a8a109cd9104260ee602d874a86df0204060821301b2144c715805b0fa50d2603f81990676108c024804700fa13d40d9803d07820d246dd8dcb24de0eec6ed854515d6168c6c4805701fa07ac2644349833201fc27a81b3069219bc8da91df216601f419d8423009213d41dc43498676108c023804909ea0f04297807d010e015c54f8aeb24de084e236846308b611a48f280d91d9506ce0cc807f0366084c005804b008e01241a4836f15d60eb427a853d0783002c3a88757236a477c93590b3010e01641dc8db5143e373a1dcc3610aa90eb67058dc309ee3a7428985370ea2477c90981331cd90dbe0258049008e0cec01e83ad1c16370c6cc84f700ae021c337926b23be1d5c0c4853704be14542898ea11d4a0dbc74e43ad8092011c1d686f7236a19d43a880872102015c02c85151b16) (ReplayFast.packedGroup 6 0x59277bc6a325460f5a77ac2fd15b13bc619186449ddb157c9154ee981964c32772c2ed02a9345e1528d168807018c2014ead85ce3ab2129c30704a520c623b883082f300e40bc440b85da4e0a126c24d08153b7e16c802f0aa20b1c1054edb85d64cf228ec2f10a393b5e7508e691da73d0c1c08f649c9b09e493182769c9339247ee8ff9042e3f8a724ce4d1c924312767c2f102ad3b2616082929d5b0bc47564ec58a120d52760c30f07ad3af629784ec9d733cd41bb8f368a1f44241bc910c8337174c0cd420d841a0d4a0cdc19b0a1d3ad67508ea59e863a947b24eb185960b0413c40f381e6043a756c2f515a528d618b8a349d530e1488f4ea19d4244ac1bc91469d4b0ddc7a74ea186fe0e1488a4e9d88ea11cc6234b5388ea11cc5a94e998aa200ba74ac1f103de3e9a747c55706a21ae4284827c9d1711dc2398c6493cf11e423a847313cd0836028820c9d0f0c4c5984e8388ea11cc4754e7f89ae4a421e1c48f078539ee26d84e90af9067e269819e9ce311dc23c847513dd280e23b847908e6280a299c2f30a6539b61898b349cd344ec8ab837f1eb1399628283509cc30b2c160827e9cbb470c0b24e598c46090c7bc420d85fe012c027820c9a4746fc26f840c80eb01cc03a8d229cab11dc23a8c4e9c9b086c10a90dc9c9308748804e4786262c7a721cf9103ea423271fc31307ad38ee2ba9339268538de28185789c6716fc31b4e2f8a061832715c1b903b1083e15581b1041e0f02713c5070349153600e82490a992b8e1588ae29c470604011801902520a62129c5710b9e18d20fbc5030bad056612981f702b102f618280bc9c3f057c96882049baf04046eb4e1d8be604a270dc2fd1c330c646e7426185c6098270bc04d040938560bb92e5035538362f28e0c9c27179420384389c1f17942f793349c1b17bc2ad45b98a5616e2705c10526d91f662b687d885df0bbc3174e0989a6141c6af4e0789be4a12344c68904c13816006801d022502e605c815e9bff0c1c7604dfb860e0b7a6fbc2ab052137ce0c8820881ab0e3c06a4defa5461a8a6f5c31d1b6136562b58d950c69379612582908817102c2de4de18b7e18ba6efc3430839375e08289fe876b0c1c1da4dd382f605f40e94dcf85520cba6dec5690c6504fe08f813e8adf12342b746d383a61b4c0ec4db5893e33ea6d9c31b1b630acc1974dad85fa18da2b7c56f16a3173c31946db891a18e431b855f0ade413212cc319054e0cba12ac2c3052507de12c82550db607da129c2eb04a51e2e18b84a5063606c41538dad0d3e1e2c19782c3058a0a445a882269b5b0a9c18b84a5101e059406081191b5736ac1e0477f863217b43bf4dab85a6133a6d3c8f50d1d094e34586910db21af412946d380864d9a129c2bd04a607da344c6890da536962df860c8347141c0d14da1837a0892144c2890449367612482de8347010c0d14d9985da11fc08381549a3f121417a8d1f0771365610582070092480a6c8c4a502c9011e024804704ed1f8e2ca87e29b1f129418b8164901f0c5c40741a18342010c13b4d8b82321dd20cecd4f0c56351a085c10b033a09f26c2c8b50c9e25520d0c2771ad606826c0c1b5045135fe12185d30b961d226bec627254135e617b91d09aef0c0c99d40bb891e0c0405d4d738d3623d6343813e91e323c447a8026830716fc0c14d6f86424d2a6b5c2770a1609ea6b3c07b02593596581864f16090afe34f82be8c8316043c586409ac30d0c209844f0749357e0e981db00de471a6adc041021d10a62f6829287bf1274387872707be113c2144d1f8d2a347a6aac31d065d35462c786448847100424f84229a9b45540a14d4588fe35126a4c47f05ce351608181549a830d542ab804b040934d627084e70b3134c60098025021d34b62b585a69a530bd48c54247880e17942e582469a4b0ddc7a64d2384860a3a68fc7870c5d346e2968075038504ee17a813b2315099e13382de9a2f090c2f682909a27076c0e9806f248931f6037907c8d53090c51080050c4a31f22e3c6a90b8d344608c81649a1f0c0c56c4d0d8ad60eea63ec243000a0c7c313874896a317642c08640968f17b40978636962316042bf4aeb8ba215d2571c5d3032a09f2570c56b2685060e0c1827895b315a431c4ad783620a42551c119051d2a7e0ef83230b260eb43fe852d234d29a60df91a69467114c9954a2b8c4e078c16f4a2185fe066c400c5d304f102f605e88008d2f1a5c3174a1f828e09148c640bb821602ea0fdc1fb0d7a1a4250dc07903852866084810b004d276626992c093330b4c16282d90ffd236e16982c504f1231608f8c20848f091c2de484183622a3a419c2470b964802418c481090a27aa417c5eb23fd20b62e9860c8d831b2418986c09003123c0af45fb8b2616b22fbc5fb0bed1ff611387fd04551ffe8d0901705bd1ff603a81c4841b083413f47e7a30e0caa3f1c59709d917de2fb84ec8fb30c1405e820a8fa7164c2d347778372074a3b1c6a107791d2e39b85a68e9313b43a281bf05210836169820c8e8b179c2f884ec8e8706540e9473b831a076a39bc58d0b2213b238bc3750e2d1bde03087768733112c1cc46f585e24e22379c37b24d91bc628b9092879b0e041e646ed86ee3f52236c50908d91bae24a91948daf13cc571417989fe05e233cc3e50cf1))) (q (q (ReplayFast.packedGroup 6 0x18940bd80911d2e00c4043866f0cda46d42cf923f1dd614c4759833b0a4e13b41ab90a7032e005c0898dd48a631ce477986071db1024602d8e5b213a15cc6b681eb1d661ce42988ef280e7234c15582b101d6350c04880730ed63b64219865b1ace134c00781a48ed703ac46982ab1a860ac40488073067638d402d8e5b0c4e18940bd81eb0322363427640739a863a5c0188e351cb63acc841852300e636a4828861e80e700c403990150cde19b48da921b0ed6107c8f68dd50cee3b643048eee812338d402d8e5b213a15cc0f580910a6314946ba40919c6a35b4759909d00a2016c16d82c90a6202446bd820b12c63b1c1be8efd0cda486c85e40919ada3acc84e851100a20ce40bd820301ca016c72d86231d8e0df43b68da900e6024401380ef1baa00b4043866d0b3e16bc93381ac9b1b149c6bac0a31dd535b684e85271dd607ac02d80a31cb5234e07581d88dff03ac0438611a566420a29cc8d30ed50dce16482d1030f0cbc0c3434d8c4e11ac16e846108b23a9c744833b0b7106be09c8dd0835349c494e4199805613c49ca41939d5e3a4c77085272139053e218860081d7072c0c981a9033203ac8b9834d211a06bc757837b1c62053c29c86f8869b0d34959908d06e60ddc6f68e2524ba167c3a7860308cf420429a4373a11a1bfa075c1990352064c230846701d6110c1b992b30c221b1237fce291be23a2492e84f524e1184625d844686e74acc0d740eb833206a40c981cb01ce01c419d80430c4e0b6c23582d10c460b5c233817b01c2036c1128097004e03ac07c91790c22365c1b9461186620e046fa8e2d1aea368c032925d02ee00dc04790ae86e738946b68e8d1b363a7c04786f683331bfc35781990dfe0dcc19d81a9039e072c313862502f6184428584ed0a22149c7188e571dc23a4c10b84f524e206aa0ccc2d705a2072c0e786ff06e60a4416d8623213a149c1138e311cae3b8c770821703311bfe0d481932566039c362c6c506f60e0474446c59d560ddc746453989e249c20d7ceaf06ee3a4a0d4c193039e072c0d48eb305a20b5c0d782910be2427474b8375216506be7598e5b1c6a0b6c16880e71d8e036c1128da9042a0f4459241a99cb6072c71a81cf035e06a406d82d705a20a3c16d82250a76039c29c453b8c4e188c6cb41af8396073c31382db05a2188c16b8373052206bc06d822501ce365c29ccec71b523bac1e98b24835f396c0e58e350353085c10a8eeb20f636a20c9c1cf03960b4416b85390b3e064c71a8e5b035237e429d8eb3035e0d3414890990cb514ee0c985390b3e072c37c8e34835f064c76c41a98c4e188c03281af247e14440d490ab1dd5064e29c859f039e072c36281930a76422c28c925d1b1a1be40d58df1042e41ec700453b83960b5c16881cf03260a3c29c86c5243618943118de30a76423471480670b120d941b18e45083e180429290851c7a364c1e780dd1c5914ee0c981cb039e0b5c168828f0a721b1495682db0a76149c1138e3d1642086c70a453b8dfe01c419d86270c4a05ec276850b1c8214ec72285b1213d1bfe28a8e450a770d347184193839614f43a891b50326144428c8de72119064e29c859f0dfe3c9c37f81cb039e14e4362921b05a20b5c29d8e2906ca107c7108193052204aa0c9c62705b60b44311852503261682710d0851c2914ee0e5853b086638c26f3c1cb0676010c313862502f642742768e250a1606547208677248e36fa37fc6ff06e6072c0e785390d8a167c71080db1bcd38860e58e2900c6385606d8d928dff072c0e785390d8a167c37f80db1bce38a40318d929bcf422c0348d9e9b2f149c2d046ff839e460c30946c58b3e0b4416b8e210a321b141488e6b253e1be40d580611c9e365c311907b17fa398c2c38bf08d8b167c92e8de70df20dcc727453983961d3c3628e5b1c4214647c58e670a7213d493a8e4a8d8b1d3c0e781cb05a20b5c29e8e351c2a3acc03486c50bb21ce494f82911bf21adc37f90bda52a1daa859c0e71d8d429e313862502f642742768e970a1619dc77746c5839e1d3c29e90a70d8a39f2853cef3039638d431386230422085c77585250b414276313862502f60ce428684ec9c2b3854779834d1db138560e581cf213a3a5c198833b1c6a189c31282d10c460b5c0bd85d90a420a4484c84ed09de141c2858ee71dde16c470a8eeb214e42ae10885a0a14f38d4290807103561ad439a909fa462178270ac2170a7e385284cce3505b60b4484c509d867638d431382db08d6189416e846105a2116416b817b0a1a16e427682912133149c1138eeb042e2c82849d2871f163be2846c5170a3238a20a7cedd029e3b0a842d21b0b3e422c71e87591c51420e7598e9706f2350a840c4f509e63a8a83fc1f124313e260f88f88a0fb0abc8e8504d8a52075227cc375073a13e41b1800106950a261698288a097040c6d38d44a0930c0c244933aa08f0c743234a2b85fe4634515859aa02f02d41e3501580b6021a3b5c5230ed51d861d180370ec24b827fcc35d18b53f8e93c82249fbb3f742f985ed193d3f765fa85eb17f93f5e3278ca89fab19445ec4fd1859a0b141974fcd95ee154c65a4fcb8c9a33ca7dac06f03853ec605b82089f4f0c7417b832e9f23054c7c1c71309613de623984951e874a649b64eff8916057a77dcd292546) (ReplayFast.packedGroup 6 0x16602c8187026e37f202ccde900b24a220c3c131026e380a098c53d0ea246d433b8199026e36e41f98d5c81ff196c73c9247035d01e6959802d000201cc0e48e891cde14bc09b8ded0cb63a4a028c02d00e600040bd80510a1603bc0e48e73026e37c409c86ad1b910146039927900f21544028802d000201cc0e48e731d66424c3a891b5027237248bc8e8900623e1a03cc02d000201cc0e4817b00f2143484e80ef037206ec73981371be204e48e28dc880f301e4028802d00e6072407f8507032e06547408e9b1df2424c3a891b50cee04dc6ec92471bf903fe03c8051005a000403986270c4205ec0778ebf1d123e2c018880d0ea235c48da9217072e1cd475b40ef8c4e189419d8ebc80f3000403986270c4a05ec7598ee7067614bc0774051805a000403981c90c4e18940bd8511213a014403c8eb31dce0cec077c50709d901e603981c9000200b4288909d02f60144313862505920b4428a807901de141c276833b030e39ca077ce8101c604dc76e81311bf901e6000862708d60b74230845902f6393c7358e5f0676141c2dc405180a239bc74b8e890a2a3a9c09b8ded086e06aa028c511097e00c41ce834b236a1d4429e8e7d1d6601f409b8ed923f637e2016c00100e603ac93c8d36800303bc075802d1a86145c9598d3309ea4a0c0bd86250c4e01440758073005a350c07792b31a66000469d80ff1a42064c0c584ed004a01e406f812d1a3206c43ac853b1a95062e2948d4b0eb2062a0c9c517083e0d94031818b81be3462098c435035503fe02880ef00e603ac0168d430a2e34ac0e48d2f0c4e189416482d10c4605ec0338589211e0d946a9841f0a5a1804276832f03620ca429d88c31056161c6a5405180e603ac0168d43256634cc07785171a560724697862505920b44310862309a6141c2858197032a353c8498751236a19dc68e805106ca107c07f8d210b12354c300832f03620ca40ce853b0b4e31da07fd1b50cee491c68e405180ce491c690400180e603ac0168d4309ea03bc28b86f1101a1d443a78d15236a486c07f8d4b00a213e400085071a8d014629486270c460f442d082231a31000628b86270c42423c27c80011a8e014409040ff81d600b46a184f50de21d3c90d8751236a145c4068d1501de189c31083cf0de613e40008d470ed60482028c20300a103be075802d1a860ddc02ed2b31a6500b61ad80eb005a1844039802d00ba0d6c313862501de0ce428692371dd604c437e87010e3619d437f802b1af649dc7638557072e03fa098c02d00e603bc84e852d1de6189c31283390a1a48dc77581b9036a144457487590b12107c6d481311bf103be039802d1cb6072473e805d06b63a5c01886ff0cda19c490d922f01de3bac28d875906c636a41e780df1d8d03be31386230a524b242d04051872e15f2016c37f0a7a01440398193213a14b40dd81b9036a189c312850d067248dc1bf85170e9e486c574841f0eae49ac016837f0a2e01743a7921b06c62ba420f83cf07a204dc6d781311c0100b602e8087005600b41358119025a062c07792771b9909ae1358d870b123572135c26b0b1249dc76a426ba4ee37d20c5cd5923da3572028c0730326189c312850d067248dc028837f0a2e01740e48e850a7a1d3c90d8363079e39dc93b89631ad2062c740419386fe145c02e80730392064c95e8e6e8327064c1bf851700ba185c13580310272198c37687510e9e46d490d8d6702422ba423d8401082e0e2c24e825c84d7064c7518139026e37143568dec83571894311852d051a18020c9c37f0a2e01cc0e481931f161d3c90d8ae9083e39bc09c81371b8a37b403c924e83270dfc02e803125de4be2039c0eb11a601cc0c98d27035638941c28e310c1239043038e450dae1d443ab91b524d600c433b8dbf009a09ac08980ef25b2378a0d5c0eb0326349c469807305b60b2428681ab1c5214c471683b706da1782298c461067205ec28684590c4e11ac16e85b91c8a0e1c718860922f239046df86d7005a1d5c9358133010e378c02a91dc835703ac0c98d2711a601cc718850d035638b41b683b71ac6062c71c41ab8c123904279837f00ba427402886f30de238f43a787570a4a486c9358e450b12021c6f1802d1b7e09ac9234193832603ac03985310e9e167c6958519035514ee31386230b4106ae0d586f90422085c69b853b1a9514c60c980eb11a601cc28c853509e6353c3048d3e88cf146427a8534832701cc31f859f0e9e064c1bf8530832718fc2cf874f00e6234c35a866f08ce0d047618193070e47da337c76d08cf19bc2334d6789ea0e14954476d8eda13c41db8edc8edb146429a46b58c7e167c3a786b724d601cc28c88d30c121db429a805b09e213cc35a8ef9070e3bf40548d828edb234c304863f0b3e1d3c03984678a32119a3b5c3970a0e1cd6101857c8bbf014416d82c90bbd1ad627884f31df20edc768466f8c4a1884136850b0bad14de29b92e9202918fe039851900b63c9a2f0c20b056215ca298c53d00e5024631382db05a2188c293907b044a1682039c8d31c6a03ac6a182db05920ac40398df9012214c474b80510ae635b4759837d1d8e177e93b8963041514c66a1805b0682420c76c86070c123bcc77785210b623c9c35a87350bc2177c20f863f0eba3baa048c2b101d6350c02d8e5b0c4e)) (q (ReplayFast.packedGroup 6 0xfe405a83c48cb71b1432d46c78ad64d4a362c6c70d8a254417e832f0632221a362c90d0d8a20ec2d98d290ddb1a2c36bd1850d911b1636289550636009400d86c7065e0b0c44385fd0252133c3f846cb8b2608aa362c31b094a0c5c36286c785661fc2362c6c510be16cc19782c305fa25442428efb1dee046449c8775110d1b163f882f704b2221a313c62705960cba35ac31d04591a0625184010ec63b022d9c5b310be041449145b38b6622d40b586808b6716cc3df88d90466111c35a8aeb12a11ad619386ad9b0a17f444346818b661efa33bc32702e519d624780b502bd19c624880e50cdf0c240af466d892203940af466385421c6232dc16b0f7d18fe2468d768c4f174430bc30304f510a612183210851184675c837f070a44122f0c23311b1177e31081450922465a2edc319051d16e6158818d04f916ce08189228b13040c47541638182058a2c1d18502c514f62a986f48a770c8468b43c387ca0f0a29bc1031f2114c61f488a48a3308cc44d45138d2a0ef227dc33d06724d8a063c463018e12f2101c1450916064a0d4c233035205c444d41a9846606a400d80c70972080c0c9862111c6193c46f41a98466233446e82330352238c188864f11be122482484bd10a2234425388d709f605b43d344fb88fe3bda0d4c2330952131425e88c908e21224245838b11be1e9c46886190352235c24e84010dbe1a2c28044f9891242d225fc8f90aa6207a235d0f3211207d47c643d38c9a22fa1b9c4fb20fd08ce19c83d304660dca230c4a70979116606d8ff0886f227c1a188aa87e71a04365423381ce08ca1e9c33b0672445411983d3228d0ede1db90ee87a70e04073913a876f43f41bb90e8874707bc7d6437386e6447c1bb915686e70dec1ba912a86db4b8c363423386760ce4750823286cb21ac3e881071dc90d8e45c865112b90d3e10b806925750d3632687fa86970d7445242d185f24742156c2ad1f4d06be26c8013035e37ac17b81a484d72574326895884670ce419d8ea4835312ac0d44203867a0cfc101422f890e4dfa101c4b9096a11ba0e4c3851a4906d612182ff266506be17c8dea83570bdc83e41a986760cfc3b7419d8d1e06663908414832f12dc0c9c6230952465a0c5c4a90989061e208834e829f15142a4822a8263134c26e857882430414080896c81ff28ec081896481df01bc96b40eb815208cc0af40d983e6028a048d1b7268612240b94087891236b203eca970c9a2a5203cc14b02e5018e1e883cf1b5d017628c853680b70f4c6cf402d80c60f4438b4001805a0004310862314d629b4326864f21c50166200825d26d9015e92c8a5d00a3295c3268a5a805b014402b802d0c2101460168057244601441bf837700b234ca028c02d00ae488c69b8eab070a01447444057805a039c02d86c51d6600b4073805b0d8a015a02dc0e700f200b400085b30aae07ac16882db00d601bc11282c90c464c3c2ce805b1d56367c7148e4f1d760f4c03e405b85a20b6c11286230b3a016c02e407d842a2d8202ec2d105b6089472d86230b3a01747168d931c7a0f4410d8b6080bb188c2ce805d1b4636bc10b83cf16c10176311859d1dd608541ec8a2c80b70dec7298da31c5a018476640579d2e0dd4763402d805a01740008056805b00b402d8e9702f614340778e35000235b42d9405b805a021c9598e9301223a8c02d8e2500fa4bac1ab841f08623a7c75385130a6a16c43aa405b8a32016c29a92f10e9d024619d835b0c4e18940bd850b01de13b41a68e250a2206a2043c02d06760004313846b05ba0b2423082d108b20b5c0bd84ef01de16e49598e93210218241488e6f065e392c1948a4280bb00b402e40599a76014600085df0b6500b619d862705b611ac31282dd08c20b4422c862305ae05ec198805109ea0e1401680ef0b7213b4288852700b2015403d807700e20da414c822f1a32349c6a98d4b043a05dc5948b25166206b42c185db25c90166028838502f600b407780790c4a189c19d84ed0a4e118422c846b05ba16e469f800105a20b5c35782991a96349c16d82d1044e0164695407980024642030c061014500b602883850a16141c26984f506620b4416b8281235a015403d807d00e2349c69f8d471a9e346428c80911a9614fc10e80731aa6181c147802c80e705dc2d8876909a1014600080511a86015e038919080a3000416d82d11db201443578057259a38d40488eeb1cb6089c02cc217144d015e30382d105ae49e414c40518d5e061a016c6250c4614ac0a7400180e649e4016800101d634dc759838525663a22016c00100e60724016807900b239cc75980510a0e142c0cb81951d6e3afc098853d0ea246d433b92471b91014603c80730002016475984f500a23aac72781c9005a00c495980ff0242062c0c98ebb24de1d5c935808700ae03646cf41938c4e189491b8e4f06e639ca0c5ceb70c4e11ac31284591ae20f2c3b081f307463aec4089236824301cc0008059039239cc01682db0592082c09b81391be24a3c6e440ff80e6000402c8eb3039239cc0168079006203ac313862101fe1d448da8121026e0e5c09c8df10afa372439d818f248d03fe00080590a7a3aca02cc17b00e603bc0ca81970a16141c2978079005a072407f805900e60724016817b01de14bc0cb819501fe061e73e81371bf1) (q (ReplayFast.packedGroup 6 0x16cc1fa822f090e1544017819309f61e843e4864f0fa1065e0cb834b8506248a0cbc197113e0d2c45283e711350d2e14185b304060fec0d4833b067211141a54197850616cc0d481970c4e1114423861b0c9e23ec49789430d022452423c8ff129224d44b089190c321a0240ec1a9096e035c331c01b0136465c16482db00020812313c2830b6606a425984b70406006c00980210c424c748cb80bf0135065e10182830b660fec0d48197005e0f4e2a885ae86cb100408183990dbd0a0e101828306ca0f4c24c86630ca2201c32d864d0c4e05ac3e487a710ca12fc449462784060a0c1b283d30932198c32888070cb60bf40b58e191a6220741578626903b12c439f868d108e102c3cd48078cb606bc012801306720b3c44f87e515d621344558113020a10dc81647e58f421e9c455884d0a6e343405088068cb7196c0b5881c869710dc1a59112886f10dc44d466387a6193432882830a62198c47d8e1b10e9198e1e982830ca214c41f683d30c9a237c70d887287a7080c1b286630fca06bc16784ad004a004c1e9882b01c205cc1848aeb10431244089815e8ff71f9c7604663840606bc14188ff0cc6080c0d7828302d61f4447f87fb0142208441247fb84060a0c0d7801300421fec05f882185f2386444b47fb84060d940d7833b06723e6c7ca8fa506ee238a3fbd10f220e0ddc88547e5840606bc141866311fd1f7619d833907da1eae87b90e706ee43b2331c3e9123114f624b8918897f0bdc33143658406168c1f28283035e0d9416793430cb60eec1f884990ca21e843d3884c87e324643e8886b092e1e9a1e9c89b0ca2238a1b2c203035e139c27085a106ca0bf418d91d10566373c3ee4365840606bc2d183e50506139c27085a102d624241a6864d123223fc3e8853d10490d363d588fb12c21f2441084991f0619f217dc7fb0c9a1fda141c20307f20a0c10184fb0fee080c0d7834d05070bec10181af09f60b3c14184e709c20cf419c82b307a620ac0708fd101b60f1423885a109360c6c8e88225036212c417b873f11261a34326836512690f4e46f864d11c50bee10181af09f60b3c14184e709c20cf419c848f078a168417d8db301c220ac3f242cf859e258432988c2859f19441e94283840606bc141864d11c60fac48c428387ca13ec46f83eb1229080e69a88d905060f9469a820307e20b3c3e143f1890e08bc74c8192859f23bc69a88f911ba080c19c89291a62040c1a18dc3032d0a0e16782831a6a23bc009833d067200844758203117212fc05f83f707e122e624488b9058e46da167c8ef1a6a0a0c27384d90aee239446982cf095216ca472c4e709b223942bc44bf8c4612a425b84e709b215dc19e8339232e0f2c01e84bf12b1248e0b885b2921b126c258490983be0be4072820a917312240c942839a6a236469a88ef09ce13842cd84bb03be0c8c48480d7044a12a400d8197058e00bc728855102e2081c32388b905060ca473a49098952188c00d809b096e465a478c2fd065d23be0d488eb8b66234c69a48e5891a15da46cc8d30b65235e09c900c91a7234c0d7888c91a706bc27384e1004a006c19085ed045a1914094859b11921fca468c4790f4d2336304857491930aac9af48b585ce412a443caeb02e51dae154876a90bf3e0c6cc434b869622c2167c623232e0b3c16386470c0618da429c3eb12210d2e1a5889a8f6b11e423987b490570cec19c882b26f20ddc428c37f1e8120ae19d83392226072489e433f9a8a040c6a641af835e0cfc3b7c3271f910cfe378833f0ede0c24415476f8de21dbc2ef882b835e126c415865312291dbe37881af09261dbc472890908ea20ec1f688cc8edf124c37881af0ede16fc2ba882b8f5606bc41583e9035e20ec329894290771dd4760476f8de21dbc4778ec10d321c7c4158aeb10a623ac082847326d920ae32988fa8edf124c229847507d212c401280130e7a1cfc8c287070ca61b2c5759343022615440af80990d551b2e76089428c230c8c365451985ce12c43898d44846703740ea41af835e12b428c86110465146644d80e70ede1f920d7c519063a08b4012801b02521db43ee84e1035e0acc2d685931abd146628c833f1fb1207623b8475117e1bfc44f47f18eea1b223dfc2c51aa91eae23b847511f51e9e258871308151dd68e184b08edf0acc0d781da8edb0c8415485ed0ed7095470c476986263bda3b1c2f70ec30c743aa47358e6a23941f588c88eb30bdc3aa475785423e9a3aac2af065d1cd61f683e9119914c6298889e8e37026476746c58d920e2c06583e92619196e23c84750f5517862b493428b671b142f087bf00260094010801b129a196c37f88f10e32207405f80a111b216cc01280130672248c08783431ef91c66183856b0c691b162f087bf0d8a22d42d982e700260094010801b129a196c37f88f10906055434787210b7e248c6ef88d88e2f0c1c989470183620aac0e945e18e02217c0b588b5053a196c2ba8309092216cc19d87170cda057c06b85e10c12408c8108fb70806409a38bc70100260094089470195d6196a37fc3f909f7123427d46ad9b324c6420b465b8cb617844a886ad088d184619f84468a1f18442878f3c867f0cec012801b067e17f425585eb024e110a37ecec1023e35ca37cc2310de70774360c0cb0d811bc619e8339091e) (ReplayFast.packedGroup 6 0x140c2df84910c4205140af80fb0e12301c27685e91e86308c37885810b2e1be4596470998360e5c36585790a8a151c321846f0bd61de231dc651186222243298c2f18364d0c2ba85030ac218ec1da836f0646301c596838b01961b2c1b8402583be009237fc1df23820096112919f004a0812378c4ab0c851b6e24893430aea173471b46cb98261b6c61484a70d96308a36dcc1307d20e2c23d84930db630c42558c23080212c439e91850dbe0aec1eb46db98260fa423d849308a612c439f868d0db6193461746db8db6270c0b5865117d11b6e6cc8d77170d1b2e254817118622fa4356c61b0d011aa618786799ae60592336c35d20d9198e36b8b2c8c770c1c1da8c0704a608b460d863b18461584200863526860eec2df89c30bee2e1a32dc4a90912191c2d986488c77188c444845b045a0dbc2e48c230c8e191424f84a90b0213846098c290d8a2cb2313cee90d9117de23f81070d59130608f842284031c8434d41ff83fe080416f445b8c6e114c22d864723420dba052c08f014a13022efca8f14b2194c54a45d589ba0a9412184df09a60cea2e6c3071bfe094c8db8561032d16ce29291b70a8a045a264c5ed0991169603b91d88b13151429381968ab7126c72e84b08a83142431d40958a8e02541ca401380262862298c0131c1913ee0098e0e89db004c36d44e7802635fa270c0130fc5136600987fe8997004c4cc443780261aa21f8c0130bed0dbe009836e86c7004c26543618026150213ac01304e90d360098360867b004c99a433b80261d2219cc0130e6d0b3e009874a850f004c3a2428380264e1a101c0130ba9072e009855a8367004c2e640ab802602aa0d7c013248106a60099236822f004c08b4197802613b2013c013004d064e25585eb0c85054e15291f2829301141a940758206054a023c013063e077c1218005143e052476f8047004e01d46d0412185a60b1413b40ff83de1e42053c57b0a0a0f1202dc287000500b609080fe804b004c28385408043003c92f401b8e421c22009c01b0b660d8c00981af03962294328891880270d8c00d802107f216cc24b8e8307ca12c439f870700b600b434681af0026009468686510505009602d802106c6006c00983f90b66125c74183e509621cfc383802d035e19441f8401380b60084012801306122bac089866c805b16cc74183e5092e072c21b889f07160e943f285512685008600d85b306c606bc0e582cf003616cc1b1849703961bfc05383630dfe0084229801b0b663a0c0d78025002619446bb893511fe044c43583e9053a04141f89023119a40e2010c01b0b66125c1b181af004211c4016805b0dfe064c32887d111fe0d341f48f8322fd064e1b1805b0dfe006c2d984970396029e298880680b7006c0e585b306c606bc167402d803616cc1b181af0396177c167402186c6065c27384d9004205142ef86f1232e00b406b86630405008600d81cb02e5006e1b1819709ce136419e8339035212dc25d84b30326006c8cb8621004200b406b85ab103a0f142be402d832e016a010c1cb114a13ec48c401b835212dc259819309760094009816d021e0d8c19d801b0672008427080a7036624643d784fb1206040c37f931d1b12371c6e18dcb017e00b46ab44fb8c9e2452270c0250026043c0e5833b11561e84452810309c2371c1e78dca8327065c0c94363832e0d8c27d81a9096e12cc0c9c75f032513ee46c8363804a004c1b181a902da12dc25d84b3021e13ec3e18103125113ee19d84e10b12465c6e384fb1b95162619d8dcd1b9213ee1e7891089c3065c6ed8ddd232d0d8e0e583630b650d36081893484d712a432141cb839605c42d9826b1c3622321a5c31909f50bee18e88f083970d2c0cb81cb02e216cc0d78d2d05f50d2e00d84e103960be470c834b238e065c15985ad01ce07621a5c1cb05f238640cb84e10636077c6d987fc839705ac0e583e502e216cc19385a5035e0fe432d834b0b1212c439f868d050619341a645898c4e05c42d981cb0b4a06bc1a5832707f2196c1f284b10e7e1a3438385891016205440887a70716200c40c83bb06864c122c4c2f10cfa16240aa462782e216cc2d281af02d61f443cd864d1c361f222d2c1710b66234c49481710b6605ac3da81cb07ca0d2c258873f0d1a1f0c6a282f1103d14f61788d4489f70a84913426b91a609aa261c31707ad0d3e17e8db0845f0c7432241cb845e237411781cb069e20aa0e5c1cb045e038419e8339078a23941e3434f82e2214c2d9434b893214f20e5c1710b661cd427384d9039608bc2bc41cb83960cec19c913f2246457c1bb822f11b9072e27d81970aa2169446e882b098605c42d9832706760ce447c87dd0696000c0e5924912520d0c8929113069e432227dc1970aa216943f944c38aa2065c2d28339224223e446e834312510d2e0f8881e83eb07d40f790f885071f4447f867d104908be0cb85ac80c70dec1c38f3e80b7016c0318ecd07b2368a02dc19706763aec02d8eaa8367065c19d8679098606cc76542038afa16aa0cbc2830b6605b41a58203032e0a0c2d983f5045e15b427d86271d5a121c2a8802f032606a442388bf125e35143459185088a1b2a423c339067a121c1e2809903520ee43459185108e230c76084451291211e0d4864f062e0f5c22288b08c4f0d2c10181970506)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x24ec49281030e110d6614784a9003e13ac30c8011004605ec1ac82c105fe191c26d810f0f2d136e1fd818b1cf616ba1acc3fb003e12a427184db002200643f282b10cf6062c25e8359237e023476b88d51196233c34088c68cf71f940088023030205ec304867a8f2f181c301827c8d8310042fb460185461e9a2edc5810d8113ae14784c9111d13a66e987f8851f007c271817d0032008c275818109d2180415287e5058204a414744e9803e13a42ed81d10ff1176e327888e89d305f415284e905290cb63e2832d02fa007c32787cd0a761e5a196c6530f75074626d817d09d605ec6e985db065a0ac40ea80e10bae0c240e8479d84620caa196cdd305620cb23c9c48d1b791d56118851c8cdf087410d90c28bb7374c08a82ab10da04546e982b1003e05cc15585751106194c447454f86023bfa1fac4910cdd0cb608a801f02e5074600880231041045608a81d106320c7444a825105820abc3f1888f0c9a220c0b787e483a304540e883190636209a0e8c1d10d1a045418c884310f636640b5879683a3045418c86990d9221da0bfc4850d45045608a81d1056605fc00f86210c461fd43fc864d0fd9074608a82c9065d05fe08a82c90ea904561fa81d102fe00640c0832d02290fd60e883f502fe00640c08115822a0b7a1facdd307e907460e8832f05660aa43ed41d182fa05ec0e883f5865a0fd43ed41d1865a0742274c019004604a21fac17d0032008c0c083190a9e05f40c085da82a3138c00c91d6821b12046f0401f82da007c3d2801f02da1ec4080885480ff0fec25e401f82da05c408687b102da05c4086801f10aa229c495830f0c9e121477b807f07f6249203fc91d0032008c2538445097a115449884c90bd601fa086c01f0046004408684e3003205443c9879d0f8a0c3c23e85c50e12193c3db87cd088a13242f581270fa105460a888491086007c43184c90c9e219a0a8c4db09d6007c2eb8d990d1646140a885c511763b0449f8445111e17cc30782ab0fe905466cc86950f0e11fc26d84eb003e175c0a882ed003e21b4447864f0c5e22542a8863b07f616ba0a8c47f1b321a3c390936d0992054445684452085054614e90290556031e3e187f4803f007c22280c709d2006427191bf09b60044963802302260fd4040816d09761e940a843f589d2006427191bf09b6004496384eb0046103408984890c4205ec0b684b3097605c409487a502a2038406d814d013611bc1c483f508fe1f5c42c88490802352424f811f0d1636dc36f47d788fe0bb46cc833f0d1e0a7412d872126da22b21fac7930f6e0fd43ce47a5820604143c944e9909e2354082817111320fd614e86fc86f3047c354415182a20de4819838320550de61bc837d205905467888f0f06ea3c4a063c01f088a247442a849f023e05b40b887b1114e040439a401f82da1f5c0088023021a1e94176801f020205c445383f50132054434591851d82039406343f589d20c3c24484bd094e247477b892509060fd447344e982fa05ec07381d50fd1031e24484bd09f2129c4a2887f120a203c36480c1106e0c7c9c2401f89120064063862109d2007c0b887e7094e12f43f983f70b7e0e548c485f68fcf041c00c80230252403408f88ad10fe0a7481282ab0fd51e960118011021a1f5c3d881710f3a0a7424484e309b6004400c81050fce12f41fb80e706aa1e948eb8ea11e291f9e24984a70d52047c3db43f5891213141fa856926551f5e3eb87e7053605f40c088430be60a443eb87e702da0a6c160830b0ffa1a2c8c2884302fa13249658867023236423f3c8550fae0a6c0be8019004621643f387dd061604a4260933710851f9e3c988550fae0a6c3f387fd0d16461442184c90986219a3fec79310aa18840bf81810ffa0b7c6a488490632210a3fec4890032031a3f3c2c105c20bf4424830f0fce1a643468d448fcf127c0be818102ca2a8c42147d78ffa1f9c42182ab0fad1ff624484a7097a05f40bd80e703aa1f5a3f9c48909d2136c319932107f60fdc2bc47e790b200640118129023e41823f2c011004606040bd810f04ed1f8e0c0817b269e210a3eec1450c420c248d047d1a3ae10fa3e4c4a926b91f0e32787f88f6b126c25284a319bd153e70e829088af156422b864908a6117c8db82c50a9d115e16082cd236e115c2a747af87e247e22fcc5f90de11e9e0d891f28f431e8478f905f0272402a3d0c7a11e2604dc81147a1826a04cc79c479b8be6083a3c8cda71a511de624d88d08e97186423e86dc8c772fa4329863b18510f861ae83e08c772fa40ae89c30c76308c7608c1b0d321b2e3468d488c7712a42f5904717d205744e1822d06462cb460d8d490dda304a0f3c1e71dd90576609815d02da30a40b58be90ca2194c6188c2f15d60c241878b8705c6306c239863b07d2301c3a583b5165a2b0c14e86c904621f9a0aec16b17d205b461486cb016a301c3298c2f01ca056c0ae8d7718362e1c0828c1307d2406a365c16d185205ac5f486510ca630c461785752686140c60d80b5180e02cc56185790462151459686cb26a91d7e1f48c128e9705b4614816b17d222243298c2f09da1d262f485971de11d161a1847b08391cde23d8d608beb17e42fa81968e6b0a743544709a6da08041eb463b8c762b0c3288c311112194c617849b0612306c2ba85c92686) (ReplayFast.packedGroup 6 0x9d488e90c70bba1dcc97b8f268e470e5c0b78331066e0cd49a1857503a215443f585bf0f52104c391870b074a1e7c49b879512a51ea648f879512651e7e1f683e9120e23843cac58f03251e3e298816f0f7a1ee43d687950f3e194c32887c70f9e1f04255935d045a1e3c1608ad90f521ece1f487f88f2b14c43dc87950d6a1f3a3cac16f0f7a19343e387c11dea1ea44f387b30c361eb40b787bd07d2125c1988337066a1c0c12e870b020a0e943ca855107751fb60b78477090223ca3f5c16f0fd6248423d88f28fd711cc23a88e884bb0cc419b833508e60972398c92d0c9a24ca298c53110161ecc0b588a88c2f0a9430b472f8ca222f2298c16f066e0cd4405849f023e1f8c39786650d42059415d873108e61ef40b588b282df05c40b7421f83ba087a12ac11904a905be408880502de22bc19883370a621e7c23f8103082a1c7439291850d2a055415b83d68a632044402816f115e1fb43f588c10a6222f2408c17102de22a2402c44502de05c440288c10bfa21ba3fcc3130ff120160b78171066e0cd430d87f5113a22dc0b6879f0906129436f868b0cfa201498e88bd0a0222a23fac487094e1dc61fb84bc8a9f34a4242877082df05b40b7854f0f521ff4474454f8a9e05b42438821094e111425e47e98b561e662e482868a9f05bc1fb83fb11ed05be0b688110a9e12a40b7882507f612f422a81930bd6163c21e843900f701ec8eb416f87f620942a784f90c7a05bc40f454f8a9e05b4408454f8a9e1e6440e84a50c360cdc19a84830dbe1a2c33e8817263a193c49647998a9e05b423d83370662186c19a84a50dbe1c7420985bf082a1b7434c868b0622209419387fd0fea04143cc87950be60a94307454f9266153c3fe87ce8a9f24cc23d88e1104a0cc419b83351056257c30c89170fd20f9c36f87050e3a0e9c20984150132171407d854f10d120ae1988337066a0c242ba85bf08da104c748871d0fd21b7a413c30d100d20960b684451043202c48f87fd0f71207e4058940903b05b43d9481190221f0240cc4a50dbd20561a88e650a1218ca12ec25d082920463fe892680370e9400d84129017127c3f192091d81201e173829d23361a8a3fcc0cb0ff1200e2df85f68fff122425e47fd86620cdc0cec47f020606746a447f986660cd425191cf02cd1fb625283170fda0f5a3fac3d7115e35243dc416f8c320cdc19a816f0fea247c3dc847d0a021a2c36f84a3120d1fd630c8337066a127c3f589330f66121436f868b09921fd23f5c49f066e0cd43a587ea82df1864245816f097a124c2548933128e230423e811f061e1fca3fac7990a0221f23f9c337066a114435081648fdb1a6c33287e28fd71ca43f147e98946129448b4531893e1f8c39786a1061214c418583d68fcf1cbc35084c28fcb4bfc39847e3866e0ccc08f842688331064224841c8fbf0c0c2e88b468fbb056c70b811280ff111403f46178486185a3edc1df0c220eb406b85e90bc60ce410547d9831a344a3ebc2f91b611f4619a83370db91f3618280b3233d1f1624486090c0e18dc160909083eb3a540fa47c3863e0a9c9ad47bb8ada46ba3d8d1f90de204aa3d7c7af020204144ee47af9352040c5d145c784be171c0c446db89ee14d2008c0110f61170e00885c28cb700443d74589802216222fac0110be916ce00885b28b9b00442e645d580221b6a298c0110cb513ee00885d4808f004402340138022004a276c0110a61138e00884fa89c3004427644378022138a1f8c01109c10dbe008843686c700441f8433d80220dba19dc01106c50ce6008833c859f004419d428780220ce2141c011059d080e008828683a3004414141cb8022080a0d9c0110395065e00881b28157004405541178022045a0c0c011032d009e008802682fb019494f41158b0e1bca008c1d10021007e2a980e28023004408a87de8023004400f81810fb60c840be401180221f740b6818106421f6a008c7f5022a1f7c008865302da1fb2008c1150fbe1fd400886530fd9007e00f801082fb17f42f6817c830306043f641fb814207ec33e47b7894e111426247b185fa13b23d3c5ad0a8a16ba03fc4a700fd1e960ec804303a50dce1b981f115411e5e2f3824b05251dfe240838b08a11bfe0e6808c8cf709b4901412d801e002c09645c3863e077c11281bd0c420c1c2e180ab028e36722e1c3070c420c7c0ef8edf23ea1bfa2e0d02502663cea0fac1f51f1d15361fc901689c70a9427141ff800207fa03ac47f00e9061e01d818689d713c495b41c987020722144c2cb051110a6152842881df073407742db859a0b6a1d9c15d138502561d9809482b30bc40ac433b863e0cea274c1470a99139e1828e1e89c70c7c273420d9cca083221bc2a5086d132e154877e85b70b6c26544db83be1f62268c47308ee2a121acc3010ce90cb61fc85fa82fb05f4711428f8c4237ea0c0c6510ff105462069170818f168c114401fa092007a011c2e70906055200cc5c30b821342008c011088a0064008801f0fca0b04011888f02fa06042f982908047007c00c87e505820044327822d09d100660638011003e0a9400c8023024e054421f417ba6a212f2063c011003e0ac42f580c6802313ac14784a9065a0d6400886470bb20c3c49d84c112490046160801f061e12140088023030205ec087827f0b7e)) (q (ReplayFast.packedGroup 6 0x1f440e58b508fb3094c19e47d1867a3bc23e7c249004d1f1e12985cd1bfe0fc42f48ef08f83178c1f847bd95d6044a3ddc5710ac206023dccc6b0ca233fa2aac5550b260c8c3e986450bc60ce23d9c31f26911cce26b8e10874f0d0c1d346618d923152312c65f0e65097631291f4800f1984003401984ba4b1a003c007003101ce00380728cc3001c3304009800e0022399c0070e65197e003865e8cbb001c32e47a98c9e33fa3cfc1b10ee70f0406d81d8866f16bc2a8833b066d1cc617c8e188e5f04040818bbe8e4b11f42e282ee8e47040c77d471d8ca631aa381c64d141517de23c8a088a9f19343298c6e898f31b43288d0084974a8c20541ff8946334a012d19f040a009412581fe8827193467e43cb8bd209aa1a5c7d90c250cde6d2862e866b12641f4833387160cc636480cb0b0e4c3212ec00f0819068618383b506a23994284863482df17cc1a5415787ca16b2053c3e50961001e053815702de1cc4003816f08f20cdc19a81a10c36126436f871d04b906860ab80a7000e257c19887250d2a14020abc0a702ae1a3c34a872103420cc449941a1800e05bc23c8337066a186c24c845082af0684003816f08f2055c4938ef511d219f440b8d0d0d46215a0abc0a7000e36640ab8869077635dc24688fd0cfa208c2b5895a8663001c0b7825d82061dca0abc00702de126430d81568343029c0d0816f1182186c24c88a9000e05bc0abc10304b9041e13a8294814f0684003816f08f20cdc19a81070c3218a417a854f0bda35bc2fe857f025e117c24985810dbe11443e8868b0d421c44394815701320ccc19888b7121e1b2426383e9107a0f9447b82d11466029c8d443319ade124c22f85ed025e15fc2fe83210b1e162c198433385521f8c4574331800e05bc23c82f5066a0cdc30c86df0d16055c3e887290ef61cf438e860d0b7e18bc19881810b960ccc48f8d9910b50cc62a885bf0132001c0b7847906620cdc28483cb0962104c1d088e886670cdc19987970232109a2a7c1a1020e18644378879000e05bc23c8335066e1ad444084950dbe1cf425883eb10e1041e2a788911116106c43e81071089153e19983350bda35bc2bf84930b02153c4ab8913075a20fc36480cb0e5d153e2f6812f000e0cdc3ef846d116e21846d685bf0bee249a236c5ed1ade1174236812f0afe163c2c581cb16a20602236c24b1ee906860b786510ca6068220dc6211aee0eec18185d108aa114c2b1855908b60cf416585bd0c86163c0e5410782de001c6cc81070d1e1c843b941a18342106c003814b1041106e0b78933045a0b041918723124e20d456c89010f6623a21d5c5ef0bca06020d0c7fd000d05be236816f034222cc38189530c36001c1988337066a193c4a7894b0a9e23cc24186df0d161c1438e841b10ba0eec6868551103602841d5441b800e120c0b7879f10361c642df841b12411e7e003816f0e2a24822a7c16f0e06254c0d088b31296193c4a7846d0c36001c19b8335091a15a44908d770c6611fc42e85bf0dbe1ea20d0c16f0e06254c30d8007066e0cd448584a1034223cc241879f08a21a2c35086c90d4620e4442885d07730a846bc41a182de1c0c4a9890b0942186c0038337066a153c07d810110ba0bdc3dc894f090a1e7c228868b0d420ee440786c9013203044a58839110a1eec1fc878b0542090c0d080e88f7305bc3dc454f82de1c0c4a9890b0942186c2a7894f0f733bd44a5454f800e0cdc19a854e88db05bc381846d12a51e7e0b787030f3e254a3d4c71d08351c0e0b7888502de1c0c4a787a911660bf44908007066e1f7c5a3880310b91ea60b7830f0f7224dc24f89210e06253c00388850fbe21744858d990d1646143d481648f7305bc2fe88848f5b162c22b470382de242c0b7870311660c3c00384850c320cdc19a84a30dba1fcc34c87a98d9220e408c816f110a17b446487ee8e07001c24286290c3205bc19b8333066a1ad449b849f0dbe1c0c36e868b0cce1a6448583b90d92026444288391ade17b4154857f025e0b441d6845f0b02206c1ed867d07ca23cc1e2924b0791106e0038331066e041c20d479f866e0cd430d88188f1f0c14059815e8e5f47341f145dd83c607848b844cd8612064c27081d10a8a1752003c007099a19343c7816b000e13342ee872e8ee70cc419b8473082917763c78007099a126430d8aeb0ca222a4425810504b9133600384cd0f1d14c607285ac899b05bc0b588b3094a186c1988337066a2484327894f0aea252c2df85e10fd61f92236c4a11215001e3c7853102de001c23685dd0ee6133449b86b51165133626684770c320cdc199833509561ad445b935d0326228c4148581092e032c7fe83e28ee7250435a88bc8bbb17744a0872392ae12ac0b7894f06660cd49ae8193122620fc1878581092e032c1f191cd02cd17760b786190ca624dc2ee87ed129612ac0b78333066a4d740c9890b1072160425180cb0fa21c441f145dd82de12ac4a5935d045a064c485883905820b342c0930f0df2206a263c333066a125c1ed446d8a6205bc4a9878f000e257c0b586531181001e2639343000e23f42b4895a800f0c24263800711da2b6449e40078aea4d0c184846d000d13360b588ae898f0c2424883970e464d0c2ba80eb12b624f4003c5c90a0613341988007098e0ccc2f581930b12) (ReplayFast.packedGroup 6 0x10e406186b5199605ac4f883130936302c18c85f30552386425f82c310fa2ed236cc5011971095e17985530c3219f4050868b0d22347c36c86bd04ad21fe0618439062621fc44586b51109222e24d86b5063217cc1548e1902d60b0c149811902ca21d434c868d111319f44f2487f8d6a21fc5858731186521fe189849b0d6a21fc442cc1709360fa43f848838d1646143648c1691030fb43bc487f8d6a0c6439885f30552386425f816b05862adc4c8887d8526040408c8efa8d8b126c362487187d2339221cc4390c9a030c4388879998e386c60348718872030c43c82711c361264438887b9c362fbc1f58bfe90e312c439f868d18022aec29e887090f3193421c88790c9a32c41f58c868ed7046460483190be61daa43cc4990fe232c243ac3ed0ab510e606188750872386c19a8c1290eb10e4326833519c110e6061816b018621d470d8271087121862e8824707760abc0e585ef0c1910e621c86c787da0fa45f8443989320ccc430427185fa15ac13882cd0cde082a138c7190b921b1c229845504a6343417e8db1065e3654138860903c610e46968527030121de1f683e9191921d6061864d10ea1cc419a8c1490eb0c5430d833515e227e40ee867d05e21a2c8c286d91b1e08f460a8119063217cc154829290e71a8c556487182d626e212ac2a91c3217cc12a486f82d627c2436c16b13b521ae58c840b133d21a60b589a28cdf03942d746058c0a19bc7f082171fb5219e2948a1a90cb264c33e8a9a90c7037c7244861893230344dd85371579217e1d9867d15851dfe1f68ca8838f071c21c4605a1f6436410a8ff484e30c1c30240a58c321dfa039c02b01490196032807284cf09c4133428f89ba0a3a41dc82b240d1fae18387ea8c03077c1e044fd863e180227dc31f09f5061e27e818680e7148403945d583a21752023c2ff008d1b8624f883a80bb0e1c02e46cb8462201a061c6e101861b2c328885f07d632cc2fe8bfe90bf32242fe8bee8dc3030c36583ed07d2194464785fd17e11b2e06186258b0a31141f58c348b0b0fb41f48c36868f040477d430387d208fa0cbc303032e18da132cc4d01fb0fa462c40c3818603f4328865304ca2dec2fe8b2e84cb03f432880c304ca2d7424d847516ce12c439f868d0e0e1c7c6a489a30aea4d0c2df85510e6e2d3a132c0fd018617f45a985850f2a074424d84b10e7e264c3658b2681fb030c59a82651682193407e8b4284cb126c23a8b3f167212c439f868d0e0e1c7c1a389950aea4d0c2df85510e6e2cca07ec5fd163d030e06186510ca603f41328ccb10be3392132c0fd0ca612ac2fe85eb18120dc460a411d8fde0ac430640fd8ca2189407e87e5093612c439e873f0e8e4614346866b0d920c346688d4913f62bac5708bbd0dc22bca07eccc908ea126c1868cf30a3212442ba93430ab612c46bb85bf0aa2047439f87410e8e2f6436887070e3e1a1c335829d05c6041439b832b083209940a1823101f91b8614e82e30f3918962fe86250f2a07444f3849b09621cf439f91850d1a1b244dd8d49181918962fe858508ea11cc65a4585893612c439f83b30d96306a061c0c30c4a126c72a84b10e7a4614364823e883b2fb41a2c64d17d508fe62e864d18b5030e24d80c31d3a12c439e91850d923112061c62510c23f242488575268635dc2df8551066a11d430d8313093631644508b9118a6074457081050a222b2c2ad84b103ba0bac08e811b0e7a1cfc3a386e1230a1c7c11f880f083a105c0618345089e16142a1486198a2317442fc47509361fc242bc67d15a918962fe8bdf0bd612ac1b885fd17c10d1e33e8d9910ad0d161a383450c4914de23a8536905311d428c87191a1a16fc258873f0d1a1c7c42f82e71051217e50289b313ca04146ef48298d4620a228cca150a3233ca42ecb410c9a2d0a42dcc410c9a310a42ccc670c9a319242bcb0f1a1a2a7229bc0a10a6d21560818b928fdf091c2e9818080930694026804907e917fe01f87ee86ab01141aa41af837e17fa07cc2d301f206ba2cdd2a70b35101e20382848bff17fc14a481b83c2025a2cdc81b0b35071e0e3843a832306440ea46058bca1812429cca70c9a32a2428cce10c9a338a302c5ef0c0a1eec31a484f9f9633c2426c4d31fa5212e2f9880a9093063446d9198908f16b43d385a0908b2d3c3268b4c908729b43268a6a82df04640b7483f8416141c102483d837a0494965483988ee11d45ad483788f2217a41acc4f0c9a3142417cb9d0c9a2e6a1a5c2b106950dc61c580cb06e120ae41586510ca63422415cc790c9a31da106cbe317be0d0c5ee419b83360d44284820c905335145e348258de2208e8c98438904311e423989ce903f4acc104481d987227246cc8b8c8f1301143c4481b83c6082a40cd27921a5205e8b291632076448420884fd0b62171a408c653198d202e22a91ba900b182c137861284cf00041334393812e4dec1c983aa8ffb4de40e488512225175e2eb860a8ff30a745c547f3a4f241ec8d347ef80820fd22dec4070b79102600e840922e11fb6006811307e91fae2b5919e8fcb11cc23a8cb88fc7164c417436386c60eb23eec0170016044a147c33d0b1e08ba078c14503be1f74078828e8fbf007407890128bd30a745c142838ad61c6412985c90505115e2c9845726ba114c1d685e90bc6))) (q (q (ReplayFast.packedGroup 6 0xe742584047814e11d4023883d108a05ac63d811f111b0c5c181855a908b05ac636483d808e029c256884502e6126c4428475142e339408f83e91079221623a88650e7a21dc2584865a30a130a422cc6d0e623092023c0a70c9a011c422816b047e047c23a83e90ab60c4c5a1883f17d921160b58c6e808f193424d88450c9a2194442888b047e0fa44688b9d008e2fb2442c731035621ee23a8879910a10e62588439138d2196326847510ca2d0c11f811f06260fa42ad486588ea1cc443287310e7a461442bce8707ad21166378731184d20f62ad88d1062e211461943638f5a0d8c2b191b68fb7163c0c045558b2615542bf8a9e8faf0fa466a476b9f9a33c2397c72f135604144fe4713855217b430bc4470c25126623a8895137d06de39e873f230a1a340db445b87d227da17fc2ff0c4617441dd82530ac2116a210c2f90fb507865eb840b142506de36489f30d462eda0c6c2e505c62ada090c0b3054606348cc812103c2004c04481b726610e8637a8cd887372c7420589a286df174430b433587423c0216ec71f0d1a11d4200810300ea4e041cd841484cf2c54468899a8187030c1ed424b96760cd462a40c388421b7a023c36f05ba011a053c0a7018612649b2824b0ca2194c6658cc9113a302a125c0a704962f7c12580a701864d9441a8499113a3132091c29d1701042e2f9831f028a0c0415284fb0486091c42b883d1afa060409184371ad6042c013827903ca099a24cc0a701864d9424c865113e232e46a4868b230a45f460581190be6232453a449981864d94053824b1396313441a8c5108f20a0c24c8ac9188e14f4346873f0c4a12c2125c24b014e1ad466480a70496193443c424b82d6030c3f180a704961c4c64483eb1965092e06181ab014e19341258713014e21ea389c0c3014e1c4c0b587e303562ed43bc89f08e2705ac06180a7035619341258e1b13ce1f5c55d89b910e61c4c486424b93de1dac5d9824b1b1d1f5e18d82830fae29ca439c6a30a7a2eaa3fcc873130503f61f480fd0ca2338a3bfc77f15aa194c585477f8ca2193456947379612194456842899116194c50b42558b223602106c1b103ad058e0d8935f052204640b1828883db0c7c91e40a781864d9412a847503da029c24d88970ca21dfc25840a783da226412a80c308ea126c10686510ca6029c23a888c841b126c0618475041a029e0e88591014e16b2106c49b08ea0c0c25841ed91320954061873d0e7e461410681ed0ca245f40ae81190caf17cc207c8c9152d07b60ae84ad10764d0c2a885750b92173c2df8309092235dc310871f0e0e0514061831f000a04c426c81ed0efe1cda0f6c23d0aa21c1c368861b062e2e646318ad118b20bac08286ab03da195a106c89904aa1d1c335873f0e0e1b4439e9185018612b424d820d061e194432981670182103c619828315d615d49a18ac7183e2e2c3fc85bf0aa20b94082832b182e4dd4355440f913a1e6c02b420d81861cfc38f840f17da19345f58aeb0aea2f8c5be85bf020a083420c440f913a08fc1f485f3113a20fc39e91850e7e12b42078d8f0232232402b440f8716126c3be870708ea31ec56a86190aa6196436e931f081e216244ec1d10b2206fc44dc22901be16b241fc31f028a0c140ef80b3233e20fc12e8339050e29a2078c0cf01a2009a012c31f028a0c140ef80b3004a4702002c3090c420c7c0a280b3000a03c41fa47cf819e03443e7473798ce1cdc62147eb81661faa44cc2551f91225e23a80fd0961222e4ea864d13ad215e15291fc808f0a9402345bb90ae275a12ac16b018616ec44582551426224e70d83b284ab0c6c3ac82551c362e1c24d875f11a1095618d86b51a121d645eb840b0d1646146c78255185d222e06186b50b76224c4458a171c36271a445c6b5112e0a0c70d888a912f0c6c35a8c330be60aa470c82c3052206c454c489381860c6c2dd83171126225c70d834f12cd225e18d89c508ea17cc1548e1905860a4c08c887513c5224e061831b0eb211d444982831c360d3c44a8475121a0fa452348958e7e1a34351867d1555224e061831b0eb216ec23a8893171230541f4877891271cc42f982a91c320b0c14981191b1e1a6434686a30cfa2ad242fc73f0d1a217a448c49b11a22e1a446c8710961211625f8bda8b77030c32686b50b76271c35a831b0be60aa470c82c3052206c44bb45bb8c9a06ac35a8475111a223c346873f093606ac35a8475108a2bcc5de85bb19a1223e351867d156d223624d81ab0d6a11d4398843910cb305c422c3e9096110e639f868d0d462e2a061c0c30d6a10e4061884516ba19345ad8e1b1645211621c80c3108a219470d8b2c90cb030c422843910ca386c59848658186211421c82711c3605ac24c847510ca12c41f68b2090cb1cfc346886490d32de43268b76908b10e4061884510d22d3c1f6888c908b030c21c864d108a05ac4d0484589321934061843908ea223c55488450cfa0fb47c1488f8c9a1cc4597488d8936234458e887d897e2cc2437c627196110e621c80c302d6279a21cc0c30d6a10e444680c310de10e443e888d018621ec24d88d1176a12fc605488d81861ad4446887d0872030c70d8c30911b030c35a80c310fa10e470d82711116386c0b589c69117126c5638c1f0a6e22161f48c1690ff0e7c258487d90fe) (ReplayFast.packedGroup 6 0xc2c189918523f20b7c59f86a505164672061c007003e00940b580a718d615d42df826501660fd407d8f7918c50096003825d003e05ac053809f023e125423a8c77004a15ec56885530186217c13284b0818717b42bf8c5903c2038a012c00704ba007c0b580a7013e047c5f4849508ea15fc1328c590b0212c406186c50e7a2cfc1ef80c10049007e12e8007095a007c0b980a704ce0adc1f482a118250ade24d84750962217c150c2fd1ade2d1c2bf84530b9e4aac9a9426784ce0bec23a82a10e621d7a150c11f09360a6c258855b0e7a1cfc15b8313230a1a3435280c105420ecc8258c1a85430a842e1886a84cf0c7450382ff0e621f5c448401f800e097400f8fc8813f1c74636401f860615ec0538267063a007c3ac809e857315fc29d88670851027e1f4811f08ea116c1b28ce115de2eec17886911dee1af415c809e83c31604061401f88ea1254258831d10be17b42bf85810eb211d424a84b10e7e1a3408f81e106de27dc4c680c3003d0dbe23a84b10e7e1a34468867d15650c0e05382670e6211d408f875f06050d961f4847508b61a8c5dd43038ab60c4c59683b303562242133c40506061f5c133430399fa281c2998afa84cf126c23a8f8284bb001c12e826702d631e2133c0a7000e0c0c12e82670aea16fc248847502d6130c6bb869918c62e6416ec71f1c150aee082870884cf05ac3dc425d814e001c181849b08ea0974209826705ba2854584867d0d161a3c8c2872107ae0aec1b28cf285bb130c34c871f0c3611d416e8a0108021b741cc83b301f604141b789ae85bb1a3433e82dd15ed099e23a842109621cfc34685bb05fa047c133442188ea047c18b855a8827126c57d8ce7140e1f5c29b425d814e001c12e8413084231e44e984c318c60b7434c4421814e104c1f484210e6230c2210c7310766130c34c82dd199d097624d841308ea047c258855b0e7a1cfc15b8317230a1a342108bed04ba06ac42b44218e62319c6a289d688271ee4202c73118450c0e256883b02d6029c0e5849b06050e8650a864d14250c0e08f8475060621441f484b10ab61cfc18b868d142a19f45844303823e12b441d847505f221441f482678ab60c2c70c875904bb156c18b84388397104c67f404785f23552003c0a7000e011c0b582670396047c24a847504ba0eb42ec862509621cf4393842b17c20d745ee425d82d6047c23a825d07d2391c2ad425d88ea161418141cb82d6099c9a083a08127196c2c784e90396097404987ed03d10e862bf8581092a11d41d0838b07d21b14258873d0e1e0f6c1ae8b328743047c23a8b37062621d461b40c3892a11d41c583e90962156c39e82bb0e1e030a133c26717c9011e00384ad008e1d8c0b943038ab60c4c59240478606001c2568173014e011c24a8475074210841d685d9080a1b1c25844058e7a225439389bb023e10ac1ae89b6874311d41d083ed07d22c94189886d1dee2e821d0c49508ea12c439e9185074212543648b0d11a2264a1d0c73d230a38fc592404788ea126c023842109320e6e5fa83ed0961011e60783e908ea011a181c007014e12b418184bf02e50d7e2f682a50c2d099e2f6857f075a1604133430388ea092c24d85ed0afe0eb42c08267060612c41f489cd17221da459b43038e7a1cfc8c2868d07ae0c4c4ca86a3161d099e62a86c51675092e2568712836f18443a687be808f126c13381b70961001e0038047014e05ac1258aeb05061dfc181835f17d90c0e575828306020a9442c835f18f60c0c08f849b08ea12c42ad873d0e7e0c2c18987270efa2d0c8ca86590bb216fc91391f3265a06f4927435f823e11d4326831710ea3102125c00702d6029c125835f17da11d408f83170ab60fa45f0435f814e011c003816b049611d41af8575113a16fc1cd8b9d18ce2d0c08283130e110e6e23a811f062e130c2ad869907ca0fa438f825b1722382c529435f814e011c003816b04961dfc417835f18f6154c361885886bf047c23a888c849731bc1418be5113a092a12dc2ab0b5a16bc3d38563040618342e482750da5001e02380071f9108ae2e883bb054a158c2ac80c584061832003c0a70936001c06284ad1c3607f443d40c5814e12b470d81fd018a11d408f83170986156c34c86a10d1a1c7c115867d134a186c4de8401020a0e64228422b92fa130c34c831708ea3bdc16e8aae83fb174415780c9888e1852062ce1b093211d425883e91c36303a003c0a7103a126c1d0800703561d6425f830b08ea047c42b855b10ea1a641f4868d11122bca003c47510f211d470c831905c20b1400383e915e627ec08f888f0d161a448c286bd07ae0ae45de8ce5013f02842a98d1f03fa040412d8790800f047c23a84b10ab61cf439f82b905760c4c8c2870f0d1a1c1c3be839b0d4a223c0608a17136626443e589fb0456154c32c838b018a03242c086ab0dbe150c1ed809f080a0d7c00343a19a022bfc505855307412076326849b110a282461284bf179a220464e439d8b8a382a141c54f18d9011e0538047073a0a0c686856b268611d441e881d13ae2e743b48b42903b11d408f8317098621d434c868d103920f6141849b0e6220f41f284b10e7a46142618856907b15ac2d7439d8ad64d0c68681110506126c23a84ad0e5e06842239041205e20f41ce81b704cd20f623a9041205e)) (q (ReplayFast.packedGroup 6 0x164c08b83ad0a5a226a214cc7d01ce16b2049ce1b012510864f589f507ce277a06ec48d0ad20fe42b787e90c65024e0b98159113a03740498a56822b08c451740dd812605642368a23152628bc118811514ed024e0ac809303620aac12d81d90da6037430a879b088d0cce252833281270564049829b04b6039c0ed804902e5024e049815908420aac12d83f901ce076c0ec857324f2143c61e8adb13be2d248d58755190510860ac804905561ddc0e8409382b211b463a8bd5053a05640b9809316ea2c1463a81fb19bd05660ac8c7108272a3c17e825918510f2e1cc8180866311242134159985219dc0ac8cc1091a35dc19880490e022a3a198cc2916022dc419883cb082634121e5cb7106622c040ee83cb19b510162528db483ff127c0ff41e7864615bc20284e1058610641f881e7030110662e49200880b13742cb87d0820f0c842f68b470f2e15fc08391b682b310145808a0d0cfa1a2c8c2830f07ae33dc20c8d0502b2363c61481190be6232454744198bfa30a2202cc29072e4d0c71d81310baa15242028b71063e21041134405861e10146828b010662104e08a8cda880b0e5c57593430aea2f446758131099a16fc23d81050e1233da1f6c3ed230a1b941508b8487db0f5c61043dfa57e0a62024c30909224d1c024433184622c02132c4a10661045e3d683ad26ba114c08b41fb84ca1b220acc3110c362c045068b7103ba08c40fd81590aa20f7a1f4c43f101616248db43df87762f421e5c5db0afd0f0619187c708a64d5432385950fb1087e2c380cb043d0e9e24e9360873b11ec1c583e7074d0e6e38a84010a2507a600681e8857f0afc3644399863e06c415582031bc90dbe2b385ae86cb1a8405242dd85ba0daa1b1c58f0795056624180a102b21472195c6ed0cf90b96118811485bb149c975822901a2476215dc52724f208a215bc00b01a509762f5826a832f0094091830305c9048e061825d08360094061824b04ba024c05383031806047c24d8bdf1702300409181050d51024e9a1856315c212443d68309028a188c190819706c6024a12ec0250606097416e8bde84bb029c0128303056e125406184ad06be15fc15d85810b2609742258477095e21bc41c425d84ba1a6c34386990e3e0cac09f8105188e194c65b432b853a313c1ce8c46860705ac12542e59022313216ec6531811092e1258fc885772ecc3298b8e856f32f43298c488497092c061802505fa0c7470d8db11489092e061831d0eb2029c01280c3056e1254738824b170226e44688769180e0f942fd8b228497029c12580c2856f0c7465e89e9093632ec3ac8c03175a15fc3b681010b26046477d831316a90a2e27f85c6832f1eb40cb81b789a606da12ecec11cda0f5a0dbc58f0cb503f62c981b6818700940618cc90186009407e8651189903f60618025180e05ac061802501fa1cc44f68cb515ce08ae26192a30a7903f601280a71975030e07e87e5018503f611580c308e6009460086511c363a72061c0c30516124418486370b7e029c01280fd197e09746288ec11aee1a645da82dd19710a2e01280fd1996194c628825d82d6030a07ec0c304562bac061822b09220c2431b85bf0ca2009407e825d1c362e3c6238317057509762618b810d321c7c7058c0081fb19440618025014e03f2115c651018600940b5883481fb05ac62440c38186009405386510ca632fc4f88ccb01fa2ed41158c0a81fb0a7408086fc8187279c07e8025014e12b4061822b03fa2f7a061c0fd0186009441a81ab097e097466588570d321a3436c89f084bb193460441e18b0216b207ec0c3004a03f40f089cb1c3626e20f0c025018603f40f08c511c36302a0f0c31709863bdc34c8b8f0d1a20f443987f881fb20d407e89f10c9a27ba07ec11f01fa332c5da840b02021da4345879116ba302c8c2829b0d4a474453a80c1058a0f0207ec3170c9a3bdc5d940c3814e009465f8c490c9a32f470d8c02804b00940538007018603f4329825d03c215d457585bf08ea1b841f4830f17760aec66741e1800e030c05380fd004a194c12e847503c21b8212eccfd268615d428185c9184615fc66a858107e21b145b541e187d2338207ec651064e12b43dc883b01fa12446bb8bd919e6055e14e81050df903f624a83270ca211d407e85188187001c05380c303c21eb40128ae12686158c236841b08ae074419e858f0c86124c145815704b90a8614e82e306550a2e2f4828b08ea0e6a145c7470cd62afc1338b2883c3030c003865108ea029c0f08491268615d438b85510b7e2bac14586e107d216fc76086990e3e2ef47058cd085172bac24d847515fe2f3c6748c27053a041444e8b6f0462099c37386e90e3e3b6c371887f0831078600381e107da0fa43288c8e83c3029c003865108ea0784370849b14162bfc29b8ce883c3126c06180070ca220a2061c0a7000e194c061887703c109968c3826683c311d40f086e104c9099e172830d0f39099657e82670b260992133cb6d19ae08c4379858104cb15fc61241e183c2097623a86e083c311d424d855516da12c439e91850d92335a061c007014e19443298d010ca6194423a88710dc100963b78006803f1bd466a4007800e097400f802502d64d0c2ba85030612051405380c30af215242a28c6b04ca047c24d862308ea12c42ad873d10be) (q (ReplayFast.packedGroup 6 0x4c05d8bed0e5219943a582a509f61c7c3a0838905721054258833b06820f0a0a9cd0f083e042c0a986530ca230ca0a9c1ab1a1e054a0f2cd0f065a34020a9c34517da1f8c5f2410998661f8c6124013860205145f68c67054a042c27d831f03da31bc0f2811f00261bac0de85d902a502ee31f8c7a812f07f40cb81fd04a2098405680bb019e20ac1ac936502120e4404b80270c7606f429d439184a209842568c7719fa33c4187811f084617642ef84fd02b9033e0b580ad84a209840d58fc8812f07940678391015a025a039ceb51f9e01ca298d17b0b3114b642d86530ca232aa13cc4ad00ad07b612181ed000209e228ec2870b590a261448651111508fe11f86530ca2339227dc4fb0ba6172c21b82db03660a1c915441b86fa451a058c0e701c24c9405880e7083501ce7908fc500e63e02260c2dd2275106e02283c486cb0d940b4426184c212fc13082370a3a07f40cb816b09821d8c20d451d8ec607f40b583a10a3a214228cc519185d147623c847110a514663268c308a1f235c79044c185ee1d64166930e84c3098408e8237098212b40b9830d0ca2194c091835901f6048c68784ad0a1e144e23984ae8a1f33d41af8c1c898312b40b98313095a048c1ac80fb1a1e130442c835f17c5130674584af87ae1a6c34386990e3e13042ec841f095a04fc9b6829b093316fc15cc4470c1d09861308fc9105605741808145057214ec72c857f03724b4a130c4ad110d047624c8261023a12bc25f876309ff30943268c26899b1c0c50444af9dea048a24cc11d04c207f417b8cfd0c9a1d8467f4261823a05ac11b8261097e1ad405381eb014e3bd420d447189361b241f587748837106c3268c1f138e220c280441b9406271460e8c1509361b2434c91850d1a1cf429e84b107d62b72130c237014e05ac35a82610c52193442883a119e61b24951850084c3126c31f885114061b248c2873d096209561f58ca6823b04740128471023a095400382610ca632f2130c41b0ca232fa003c00718910956053811d895a047431f82550ca61944680863f06be309212ac63f095a31b42a7835f17c90476238823703d6098432886531a1e126c08e8ce519ea1b2423991850e7a095208ec5fd0bd61e540c985810b16047456282310de629ea130cd0f04c208fc36491850e7a3a2c24d84b107d6216a130c2470f2a06cc13044758bd61e540c9858b0fde182a238c47118d6194c0fe8cfc88e3029c15e863f0bfa11c43298c2e88e30af42fe8be888db31641f58c3e88b711dc2fb445788f211cc500443f8b161fba11bc4ad046e10fc22b8b1b0c9a2c7435a87131619115e22b8237087e3bd458c4457887e0c9c11b8007162510fe11b8b0f0ca2194c58c8b1d16360aee0498122846f08dc15d87630c9a21f215dc23703fa12fc5974237846e030c31f82bb10b908de11b843f0ca6106c256835f165d10fe256835f163d08de59f81fd046d0d7e2fe835e887300945d8442b97b219345eb442986ba44ea209c1d30f4a389a206ca410c9a28fa1f6c9b30c9a26c21f1cab50c9a2ada15ec82b091a0af2192c5bf054a1832110c1a704410b7e2f08bda857b35dc41542bb8ca2194c5bd42b784622632138c231160d09861fc85ae84ab12c41f58caa846f194c5bb41fd8ba235dc2ba848d049507ae1fc856d0b5d07a671791a883a30c3c3fd40f583620c7c15585ed041e4d7c6fb80cf01a203d43d2802683431214403416986264c5a0afc3f9055616bc19d860c82b31ccc20641139bc2182a087c2c32161041e7698f58815f003415b40498a064da42be400580920ed40028049015e343454740af800a01242e882b10b7219fc4248245016602bc0874005809200140b583271c3604442098271025623140838dd71709041e0f58629200619543c686cd047500160248107000a1fac0b9400582e6041c02480051851041e0838be7009205645d78bd1022626b4173848317821c645d281031a8a16fc1a1936b0d1d05660838049060e0a740af856b15c246dc31a81111bae11c42df81a102b21a8c3478721180a30643a28bf682bf30a4083c10700922b840b9415993d627fc4ef8343205e182480f411395c20122083cc71020e05cc18b84a50c36012405983f501f633045e88b7119b60a741c5858701961b2431386990d3a15d41f386d10d7e199c67585bf04c20f8c34082bd0a720882083c049060e041c63a8b3d172e312c2fe8b470626318463481ff18ae16fc23d811f0196382c1008168820f34142fe8cf71d821a643468107141a0b9c6a28cea820f17b4097804901660fd407d83070bfa1f7467b924f020e0a6c37e404980920564089886103f9044e4438048812712342b486330b922b64160856f0f5a0cf46a881808093024c0248ac081d74a8c6c7404982b2012477a8093180a306407589c10cfa0284348870b18220e745fb40eb82d601260b980931582024c5c2809317ce056402481d10b2216b42ba83090bc212449a180eb01260a7407380df04aa0aec15a850f14cd01260ac93430ab215d4024830909220514049862107da0c94089815f01c214c40e88429209a0ad2089c2370fbe0b7c0f48112885329340ed842903a50fb62ba81d126861564281833d0f2a163c3d888c50c8a0c2c2d684470ce21f748ec83ed18ae31a43368c3c87db2cac11883ec822f) (ReplayFast.packedGroup 6 0x14417189af087210ac1da822a85c7014406780730442115c17182eb1c36213c77b86c1062e171468442eb98363664345886518610b8e44983a0827f04fc061424b942a19444e9422183d2088419180cf00a212541258759135e2eec21c847903ce2f5c05d8bc284c3156c1f58ba681770bd430c811f0802040c6a28efb0d16461439383a701761a92110c0cf03d208841258261055217b407a841f095a2a0c24c86c084c3125460988d107d62fe2125c1e900a2092c0f480cf095a065c07a85de8497079c125422183d2033c02883b301ea25ca0f4c1e904c201cc0678051044226bc5c3873104572f645e1822b1565088603982211c3601cc11082fd019e01441d9824b091a306c71986c0844307a413080cf0856033c02881e9074211e43b4886883d30b8c03980cf00a21cc4154857f1ade17b4229845f0442386c11b8261092a26bc0f484790496047c18981650ab61a641f28ab30d1a1c6c1e4422180a2033c03982e3044211e424a88d10ed20e8c5b042218afe1604398899f131a27dc0ee83130d92032c34e84cb0d7e0882171c261019e2e1c0678b2d00e60c7402882e3069e0bac4b342e3819e125417183b285d711e43b442e3985e0af6189811f068d0a3e21c823717760ed437c8ab284bf333c37c8af684ab0b0c76441fd967e31642388c3e832f12b441d863b185d033e03980cf00e601440cb8ef50495065e028825f00a2065c0398051083e12b412581fd056616bc2d6856508260af41b041fd84aa07f420684790d461a2c8c284c3092a234453e83eb108509560398255051e386415482c50f3e01440fe81c2851f01440fe824e84ab01cc028841f095a0954154824b051e057c2d785ad0da609d415ec4470f450a3e0fe8051038611e42068ef70ed228d2138c33b0b5d09560fe807300a2079426881c3081a1da4513424f938e19344e241e5856616bc2d684130a5207920fec1fd00a2097a0fec05104aa12b420f80730e260a3c028824f03fa11e4256841f00e61c4c5138769146d07f6028825503fa097e0f5824a84ab0cb412541fd895a107c0398713051e01440fe824f8566357c12583f90b5e16b4209826918fa1d4c07441fd895a107c039871300a2259a0f2cd5f082638240d2800b238d070e4bb864d12e9065e1fc824a829f2f1c4138b668247215408bc101020a273a05ec1b30b5501ce7e4805182d6045c05e85750b7e0c24028849504c201cc061867501f6097c08f86790246318c14e82de824711cc3844073817a048c028811704c2107c0ae83090cea1f7492793430abe15d4281833d0b920ed405a8397092218840a583210afe13a42c483610f7a47c414a800d0bfe0aac1fe80d300e5048e05e805104c2045c9a185750a060c24248841f0b92048c71d85b306c202cc3c787dd249e05740f2829505a60aac27341238afe057208bc0bd0bc2048a05ec051092a045c130819702d6070c08f8b7718ee2f5c0a7829d05c603ec0e880bd04e1070e08b816b095a20ec08f865305d5053e63b873517ad045e08b805102d614b412f811f07ae1a6c332823f092a0fac1ae83310ab5045e09183f9091e02d4028841f095a070c08b8653024601441fc8261083e12b4223814f17f607f460a411782460fe424780b500a2107c2568117038735bc2f681b708be28cc22383c503664c8c309860b0b6e002c01082ab0386079208bc16b17c2107c091805104c212b4223814f07f205ac08b414f86d64c2c26f84d30bad045e20f84ad088e07f45ee405180a209540f38117268615d428183090646188c0a28aeb0e920f042e485d509b238ec778857f049e0fd406b814e822f0c2408b4255892a0de432982bd19c2047c760869b0cca095465386e106ba0cc21bcc05102d60af408f82eb98b21254236837908ee30fc258835d0e7a0bac31d4379892a31041ae837908961124213872d0cce0f6c5888bea86f31254258873d17d60bae38787270afe109c2c0844f07b50af60288141865a048a028c14100a2030c0b5813f0bc20af4326801317390af60098b9a827f0af45cc40518282030c0b584ad04a204fc41580510c9a2fb41e18056827f09440a080c3016a05ac20f83090bc20ed42ba934307ea1cdc2df85cf0abe03ec27082eb0fba493c5f4831f040606fc14a8299053608f4344813e80a309440a080c302d612b44158c7b17d60f0c0284141818602d40b5801305be0a740a08379047d0b7e329865105be3f520a0c0c3016a05ac14e814106f312541fa80fb06f1050614e86530ca2030c24a882b023e3b041fc869d0d36199c3438141010203a42d68cab018216041f583e08787136c0d882ab03a6104c2b9854c87470fac5a54399863e4d621c8c4a30c4d0d7e264835e8713135c1cc425f861e097a1acc49b080907fe24d81fe836f13740db428f89a60a3a1a2c237162d09861288260823b094408e4025872e0092145c147081100e601c828a83eb07d400142ff85fe390c0f98f8885ff42e41d190fe856f154c63b425f862e0c4c5a141fd87d610a20f6c66116750796190829882c33dfc12f8fa882a70adc4cf40bb82c20f5421340ad833e169a04bc32305fd004e04b8123012e343c1288261015a0d6407d832d02a6004c3298651061e33d428981e48027094413084ad03560d6407d832d1a1e054c24d885905063a2c20084af062e))))) (q (q (q (ReplayFast.packedGroup 6 0x10ec26a843c809b09446208c65189e0d0c026909b030a1a9c917823b21d1050600387f518e50266243877080eb001c639816d1882039403a8487000e1184639407598ca275404c80750d221c2c627839d18b504fe0038c4118e6129c09f84bd256603944cb82ff04122b4a09fc00718e6121c2ab834109162754627835325863994022820915a631dc05083fb1f563c041c3911f25863e8a083c1070211047624485cc82130c8c84841078f824d5a062c2c1210d017624e840106ba109a018c03109ea0172061c007165630440fd8ac0816b127c364838b06ba0f9c06591ce8163001c6b240a7820e029c8ab83832255029e1c38ea8813f001c52b40978b0e338203ec00719bd01ce2f98ad680a30ff414a4025933627cc0fd8988803f0c843cb401385560312008c0db0299001e003801f004a014403982b3014e05ac009807d085626bc17e8011076a11e46d98639046e104c0dd809703b6389c134800d0936034c5dd80e907ca1fc204bc025000e01cc05380510026007c03e842b00220ed417e86390566104c297834f061617bc0b589af08f21234058846508be2eec221811904c101f600380730026009405382b300a201f417e8011076a386c6d98639082606ec04b81db1c4e09a4006849b01a60ecc07483e511a1025e012800700e6029c03e8011076a004c17e86390566104c297834f061617bc0288e1b091a02c4232845f0936110c08c83b308f237bc0b2407d800e01cc0b582b300a2009400f83a10936102c34591850a3217cc18c825902c60b0c434829306263442039c00700e60bf470c8051149d01ce028801f00f90146012801f000e029c0b583f91dea004c0f58051056616bc3d384130b5a15442b284ed035218342df8a0300e60fb41f1809705e2040c29e868b0d1e1a548c287210f0e027c20b862f063206c43cb844d17b608dc08c831502c901ce0038013004a029c1fc80510f4e16bc2b282b303d6104c2d681a9003e01cc0d88e0680e7001c01280a71dea05ac1fc80510b5e0acc50184ed0c1a16fc2a8801f0936093c20586950f0e0bbc60e8c1500e62fea04fcb8b0c9a2e22028c025000e029c009801f1dea01442064097978e19345e24051800e00940538ef502d6007c0e188430ef20fac53e864d14f5009600f800700a200940e582fd184609645444025803e001c0128ef501850096003801f00a2030c0b583f9099a116c00981eb013e102c17680970d2a1e1c27f82a9004a16bc209833703622db2012c051003e009204fcbcf0c9a2f3204bc01f00a2001c061816b099a0fe4205868b230a126c1898165023213fc18c82a91c320b0c1388292804b2a343268a8a803f007c00386b500a2004c5e5802516d6308c07a8a88804b014400386b5003e05ac503840b0d1646143648cd4803f001c00f831d0d6a014425683f9065a1d6438981eb03ca292a00fc303000f001c01280b5003e004c7ea401f816a00943288007003e0424671401f804a001c05a829d013e025c1da87370ca2007c125840b0d161a348c286e704ce2de48be81190cae30c2084c497004a001c05a829d013e025c1da87370ca2007c184867509c203ec18785ef0cf2046461881fb081e2de205ac025003e027c003805126ca064c08e8581051e027c00f81930b0217f49b28025000e025c1da80b50212366434586631825042612f8b64816b001c00f85fd0765025e053801e804b001c04b8025027d025e012801f000e01449b2811d173100962568173004a001c04f80c30ade007c184857509c2318c2398be903fa06fc18f85ef0b9231e418b8097023206bc14c860905a60fa4113409788da156a012c251003e001c9b285fd02ba20844da81231dca1a2c8c28b1f0d922f8200fc09f000e01443dc80251796047457583bb0c7e025c50385511976007c57d402580a2001c3dc809f016a009465d81e7076a2dac66a8afb01bb0c3411881e9054102d6028800718d5027e00384ad00a2027c41d85fd032d027e04f865319f901ce1f58836800f01cc0a0800701ba030a003c0070ca2194c028814100e602d405383f904f216bc2b287a70b5a16441e58108800f05040288007028201cc0288283014e0fe413c85af0b5a1e9c2b2859107961072003c0dd014e001a0a0c0730282029c1fc82bb0ca2194c0a7822116f5053e0398051023a050405381eb057619440c6823f04562adc4d9823108f2053c5de86ed1a8908ae11f82bb0282029c0f583f900e60884186877f04560a2211fc2bb061a01cc028811d0282029c0f585e105be1dfc11882a10dca461411f42bb895a0aec0b9427980e609e215dc2bb00a204740a080a703d60fe403982e3055616bc2d684130a52211a171c4ad00e6050405385e100ad0aee0398141014e0fe4110841c847f1b2411f422b88f21b2a0a0c05102820fe403980b5044315a42d7414180e6030a05ac54f098d01ce0a082bb00a2047405a80730bfa08843298b88844317f45be40b5816a029c2fe819307f207ac2c082210ca62b1459782310de63052110cbe117d62c7c36486990efa2f8c1e98724816b014401280b50ca60a745b68cbd03d62bf40fd8cd683d31b5c37240b5804a31b462480b513a2102c067c68b230a07b205ac3f9016a07b434c877d17ca35bc5198c5f0aa21c92039cb950ca62f32028c1e900e60c6c3ac8221019e) (ReplayFast.packedGroup 6 0xa4e2f680fc84c70a9c0d8831b065e0b143b942238742121426341bf800a0c240d8878b099606ea094c489000903f6154812902e203f43e1828e825305c400280fd073206fc0de87c3063e05ac1dc82d10c8a0cbc16182e1058a0a4c131811901be16ac2a882fd017a04a42df822307a60b8c1e584850d2e363a111c00504450bf628780eb04470c2415082d302021ed418b8efa81fb0c7c0b583b9065e05c416182fd05220a4c0d8822301f903ae17183eb079603ac33e450f878a062c1f6819723a60c5c1a340fd82320c24150839d02fe1a2c8c28d8f05a603f414741298b7a09340944503845628942a98a9487bf0c7c1ef44ff8a8a067c2d041238246045c4d34479829a040423c44c1a06a130481f44fd86a239942a044c186ee40ba09fc4c1027e40b409a9064827f0ddc1c0813f026a41aa27dc29d08bd02e618280b889eb040c1f442a38c3618640dd40b181620eea0dac2a3036913b625384450ffd13a6200819c89cf0dec7b2441b870e106a270c6af24d2018a26bd0cf21be109482a41c9804249a2031c4d70ffa072403144dba0e641bc1ba906889b33c3c78983811e2d10be2178d2289af1ff426b838306ea3d4226bcf4506fa445a26ac61d0eba09aa268c30f062608da266c2d90bb9006e200801a845708ac02e8171189901762668cc9195e1284188805d197632d426889ed1a921a2c8c286c902ca2d6460381190be6232453844d182da08aa02ecc85023e3b0434d866500ba32d2266c22b0992301a23fc36b2616149c1354479829a0414500434f800a11e2167c2ab059d0c2e158861285db399440f414b800a0f1205dcafb15ee02ec0c5816d076502ee24f83b3029611fc176814d20922c1c05d8aee85db062c17684cd088a2bec57b811f0d8211fc82585c51dee0a745128b0706160d3c56844cd83162bdc6cc868b230a134457d84c3099913462538d990d16134408c8ac30be610f41ff88030c1513468c28d8f099b2c242648ac2898f0c5c77b430387f62b420c5c98d0316131c4bf8303088a26244c08987130a047c2668ec08317261c0c584c712fe0c0c03f8489131e193c4c885fd12f9062e263897f0606262424f811f08020fec0c5899109a241240ab897a89a3193c4c7418b86061f240c584f912f2260c4c28365131d1336904805c898f05c418144c1a0e6443c09a903a896312ec257c50f20c112b68e5853085af263498189ec80030b5c0008276893b12740f442fb853605c46aa82c504ce0bec06086110935127606583448937032c23642fb853605c413382fb02d6126c230844d0d6a05fc251848f0b061a2a24dc29b1aaa0bdc0b8845e817b0fe405e40ab8a0a16ba029c0ab004e08244cb8052893302dc1e392b31f61125e23b84958c9e070a248d2eb03b111ee11f86c90505114623b842b0686079a1ebc5e30b9618321eac2370d92098200dc38b08f60d0c1f3801a80b303ec02c414f893e047c391414d829e26bc0a68b99061e0f545e583d70d321a346a48bc287ab0f5422283d5029a2e640a789af178611fc6a4868b0d2a46147608bcb094e12445ec861b094a363c08c8b870be610f440583ff097a11441fb9309176112460a68b99029e26bc5e18d490d1646147608bcb0bfa2e1a003c0071bad10860038420822b001c08a4005800e0012247c0071189100e0038402891b001c552448b800e2dca23cc0071a0511de0038cc288e7001c5074471800e32b2236c0071655118600389c088bf001c5c2445b800e301222bc00717ed113e0038be6889b001c615444b800e30b2224c0071921110e0038c188877001c6304439800e2d8a215c00719d910a60038cee884f001c57c4423800e334a20ec0071931105e0038c68882b001c67b440f800e33e2206c00719f5102e0038c728813001c6254405800e30f21fac00718e10fb60038ab087d7001c5d743e9800e2f021f1c00717910f860038b9687ab001c5e843d3800e2f4a1e5c00717a90f260038ac0878b001c58143c3800e2bb21e0c00715c90eee0038ace8767001c58043a3800e2bd21d0c007150d0e760038a3c86f3001c517433b800e288a198c00714990c260038a908607001c4c542f1800e2842177c00713bd0bae00389ea85c7001c4d642df800e27fa169c00715250aee0038a808543001c4b84299800e29ba147c007151d0a260038cdc8507001c66d4279800e27d2134c0071999099e0038c1084c3001c62b425f800e29da12cc00716ad093e003899c8497001c5b4423f800e2dc211dc00716bd08de0038b3c8457001c6604227800e2832110c00719d507f60038c2883d3001c5dc41e7800e328a0f2c00718e9072e0038d048387001c66241bb800e341a0d7c00716e9065e0038b04831b001c6504185800e32920b1c007174905760038b48829f001c0b68bd0829b001c0b88bd0816b02d40d882ab03b10506816813fa0760ddc81940b581b6180204ec5671be501d66538fd7187d01360038c73009a01d42228c6c80eb2fac6208ff9000e31cc24f84c918f6047c3f3842708023192026cc77000e31cc03a8c4f031631ec18b804d18da316c62083d7023e1a6c332805d18c901d60038c7307f601346368c4118b60d741f380b509822d02026c00718e6129c620816d13aa04fc632810300ea050462783431f2e40bc050809d02224a34026921101e6)) (q (ReplayFast.packedGroup 6 0x193c2228c95097a05b4049918f1a8a1a2c8c281650232212c03f4075828605b4049918f0c9e327426186990d1a351464a405d8c7a05440a1807507ee017203ac63d02860c9c03a84ed2092326c0a08ba682a30c9c03a41438286061403f85fd06be10740b181570891050e002823e80bb006c0a1816d02a201740ab8c9a80bb129c222801b0c36024c0a8805d1a9212943458695191646141de8d8f07fe0464997807e82a3006c649414d82e2006c61f4143a092006c0a6414182ae324a09fc141027e024a0a0c1411956006c6544141830a05040b88c428283327c187814f192d04fe0b68184827b11548f0410f894e05ea028c4890c4203f40538eb5096a0dac26f84dd00a103f61a88e65051d021e26c8087205a0e1c8184087870a0e0c81d405ba07e3c541c2902e80a3476400a801702a100c608f8a4a804b04fc0a04023821e014200dc00507f616b400d8004800f001c27a82e28037006c244802300b618c42d986130ac617241b082bd0062036c2b4816d09da41243ae8351022201b401287af0e5e0edc11384d7228e44ec7f683cd222900962608087004901b6095802100da0aac046408784320aac7e7405b857a006c01880db09f2122431b860b0c2a0b04162852525f60894423403180460af400d816d0ab2158c27690490eba044411187af0062182c101812b04324032018d049057a006c0b684ed0eba088c3d781110046158c98e85c905420d84018825b03aa04ac10c8e27015e0092018d34d05a2407480c9011168a3c32011c2bd0b5d006e15e84ed263a4124244801b0f2615d43f080870c6e04442b1855905c2008c9a6875d0062024c3d7805b05de0464095848304060554306868f053623d202dd04905de120c0aa868f0d0e3f3c804900f1ffe2d1409e40318046006c3c987e11cca0af427680630392008c00d87930fc2399415e90490aea04442768031027e1cbc08f805a806300b40a040238912006c31b82c505821e4c3f08e650ab2158c8248575057a13b40098023050e00c409580fc827f058481b8375206103f616e805b00c6044407e8143027e0f9c1908c0e82c30dec17e41438116181c0e6824d01e2089202dc1bf065500c600d87e1057a13b401182dd0ac6156400984890c6e0b1416087931cca41242ba8111263a1ebc10c805b044a036c018405b8ea604ac012d00b201e40242018fb28047006c3f085630ab2004c244863705820b0c3c98e65209215d408882bd09da4c74011802500c61ebc10c80310a520d8420c85a08063018c0ea84131c4e181c096805b2016401c80780312001016e7888f091e161ce478c4025a5d6413c0ea800b1c4d008e98e801b0fc241242b18559002631f420987c5039e15d408882bd09da038401187af108e144409582192006403c7bd838d1ffd008e07082bd09da1d740408489003618dc17087930fc239942b190490aea0444043931d04b6022c0958c7d034a104c02d829b0c0e1f1436788470a22008c19087ab102e1b6c27b875123be062494b816080471cbc0a18683230a07b40a186850d1a009419f802318010cae839906506ee41aa190c11f037d0bf61c0902a85df30d463f8b9f02ae320200dc2bd09da17242e786090c0616fc98e90490f4e16bc0c081a90aa215a4732841306c6006c5328a6314da297c51c8a1d14c2186c250839b02da024a00dc2ef052a29245238a450036292a177c02109c10b465148a1d046201fc70d8a50857b0fec00242a78fc20012150c5cf0f31024e03f89e10126278c1779049263a0fec12d896a85074acc726409385de024c0b889c88127024c1778263899201fa049c64f13c901fe5fc845701262fd425383fb05422f74131844500fe3f745fe845504d6208c405409388ae05b44db82a117ba0c3c0498bfb029e2fca049c28317f20a9c0498bee854f115c1418bf90f922c8498e8ab902da26dc1958bf085070a845ee828317f90a860b8845685270e2c1c8428f8b9e1f82141c26317f20fec22b426388ae0a0c5bf904904c50a0e22b864f17f613b45f9815717e9098e3278bfa847f193c0f3422786b6098c212907706f641c2110c4010ef61e0499483a683fb1cc40b741f99b32468c39241cb85d20bcc1dd418d87d607a41b88344818f077c06f80e5018e0314112418386de14720b7c005089903d607a81fc825f1df435d82f30c5e060c0fc40f582de0d3c002814d01ea0a8441d40f582de0d3c0a685fd082a127c07a80eb02d608fc15e822681eb17f40b783f50bda15fc09781cb050605bc0a68293031a0a7414780f5047e07ec1d980b3060a1e3c2cd86731c55072e1fa830f082a0d3c0a68227090a3bda0b7c293048600140b783f5107615fc6b78623064214ec2f682830b0214a42318a2b10660ecc37c823f105a0fc20b7c757069e072c0b5822702de1a643468501044105be2618d8f02de10520c6c34f029a0634150c16b01d6089c0bf868b230a11ea0c6c14d000a0a4c1fa829d107617f414185ed082a0a5408f92eb20ba0d740c6429385560a3a131d15d22de0dec8a642239cd2106c2738f4e827f04fc3fb41bf89b60e041bd906281fb047c60140eb82e202f607e85d907720a4c153816b0bce17c42f98731037e0f2c1f183ed06b20c5c08f84c301d61a7c32080bc837f03f40b5829304c606fc15082d30be6088a153c263051d) (q (ReplayFast.packedGroup 6 0x88e3d981b126e60b6c2d385ad0a0e08ca10fc17304330864230421da21e441c0a9910a843303d418c875901d6093c13c86c90d321df410c85af0b4e0f941fc858105260baa10cc2e3003611cc2a8872505bd05ee241867d25b605ea102c2c12571080e327807c83db154c24a41e789f6113a0e6c64f089506fe963806280a707640ed92eb00a506f68b78153226104f609e84a7050a39920d9c01d10990696957817c82b7056c94641a180164b1a0cdcf5f22c205348a0418f8f621bc48fc848f031e066c10d821520ad066e7e082171f8d063e829905b043a3f0a03ac07518d503160d580c50e620d2c0b887310661031617c8759059a4c3c0b881fd02d60abc02387310356063c33780c4830b363c0c2418f8aa220c422384e30c1a16fc0c982f104f2093c2c3818e83270bd431787850cd21404221418f85d609e41278421052506368df806283170bd4179818a830b103471f81ae830710a4327843a824f1004093826082f702842a983a880cb14fc032408582aa054c893405d810a01720b2c38500b9058e1c1805c82c30e0402e4083810601720aec37d00b905561bd805c82a70ddc02e415186ea01720a7c38700b9021e251808682770c0c1dd4073863e01ca093c4a306c9025e04b8d08823b4b0c1764115805a11fa008c0e70021043e272838880030b2400040d1a0920012043c315043d01d63d48cfc80b7308c016c02d088a12ac03a802d26ca0fec1fb83e5099212ac2f5805b04560dc4596405b805a0fec2648c12805b4d940164051824a03440de83de805b12ac0168d6f02dd00b60288087005a12ac2f580f50bfa08b40f582670d921a64346877d00b60fac0c6809587ce017202dc17f0886118439280b300b5021e25586b5010e35bc2274087805a17f422f829d018501462fe846c805b12ac35a8247005a014414d82b1054a021c3ca935d032608b42c582c1059a060404a80c3013d025698783390335022608a833a810f00b407a405b8aa20312029d2b300c501460c9802d0bd6183407a8795087d00b62f58445100a111425580990bd61ad4222936508ea08b4166825d2092014c30586130ba601441209181005a05b40a989d280a708b416682c10596111423a825d2092014c13f82770ba60ac412091810a0643fa029c4450bd6184c028c26d0c1500b62f584750c16174c1379049054a0ac414d84ab005a12f408784870232498476280a701022a0c6178103027500b61fb80e700ba0d4402d81031505009e95183d4803b021c0738005010e12d409483070c6e04a40028087060e0fdc08e8027003a05b431091b70aa215840178051005a412408840518eb60e5400a91ee805b02240a784b0804f001404384bb003a04a418391b70ac215c41d58612803b04a4183863704a6001404384b502520014043830707ee13f4013811d00ba1884266802d08de46dc2b0809501be0e54102800d002a007433d8eb523b20e4c1558126805b021c0728ede804f04a418391b708ca021c002845d0252047407280df10360fdc2da87bb0ac211a402e816d0c42412407e811100a23ad402d828b06d2014c013818f0059047600284bb010d005e0078017011903e60a889d681131704257408782520014183825326420ed48db815d000a0c1c094808707fa04f4990904902da044427680a701c2481408e82050556022c044812b01f1029e053805c823b001498e816d209204440438171056a047428880e101b6170c0aa816114f23eea0b0ca791f723ddc4068fbc82ab0014824816d0059021e002904902da0ed40948307236e13b49908253263a05540b6808702bb3b1405483551a820034005932701d1021e088815d00ba42fc016808682bb04440124155800a04a40aa4025804a01720aac4ed2092044402e84fd004a42fc24841518206319a012c4790049053e09a81371e2905361bf805c828303ac0a0414386ba01720a0c57f0996219c3b6413f88d604fc7c281f11f4104fe0f781f32149044e20381b2817b088c02e40ab882616ba052c0ab258d024e002805680c7018c02e407f9d6a017203dc34300bb0174052840500f6098c621407b80fe029402e840500f60534620407b814a017418b84a5080a01ec0498c3f07f602f461d85f3088a043c08c8723187102f603d809300ba02940a78c38814b05c403f8113014a058c03d8093000a079c0bf868b230a02f42fe815d1c7e1072089c0a502c601ec049800503ce05fc3459185090a061403f83190552386418b82c31dee363c6c5841c814b12fc03f407b82d601740b6840480bb050402e4075827a058202ec07500f601740a1813f169e32a420f8445061a006c0b68cab012606845d48a6d1fba0c2a03ac15502a201ec02e8143014a050409f8b4f1956129c222823105d213140b68c9715be01d40498d490b5e1a542a884e30f0e044a0b0c5eb104a10f20aac05d0286006c1318ca882a3050c1fd80a580ba0504654407b8286098c03d805d195101ee02e807b003632aa03dc05d195201ec0a1805d0f6e04fa03dc05d191201ec0a880930cfa1a4438585530142347c34a805d090a325c64784a307164dc4052415182da050a03dc05d02822b7c0a1805d027e129c2228ca907f6060c09e84df0bca384c03d843c8283098c0a1407588fa120463f405d80ba006c252814300ea129c02e83fb0622) (ReplayFast.packedGroup 6 0x322043c16f000a0a240dd804d010e122c2c386f901ea0f140f58477012a031a043c079043e001418482ab036203d4003883f0155015e00385ae80a3314c631801b18ca015c56686c90b0e294c34c877d18c6001c21d82f300a22f8c0b682ab139e121419b405798c6161c0f580518466311a023c5870465001e1fd800700ae05ca003c3fb010e001c02b81cb0c3200141fc80890c9e014418680470162070c03e81dd046207ec2a984810d920afc14d80b30d3208f4180812e80a30fec02480870112193c1fd805700a206ba044c3f900ae021c1fd83e5011208dc023805180a20732044c261094610241c5821101961b24093869d005a199c113841680af0fec02b83f9013e02b40ee8211010e0fec1f28313011212fc05a825702fe1bb4238408984ce022422d40ad813e021c1fd83f907ca030c11d80ad04b1030e04f808707f60fe41f2805102d6116c1338089043102b61c5817b00ad027e02383fb07f2001c1f283c10786065c1c58265091a01441e44089871605ea043c3fb000a0fe41f2847702de01442458087081612fc0b583d30432120c3b4840f0bfa031a043c00707f600141e2816f00a2122c14480cb07f211dc1c583e50186021c0dd85fd081e02240a180df1fbd015e0b5821e80a303ac1fd8005008e001c05883fb07f200140038047054603ac05683e5013e01442d3819f1cfe088c184405187f600141f283f9008e03ac00382a3015a027c215828908ee1a0420785f300a211442c68357018a0aac02b40c587f60fe40028007008e0a8c07580ad0c1a10dc1f780b301ce0ada04fc1ed092a027c32780dc813f060c101848105464c7c386870b0d2a1e0c6a48725043e027c327810b0d021032056c3e502760984204840b045a10ec240855307160e94382870b074e1e0c20b87250cb217cc19283e0808f0fec0244007800e011c1fd80050092015a003c0c5015a011c1fd80e501be05ac00391af0b46490a003c1fd0e624c6c0e0822f000d031e0dd847705120ccc24540b587d607a424e838b0626128c0b383910d3a161c33383cb07ba17f40a183e2815b0fe41fd80470532097c1c580c706f20f9405683f907f6011c14c825f0716031c1bc83e501be128c1c880cb0d92160434e85a7031e199c2b3855d0bea0f740a183a0815b0994169409d83be1fcc112404787f6012407280ad0b4605a4182820b03c61f34023809d01ce0fec70381a903b20aac0ab40ad81ce0fec0248047020a0fec00283f9016a0474056815682d3011c55340ad855602b415b40b5808e0fec1fc83e505361cec00281e7016602d4093404785660fec17c8047018a36c40b5873103fa0c6c003c21f000e34a4345918504ce112c24d880e820b49e407381d901ce49e41fd829b05660aac2d381910aba05a4016833d0fa204140c7864302e608dc12584530dfa03ec3c7416987f6055e0e6816e824f08dc0f2826106661022082c2810bf2169206ec42900f6070a056c22d015a01ec24b40ad815a10aa061c3c50462122a059c0b30c9e0a741e940b3853a0f2a056c64f0851027e1e5864f07c102261b5875d01590126024801f07f202247478fa7005a0d7c223848f025641648309067065208b2044c01f07f201241608619005a0abc158809f07420b4415d401f8b5e01241af808900920f5c0598763003d02ce2fd85ad0f4e38243ed401f805a04ac00f4089809200b440482b1054a0abc00fc5fb003e00b4247809f0112111c82c4049803e0b0402c816b005a01249a0857f0b0202cc06183a307d209a406e84388187030c14e8157020a109c0fd842281870fb40f48345057a1bca059c43b082e0f841308237023e11f42e28e0b040205a2024c05902d6079c00f80490186113a024c01f058218a401687d3065a012422380b30c2904161258157087102ce3e9832d075a17ec732860726160b3202cc02d016605cc003811105660162059c173005a1c4c19840598e26123c09582fb2009007e2aa801f005a016405981e70662111c1a540b3805a0b0430c855503d60164059801f09a2123c0828180816702cc11b4105820a105c0938408820b22d410f861903fe19e408281b7069a0e84168c25f0d020a620dbc61904ce0f8c34083ea8303007c22140b3849610e412c86810475016600f802d091e0b0418e816b0eb20bec10f80070f21007e00f82c10c3200b46b7835f0e6207ac1308453092605cc21d841707c210241c5878f08fa171402c401f864e05cc41f835f1ade114c3c787dd1c0a034c016924f036e46fc2bf858b03d602cc08e8447059a0dbc074818100820234155801e859b039c03f42c1805a0014160842b081e05bc002835f02ae0f4a160c00502de1c4c20542bd868a08c41f642b79e6a44140a69108839b073422742b5890e4bd2150c2a1056a453c0a8915e856b05840a9913e854344cc88c81552245025e7ae8f611ebe18ac04b41a58a420692149c5210b620692135c26b02122762147cf1702aa3c42145c28f0516058c0b08f3c851f441c79c8165221d0a2e79a814f221109fe839816320d109e6254826b0c92180c758426f82c205947b0426da2be058c7b6426382c205947ae425da2d645240a68f6684b73d9c129d12d02ca45aa127c22b19c2154c577424d95a20adc115423f9eb20cd47b34233812a0a4a116c43b00f61022113c14307b9)))) (q (q (ReplayFast.packedGroup 6 0x1bdc1ab916d02c244ba043c0e100a901860238007223e001c0d380c1020e167c3a7846722ad015600380a6808f001c0238819008e01540b0927921b5015602392792195011e0038100803b046c0bb865f0d6e06b200bc04d12d21404529400d802e356a003c0e50162001c0238055003a01841a085570412007c04f80e7009202b41a88353102a134c8d2800d0016475c311854b0136097423782d70ed60ffc0ce407f84120bfc05d4061803e0b34023800700c203242ce4061800e011c0588049077e49e483d835b003a01542c0807301ca0f941028091233e096c11582d7049e0e2c25183db0e221a346a4876a803b011c0588007010e4a9c8e58323018a00742bd864b025216cc162801f059a41ec7f1401d8162001c0238087254e472c191801d04821414030801f0599018693c809c80ab01fc039800718b202c4115838b008e16041f28391167e007c0308089018e141428482a700a9022603f80470162001c8d2835080ff039c00f807f00c301cc0038c59016208ac1c580470b020f941c88b3f0092274c06f84a301ca0d6c93c852701920f6c10291cb0e22467c346867d027501560588007023a05244cb824d04b9011e03080b1000e08ac072801f01ce012406f80cd0aae01fc044927923ae08a402a804700f6043c89790cb1f2e028c4cf4047803e0334058855701ce01fc06f92790452001c5b280c9008d033600380df01ce007c066807f24f208a40b440cd81be039c00f806101ca02c40b5816d0422043407f808302de3fdc8a3916d1f5642dc1ec808f03de03341f9823482df05340b790a081ff3c0479480ff1ec905b60588061003e039c06f816b02da04340b88173029a3fdc10d916c82e73c1c10d8f6882e3452c10d8fec82db001c0588073003e039c06f80e500c2027c0b58169068201245b08b3f133e0b9c51881db053605b45b5814303a242848a3816f81fe3e720b6c1c707fe06745b2416983aa05a20b5d1d700160d4a030c01f0162134c030927901ce0d4403f406190c60182023c0b1000e08ac0238cce80c3037c11480070162021c269822b01ca0d445b2807b1fce44b4865912f1f2e43a40f9806082d339245184167967e2de45b08b6b0d5a2d92023c04719e5028e05080a282bf0aac096415799fa1bf4026414ba062053c7874141816602ea042c085028205840a891508283446c0aa9134827b439c875815521c90426084903a82630554834412f9e3e3c6c0b08f22824f3dc41378f48824b43b40a990e6810b458c0429142824345148b281532251045686681532191043e03d90cb042e44ba086d0fd1e660534877410b9ed645bc0a6914c8113022487e4109a066054c8164107a2ae43d47f8908b21a504167cb81611f5500d61a8814906a6134c01a80bc8203040488f911502aa44aa080c1012276054c8ab410182a205848a34005856a001207ec2790009026604c800481eb09ac00240f1827a0012075d1b90009037607e80048197135400240c9822a0012063c1070009031608480048187424400240bf8992001205ac4a7000902ce222800481630fdc00240ad89720012055c4b70009027e25a80048127121c0024089a1d205947994087836604c203cc4b3000901ce0b8800480b301640398f6302c23dca039c16502c6459202cd1371e96053c894405782aa05347b1404982da0012016d069226e109488b4027a0ca41ac0a99072803f12ec0024015800a12ec0c6400581ea001c00f804900ae009c0028141005a05ac18e816f091e087c3ac839d03fe0d1c189846c800b001c2d680270662016402b802706320aa425f816b043e00547df8119004e0014039810105a60c5c1ac8efb061101ce013839c802b0c6470c82a900e617c40b58731000e1d9c7da8d1b002a002c0748271017d01ce161825510ce0a4202cc057004e016418c8e19055217cc1618255052204943b3405780ae0166013833080af03ac9a080498126009e0138327009201e2013c007004e015c00f815680af0164158802702de015c2a8800702d60ab417b81ab0eb2087c70487a7059601cc306827b075603ec694868d0d32123c0c2407382de12142df819280b3009c02c816b043e05bc02b855108be07e42214059889e009e039802700b205cc1558057000e03ac39884130b5a1e9c0dc82750c1a17b42d04059804e01cc00384df021e01644234027810e090c1558089013e2004013409f80e60bdc0b94089800e065401382730f4e004a013c24300e6087c02b8551005e001470c804d0112027c0138d28813f040c21d4089863e35f416740738556015c2a8802f00e6090c1808089063e043c0d88d7d0e860b3a044c00500e60aac1a6835f0602015c00385ad108e13fc0dc815f0cea342c0e9407382d6015c2a883e1000a013403984170d8610ea039c0050556015c003802d0be601cc2d6860d1c0e07da039c5f3055601cc0d8820f04921e94078407d899e1f3c6d540798112055c03e8079035e03d400382d303620aac08785af03a616b4283828680f301e417486c901ea1a643be82d3013e065c003815700f216bc1b781eb0aa215740e1810d0025027e364869d0d7e03d400380cb061e08c40f092548113193c03c4087854a179c2e58247057101e60438079043e001414481bb009a03d40b78007054a0c24090814b0f4e0b94245810b086e) (ReplayFast.packedGroup 6 0x4d404c8041007a034408c807300ee4b5a000c01f0002012400a4001811a02cc00092eb002e01f4051406f823e308a00ac08d00de000400b80b3052e14ac00a828b251a04dc09a80d68147014c0664075823e01d2046c6af000101f600080b3217d01be0598001002e42fc00f80ae8003007c000801700fa009e037802680fb005c00f80490142018c0008073016604d404c803d00824a34068808d00c6028409a8099008201de00380490652013408f8be513a2317c03e80cf0a0101be06380c520c5016e06885750221000600b801f00c602cc09580ab00f2007c00b81c9212a19cc024814701ee016c068800115c606d4237809901460a842d782d702061daa02dc01700e6012400f80a10132001c1948122802f027c00f801702921ae405e4047816e3c72022c0ad20de053c8354017802e007c04f80b3014a01140278021014d005e04f92b3068201cc00b92210a0a01240238fb101c200be05f814100b601bc09f401781b2027c00f92b30166005c13e80a7004249ca00bc04901a2005c04f80ab00f200bc9598341009e498c91c80f3258e4c8c30682450506288416483b108de035407e8076802f027c00f92b3068201cc05980d90092037c9639273264609f407d8053002e02fc023401792ce005c52584e91491037e02780a70106083409640d9807a027c00f80bd817a029a017d2b305aa0b1c3b282770eca0b6416381452566007c0178551040e16bc23c81411b7607c46e040d78f42034e78781611e2d033605782950061031e0b0815120dd02f605980bc818b04c4013401794a6001402480b301a2013400b8a5508fa1a3c20081988183024c29384ac814f029c02e40bda566007c04181d7004204ac14692730c19029e05387a1026604e40ae905c8177109405bcf2302aa3c7a053c05d014e1e8409a8f2302aa3c7204acf510a6a1d448ef921302f2029c3048f5480bb025402e903702ba40ea05ac2a504f9017604a805d029e40ca02bc05722ca3dcc0ae915281230ebc732408381621abc05a809100964b1c09580a9086a020a048d261025610d404840b581624bcc05980bf0d5e008405281bf2646011a058c0b10166072204cc099021102c63578062815f04bc13f8165029e4192056c15d029a41ca053cf391e6e055479e40a181420872030c75d0b59001e0038061027a05440b090f08147151c2be4037884a3d3200ec00720e63fcc7d29121227a4354291808f042a00dc00e40a1814205440b0910c80a7001c02940a1a2120554882409b82a243c201ec049022100ae003802b007a3d4c7ae81551ed900f601e814f02ba453a01ed15f029a44fa015c02b0682096c00f802b04c609b2015c0a301363b9c05080a724f2438401e80050d5e187483c80e302fa1ac48ef809d016a10b409983b1256641147d790bb243e00ac27784d30312475c12887dc814f026c89940a3813644cc1a9800b23ae134c1a8409b813602867a38005013f02cc04e409b8136001404e814f083e10c421980e3003e41d40999279207a435c93181a50b62459a04ed1d906d6134c0d0409b829e094c00f9122813302640aa81612055026681b8151206102561478f128123022400f80e9258e4c8c26982810105022600f804524424c8c2698441010501fe03f8089012204840b0815522390246044801f037a4532044c005011201149919221003e020a044c07f0216007c02bc0571eae053c8a2407fa2de454c03f8f7302ba007c8b2407f80fe454c8b790ad226e054400f812080ff01fc8a94087a58e020e2d780f5008d01fe8b7807f22ca054489b927522ea038c05580db0c6616bc7fd862b07a2338203fc01f22dd0186003812521ed01760a681551e25011e003806101c2018c286806101ae03848d2800700c61424153807f00ba05740aa8f6f1eda3dc41e7804680bb001c001819b0a3601747ad8f5d1e623c1436d91e706910176003805d029a3fcc87b808322bd01fe003807f1e9a000c0cd90ed227e3fac02e808384360dca03fc00700c6001496180b7028201fc0a7914f21e207c4851407f9e5e3d4c0f88f2480c3001c03083c7068214242868499054e01de0248073000a02cc0a0813f00e301d4037c14313ee333c2748c5880c3001402480b300c208240028007045605040fa8035012a27da030c073234a001c2ab850b00c60a8404282a701b64834115822902ce181404a80478c56338201ac007027e07d4050815102aa057478181491f3100160038047000a01842ab878901c216bc01a4061800a001c023804501c202649918a3280ab01bc37f403580fe001405a804701320522002c047000e0014074804b006a4b1c26980bd06d602d404c4005800e02f403b91d900aa3ccc003907b1ed201dc06b8f01008e01840388397010600147b380d303e63d9410884eb06da08d2041c04701ae015479992b3264602bc10880fe80e334fc69e822b01e208fa030d07b00aa035c0238007006a02d479980071ed234fc69e80470b52044c2978f2d2566085c07f405580c2053c06b805520f6011c959927921fa45b47d590db216e07bc40940618106035c02a907b000e43d47d1915b24f2434c06c800722b23b0c06b80770136011c07885a480ab001c05e4047800e029c0238459000e029c02380db1fee05847f3404780aa001c080807100c2011c0438105011e)) (q (ReplayFast.packedGroup 5 0x25ba00ac01f001e029400082b1003e181c02b80b3009e005402e80bb00921cba00cc01f001e0064009c01300b9006600f8133002e00aa005c01f000e003c0058013809e0292007d0ad0b5d002e00f80b30016027402e400b800e007c2d7801f26460054007800b042634e2007cd3b026637d2005d323002a002c00f80010c0e02cc00780490e5e47640094015803e0004059815f0105004e03f802b026600da007d3230016003c73286930a0a0244959801f0002182430380b3056202d40418079050a006421784df00fe00ac0e281331e563d847a680bb0525001e00f80010c12001c310812907fa0344153805b0aea0b1c00980dd08f24c8c005800f0a0a4884048805d00f210bc142401380021824003857500b6034400f80b30026005485f8024802b005423c80d2802b02040b184790295004e0038017000218242ba805b01a204a400f8607016611e404c900b25d6008c0374007800e02cc85f80130166001c00a932300e6005c00f80af019601d200bc01f000202cc8548082802b02cc00591d8800f004c00a801f00c64c8c0278693012202a40598079002e007c0008063009e017495986090c0e02cc010802b005e0abc003402f88f201d473080c2805701140234017801e02e40ac872a802b004c85680730002007c059806d004e01d405f806e802700043038015011200040098015003e18240598085054218ac0368cfd023e009a00ac013003e018c00a92b30682007c000860700e6012424c80170096021a00bc141016604fc0178070802b007c03192b300564b0c024811d02820b5c01a822a802702cc85f80b300260274015801f0002182400b814f024e18ac00f80b30d5e005405740178056007c000860901661abc05780150c5644d40b18126802b047c67e40138056007c0008609053602cc04f8013002e0104890801522c501060b291270c5601cc024815719e2040c5094017824e3d0400ac62b045601ec67840138002181c00f8059005602cc9758609078e032406086af23b202bc0ad80131eb6049c79580971ebe13c40324013826640ec0b2902c8003007c0004007823e1cba000c0b3002e000402980b1015e018c975828b026a04dc06b8049251a1f540514001802e02cc85f80a1008202cc0398017000242fc0508015004e01dc04180070116038402480eb078e4844095838f013202fc08b812301f20a7c06881b515c61b540268577002648bc0c585bf0472014405f807301f2186c00080930166040c23e89d104420cda03bd0bf0106022c0248c53139a4844081809880830ca40034015816642fc00b80a1026a026400a80492519005600b80b30142) (q (ReplayFast.packedGroup 4 0x3c000813d013643da000c00b003e00040318013004e003404c800f0c12021405980030022054401d841101da036c0708fef1f3e017c047839f030e1bbc004811f1235004600180010016007c031800d0132004c01380ed001e181c88b9137005a147c03380db01c23fa47cc83d1011e00cc1b386fb0cba05d40084013800202cc0364011800e000400f800b00c616bc0598011002e073c0d18027054a00c2001c0010016007c031800d0132003c00385af0c1202143039121024244f42d8801321aa01a420880390006073c98886b3016201ac00e400d800200f415880490019004e02a80ef241a00a440b8002801f007c000800b00c6003c0aa81530a2e182404284f30a6a1d443a791df0b3e005408a80ef241a004c81640158002007c303812100c602cc00c400f80021824005801f010a13cc03186070166003c0b081210a2a14d43a8874f23be167c00a90cd003305f40368026802b03bc9069033002705e4001400f80c6447409e851509e614d43a8874f23be167c007805501b6431c30f8fe4801f00fc0218f9324a6425a005c01f0002181c003800f013e015c00592b30c12006400a81550a2a3d5479284f3012a004a00ac007013e007c0008019001e181c02b801b0c120a6c0598f711ea2005404180bb151629fc024862d067e) (ReplayFast.packedGroup 0 0x2801f0166001c030800b003e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33713 : (runProg 6 (evenMask 217) (s33713,get4 s33713 0) p33713).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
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
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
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
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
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
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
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
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6171 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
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
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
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
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h15 h20 h27 h44 h56 h64 h72 h79 h80 h88 h100 h103 h106 h116 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u76 := (R u12 Z565 12)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have good : Claims4 f s33713 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4316,Z7175,(R u1 Z3 1)⟩,⟨Z1139,(R (R Z5174 u56 56) u106 106),Z1139,Z1139⟩,⟨(R u45 Z2084 45),(R (R Z5673 u27 27) u106 106),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z3051,Z6280,Z3051,Z3051⟩⟩,⟨⟨Z141,(R Z4491 u27 27),Z7493,Z141⟩,⟨Z1359,(R (R Z5398 u20 20) u106 106),Z1359,Z1359⟩,⟨(R u45 Z2337 45),(R Z5755 u100 100),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3388,Z6516,Z3388,Z3388⟩⟩,⟨⟨(R u12 Z471 12),(R (R Z4623 u103 103) u106 106),(R (R Z7669 u44 44) u88 88),(R u12 Z471 12)⟩,⟨(R u93 Z1532 93),(R Z5499 u56 56),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2532 49),Z5862,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3651,(R Z6724 u44 44),Z3651,Z3651⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5092 u100 100),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1830,(R Z5589 u27 27),Z1830,Z1830⟩,⟨Z2787,Z6090,Z2787,Z2787⟩,⟨Z3876,(R Z6925 u44 44),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4364,Z7239,(R u65 Z30 65)⟩,⟨Z1174,(R (R Z5319 u20 20) u103 103),Z1174,Z1174⟩,⟨Z2203,(R Z5693 u27 27),Z2203,Z2203⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6404 u88 88),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z267,(R Z4521 u103 103),(R Z7532 u44 44),Z267⟩,⟨Z1440,Z5422,Z1440,Z1440⟩,⟨(R u45 Z2396 45),(R (R Z5779 u56 56) u100 100),(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3467,Z6558,Z3467,Z3467⟩⟩,⟨⟨(R u15 Z525 15),(R Z4655 u106 106),(R Z7742 u116 116),(R u15 Z525 15)⟩,⟨(R u93 Z1592 93),(R (R Z5522 u27 27) u100 100),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2590 49),Z5968,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3710,(R Z6772 u44 44),Z3710,Z3710⟩⟩,⟨⟨Z932,Z5113,Z932,Z932⟩,⟨Z1940,(R (R Z5609 u100 100) u103 103),Z1940,Z1940⟩,⟨(R Z2839 u103 103),Z6138,(R Z2839 u103 103),(R Z2839 u103 103)⟩,⟨Z4148,Z7004,Z4148,Z4148⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4416,(R Z7273 u44 44),(R u65 Z63 65)⟩,⟨(R Z1278 u27 27),(R Z5351 u20 20),(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨Z2240,(R Z5715 u100 100),Z2240,Z2240⟩,⟨Z3237,Z6440,Z3237,Z3237⟩⟩,⟨⟨Z300,Z4551,Z7559,Z300⟩,⟨(R u93 Z1484 93),(R Z5449 u27 27),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2491 49),(R Z5807 u56 56),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3542,(R Z6602 u44 44),Z3542,Z3542⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u44 44),Z4687,Z7772,(R (R (R u12 Z590 12) u16 16) u44 44)⟩,⟨Z1712,Z5540,Z1712,Z1712⟩,⟨(R u49 Z2687 49),(R Z6006 u116 116),(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3760,Z6840,Z3760,Z3760⟩⟩,⟨⟨Z984,(R Z5133 u27 27),Z984,Z984⟩,⟨Z1969,(R Z5633 u106 106),Z1969,Z1969⟩,⟨Z2953,(R Z6186 u88 88),Z2953,Z2953⟩,⟨(R Z4175 u56 56),Z7055,(R Z4175 u56 56),(R Z4175 u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4455 u56 56),(R Z7346 u44 44),(R u1 Z100 1)⟩,⟨Z1330,(R (R (R Z5374 u20 20) u100 100) u103 103),Z1330,Z1330⟩,⟨(R u109 Z2320 109),(R Z5733 u106 106),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3327,(R Z6478 u88 88),Z3327,Z3327⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R Z4587 u100 100),(R Z7618 u116 116),(R u80 (R u72 Z390 72) 80)⟩,⟨Z1500,(R Z5473 u103 103),Z1500,Z1500⟩,⟨(R u113 Z2513 113),(R (R Z5833 u56 56) u103 103),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3596,(R Z6640 u44 44),Z3596,Z3596⟩⟩,⟨⟨(R u15 Z741 15),Z4732,(R Z7804 u116 116),(R u15 Z741 15)⟩,⟨Z1787,(R (R Z5562 u56 56) u103 103),Z1787,Z1787⟩,⟨Z2769,Z6050,Z2769,Z2769⟩,⟨Z3816,Z6860,Z3816,Z3816⟩⟩,⟨⟨(R u93 Z1076 93),(R (R Z5153 u56 56) u100 100),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2002,(R (R Z5655 u27 27) u103 103),Z2002,Z2002⟩,⟨(R (R Z3023 u27 27) u60 60),Z6242,(R (R Z3023 u27 27) u60 60),(R (R Z3023 u27 27) u60 60)⟩,⟨(R (R Z4273 u20 20) u100 100),(R Z7110 u88 88),(R (R Z4273 u20 20) u100 100),(R (R Z4273 u20 20) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4330 u100 100),Z7179,(R u1 Z18 1)⟩,⟨(R Z1144 u88 88),Z5181,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u109 Z2122 109),(R Z5678 u27 27),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z3094 124),Z6358,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u72 Z173 72),(R (R Z4498 u27 27) u56 56),(R Z7503 u88 88),(R u72 Z173 72)⟩,⟨Z1400,(R (R Z5404 u20 20) u56 56),Z1400,Z1400⟩,⟨(R u109 Z2358 109),(R Z5760 u100 100),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3437,Z6536,Z3437,Z3437⟩⟩,⟨⟨Z491,(R Z4628 u103 103),(R Z7691 u116 116),Z491⟩,⟨(R u93 Z1536 93),(R Z5505 u56 56),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2556 113),(R Z5871 u56 56),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3674,Z6748,Z3674,Z3674⟩⟩,⟨⟨(R Z907 u20 20),Z5096,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1871,(R Z5596 u27 27),Z1871,Z1871⟩,⟨(R Z2810 u56 56),Z6102,(R Z2810 u56 56),(R Z2810 u56 56)⟩,⟨Z3881,(R Z6952 u44 44),Z3881,Z3881⟩⟩⟩,⟨⟨⟨Z35,Z4379,Z7245,Z35⟩,⟨(R Z1197 u88 88),(R (R Z5330 u20 20) u100 100),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R Z2212 u44 44),(R (R Z5698 u27 27) u56 56),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3158,Z6416,Z3158,Z3158⟩⟩,⟨⟨(R Z271 u8 8),(R Z4527 u106 106),Z7537,(R Z271 u8 8)⟩,⟨(R u124 Z1446 124),Z5429,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 Z2411 109),(R (R Z5785 u56 56) u100 100),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3493,Z6570,Z3493,Z3493⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),(R (R Z4660 u56 56) u106 106),Z7746,(R (R Z560 u76 76) u79 79)⟩,⟨(R u64 Z1624 64),(R Z5526 u27 27),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u113 Z2614 113),(R Z5982 u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3718,(R Z6799 u44 44),Z3718,Z3718⟩⟩,⟨⟨(R (R Z957 u20 20) u27 27),(R Z5117 u100 100),(R (R Z957 u20 20) u27 27),(R (R Z957 u20 20) u27 27)⟩,⟨Z1948,(R Z5616 u100 100),Z1948,Z1948⟩,⟨(R (R Z2889 u88 88) u116 116),(R Z6148 u116 116),(R (R Z2889 u88 88) u116 116),(R (R Z2889 u88 88) u116 116)⟩,⟨Z4155,Z7013,Z4155,Z4155⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4426,Z7307,(R u65 Z67 65)⟩,⟨(R u93 Z1292 93),(R (R (R Z5356 u20 20) u27 27) u106 106),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u45 Z2298 45),Z5719,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R Z3261 u128 128),(R Z6454 u88 88),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4556 u100 100),Z7589,(R u15 Z318 15)⟩,⟨(R u93 Z1488 93),Z5455,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2498 49),(R Z5813 u56 56),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3547,Z6610,Z3547,Z3547⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4692,(R Z7777 u44 44),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1734,(R Z5546 u100 100),Z1734,Z1734⟩,⟨(R u113 Z2714 113),Z6014,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3765,Z6845,Z3765,Z3765⟩⟩,⟨⟨Z1017,(R Z5138 u100 100),Z1017,Z1017⟩,⟨Z1974,Z5638,Z1974,Z1974⟩,⟨(R u124 Z2973 124),Z6200,(R u124 Z2973 124),(R u124 Z2973 124)⟩,⟨Z4184,Z7082,Z4184,Z4184⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4467,(R Z7356 u116 116),(R u1 Z104 1)⟩,⟨Z1343,(R (R (R Z5378 u20 20) u56 56) u100 100),Z1343,Z1343⟩,⟨(R u109 Z2324 109),Z5738,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3337,(R Z6486 u88 88),Z3337,Z3337⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),(R Z4595 u106 106),(R (R Z7645 u44 44) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨(R u29 Z1504 29),Z5479,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2517 113),(R Z5842 u106 106),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3618,(R Z6658 u116 116),Z3618,Z3618⟩⟩,⟨⟨(R u15 (R Z750 u13 13) 15),(R Z5077 u20 20),Z7810,(R u15 (R Z750 u13 13) 15)⟩,⟨Z1811,Z5572,Z1811,Z1811⟩,⟨Z2774,Z6060,Z2774,Z2774⟩,⟨Z3830,(R Z6865 u44 44),Z3830,Z3830⟩⟩,⟨⟨Z1091,Z5159,Z1091,Z1091⟩,⟨Z2032,(R (R Z5659 u27 27) u56 56),Z2032,Z2032⟩,⟨(R u124 Z3030 124),Z6252,(R u124 Z3030 124),(R u124 Z3030 124)⟩,⟨(R (R Z4286 u20 20) u106 106),(R Z7131 u116 116),(R (R Z4286 u20 20) u106 106),(R (R Z4286 u20 20) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4336,(R Z7203 u88 88),(R u65 Z22 65)⟩,⟨Z1148,Z5186,Z1148,Z1148⟩,⟨Z2156,(R (R Z5682 u27 27) u103 103),Z2156,Z2156⟩,⟨(R u124 (R Z3102 u116 116) 124),Z6371,(R u124 (R Z3102 u116 116) 124),(R u124 (R Z3102 u116 116) 124)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4507 u27 27),Z7513,(R u65 Z221 65)⟩,⟨Z1408,(R Z5410 u20 20),Z1408,Z1408⟩,⟨(R u109 Z2365 109),(R (R Z5769 u100 100) u106 106),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3455,(R Z6543 u44 44),Z3455,Z3455⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R (R Z4636 u56 56) u103 103),Z7725,(R (R Z508 u76 76) u106 106)⟩,⟨(R u29 Z1557 29),(R Z5511 u100 100),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2575,Z5935,Z2575,Z2575⟩,⟨Z3682,Z6755,Z3682,Z3682⟩⟩,⟨⟨Z922,Z5101,Z922,Z922⟩,⟨(R u109 Z1906 109),(R Z5600 u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2820,Z6118,Z2820,Z2820⟩,⟨Z4136,(R (R Z6975 u44 44) u88 88),Z4136,Z4136⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4390 u103 103),(R Z7251 u116 116),(R u1 Z39 1)⟩,⟨Z1203,(R (R Z5336 u20 20) u56 56),Z1203,Z1203⟩,⟨Z2223,(R (R Z5704 u27 27) u56 56),Z2223,Z2223⟩,⟨Z3202,(R Z6424 u44 44),Z3202,Z3202⟩⟩,⟨⟨(R u72 Z286 72),Z4532,Z7542,(R u72 Z286 72)⟩,⟨(R u124 Z1454 124),Z5438,(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R (R Z2457 u16 16) u44 44),(R Z5794 u103 103),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨Z3500,(R Z6578 u116 116),Z3500,Z3500⟩⟩,⟨⟨(R Z564 u79 79),(R Z4670 u106 106),(R Z7752 u44 44),(R Z564 u79 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5531 u27 27),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2626 u116 116),Z5990,(R Z2626 u116 116),(R Z2626 u116 116)⟩,⟨Z3733,(R Z6821 u88 88),Z3733,Z3733⟩⟩,⟨⟨Z967,Z5125,Z967,Z967⟩,⟨Z1957,(R Z5621 u56 56),Z1957,Z1957⟩,⟨(R u49 Z2895 49),Z6158,(R u49 Z2895 49),(R u49 Z2895 49)⟩,⟨(R Z4162 u106 106),Z7029,(R Z4162 u106 106),(R Z4162 u106 106)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4432 u100 100),(R Z7314 u116 116),(R u65 Z71 65)⟩,⟨Z1307,(R (R Z5363 u20 20) u100 100),Z1307,Z1307⟩,⟨(R u45 (R Z2312 u13 13) 45),Z5724,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨(R u64 Z3274 64),(R Z6462 u88 88),(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨(R u72 Z332 72),(R (R Z4564 u100 100) u106 106),(R Z7599 u116 116),(R u72 Z332 72)⟩,⟨(R u93 Z1492 93),(R Z5460 u56 56),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2505 49),(R (R Z5822 u103 103) u106 106),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3564,Z6620,Z3564,Z3564⟩⟩,⟨⟨(R (R Z692 u13 13) u16 16),Z4704,(R Z7784 u116 116),(R (R Z692 u13 13) u16 16)⟩,⟨(R (R Z1759 u100 100) u106 106),(R Z5551 u103 103),(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨Z2734,Z6022,Z2734,Z2734⟩,⟨Z3794,(R Z6850 u116 116),Z3794,Z3794⟩⟩,⟨⟨(R Z1036 u88 88),Z5142,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1984,(R Z5643 u56 56),Z1984,Z1984⟩,⟨(R u124 Z2985 124),(R Z6208 u44 44),(R u124 Z2985 124),(R u124 Z2985 124)⟩,⟨Z4188,Z7087,Z4188,Z4188⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4475 u27 27) u100 100),(R Z7370 u44 44),(R u65 Z118 65)⟩,⟨Z1350,(R (R Z5386 u20 20) u56 56),Z1350,Z1350⟩,⟨Z2329,(R Z5743 u56 56),Z2329,Z2329⟩,⟨Z3353,Z6498,Z3353,Z3353⟩⟩,⟨⟨(R u65 Z440 65),Z4602,(R (R Z7654 u88 88) u116 116),(R u65 Z440 65)⟩,⟨(R u29 Z1508 29),(R Z5486 u103 103),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2523 49),(R (R Z5848 u56 56) u106 106),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3633,(R Z6666 u116 116),Z3633,Z3633⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),(R Z5083 u20 20),(R Z7825 u44 44),(R u80 (R u72 Z823 72) 80)⟩,⟨(R Z1815 u100 100),(R Z5577 u56 56),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2778,Z6068,Z2778,Z2778⟩,⟨Z3855,(R Z6871 u116 116),Z3855,Z3855⟩⟩,⟨⟨Z1108,Z5164,Z1108,Z1108⟩,⟨(R (R Z2055 u8 8) u56 56),(R (R (R Z5664 u27 27) u100 100) u103 103),(R (R Z2055 u8 8) u56 56),(R (R Z2055 u8 8) u56 56)⟩,⟨(R u124 Z3034 124),Z6260,(R u124 Z3034 124),(R u124 Z3034 124)⟩,⟨(R Z4296 u20 20),(R Z7145 u44 44),(R Z4296 u20 20),(R Z4296 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4344 u106 106),(R Z7229 u88 88),(R u65 Z26 65)⟩,⟨Z1156,(R Z5313 u20 20),Z1156,Z1156⟩,⟨(R Z2160 u44 44),(R (R Z5688 u27 27) u106 106),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6382,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z247,(R Z4514 u100 100),Z7523,Z247⟩,⟨Z1412,(R Z5417 u20 20),Z1412,Z1412⟩,⟨(R u45 Z2385 45),(R Z5774 u100 100),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3462,Z6550,Z3462,Z3462⟩⟩,⟨⟨Z512,(R Z4648 u103 103),Z7736,Z512⟩,⟨(R u93 Z1580 93),(R Z5517 u56 56),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2579 49),Z5960,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3690,Z6762,Z3690,Z3690⟩⟩,⟨⟨Z926,(R Z5107 u103 103),Z926,Z926⟩,⟨Z1925,(R Z5604 u56 56),Z1925,Z1925⟩,⟨(R Z2834 u103 103),Z6130,(R Z2834 u103 103),(R Z2834 u103 103)⟩,⟨(R Z4143 u27 27),(R Z6995 u116 116),(R Z4143 u27 27),(R Z4143 u27 27)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4403,(R Z7265 u44 44),(R u1 Z43 1)⟩,⟨(R (R (R Z1226 u8 8) u20 20) u56 56),(R (R Z5342 u20 20) u100 100),(R (R (R Z1226 u8 8) u20 20) u56 56),(R (R (R Z1226 u8 8) u20 20) u56 56)⟩,⟨Z2236,(R (R Z5710 u100 100) u106 106),Z2236,Z2236⟩,⟨(R Z3208 u128 128),Z6432,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z290,(R Z4540 u56 56),(R Z7547 u44 44),Z290⟩,⟨(R u29 Z1474 29),(R (R Z5444 u27 27) u100 100),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u80 Z2476 80),(R Z5801 u106 106),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3506,Z6586,Z3506,Z3506⟩⟩,⟨⟨(R u12 Z579 12),Z4676,Z7761,(R u12 Z579 12)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5535 u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2652 u20 20) u60 60),Z5998,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩,⟨Z3741,Z6831,Z3741,Z3741⟩⟩,⟨⟨Z971,(R Z5129 u27 27),Z971,Z971⟩,⟨Z1963,(R Z5627 u103 103),Z1963,Z1963⟩,⟨(R u113 Z2933 113),Z6172,(R u113 Z2933 113),(R u113 Z2933 113)⟩,⟨Z4167,Z7043,Z4167,Z4167⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4446,(R (R Z7336 u44 44) u88 88),(R u1 Z90 1)⟩,⟨Z1321,(R (R Z5369 u20 20) u56 56),Z1321,Z1321⟩,⟨(R u109 Z2316 109),(R (R Z5728 u56 56) u103 103),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3318,(R (R Z6470 u88 88) u116 116),Z3318,Z3318⟩⟩,⟨⟨(R u72 Z383 72),(R Z4572 u100 100),Z7608,(R u72 Z383 72)⟩,⟨(R u93 Z1496 93),(R (R Z5465 u100 100) u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2509 113),(R Z5827 u103 103),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3589,(R (R Z6632 u44 44) u116 116),Z3589,Z3589⟩⟩,⟨⟨(R Z696 u13 13),(R Z4716 u56 56),(R Z7798 u44 44),(R Z696 u13 13)⟩,⟨(R Z1763 u106 106),(R Z5555 u56 56),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2762,Z6036,Z2762,Z2762⟩,⟨Z3800,(R Z6856 u44 44),Z3800,Z3800⟩⟩,⟨⟨(R (R Z1040 u88 88) u116 116),(R Z5148 u100 100),(R (R Z1040 u88 88) u116 116),(R (R Z1040 u88 88) u116 116)⟩,⟨Z1996,(R Z5649 u56 56),Z1996,Z1996⟩,⟨Z2999,Z6216,Z2999,Z2999⟩,⟨(R (R Z4265 u20 20) u27 27),Z7092,(R (R Z4265 u20 20) u27 27),(R (R Z4265 u20 20) u27 27)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4483 u27 27) u103 103),(R Z7383 u116 116),(R u65 Z128 65)⟩,⟨Z1355,(R (R (R Z5393 u20 20) u56 56) u103 103),Z1355,Z1355⟩,⟨(R u45 Z2333 45),(R Z5749 u56 56),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3373,(R Z6508 u44 44),Z3373,Z3373⟩⟩,⟨⟨Z455,(R Z4608 u56 56),(R Z7662 u88 88),Z455⟩,⟨(R u93 Z1528 93),Z5494,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2528 49),Z5855,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3642,Z6680,Z3642,Z3642⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5088,Z7846,(R u49 (R u1 Z850 1) 49)⟩,⟨Z1822,(R Z5583 u56 56),Z1822,Z1822⟩,⟨Z2783,(R Z6078 u116 116),Z2783,Z2783⟩,⟨Z3868,Z6887,Z3868,Z3868⟩⟩,⟨⟨Z1117,(R Z5170 u103 103),Z1117,Z1117⟩,⟨(R u72 Z2072 72),(R (R (R Z5668 u27 27) u56 56) u100 100),(R u72 Z2072 72),(R u72 Z2072 72)⟩,⟨Z3042,(R Z6272 u116 116),Z3042,Z3042⟩,⟨(R Z4310 u20 20),(R Z7154 u44 44),(R Z4310 u20 20),(R Z4310 u20 20)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4320,(R Z7176 u88 88),(R u1 Z5 1)⟩,⟨Z1140,(R Z5176 u106 106),Z1140,Z1140⟩,⟨(R u45 Z2090 45),(R Z5674 u27 27),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u124 Z3081 124),Z6284,(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨(R u12 Z150 12),(R Z4494 u27 27),(R Z7494 u44 44),(R u12 Z150 12)⟩,⟨Z1394,(R (R (R Z5399 u20 20) u56 56) u106 106),Z1394,Z1394⟩,⟨(R u45 Z2338 45),(R Z5756 u100 100),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3432,Z6518,Z3432,Z3432⟩⟩,⟨⟨(R u12 Z472 12),(R (R Z4624 u103 103) u106 106),(R Z7680 u88 88),(R u12 Z472 12)⟩,⟨(R u93 Z1533 93),Z5501,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2553 113),(R Z5864 u56 56),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3661,(R Z6725 u116 116),Z3661,Z3661⟩⟩,⟨⟨Z883,Z5093,Z883,Z883⟩,⟨Z1831,(R Z5592 u27 27),Z1831,Z1831⟩,⟨Z2801,Z6092,Z2801,Z2801⟩,⟨Z3877,Z6946,Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4367,Z7240,(R u65 Z31 65)⟩,⟨Z1193,(R Z5322 u20 20),Z1193,Z1193⟩,⟨Z2206,(R (R Z5694 u27 27) u56 56),Z2206,Z2206⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6410,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R Z268 u8 8),(R Z4523 u103 103),(R Z7533 u116 116),(R Z268 u8 8)⟩,⟨Z1441,(R Z5423 u103 103),Z1441,Z1441⟩,⟨(R u45 (R u15 Z2397 15) 45),(R Z5781 u100 100),(R u45 (R u15 Z2397 15) 45),(R u45 (R u15 Z2397 15) 45)⟩,⟨Z3488,Z6560,Z3488,Z3488⟩⟩,⟨⟨Z554,(R Z4656 u106 106),Z7743,Z554⟩,⟨(R u93 Z1594 93),(R Z5523 u27 27),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2591 49),Z5974,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3712,(R Z6773 u116 116),Z3712,Z3712⟩⟩,⟨⟨Z933,Z5114,Z933,Z933⟩,⟨Z1943,(R (R Z5610 u100 100) u106 106),Z1943,Z1943⟩,⟨Z2869,Z6140,Z2869,Z2869⟩,⟨(R Z4149 u100 100),(R Z7009 u44 44),(R Z4149 u100 100),(R Z4149 u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4422 u27 27),(R Z7275 u44 44),(R u65 Z64 65)⟩,⟨(R u93 Z1281 93),(R (R Z5352 u20 20) u27 27),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2241,(R Z5716 u100 100),Z2241,Z2241⟩,⟨(R Z3258 u128 128),Z6442,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u15 Z314 15),Z4552,(R Z7570 u88 88),(R u15 Z314 15)⟩,⟨(R u93 Z1485 93),(R (R Z5450 u27 27) u56 56),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2494 49),Z5809,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3543,(R Z6604 u44 44),Z3543,Z3543⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u44 44),Z4688,Z7773,(R (R (R u12 Z591 12) u16 16) u44 44)⟩,⟨Z1723,Z5541,Z1723,Z1723⟩,⟨Z2705,(R Z6008 u116 116),Z2705,Z2705⟩,⟨Z3762,(R Z6841 u44 44),Z3762,Z3762⟩⟩,⟨⟨Z985,(R (R Z5134 u27 27) u56 56),Z985,Z985⟩,⟨Z1971,(R (R Z5634 u56 56) u106 106),Z1971,Z1971⟩,⟨Z2964,Z6194,Z2964,Z2964⟩,⟨(R Z4176 u56 56),(R Z7056 u88 88),(R Z4176 u56 56),(R Z4176 u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4462,Z7353,(R u1 Z101 1)⟩,⟨Z1332,(R (R (R Z5375 u20 20) u100 100) u106 106),Z1332,Z1332⟩,⟨(R u109 Z2321 109),(R (R Z5734 u56 56) u106 106),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3328,(R Z6480 u88 88),Z3328,Z3328⟩⟩,⟨⟨(R u72 Z392 72),(R Z4588 u100 100),Z7625,(R u72 Z392 72)⟩,⟨(R u29 Z1501 29),(R Z5474 u106 106),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2514 113),(R (R Z5834 u56 56) u103 103),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3613,(R Z6648 u44 44),Z3613,Z3613⟩⟩,⟨⟨(R (R u15 (R Z746 u13 13) 15) u16 16),(R Z5073 u20 20),(R Z7805 u116 116),(R (R u15 (R Z746 u13 13) 15) u16 16)⟩,⟨Z1788,(R Z5567 u106 106),Z1788,Z1788⟩,⟨Z2771,Z6052,Z2771,Z2771⟩,⟨Z3818,Z6861,Z3818,Z3818⟩⟩,⟨⟨(R u93 Z1077 93),(R Z5155 u100 100),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2003,(R (R Z5656 u27 27) u106 106),Z2003,Z2003⟩,⟨(R u124 Z3026 124),Z6244,(R u124 Z3026 124),(R u124 Z3026 124)⟩,⟨(R (R Z4274 u20 20) u100 100),(R (R Z7111 u44 44) u88 88),(R (R Z4274 u20 20) u100 100),(R (R Z4274 u20 20) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4332 u100 100),Z7180,(R u65 Z19 65)⟩,⟨(R Z1145 u88 88),Z5182,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u109 Z2128 109),(R Z5679 u27 27),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R (R u124 (R Z3099 u116 116) 124) u128 128),Z6362,(R (R u124 (R Z3099 u116 116) 124) u128 128),(R (R u124 (R Z3099 u116 116) 124) u128 128)⟩⟩,⟨⟨(R u72 Z179 72),(R (R Z4499 u27 27) u56 56),(R Z7504 u88 88),(R u72 Z179 72)⟩,⟨Z1401,(R Z5406 u20 20),Z1401,Z1401⟩,⟨(R u109 Z2359 109),(R (R (R Z5764 u56 56) u100 100) u103 103),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3451,Z6538,Z3451,Z3451⟩⟩,⟨⟨Z502,(R Z4631 u103 103),Z7697,Z502⟩,⟨Z1553,Z5508,Z1553,Z1553⟩,⟨(R u113 Z2557 113),Z5875,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3675,Z6751,Z3675,Z3675⟩⟩,⟨⟨Z908,Z5097,Z908,Z908⟩,⟨(R u45 Z1873 45),(R Z5597 u27 27),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2815,Z6106,Z2815,Z2815⟩,⟨Z3885,(R Z6953 u116 116),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4380,Z7248,(R u1 Z36 1)⟩,⟨(R Z1198 u88 88),(R Z5331 u20 20),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R Z2214 u44 44),(R Z5700 u27 27),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u64 Z3169 64),Z6418,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨(R u72 Z276 72),(R Z4528 u106 106),(R Z7539 u44 44),(R u72 Z276 72)⟩,⟨(R u124 Z1448 124),(R Z5431 u27 27),(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u109 Z2420 109),(R Z5788 u100 100),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3495,Z6572,Z3495,Z3495⟩⟩,⟨⟨(R (R Z561 u76 76) u79 79),(R Z4666 u106 106),(R (R Z7748 u44 44) u116 116),(R (R Z561 u76 76) u79 79)⟩,⟨(R Z1627 u16 16),(R Z5527 u27 27),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2615 113),(R Z5984 u88 88),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3719,Z6810,Z3719,Z3719⟩⟩,⟨⟨(R (R Z958 u20 20) u27 27),Z5121,(R (R Z958 u20 20) u27 27),(R (R Z958 u20 20) u27 27)⟩,⟨Z1949,(R Z5618 u106 106),Z1949,Z1949⟩,⟨(R (R Z2890 u88 88) u128 128),Z6150,(R (R Z2890 u88 88) u128 128),(R (R Z2890 u88 88) u128 128)⟩,⟨Z4156,(R (R Z7016 u44 44) u116 116),Z4156,Z4156⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4427,(R Z7308 u88 88),(R u65 Z68 65)⟩,⟨(R u93 Z1293 93),(R (R Z5357 u20 20) u27 27),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u45 Z2299 45),Z5720,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3263,(R Z6456 u88 88),Z3263,Z3263⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4558 u100 100) u103 103),(R Z7590 u44 44),(R u15 Z320 15)⟩,⟨(R u93 Z1489 93),(R Z5456 u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2499 49),Z5816,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3550,Z6614,Z3550,Z3550⟩⟩,⟨⟨Z671,(R Z4695 u56 56),(R Z7778 u44 44),Z671⟩,⟨Z1735,(R (R Z5547 u56 56) u100 100),Z1735,Z1735⟩,⟨(R u113 Z2719 113),Z6016,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3773,Z6846,Z3773,Z3773⟩⟩,⟨⟨Z1018,Z5139,Z1018,Z1018⟩,⟨Z1975,(R Z5639 u56 56),Z1975,Z1975⟩,⟨(R u124 Z2976 124),Z6202,(R u124 Z2976 124),(R u124 Z2976 124)⟩,⟨Z4185,Z7084,Z4185,Z4185⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4468,Z7362,(R u65 Z115 65)⟩,⟨Z1347,(R (R Z5380 u20 20) u100 100),Z1347,Z1347⟩,⟨(R u109 Z2325 109),(R Z5739 u56 56),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3339,(R Z6488 u88 88),Z3339,Z3339⟩⟩,⟨⟨Z406,(R Z4596 u106 106),(R (R Z7646 u88 88) u116 116),Z406⟩,⟨(R u29 Z1505 29),Z5480,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2519 113),(R (R Z5843 u56 56) u106 106),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3619,(R Z6660 u116 116),Z3619,Z3619⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),(R (R Z5078 u20 20) u100 100),(R (R Z7818 u44 44) u116 116),(R u80 (R u72 Z817 72) 80)⟩,⟨(R (R Z1812 u100 100) u103 103),(R Z5573 u56 56),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨Z2775,Z6062,Z2775,Z2775⟩,⟨Z3847,(R Z6867 u44 44),Z3847,Z3847⟩⟩,⟨⟨Z1095,Z5160,Z1095,Z1095⟩,⟨Z2035,(R Z5661 u27 27),Z2035,Z2035⟩,⟨(R u124 Z3031 124),Z6254,(R u124 Z3031 124),(R u124 Z3031 124)⟩,⟨(R Z4290 u20 20),Z7137,(R Z4290 u20 20),(R Z4290 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4338 u103 103),Z7206,(R u65 Z23 65)⟩,⟨Z1151,(R Z5188 u56 56),Z1151,Z1151⟩,⟨(R Z2157 u44 44),(R (R (R Z5683 u27 27) u56 56) u103 103),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R (R u124 (R Z3103 u116 116) 124) u128 128),(R Z6374 u44 44),(R (R u124 (R Z3103 u116 116) 124) u128 128),(R (R u124 (R Z3103 u116 116) 124) u128 128)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4508 u27 27),Z7514,(R u65 Z226 65)⟩,⟨Z1409,(R Z5411 u20 20),Z1409,Z1409⟩,⟨Z2382,(R (R (R Z5770 u56 56) u100 100) u106 106),Z2382,Z2382⟩,⟨Z3456,(R Z6544 u44 44),Z3456,Z3456⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z4643 u103 103),Z7733,(R (R Z509 u76 76) u106 106)⟩,⟨(R u29 (R u15 Z1567 15) 29),Z5512,(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u49 Z2576 49),Z5954,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3684,Z6756,Z3684,Z3684⟩⟩,⟨⟨Z923,(R Z5103 u27 27),Z923,Z923⟩,⟨(R u109 Z1917 109),(R Z5601 u106 106),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2822,Z6120,Z2822,Z2822⟩,⟨Z4138,Z6992,Z4138,Z4138⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4392 u103 103),Z7257,(R u1 Z40 1)⟩,⟨(R (R Z1222 u8 8) u20 20),(R Z5338 u20 20),(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨Z2224,(R Z5707 u27 27),Z2224,Z2224⟩,⟨(R Z3205 u128 128),(R Z6426 u116 116),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u72 Z287 72),Z4535,Z7543,(R u72 Z287 72)⟩,⟨(R u124 Z1457 124),(R Z5439 u56 56),(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u80 Z2468 80),(R Z5795 u103 103),(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3501,(R Z6580 u116 116),Z3501,Z3501⟩⟩,⟨⟨(R u12 Z567 12),(R Z4671 u106 106),(R Z7754 u116 116),(R u12 Z567 12)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5532 u100 100),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2649 u56 56) u60 60),Z5992,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩,⟨Z3735,(R (R Z6822 u44 44) u88 88),Z3735,Z3735⟩⟩,⟨⟨Z968,Z5126,Z968,Z968⟩,⟨Z1960,Z5623,Z1960,Z1960⟩,⟨(R u113 Z2921 113),Z6162,(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨(R Z4163 u106 106),Z7037,(R Z4163 u106 106),(R Z4163 u106 106)⟩⟩⟩,⟨⟨⟨Z87,Z4436,(R Z7320 u88 88),Z87⟩,⟨Z1309,(R (R Z5366 u20 20) u106 106),Z1309,Z1309⟩,⟨(R u109 Z2313 109),(R (R Z5725 u103 103) u106 106),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u64 Z3280 64),(R Z6464 u88 88),(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R Z4565 u100 100),(R Z7605 u44 44),(R (R Z352 u79 79) u103 103)⟩,⟨(R u93 Z1493 93),Z5462,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2506 113),(R Z5823 u103 103),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3569,Z6622,Z3569,Z3569⟩⟩,⟨⟨(R (R Z693 u13 13) u16 16),Z4707,(R Z7785 u116 116),(R (R Z693 u13 13) u16 16)⟩,⟨(R (R Z1760 u100 100) u106 106),(R Z5552 u106 106),(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨Z2754,Z6024,Z2754,Z2754⟩,⟨Z3795,Z6851,Z3795,Z3795⟩⟩,⟨⟨(R (R Z1037 u88 88) u116 116),(R Z5144 u56 56),(R (R Z1037 u88 88) u116 116),(R (R Z1037 u88 88) u116 116)⟩,⟨Z1987,Z5645,Z1987,Z1987⟩,⟨(R u124 Z2987 124),(R Z6210 u116 116),(R u124 Z2987 124),(R u124 Z2987 124)⟩,⟨(R Z4254 u20 20),(R Z7088 u44 44),(R Z4254 u20 20),(R Z4254 u20 20)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4476 u27 27) u100 100),(R Z7371 u116 116),(R u65 Z125 65)⟩,⟨Z1351,(R Z5388 u20 20),Z1351,Z1351⟩,⟨(R u45 Z2330 45),Z5745,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3357,Z6500,Z3357,Z3357⟩⟩,⟨⟨(R u65 Z441 65),Z4603,(R Z7655 u88 88),(R u65 Z441 65)⟩,⟨(R u29 Z1509 29),(R Z5487 u103 103),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2524 49),(R (R Z5849 u56 56) u106 106),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3635,(R Z6668 u116 116),Z3635,Z3635⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u79 79) 80),(R (R Z5084 u20 20) u56 56),(R Z7835 u116 116),(R u80 (R (R Z826 u76 76) u79 79) 80)⟩,⟨(R Z1817 u103 103),Z5579,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2780,Z6070,Z2780,Z2780⟩,⟨Z3857,(R Z6872 u116 116),Z3857,Z3857⟩⟩,⟨⟨Z1111,(R Z5166 u103 103),Z1111,Z1111⟩,⟨(R (R Z2056 u8 8) u56 56),(R (R (R Z5665 u27 27) u100 100) u106 106),(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨(R u124 Z3035 124),Z6262,(R u124 Z3035 124),(R u124 Z3035 124)⟩,⟨(R (R Z4300 u20 20) u56 56),(R Z7146 u116 116),(R (R Z4300 u20 20) u56 56),(R (R Z4300 u20 20) u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4351,(R Z7230 u88 88),(R u65 Z27 65)⟩,⟨Z1158,(R Z5314 u20 20),Z1158,Z1158⟩,⟨Z2161,(R (R (R Z5689 u27 27) u56 56) u106 106),Z2161,Z2161⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6386,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z255,(R Z4516 u100 100),(R Z7524 u44 44),Z255⟩,⟨Z1413,(R Z5419 u27 27),Z1413,Z1413⟩,⟨(R u45 (R u15 Z2386 15) 45),(R (R Z5775 u56 56) u100 100),(R u45 (R u15 Z2386 15) 45),(R u45 (R u15 Z2386 15) 45)⟩,⟨Z3463,Z6552,Z3463,Z3463⟩⟩,⟨⟨(R u15 (R u12 Z513 12) 15),(R Z4649 u106 106),Z7738,(R u15 (R u12 Z513 12) 15)⟩,⟨(R u93 Z1581 93),Z5519,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2587 49),Z5962,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3691,Z6769,Z3691,Z3691⟩⟩,⟨⟨Z927,Z5109,Z927,Z927⟩,⟨Z1931,Z5606,Z1931,Z1931⟩,⟨(R Z2836 u103 103),Z6132,(R Z2836 u103 103),(R Z2836 u103 103)⟩,⟨(R Z4144 u27 27),Z7001,(R Z4144 u27 27),(R Z4144 u27 27)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4404,(R Z7266 u116 116),(R u1 Z44 1)⟩,⟨(R (R (R Z1227 u8 8) u20 20) u56 56),(R (R Z5345 u20 20) u106 106),(R (R (R Z1227 u8 8) u20 20) u56 56),(R (R (R Z1227 u8 8) u20 20) u56 56)⟩,⟨Z2237,(R Z5711 u100 100),Z2237,Z2237⟩,⟨Z3209,Z6434,Z3209,Z3209⟩⟩,⟨⟨Z291,Z4546,(R Z7552 u116 116),Z291⟩,⟨(R u29 Z1476 29),(R Z5445 u27 27),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u80 Z2479 80),(R Z5803 u56 56),(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨Z3528,Z6588,Z3528,Z3528⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R Z4678 u56 56),(R Z7769 u44 44),(R (R u12 Z586 12) u16 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5536,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R (R Z2653 u20 20) u56 56) u60 60),Z6000,(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z2653 u20 20) u56 56) u60 60)⟩,⟨Z3756,(R Z6832 u44 44),Z3756,Z3756⟩⟩,⟨⟨Z972,(R (R Z5130 u27 27) u103 103),Z972,Z972⟩,⟨Z1966,(R (R Z5628 u56 56) u103 103),Z1966,Z1966⟩,⟨(R u113 Z2934 113),Z6178,(R u113 Z2934 113),(R u113 Z2934 113)⟩,⟨Z4170,Z7045,Z4170,Z4170⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4447,(R Z7339 u88 88),(R u1 Z91 1)⟩,⟨Z1322,(R Z5371 u20 20),Z1322,Z1322⟩,⟨(R u109 Z2317 109),(R Z5730 u103 103),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3319,(R (R Z6472 u88 88) u116 116),Z3319,Z3319⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),(R (R Z4574 u56 56) u100 100),(R (R Z7612 u44 44) u116 116),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u93 Z1497 93),(R Z5468 u100 100),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2510 113),(R (R Z5828 u56 56) u103 103),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3591,(R Z6634 u44 44),Z3591,Z3591⟩⟩,⟨⟨(R u80 Z708 80),(R Z4719 u56 56),(R Z7799 u44 44),(R u80 Z708 80)⟩,⟨Z1765,Z5557,Z1765,Z1765⟩,⟨Z2763,Z6038,Z2763,Z2763⟩,⟨Z3803,(R Z6857 u116 116),Z3803,Z3803⟩⟩,⟨⟨(R (R Z1041 u88 88) u116 116),(R (R Z5149 u100 100) u103 103),(R (R Z1041 u88 88) u116 116),(R (R Z1041 u88 88) u116 116)⟩,⟨Z1998,Z5652,Z1998,Z1998⟩,⟨Z3011,Z6218,Z3011,Z3011⟩,⟨(R (R Z4266 u20 20) u27 27),Z7099,(R (R Z4266 u20 20) u27 27),(R (R Z4266 u20 20) u27 27)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4486 u27 27) u106 106),Z7390,(R u65 Z129 65)⟩,⟨Z1356,(R (R Z5395 u20 20) u103 103),Z1356,Z1356⟩,⟨(R u45 Z2334 45),Z5752,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3375,(R Z6510 u116 116),Z3375,Z3375⟩⟩,⟨⟨Z459,Z4616,(R Z7663 u88 88),Z459⟩,⟨(R u93 Z1529 93),(R Z5495 u56 56),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2529 49),Z5856,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3644,Z6682,Z3644,Z3644⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5089,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1824,Z5586,Z1824,Z1824⟩,⟨Z2784,(R Z6080 u116 116),Z2784,Z2784⟩,⟨Z3873,Z6901,Z3873,Z3873⟩⟩,⟨⟨Z1119,(R Z5171 u103 103),Z1119,Z1119⟩,⟨(R u72 Z2076 72),(R (R Z5670 u27 27) u100 100),(R u72 Z2076 72),(R u72 Z2076 72)⟩,⟨Z3043,Z6274,Z3043,Z3043⟩,⟨(R Z4312 u20 20),(R Z7161 u116 116),(R Z4312 u20 20),(R Z4312 u20 20)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4327,Z7177,(R u1 Z6 1)⟩,⟨(R Z1142 u88 88),(R Z5177 u106 106),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u45 Z2096 45),(R Z5675 u27 27),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R u124 Z3082 124),Z6350,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R u12 Z156 12),(R Z4495 u27 27),(R Z7495 u116 116),(R u12 Z156 12)⟩,⟨Z1395,(R (R Z5401 u20 20) u106 106),Z1395,Z1395⟩,⟨(R u45 Z2339 45),(R (R Z5757 u56 56) u100 100),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3433,Z6520,Z3433,Z3433⟩⟩,⟨⟨(R u12 Z475 12),(R Z4626 u103 103),Z7688,(R u12 Z475 12)⟩,⟨(R u93 Z1534 93),Z5502,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2554 113),(R Z5865 u56 56),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3671,Z6740,Z3671,Z3671⟩⟩,⟨⟨(R Z904 u20 20),(R Z5094 u103 103),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1834,(R Z5593 u27 27),Z1834,Z1834⟩,⟨Z2802,Z6094,Z2802,Z2802⟩,⟨Z3878,Z6950,Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4368,(R Z7241 u44 44),(R u65 Z32 65)⟩,⟨(R Z1195 u88 88),(R (R Z5323 u20 20) u56 56),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2209,(R Z5696 u27 27),Z2209,Z2209⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6412,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z269 u8 8),(R Z4524 u103 103),Z7534,(R Z269 u8 8)⟩,⟨(R u124 Z1443 124),Z5426,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u45 (R u15 Z2398 15) 45),(R Z5782 u100 100),(R u45 (R u15 Z2398 15) 45),(R u45 (R u15 Z2398 15) 45)⟩,⟨Z3489,Z6562,Z3489,Z3489⟩⟩,⟨⟨Z558,(R (R Z4658 u56 56) u106 106),Z7744,Z558⟩,⟨(R Z1604 u79 79),(R (R Z5524 u27 27) u103 103),(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u113 Z2612 113),Z5978,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3715,Z6797,Z3715,Z3715⟩⟩,⟨⟨Z934,(R Z5115 u27 27),Z934,Z934⟩,⟨Z1945,(R Z5612 u100 100),Z1945,Z1945⟩,⟨(R (R Z2887 u116 116) u128 128),(R Z6142 u44 44),(R (R Z2887 u116 116) u128 128),(R (R Z2887 u116 116) u128 128)⟩,⟨(R Z4150 u100 100),(R Z7010 u116 116),(R Z4150 u100 100),(R Z4150 u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4423 u27 27),(R Z7278 u116 116),(R u65 Z65 65)⟩,⟨(R u93 Z1286 93),(R (R Z5354 u20 20) u27 27),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u124 Z2274 124),(R Z5717 u103 103),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R Z3259 u128 128),Z6444,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4553 u100 100),(R (R Z7571 u44 44) u88 88),(R u15 Z315 15)⟩,⟨(R u93 Z1486 93),(R Z5452 u27 27),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2495 49),Z5810,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3545,(R Z6606 u116 116),Z3545,Z3545⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4690,Z7774,(R u109 (R u93 Z654 93) 109)⟩,⟨Z1729,(R Z5542 u100 100),Z1729,Z1729⟩,⟨(R u113 Z2708 113),Z6010,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3763,(R Z6842 u116 116),Z3763,Z3763⟩⟩,⟨⟨Z986,(R Z5136 u27 27),Z986,Z986⟩,⟨Z1972,(R Z5636 u106 106),Z1972,Z1972⟩,⟨Z2965,Z6196,Z2965,Z2965⟩,⟨Z4182,(R Z7061 u44 44),Z4182,Z4182⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4464,Z7354,(R u1 Z102 1)⟩,⟨Z1333,(R (R Z5376 u20 20) u100 100),Z1333,Z1333⟩,⟨(R u109 Z2322 109),(R Z5736 u106 106),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3333,(R Z6482 u88 88),Z3333,Z3333⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),(R Z4592 u103 103),(R Z7643 u88 88),(R u80 (R u72 Z394 72) 80)⟩,⟨(R u29 Z1502 29),Z5476,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2515 113),(R Z5837 u103 103),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3614,(R Z6654 u116 116),Z3614,Z3614⟩⟩,⟨⟨(R (R u15 (R Z747 u13 13) 15) u16 16),(R Z5075 u20 20),(R Z7806 u116 116),(R (R u15 (R Z747 u13 13) 15) u16 16)⟩,⟨Z1789,(R (R Z5568 u56 56) u106 106),Z1789,Z1789⟩,⟨Z2772,(R Z6054 u88 88),Z2772,Z2772⟩,⟨Z3821,(R (R Z6863 u44 44) u116 116),Z3821,Z3821⟩⟩,⟨⟨(R u93 Z1082 93),(R Z5156 u100 100),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2030,(R Z5657 u27 27),Z2030,Z2030⟩,⟨(R u124 Z3028 124),(R Z6246 u88 88),(R u124 Z3028 124),(R u124 Z3028 124)⟩,⟨(R (R Z4276 u20 20) u100 100),Z7128,(R (R Z4276 u20 20) u100 100),(R (R Z4276 u20 20) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4333,(R Z7181 u44 44),(R u65 Z20 65)⟩,⟨Z1146,(R Z5183 u56 56),Z1146,Z1146⟩,⟨(R Z2133 u106 106),(R (R (R Z5680 u27 27) u103 103) u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R (R u124 (R Z3100 u116 116) 124) u128 128),Z6366,(R (R u124 (R Z3100 u116 116) 124) u128 128),(R (R u124 (R Z3100 u116 116) 124) u128 128)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R (R Z4500 u27 27) u56 56),(R (R Z7505 u44 44) u88 88),(R (R Z191 u76 76) u100 100)⟩,⟨Z1406,(R Z5407 u20 20),Z1406,Z1406⟩,⟨(R u109 Z2363 109),(R (R Z5766 u100 100) u103 103),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3452,Z6540,Z3452,Z3452⟩⟩,⟨⟨(R Z506 u76 76),(R Z4632 u103 103),(R Z7699 u116 116),(R Z506 u76 76)⟩,⟨(R u29 Z1555 29),(R Z5509 u27 27),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2558 113),Z5879,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3679,(R Z6752 u88 88),Z3679,Z3679⟩⟩,⟨⟨Z920,(R Z5098 u56 56),Z920,Z920⟩,⟨Z1894,(R Z5598 u100 100),Z1894,Z1894⟩,⟨Z2817,Z6108,Z2817,Z2817⟩,⟨Z3892,(R Z6973 u88 88),Z3892,Z3892⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4381 u100 100),Z7249,(R u1 Z37 1)⟩,⟨(R Z1199 u88 88),(R (R Z5332 u20 20) u103 103),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2217,(R Z5701 u27 27),Z2217,Z2217⟩,⟨(R u64 Z3171 64),Z6420,(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩,⟨⟨(R u72 Z277 72),Z4530,(R Z7540 u116 116),(R u72 Z277 72)⟩,⟨Z1450,Z5434,Z1450,Z1450⟩,⟨Z2435,(R Z5791 u103 103),Z2435,Z2435⟩,⟨Z3496,(R Z6574 u44 44),Z3496,Z3496⟩⟩,⟨⟨(R Z562 u76 76),(R Z4667 u106 106),(R Z7749 u44 44),(R Z562 u76 76)⟩,⟨(R u80 Z1644 80),(R (R Z5528 u27 27) u56 56),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2616 113),Z5986,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3721,(R Z6811 u44 44),Z3721,Z3721⟩⟩,⟨⟨(R Z959 u20 20),Z5122,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1951,Z5619,Z1951,Z1951⟩,⟨(R (R (R Z2891 u88 88) u116 116) u128 128),Z6154,(R (R (R Z2891 u88 88) u116 116) u128 128),(R (R (R Z2891 u88 88) u116 116) u128 128)⟩,⟨(R Z4159 u103 103),(R Z7017 u44 44),(R Z4159 u103 103),(R Z4159 u103 103)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4428,Z7311,(R u65 Z69 65)⟩,⟨(R u93 Z1299 93),(R (R Z5358 u20 20) u27 27),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u45 Z2302 45),(R Z5721 u56 56),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u64 Z3267 64),(R Z6458 u88 88),(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨(R Z323 u8 8),(R (R Z4560 u100 100) u103 103),Z7597,(R Z323 u8 8)⟩,⟨(R u93 Z1490 93),(R Z5457 u106 106),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2502 49),(R (R Z5818 u103 103) u106 106),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3551,Z6616,Z3551,Z3551⟩⟩,⟨⟨Z688,(R Z4696 u56 56),(R Z7780 u44 44),Z688⟩,⟨Z1736,(R Z5549 u100 100),Z1736,Z1736⟩,⟨(R u113 Z2720 113),Z6018,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3774,Z6848,Z3774,Z3774⟩⟩,⟨⟨Z1023,(R Z5140 u103 103),Z1023,Z1023⟩,⟨Z1976,Z5641,Z1976,Z1976⟩,⟨Z2979,Z6204,Z2979,Z2979⟩,⟨Z4186,Z7085,Z4186,Z4186⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4470 u27 27),(R Z7363 u44 44),(R u65 Z116 65)⟩,⟨Z1348,(R (R Z5381 u20 20) u100 100),Z1348,Z1348⟩,⟨(R u109 Z2326 109),Z5741,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3351,Z6494,Z3351,Z3351⟩⟩,⟨⟨(R u1 Z408 1),Z4599,(R Z7652 u88 88),(R u1 Z408 1)⟩,⟨(R u29 Z1506 29),(R Z5483 u103 103),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2521 113),(R Z5845 u106 106),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3620,(R Z6662 u116 116),Z3620,Z3620⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),(R (R Z5081 u20 20) u106 106),(R (R Z7819 u44 44) u116 116),(R u80 (R u72 Z818 72) 80)⟩,⟨(R (R Z1813 u100 100) u103 103),Z5575,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨Z2776,Z6064,Z2776,Z2776⟩,⟨Z3850,(R Z6869 u116 116),Z3850,Z3850⟩⟩,⟨⟨Z1101,(R Z5161 u56 56),Z1101,Z1101⟩,⟨Z2041,(R Z5662 u27 27),Z2041,Z2041⟩,⟨(R u124 Z3032 124),Z6256,(R u124 Z3032 124),(R u124 Z3032 124)⟩,⟨(R Z4294 u20 20),(R Z7138 u44 44),(R Z4294 u20 20),(R Z4294 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4340 u103 103),Z7207,(R u65 Z24 65)⟩,⟨Z1154,(R Z5189 u56 56),Z1154,Z1154⟩,⟨(R Z2158 u44 44),(R (R Z5685 u27 27) u103 103),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R (R u124 (R Z3104 u116 116) 124) u128 128),(R Z6378 u116 116),(R (R u124 (R Z3104 u116 116) 124) u128 128),(R (R u124 (R Z3104 u116 116) 124) u128 128)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4510 u27 27),(R Z7516 u116 116),(R u65 Z227 65)⟩,⟨Z1410,(R (R Z5413 u20 20) u56 56),Z1410,Z1410⟩,⟨(R u45 Z2383 45),(R (R Z5772 u100 100) u106 106),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3458,(R Z6546 u116 116),Z3458,Z3458⟩⟩,⟨⟨(R Z510 u106 106),(R Z4644 u103 103),(R Z7734 u44 44),(R Z510 u106 106)⟩,⟨(R u29 Z1568 29),Z5515,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2577 49),Z5956,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3688,(R Z6757 u44 44),Z3688,Z3688⟩⟩,⟨⟨Z924,Z5104,Z924,Z924⟩,⟨(R Z1920 u103 103),Z5602,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2828,(R Z6122 u88 88),Z2828,Z2828⟩,⟨Z4139,Z6993,Z4139,Z4139⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4395 u106 106),(R Z7258 u44 44),(R u1 Z41 1)⟩,⟨(R (R (R Z1224 u8 8) u20 20) u56 56),(R Z5339 u20 20),(R (R (R Z1224 u8 8) u20 20) u56 56),(R (R (R Z1224 u8 8) u20 20) u56 56)⟩,⟨Z2225,(R Z5708 u100 100),Z2225,Z2225⟩,⟨(R Z3206 u128 128),(R Z6428 u116 116),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u72 Z288 72),Z4536,Z7544,(R u72 Z288 72)⟩,⟨(R Z1460 u76 76),Z5441,(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R u80 Z2470 80),(R (R Z5798 u56 56) u106 106),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3503,Z6582,Z3503,Z3503⟩⟩,⟨⟨(R u12 Z568 12),(R Z4672 u106 106),(R Z7756 u116 116),(R u12 Z568 12)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5533,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),Z5994,(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩,⟨Z3737,Z6829,Z3737,Z3737⟩⟩,⟨⟨Z969,(R Z5127 u27 27),Z969,Z969⟩,⟨Z1961,Z5624,Z1961,Z1961⟩,⟨(R u113 Z2927 113),Z6170,(R u113 Z2927 113),(R u113 Z2927 113)⟩,⟨(R Z4164 u106 106),Z7039,(R Z4164 u106 106),(R Z4164 u106 106)⟩⟩⟩,⟨⟨⟨Z88,(R Z4442 u106 106),(R Z7325 u44 44),Z88⟩,⟨Z1310,(R Z5367 u20 20),Z1310,Z1310⟩,⟨(R u109 Z2314 109),(R Z5726 u103 103),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u64 (R (R Z3290 u56 56) u60 60) 64),(R (R Z6466 u44 44) u88 88),(R u64 (R (R Z3290 u56 56) u60 60) 64),(R u64 (R (R Z3290 u56 56) u60 60) 64)⟩⟩,⟨⟨(R u72 Z380 72),(R Z4566 u100 100),(R Z7606 u116 116),(R u72 Z380 72)⟩,⟨(R u93 Z1494 93),Z5463,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2507 113),(R (R Z5824 u56 56) u103 103),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3583,Z6624,Z3583,Z3583⟩⟩,⟨⟨(R (R Z694 u13 13) u16 16),Z4708,Z7789,(R (R Z694 u13 13) u16 16)⟩,⟨(R Z1761 u100 100),Z5553,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R Z2757 u56 56),Z6030,(R Z2757 u56 56),(R Z2757 u56 56)⟩,⟨Z3797,Z6853,Z3797,Z3797⟩⟩,⟨⟨(R (R Z1038 u88 88) u116 116),Z5146,(R (R Z1038 u88 88) u116 116),(R (R Z1038 u88 88) u116 116)⟩,⟨Z1990,Z5646,Z1990,Z1990⟩,⟨Z2990,(R Z6212 u116 116),Z2990,Z2990⟩,⟨(R Z4255 u20 20),(R Z7089 u116 116),(R Z4255 u20 20),(R Z4255 u20 20)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4480 u27 27),Z7372,(R u65 Z126 65)⟩,⟨Z1353,(R Z5389 u20 20),Z1353,Z1353⟩,⟨(R u45 Z2331 45),Z5746,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3359,Z6502,Z3359,Z3359⟩⟩,⟨⟨(R u65 Z446 65),Z4604,(R (R Z7660 u44 44) u88 88),(R u65 Z446 65)⟩,⟨(R u29 Z1510 29),(R Z5489 u106 106),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2525 49),(R Z5852 u106 106),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3639,Z6674,Z3639,Z3639⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5086 u20 20),(R Z7840 u116 116),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1819,Z5580,Z1819,Z1819⟩,⟨Z2781,Z6072,Z2781,Z2781⟩,⟨Z3861,Z6876,Z3861,Z3861⟩⟩,⟨⟨Z1114,(R Z5167 u103 103),Z1114,Z1114⟩,⟨Z2070,(R (R Z5666 u27 27) u100 100),Z2070,Z2070⟩,⟨Z3037,Z6264,Z3037,Z3037⟩,⟨(R Z4306 u20 20),Z7148,(R Z4306 u20 20),(R Z4306 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4352,(R (R Z7232 u88 88) u116 116),(R u65 Z28 65)⟩,⟨Z1167,(R (R Z5317 u20 20) u100 100),Z1167,Z1167⟩,⟨(R Z2162 u44 44),(R (R Z5691 u27 27) u106 106),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z6394,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z265,Z4519,(R Z7525 u116 116),Z265⟩,⟨(R u12 Z1425 12),Z5420,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u45 Z2393 45),(R Z5777 u100 100),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3464,Z6554,Z3464,Z3464⟩⟩,⟨⟨(R u15 (R u12 Z517 12) 15),(R Z4650 u106 106),Z7739,(R u15 (R u12 Z517 12) 15)⟩,⟨(R u93 Z1583 93),Z5520,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2588 49),Z5964,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3707,Z6770,Z3707,Z3707⟩⟩,⟨⟨Z929,Z5110,Z929,Z929⟩,⟨Z1936,Z5607,Z1936,Z1936⟩,⟨(R Z2837 u103 103),Z6134,(R Z2837 u103 103),(R Z2837 u103 103)⟩,⟨Z4146,(R Z7002 u44 44),Z4146,Z4146⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4407 u56 56),Z7267,(R u1 Z45 1)⟩,⟨Z1254,(R Z5347 u20 20),Z1254,Z1254⟩,⟨Z2238,(R Z5712 u100 100),Z2238,Z2238⟩,⟨Z3211,Z6436,Z3211,Z3211⟩⟩,⟨⟨Z293,Z4547,(R Z7554 u116 116),Z293⟩,⟨(R u29 Z1477 29),(R (R Z5446 u27 27) u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R Z2482 u128 128),Z5805,(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3531,Z6590,Z3531,Z3531⟩⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),(R Z4679 u56 56),(R Z7770 u116 116),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5537,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R (R Z2654 u20 20) u56 56) u60 60),(R Z6002 u44 44),(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z2654 u20 20) u56 56) u60 60)⟩,⟨Z3758,(R Z6833 u116 116),Z3758,Z3758⟩⟩,⟨⟨Z979,(R (R Z5131 u27 27) u106 106),Z979,Z979⟩,⟨Z1967,(R Z5631 u103 103),Z1967,Z1967⟩,⟨Z2942,Z6182,Z2942,Z2942⟩,⟨Z4171,(R Z7047 u116 116),Z4171,Z4171⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4451,Z7344,(R u1 Z92 1)⟩,⟨Z1323,(R Z5372 u20 20),Z1323,Z1323⟩,⟨(R u109 Z2318 109),(R Z5731 u103 103),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3320,(R Z6474 u88 88),Z3320,Z3320⟩⟩,⟨⟨(R u72 Z386 72),(R (R Z4576 u56 56) u100 100),(R Z7614 u44 44),(R u72 Z386 72)⟩,⟨(R u93 Z1498 93),(R Z5471 u100 100),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2511 113),(R Z5830 u103 103),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3594,(R Z6636 u44 44),Z3594,Z3594⟩⟩,⟨⟨(R u80 Z712 80),(R Z4720 u56 56),(R Z7801 u44 44),(R u80 Z712 80)⟩,⟨Z1770,Z5558,Z1770,Z1770⟩,⟨Z2764,Z6040,Z2764,Z2764⟩,⟨Z3811,Z6858,Z3811,Z3811⟩⟩,⟨⟨(R u29 Z1044 29),(R (R Z5150 u100 100) u106 106),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1999,(R (R Z5653 u27 27) u100 100),Z1999,Z1999⟩,⟨(R Z3020 u60 60),Z6220,(R Z3020 u60 60),(R Z3020 u60 60)⟩,⟨(R (R Z4268 u20 20) u27 27),(R Z7100 u44 44),(R (R Z4268 u20 20) u27 27),(R (R Z4268 u20 20) u27 27)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4487 u27 27) u106 106),Z7491,(R u65 Z130 65)⟩,⟨Z1357,(R (R Z5396 u20 20) u103 103),Z1357,Z1357⟩,⟨(R u45 Z2335 45),(R (R Z5753 u100 100) u103 103),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3382,(R Z6512 u116 116),Z3382,Z3382⟩⟩,⟨⟨(R u12 Z460 12),Z4619,(R (R (R Z7667 u44 44) u88 88) u116 116),(R u12 Z460 12)⟩,⟨(R u93 Z1530 93),Z5497,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2530 49),(R Z5858 u56 56),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3645,Z6684,Z3645,Z3645⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5090 u27 27),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1825,(R Z5587 u27 27),Z1825,Z1825⟩,⟨Z2785,Z6082,Z2785,Z2785⟩,⟨Z3874,Z6907,Z3874,Z3874⟩⟩,⟨⟨Z1120,(R Z5172 u106 106),Z1120,Z1120⟩,⟨(R (R Z2077 u100 100) u103 103),(R (R Z5671 u27 27) u100 100),(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,⟨Z3044,Z6276,Z3044,Z3044⟩,⟨Z4313,Z7165,Z4313,Z4313⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4328,Z7178,(R u1 Z11 1)⟩,⟨(R Z1143 u88 88),(R Z5179 u56 56),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u109 Z2121 109),(R (R Z5676 u27 27) u56 56),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z3088 124),(R Z6354 u88 88),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R (R Z164 u8 8) u20 20),(R Z4496 u27 27),Z7499,(R (R Z164 u8 8) u20 20)⟩,⟨Z1396,(R Z5403 u20 20),Z1396,Z1396⟩,⟨(R u109 Z2357 109),(R Z5759 u100 100),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3434,Z6534,Z3434,Z3434⟩⟩,⟨⟨Z478,(R Z4627 u103 103),Z7689,Z478⟩,⟨(R u93 Z1535 93),(R Z5504 u56 56),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2555 113),Z5868,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3672,(R Z6741 u44 44),Z3672,Z3672⟩⟩,⟨⟨(R Z906 u20 20),(R Z5095 u106 106),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1837,(R (R Z5594 u27 27) u56 56),Z1837,Z1837⟩,⟨Z2807,Z6096,Z2807,Z2807⟩,⟨Z3879,Z6951,Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4374 u27 27),(R Z7242 u116 116),(R u65 Z34 65)⟩,⟨(R Z1196 u88 88),(R (R Z5328 u20 20) u27 27),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R Z2211 u44 44),(R Z5697 u27 27),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6414,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z270 u8 8),(R Z4526 u106 106),Z7536,(R Z270 u8 8)⟩,⟨Z1444,(R Z5427 u56 56),Z1444,Z1444⟩,⟨(R u109 Z2409 109),(R (R Z5784 u56 56) u100 100),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3491,Z6564,Z3491,Z3491⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),(R (R Z4659 u56 56) u106 106),Z7745,(R (R Z559 u76 76) u79 79)⟩,⟨Z1606,(R (R Z5525 u27 27) u106 106),Z1606,Z1606⟩,⟨(R u113 Z2613 113),Z5980,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3716,Z6798,Z3716,Z3716⟩⟩,⟨⟨Z936,Z5116,Z936,Z936⟩,⟨Z1946,(R (R Z5613 u56 56) u100 100),Z1946,Z1946⟩,⟨(R (R (R Z2888 u88 88) u116 116) u128 128),(R Z6146 u116 116),(R (R (R Z2888 u88 88) u116 116) u128 128),(R (R (R Z2888 u88 88) u116 116) u128 128)⟩,⟨(R Z4152 u100 100),Z7011,(R Z4152 u100 100),(R Z4152 u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4424 u27 27),Z7285,(R u65 Z66 65)⟩,⟨(R u93 Z1287 93),(R (R (R Z5355 u20 20) u27 27) u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R (R Z2290 u76 76) u100 100) u106 106),(R Z5718 u106 106),(R (R (R Z2290 u76 76) u100 100) u106 106),(R (R (R Z2290 u76 76) u100 100) u106 106)⟩,⟨(R Z3260 u128 128),(R Z6450 u88 88),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4554 u100 100),Z7588,(R u15 Z317 15)⟩,⟨(R u93 Z1487 93),(R Z5453 u27 27),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2497 49),(R Z5812 u56 56),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3546,(R Z6608 u116 116),Z3546,Z3546⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4691,(R (R Z7776 u44 44) u116 116),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1730,(R (R Z5543 u100 100) u103 103),Z1730,Z1730⟩,⟨(R u113 Z2713 113),Z6012,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3764,Z6843,Z3764,Z3764⟩⟩,⟨⟨Z988,(R Z5137 u27 27),Z988,Z988⟩,⟨Z1973,(R Z5637 u106 106),Z1973,Z1973⟩,⟨(R Z2970 u60 60),Z6198,(R Z2970 u60 60),(R Z2970 u60 60)⟩,⟨Z4183,Z7064,Z4183,Z4183⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4466,(R Z7355 u44 44),(R u1 Z103 1)⟩,⟨Z1341,(R (R Z5377 u20 20) u100 100),Z1341,Z1341⟩,⟨(R u109 Z2323 109),(R Z5737 u106 106),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3335,(R Z6484 u88 88),Z3335,Z3335⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),(R Z4594 u106 106),(R Z7644 u88 88),(R u80 (R u72 Z397 72) 80)⟩,⟨(R u29 Z1503 29),(R Z5477 u56 56),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2516 113),(R (R Z5839 u56 56) u106 106),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3615,(R Z6656 u116 116),Z3615,Z3615⟩⟩,⟨⟨(R (R u15 (R Z748 u13 13) 15) u16 16),(R (R Z5076 u20 20) u27 27),Z7809,(R (R u15 (R Z748 u13 13) 15) u16 16)⟩,⟨Z1791,(R Z5571 u106 106),Z1791,Z1791⟩,⟨Z2773,Z6058,Z2773,Z2773⟩,⟨Z3823,(R Z6864 u44 44),Z3823,Z3823⟩⟩,⟨⟨(R u93 Z1083 93),(R Z5158 u106 106),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2031,(R Z5658 u27 27),Z2031,Z2031⟩,⟨(R u124 Z3029 124),(R Z6248 u88 88),(R u124 Z3029 124),(R u124 Z3029 124)⟩,⟨(R (R Z4284 u20 20) u103 103),(R Z7130 u44 44),(R (R Z4284 u20 20) u103 103),(R (R Z4284 u20 20) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4334,(R Z7182 u116 116),(R u65 Z21 65)⟩,⟨(R Z1147 u88 88),Z5185,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2144,(R (R Z5681 u27 27) u103 103),Z2144,Z2144⟩,⟨(R (R u124 Z3101 124) u128 128),Z6368,(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4506 u27 27),(R (R Z7506 u88 88) u116 116),(R u1 Z195 1)⟩,⟨Z1407,(R (R Z5408 u20 20) u56 56),Z1407,Z1407⟩,⟨(R u109 Z2364 109),(R (R Z5767 u100 100) u103 103),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3454,(R Z6542 u44 44),Z3454,Z3454⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z4635 u56 56) u103 103),(R Z7706 u116 116),(R (R Z507 u76 76) u106 106)⟩,⟨(R u29 (R u15 Z1556 15) 29),Z5510,(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R Z2574 u116 116),Z5899,(R Z2574 u116 116),(R Z2574 u116 116)⟩,⟨Z3680,Z6754,Z3680,Z3680⟩⟩,⟨⟨Z921,Z5100,Z921,Z921⟩,⟨(R u109 Z1905 109),Z5599,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2818,Z6114,Z2818,Z2818⟩,⟨Z4135,(R Z6974 u88 88),Z4135,Z4135⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4388,(R Z7250 u44 44),(R u1 Z38 1)⟩,⟨Z1200,(R Z5335 u20 20),Z1200,Z1200⟩,⟨Z2220,(R (R Z5703 u27 27) u56 56),Z2220,Z2220⟩,⟨Z3183,(R Z6422 u44 44),Z3183,Z3183⟩⟩,⟨⟨(R u72 Z285 72),Z4531,Z7541,(R u72 Z285 72)⟩,⟨(R u124 Z1452 124),(R Z5436 u106 106),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u64 Z2449 64),(R (R Z5792 u56 56) u103 103),(R u64 Z2449 64),(R u64 Z2449 64)⟩,⟨Z3498,(R Z6576 u44 44),Z3498,Z3498⟩⟩,⟨⟨(R (R Z563 u76 76) u79 79),(R Z4668 u106 106),(R Z7750 u44 44),(R (R Z563 u76 76) u79 79)⟩,⟨(R (R Z1654 u88 88) u128 128),(R Z5530 u27 27),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u113 Z2617 113),Z5988,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3724,(R Z6820 u88 88),Z3724,Z3724⟩⟩,⟨⟨(R (R Z960 u20 20) u27 27),(R Z5123 u56 56),(R (R Z960 u20 20) u27 27),(R (R Z960 u20 20) u27 27)⟩,⟨Z1956,Z5620,Z1956,Z1956⟩,⟨(R (R (R Z2892 u88 88) u116 116) u128 128),Z6156,(R (R (R Z2892 u88 88) u116 116) u128 128),(R (R (R Z2892 u88 88) u116 116) u128 128)⟩,⟨(R Z4160 u103 103),(R Z7022 u116 116),(R Z4160 u103 103),(R Z4160 u103 103)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4430 u100 100),Z7312,(R u65 Z70 65)⟩,⟨Z1304,(R (R (R Z5359 u20 20) u27 27) u56 56),Z1304,Z1304⟩,⟨(R u45 Z2306 45),Z5723,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u64 Z3268 64),(R Z6460 u88 88),(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩,⟨⟨(R u72 Z329 72),(R (R Z4562 u100 100) u106 106),(R Z7598 u44 44),(R u72 Z329 72)⟩,⟨(R u93 Z1491 93),Z5459,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2503 49),(R (R (R Z5819 u56 56) u103 103) u106 106),(R u49 Z2503 49),(R u49 Z2503 49)⟩,⟨Z3555,Z6618,Z3555,Z3555⟩⟩,⟨⟨Z689,Z4703,(R Z7782 u116 116),Z689⟩,⟨Z1737,(R Z5550 u100 100),Z1737,Z1737⟩,⟨Z2731,Z6020,Z2731,Z2731⟩,⟨Z3793,(R Z6849 u44 44),Z3793,Z3793⟩⟩,⟨⟨Z1029,(R Z5141 u106 106),Z1029,Z1029⟩,⟨Z1983,Z5642,Z1983,Z1983⟩,⟨(R u124 Z2983 124),(R Z6206 u44 44),(R u124 Z2983 124),(R u124 Z2983 124)⟩,⟨Z4187,Z7086,Z4187,Z4187⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4471 u27 27),(R Z7364 u116 116),(R u65 Z117 65)⟩,⟨Z1349,(R Z5385 u20 20),Z1349,Z1349⟩,⟨(R u109 Z2328 109),Z5742,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3352,Z6496,Z3352,Z3352⟩⟩,⟨⟨(R u65 Z434 65),Z4600,(R (R Z7653 u44 44) u88 88),(R u65 Z434 65)⟩,⟨(R u29 Z1507 29),(R (R Z5484 u56 56) u103 103),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2522,(R Z5846 u106 106),Z2522,Z2522⟩,⟨Z3632,(R Z6664 u116 116),Z3632,Z3632⟩⟩,⟨⟨(R u80 Z819 80),(R Z5082 u20 20),(R (R Z7821 u44 44) u116 116),(R u80 Z819 80)⟩,⟨(R (R Z1814 u100 100) u103 103),Z5576,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨Z2777,Z6066,Z2777,Z2777⟩,⟨Z3854,(R Z6870 u116 116),Z3854,Z3854⟩⟩,⟨⟨Z1107,Z5163,Z1107,Z1107⟩,⟨(R (R Z2053 u8 8) u56 56),(R (R Z5663 u27 27) u100 100),(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨(R u124 Z3033 124),Z6258,(R u124 Z3033 124),(R u124 Z3033 124)⟩,⟨(R Z4295 u20 20),(R Z7139 u116 116),(R Z4295 u20 20),(R Z4295 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4343 u106 106),(R Z7209 u116 116),(R u65 Z25 65)⟩,⟨Z1155,Z5192,Z1155,Z1155⟩,⟨(R Z2159 u44 44),(R (R Z5686 u27 27) u103 103),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3105,(R Z6379 u116 116),Z3105,Z3105⟩⟩,⟨⟨Z244,(R Z4512 u27 27),Z7522,Z244⟩,⟨Z1411,(R (R Z5414 u20 20) u56 56),Z1411,Z1411⟩,⟨(R u45 Z2384 45),(R (R Z5773 u100 100) u106 106),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3460,(R Z6548 u116 116),Z3460,Z3460⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z4647 u103 103),(R Z7735 u116 116),(R (R Z511 u76 76) u106 106)⟩,⟨(R u29 (R u15 Z1569 15) 29),Z5516,(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u49 Z2578 49),Z5958,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3689,(R Z6758 u116 116),Z3689,Z3689⟩⟩,⟨⟨Z925,(R Z5105 u100 100),Z925,Z925⟩,⟨Z1924,Z5603,Z1924,Z1924⟩,⟨Z2831,(R Z6124 u88 88),Z2831,Z2831⟩,⟨(R Z4142 u27 27),(R Z6994 u44 44),(R Z4142 u27 27),(R Z4142 u27 27)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4398,(R Z7259 u116 116),(R u1 Z42 1)⟩,⟨(R (R Z1225 u8 8) u56 56),(R (R Z5340 u20 20) u27 27),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨Z2235,(R (R Z5709 u100 100) u103 103),Z2235,Z2235⟩,⟨(R Z3207 u128 128),Z6430,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u72 Z289 72),(R Z4539 u56 56),(R (R Z7546 u44 44) u116 116),(R u72 Z289 72)⟩,⟨(R u29 Z1468 29),Z5442,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u80 Z2474 80),(R Z5800 u106 106),(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3505,Z6584,Z3505,Z3505⟩⟩,⟨⟨(R u12 Z573 12),Z4675,(R Z7757 u116 116),(R u12 Z573 12)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5534 u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2651 u20 20) u56 56),Z5996,(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩,⟨Z3738,Z6830,Z3738,Z3738⟩⟩,⟨⟨Z970,(R (R Z5128 u27 27) u100 100),Z970,Z970⟩,⟨Z1962,(R Z5626 u103 103),Z1962,Z1962⟩,⟨(R u113 Z2928 113),Z6171,(R u113 Z2928 113),(R u113 Z2928 113)⟩,⟨Z4166,Z7042,Z4166,Z4166⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4443 u106 106),Z7328,(R u1 Z89 1)⟩,⟨Z1316,(R Z5368 u20 20),Z1316,Z1316⟩,⟨(R u109 Z2315 109),(R Z5727 u103 103),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3317,(R (R Z6468 u44 44) u88 88),Z3317,Z3317⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),(R Z4568 u100 100),Z7607,(R u80 (R u72 Z381 72) 80)⟩,⟨(R u93 Z1495 93),(R Z5464 u100 100),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2508 113),(R Z5826 u103 103),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3585,(R (R Z6630 u44 44) u116 116),Z3585,Z3585⟩⟩,⟨⟨(R (R Z695 u13 13) u16 16),(R Z4715 u56 56),(R (R Z7797 u44 44) u116 116),(R (R Z695 u13 13) u16 16)⟩,⟨(R (R Z1762 u100 100) u106 106),Z5554,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R Z2760 u56 56),Z6034,(R Z2760 u56 56),(R Z2760 u56 56)⟩,⟨Z3799,Z6854,Z3799,Z3799⟩⟩,⟨⟨(R Z1039 u116 116),Z5147,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨Z1995,(R Z5648 u56 56),Z1995,Z1995⟩,⟨(R Z2997 u106 106),Z6214,(R Z2997 u106 106),(R Z2997 u106 106)⟩,⟨(R Z4262 u20 20),Z7090,(R Z4262 u20 20),(R Z4262 u20 20)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4482 u27 27) u103 103),(R (R Z7377 u44 44) u116 116),(R u65 Z127 65)⟩,⟨Z1354,(R (R Z5392 u20 20) u103 103),Z1354,Z1354⟩,⟨(R u45 Z2332 45),(R Z5748 u56 56),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3372,Z6504,Z3372,Z3372⟩⟩,⟨⟨(R u65 Z447 65),(R Z4607 u56 56),(R (R Z7661 u88 88) u116 116),(R u65 Z447 65)⟩,⟨(R u93 Z1527 93),(R (R Z5490 u56 56) u106 106),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2526 49),(R Z5853 u56 56),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3641,Z6678,Z3641,Z3641⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5087 u20 20),Z7844,(R u49 (R u1 Z846 1) 49)⟩,⟨Z1821,(R Z5582 u56 56),Z1821,Z1821⟩,⟨Z2782,(R Z6074 u44 44),Z2782,Z2782⟩,⟨Z3866,Z6884,Z3866,Z3866⟩⟩,⟨⟨Z1116,(R (R Z5168 u56 56) u103 103),Z1116,Z1116⟩,⟨(R u72 Z2071 72),(R (R Z5667 u27 27) u100 100),(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨Z3038,(R Z6270 u116 116),Z3038,Z3038⟩,⟨(R Z4308 u20 20),(R (R Z7152 u44 44) u116 116),(R Z4308 u20 20),(R Z4308 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4356 u56 56),Z7238,(R u65 Z29 65)⟩,⟨Z1172,(R Z5318 u20 20),Z1172,Z1172⟩,⟨Z2189,(R (R Z5692 u27 27) u106 106),Z2189,Z2189⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z6402 u88 88),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z266,Z4520,Z7531,Z266⟩,⟨(R (R (R Z1435 u20 20) u27 27) u60 60),(R Z5421 u100 100),(R (R (R Z1435 u20 20) u27 27) u60 60),(R (R (R Z1435 u20 20) u27 27) u60 60)⟩,⟨(R u45 (R u15 Z2395 15) 45),(R Z5778 u100 100),(R u45 (R u15 Z2395 15) 45),(R u45 (R u15 Z2395 15) 45)⟩,⟨Z3465,Z6556,Z3465,Z3465⟩⟩,⟨⟨(R u15 (R u12 Z519 12) 15),(R Z4651 u106 106),(R Z7741 u44 44),(R u15 (R u12 Z519 12) 15)⟩,⟨(R u93 Z1590 93),(R Z5521 u27 27),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2589 49),Z5966,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3708,Z6771,Z3708,Z3708⟩⟩,⟨⟨Z931,(R Z5111 u56 56),Z931,Z931⟩,⟨Z1937,(R Z5608 u100 100),Z1937,Z1937⟩,⟨(R Z2838 u103 103),Z6136,(R Z2838 u103 103),(R Z2838 u103 103)⟩,⟨Z4147,(R Z7003 u116 116),Z4147,Z4147⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4415,(R (R Z7272 u44 44) u116 116),(R u65 Z62 65)⟩,⟨(R u29 Z1261 29),(R Z5350 u20 20),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2239,(R (R Z5713 u56 56) u100 100),Z2239,Z2239⟩,⟨(R u64 Z3216 64),Z6438,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨Z298,Z4548,(R Z7555 u116 116),Z298⟩,⟨(R u29 (R Z1483 u13 13) 29),(R Z5448 u27 27),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u49 Z2490 49),Z5806,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3540,Z6592,Z3540,Z3540⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u44 44),Z4686,Z7771,(R (R (R u12 Z588 12) u16 16) u44 44)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5538 u56 56),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2682 49),(R Z6004 u44 44),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3759,Z6839,Z3759,Z3759⟩⟩,⟨⟨Z980,(R Z5132 u27 27),Z980,Z980⟩,⟨Z1968,(R Z5632 u106 106),Z1968,Z1968⟩,⟨Z2946,Z6184,Z2946,Z2946⟩,⟨Z4172,Z7054,Z4172,Z4172⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4452,Z7345,(R u1 Z99 1)⟩,⟨Z1327,(R (R Z5373 u20 20) u100 100),Z1327,Z1327⟩,⟨(R u109 Z2319 109),(R Z5732 u106 106),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3325,(R Z6476 u88 88),Z3325,Z3325⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),(R Z4584 u100 100),(R Z7616 u44 44),(R u80 (R u72 Z388 72) 80)⟩,⟨(R u93 Z1499 93),(R Z5472 u100 100),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2512 113),(R Z5831 u103 103),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3595,(R Z6638 u44 44),Z3595,Z3595⟩⟩,⟨⟨Z722,Z4731,(R Z7803 u116 116),Z722⟩,⟨Z1782,(R Z5561 u103 103),Z1782,Z1782⟩,⟨Z2768,Z6046,Z2768,Z2768⟩,⟨Z3813,Z6859,Z3813,Z3813⟩⟩,⟨⟨(R u93 Z1070 93),(R Z5152 u100 100),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2001,(R Z5654 u27 27),Z2001,Z2001⟩,⟨(R (R Z3021 u27 27) u60 60),Z6238,(R (R Z3021 u27 27) u60 60),(R (R Z3021 u27 27) u60 60)⟩,⟨(R Z4270 u20 20),(R Z7109 u88 88),(R Z4270 u20 20),(R Z4270 u20 20)⟩⟩⟩,⟨⟨⟨Z139,(R Z4490 u27 27),Z7492,Z139⟩,⟨Z1358,(R (R Z5397 u20 20) u106 106),Z1358,Z1358⟩,⟨(R u45 Z2336 45),(R (R Z5754 u100 100) u106 106),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3385,Z6514,Z3385,Z3385⟩⟩,⟨⟨Z466,Z4620,(R (R Z7668 u44 44) u88 88),Z466⟩,⟨(R u93 Z1531 93),Z5498,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2531 49),(R Z5859 u56 56),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3649,Z6694,Z3649,Z3649⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5091,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1828,(R (R Z5588 u27 27) u100 100),Z1828,Z1828⟩,⟨Z2786,Z6086,Z2786,Z2786⟩,⟨Z3875,Z6909,Z3875,Z3875⟩⟩,⟨⟨Z1128,(R Z5173 u106 106),Z1128,Z1128⟩,⟨Z2083,(R (R Z5672 u27 27) u103 103),Z2083,Z2083⟩,⟨Z3045,Z6278,Z3045,Z3045⟩,⟨Z4314,Z7174,Z4314,Z4314⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33713 ok33713)
