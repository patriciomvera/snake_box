import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s17153 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13690830920) (lf 57349) (lf 57349)) (node (lf 128104447402149) (lf 1130538758749208632) (lf 128104447402149) (lf 128104447402149)) (lf 123709622493337) (lf 3260711)) (node (node (lf 84122371432583) (lf 92364748685352) (lf 84122371432583) (lf 84122371432583)) (node (lf 9002857885867424645268) (lf 12348489760) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 1892547) (lf 3539321)) (node (node (lf 14161207443) (lf 2056219) (lf 14161207443) (lf 14161207443)) (node (lf 12953559221) (lf 9076843038133824847960) (lf 12953559221) (lf 12953559221)) (lf 139104127639725) (lf 10201137176)) (node (node (lf 18144022421519) (lf 1130534358420930582) (lf 18144022421519) (lf 18144022421519)) (lf 48933166948361) (lf 7986683961) (lf 138549069316126))) (node (node (node (lf 1409359877) (lf 917582) (lf 1409359877) (lf 1409359877)) (node (lf 11745452171) (lf 1130531063107223622) (lf 11745452171) (lf 11745452171)) (lf 2056415) (lf 3375425)) (node (node (lf 7453250302387237781643) (lf 95663283421230) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 4362543159) (lf 140750642249760) (lf 4362543159) (lf 4362543159)) (lf 15638241445) (lf 10603749406)) (node (node (lf 7822230218758660702340) (lf 1130484879725854732) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 516127) (lf 16040935654) (lf 8264898033328603856920)) (node (node (lf 53328528744465) (lf 891802896575283236) (lf 53328528744465) (lf 53328528744465)) (lf 43435743043599) (lf 1711436585126035516) (lf 11543167020))) (node (node (node (lf 11074183301) (lf 783713200205316126) (lf 11074183301) (lf 11074183301)) (node (lf 11142328850567594852366) (lf 140754334580840) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 16980353237) (lf 3408207)) (node (node (lf 25840603766799) (lf 918833285802065972) (lf 25840603766799) (lf 25840603766799)) (node (lf 105565532782744) (lf 9076870032243798425638) (lf 105565532782744) (lf 105565532782744)) (lf 16040927463) (lf 774708756708950046)) (node (node (lf 83573018345606) (lf 10403037198) (lf 83573018345606) (lf 83573018345606)) (lf 565315) (lf 9224480056519836713138) (lf 864774696171208728)) (node (node (lf 125905692598437) (lf 1107976778201088038) (lf 125905692598437) (lf 125905692598437)) (lf 64327403610181) (lf 17248813248) (lf 116559910174766))) (node (node (node (lf 11208302727) (lf 954849988193189918) (lf 11208302727) (lf 11208302727)) (node (lf 64324987297813) (lf 891787497707929608) (lf 64324987297813) (lf 64324987297813)) (lf 53332555800609) (lf 3490145)) (node (node (lf 783713206245908614) (lf 1008918473160097864) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 1564827) (lf 17181802604) (lf 1564827) (lf 1564827)) (lf 7047028777) (lf 105562780467216)) (node (node (lf 101715094462601) (lf 1130512368053829652) (lf 101715094462601) (lf 101715094462601)) (lf 1630279) (lf 974935) (lf 83570400608280)) (node (node (lf 127005338427527) (lf 16846274670) (lf 127005338427527) (lf 127005338427527)) (lf 65426780905495) (lf 3260685) (lf 589878)))) (node (node (node (node (lf 77978150488493595035746308) (lf 15033172040) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 128105521160357) (lf 972885282054144068) (lf 128105521160357) (lf 128105521160357)) (lf 123159866671256) (lf 3359023)) (node (node (lf 92918464454789) (lf 1008898683024703528) (lf 92918464454789) (lf 92918464454789)) (node (lf 65424633159703) (lf 15838576672) (lf 65424633159703) (lf 65424633159703)) (lf 1876069) (lf 3391869)) (node (node (lf 83418980840614172431630340) (lf 10402988040) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 16980091061) (lf 1153056759033544792) (lf 16980091061) (lf 16980091061)) (lf 1135037413930598604) (lf 10201251864)) (node (node (lf 855771350710796430) (lf 1269792) (lf 855771350710796430) (lf 855771350710796430)) (lf 5302214667) (lf 7047159865) (lf 11274731560))) (node (node (node (lf 2483134469) (lf 138552693194836) (lf 2483134469) (lf 2483134469)) (node (lf 59926403915789) (lf 140754334302278) (lf 59926403915789) (lf 59926403915789)) (lf 1728667) (lf 3547567)) (node (node (lf 9887797121270329483274) (lf 864786793483468846) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 3825639465) (lf 1099005860212703264) (lf 3825639465) (lf 3825639465)) (lf 16443547845) (lf 1335368)) (node (node (lf 47830836387863) (lf 747682759690207244) (lf 47830836387863) (lf 47830836387863)) (lf 1581121) (lf 16040902830) (lf 7084333434206809341976)) (node (node (lf 10625756950164884619280) (lf 1130504672680280102) (lf 10625756950164884619280) (lf 10625756950164884619280)) (lf 12322920488879339946054) (lf 9445872513900345000124) (lf 11543363628))) (node (node (node (lf 1105927) (lf 810734799580200990) (lf 1105927) (lf 1105927)) (node (lf 1071952929991475342) (lf 1108016360619688046) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 6510338127) (lf 3359063)) (node (node (lf 43433863667727) (lf 105558888153142) (lf 43433863667727) (lf 43433863667727)) (node (lf 516147) (lf 134152767569976) (lf 516147) (lf 516147)) (lf 16577847527) (lf 1008898681950502947)) (node (node (lf 18143619768341) (lf 1130512367651176462) (lf 18143619768341) (lf 18143619768341)) (lf 1614019) (lf 7852433461) (lf 864774697110732824)) (node (node (lf 8412526040113757855906) (lf 16845832248) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 119311307415701) (lf 3260675) (lf 138550143057966))) (node (node (node (lf 13355835527) (lf 9298167906335885885470) (lf 13355835527) (lf 13355835527)) (node (lf 134702322573477) (lf 17180983304) (lf 134702322573477) (lf 134702322573477)) (lf 1585320401457315872) (lf 3342691)) (node (node (lf 18143082831885) (lf 123151745466440) (lf 18143082831885) (lf 18143082831885)) (node (lf 2056371) (lf 17181884534) (lf 2056371) (lf 2056371)) (lf 128108541542568) (lf 9664593936)) (node (node (lf 119307280490633) (lf 747682760361295894) (lf 119307280490633) (lf 119307280490633)) (lf 98531217821735768159698950) (lf 7986667575) (lf 94568603549726)) (node (node (lf 1035920284480454790) (lf 16846340214) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 103367511432038389123694614) (lf 3277079) (lf 704566)))) (node (node (node (node (lf 1335429) (lf 116561923440716) (lf 1335429) (lf 1335429)) (node (lf 1044928033423917192) (lf 1071964473856475204) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 761883) (lf 3424565)) (node (node (lf 684626317392527492) (lf 864785690750533676) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 93696104703966975552176150) (lf 882806686598234144) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 7315693637) (lf 3506557)) (node (node (lf 117110136283283) (lf 1130522262853320712) (lf 117110136283283) (lf 117110136283283)) (lf 4362592303) (lf 9298226494919463764140) (lf 6420178589958019465240)) (node (node (lf 8191210140077751713934) (lf 127553751547936) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 59928551661581) (lf 1693417238545760312) (lf 11274928168))) (node (node (node (lf 4630814725) (lf 15033303136) (lf 4630814725) (lf 4630814725)) (node (lf 1062952877763674276) (lf 1130537661385048152) (lf 1062952877763674276) (lf 1062952877763674276)) (lf 6510321749) (lf 3293509)) (node (node (lf 95117487743109) (lf 95663283617838) (lf 95117487743109) (lf 95117487743109)) (node (lf 3825541145) (lf 130852890460196) (lf 3825541145) (lf 3825541145)) (lf 7449944167) (lf 1335374)) (node (node (lf 47832446984211) (lf 1130512367516958732) (lf 47832446984211) (lf 47832446984211)) (lf 1441187619047669792) (lf 202317723713644) (lf 783709905562746904)) (node (node (lf 1351843) (lf 1130512369261789222) (lf 1351843) (lf 1351843)) (lf 1835212) (lf 210014640652350) (lf 11543642156))) (node (node (node (lf 4764803079) (lf 954849988058726430) (lf 4764803079) (lf 4764803079)) (node (lf 3691421747) (lf 1130538762775740532) (lf 3691421747) (lf 3691421747)) (lf 778327) (lf 3490135)) (node (node (lf 96216999387271) (lf 138546787188790) (lf 96216999387271) (lf 96216999387271)) (node (lf 11584834534455200006170) (lf 129756868477016) (lf 11584834534455200006170) (lf 11584834534455200006170)) (lf 16577781927) (lf 83572547584016)) (node (node (lf 31338296188951) (lf 1107970730014720014) (lf 31338296188951) (lf 31338296188951)) (lf 46734412161093) (lf 139104664330421) (lf 918817894384107544)) (node (node (lf 1368103) (lf 16845946950) (lf 1368103) (lf 1368103)) (lf 9002984002601856041108) (lf 3547567) (lf 112162266251316))) (node (node (node (lf 7305658333200028598407) (lf 783718699910938664) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 134702591025317) (lf 1153049057083326472) (lf 134702591025317) (lf 134702591025317)) (lf 106994141370981130044981282) (lf 3375473)) (node (node (lf 9731956873) (lf 1008918473160114252) (lf 9731956873) (lf 9731956873)) (node (lf 9224227824150015983770) (lf 1153030369411907652) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 7449976939) (lf 756683905859649552)) (node (node (lf 972878684850667656) (lf 1130511268676403222) (lf 972878684850667656) (lf 972878684850667656)) (lf 126457193447558) (lf 16577872102) (lf 105563719991326)) (node (node (lf 57727112241189) (lf 891813891691561016) (lf 57727112241189) (lf 57727112241189)) (lf 53332287348809) (lf 3490079) (lf 12885491776)))) (node (node (node (node (lf 1597575) (lf 138552156323916) (lf 1597575) (lf 1597575)) (node (lf 3154485291) (lf 140754334285892) (lf 3154485291) (lf 3154485291)) (lf 2056413) (lf 3277113)) (node (node (lf 756688309946753156) (lf 1008900882047959084) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 31339772813353) (lf 1107986671322202144) (lf 31339772813353) (lf 31339772813353)) (lf 6778560549) (lf 3441023)) (node (node (lf 117110136283269) (lf 1130537656016338952) (lf 117110136283269) (lf 117110136283269)) (lf 4228309023) (lf 7584210991) (lf 711652311524687896)) (node (node (lf 35736342749201) (lf 135250333057056) (lf 35736342749201) (lf 35736342749201)) (lf 15906480269) (lf 2072701) (lf 11275206696))) (node (node (node (lf 13221568645) (lf 756691602441043998) (lf 13221568645) (lf 13221568645)) (node (lf 1433647) (lf 1130533264412213352) (lf 1433647) (lf 1433647)) (lf 8389369941) (lf 3342663)) (node (node (lf 918828891648401546) (lf 864790088797044788) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 101716973658265) (lf 9076843009546522525732) (lf 101716973658265) (lf 101716973658265)) (lf 7449927719) (lf 15033172035)) (node (node (lf 87421443301511) (lf 698140415144149006) (lf 87421443301511) (lf 87421443301511)) (lf 106115624304824) (lf 16577896691) (lf 864774695634255896)) (node (node (lf 29140078338053) (lf 1130531060959739942) (lf 29140078338053) (lf 29140078338053)) (lf 5839167571) (lf 141304224555201) (lf 105564793733166))) (node (node (node (lf 4764917767) (lf 918821191174160414) (lf 4764917767) (lf 4764917767)) (node (lf 1089970077883973778) (lf 6124994647185017716744) (lf 1089970077883973778) (lf 1089970077883973778)) (lf 778271) (lf 3318163)) (node (node (lf 6420178585566483398790) (lf 123151745466422) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1548443) (lf 130857453863016) (lf 1548443) (lf 1548443)) (lf 7584161893) (lf 92368640737296)) (node (node (lf 48929945329673) (lf 10403086356) (lf 48929945329673) (lf 48929945329673)) (lf 117111747289221) (lf 1135041812513849524) (lf 1008889885857792024)) (node (node (lf 88859811120685952352403462) (lf 16846225512) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 48934106488855) (lf 3293449) (lf 123157382692916))) (node (node (node (lf 79791760605864921497911300) (lf 1008898681950617640) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 9002857885867424759972) (lf 1153040261392826382) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 1876163) (lf 3277173)) (node (node (lf 1543675923) (lf 7516897358) (lf 1543675923) (lf 1543675923)) (node (lf 8389140541) (lf 9076770970644182138950) (lf 8389140541) (lf 8389140541)) (lf 68727060930637) (lf 95667712540696)) (node (node (lf 1302683) (lf 1130522263792844822) (lf 1302683) (lf 1302683)) (lf 57730333745223) (lf 7986913369) (lf 116558836432926)) (node (node (lf 57728185999397) (lf 1071957876786708536) (lf 57728185999397) (lf 57728185999397)) (lf 5973401625) (lf 3195173) (lf 12885606464))))) (node (node (node (node (node (lf 90117) (lf 639048) (lf 90117) (lf 90117)) (node (lf 101716168335497) (lf 140754334187576) (lf 101716168335497) (lf 101716168335497)) (lf 15034163412) (lf 3309863)) (node (node (lf 92918464454791) (lf 1008898681950765096) (lf 92918464454791) (lf 92918464454791)) (node (lf 31339772698647) (lf 13288128544) (lf 31339772698647) (lf 31339772698647)) (lf 1892515) (lf 3187075)) (node (node (lf 14161436819) (lf 1130481580922486792) (lf 14161436819) (lf 14161436819)) (node (lf 12953559213) (lf 1153049062452035672) (lf 12953559213) (lf 12953559213)) (lf 139104127590605) (lf 112160387203096)) (node (node (lf 86441664369572614550798358) (lf 1107970730551590934) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 57729259970569) (lf 7852597337) (lf 94569274638376))) (node (node (node (lf 2483101701) (lf 16912449614) (lf 2483101701) (lf 2483101701)) (node (lf 15772016811) (lf 1071965573368102982) (lf 15772016811) (lf 15772016811)) (lf 1826971) (lf 3408193)) (node (node (lf 1155085) (lf 1008901980485500974) (lf 1155085) (lf 1155085)) (node (lf 3825655849) (lf 1044943972181000224) (lf 3825655849) (lf 3825655849)) (lf 16443613413) (lf 1335350)) (node (node (lf 954862087250813060) (lf 698140415009931276) (lf 954862087250813060) (lf 954862087250813060)) (lf 12953575599) (lf 131407344877742) (lf 774702704563159064)) (node (node (lf 53330676293657) (lf 11141341222) (lf 53330676293657) (lf 53330676293657)) (lf 61029271330887) (lf 141304224719085) (lf 105564659515436))) (node (node (node (lf 13221666949) (lf 783713201815928862) (lf 13221666949) (lf 13221666949)) (node (lf 11142328850567594819598) (lf 1099009161364930670) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 16980353229) (lf 3457359)) (node (node (lf 43432789811215) (lf 1008905279020580916) (lf 43432789811215) (lf 43432789811215)) (node (lf 516157) (lf 118759604551736) (lf 516157) (lf 516157)) (lf 16577798375) (lf 774711505823563816)) (node (node (lf 86871620378758) (lf 16845488142) (lf 86871620378758) (lf 86871620378758)) (lf 581699) (lf 2007157) (lf 7527136356769936703512)) (node (node (lf 99517145063557) (lf 1130538757541249062) (lf 99517145063557) (lf 99517145063557)) (lf 48933972254741) (lf 3162371) (lf 11677646894))) (node (node (node (lf 13355786375) (lf 954849989938020382) (lf 13355786375) (lf 13355786375)) (node (lf 93091568025198314593337380) (lf 1044909887320227848) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 1585320401457348696) (lf 3514795)) (node (node (lf 783713206178758790) (lf 123151745400904) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 2056383) (lf 135255903092846) (lf 2056383) (lf 2056383)) (lf 108807456308923179341512744) (lf 9664266256)) (node (node (lf 119307280507017) (lf 1130531059751780372) (lf 119307280507017) (lf 119307280507017)) (lf 47834058006599) (lf 974903) (lf 1134990677303279640)) (node (node (lf 783718705347707014) (lf 16375832692) (lf 783718705347707014) (lf 783718705347707014)) (lf 103367511432038939215151174) (lf 3162383) (lf 13690830902)))) (node (node (node (node (lf 1106053) (lf 917576) (lf 1106053) (lf 1106053)) (node (lf 128104447385737) (lf 1130522266879852612) (lf 128104447385737) (lf 128104447385737)) (lf 778333) (lf 3457327)) (node (node (lf 92919001325701) (lf 783720898934194220) (lf 92919001325701) (lf 92919001325701)) (node (lf 93694038668630720082395158) (lf 15972810784) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 7315726437) (lf 3416479)) (node (node (lf 10182981059645284720644) (lf 16845438984) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 16980091053) (lf 1153052362060709992) (lf 16980091053) (lf 16980091053)) (lf 1135037413930598572) (lf 123155503644696)) (node (node (lf 999886538786652302) (lf 2056224) (lf 999886538786652302) (lf 999886538786652302)) (lf 13758980235) (lf 1693418338862825528) (lf 105564391079976))) (node (node (node (lf 4630618117) (lf 15033172054) (lf 4630618117) (lf 4630618117)) (node (lf 11068532865973856059428) (lf 1044953871208480856) (lf 11068532865973856059428) (lf 11068532865973856059428)) (lf 2056395) (lf 3195205)) (node (node (lf 9887797121270329483268) (lf 95662746697774) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 3825639449) (lf 140753058463776) (lf 3825639449) (lf 3825639449)) (lf 16443547813) (lf 589891)) (node (node (lf 47832447000599) (lf 10403020812) (lf 47832447000599) (lf 47832447000599)) (lf 1441187619047702584) (lf 62129856946281) (lf 783709902878392344)) (node (node (lf 87046201075363972919787536) (lf 882796796832153638) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (lf 12322848423038629232654) (lf 9445872513899808129212) (lf 116559775957036))) (node (node (node (lf 1006706695) (lf 810734801861902366) (lf 1006706695) (lf 1006706695)) (node (lf 1071961176664260750) (lf 1130538762373087342) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 794719) (lf 3408215)) (node (node (lf 81604190059559036492267526) (lf 5235081270) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 516139) (lf 135252279214136) (lf 516139) (lf 516139)) (lf 16040911047) (lf 918828892922937388)) (node (node (lf 13745439023113) (lf 972862741193359374) (lf 13745439023113) (lf 13745439023113)) (lf 1630403) (lf 112434676543674628493180980) (lf 864774698855563288)) (node (node (lf 8412490009117514285188) (lf 13154607172) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 9003002018649834406084) (lf 3416479) (lf 12080037940))) (node (node (node (lf 11208417415) (lf 1134993975838375966) (lf 11208417415) (lf 11208417415)) (node (lf 103916265447589) (lf 1153029265873731592) (lf 103916265447589) (lf 103916265447589)) (lf 1585320401323098144) (lf 3211625)) (node (node (lf 18143082815497) (lf 138546787303496) (lf 18143082815497) (lf 18143082815497)) (node (lf 1400987) (lf 1153049060304551992) (lf 1400987) (lf 1400987)) (lf 128108541542568) (lf 138548129792016)) (node (node (lf 119309428007061) (lf 10403102742) (lf 119309428007061) (lf 119309428007061)) (lf 15436669122) (lf 16577872102) (lf 95668115193886)) (node (node (lf 1035923583015338118) (lf 2097307) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 1777753) (lf 3359007) (lf 15033172022)))) (node (node (node (node (lf 1597573) (lf 13690912844) (lf 1597573) (lf 1597573)) (node (lf 1044936279962468488) (lf 1130537660042870852) (lf 1044936279962468488) (lf 1044936279962468488)) (lf 12765570287955020955674) (lf 3408183)) (node (node (lf 756683911430455428) (lf 864785691690139692) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 93696104730989123407757334) (lf 972878680487821344) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 7315693605) (lf 3359103)) (node (node (lf 99516071190661) (lf 1130531058946473992) (lf 99516071190661) (lf 99516071190661)) (lf 4362592287) (lf 1135037413527748780) (lf 711652309242986520)) (node (node (lf 18144022437905) (lf 138004279394336) (lf 18144022437905) (lf 18144022437905)) (lf 12249124504285601153036) (lf 2072827) (lf 116559507521576))) (node (node (node (lf 9463472261) (lf 138553498501216) (lf 9463472261) (lf 9463472261)) (node (lf 1062944631225090188) (lf 1130538760896692312) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 6510321741) (lf 3342661)) (node (node (lf 112709673787525) (lf 1008901980485697582) (lf 112709673787525) (lf 112709673787525)) (node (lf 94298575369917379513745432) (lf 135250937036836) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (lf 7047274567) (lf 639043)) (node (node (lf 47832447049751) (lf 1044920335097200652) (lf 47832447049751) (lf 47832447049751)) (lf 1441187618913452064) (lf 202317723713640) (lf 9297942723055982067736)) (node (node (lf 1368227) (lf 972868789379727398) (lf 1368227) (lf 1368227)) (lf 1671312) (lf 210014640521278) (lf 138550008840236))) (node (node (node (lf 2617368583) (lf 86867190399006) (lf 2617368583) (lf 2617368583)) (node (lf 7717969971) (lf 140754334679156) (lf 7717969971) (lf 7717969971)) (lf 6376054815) (lf 3359067)) (node (node (lf 96217938927759) (lf 112155958018102) (lf 96217938927759) (lf 96217938927759)) (node (lf 1564861) (lf 130856380121176) (lf 1564861) (lf 1564861)) (lf 15503777959) (lf 684626311821590544)) (node (node (lf 31337759301641) (lf 140747891392526) (lf 31337759301641) (lf 31337759301641)) (lf 97926090784102505085681668) (lf 134705544077493) (lf 9298077831044803428376)) (node (node (lf 30239724216359) (lf 14496784472) (lf 30239724216359) (lf 30239724216359)) (lf 9003002017000365523092) (lf 3383707) (lf 12080234548))) (node (node (node (lf 1122313) (lf 8264952085320225423400) (lf 1122313) (lf 1122313)) (node (lf 134702859460773) (lf 135249326424076) (lf 134702859460773) (lf 134702859460773)) (lf 1892581) (lf 3408241)) (node (node (lf 9731940489) (lf 112157702864972) (lf 9731940489) (lf 9731940489)) (node (lf 1548349) (lf 8560262135479863541828) (lf 1548349) (lf 1548349)) (lf 16040960235) (lf 86871619387416)) (node (node (lf 972878684850651272) (lf 891797948437413910) (lf 972878684850651272) (lf 972878684850651272)) (lf 48933166964805) (lf 2023654) (lf 10603790366)) (node (node (lf 57728185999399) (lf 1130512370469748792) (lf 57728185999399) (lf 57728185999399)) (lf 6510288983) (lf 3178785) (lf 112163071557696)))) (node (node (node (node (lf 7158066364012550996100) (lf 14227767374) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3020251147) (lf 972886381565771846) (lf 3020251147) (lf 3020251147)) (lf 1810587) (lf 3391803)) (node (node (lf 1006739467) (lf 9298167914032467279916) (lf 1006739467) (lf 1006739467)) (node (lf 31339772813337) (lf 140749836845088) (lf 31339772813337) (lf 31339772813337)) (lf 15906709733) (lf 3473791)) (node (node (lf 810731505810817156) (lf 1130538755527983112) (lf 810731505810817156) (lf 810731505810817156)) (lf 516151) (lf 62129856700463) (lf 756688303906160664)) (node (node (lf 53328528793617) (lf 11007123492) (lf 53328528793617) (lf 53328528793617)) (lf 130305886822541) (lf 1711436585663037532) (lf 138549740404776))) (node (node (node (lf 10000375941) (lf 7084306415907579953182) (lf 10000375941) (lf 10000375941)) (node (lf 61026049777679) (lf 1130537662458789992) (lf 61026049777679) (lf 61026049777679)) (lf 8389369933) (lf 3391821)) (node (node (lf 918828891447050372) (lf 1008905279020384308) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 106115288604825) (lf 9076870031144286797860) (lf 106115288604825) (lf 106115288604825)) (lf 7986798663) (lf 1335408)) (node (node (lf 711652314142883974) (lf 738675560569667598) (lf 711652314142883974) (lf 711652314142883974)) (lf 140750441922748) (lf 16443662547) (lf 83568118644760)) (node (node (lf 88255274378863047984037892) (lf 1071947981182058534) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 16309199059) (lf 17249042656) (lf 11677532206))) (node (node (node (lf 4765048839) (lf 954849988058923038) (lf 4765048839) (lf 4765048839)) (node (lf 1482805) (lf 7305586267904576503816) (lf 1482805) (lf 1482805)) (lf 15101321375) (lf 3375457)) (node (node (lf 711647915559436422) (lf 7516897334) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 2056381) (lf 135255500439656) (lf 2056381) (lf 2056381)) (lf 7584161865) (lf 95667175669776)) (node (node (lf 48930482233353) (lf 16845537300) (lf 48930482233353) (lf 48930482233353)) (lf 1026937276964839618) (lf 1103514964915290292) (lf 83570400542744)) (node (node (lf 96218610196615) (lf 15838961772) (lf 96218610196615) (lf 96218610196615)) (lf 65426915254295) (lf 3326217) (lf 12080513076))) (node (node (node (lf 79791760605869319544422404) (lf 1134999473396039720) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 9002857885867424759956) (lf 7305658333195195957270) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 1876131) (lf 3252619)) (node (node (lf 10134659219) (lf 1135023662652112980) (lf 10134659219) (lf 10134659219)) (node (lf 4094074925) (lf 1153040265150922822) (lf 4094074925) (lf 4094074925)) (lf 68727060930605) (lf 98966247473176)) (node (node (lf 1269907) (lf 1044920335768289302) (lf 1269907) (lf 1269907)) (lf 48933166964745) (lf 7986913337) (lf 10603905054)) (node (node (lf 57727112224777) (lf 1130534360702631992) (lf 57727112224777) (lf 57727112224777)) (lf 6510288981) (lf 3309861) (lf 123158187999296))))) (node (node (node (node (node (lf 155653) (lf 14227767368) (lf 155653) (lf 155653)) (node (lf 128105521160359) (lf 891820488761327684) (lf 128105521160359) (lf 128105521160359)) (lf 123159866671256) (lf 3326247)) (node (node (lf 92919001325703) (lf 1008898681950814248) (lf 92919001325703) (lf 92919001325703)) (node (lf 65424767508519) (lf 14496235552) (lf 65424767508519) (lf 65424767508519)) (lf 1990891) (lf 3219847)) (node (node (lf 7748434236364146507923) (lf 1130485978969063432) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16980123837) (lf 1153051261475323992) (lf 16980123837) (lf 16980123837)) (lf 139104127590573) (lf 10201186328)) (node (node (lf 86441664369572614550798350) (lf 91269867290656) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 57730333745161) (lf 7852597305) (lf 95668786282536))) (node (node (node (lf 4630585349) (lf 14227783764) (lf 4630585349) (lf 4630585349)) (node (lf 1417261) (lf 1130537660177088582) (lf 1417261) (lf 1417261)) (lf 1728715) (lf 3506497)) (node (node (lf 42334217707533) (lf 864786791201767470) (lf 42334217707533) (lf 42334217707533)) (node (lf 3825655833) (lf 1044953867785797664) (lf 3825655833) (lf 3825655833)) (lf 15906676933) (lf 1597494)) (node (node (lf 1237015) (lf 85221546655756) (lf 1237015) (lf 1237015)) (lf 12953575583) (lf 131407344877742) (lf 774702706307989528)) (node (node (lf 53330676293649) (lf 16845684774) (lf 53330676293649) (lf 53330676293649)) (lf 52232104501263) (lf 141304224653533) (lf 11543314476))) (node (node (node (lf 13221798021) (lf 9297942726354516951070) (lf 13221798021) (lf 13221798021)) (node (lf 855780147877691534) (lf 1130537662861443182) (lf 855780147877691534) (lf 855780147877691534)) (lf 1826911) (lf 3490127)) (node (node (lf 43433863553039) (lf 1008905279020646452) (lf 43433863553039) (lf 43433863553039)) (node (lf 499763) (lf 127555697705016) (lf 499763) (lf 499763)) (lf 15638257863) (lf 92362600939555)) (node (node (lf 86871553228934) (lf 828747553117241358) (lf 86871553228934) (lf 86871553228934)) (lf 614467) (lf 8389566549) (lf 864774696573861912)) (node (node (lf 125906229436549) (lf 140748629696550) (lf 125906229436549) (lf 125906229436549)) (lf 64327135043605) (lf 3195139) (lf 123156980039726))) (node (node (node (lf 10134610055) (lf 1134993975838162974) (lf 10134610055) (lf 10134610055)) (node (lf 101716973740197) (lf 7305658325498614562824) (lf 101716973740197) (lf 101716973740197)) (lf 12986944728738600517664) (lf 3539297)) (node (node (lf 1187857) (lf 138546787237960) (lf 1187857) (lf 1187857)) (node (lf 1466539) (lf 17181818990) (lf 1466539) (lf 1466539)) (lf 15638249700) (lf 9664380944)) (node (node (lf 119309428007063) (lf 1130538756333289492) (lf 119309428007063) (lf 119309428007063)) (lf 98531217785703672605851654) (lf 7986667575) (lf 1134990677303492632)) (node (node (lf 1035923583082487970) (lf 16846323828) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 103367511432038939215151126) (lf 3244303) (lf 639030)))) (node (node (node (node (lf 1138821) (lf 16912449608) (lf 1138821) (lf 1138821)) (node (lf 128105521160329) (lf 1044942876092203076) (lf 128105521160329) (lf 128105521160329)) (lf 761939) (lf 3506479)) (node (node (lf 92919001391241) (lf 810742496698466348) (lf 92919001391241) (lf 92919001391241)) (node (lf 93696104730989123407855654) (lf 16509747232) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 7047258181) (lf 3441021)) (node (node (lf 99516071190675) (lf 1130511267736879112) (lf 99516071190675) (lf 99516071190675)) (node (lf 1564735) (lf 1153056760509939822) (lf 1564735) (lf 1564735)) (lf 1067481769849749676) (lf 10201464856)) (node (node (lf 999903581552459926) (lf 138001997414432) (lf 999903581552459926) (lf 999903581552459926)) (lf 1053954476615417994) (lf 1693418338862694456) (lf 11274879016))) (node (node (node (lf 2483200005) (lf 917590) (lf 2483200005) (lf 2483200005)) (node (lf 130303739076749) (lf 1130531064315183192) (lf 130303739076749) (lf 130303739076749)) (lf 1663131) (lf 3227973)) (node (node (lf 95117487743115) (lf 1008901980485648430) (lf 95117487743115) (lf 95117487743115)) (node (lf 4362543145) (lf 140753461166112) (lf 4362543145) (lf 4362543145)) (lf 15369543845) (lf 1597512)) (node (node (lf 30238650327059) (lf 882790748511567884) (lf 30238650327059) (lf 30238650327059)) (lf 11806208975238779568160) (lf 1657386792662171752) (lf 783709903281045528)) (node (node (lf 303139) (lf 1130511269750145062) (lf 303139) (lf 303139)) (lf 12322920488879339945998) (lf 9335178535360133824700) (lf 11543429164))) (node (node (node (lf 1543577607) (lf 864777994169139230) (lf 1543577607) (lf 1543577607)) (node (lf 1071961176664227982) (lf 140753461534830) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 6510338079) (lf 3424599)) (node (node (lf 81605370723237347941498886) (lf 5771952182) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 516123) (lf 17181376568) (lf 516123) (lf 516123)) (lf 16040911015) (lf 918841537910636588)) (node (node (lf 48929945346069) (lf 1071941932995690510) (lf 48929945346069) (lf 48929945346069)) (lf 1663171) (lf 139104664461525) (lf 83568655663128)) (node (node (lf 8412526037914533249156) (lf 16845930564) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 8117540287063797563540) (lf 3449251) (lf 105565196386356))) (node (node (node (lf 13355901063) (lf 783718698971414568) (lf 13355901063) (lf 13355901063)) (node (lf 134702859493557) (lf 1153030365385375752) (lf 134702859493557) (lf 134702859493557)) (lf 17248821471) (lf 3309929)) (node (node (lf 79724190736521) (lf 123152819290184) (lf 79724190736521) (lf 79724190736521)) (node (lf 2056363) (lf 7969885260326791331908) (lf 2056363) (lf 2056363)) (lf 15638249640) (lf 711647909585862672)) (node (node (lf 119309428007049) (lf 16845553686) (lf 119309428007049) (lf 119309428007049)) (lf 13356253318) (lf 16577872102) (lf 98966650126366)) (node (node (lf 1384489) (lf 2097403) (lf 1384489) (lf 1384489)) (lf 53332287348821) (lf 3440927) (lf 917558)))) (node (node (node (node (lf 1138823) (lf 123158993305676) (lf 1138823) (lf 1138823)) (node (lf 1044936279962452104) (lf 1107993270875504708) (lf 1044936279962452104) (lf 1044936279962452104)) (lf 1827037) (lf 3424567)) (node (node (lf 756688309476966532) (lf 864785693971841068) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1515577) (lf 1044936275599491104) (lf 1515577) (lf 1515577)) (lf 7852564549) (lf 3383707)) (node (node (lf 117108257235077) (lf 1130533257969762312) (lf 117108257235077) (lf 117108257235077)) (lf 532543) (lf 1957999) (lf 711652309779857432)) (node (node (lf 35736342749209) (lf 130852286480416) (lf 35736342749209) (lf 35736342749209)) (lf 15906480325) (lf 2056435) (lf 11274993704))) (node (node (node (lf 10000343173) (lf 16912449648) (lf 10000343173) (lf 10000343173)) (node (lf 1062952877763674252) (lf 140751984590875) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 8389402717) (lf 3162439)) (node (node (lf 112711552868493) (lf 95665028513838) (lf 112711552868493) (lf 112711552868493)) (node (lf 106115288703145) (lf 17181212708) (lf 106115288703145) (lf 106115288703145)) (lf 7047274535) (lf 1597518)) (node (node (lf 84023517546404981246148614) (lf 1130531059214909452) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 141300197744825) (lf 202317723697256) (lf 810731499434704920)) (node (node (lf 1466531) (lf 1130522264866586662) (lf 1466531) (lf 1466531)) (lf 1835152) (lf 210014103650366) (lf 98967723868206))) (node (node (node (lf 4764852231) (lf 86868935229470) (lf 4764852231) (lf 4764852231)) (node (lf 12148170899) (lf 140753998405750) (lf 12148170899) (lf 12148170899)) (lf 778319) (lf 3391835)) (node (node (lf 96217938911371) (lf 5772001334) (lf 96217938911371) (lf 96217938911371)) (node (lf 1548467) (lf 135254426697816) (lf 1548467) (lf 1548467)) (lf 1908841) (lf 7084234350616960499728)) (node (node (lf 18143619751945) (lf 85222083526676) (lf 18143619751945) (lf 18143619751945)) (lf 97926681079912863791333380) (lf 1135041812513980628) (lf 954846689524039704)) (node (node (lf 88859811084653856798556166) (lf 16846094424) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 9003002018649834291348) (lf 3178761) (lf 116560312827956))) (node (node (node (lf 79790579942186610048679940) (lf 92363809013800) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 134702322458773) (lf 1153052355886694412) (lf 134702322458773) (lf 134702322458773)) (lf 1925349) (lf 3457393)) (node (node (lf 79724123619464) (lf 1008918474234003532) (lf 79724123619464) (lf 79724123619464)) (node (lf 4362575925) (lf 1153049061109858372) (lf 4362575925) (lf 4362575925)) (lf 15906726059) (lf 92369177608216)) (node (node (lf 1269787) (lf 1130512368188047382) (lf 1269787) (lf 1269787)) (lf 57729259987013) (lf 16577872102) (lf 112160789856286)) (node (node (lf 57727112241161) (lf 1130522266074546232) (lf 57727112241161) (lf 57727112241161)) (lf 53332287348761) (lf 3211553) (lf 12885540928)))) (node (node (node (node (lf 1089541) (lf 704590) (lf 1089541) (lf 1089541)) (node (lf 11745468587) (lf 1130522267014070342) (lf 11745468587) (lf 11745468587)) (lf 1827027) (lf 3522875)) (node (node (lf 9597722763) (lf 95662343897134) (lf 9597722763) (lf 9597722763)) (node (lf 3825655861) (lf 891820483057057824) (lf 3825655861) (lf 3825655861)) (lf 16443580645) (lf 3506559)) (node (node (lf 954846693886673028) (lf 140754333794312) (lf 954846693886673028) (lf 954846693886673028)) (lf 4228243487) (lf 7449960527) (lf 7084306412609045069848)) (node (node (lf 53330676293663) (lf 16845668388) (lf 53330676293663) (lf 53330676293663)) (lf 8707854107422429315212) (lf 1711436585663037500) (lf 95669054717996))) (node (node (node (lf 11074117765) (lf 8264898036627138740254) (lf 11074117765) (lf 11074117765)) (node (lf 11142328850567594852390) (lf 1108013062084804712) (lf 11142328850567594852390) (lf 11142328850567594852390)) (lf 16980386013) (lf 3457357)) (node (node (lf 918828891648401540) (lf 1008905279020531764) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 105565532881064) (lf 17181229094) (lf 105565532881064) (lf 105565532881064)) (lf 7986798631) (lf 917571)) (node (node (lf 711652314142883974) (lf 747682759824424974) (lf 711652314142883974) (lf 711652314142883974)) (lf 140750441922744) (lf 16577880275) (lf 1008889885857595416)) (node (node (lf 88255274414891845003001860) (lf 1130534359494672422) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 14295916691) (lf 17249042624) (lf 112161863598126))) (node (node (node (lf 9597689991) (lf 86867190595614) (lf 9597689991) (lf 9597689991)) (node (lf 29140480991253) (lf 828737101985218568) (lf 29140480991253) (lf 29140480991253)) (lf 15034212510) (lf 3408225)) (node (node (lf 783705509597364358) (lf 123152819290166) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1564851) (lf 17181769832) (lf 1564851) (lf 1564851)) (lf 7584161833) (lf 98965710602256)) (node (node (lf 101715094462613) (lf 882790749048438804) (lf 101715094462613) (lf 101715094462613)) (lf 1026932878448541828) (lf 1135041811574325428) (lf 1134990677303214104)) (node (node (lf 127005338443943) (lf 16846258284) (lf 127005338443943) (lf 127005338443943)) (lf 65426781003847) (lf 3195149) (lf 138550545711156))) (node (node (node (lf 79791760605869320014209030) (lf 92364211814440) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 9002839869819446395028) (lf 9076626829067826954262) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 1925351) (lf 3424633)) (node (node (lf 14161191059) (lf 123152819290198) (lf 14161191059) (lf 14161191059)) (node (lf 8389107765) (lf 1153049061244076102) (lf 8389107765) (lf 8389107765)) (lf 62129722466349) (lf 10200989720)) (node (node (lf 1269899) (lf 1130531059885998102) (lf 1269899) (lf 1269899)) (lf 57729259986953) (lf 7986815065) (lf 123155906297886)) (node (node (lf 57728185999369) (lf 1130537659237564472) (lf 57728185999369) (lf 57728185999369)) (lf 6510288969) (lf 3162407) (lf 12885819456))))) (node (node (node (node (node (lf 90119) (lf 704584) (lf 90119) (lf 90119)) (node (lf 101716168319113) (lf 1130512371275055172) (lf 101716168319113) (lf 101716168319113)) (lf 15034163352) (lf 3457325)) (node (node (lf 84122371432581) (lf 1008898681950879784) (lf 84122371432581) (lf 84122371432581)) (node (lf 65424767508503) (lf 15570108448) (lf 65424767508503) (lf 65424767508503)) (lf 8929278100447367282850) (lf 3375485)) (node (node (lf 10182981059645284720658) (lf 1130494775062216712) (lf 10182981059645284720658) (lf 10182981059645284720658)) (node (lf 12685058221) (lf 9076870059731589120088) (lf 12685058221) (lf 12685058221)) (lf 139104127393965) (lf 116558433779736)) (node (node (lf 86441664369572064459407374) (lf 137999849668640) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 5302231115) (lf 7852466233) (lf 98967321215016))) (node (node (node (lf 1409392645) (lf 14227996756) (lf 1409392645) (lf 1409392645)) (node (lf 24741897609229) (lf 1107994370387132486) (lf 24741897609229) (lf 24741897609229)) (lf 2056403) (lf 3522881)) (node (node (lf 9887797105876965343236) (lf 864786791738638382) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 4362543157) (lf 1098997064119549984) (lf 4362543157) (lf 4362543157)) (lf 15906676901) (lf 12885450816)) (node (node (lf 30238650343447) (lf 738675560435449868) (lf 30238650343447) (lf 30238650343447)) (lf 12819226783) (lf 16040935598) (lf 9297933715856727310360)) (node (node (lf 10625612834976808763408) (lf 828753601303609382) (lf 10625612834976808763408) (lf 10625612834976808763408)) (lf 61028197523471) (lf 9445872513900345131196) (lf 112161729380396))) (node (node (node (lf 7231862348606289805445) (lf 810734797969588254) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1071961176664260774) (lf 1108016358136594459) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 6510338135) (lf 3539279)) (node (node (lf 43433863536647) (lf 918839882200645686) (lf 43433863536647) (lf 43433863536647)) (node (lf 499755) (lf 130854232637496) (lf 499755) (lf 499755)) (lf 15638257831) (lf 92363808899107)) (node (node (lf 1253401) (lf 891797947900542990) (lf 1253401) (lf 1253401)) (lf 680003) (lf 8389566517) (lf 7822284261949826400280)) (node (node (lf 6641602578041397330052) (lf 12349300792) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 134704738771141) (lf 3219847) (lf 11677859886))) (node (node (node (lf 11208351879) (lf 1008893185466564638) (lf 11208351879) (lf 11208351879)) (node (lf 134702591025331) (lf 135249057988616) (lf 134702591025331) (lf 134702591025331)) (lf 1585320401457348640) (lf 3195235)) (node (node (lf 9346855575561) (lf 1008922871206674504) (lf 9346855575561) (lf 9346855575561)) (node (lf 1466523) (lf 17181868148) (lf 1466523) (lf 1466523)) (lf 128108541542568) (lf 123154966773776)) (node (node (lf 101715094446217) (lf 738675561106538518) (lf 101715094446217) (lf 101715094446217)) (lf 98531217821732469624815622) (lf 7986896983) (lf 92369580261406)) (node (node (lf 8486285992611741450374) (lf 16510050422) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 103367511432038939215052822) (lf 3277077) (lf 14227767350)))) (node (node (node (node (lf 1204357) (lf 13690847308) (lf 1204357) (lf 1204357)) (node (lf 828755251310133384) (lf 1130531062973005892) (lf 828755251310133384) (lf 828755251310133384)) (lf 761931) (lf 3522863)) (node (node (lf 6198790635083801870468) (lf 9297969755648862617644) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 93696104730989123407855638) (lf 2097184) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 7047258149) (lf 3473789)) (node (node (lf 117108257235091) (lf 1130512367248523272) (lf 117108257235091) (lf 117108257235091)) (lf 4362592311) (lf 1135037413930401964) (lf 138548666662936)) (node (node (lf 999903581552459918) (lf 118757658394656) (lf 999903581552459918) (lf 999903581552459918)) (lf 1679437) (lf 1693418338057388088) (lf 112161460944936))) (node (node (node (lf 4630683653) (lf 16912449622) (lf 4630683653) (lf 4630683653)) (node (lf 846771849111306380) (lf 1130534362850115672) (lf 846771849111306380) (lf 846771849111306380)) (lf 9224371956932425629850) (lf 3260741)) (node (node (lf 112709673787531) (lf 1135002771931070510) (lf 112709673787531) (lf 112709673787531)) (node (lf 4362543129) (lf 127554355527716) (lf 4362543129) (lf 4362543129)) (lf 1892455) (lf 13691805772)) (node (node (lf 47830836371475) (lf 891797947766325260) (lf 47830836371475) (lf 47830836371475)) (lf 1441187619047702560) (lf 1657386792662171752) (lf 783709903817916440)) (node (node (lf 319523) (lf 891803996086911014) (lf 319523) (lf 319523)) (lf 15101173905) (lf 210014640652382) (lf 123156845821996))) (node (node (node (lf 2617319431) (lf 918821190502891550) (lf 2617319431) (lf 2617319431)) (node (lf 8781505959233624260750) (lf 140754334629998) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 6376054863) (lf 3473751)) (node (node (lf 96216999387275) (lf 123151745351734) (lf 96216999387275) (lf 96216999387275)) (node (lf 417835) (lf 127557845188696) (lf 417835) (lf 417835)) (lf 16577781959) (lf 94568939372588)) (node (node (lf 18143619768329) (lf 1130534357884059662) (lf 18143619768329) (lf 18143619768329)) (lf 1613893) (lf 139104664461493) (lf 918817892102406168)) (node (node (lf 8412526040113556504708) (lf 13288824902) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 9003002018649834406036) (lf 3482023) (lf 12080185396))) (node (node (node (lf 13356032135) (lf 783718699374067752) (lf 13356032135) (lf 13356032135)) (node (lf 101716973625493) (lf 9076842994153359736840) (lf 101716973625493) (lf 101716973625493)) (lf 17248821465) (lf 3285391)) (node (node (lf 9731956877) (lf 1135030259721961544) (lf 9731956877) (lf 9731956877)) (node (lf 2056347) (lf 8560181070686570725444) (lf 2056347) (lf 2056347)) (lf 15638233256) (lf 7084261372214724771856)) (node (node (lf 828746454143238280) (lf 828747553654112278) (lf 828746454143238280) (lf 828746454143238280)) (lf 126457193447558) (lf 2023666) (lf 10603642910)) (node (node (lf 22542605918217) (lf 1130511270958104632) (lf 22542605918217) (lf 22542605918217)) (lf 5973401685) (lf 3473695) (lf 16912449590)))) (node (node (node (node (lf 1204359) (lf 13691125836) (lf 1204359) (lf 1204359)) (node (lf 1400875) (lf 1130538759554515012) (lf 1400875) (lf 1400875)) (lf 1810643) (lf 3522871)) (node (node (lf 756688309946753158) (lf 8265060173910305767468) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 35737953558581) (lf 1098979471933243424) (lf 35737953558581) (lf 35737953558581)) (lf 7852564517) (lf 3408255)) (node (node (lf 117110136316053) (lf 1130534357481406472) (lf 117110136316053) (lf 117110136316053)) (lf 4228309039) (lf 7584211023) (lf 8264852997332330070040)) (node (node (lf 53328528793625) (lf 138004682096672) (lf 53328528793625) (lf 53328528793625)) (lf 13758931085) (lf 2056427) (lf 123156577386536))) (node (node (node (lf 11074084997) (lf 6420223629252828135454) (lf 11074084997) (lf 11074084997)) (node (lf 1062952877763625100) (lf 140754334449752) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 6241820749) (lf 3293511)) (node (node (lf 918813498284261508) (lf 9298167915131978907694) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 106115288703129) (lf 8560262117887677497380) (lf 106115288703129) (lf 106115288703129)) (lf 7449927751) (lf 704579)) (node (node (lf 87421443301523) (lf 1107970729880502284) (lf 87421443301523) (lf 87421443301523)) (lf 141300197728441) (lf 7986913395) (lf 7084360455804573614104)) (node (node (lf 29140078370853) (lf 1044926383417786406) (lf 29140078370853) (lf 29140078370853)) (lf 15034056848) (lf 1720439936224313406) (lf 11677384750))) (node (node (node (lf 2617434119) (lf 1134993975837900830) (lf 2617434119) (lf 2617434119)) (node (lf 16308936883) (lf 140754334695542) (lf 16308936883) (lf 16308936883)) (lf 6375989279) (lf 3473755)) (node (node (lf 96217938911367) (lf 123151745400886) (lf 96217938911367) (lf 96217938911367)) (node (lf 1548459) (lf 129757942218856) (lf 1548459) (lf 1548459)) (lf 7584161895) (lf 86871082516496)) (node (node (lf 31337759285257) (lf 747682760227078164) (lf 31337759285257) (lf 31337759285257)) (lf 97926681115941660810297348) (lf 1135041812513980596) (lf 83568655712280)) (node (node (lf 88859811120682653817520134) (lf 15570526312) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 65426915254343) (lf 3211529) (lf 12080300084))) (node (node (node (lf 79791760533807327459983364) (lf 92364211666984) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 6936804533563976614036) (lf 130851414065166) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 1990885) (lf 3482023)) (node (node (lf 1204243) (lf 9298167931624653324364) (lf 1204243) (lf 1204243)) (node (lf 4362575917) (lf 8560262136579375169606) (lf 4362575917) (lf 4362575917)) (lf 1941613) (lf 94568200896536)) (node (node (lf 253979) (lf 972862741730230294) (lf 253979) (lf 253979)) (lf 40136939708425) (lf 7986913385) (lf 10603839518)) (node (node (lf 31338833158153) (lf 1130531062167699512) (lf 31338833158153) (lf 31338833158153)) (lf 5973401673) (lf 3178789) (lf 116561118134336)))) (node (node (node (node (lf 872488965) (lf 15033172046) (lf 872488965) (lf 872488965)) (node (lf 11611234443) (lf 1044943975603830854) (lf 11611234443) (lf 11611234443)) (lf 1827019) (lf 3350935)) (node (node (lf 11476787339) (lf 95662746550318) (lf 11476787339) (lf 11476787339)) (node (lf 35737953558569) (lf 1044942872669356064) (lf 35737953558569) (lf 35737953558569)) (lf 15638241477) (lf 3539327)) (node (node (lf 954862087250813074) (lf 698136016963354636) (lf 954862087250813074) (lf 954862087250813074)) (lf 516143) (lf 7449731119) (lf 756688305114120216)) (node (node (lf 35736342700049) (lf 882795697320525860) (lf 35736342700049) (lf 35736342700049)) (lf 61028197556295) (lf 1711436585662906428) (lf 98967589650476))) (node (node (node (lf 13221601413) (lf 9297915704756752678942) (lf 13221601413) (lf 13221601413)) (node (lf 11142328842320922066958) (lf 1130538761970434152) (lf 11142328842320922066958) (lf 11142328842320922066958)) (lf 14832804045) (lf 3359055)) (node (node (lf 1171471) (lf 1135006070465953844) (lf 1171471) (lf 1171471)) (node (lf 105565532881048) (lf 8781713119864653971494) (lf 105565532881048) (lf 105565532881048)) (lf 6912794663) (lf 1597552)) (node (node (lf 86871620378770) (lf 1130494775464869902) (lf 86871620378770) (lf 86871620378770)) (lf 140750441906360) (lf 16309182643) (lf 83570400346136)) (node (node (lf 99517413531813) (lf 1130537658029604902) (lf 99517413531813) (lf 99517413531813)) (lf 1744981) (lf 141304157438144) (lf 11677581358))) (node (node (node (lf 10134560903) (lf 1008893184392675358) (lf 10134560903) (lf 10134560903)) (node (lf 64325255864357) (lf 882780298318970888) (lf 64325255864357) (lf 64325255864357)) (lf 1843297) (lf 3473761)) (node (node (lf 783713206245908618) (lf 105560633098304) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 1564843) (lf 135255768875116) (lf 1564843) (lf 1564843)) (lf 62129453998121) (lf 9664118800)) (node (node (lf 119307280507029) (lf 891797948303196180) (lf 119307280507029) (lf 119307280507029)) (lf 1026937276495052932) (lf 2023543) (lf 954846689658306584)) (node (node (lf 127004935774343) (lf 15973179502) (lf 127004935774343) (lf 127004935774343)) (lf 47834326425623) (lf 3244301) (lf 12885426230))) (node (node (node (lf 79791760605869320014209028) (lf 954855485617012776) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 9002857884217955877012) (lf 11140382752) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 1990887) (lf 3449251)) (node (node (lf 12013723795) (lf 1135030259722092640) (lf 12013723795) (lf 12013723795)) (node (lf 8389107757) (lf 8781713137456840015942) (lf 8389107757) (lf 8389107757)) (lf 68726792233005) (lf 105563317338136)) (node (node (lf 1302559) (lf 1071941933532561430) (lf 1302559) (lf 1302559)) (lf 57730333745221) (lf 7986815033) (lf 10604118046)) (node (node (lf 101716168335525) (lf 1107986671322202139) (lf 101716168335525) (lf 101716168335525)) (lf 6510288921) (lf 3227943) (lf 138551351017536))))))
set_option maxRecDepth 524288 in
private def p17153 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x2d221cbc39706b908de09b801a846708cc16b823697cf018c333c4cb16fd1816252866683d306cc26681e8840701841018bf886ab187c30240a583e62f9a015c02b014a0d525cbc44b172d07960d984d103c92fe60d98bf886af0d041ab41d7835e075a5f3c1af096a2f9a5eec1af111e08ec5ee4bfd81ce01e20f5c06b036607aa5dbc4a3176d2fee0348b7e97f313440f44bf789a215aa5fac4f30b461422315c62b00f52fce30284710c3e19a25f8c06d17112fbe21f83ce86df13141a5836e8bc71a0c2f1413580a2052c07c828907c204d45ef4bed82d200d404a4be1893e0f245f04beb81f205341e1802f0211223e25b83a706c90f560d9888e87a30f4420b83d486bf0d241af4be98986139a554caa909d52f9e14181d68ccf0d24333407f835e01fa5f2c4810906006a5edc343051219ec5ef8bdb0c6d199e01f839b06b912ee02884ba897b1a143338470850b06cc0f4407f897a0a1203ec4f30a19000603e800100fd2f8e1a0802506ad2f861a48be0975f2ebc2844bb78a72168c2aa422384460bc2315cbb70c552f86021835e97bf06bc25f81d69507131c5414bdd8c6e2f6c0ea44bb868612ec1eb836697b719643014bd98a162ebe242855497330d0424a83c106ad2dd60378b7c895312a41e38bae85ab0a2416a467b89760f841b345d98cb21762337c1630bd3017c04a436f80c60dba16ac1af05a9179633d85e486d7003c005813c85ab12d402b81d685030d2c1b54135826a180433785e884fb0a0416a827c911f01bc5ba455d893e13920a1c2f905ea0bdc447413f8286005c09f4559862611345cc45138aba11dc2ac450f8a2611d428746078cee181a5ebc219048115ce25681ce83770fec3834029835a00a411481ba8adf15bc23f857297ab141c2dd41eb89a207aa5e7c323170516ae2d58bce8c3b1a7c16886290c392f4e1478bd18d32185633f8614979f1c2c0c9877c979b11cc291433f867e06940d086fe979705f405b4bc9848a149a5dac05117692f1e2608520850b0a140eb4bc586460ce25e1c4bf06cb0d0c1b24bc18996148233cc66f0cf12efe16c82eb045d2ef60d984cd090d2eee29485d4977308e429345f980f217e45dbc6850bad2ed61a18365176701e431ac6350d0617525d8c21d04892ebe1a4803906bd14f624385950a7a10ba5d6c311065519f6346858d0b9b173433e4bab86820d525d4c6830c692e9e0d681ba974b1fc43b981950e012666122852493231304272453b8b2a14ea4c7c999131e15f44c8453b8a7610ba05ec5510b5102e605c800d01792e665cc8464974705dc18c812703052e860bb831d019206125c7c311171d2e7e2b085ae973b0bfc27f85a09737119c5ccc32f164f19843318624831b05e40c645ed887613e459345c787ca19342f645ab8342066c379433f8e16067c3fd4123888616aa08fc11f001e048a19ec1b1006e12ac13882070399026619f82d30679025e04c800b012d171600485c70b890dc60368370972f119c5cac5b517272c6c32d43718696133c1b84a83836608140f44a7f80a203ac53f8a829723123c0dd4a7f81d6013c0248b7d14fd127624e84e6971f0be419746198cde18624a7c3490362011400d494d929e25342174b8d895a01141ae46318cb218c25c5c6850bf115c629c8570971313145bf40a182fa02821b6c34b06d92e1626982468bd72e142f54b338a2a092a2f7c5cf0bdd190e5998642970f13cc290413b836607aa07dc0fb02752e1634a865a821f043c08a801a970708741254b81887e0f325bfc34b06e12dce5b9846696fb0d2c269837096f706cc26981ea8bbf19ec2ef463f8d2a18fa2f3c66f0bcd2de62c985aa96ef1a143154b7589a607a2324c6950c91173e2e7864296e72c9432e46518cc61942326c5cd0c992dc6221839c96df0c0c5a640db82f205f406d4b6d8a8e0bf42cf4b6b8ac2201a557c4dd036e2aba5b4c29506712d9e349853096cb08741234aa988ee15b2552cb5f100513be27785830b0a2a4a277ca950b0e2a92276c4ed08e613ba553ca97154e16245544b6388fe12142904b6188e611d4290468988aa2ca2339c4c90ad9172e34484fb0b9619cc29a4b5f8a2e2d6429986938d261a543384b5d898213b233ac5cf0ce92d6e58d868696b3115428b85ae96af0c0c19c4b5586062d4e15d8338962b0adc58a4b5186562d3e162828e96972d2c1964b4d843a08d25a5cb0f0b692c4e28b8b129693164c18585070b592d1e26e8532968b0c3c59c4b43837e0c1c1174b4187720f9259fc26516752cf617c880c9677087418382f08c472c9431145d385fe13ec29886710ce6174c2e5863f0d1216842058b18967309441474b37822e05ca2fec49d09c914a634185fc8a4f149c23e8528963f132429440e181862c7a06fc0df002a0382313c69f065617462e886268c1f174430745b18a32158c2d84b358a2e11542b185ae966719dc34d4b318b6a2cbe1208b2d8d36182e33b860a965711642da4b298a2e16d2304c2410ce21a54304418f82f2063a593c5310b4219cc592c68b0d112c8e3108b218d2a17aa58fc45702ee145c19085b5030a2c7634e85f18cc617c258dc6950d252c6620783ac962f0ad458ac30106712c4e18a84550b6a2c461978b0f8d261a5431043338892119a198c33305860cc2235c51b0a6511a6235840b08d1) (q (ReplayFast.packedGroup 6 0x158c2d986990c2a318463587cf053a09440e0828d09aa0744109808d0dc531ae0df8c6518d3168c11841c18606202c21c8b5706720b7c3f087bb0a32116419085630b661a6c33a81c118c131960df8278838314bc27b8231037e07043e7829d158e26445624c6189da31843c644398fc22d3c15d829510160a2c632843898cf0c0c6184c6588b20c843c684dd0ac616cc34c85cd0b16150c5a483b097a32f44146443985162d3c21c82b70fc231944064439901a10e43f08c6588b230ac34b8b25101210d45b687ce88731f84406830306720b7422c83211856158c34b8699164a18542e6843918ca202421a8805022e09ec13b8543037e167c3c682c50546316e0e9828c88730c0c19c82df0a8a10e42cd84f7046206fc40483fb0b1a0a8c3c64c5983362022145c28b1015232e128856303a60a3430a869918550a2e1818b4f119602643f08295056e0aec61887cf0f1a1eec128828a91971164190880b18b216d42d985170ac6232a62cc5b9169e316415b880b05760a5434c85cd101a1f843e7878d0ac6151c62d48eb8d321854190856304a20a3c09988ea98b3202c5ab84590642316445585b498b3319428c8c5898cb2d5c3dd4c598b7231644064c6189ba0a8c5624c5f870e0eb262ccc610d2e2c941818c5906720b7462f8c63875e200262cc69b0c161a5c59283210606316437180c10482085c19c823505ba13dc62e4c618d2e2c945ab830306720b7462f8801016a1a742f8869b0c16116419086e30fc203040c382430506149c5634c5d8b42167421c85430a8e317262cc2c718b21b8a62fc43b09f22db42cd85430a8a317640287cf022e09ea145c459064214640e985b50d321a6c30a860b051606041214c5b89ba162a62cc0c10481315e28c8b669157146428b88aa969f2d3c3804c4f8d2219142314b4f828e065c6278c51169e2e92629c0b504692d3e5a783af10112d3e40088091016314c22c83210b6a1a5c34c869d164a18542f88c57013216e440687e1087613e409382a50ac62d3c2d04c5786420a5462b85b9101a10ec27c85a1058a1f840938563051d315e22c832118621eec3f08127030e3156064880298a7145c40148e38192238a5b3cb670b6931460c986e2989f0c0c5d24c338ad209446194c4d860a30c2613c327184d312e22a8c49870e30f2623c4f70469311628f85b4988711f42724c418d2e30fe5928b6c987b16d432183ac987710e42a2859e9873158c5864c378b1a30d62e68698986718742db4c3186460cea57cc3f715f130be2b485b2985b1154615c31b1853158c2d94c2781a6198a612c2bb0131308e069824a8c1f183c3234c218b9a1a3260fc4ff1069307604680f48ca3194434e4a7b89560722532c34d085d03f602080fc94b701040e34a59894207220f3c1c9038e11cc00581e680b329ec52d805b00b2296252dca7b14ca015c52d4a7b809a013c0288a7a973312844c8411b897e075207ec0fd023529fe03d8a7f00012a9e03486668c5718ac5cc4413878a2a9a1c4cb77009e06bc012848d0b8a0d5c5d58389086e0eb42e78412983705ac08f435f895a0d7a102c20509d9306602084ab04ea07325fec02500f511d624284750ab5012e00f804b17f90d7e022835e8c7b123431e4c17895a0e5a60ac49f072f00fc1cb463d86ae2eac21b83b9072618f4209449784de073212fc25f092d304e2628bfa977712e400f80e71775125e24b81bc977708ec03c8bbb03a930460f684ec89d713142754c0f898e139a31ac63500ed303625581cc981711cc5bf4c09860e2d32603c05f02c20252602c323162d300e1e18356980312b40e64bff86060ce416f823497bf12b40e54bdd806e071a07cc02f068203e40048bea97b712d40fa81d484bb175c2ea8b8b0a5206f45d381d503ae0bec12e8219062e0b44309c613051d2f66268857090bb06041f0885c973f0ffc1f98760972313045a2c49b09cd029602b80a4955304440824aa7892a0d5a3a6c32503111a562618aa88d1722c4099889e8317116c0c5468580c60db2341c1950e0919fe1f983ff0e9919ee24684e28cef126c272466996c619ca331c45b031d00262f380088ab306742ac402b868200aa330c4b717b913be2778aa6872f0d241cb465980b62f6a32bc3430cf519560d68b90817b164c05e465388a22e7a0c2c177030906f60d681bc86a70d041a94629852e2d120c3c177030d060e0bb818283b306bc0ec436786860d9a0eac1af03a90da61a183688c2f18a430b46458cc6198230fc6630c89176e30f85da8c6f196431b463d8cee18f2308c67f0c21172634585c885a31a2c168463b8d1618ea30dc6950c35177634285dc8b871a0c2e144718cd211c2209c6570825186e32984128b93195420942d18c360b42004c5c90011170e2e18008911f168c2518bd880ab0154447457380b62f7a25dc37b0975124e0d885728053124c0144bc380b62f0a091c59302452e8622b8ba096af0c8c5ab45a980da0db22a0c06d16fd04160bd8104871b16542a041e78366079a1a6c34d0719073e0d881ce839b06c40e641c9836207220e5c1b10395078e0d981e28b4f164c2d442598b26169a0dac1b504b1071e0d881c6831705e40c5419182f206420c4c179031116b62c985ac86bb0d241ae435b86920d6a541c06b15052dee0378b7a971b0d245c64b498886) (ReplayFast.packedGroup 6 0xddc5dd86ae826b19dc0034029800e126c02280390086266c4848029026a1392066c4b9013608ec0ea85ff0bca03341d38b7f139d04d64ac8909098e131426189a3139e279c09a896b02f605e40a2415982f207044c4402983da07bc60789a2800f120c00389cb008a00e44cd8909005207b40fd81ef13ae268c24f8c0e80530b6417582350906276c495800713960564022804312b200e400e81c313ae266c01485fb0bb208a448481f701ce273c1be87a481cf15045fd80e683ef275c4cd80290bee14a448484af03ee0df44e784d3099e268c4f3804f0ac6075a0fbc99b121205ec0bc85df069d070e022899b13b624ac01485fb0bb217dc294804312b200e4484801d02f2070c2ae89cf098e130c02889a313ce04d403f896b138e05941b541c397e2304c073c96b1282039c3654159807224244e9815906f60e140e1415980722424021895913a60564022899b045200741a781ed03f607dc0f789d7138e268c5fc8a8313ce25ac1ed87ac869f1b0c01440079256276c24182d905d608d4216841b069e12441c8839d11a208a44cd804112b200dc484834f003a106c214800709d62eac31985db0c5a072425589e307a60f14408462d8082256401b8909003a05ec0bc81ed14fe177e0a3814b027a25aa275c38306ee070e36789d6800f00dc48481c3038a001c1c1837713ae13ac4e74007806e242400e8bab0c5a18cc2ef85db11c2001c053c0eb1311001e03b8007014d23860208959006e24240aa898891a3106c216834f073a24ac4ed839105b20bac11a87a68d9f2e244e746cb809a052c03a46c38bf6176453f46c18942139206cc17d02f20362357c0e31281120e16c82eb046a10b40bd841b02fa05e44ed892b0d5e266c11486cb073a0d2400d81b309061b044d186c303da2dfc01489cf0bee12fc02d852903aa08e407186cf01922502361c1b31346120c23d86c303e213a44eb46cb933608a40bd817d0d960e444e58349003611ec1ae46af9256276c216817b083605f40d8894f00360e744e583910d5d22fe0bd817d039606c423c801a8d9b0c4c19646cb82f605f436586cd003522be07880da81b303c406c40bd88820c2405e46e383461b42126c27504990e4e21983928d1f112c1d78b9308c9093625581ce8493093416f82488d1b10cc6278b9c8b3b06041f242f388a61b8a0e0c2f30ee607042ce46118a2e2c322cec80b0fe21e9417b8c750b39181e27d8b4e8b3b0c4c195862116361a24401422b8a8e0bfc27d859d0d1a1a3c308860704550bce179880a915710f463f489d886a2db243ec32316a514d618285b90675061e22c83210ad2061a179cb2f0ee6070417987a4866f019c0f142f385e60cdc6188c2510fa14d418c831d113921f6305869b11c114d661888ab1862149c2768b0b09ba21b443e82190192090219bc2f3066e320c2dc869b0cea1a5c592853509f60bfc145878d05760ce416e8c5c8a6b22fc29a88ae917f23446428bc5117e0a5447548e1915622b2179c2f3060a0c0440684fb0f9e151c19084590b3a1a1c58d8b6b0b6522b61908b2a8a6b116419082190a3216d434d860b0482032447243378a6a22b415d833709da1e3426e8adc915b0c14338c5bb013114d63d2853509ee13ec27e8671052a0aec3f08319115a11343c68801101a137422185ad0a86162a456c31911c223bc441844309ba16b42a18c708ce32f1433888ad063a086422c85190b6a1a6c30588e3048119c62268bc50f760c7410c85190b6a1a6c3058c55048114d664482bb0fc20c64404878d09ba14d43388b1b185132265e287bb063a20242268c56990f0324307c2410c1e0eb2642c323162931fe2dc8b7898c710ec2d04c518ac6094430e85b281f701ac07d4b2f90161dcc0e0832118fe1e94628880d060a16e4618880311561eec344821901922cba628cc7f18a20bfc27d8c830d2e2c942d0843b18c5320e2008802830f04cc2db8b1d030d2cce05f8b3284c7098c1204c81894e072263fc701032e2022628cc510e01098e2f8860c845706dc11582cf04c5148e264852298c310c41fd846298b3072425584a70b5930a62258c28974b10ec5ce4393870e0e4a5a7c3150a2e11545b34b29824a0f92562c45118b12b0e2b083150b6507060e08772954b19441f243af889630aa0e0c1c1075e1fc2371c32118b110e60588ac4886f2c6c200c45706422ca21d7c3af03822e9421c8b4f0802202c63a8ac30b0615e455244018a860c4c0bb8401100e201422983b90a8a20345a48801086e15842d986970b920e1c401443983321b8c0e08ba5075e31843e78c75087131f626384e4959314642da4ac5815a006a21ccac9158a023421c4c79837e083a63ac2a10fc131861538c60958b1e3440584ed09ba2b121d7c1c1169e31d43f08c79075d31ee22c8c2a98f30a5416283191006115c1958621163630a2637c6230b410ebe3f0829518de0ebc400880b10060e1c22b83190ac6145c2d986990d3618542e7828f03020eb2637cc6f18e931de349852c98eb07043f84c7380ce092a638c4590b17158c2d98c350b1531be0cc86e298db03cc11a4c6185ea0c4c401845710160cac3108b1b165131662b085b2969f1fc40ce8808887306fc10a820f098e17f2145c4dd0a6907061458c59060610e4145880b06720b7c16e80990b7611641908b4f0fc2))) (q (q (ReplayFast.packedGroup 6 0x7b407d8149000e019c03589cf128201dc1d389df029713345c340fb93ae07ec4cd402b8056242203bcc1103da0f544b589cf13ae03ec0fd84b313360d9425381490c72001c074892b0bb6002c00f80770452052c4ac414f89362fa20a4c03d0291053617582e103ca31cc5fc4145832e207a044c925029e248a015c089138e05140a6808101120b84015805d0016262416c833912d625040bc818102a20dbc07441518dde0a7c376414d828a018c02e815105c20bac0308245011200ac0bc814d12de25144d389f1081227e20a6c145131205e40e082e101120b6419c805d090605344a0415185c2051402e82eb00c22f220a6c14500c600ac4c48179139e25ac1b1818102a21c520a4c4a7045a072a0a2c00703da1262015c98903da05ec0be805f000e00cc1a78145005606cc13f801b069617a40bc816306b9051602f80070066052406c8144811307b40bc808902da0dac0a681b317f209fc1308b7d06b607044c7436f87322f2a130c49b181d05360a6836f06d605341a58261005505361b5808903da0f140a6808701b22d120a6c14d01250f16044898902da05e40e0803906b50dae044816102da07b40bc805d00c2018c040836b13120f140e0436b85d60b840bc849b17222fa4127836b07b626144e0893d135e26ec1f0c3a710b90f6e1f08947144e288c50d823b05120f6c45043e1884610b420d842902f212ec5248995129a0a241f0818110a512ee0bc8409129625441ec82891142147c46a440984760e9c345884286d70bac170824f12ee24e44b4897312fe260c1eb823b06d50226044840900be25aa204c1ed000e00cc079808e869f08b41a740898112070e005814d8066001a0a4c17b02fa070a07cc2d90836143c28684a30b4d00ae4eb802b134502260f6803909d603cc003806100c603e425381cd04de022207cc1ed09da05e44c481c113ae268c264837509cd022627580f3000e018c03080f1007207b420d8429094e0cf40e683d301f225640bc8409131211bc0a4808912a503e60038049097606bc4e9825b029a251c502895f125e026c07c414d82f205344ae895506e607020a6c3d9029a1c22275c1ed012d139e50f81f1134113264cf81f1141912ee214841b079a26cc4d789ab12ae0f641e1814d0ebd129611c852903a912660798033012500c624c80310bf22e9a130c17b02fa098224fc26f079d122606c8b7e890705e43fa86830eed11ee22c8184886f122c0fa84e287ab275c1be89ce878b00e4031809702da0d6a1c8c9a303ea275a084c45918f62c745d14009801204221b5c3a7116103a64c48007125603ac074890900ba25021aec1c106b70d741ad837506fe286a1aeca05141a0de4504435b86b6287a0e1c47908f6006a01cc4a50072070a1adc37314550d3e01b88be84ff05ec0be83490072006a130c1b1006e006a12fc2b9041d093600f80251259080e19984370cb507e624d8c430a1907de011801f124d06f6020824c82d701445d984ba828b07b4273413d85d60b840be817901c62e145fd40758bae01d209ac0e301e9047e2648b8681cf13cc25283950a19033606684cd09922702066ca4909a226ea014c029170e290a014c4a3005229245fa8a548053128c29c8bb7149a2714008c4f31779001e01489d70022001c2c489c6805707c44cd40078052275c0038011005605641bf804383de272a015c0110052275c00383eb05d60b6420d84290afa279c2c189e313d6128c29c85a3176e155c08c8271079a08bc1ac850e802300a44eb892b13a60334008802b139e010c4848039014f07dc4e5404383da00740fd81fd06fa07d4028899b138e268c0208bf912b2279c021814702ca26244b580eb0c6a195a021c051003a05e4053836b12d6195c0a586348057004401489d70056010c484402b8022033401489d7006e266c0f8802a808707d4015cb7d1345004601489d7019a004c008801d13a624ac00382eb05b20564015890907060df44e589cf008a010c1ca822f133625641ad8145037a17ec2ec80e7011711f4286402b806a25644c488af128203a4015808b010e1b62015c179005625ac0a4808983021bca015c17b02f204f2009c48d091e272c022899a8023033400e80110026274c01489d71256001c17582d902fa05e42448473094a129c25189cb045e278c09a81f91212011c1c1802b077e043c1ab86330bb6029c03c804f009a022207dc051009e273c1ea89a28057275c4848383133603ec01585fb037a097c12d8c1b138d00ae2ec8631005601e4028804d139e15044b5402b80561e0a07dc909133605e410a821102d603ec08f896b04b606f42fd85d914fe053c4c441f993c6266c4e582d908360b9c214803512b20f4c13f83c504c21f5209ac99b13c607e40fd81f1138e24244d18203026908a60f681fd03f6271c24b899a819b00a44eb800703de272c0be817b019a006c1a589cf03ef0dd40ac40cd800e07bc4e580d90052275c49581b10366266c4d181f102b20dd44e785410cce2fec4c4896b13be25040748057019907be25281c3872a0d720a2c3c9078e256413089e2826b15dc4f34029805204d406cc17b02fa2f92014cc11005102264b580fb134500a601489cb12560bac17081350982131c26289df1346091c4e78145121203644c4894109da03a411d80890db5051602d817d02f2) (ReplayFast.packedGroup 6 0x63c04e80dc83ef0ab4150887883cb0b9416b827881ab035400d41d7821a006a0eac4fb112d070e5d0831d04c506ce12b82f0835b03040c24163860e058a06ec18d031e019406e417d80c2078a0bac21d060e000459f822e82d70b3c11e41638462056613282f0829b0eec1e5414b8ba20cb209ec5d1065d04c60998453030504be27c8c62825313745554123843a08c208dc31f18ad03fe18d858a81f712d421b40f9863e2b22025c4470095001e0c9800681d3069437140e7855208aa06dc30718c900be0178c0281b303fc0a040cd87fa19fa042c459010901f618d807c80b7016c08d40cb864a198a05cc04517bd02de18288aa814f0114249409b8866119a044cb8d0c0a08ba042c3210b6501fe18481170aa209ea03ec451185d01e622c8b211636060c14385b280ef171c0c1402785be0b4c11840098136009c004407388a604a40c1405588ca2e4c2d9404b87da2d02021c40d08160c542b08aa50b6500ee0c781c08067141c091403185260b24148402b89462eba00ec5a3002711bc2dd4007832e1b9a000c001000e018c0e184888003000448440078002242400389db0072029c4e7400793ae276c24d8c7d13b6126c4c889db0936000401582eb05c2091c48489cf1346004c00e800700660364272401d939e016c4ef817900ba017c4a0808912d60e9c11d8603108621bc31b808506d204a43964013896e12fc4dd400193b6007400089cf02b20ddc02140018002004c4ed4029833a1bca00ec9db0002002c003849b073219dc23e850d01620e641d94013898a19da000c9db0002004c30281628027275c000801313b618144e54013800200ac4ed817d0026002c024839906de02ec0728225045a00a2009c01d002600044ed803105d60b8403b807d048900c600e801306960004039802b05d60b8412389a313be013c018803d042204f4025886c8063276c1cc802b02f605f41b7801b017603940d88225005300c44cd401d80260004037866700de0bac170807d04962dea009c00113b600a4279802b13b605f44e78051003a015403c85d716ee2e2c03f8399017600fc01d8013139625641ab8413077e278c44780f880ff00ac4ed8225045a19544cd405582fa015200ec05113b605f4072807f003a009405b839b139501fe07289db06de039425980a3005605d401f803d0026272c4cd807f0172089432a85f70bf62ea4318836506ce2eac1c3844f0c7901fe1cc89da805300044ed802901ca273c4ef805106de007425980a30056276c0ba803f007a272c4cd83990172089432a85f70bf62ea4318836506ce0e8c1cf863c805300a4000802b13b605f403f80e700ab007402a407f80ce01f607780da8053000401582eb05c2091c4d1804f139e277c33080291281015601280231396266c1cd822d017500a60bc80ef01bd0006003800100ce268c000802901f60f544eb8055003e24aa02ac4b5000e012400580e90056276c03c85d50bb214a43368bdb00aa273c5da851b03de19ec4e54055800e012401584b501d201e42ea852903ae2ea42eb8065017e002c4ed8175144625fc1a18bb506ce113c1ef813103de0e24508402981f60f5400089db09e6001c032806701f60124074802b00aa00a449789af12e6007c03c85d50a522f6c16a82390a46289a014c02b01d2001c02480fb0002019c03289db09e60154005807d023e00a203ec4b3017e00ac00f8079176a175c2ea8529175201f44b48bb917b501f62598367089e0d0c4ed84f30a2a00ac0ba865707be01f45ed8573047204c4291838903de285203ec51513b603345c34055943e24cc4db897b003e12fc32c8079147a17542528522805324cc4918929126e0df432c400181f6273c03e80fb000e012400580e90056275c1be84b300aa01ac000801f00f22ed42eb85d516ee2ea44a0800700d6276c1d38029029625fa014c0490cae00a40e880cd0016276c0f78b87142100a60e880cd13b6129c005801905ce10a42468bab06ae0e3c1df802900fe07fc0e6827101960e340088a48819719a40a64029819a276c2c2802880ff2e1c4fc400189660df401589db02ea247c00085d70baa2ddc5d4836506ce0e841d281ef049a18f44964055800e002c4ed805503de093202ac94106fa001c02480e9005601e42ea8ba90a520b84175824500e601c44ed817900aa277c4d184f30a4604fc4f3816b00fe274c0b289c680fb03ec00382eb05c20f544e7807d0472091403581db13ae0d0c0748007009200ac0fb80790baa178c5d484b306ce06b449d892712ce026c065812f02661b142e141ad81d2001c024802b00f217545d484b306ce0d0c2f185d7035a2504495896b0136171409780ca80fb07dc07d80e9005601f4073c3d5139e25044eb89df09620e9c5da407d81f607dc5df8007009203a401589db09e6039c1ea89d7139601e424685d716ee2eac292838f08e601f207dc00700de03ec170806905d60914005802b13b601dc0f789a313be07dc003804901d2022430185d900f2058e4eb83831395022625c81d5009708ec4a040018002012c04440fb93ae24ac0038069128201bc4d180490056276c0b18bbb01f6277a0b1c3830292272a0a8cb730b4105261ca8b8c81f70b84003806905d601bc12289db00ef13cc26585248057276c0f68c1100560e4407d8149000e01bc608802b0722)) (q (ReplayFast.packedGroup 6 0x2592426c5950b2612fa41dc4ad03fe20ea421c59517ed20ee2c2875e900316541cd478b891a0e0c5f146e78b06287236bc0a703df011417682db03dd1b062ca85930dad12b625686c1002716542c980130dae2792009c5930b06275400989ec8daf09c425f44ad8d8208244ec43978b2e0bb417184cb154e26620f7cc1703de08d20a4c4ad02920e5c49a414985da0b6c051814904691b06360820704251b0622982070d82130c36b85bd0dce23342b08a568dcf158c52b46d78362128401086d706be27441bd85bd008a0bb416d82e9146e2f841e381ef182a09ec11a80a688a7081c48540218b2e16541a58452803f007c01089208d0712b42ca85930dcd11fe2c985770d0627f41e3847e8ebf16f450146ef8b26004c34146ed8af6160451d8a2d0dcf0f1c2aa46e38b2e2f02365c38317f915d61a585970b2a06c424384ab0dc615d436546e38b2a15d451f46db945a0df448846d98ac2228236bc5bd145228641bb891c8b7b0b6c1718593067216f2367c9f506f227ca365c58514a119e633c8600832b00a4385877d032a1fea362ca030afe295a361c37513a11abe01c82348d171a2c1ba837914151a2e50e837f140d1a062c48a1c840f081c10589d8840f081c340459b8a8613dc2cd46838afe15f44fa4681939215fc2b789e88cff165c2ca81b1069212b4243467b8afe292a33bca21141e0ddc4894657860a195a338c519172d19a6189844d1735070e06481c282a30bfc27d81508ccf06340e0449188b60c940c64357804a12441ab442584e21092330c44d08ce2e4c0424659816a08ca32bc5b90b4d164612884828547137415185908cab0adc338463d8cea197a31ccb2708d118de22f83b48a9b0a9c2c545038a0615342d6432d85ea0cb231ac45f0c3b170401943e78432187407c42eb888e0fcc23242d98ac20f9a142c1c70392002c239828482170c7c085425d85d6000427b82d9046900b6016825c8c670c6c6194631863631420a8c43502a1181630287668c5b112c5ca84648c0b065c37a417b85f205ea00ac015001602ea269c4d3090d180e18485ac84f30b7416982788bff112c18a8b9a8bf70c545cb45f9886a2032003c45f000d177e1de85de8bef17dc579837715ed17de1be838315d90e8e17c83a28bdf0ff440045eb87fa1eea2f1c5e30db116ae21984311021001e2d5800708be16ac36b4007800e1b422f4c5630fd117961f983fb10c10da618383688bc7066c3b3405588960152059c0b30035177e12a8aa88bab17540ce85db87e61fe22eac3f30ef5171e21a84331031170e3c5819d0ecd16de21a84311051075e3f9819d0ee900a601481d70ee200a60d1802883af065c37f4035806a075c04a45b18b620ab41508838867f044c02341bb87fe06ea135c063006e024a0acc26b02b103a622f80e9067e1b8223fc47f08e6155212fc1bf04bd0616226831308ce17ac0c245b190760a8c426458b862a189c562423d843208f22b9c1b71569155e07c8b5b025d153e5ad85a08a7b094416844bf8956155a0bec4a7039d031622a80c5097d05ae0e982a302d6316a0b7c1e302fa01ac0b745398c4e01f2294c4550a2e3122292cc350b1d08fe596823e886f086421b452382660b2a14cc299063e232a27fc1f515790f1618d83c489d717bc62f44e785f21682264c4cf0a79049e30a812685a3086417d82d0824f158c128829b024d12fe28f8c5e80e70c840398ac487bf2c9409741d583aa23dc44d84fd11fd07561ef84f903a90f7e1ef889880670c2c01944bb86160bc225cc45510bd12de18a8b4a846f2c8458d823688fb0bd423e44b38a4e29da1e2c45107891296207840b1879126e17e812e8927145c4594489864a2d4a241c12b05950cee1928303067511f618a832c88f72c6c5624453898a121a196c2a7065910de18b851908a230ca165c31b0ad22f4c03e42438942073211fc243059608fa11bc321046d04c618c8130885b0114600408f801e005c0474429846a08c4212c03d18190d3e2b1834e88470c54344441b8612154422085ac882f158c5af43a5874a00dc13b441386022f121efc4ff11e90f6e30b8680838b071413e43d580d609221d2c277074a072a1e2c5690b6d088e2cb8222877707a40358244836716540d941e9849607a412243ab8ca20f8a1d3c2f7065d0e9613b84ab04f5070e10c81c280e71a742f8807287470c541974241863e1464120439b899e15b20e1c51b03850e461928b14871b109c20c83cc8713170405e407788a601da1b7c5c116f10dae22a8c3c86d30b94134823086cb158c546435d8b260c1c0b18231083609c42d6435b862e16c212cc3070a9e141412c434f8ac22362164c32105910b9e2dd833a85c3242c4e481fd13b1060e229832100fa04cc0c142d5863e2b120a5c31d0295050602f8140859308741228b65017e1454164847a859f2b4c567852b15a1052e28c814b05932c744564127824e0a3a154c12b0ad200c214fc2f70f5d0a4e5a7881e852314642938a8a84ff17045474265837e08ca131c4c1090d09861848c6a82171154622403f807e0f32083c165031900160858005020d060e58e8182849b105c212839c846f22b4599847a835b16fc547414b88b206b203cc079029508ae09c823684530d8c1d5417b964a168206bc17b04aa2cea06ac0d701a907ee15087ea813b) (ReplayFast.packedGroup 6 0x17e1918bb080a717dc1bd838507022bba028c327031d01360cb870c809313cc27a824a807311cc045403582c20502017c2ff09f610d42d0402181320ce418285ba803f13cc5e68508803b007444484db1105007626e84e111d9006621e8656800b01440318004802727444f483d713a9001601081530026007400c802f000a243c4f9801f0d0100162cb8004805f165c0178005800a2f0448b4005800a014421082e304d62f9c078803b132d00be3608019121e2894373801f800a014421082e300be199c4c6401d8042004c00e86c10dc6291452780090b0628ba00ec0130dc61354002805113f607f400e8541130221d41438574803b133c33d4013803a122c26a800500a213c429584b1003e008400989cd121627241708341005e138c33685d9009a25b43638371110212f42b389e8805f12c4295848b000a19ac27180fb03fa2dd44d440218032274200fc0190d0a274200ec01913a200844ec834b0b2e10ac1778421083206c44ee84a7099227a401c89ed0afa014a00cc03507d60064024801f006a0fac00e800500a210642138a0f005e0f2c51d83c110fd00be01a83eb0031007e00e801f006a0fac00c8a3b0af215bc51f401f803e00d41f585950b0615f400c891914a207d45fb89be803f00d41f58019006a0fac00e8419084e0f2c0248a0f1476007c2c389f6803f0f0424a80050b26007c4b1802f0c5e179c037897d07b22fac2a388fa80df00dc0288c06809301bc4f2401f80a201041378049094e007c52d406f8b0600d2036c39f0c350186333898a806b018401a856f0012295a030c0350ade28ca024c03704de059c0478120803312ac00c4035809200d403080538aee002402940618072012202fc0370cdd00d600e8a410abe00d436086c48083010424b40538d8228c2024c01d145a002452040398abe1bbc3624035948215dc529401980a216542c98c190031007e17682db18d900661c68554800b0074002400988de164c2dd40058032002402480510cee244c51080b9085a2e341af837b044a096c1c783bf0db6305c1e4893512c6007c4c980eb02aa02ac00285e70bc10066004801906fa0dd4037401980920024487838300da281a004c04900a20bb416d80370012006412181c7085a0734253803514421a2c01c8c6d012d00e6030805f12ea26c402e894908420b8c040816d007227ca01ac051003210b401b8243139a0dd44ec40198092014417682db006a025c07989d100320dd44e686af01710066024800900ba018402f80510032014c276897c80a7274417184210322165c2ca81b100a626e449f89870942121c26184c113860f844de40539286274417182ed048a165c2ca81b101260604029823b13b22784250826281270b8c21081910b2e16540d889930942121c2608409132d014e17182ed048a0b8c21081910ed500d6024803513a100e60c881f305061bc441c80c310ed00d60048081028e096c171805d0842017c0c8806100a2164c01a837906ea00e414a809501260b6c174897900a625c204ac2db05d226d44d6805382d2014a049c28303e60294378887b107218042bf83210c320214159869f05f2066409e403985b60ba401c816d02d227bc029c4a904f500e60248419084e1a2c367835f067a127a01ac9d9003b01442764009806e012402882ed05b600241a484790902072c0e68499046a007434584e9145a28841b98a0e803b025424082db05d2080400e849d14821b0c1a489cc8013014401b809305da10ac0048499040d00260288037012a051c049804905da0b6c17182e9084e06c400d80f702921264078815704b600d40828161074a07a411a816f007227540ec89b1126225245038961035e014c1a083c3001107661b989cc82af014417682db038e07342538234829319bc5f68104809301240108157141e008402881490171055e024806d0b2a055c1cd8a1682af15fc2bb89ef0d82284a037c90d00db0144031c1ef017101261a5859705da10ac2ca82ef08420b8c20c81b10682054c246838300de055c2648487095e132c13a804900da01a40318905049e240c483891b122e0a2411d81af1142227c0ec851d0ace2fca13ac153070601bc1bf890b03620d2c02882ed08560ba4213803704d6072c4ea866f17da041400d8439040f03c4050420197da05b413d406f82a60e0c25584a708e612341a08bfb18160124036806f00c6241448389151232240c25a8397122e13c411d82011002246a100c1af0a6e0a24238835503b1054e4ec8021836212840104051840201444e8404d809a054c3654201836212b40ab84ab03fe08044ec89c90b0a27920abc5970b2a0d2c269405188a60d8425681ff0402081c16d82e908fe01441bd867706be28b41e383c904f61b5a028c4ad040207fc23f89f700a212ac13a4051895a08040ff847f13ee01442688a0f02ae09d651d857b108628fa0abc025095a08040ff89f703da165c2ca8593097e15540df8275077e258c0ab807b0bae2ddc1ab835314720e3c28844d1895a08040ff89f70b2a164c33f84d10dda28fa23fc4ad0ebe19fc268847f0b0a16242bf8a330d06294223fc4ad0ebe19fc26881ff08fe28023afc4ad03fe1d7c41d84ad03fe27343c585bd14a51e2e02884ad03da16542c984ab109a09d442986cb0bae2ddc2aa83bf0f15214e0ab8bd90afe)))) (q (q (q (ReplayFast.packedGroup 6 0x20b4616831b01bf0e5c34b840f164a32141e140c181c200240d686e503b21f0c3bd80c101be1f0c40e851f0965076619280cb0f8620b405f87e90a3217a41ad86990d361854305816b06ae1e545aa87ac835b1fe417c83150fd220741508627185903860d6832901c106b641587f90dca06941d181a50791038607087f910561b940cd877b064a002458a87d706f21fa2070c0e1035a20ac004843506462c540ec83c70cb9067e1bc88a083271f0c3f481d30f29062e2b186d882b3158c46940e18b760f5a004c82f0e121b9400482f9033e2074589882c81bb042c40e40d982b2171204fc0bf024a062a004c70900121fe204ec4db0b1d002641686e500121dec0c980e1103900261a3882d02f2116c19280cb092202fc032881d0a2e174c3d68303013a087406c800905e10276181881d08aa0c943e180dd013a046c04f8c4687bf145c22a838718be0e5c32082c307bd0f6627c85ed0a620b1c161860887af149c1438aac879310d41e443cd85f217fa1e4c6250c8a0ccc40e4347879220aa062c34701890f26384882f0dca068421a83ff0d1e1fa2177c2ab05dd0b9e19182e6878f2c941e1cb6d0fad0cde05f81250e99078e19b81e300d61d32151cc2105450f0622b851b019213ac5d043ab862a2c4407c437386e62e3a1d3c31117350e7e28f85fa8737145c2fd438d86e60e8a0c8c4db08d505660ac819107e61ada1a3c5cf0d36042a1a2c4490d190d0e26a858e83231adc1a18191071a193434c86bd0ac22d64359415982b21ae2166c1d3006106460c882cd074d05660ac86ab0d6e1a8419083aa82b30e7c1a380cb092202fc09286b70736193c2e786b70d560d140ac86b2868f114435b4191868e0d0c1a2845103210e7e1cf86a6877f013c00d835907990eb62a88b4882f705ec34b43ab87ee0e9a1cfc6bd062a0e7c359435f8ade0d7a1d3c34706861584562845107550e7e3448643073d0e9618f836a873f11541a183450a2e0ea21cdc347068615841f443978a2e0daa1c2c385071906462e48190870b193434c82f28323192c1c2405d80ba06421bbc39715ea0ddc57e439787060df4578438d881a102c1c2c56107c50e06299869311590dfe15082a5053a1cda1bdc43d0b590cae17b832a86f310d462083ae86e71894322844b086a119a1b6c0d3049109ee211851718ed02ce13d80b280c309ec030405d84f60172027c27b009d00ee13d803a806b09ec01a401b84f6006a022c04505d903ae21a83fd089203aa1b0c31f16610846079821086bf159454641858ac22b8a09ec51b019204f40c24357843209021aac56115190d4e19382ac8697110c2d643498ac22b141fc85248057168c0154341890a1432177c4350a8e19f45b642ed84e23032012c025070218aa16cc45105b10ba62258ac285cb0a6c2c842e38886140a009c4a1002505ae18b816a85c30bec21b422988a218ca0c2c19d030905662278228800b00140ac42db886a1e6a09ec3110816103c1d6860f0c8e0b1c09e407b80f6196a159c30b0a0e314a144c29d05110ab62c984ba8513094416542838a3e2ab213dc6a90d461aec358824f89b6105a04ac435033a0be4153809516d9018e1fd806284972c9444e422b889616d20c3c51f0192061a106c2fb0c6108161fe8b0283e32c3c5d6418f849600441224189864a14d20b6c133053a159418c8b3882c30d8c57c415d95322a4c2be8a9482b70c9c331410f864e034c0c440f185ea153206ac2f918de0cba048c21d048a2d3413d822e80f72c845d0406980d20db2031c43108c901860b6822a80bb05b406a401182da0042027c16d021d00ee0b68438806f05b45de403582da121a00dc16d003500b602084ee802700dc031400993da16f4004801313b1008e12787ae8013004c4f68023134a210c00489e90afa2752011c00503a200d41088205006a242c011804f03e212d4480818f052a1084171898b001227541c2815b0cce01ec38f857d024a0574016895a806b164c01a85bb08de27541bc857d13a220044f4403580c21084171898b0076199c02e80f10122003c01a406188420b8c0b08060840b00144ce418f800a123c4ce4013840a27b421082e3002613140048c130aba13b40c7820d13aa27344c5890b07020702009c9ed0012165c5e3828305da2784171824700260a1e143851f0a2e22d2143c8b10a3223e2141c595098615aa13bc2e505ae09da131c2630f5d02ce0b680af016509ee0b684a7002109d647483ef11cd09be0eb881484d71ebc27e883084c71da40ce87a2849f1da40cb86f68487042c58e8ba084770ab4198406d88a20ee421884630cb62c6c32485b30b5e0f8c166806c846b034c1938b8284170c9c611420785f21562100c06f01f107f61f9846283eb112c07c41f3863e19c20f7c32316c907662258466839b01bc1d741cb8a2e194a0d8cb9318c106be18f83e683332db41f98c4e82df13ec08d416d8d4a1afc35684db082e1ad20b4cb5b1749059e16e8b14829329ac0a48a6c82af0c0c244405181a601420aac54f1159054e18983a682930dd45384121800a0bb416d8230820b0be409740fb886a0be433440f786c60ea2075c463187e197205ccb6d07fe313a052c5191515025e19282e6812b188c3664093856a0262047c37714c5022e16e802081030c7c316406f9726118a031c20b0399) (ReplayFast.packedGroup 6 0x52a062c7030e16004c06380f70daa1d2c0ae8745018a145c22a872902b602fc62f85cf0d36194c12740f7818e1c2c009815d184e1ca43a585190e8a042c34d85cf0e9203dc3a040c780261c2c063870d02ba06a40c283270df1061618a81850a2e1c120d4c15d0622027c36980c50e75061625e8662813f0a841ad869f0ba21a6c30586990c2a158c5d682c7058a090404f828e818f1c34385801302ba309c0bf86f90a4e0614072851903ba1c140d486fd03c21a6c1c384170be6115406385cf09b6135c5d48367075106162b786f90a3206120f0c6f90e0a0c4428c8c4a82bb057438641dd88461c120aec15d0dfd058e26d852c82bb1c0c379870506260e1c211851706d61a6434f81810c2a174437e82a10ac62d42079c0f30e09053628c80f3870e03ca0a5c51f01920d8207ec2f5054e07c2013c1bf056a2c5c013859b04f103de227838701ed03ce064836a81df1a6c30586990c2a0fba06ac457093102b62b08722814b1584397408f8ac21c22044cc4b0e0901c61be828080b304c428c81fe80271c2c06a80130e1a00b42dc814a805b16e4626401380261c3437f870502c61bda009c70d0e060354009808880570c2c2d6841b085100961b484288027004c01586f909b62a1c01284c1014900ae148872a804b0c2c27285fd0a0a0dea009c3b308de309c185821d087200b4009802d004a0c2c10e843900561c04079808f099602b2015c30b043a2d34117802b00b201c2016c0250616087421c802d0a0a140401584e50a4201c402c822f0e0202b607780f304922dd40474071858213ba02cc1bf057e13ba016c0250616087421e85ad169a08c42fe80ad131200b421285710e022a3402c8a8509be160454a40598e3a1c6c150815c805b12ac0df855b08ea0d34236853a804b0c2c10e8439184e0534016801389da131c26084c5049204fc07781ed043a0c2c5a6822f1686168c009820905560abc02c8a971522009452e402d829a11cc613821d061610f41a885a307a20f2c1de837d01fa00b4117803b01de03cc0f0813f00e103f610e81dd01fa08b410840fd845e2d0c07e437d80d20f620a6c43d06a2168c0a6803486a3106c15f82ab15010226044814b8a4e0384556408981aa10f410e830b16f213dc0448aa106fa1c041a8874702961d521bec0bd06f90f662658b7504910f06293827b8a322b920a5c4db04f50356385870301aa1c34387814b0a1e13e4544436582161c120a5c7030e1a1c3c0a583650df214641ec86f3017e032a0a5c3650782052a070c51901c1052e37c814b0da10d9638783650de6032c05f83df0e090d961b2870e87831c0c386870f09360f0437c86f3063e146406584bd8e0a02fc62544af8e22032c39680bf08aa0dda1e0c70f09361be41e087048937309c3798365843a0c8c27c800106060b2411b868709361bec0d986fd17ee0d921d2c3870749035606a87510ea61d0c17c84ae81ab1c3c386843b09f21bfc18a80d480ab0fd4225831b0ad205d4206805480ef0c642b2807682eb01f4095817485df0fd417743c58442006a0ffc5f10d3a0f120bac5691549048e0ba865e80bf01bc03e401181a60c94181821d16ae2f3c02f83bb16c62d8400881ff02450bbe2b082ee8977138455b44b58ad201b21ddc0d30776043a259c06f096301f416a87b687bb0f7430d43558ade0d52257cb130e9d12b6592802e89532e0c01d830b16c60242253c891166a224a1aec0391689063e0a9879e82eb19d414540d181ae0d7427b8505000205d40d9803b01a2063a250c6450c19127e18b81d3047912760cb876a8933086418e83870a36321a24bc44908d51256225806f0b5d123e27e8c1e891b0c7c29e44278a3e109a245c0c3108107162a981190389121e27c84fd0e4d0f0e22f83b085ef0c6c1e1413d833a04f20b1c2f7162500165ab821d06460974181800480db0fb403641218242058a07dc19d01f5120605f836088ff13e4273447d88661ef223cc4330ee911de3e48ba50f3911c621187c6873f10cc1cf446b863e147c03785b488a7146446f41f3886607ca21ccb8d011208c221bc44918bd10b62d2850114c90016002822e81c3145c396403784262e64107401786460c0c5e7805f002e2d8c5b08223006d005e191821d03d22f3c00b80e080f701ec199442b87f6206a1dbc3fd07f62012196cb2306590e0e21a87fe86ff10c43fb4353843a0d4a1bec2bf05562a6a1bac45f076d023e1be837f06ea023a1bfcaa3070629821beca9d153e0df452f42af857e2a4c155c2af06fe0aaa157c37f055e0a9c39a42ab8e720aac45c43778a2e317a03cc3150cb601e4332405d864e01720a4c3770291109e28c88f2883319942e8832c88130ffc1fd875487df158c0b543e9963e2b1a1f3c53307c7136c0e043e1886a112428d846307af18f45a343c98a920f1e1d78563053a30da1e1c56317a60eba13ec3fd08c508fe28c823f03e909de13b8c6904f907960df8b430466168c0f2434188ee0d021d1c7610a2e1d5a127c82d0fd220741278806868f146c5eb41d98866204a0e6c6650ba211f201ac5050a0200d20d6c563119103865b181b481bf158c46d40c388960732004c009105d030610e830316de08bc2538041085a0f42004c0e1001206b437280c103b21dec4168321103a030c06f840083b3032c05f881d0fd2)) (q (ReplayFast.packedGroup 6 0x25a076c1930479037637f83c30896117c06e844301c21ff427b811a81bb112c3ff843507fe08043fe40db83ea208206bc4630376106c27b811b173d01065a485070082196206ac44904f9031606287b5018a1f4c3ed810b0d3619d40c887ce8107158404140d18896146427e8b66818b02c43db87bf08920ca422f83af0d3a191406287c9071231843e040c5875e1a743228449086a17ac23140bb8bbe04440808bee816f0fcc1a240b188be0ca42e0852704f62b9428f8820811310cc1f980c28107146424a40718fda20b441384b5104101ae25880dc80bb0fcc127405b8886141c070405785d611ec32d40538ad201f4328804a8077313c23f403584a20c5c1688612804b10fc1df402381920d1a009c0230616164c029805b02f2004c10e820b01a60c9c1a981b30122091406b80b1007613340ed806b006a017401284150c05004e02d80530026051c01180c500ae0cea02dc05300460c2c2c9805b00e20874209832301a101c6029805b0106024c038408380b6014c0118013028e015e02b8071811220c202bc30b037e0ad40f28277016201a412a805680d30ad413082df162d015e02b811c80b71df40098147032a03ca02bc41b0aa2079406d803b04ae020c01a81df18f1014e3ec80130fd60b94415401d89ee00aa009c01307620074385404184e2008200ec0230566087c16f8507016a08cc5a484ab06162d345ff8b55067a0bb4022804101ea002c5b8824d09da038c20f801d020e0d3c2b7806917022c04537805304e9013e34d860b0d3218540b5403f86420532015c4410055004e011861d002500e6596849e80630bec10c8030805b005405d804f007d008e41887af005a03540778305004621f464280390a2e230c46b81b70ac6015c02d8a590d2a2aca02dc8c309ba2abc56b8a7b09fa0d2c4784057836e3204557814f156500e601680d501de0c14011887d190a13b426e8ad916c22d8c0e48673155e2b6c2b188ba805b03540778305178a0a54011887d064632140a3887900721a6430a802c807301f4443402d90f20c6c2b180390d9221cc146828f03a2049402b810f107a016c0968217048a091c5b08b630ce607240168ab280b720f4439887902ee1164106403990e6094443c402381aa0c142cc807104b6008c1928b17016e08e45e28051021e0a54222856f024a00e402d834f09ba2b6a02dc72110f22214443834f06362cd41fc848302ea0d2434c82530772136430a864d0b9a0aa416c858d00b619e42a5403996ba2a0c1b6402380e20354182810d016e2f1460282950046110c3cb84dd007213b43f5856315b603b41a5854301fe116425c40ed823e04bc56c403989ba1c5c39e832108b2158c07f85b30a861a6c301867509ee14bc28b87588047008c40a87970fd613f426e856300720d7434a8ade80732b5c56d8039068215b205bc08901aa01c415a870b0fd60a942b187c50a320fa4565407181da03540778305178a0a54028810f088a04942b7840700e20d3c05b831b0b661a7c30b828f04a2230c4628161117903b608687d9024e1c2a016c21b01ca06e4113802d14e603b453340ef8a4e03bc2b7834f15c5049e097877d064222b43f581270d3104be28b814510bd044e26e8348821b15bc1a78a8c81e704243f540ef8a32124a06ac0d50ff50386184836e81b3029c640839c813b0fdc04e40d5853e20ac0fd858a8093128c024850c819705c410983eb068502de46b88cf02c22362018c51f0451007e2df83c0802720543fd80310b7e004c065801f016e23fc433843b014a23f446e81d502f601f205bc0d5014a21a421d847f016e1a1a052c21d0149035628781d515c1007e41880310b7e035421d84f908fe1a1c58d8423116609ec00f8ae081ab0f0445b40cb806220c4419843b09f20be40aa8517103d02b60db8ab080631fec0188831015a07dc2e08797159a137456e87eb057a158c12c8be915d102263cb87c50fd61464077835a810b0c5429c4031802609fc0568831018a02243be808d062a07ec3f58563010a1a6430a881f0a2e312c0c080310c52074412f87d8815b02b441840c5906217041e085271166145c451856f187102de58d842310bd02b61358292814b043c19380d3026e04e41dd803b18390226087832701a604dc09c84a880eb1744153832a805b036403a401b821a044c00d401380260eca00cc5170949004e062870b002600640bf80cb184e062405f870d015a1c0c07080a5011200b2056c45108aa1d5a044c2c3011100b609785570d0e18fc25740198e1a00640168b57052a1c0c37987090e1e02b416285230df902b627c843b025e0554343851716360572016c7030de6038419080f30df1006601685b90a4e00643b087190eb61cc40c3873e803315bc070808f1619004e07280c506521c2c009801902fe032c2488c27031206ac05f850f0be62ea43818527015a1d8439287650e620c7c0a540ad890e1c2407084510ac2194c56f869b03d60dc42e78675157e2bfc1bb816317850296070875d074a1cca00cc0c50e161c0c00c80a50ec21c640ad8764814b1bcc24380a50e461d8c1d182ff08760552052c15b0e1d006601680b7003216e401c84a30a1a12142b585270e1a03845868561015a029438a80d50ead057638982f30ead056e19086f7029705a456240f78d0e2c6c1b240c788b2) (ReplayFast.packedGroup 6 0x1eac10c82d50262158434c85190c9a16741b0402f88be0ca40ce802e8077046400d8c85005a10c421a845f005e06741bf803787120e0a017c78107121de2016c081021e034c09c8137016603d200dc01b0232117c041844b0b8200bc1c48037005a058c231403783461bdc382870f0c0e1c32017c56f012203740d1808e805b196c32e8b1b164a00bc2538894803700dc02e825b0082043c09b813900a2105406980810106117c01680a10166018400d8c1d0b52170401d805f076e112c23180490cb5017e09c801b00c204dc20f8415083a00941ac816507a60e7419f827300f501262b7844b08be100c0798b09146a29e457d85e907420f7201dc5c106120e2407085a708060e540b98271067d00b602e825b006e01040288421082a10740698081064e05e401d83eb076e045c59b83cf04ce09b41788221005a03d201dc25b006e010402e832700a2105422580d30106117c024806500761a3402f880f0c0e205a01dc0cd00761e9a066c0c311210196287856f0f6620bc2b08adf091e206202fc0c3118d00ee01d87b0806f046406a808304b600dc2ea814b011500de02f80cd0232035402e808308be17043bf80370572170c26e81c109da081201bc77f006e170c2d884dd09da2baa01bc0a1011a05cc0b8801b03b600dc03241598d121dda066c0cd0232020c0eb845f04c603542e0877f09fa07041fe84db160a07e458140cd8232020c06a845f04c61704066844b07d6056423140cd88be02f4201405f87d603540c2405d80ba093c08c8083088e017c3ef81a50dbd020e041856f08be101c06681b30ac22b520d9c56f0bd22b520d6c5bb1849020e1c8808280db1584061806d0fc9064e28b87908107046412d8c85004e020c1f881c08073117c2dd886b184a146442b8039107d020e06a877f04b632140458083004d05a60b48c2a81ab064c0bf8119033a06b434e8645038203543fa41ad85e61fe20d5c0d50381014e0998052832704640c981a184b600a460281970dea013426e81230e09064e0c9806f87e611340374193856e096c20980268247145c1c0407789fa048c231402f8ffe00bc3fe4057876e015c206843100ee1f9a0bdc161079a1e020b5c78102a21dfa0adc3fd1015056632d865d16362c940ac8ba5109e01f442c415990ae01f4432413f84061fd2097c2031045021e1fd87aa80cb01941ea4081821e04e409b80d3064e021c04680808257034c07a80b30761012618485c101c201242d3411986aa093a057c45f019a0462050c221019e0e2c05780a08233101c54240df86460082063ca6909fe2b72048c45f080a06ec5844081878a07a203dc415083a0c9c0bc8119038a0f4c023850b04d2088a039c39901e90156069832702f208741838235016a06cc0484029804e04340208055005201cc37e81870e0901ce37980298052065c09f856f0ede0c7c562856102560a9434c8a7d0c2a0ad4166860480b310d4387405580aa009c086804100b21bca02ac027008201cc02a876e80b31c3402c86fc804f04bc08680410ef601ec0cb80810e1220b40fa8697164a031c0ad882f004e064c0bd823e818f2c5428c82dd0fd20adc04c80690bd2013c3ca40818ef61eb410c80c7103901ee0868041025e117c0d5807b056e02642dd8637162a0b7c159856f151a037c0f9815880f702043bd815b00f502063bd83c3075a0684143816b010106ae020810d0ef620b43d681c3103906a60e9878281e710ac07941a1875a090c2044039863e00e411541918b9600ba03dc07b10390616061876e82f7032440e416b8862090c40d416387fe1bfa0b0c4350f010576218877882b710d4417414f84861fd20a6c7f9033a1dea0a5c4970eed05161fe81c0825f20b4086812f0ff204f440e41318862209a097c0410ef504b617c83a6824f146c1eb410d81161ed203cc07908cd022e04584350f6e17ac06140c588be1952045c10d018a1f242f587b7056e117c093808b00fd049e08f80c2818b0104062876b033a1ee208fc4310f8103162f580410ed61f243dc844d018a11f4232865b16360ba43e140c5818a016e22f805a823b2c9c11d40c58f8603143108b2102621eda03bc13300ed01be03782f2821b0104084c6f9093a1dac08487b6818b054c3ce40bf886a081a020c041018a1ed43dc8325162e1f1c3df878509ba062c5af40418082047405f87d30a3e042c34d86750fb6047c1828b4709121e1a05fc3c3089604740208637021a0c0c19283390676117c05a87d30216147c34e85bb17aa2d2432c833d01ea02fc06680d6821b1f4c3eb879f02161a6c30586990c9a112c37d87db07ea0d5c2b0810c823f1f4c3eb87dd0a3e0fcc2b084350929047602080c50f99044629f81b4821b11ac05f840d16521d32080c6fb03421b72079c82110361ea441187e50f221514151802e80830314020839101e503b607687ac81e7117c2e085270ade03be06e8b0d0a3e114a06ec5610359036e1f8846281af191430f8b1908c5025e08580da8083031431b80dd064a2c5c02087050dea147c085869b0cea2d1c386404187860374225832508be025c0208325162e03bc28f810b0d36182c33a80f3063e03b406b849f168e1fb206bc3f5064a2c5c077810b0d3a19143c48175081a035a079c7b1168e1e0a077c31f10421e4415884dd0692207204bc30108be))) (q (q (ReplayFast.packedGroup 6 0x5bc41b403d805a1dfc0438023088200dc182801b01420aec0468015007a0fac0568172802b023410a820f098e04ec03380f509ca0b8c00a403d806e008c016801b001a11e401e40ad822a06f40be85ac807b112c100848a801b023418282e3039e0034005803d026902860118441006e0c14023802d003631642768aaf0ecd021e0118441006e0c14023802d003621f462c877f010e11e43b3876f05c606dc557856317d22aca043c02d0046011c01b830510fa110400d8c59028a13b455780c31071008e01187ab0046028401180870a920f1c3d040a180361e7a04ecb5b03e9025e58d84010f510256225816a81131e040cd86ea81031dfc0cd86e880470edc01140778406200a011c01b0046117c2dd80950a262b9c2a3882907921fba011c0890046209c2a483c70fd9008e040844d006e0c14011843309fa01dc061811b0f1221f43db40238102022401b830500461f9c17d844d02ee0a7412883af0ac606bc34c87c10b9a21f42c784dd0f25008e2a483c7086200dc00d87e30886008c182887d18b21e24048c4ed155d022600d87db0faa10c43e585630111020600d802d02ba020404b886310a2158c048409787921dba040c84b108e158c04040958b6e1f743ea82ff18761a44322804b0fa5008e3db80230fc9024602c885a811301643e9408180b2212203ec8170fc6204c17087bc806305dc099803080f70c841cb407589be0642036c14f0f7101962e383cd10310146226805108cd01861fe87ce806f01942ed8036808710cc09f403780ca00dc0168042806f00dc03285da806b05b41ed8034806f018403287fd089a00b402f87f5006e103c28b869b0382173c1d4836302990186032806080d7025441a406580ca056c035406580ca01b400d879f0f5201ce17a8b1280db01ac036806502a6188458d840107fa200a038c401103901b6016877f00ca0c54016801b0eda0bd4197862116360562035c06500d601b4028846880db006c31c818e80d70194016801b08d207343b64065833a00b43bf801b0076117c1318777062a1a2403a869e80c300b43b8405f806e1fd434e86450095008e18e804b0942008a028c3130831011e016804680971124231404780361db2021c4690cb62c6c01b403b8f9a06743b640378fea1ff42008770804b10fc217838b004900d614e8565013900b6016863680630a742b28034805b00b401887e8805b00c401680430f421f9405b87e2806300b40188379008100c6018802d0086006c028810f088a049401b805d111900de02e8169118100c6016807d0d3a1914223843503f900b6016804308be012c3db87a10fc60c7c06887ec805b010c016831b003600c43d688130f8603444164031821e1f5c092805c805b01f434b8b25008e15bc223804300be010401d8061005a00c423b402d805a010c023803b008215bc00d8441060a122429381e318b201ac01b406190321ef4182829909121e3a01dc03b0fe5017e22f804a80bb0a7412882f68097043c09b8139010204aa023c043003601f434c8615008e010414b82f5010900ee21983f30075011e2b4810f024a18a404487d0808700b400d80470082012c0218049833e0de402e88d4808700b400d804b008e0104021804905a9010e223843500861a7432280db0f75012e02f882f005a006c023805f0f920104223856f009600c63ff88230f661fbc2b0829d053200c43cd82bb13fd012e00d81430095017e02f801b005a011c22f852700c201b418f8065060a0a1c244822b0d36182c076406d80c2006c01680470a4e010422f856f00ca0c14171848903c6072403587ed0ac21e843c48519036e2aea035c44700d60a643cc406b8ad214645238ac105c206a2032c56f0b8203ba030c01b005a011c058405f803600b402380410a4e017c03088a7060a0a1c44582e3091221c40e480ac80c300b400d804700be149c020845f0ade018418282e30912072401bc7bf0f8e158401b8517157501862b785270b82229445485610c21017e02080f10f85011e21f8051021e034c04080a100be107c09c813700c2057c0598359008e307406c404b905e012c3f7405f80a2043c050841d027204dc012405d821601261258696808701ac25887c2805b00b41ba8043005a16ac024404b852e0212021c02d0b56010c02587e910261eb43e1831b01a201c2025c44b07da12ca021c44b021e049402187e9076e030a021c3ed08c6196c3248561009500b600d804308621eac31b84310faa10c440d8411005a209408f80310fcd016628b84948087010c024c827104a0fcc412844b08c6196c58d81cb1035010e1db806d01861fa201dc447096500de3ce81b70f0900be04b84710f7d006e08c801b005e0f0c01b803b008601640cb81608087117c0ca825b00523014302841b09ee06843b7877f075e1a4c145403b886205740cb8706806f18dc12d802f0052046401b801b08c210d4206840b08be00ec02c882f02ea1fba01dc0d3021e106c2a8840700e602ec0a04037805e046400d8461086210342058707104a05d43f3402f8c6e046400d843304b600bc2d585c7006e010402e81d6806f07642308433190a1fcc0eb810f024a010a017c25b0076010408c801b086210d40178049006e031402ec2b702ce01fa01bc45f006d012612d80270082022c08c801b08c210c4206840b02ba) (ReplayFast.packedGroup 6 0x173c34c86150ac60c6410e8b57190a0acc14a87db102e094402e828d030207440f78515086e2082000c0170002007c005843300de005401f881c802b0c843db80150059002e0068003001611343de880f0fc6109c0648b350d3a17bc06b40178002043400680030016007c00b803f0fa6009c219806e802f04343e8880f0fc6061c01e400b816a2d242838659001609c45ff40018006007c010800d043a0acc181887d02fe117c00085ab004a0072000c21d05660c8c181887d18ce321401584f700020ab400b803b019e11740174025889a0c8401287e50fce06c434440258642017406181810a5210aa00ec80f0fc61e3c28b8b350186137434d83fb0cea204400e852c8043003410e82b3190a1f2c3e8843300c2030a00fc00d0006003c3bf87ed02ae0084052844b0f320a643e3400f801a000c00f8023001a000c12d83c30017164c05a8b490886141c0198659056609742938bff066a087c15d833d181a011427680f5001e002c126839d01c6107c0838025076e0b3a011c01f04b60c0c10e8b57002221f415982950ede1d9c23c877508960ebc26e80ff0d2e030c2a1863b07d61794060802b014613dc1c98776803f00843b6876f190a2c5401b81f50a32158c16e804f008e1d9a001c01f00461dc43fe8003006201b4006821d0566010c3f94031870604fa011c01f001a02943dc87fd000607cc0fa87f30d3a00d432287f507060cca00fc057003e008c3bf806b003e008c3bf80570006003418580510866205c05a8507169a1f1c1898821065a2e82011c023003e003405287c70006117c2df88210a4e0a0a011c01f000600d440b800d014a1f1c1cf8820803f000c02b801f00e600c200fc00300ae007c02882f5001a00e4219844d08be18740114039801a08741598433089a203c10e82b305ea145c25b82970fc500c61c6882280470eac3de401f800600c40118435003e008c219800300ae00c401a8775007211f2011c0030062008c1cd80630f7d008e02d80030062112c011809a80b7000c1cd8035101d00c6006821d014a00c423c82b302c100c600680a50061015e02b800300b61fb40c1882c80af000c02d805700be113404d865d164a0414219812e80bf015c001805b00be03ec3ee405f80ae000c02d805f021a00f409e882307e602fa031c3731045017e001800d060e019405a8b4d09ee017c21a8b4f1045017e226839b10461f9417c807880af000c02d844d00be026c32d8b1b00ae0ebc3e5405780060c4c22f85c1017a015c226809b0cb62c6c038405f801a017c3f181831025017e185844d016a141c5a6810d027a1f4c1d6826510361e4408e806280b70034010877f0eda016c01e8037088e017c0b0812d0f01017e02d8037007a111c006805f0eea026c33285d106620a843b7405f816a0eb4283877904ca018c3bb81270ecd016e0bd800d043a0acc23c803187361dda001c003078500b629487be8047112c0184003871e008c0018435005a176c02f402d88be0e3c01185990b7e000c0ce877f0eee0c543448697164a00b4293827b0ed500b617c84350b4213dc00680b518122db40164003871e000a026c04d0efd011e03480928053096c014403d84b6009a01dc103022100de12d808a805f164c2164003801a02940bf80b5004616640728225028e117c2df8527005e1ff40d387f50f7217d428d85dd14ea02ac00180a8805f008c0068021014a0bf421a85470b3e1a1c58d802e8047003422f8023005a00dc13787f3102e02943de803983ea003405280fd0f7900de00680350ffe06743c080a5003f1f2441a845f003d00d631a800c8063196c58d802f01f21ee2016c0210075008e006825b0042075c02d87ff033a1e02010c0a5008100560c0805c801b005400687b1005a1da43d283fd08d2025c32d4015801a1ec43d283fd0f5200340168769089a006c3cf84010a2e1a7406b818100ba1e82006c637006e117c01e81ad007a00dc15d8039004600b400d845f060a00845e2830d002a003401a87db0fda20b401887c6806b05dc023807d006a03443dd403582ee01f406887c3006a1eda023c10d01a21f4201ec03d007200b400d804705f601d4033879905b61e6c27d819302a901d60e0880b0bf201da033c03d0036117c03380a7038e29640e48bdd001611cc5bf85bb0291019e00d803d008e13b403340478fb61f743c380750f9d00f601b80390046006c182844118b2011c01e4067836e2abc40584e1105a15842b78ab8808f13b402380670f321e343c884db0245019e0db8aaf10160ff425d404789da0fac033878d0f22011c3ca4067955e202c410882d008f01bc1b18384807b1f6c3e784db02461f4a01cc039005a025401b802d0ee61dfc01e8039060a0ff4234865b1636112c07c887d0ed500f601c802d08be13b405085bb0252112c0a8883e807300b401b803908be00f415d804701be1daa023c08103ea146434d867507cd00f60118037008e00b401c80810bc6039c04483050036110462c8090807300b401c803d008e21ac1bc8854807300dc01e845f035a00e401e802d0036117c22585bb010e29645ee81e7018e019a01cc03d006e117c0d6803905ae0b4c01e801b08be16ec04381c9050a2d841234087808e00b42b9883f06f220e201cc03d008e00dc016845f05ce06b4225806701ce00e44224067907e)) (q (ReplayFast.packedGroup 5 0x117c00a8194800300d400084350056005c0058003000e001401187d30fae00c400887db004a012a002c3c3000a006a003c007089610d405c40078006001c00a8708800f00d438280eb0381000e0058323006a117c00381790006040400d821d16ae319c0908bd50785000e006844b086a16640018008801710d401a800b032e006400e8041001d007600582ef0091006601a800b00520404006c5990019002e37c802f0015005e0158001006a117c07481950dfe00743e682ef0ff100361778008800300b401a80170dd60004387800d003a1f7441782e50fdd005e01b86370786007c00b801b0032043c09280270fae01743f440278c6e000400c845f006215bc2b0840715a900661e18017003600d4000804d004600640cb876f075e30d401c4019806a1bf437980330e0a0c6c2b1805d00b2060400c401f804e007c4168027003e149c02087c303ea1a5c28c803b0fd215bc2f487ad148e123201dc519064a0f0c182844b016a141c5a482b30672196419e8217090203d200fc041002a0b9400f87e4804f00040148035009a008c08481f50d32173401381970ede00e614d80350ac60ffc1f1858e804f000401a804d021207d434e86450de6009c064807b081e06aa01bc03508be1b8400086ff032a00743e687df05ca1fe200ec001003a00a201ac02b015d00ce1fe870080630fd400a402f886a0bf42a380f70b3d00b607286368057000431b402780021c12012c65d095a1e7a011c6fb032e1db2010c5610bd10036006870e803f149c00f801500820fd4000845f0ade008428d8561080e2c1a010c2e50f6d007e00a804105ca1fb200ac001002a010437d801d8786015400d4017816a141c1858b4c802b03c422380010e1a1bfc04783f30e0a016428b8b59081a1a6434e864d01ae0cdc1f2400f8002117c0ca80830ed900360cb8780800b02d4002400b80521bea001c1990e1d0006001800b0fda000441a845f0b7602641bc82b70fb5002e0058001001e00343db87ef013a2272006c00f06f2005c00780010006003422f85bb0676309400a4017801e002c00083790f9100563c0879b089a0a62007c00b021a0004001845f0b76309404c82b70fba1f4c3c3806107c1002e22f800d00060c0c17380018002002c3f6835f1059002e0008015001e002c21981f30316198200ac001001a000c10e8b570646008c01082b3052a113419082370592196c0e8809b0fc6158c1d7825117a100060068003003e113400087ed0632158c1d786990c2a173400a87c7002e1f6c128829d00ba0a6414681250f32074415d808d0195005e58a82b7007a0b74029807f104d00563f683af0d36) (ReplayFast.packedGroup 3 0x10856f049e000c000824f0ade1584574400380062b52000c46f00020ed2001c3f70006070400340038006002440681890fe21f84150830f08b600141938807031a021409282c50595002600487f100161dcc192800d0f9e003c4038011162e1f843c6880b0636044a008c30116d1003e005877300121fc400687cf07221c02006c0090fe2000c00587730922049440382890fc1002e403817f0382060c3f04009900e1f842cc8b3d054202143f040078ade2dac54640058f76027c40540018b76000400940039012000601a8001034600ac3848637005600d400081a30652)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17153 : (runProg 6 (evenMask 217) (s17153,get4 s17153 0) p17153).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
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
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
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
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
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
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5906 := (m.poolC false [23] [12, 60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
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
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [27, 58] [12] 0 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6693 := (m.poolC false [54, 58] [12] 0 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h60 h63 h64 h78 h80 h88 h91 h100 h103 h104 h107 h120 h124 h127
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s17153 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z5148 u14 14) u78 78) u100 100),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1019,Z6528,Z1019,Z1019⟩,Z2281,Z3503⟩,⟨⟨Z172,(R (R Z5376 u100 100) u107 107),Z172,Z172⟩,⟨Z1359,(R (R (R Z7423 u24 24) u80 80) u88 88),Z1359,Z1359⟩,(R u113 Z2513 113),Z3864⟩,⟨⟨(R u65 Z447 65),(R (R Z5906 u24 24) u88 88),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1527 93),Z7821,(R u93 Z1527 93),(R u93 Z1527 93)⟩,Z2769,(R (R (R Z4911 u14 14) u78 78) u100 100)⟩,⟨⟨Z729,Z6280,Z729,Z729⟩,Z1833,(R u60 Z3062 60),(R (R Z5071 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R (R Z5168 u14 14) u78 78) u103 103) u120 120),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u93 Z1082 93),Z6580,(R u93 Z1082 93),(R u93 Z1082 93)⟩,(R u109 Z2320 109),Z3614⟩,⟨⟨Z244,(R (R Z5526 u91 91) u107 107),Z244,Z244⟩,⟨(R u60 Z1420 60),(R (R Z7452 u64 64) u80 80),(R u60 Z1420 60),(R u60 Z1420 60)⟩,(R u113 Z2552 113),(R (R Z4123 u14 14) u78 78)⟩,⟨⟨Z509,Z6036,Z509,Z509⟩,(R u63 (R u29 Z1569 29) 63),(R (R (R Z2834 u103 103) u120 120) u127 127),Z4947⟩,⟨⟨Z795,Z6366,Z795,Z795⟩,Z1990,(R (R Z3182 u61 61) u64 64),(R (R (R Z5090 u14 14) u78 78) u91 91)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5223 u91 91),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1172 u24 24),(R Z6672 u64 64),(R Z1172 u24 24),(R Z1172 u24 24)⟩,(R u109 Z2361 109),Z3682⟩,⟨⟨Z308,(R Z5619 u107 107),Z308,Z308⟩,⟨(R (R Z1464 u91 91) u124 124),Z7628,(R (R Z1464 u91 91) u124 124),(R (R Z1464 u91 91) u124 124)⟩,(R u113 Z2602 113),Z4194⟩,⟨⟨(R (R Z562 u91 91) u107 107),(R (R Z6122 u24 24) u88 88),(R (R Z562 u91 91) u107 107),(R (R Z562 u91 91) u107 107)⟩,(R u49 (R u1 Z1669 1) 49),Z2942,(R Z5002 u100 100)⟩,⟨⟨Z922,Z6442,Z922,Z922⟩,Z2150,(R (R (R Z3315 u120 120) u124 124) u127 127),(R (R Z5108 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5292 u107 107),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1327,(R Z6784 u80 80),Z1327,Z1327⟩,Z2448,Z3762⟩,⟨⟨(R Z351 u103 103),(R Z5756 u100 100),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R u93 Z1491 93),(R (R (R Z7681 u24 24) u64 64) u88 88),(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u60 Z2648 60),(R (R Z4757 u14 14) u78 78)⟩,⟨⟨Z599,Z6200,Z599,Z599⟩,Z1765,(R u63 (R u60 Z3005 60) 63),(R (R Z5043 u107 107) u120 120)⟩,⟨⟨Z981,(R (R Z6480 u24 24) u88 88),Z981,Z981⟩,Z2209,Z3376,(R (R (R (R Z5128 u14 14) u78 78) u91 91) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z5152 u14 14) u78 78) u100 100),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1030,Z6542,Z1030,Z1030⟩,(R (R Z2294 u100 100) u124 124),Z3536⟩,⟨⟨Z179,(R Z5408 u120 120),Z179,Z179⟩,⟨Z1380,(R (R (R Z7429 u24 24) u80 80) u88 88),Z1380,Z1380⟩,Z2522,Z3874⟩,⟨⟨Z483,(R (R Z5982 u24 24) u88 88),Z483,Z483⟩,⟨(R u93 Z1533 93),(R Z7832 u64 64),(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R Z2781 u120 120),(R (R (R Z4915 u14 14) u78 78) u107 107)⟩,⟨⟨(R Z771 u80 80),(R (R (R Z6302 u24 24) u80 80) u88 88),(R Z771 u80 80),(R Z771 u80 80)⟩,(R u45 Z1886 45),(R u60 Z3072 60),(R (R (R Z5076 u14 14) u78 78) u91 91)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5176 u14 14) u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1114,(R Z6600 u64 64),Z1114,Z1114⟩,(R u109 Z2324 109),Z3620⟩,⟨⟨(R Z271 u14 14),(R Z5538 u120 120),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R u60 Z1428 60),(R Z7476 u80 80),(R u60 Z1428 60),(R u60 Z1428 60)⟩,(R u113 Z2556 113),(R (R (R Z4150 u14 14) u78 78) u100 100)⟩,⟨⟨Z519,Z6050,Z519,Z519⟩,Z1606,(R (R (R Z2838 u103 103) u120 120) u127 127),Z4968⟩,⟨⟨(R Z799 u14 14),Z6408,(R Z799 u14 14),(R Z799 u14 14)⟩,(R Z1998 u40 40),Z3207,(R (R (R Z5094 u14 14) u78 78) u103 103)⟩⟩,⟨⟨⟨Z88,(R Z5239 u103 103),Z88,Z88⟩,⟨(R Z1197 u88 88),Z6694,(R Z1197 u88 88),(R Z1197 u88 88)⟩,(R u45 Z2384 45),Z3716⟩,⟨⟨Z320,(R (R Z5657 u91 91) u107 107),Z320,Z320⟩,⟨(R u29 Z1473 29),(R (R Z7640 u24 24) u88 88),(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u113 Z2612 113),Z4293⟩,⟨⟨Z566,Z6136,Z566,Z566⟩,(R u113 (R u65 Z1695 65) 113),(R u60 Z2962 60),(R Z5006 u107 107)⟩,⟨⟨Z931,(R (R Z6452 u24 24) u88 88),Z931,Z931⟩,Z2177,Z3323,(R (R Z5113 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5305,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1342,(R (R (R Z6828 u24 24) u64 64) u88 88),Z1342,Z1342⟩,(R (R Z2460 u40 40) u64 64),Z3774⟩,⟨⟨Z355,(R (R Z5774 u100 100) u107 107),Z355,Z355⟩,⟨(R u93 Z1495 93),(R (R (R Z7687 u24 24) u64 64) u88 88),(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R (R Z2677 u100 100) u120 120),(R (R (R Z4764 u14 14) u78 78) u120 120)⟩,⟨⟨Z606,Z6242,Z606,Z606⟩,Z1791,(R u63 Z3018 63),(R (R Z5058 u14 14) u78 78)⟩,⟨⟨(R Z986 u91 91),(R (R Z6488 u24 24) u88 88),(R Z986 u91 91),(R Z986 u91 91)⟩,Z2215,Z3427,(R (R (R (R Z5132 u14 14) u78 78) u91 91) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5158 u14 14) u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1038 u88 88),Z6554,(R Z1038 u88 88),(R Z1038 u88 88)⟩,(R u45 Z2301 45),Z3566⟩,⟨⟨(R Z189 u100 100),(R Z5443 u91 91),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1384,(R Z7434 u80 80),Z1384,Z1384⟩,(R u49 Z2528 49),Z3878⟩,⟨⟨Z495,Z6004,Z495,Z495⟩,(R u29 Z1555 29),Z2785,Z4923⟩,⟨⟨Z776,(R Z6326 u80 80),Z776,Z776⟩,Z1943,(R (R u60 Z3078 60) u64 64),(R (R (R Z5080 u14 14) u78 78) u103 103)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z5183 u14 14) u78 78) u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1143 u88 88),Z6644,(R Z1143 u88 88),(R Z1143 u88 88)⟩,(R u45 Z2330 45),Z3639⟩,⟨⟨Z285,(R (R Z5560 u103 103) u107 107),Z285,Z285⟩,⟨(R u60 Z1433 60),(R (R Z7508 u24 24) u88 88),(R u60 Z1433 60),(R u60 Z1433 60)⟩,(R u49 Z2576 49),(R (R (R Z4158 u14 14) u78 78) u103 103)⟩,⟨⟨Z528,Z6068,Z528,Z528⟩,(R (R Z1631 u24 24) u64 64),(R (R (R Z2864 u24 24) u40 40) u64 64),(R Z4975 u120 120)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z6416,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R (R u104 (R (R Z2077 u100 100) u103 103) 104) u120 120),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R (R Z5098 u14 14) u78 78) u120 120)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5251 u91 91),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u29 Z1255 29),Z6704,(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u63 (R u45 Z2394 45) 63),Z3722⟩,⟨⟨Z332,(R (R Z5670 u91 91) u100 100),Z332,Z332⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R Z7668 u24 24) u88 88),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,(R u113 Z2616 113),(R (R Z4733 u14 14) u78 78)⟩,⟨⟨Z571,Z6162,Z571,Z571⟩,Z1723,Z2991,(R Z5025 u120 120)⟩,⟨⟨Z936,(R (R Z6460 u24 24) u88 88),Z936,Z936⟩,Z2186,Z3339,(R (R Z5118 u14 14) u78 78)⟩⟩,⟨⟨⟨Z139,(R Z5334 u107 107),Z139,Z139⟩,⟨Z1348,(R Z6873 u64 64),Z1348,Z1348⟩,(R u49 Z2505 49),Z3826⟩,⟨⟨(R u104 Z386 104),(R Z5791 u103 103),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R u93 Z1499 93),(R Z7740 u64 64),(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u49 Z2682 49),(R Z4787 u91 91)⟩,⟨⟨(R Z616 u80 80),Z6256,(R Z616 u80 80),(R Z616 u80 80)⟩,(R (R Z1817 u103 103) u107 107),(R (R (R Z3049 u91 91) u107 107) u124 124),(R (R Z5062 u14 14) u78 78)⟩,⟨⟨Z993,Z6498,Z993,Z993⟩,Z2247,Z3465,(R (R (R Z5138 u14 14) u78 78) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5163 u14 14) u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u29 Z1044 29),(R Z6568 u64 64),(R u29 Z1044 29),(R u29 Z1044 29)⟩,(R u109 Z2316 109),Z3585⟩,⟨⟨(R Z193 u100 100),(R Z5499 u120 120),(R Z193 u100 100),(R Z193 u100 100)⟩,⟨Z1415,(R Z7442 u80 80),Z1415,Z1415⟩,(R u49 Z2532 49),Z3883⟩,⟨⟨Z505,Z6020,Z505,Z505⟩,(R u29 Z1565 29),(R u63 Z2796 63),(R Z4933 u120 120)⟩,⟨⟨Z785,(R Z6342 u80 80),Z785,Z785⟩,(R u104 Z1966 104),Z3158,(R (R (R Z5084 u14 14) u78 78) u120 120)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5196 u91 91),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1148,Z6656,Z1148,Z1148⟩,(R u45 Z2335 45),Z3651⟩,⟨⟨(R Z297 u78 78),(R Z5587 u91 91),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1453,Z7555,Z1453,Z1453⟩,(R u49 Z2588 49),(R (R Z4171 u14 14) u78 78)⟩,⟨⟨Z543,Z6106,Z543,Z543⟩,(R (R Z1653 u80 80) u88 88),(R u113 Z2921 113),(R Z4991 u91 91)⟩,⟨⟨Z900,Z6428,Z900,Z900⟩,(R u45 Z2084 45),Z3306,(R (R Z5104 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z5279 u107 107),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1304 u91 91),Z6766,(R Z1304 u91 91),(R Z1304 u91 91)⟩,(R u63 (R u45 Z2398 45) 63),Z3756⟩,⟨⟨Z347,(R (R Z5693 u91 91) u107 107),Z347,Z347⟩,⟨(R u93 Z1487 93),(R (R Z7674 u24 24) u88 88),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u60 Z2639 60),(R (R Z4752 u14 14) u78 78)⟩,⟨⟨Z580,(R (R Z6186 u24 24) u88 88),Z580,Z580⟩,Z1756,(R Z2995 u124 124),(R Z5031 u103 103)⟩,⟨⟨Z962,(R (R Z6472 u24 24) u88 88),Z962,Z962⟩,Z2198,Z3357,(R (R Z5122 u14 14) u78 78)⟩⟩,⟨⟨⟨Z164,(R Z5358 u91 91),Z164,Z164⟩,⟨Z1355,(R Z7157 u64 64),Z1355,Z1355⟩,(R u113 Z2509 113),Z3847⟩,⟨⟨(R u1 Z408 1),(R (R (R Z5824 u103 103) u107 107) u120 120),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1504 29),Z7780,(R u29 Z1504 29),(R u29 Z1504 29)⟩,Z2748,(R (R Z4907 u14 14) u78 78)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z6268,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,Z1826,(R u60 Z3055 60),(R (R Z5066 u14 14) u78 78)⟩,⟨⟨Z1004,Z6518,Z1004,Z1004⟩,(R u60 Z2252 60),Z3489,(R (R (R Z5142 u14 14) u78 78) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R (R Z5149 u14 14) u78 78) u100 100) u103 103),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1023,(R Z6532 u64 64),Z1023,Z1023⟩,(R (R (R Z2289 u100 100) u107 107) u124 124),Z3505⟩,⟨⟨Z173,(R Z5377 u100 100),Z173,Z173⟩,⟨Z1368,(R (R (R Z7425 u24 24) u80 80) u88 88),Z1368,Z1368⟩,(R u113 Z2514 113),Z3866⟩,⟨⟨(R u65 Z452 65),Z5960,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u93 Z1528 93),(R Z7822 u64 64),(R u93 Z1528 93),(R u93 Z1528 93)⟩,Z2777,(R (R Z4912 u14 14) u78 78)⟩,⟨⟨Z747,Z6286,Z747,Z747⟩,Z1834,(R u60 Z3066 60),(R (R Z5073 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z5170 u14 14) u78 78) u103 103),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u93 Z1083 93),Z6586,(R u93 Z1083 93),(R u93 Z1083 93)⟩,(R u109 Z2321 109),Z3615⟩,⟨⟨Z247,(R Z5527 u91 91),Z247,Z247⟩,⟨(R u60 Z1422 60),(R Z7455 u80 80),(R u60 Z1422 60),(R u60 Z1422 60)⟩,(R u113 Z2553 113),(R (R (R Z4142 u14 14) u78 78) u91 91)⟩,⟨⟨(R Z511 u78 78),Z6038,(R Z511 u78 78),(R Z511 u78 78)⟩,(R u93 Z1581 93),(R (R Z2835 u120 120) u127 127),(R Z4960 u107 107)⟩,⟨⟨Z796,(R (R Z6402 u24 24) u88 88),Z796,Z796⟩,Z1994,Z3195,(R (R Z5091 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5227 u103 103),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1173 u24 24),Z6690,(R Z1173 u24 24),(R Z1173 u24 24)⟩,(R u109 Z2363 109),Z3684⟩,⟨⟨Z309,(R Z5627 u103 103),Z309,Z309⟩,⟨(R u29 Z1468 29),(R (R Z7636 u24 24) u88 88),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u113 Z2603 113),Z4254⟩,⟨⟨(R (R Z563 u91 91) u107 107),(R (R Z6124 u24 24) u88 88),(R (R Z563 u91 91) u107 107),(R (R Z563 u91 91) u107 107)⟩,(R u49 (R u1 Z1675 1) 49),Z2946,Z5003⟩,⟨⟨Z923,Z6444,Z923,Z923⟩,Z2151,Z3317,(R (R (R Z5109 u14 14) u78 78) u107 107)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5294 u120 120),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1329,(R Z6787 u80 80),Z1329,Z1329⟩,(R (R Z2456 u40 40) u64 64),Z3763⟩,⟨⟨(R Z352 u103 103),(R (R Z5763 u100 100) u103 103),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u93 Z1492 93),(R (R Z7683 u24 24) u88 88),(R u93 Z1492 93),(R u93 Z1492 93)⟩,Z2651,(R (R (R Z4758 u14 14) u78 78) u100 100)⟩,⟨⟨Z600,Z6212,Z600,Z600⟩,Z1770,(R u63 (R u60 Z3006 60) 63),(R Z5045 u107 107)⟩,⟨⟨(R Z983 u91 91),(R (R Z6482 u24 24) u88 88),(R Z983 u91 91),(R Z983 u91 91)⟩,Z2210,Z3382,(R (R (R Z5129 u14 14) u78 78) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R (R Z5153 u14 14) u78 78) u100 100) u120 120),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1031,Z6544,Z1031,Z1031⟩,(R u45 Z2297 45),Z3540⟩,⟨⟨Z181,(R Z5425 u107 107),Z181,Z181⟩,⟨Z1381,(R (R (R Z7430 u24 24) u80 80) u88 88),Z1381,Z1381⟩,(R u49 Z2523 49),Z3875⟩,⟨⟨(R Z485 u14 14),(R (R Z5984 u24 24) u88 88),(R Z485 u14 14),(R Z485 u14 14)⟩,⟨(R u93 Z1535 93),(R Z7839 u64 64),(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R Z2782 u120 120),(R (R Z4916 u14 14) u78 78)⟩,⟨⟨(R Z772 u80 80),(R (R (R Z6304 u24 24) u80 80) u88 88),(R Z772 u80 80),(R Z772 u80 80)⟩,(R u109 Z1906 109),(R (R u60 Z3074 60) u64 64),(R (R Z5077 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z5178 u14 14) u78 78) u107 107),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1117 u24 24),Z6630,(R Z1117 u24 24),(R Z1117 u24 24)⟩,(R u109 Z2325 109),Z3633⟩,⟨⟨(R Z273 u14 14),(R (R Z5543 u100 100) u103 103),(R Z273 u14 14),(R Z273 u14 14)⟩,⟨(R u60 Z1429 60),(R (R Z7478 u64 64) u80 80),(R u60 Z1429 60),(R u60 Z1429 60)⟩,(R u113 Z2557 113),(R (R (R Z4151 u14 14) u78 78) u100 100)⟩,⟨⟨Z522,(R (R Z6054 u24 24) u88 88),Z522,Z522⟩,(R (R Z1628 u24 24) u64 64),Z2841,(R Z4969 u100 100)⟩,⟨⟨Z802,Z6410,Z802,Z802⟩,(R Z1999 u40 40),Z3208,(R (R Z5095 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5243 u120 120),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1198 u88 88),Z6696,(R Z1198 u88 88),(R Z1198 u88 88)⟩,(R u63 (R u45 Z2385 45) 63),Z3718⟩,⟨⟨Z321,(R (R (R Z5664 u91 91) u100 100) u103 103),Z321,Z321⟩,⟨(R u29 Z1474 29),(R (R Z7641 u24 24) u88 88),(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u113 Z2613 113),Z4334⟩,⟨⟨Z567,Z6142,Z567,Z567⟩,(R u113 (R u65 Z1701 65) 113),Z2971,(R Z5008 u120 120)⟩,⟨⟨Z932,(R (R Z6454 u24 24) u88 88),Z932,Z932⟩,Z2183,Z3331,(R (R (R Z5115 u14 14) u78 78) u91 91)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5308 u120 120),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1344,(R Z6847 u64 64),Z1344,Z1344⟩,(R (R Z2461 u40 40) u64 64),Z3794⟩,⟨⟨Z364,(R (R Z5777 u100 100) u107 107),Z364,Z364⟩,⟨(R u93 Z1496 93),(R Z7722 u64 64),(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R (R Z2678 u100 100) u124 124),(R (R Z4766 u14 14) u78 78)⟩,⟨⟨Z607,(R (R Z6246 u24 24) u88 88),Z607,Z607⟩,(R (R (R Z1812 u100 100) u103 103) u107 107),(R (R (R Z3046 u107 107) u124 124) u127 127),(R (R Z5059 u14 14) u78 78)⟩,⟨⟨(R Z988 u91 91),(R (R (R Z6490 u24 24) u64 64) u88 88),(R Z988 u91 91),(R Z988 u91 91)⟩,Z2242,Z3460,(R (R (R Z5133 u14 14) u78 78) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z5159 u14 14) u78 78) u107 107),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1040 u88 88),Z6560,(R Z1040 u88 88),(R Z1040 u88 88)⟩,(R (R u45 Z2312 45) u61 61),Z3574⟩,⟨⟨(R Z190 u100 100),(R Z5456 u103 103),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1385,(R Z7437 u80 80),Z1385,Z1385⟩,(R u49 Z2529 49),Z3880⟩,⟨⟨Z499,Z6008,Z499,Z499⟩,(R u29 Z1556 29),(R Z2786 u120 120),(R Z4929 u103 103)⟩,⟨⟨Z782,(R Z6328 u80 80),Z782,Z782⟩,(R Z1948 u40 40),(R u109 (R u93 Z3141 93) 109),(R (R Z5081 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5185 u14 14) u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1144 u88 88),Z6648,(R Z1144 u88 88),(R Z1144 u88 88)⟩,(R u45 Z2331 45),Z3641⟩,⟨⟨Z286,(R Z5561 u103 103),Z286,Z286⟩,⟨Z1434,(R (R Z7510 u24 24) u88 88),Z1434,Z1434⟩,(R u49 Z2578 49),(R (R (R Z4159 u14 14) u78 78) u103 103)⟩,⟨⟨Z531,Z6078,Z531,Z531⟩,(R (R Z1632 u24 24) u64 64),(R (R (R Z2865 u24 24) u40 40) u64 64),Z4977⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z6422,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R (R u104 (R (R Z2079 u100 100) u103 103) 104) u120 120),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z5100 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5252 u91 91) u107 107),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u29 Z1267 29),(R Z6708 u64 64),(R u29 Z1267 29),(R u29 Z1267 29)⟩,(R u45 Z2395 45),Z3733⟩,⟨⟨Z334,(R (R Z5674 u91 91) u107 107),Z334,Z334⟩,⟨(R u93 Z1484 93),(R (R Z7669 u24 24) u88 88),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u113 Z2617 113),(R Z4739 u91 91)⟩,⟨⟨Z573,(R Z6166 u64 64),Z573,Z573⟩,Z1734,Z2992,Z5027⟩,⟨⟨Z941,(R (R Z6466 u24 24) u88 88),Z941,Z941⟩,Z2187,Z3341,(R (R (R Z5119 u14 14) u78 78) u103 103)⟩⟩,⟨⟨⟨Z141,Z5347,Z141,Z141⟩,⟨Z1351,(R (R Z6980 u24 24) u88 88),Z1351,Z1351⟩,(R u113 Z2506 113),Z3827⟩,⟨⟨(R u104 Z392 104),(R (R Z5792 u103 103) u120 120),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1500,Z7748,Z1500,Z1500⟩,(R u113 Z2708 113),(R (R Z4904 u14 14) u78 78)⟩,⟨⟨(R Z617 u80 80),Z6258,(R Z617 u80 80),(R Z617 u80 80)⟩,Z1820,(R (R (R (R Z3050 u91 91) u107 107) u124 124) u127 127),(R (R (R Z5063 u14 14) u78 78) u100 100)⟩,⟨⟨Z998,Z6500,Z998,Z998⟩,(R u60 Z2248 60),Z3469,(R (R Z5139 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R (R Z5165 u14 14) u78 78) u103 103),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u29 Z1050 29),Z6574,(R u29 Z1050 29),(R u29 Z1050 29)⟩,(R u109 Z2317 109),Z3591⟩,⟨⟨(R u1 Z195 1),Z5501,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1416,(R (R Z7443 u64 64) u80 80),Z1416,Z1416⟩,(R u113 Z2549 113),Z3884⟩,⟨⟨(R Z506 u78 78),Z6024,(R Z506 u78 78),(R Z506 u78 78)⟩,(R u63 (R u29 Z1566 29) 63),Z2797,(R Z4940 u91 91)⟩,⟨⟨Z786,(R (R Z6354 u24 24) u88 88),Z786,Z786⟩,Z1969,(R (R Z3179 u61 61) u64 64),(R (R Z5086 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5197,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1167,Z6664,Z1167,Z1167⟩,(R u45 Z2337 45),Z3672⟩,⟨⟨(R Z298 u78 78),(R Z5593 u91 91),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1456,Z7562,Z1456,Z1456⟩,(R u49 Z2589 49),(R (R (R Z4174 u14 14) u78 78) u120 120)⟩,⟨⟨(R Z559 u91 91),Z6114,(R Z559 u91 91),(R Z559 u91 91)⟩,(R (R Z1656 u80 80) u88 88),(R u113 Z2927 113),(R (R Z4994 u91 91) u103 103)⟩,⟨⟨Z906,Z6434,Z906,Z906⟩,(R u109 Z2115 109),(R (R (R Z3311 u120 120) u124 124) u127 127),(R (R (R Z5105 u14 14) u78 78) u100 100)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5285 u103 103),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1307,Z6770,Z1307,Z1307⟩,(R u109 Z2412 109),Z3758⟩,⟨⟨(R Z348 u103 103),(R (R (R Z5694 u91 91) u107 107) u120 120),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R u93 Z1488 93),(R (R Z7676 u24 24) u88 88),(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u60 Z2645 60),(R (R Z4754 u14 14) u78 78)⟩,⟨⟨Z583,(R (R Z6188 u24 24) u88 88),Z583,Z583⟩,(R Z1759 u100 100),(R Z2996 u124 124),(R (R Z5032 u103 103) u120 120)⟩,⟨⟨Z968,(R (R Z6474 u24 24) u88 88),Z968,Z968⟩,Z2199,Z3359,(R (R (R Z5123 u14 14) u78 78) u120 120)⟩⟩,⟨⟨⟨Z165,(R Z5361 u91 91),Z165,Z165⟩,⟨Z1356,Z7323,Z1356,Z1356⟩,(R u113 Z2510 113),Z3854⟩,⟨⟨(R u65 Z434 65),(R Z5841 u107 107),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1505 29),(R Z7781 u64 64),(R u29 Z1505 29),(R u29 Z1505 29)⟩,Z2749,(R (R Z4908 u14 14) u78 78)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z6270,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,Z1827,(R u60 Z3056 60),(R (R (R Z5067 u14 14) u78 78) u107 107)⟩,⟨⟨Z1005,Z6520,Z1005,Z1005⟩,(R u60 Z2254 60),Z3495,(R (R Z5143 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z5150 u14 14) u78 78) u100 100),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1024,Z6534,Z1024,Z1024⟩,(R (R Z2291 u107 107) u124 124),Z3506⟩,⟨⟨Z175,(R Z5392 u103 103),Z175,Z175⟩,⟨Z1369,(R (R (R Z7427 u24 24) u80 80) u88 88),Z1369,Z1369⟩,(R u113 Z2515 113),Z3868⟩,⟨⟨Z455,Z5968,Z455,Z455⟩,⟨(R u93 Z1530 93),(R Z7826 u64 64),(R u93 Z1530 93),(R u93 Z1530 93)⟩,Z2778,(R (R (R Z4913 u14 14) u78 78) u103 103)⟩,⟨⟨Z748,(R Z6298 u80 80),Z748,Z748⟩,Z1838,(R u60 Z3067 60),(R (R Z5074 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z5172 u14 14) u78 78) u107 107),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1095,Z6592,Z1095,Z1095⟩,(R u109 Z2322 109),Z3618⟩,⟨⟨Z263,(R Z5534 u103 103),Z263,Z263⟩,⟨(R u60 Z1423 60),(R Z7468 u80 80),(R u60 Z1423 60),(R u60 Z1423 60)⟩,(R u113 Z2554 113),(R (R (R Z4144 u14 14) u78 78) u91 91)⟩,⟨⟨Z512,(R Z6042 u80 80),Z512,Z512⟩,(R u93 Z1582 93),(R (R Z2836 u103 103) u120 120),(R Z4962 u120 120)⟩,⟨⟨Z797,(R (R Z6404 u24 24) u88 88),Z797,Z797⟩,Z1995,Z3198,(R (R (R Z5092 u14 14) u78 78) u100 100)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5233,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1195 u88 88),Z6692,(R Z1195 u88 88),(R Z1195 u88 88)⟩,Z2382,Z3686⟩,⟨⟨Z310,(R Z5638 u107 107),Z310,Z310⟩,⟨(R u29 Z1469 29),(R (R Z7637 u24 24) u88 88),(R u29 Z1469 29),(R u29 Z1469 29)⟩,(R u113 Z2604 113),(R Z4265 u91 91)⟩,⟨⟨(R (R Z564 u91 91) u107 107),Z6126,(R (R Z564 u91 91) u107 107),(R (R Z564 u91 91) u107 107)⟩,(R u49 (R u1 Z1678 1) 49),(R u60 Z2958 60),(R Z5004 u103 103)⟩,⟨⟨Z929,(R Z6446 u64 64),Z929,Z929⟩,Z2156,Z3319,(R (R Z5110 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z5301 u107 107),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1335,Z6809,Z1335,Z1335⟩,(R Z2458 u64 64),Z3764⟩,⟨⟨Z353,(R (R Z5766 u100 100) u103 103),Z353,Z353⟩,⟨(R u93 Z1493 93),(R (R (R Z7684 u24 24) u64 64) u88 88),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R (R (R Z2675 u100 100) u120 120) u124 124),(R (R (R Z4762 u14 14) u78 78) u107 107)⟩,⟨⟨Z601,Z6228,Z601,Z601⟩,Z1788,(R u60 Z3009 60),(R Z5052 u120 120)⟩,⟨⟨(R Z984 u91 91),(R (R Z6484 u24 24) u88 88),(R Z984 u91 91),(R Z984 u91 91)⟩,Z2212,Z3385,(R (R (R (R Z5130 u14 14) u78 78) u91 91) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z5155 u14 14) u78 78) u100 100),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1035,Z6546,Z1035,Z1035⟩,(R u45 Z2298 45),Z3542⟩,⟨⟨Z184,(R Z5437 u107 107),Z184,Z184⟩,⟨Z1382,(R (R (R Z7432 u24 24) u80 80) u88 88),Z1382,Z1382⟩,(R u49 Z2525 49),Z3876⟩,⟨⟨Z488,Z5992,Z488,Z488⟩,⟨Z1553,(R Z7851 u64 64),Z1553,Z1553⟩,(R Z2783 u120 120),(R (R (R Z4917 u14 14) u78 78) u120 120)⟩,⟨⟨(R Z773 u80 80),(R Z6316 u80 80),(R Z773 u80 80),(R Z773 u80 80)⟩,(R Z1920 u103 103),(R (R u60 Z3075 60) u64 64),(R (R (R Z5078 u14 14) u78 78) u100 100)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R (R Z5179 u14 14) u78 78) u107 107) u120 120),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1140,Z6632,Z1140,Z1140⟩,(R u109 Z2326 109),Z3635⟩,⟨⟨Z276,(R Z5546 u100 100),Z276,Z276⟩,⟨(R u60 Z1431 60),(R (R Z7485 u64 64) u80 80),(R u60 Z1431 60),(R u60 Z1431 60)⟩,(R u113 Z2558 113),(R (R (R Z4152 u14 14) u78 78) u100 100)⟩,⟨⟨Z524,Z6062,Z524,Z524⟩,(R Z1629 u64 64),(R (R Z2861 u40 40) u64 64),(R Z4971 u103 103)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z6412,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R Z2001 u40 40),Z3209,(R (R (R Z5096 u14 14) u78 78) u107 107)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z5247 u91 91),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1199 u88 88),(R Z6698 u64 64),(R Z1199 u88 88),(R Z1199 u88 88)⟩,(R u45 Z2386 45),Z3719⟩,⟨⟨Z323,(R (R (R Z5666 u91 91) u100 100) u107 107),Z323,Z323⟩,⟨(R u29 Z1475 29),(R (R (R Z7642 u24 24) u64 64) u88 88),(R u29 Z1475 29),(R u29 Z1475 29)⟩,(R u113 Z2614 113),Z4336⟩,⟨⟨Z569,Z6154,Z569,Z569⟩,(R u113 (R u65 Z1704 65) 113),Z2989,(R (R Z5015 u100 100) u107 107)⟩,⟨⟨Z933,(R (R Z6456 u24 24) u88 88),Z933,Z933⟩,Z2184,Z3333,(R (R Z5116 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5330 u100 100),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1346,(R Z6855 u64 64),Z1346,Z1346⟩,(R u104 Z2469 104),Z3799⟩,⟨⟨Z380,(R (R Z5779 u100 100) u120 120),Z380,Z380⟩,⟨(R u93 Z1497 93),Z7734,(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R (R (R Z2679 u100 100) u120 120) u124 124),(R Z4772 u91 91)⟩,⟨⟨Z611,(R (R Z6248 u24 24) u88 88),Z611,Z611⟩,(R (R (R Z1813 u100 100) u103 103) u107 107),(R (R (R Z3047 u91 91) u124 124) u127 127),(R (R Z5060 u14 14) u78 78)⟩,⟨⟨Z989,(R (R (R Z6492 u24 24) u64 64) u88 88),Z989,Z989⟩,Z2243,Z3463,(R (R (R (R Z5134 u14 14) u78 78) u91 91) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5160 u14 14) u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1041 u88 88),Z6562,(R Z1041 u88 88),(R Z1041 u88 88)⟩,(R u109 Z2313 109),Z3575⟩,⟨⟨(R Z191 u100 100),(R Z5460 u120 120),(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z1413,(R Z7438 u80 80),Z1413,Z1413⟩,(R u49 Z2530 49),Z3881⟩,⟨⟨Z500,Z6012,Z500,Z500⟩,(R u63 (R u29 Z1557 29) 63),Z2787,(R Z4931 u107 107)⟩,⟨⟨Z783,(R Z6334 u80 80),Z783,Z783⟩,(R u104 Z1962 104),(R u109 (R u93 Z3150 93) 109),(R (R (R Z5082 u14 14) u78 78) u107 107)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z5188 u14 14) u78 78) u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1145 u88 88),(R Z6649 u64 64),(R Z1145 u88 88),(R Z1145 u88 88)⟩,(R u45 Z2332 45),Z3642⟩,⟨⟨Z289,(R (R Z5573 u107 107) u120 120),Z289,Z289⟩,⟨Z1450,(R (R (R Z7511 u24 24) u64 64) u88 88),Z1450,Z1450⟩,(R u49 Z2579 49),(R (R (R Z4160 u14 14) u78 78) u103 103)⟩,⟨⟨Z536,Z6080,Z536,Z536⟩,Z1639,(R (R (R Z2866 u24 24) u40 40) u64 64),(R Z4979 u91 91)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z6424,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R (R u104 (R (R Z2081 u100 100) u103 103) 104) u120 120),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R Z5102 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z5254 u91 91) u120 120),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u93 Z1286 93),(R Z6710 u64 64),(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u63 (R u45 Z2396 45) 63),Z3735⟩,⟨⟨Z340,(R (R (R Z5681 u91 91) u103 103) u107 107),Z340,Z340⟩,⟨(R u93 Z1485 93),(R (R Z7671 u24 24) u88 88),(R u93 Z1485 93),(R u93 Z1485 93)⟩,Z2628,Z4740⟩,⟨⟨Z576,(R Z6174 u80 80),Z576,Z576⟩,Z1735,(R Z2993 u124 124),(R Z5029 u103 103)⟩,⟨⟨Z959,(R (R Z6468 u24 24) u88 88),Z959,Z959⟩,Z2188,Z3351,(R (R Z5120 u14 14) u78 78)⟩⟩,⟨⟨⟨Z162,(R (R Z5353 u91 91) u100 100),Z162,Z162⟩,⟨Z1353,(R Z7033 u64 64),Z1353,Z1353⟩,(R u113 Z2507 113),Z3829⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R Z5807 u120 120),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u29 Z1501 29),(R Z7758 u64 64),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u113 Z2714 113),(R (R Z4905 u14 14) u78 78)⟩,⟨⟨Z618,Z6260,Z618,Z618⟩,Z1821,(R (R (R Z3051 u91 91) u107 107) u127 127),(R (R Z5064 u14 14) u78 78)⟩,⟨⟨Z999,Z6508,Z999,Z999⟩,Z2249,Z3470,(R (R (R Z5140 u14 14) u78 78) u103 103)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R (R (R Z5166 u14 14) u78 78) u103 103) u107 107),Z35,Z35⟩,⟨(R u93 Z1070 93),Z6576,(R u93 Z1070 93),(R u93 Z1070 93)⟩,(R u109 Z2318 109),Z3596⟩,⟨⟨(R u65 Z221 65),(R (R Z5522 u91 91) u100 100),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u60 Z1417 60),(R Z7444 u80 80),(R u60 Z1417 60),(R u60 Z1417 60)⟩,(R u113 Z2550 113),Z3885⟩,⟨⟨(R Z507 u78 78),(R Z6028 u64 64),(R Z507 u78 78),(R Z507 u78 78)⟩,(R u29 Z1567 29),(R u63 Z2801 63),Z4941⟩,⟨⟨Z787,(R (R Z6356 u24 24) u88 88),Z787,Z787⟩,Z1975,(R (R Z3180 u61 61) u64 64),(R (R Z5088 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5203,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1170 u24 24),Z6666,(R Z1170 u24 24),(R Z1170 u24 24)⟩,(R u109 Z2358 109),Z3675⟩,⟨⟨(R Z299 u78 78),(R Z5612 u100 100),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R (R Z1461 u91 91) u124 124),(R (R (R Z7577 u24 24) u64 64) u88 88),(R (R Z1461 u91 91) u124 124),(R (R Z1461 u91 91) u124 124)⟩,(R u49 Z2590 49),(R (R (R Z4175 u14 14) u78 78) u120 120)⟩,⟨⟨(R Z560 u107 107),Z6118,(R Z560 u107 107),(R Z560 u107 107)⟩,(R (R Z1657 u80 80) u88 88),(R u113 Z2933 113),(R Z4997 u91 91)⟩,⟨⟨Z907,Z6436,Z907,Z907⟩,(R u109 Z2116 109),(R (R (R Z3312 u120 120) u124 124) u127 127),(R (R Z5106 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5286 u103 103) u107 107),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1315,(R Z6782 u80 80),Z1315,Z1315⟩,(R (R (R Z2433 u103 103) u107 107) u127 127),Z3759⟩,⟨⟨(R Z349 u103 103),(R (R Z5698 u91 91) u120 120),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u93 Z1489 93),(R (R (R Z7677 u24 24) u64 64) u88 88),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u60 Z2646 60),(R (R Z4755 u14 14) u78 78)⟩,⟨⟨Z594,Z6194,Z594,Z594⟩,(R Z1761 u100 100),(R Z2998 u124 124),(R Z5034 u103 103)⟩,⟨⟨Z969,(R (R Z6476 u24 24) u88 88),Z969,Z969⟩,Z2203,Z3373,(R (R Z5125 u14 14) u78 78)⟩⟩,⟨⟨⟨Z166,(R (R Z5374 u100 100) u103 103),Z166,Z166⟩,⟨Z1357,Z7351,Z1357,Z1357⟩,(R u113 Z2511 113),Z3860⟩,⟨⟨(R u65 Z441 65),(R (R Z5853 u107 107) u120 120),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1507 29),(R Z7786 u64 64),(R u29 Z1507 29),(R u29 Z1507 29)⟩,Z2750,(R (R (R Z4909 u14 14) u78 78) u91 91)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z6272,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,Z1828,(R u60 Z3060 60),(R (R Z5068 u14 14) u78 78)⟩,⟨⟨Z1009,Z6524,Z1009,Z1009⟩,(R u60 Z2259 60),Z3498,(R (R (R Z5144 u14 14) u78 78) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R (R (R Z5151 u14 14) u78 78) u100 100) u107 107),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1029,Z6536,Z1029,Z1029⟩,(R (R (R Z2293 u100 100) u107 107) u124 124),Z3531⟩,⟨⟨Z178,(R Z5403 u107 107),Z178,Z178⟩,⟨Z1370,(R (R (R Z7428 u24 24) u80 80) u88 88),Z1370,Z1370⟩,(R u113 Z2521 113),Z3873⟩,⟨⟨(R Z482 u14 14),Z5980,(R Z482 u14 14),(R Z482 u14 14)⟩,⟨(R u93 Z1531 93),Z7828,(R u93 Z1531 93),(R u93 Z1531 93)⟩,Z2780,(R (R Z4914 u14 14) u78 78)⟩,⟨⟨Z750,(R Z6300 u80 80),Z750,Z750⟩,(R u45 Z1873 45),(R u60 Z3068 60),(R (R Z5075 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z5174 u14 14) u78 78) u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1101,Z6594,Z1101,Z1101⟩,(R u109 Z2323 109),Z3619⟩,⟨⟨(R Z269 u14 14),(R Z5536 u107 107),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u60 Z1426 60),(R Z7471 u80 80),(R u60 Z1426 60),(R u60 Z1426 60)⟩,(R u113 Z2555 113),(R (R Z4147 u14 14) u78 78)⟩,⟨⟨Z518,Z6046,Z518,Z518⟩,(R u93 Z1593 93),(R (R (R Z2837 u103 103) u120 120) u127 127),Z4964⟩,⟨⟨(R Z798 u14 14),Z6406,(R Z798 u14 14),(R Z798 u14 14)⟩,Z1996,Z3206,(R (R Z5093 u14 14) u78 78)⟩⟩,⟨⟨⟨Z87,(R Z5235 u91 91),Z87,Z87⟩,⟨(R Z1196 u88 88),Z6693,(R Z1196 u88 88),(R Z1196 u88 88)⟩,(R u45 Z2383 45),Z3688⟩,⟨⟨Z319,(R Z5654 u91 91),Z319,Z319⟩,⟨(R u29 Z1470 29),(R (R Z7639 u24 24) u88 88),(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u113 Z2605 113),(R Z4273 u100 100)⟩,⟨⟨Z565,Z6134,Z565,Z565⟩,(R u49 (R u1 Z1679 1) 49),(R u60 Z2959 60),Z5005⟩,⟨⟨Z930,(R (R Z6450 u24 24) u88 88),Z930,Z930⟩,Z2176,Z3320,(R (R (R Z5111 u14 14) u78 78) u120 120)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5303 u120 120),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1337,(R (R Z6827 u24 24) u88 88),Z1337,Z1337⟩,(R (R Z2459 u40 40) u64 64),Z3767⟩,⟨⟨Z354,(R Z5769 u100 100),Z354,Z354⟩,⟨(R u93 Z1494 93),(R (R (R Z7686 u24 24) u64 64) u88 88),(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R (R Z2676 u120 120) u124 124),(R (R Z4763 u14 14) u78 78)⟩,⟨⟨Z605,Z6238,Z605,Z605⟩,Z1789,(R u63 Z3011 63),(R (R Z5057 u14 14) u78 78)⟩,⟨⟨Z985,(R (R Z6486 u24 24) u88 88),Z985,Z985⟩,Z2214,Z3417,(R (R (R Z5131 u14 14) u78 78) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z5157 u14 14) u78 78) u103 103),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1036 u88 88),Z6548,(R Z1036 u88 88),(R Z1036 u88 88)⟩,(R u45 Z2299 45),Z3543⟩,⟨⟨Z188,Z5441,Z188,Z188⟩,⟨Z1383,(R (R (R (R Z7433 u24 24) u64 64) u80 80) u88 88),Z1383,Z1383⟩,(R u49 Z2526 49),Z3877⟩,⟨⟨Z489,Z5996,Z489,Z489⟩,(R u29 Z1554 29),(R Z2784 u120 120),(R (R Z4919 u14 14) u78 78)⟩,⟨⟨(R Z774 u80 80),(R Z6322 u80 80),(R Z774 u80 80),(R Z774 u80 80)⟩,Z1924,(R (R u60 Z3077 60) u64 64),(R (R Z5079 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z5181 u14 14) u78 78) u107 107),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1142 u88 88),Z6640,(R Z1142 u88 88),(R Z1142 u88 88)⟩,(R u109 Z2328 109),Z3637⟩,⟨⟨Z277,(R Z5549 u100 100),Z277,Z277⟩,⟨(R u60 Z1432 60),(R (R Z7506 u24 24) u88 88),(R u60 Z1432 60),(R u60 Z1432 60)⟩,Z2575,(R (R Z4156 u14 14) u78 78)⟩,⟨⟨Z525,Z6066,Z525,Z525⟩,(R (R Z1630 u24 24) u64 64),(R (R Z2862 u24 24) u64 64),(R Z4973 u107 107)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z6414,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R u104 Z2071 104),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z5097 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5249 u91 91),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1200,(R Z6700 u64 64),Z1200,Z1200⟩,(R u45 Z2393 45),Z3721⟩,⟨⟨Z329,(R (R Z5667 u91 91) u100 100),Z329,Z329⟩,⟨(R u29 Z1477 29),(R (R Z7667 u24 24) u88 88),(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u113 Z2615 113),(R Z4338 u103 103)⟩,⟨⟨Z570,Z6156,Z570,Z570⟩,Z1712,Z2990,(R Z5021 u103 103)⟩,⟨⟨Z934,(R (R Z6458 u24 24) u88 88),Z934,Z934⟩,Z2185,Z3335,(R (R (R Z5117 u14 14) u78 78) u100 100)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5332 u103 103),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1347,Z6872,Z1347,Z1347⟩,(R u104 Z2478 104),Z3823⟩,⟨⟨(R u104 Z383 104),(R Z5781 u100 100),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R u93 Z1498 93),Z7735,(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R (R (R Z2680 u100 100) u120 120) u124 124),Z4773⟩,⟨⟨(R Z612 u80 80),Z6250,(R Z612 u80 80),(R Z612 u80 80)⟩,(R (R Z1815 u100 100) u107 107),(R (R (R (R Z3048 u91 91) u107 107) u124 124) u127 127),(R (R (R Z5061 u14 14) u78 78) u91 91)⟩,⟨⟨Z992,Z6496,Z992,Z992⟩,(R u60 Z2245 60),Z3464,(R (R (R Z5136 u14 14) u78 78) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z5161 u14 14) u78 78) u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1042,Z6564,Z1042,Z1042⟩,(R u109 Z2314 109),Z3579⟩,⟨⟨(R Z192 u100 100),Z5476,(R Z192 u100 100),(R Z192 u100 100)⟩,⟨Z1414,(R Z7441 u80 80),Z1414,Z1414⟩,(R u49 Z2531 49),Z3882⟩,⟨⟨Z501,Z6016,Z501,Z501⟩,(R u29 Z1564 29),(R u63 Z2795 63),Z4932⟩,⟨⟨Z784,(R Z6336 u80 80),Z784,Z784⟩,(R u104 Z1963 104),(R u109 (R u93 Z3151 93) 109),(R (R Z5083 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5194,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1147 u88 88),(R Z6652 u64 64),(R Z1147 u88 88),(R Z1147 u88 88)⟩,(R u45 Z2334 45),Z3649⟩,⟨⟨(R Z295 u78 78),Z5579,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1451,Z7546,Z1451,Z1451⟩,(R u49 Z2587 49),(R (R (R Z4167 u14 14) u78 78) u107 107)⟩,⟨⟨Z539,Z6094,Z539,Z539⟩,Z1645,(R u49 Z2895 49),Z4980⟩,⟨⟨Z894,Z6426,Z894,Z894⟩,(R (R u104 (R Z2082 u100 100) 104) u120 120),(R u63 (R Z3237 u61 61) 63),(R (R (R Z5103 u14 14) u78 78) u91 91)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z5256 u91 91),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u93 Z1287 93),(R Z6712 u64 64),(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u45 Z2397 45),Z3738⟩,⟨⟨Z343,(R (R Z5682 u91 91) u103 103),Z343,Z343⟩,⟨(R u93 Z1486 93),(R (R Z7673 u24 24) u88 88),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u60 Z2633 60),(R (R Z4751 u14 14) u78 78)⟩,⟨⟨Z579,Z6182,Z579,Z579⟩,Z1736,(R Z2994 u124 124),(R (R Z5030 u103 103) u107 107)⟩,⟨⟨Z960,(R (R Z6470 u24 24) u88 88),Z960,Z960⟩,Z2197,Z3352,(R (R (R Z5121 u14 14) u78 78) u107 107)⟩⟩,⟨⟨⟨Z163,(R (R Z5355 u91 91) u103 103),Z163,Z163⟩,⟨Z1354,(R (R Z7114 u24 24) u88 88),Z1354,Z1354⟩,(R u113 Z2508 113),Z3830⟩,⟨⟨Z406,Z5809,Z406,Z406⟩,⟨(R u29 Z1502 29),Z7776,(R u29 Z1502 29),(R u29 Z1502 29)⟩,Z2734,(R (R Z4906 u14 14) u78 78)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z6266,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,Z1822,(R u60 Z3054 60),(R (R (R Z5065 u14 14) u78 78) u103 103)⟩,⟨⟨Z1003,Z6512,Z1003,Z1003⟩,(R u60 Z2250 60),Z3488,(R (R Z5141 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R (R Z5167 u14 14) u78 78) u103 103),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u93 Z1076 93),Z6578,(R u93 Z1076 93),(R u93 Z1076 93)⟩,(R u109 Z2319 109),Z3613⟩,⟨⟨(R u65 Z232 65),(R (R Z5524 u91 91) u103 103),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1418,(R Z7447 u80 80),Z1418,Z1418⟩,(R u113 Z2551 113),Z3886⟩,⟨⟨(R Z508 u78 78),Z6030,(R Z508 u78 78),(R Z508 u78 78)⟩,(R u63 (R u29 Z1568 29) 63),(R u63 Z2807 63),(R Z4942 u100 100)⟩,⟨⟨Z794,Z6362,Z794,Z794⟩,Z1989,(R (R Z3181 u61 61) u64 64),(R (R Z5089 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5206,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1171 u24 24),Z6668,(R Z1171 u24 24),(R Z1171 u24 24)⟩,(R u109 Z2360 109),Z3680⟩,⟨⟨Z300,(R Z5615 u100 100),Z300,Z300⟩,⟨(R (R Z1462 u91 91) u124 124),Z7623,(R (R Z1462 u91 91) u124 124),(R (R Z1462 u91 91) u124 124)⟩,(R u49 Z2591 49),(R (R (R Z4176 u14 14) u78 78) u120 120)⟩,⟨⟨(R (R Z561 u91 91) u107 107),Z6120,(R (R Z561 u91 91) u107 107),(R (R Z561 u91 91) u107 107)⟩,(R (R Z1658 u80 80) u88 88),(R u113 Z2939 113),(R (R Z4998 u91 91) u120 120)⟩,⟨⟨Z920,Z6440,Z920,Z920⟩,Z2136,(R (R Z3314 u120 120) u127 127),(R (R (R Z5107 u14 14) u78 78) u103 103)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5287 u103 103),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1322,(R Z6783 u80 80),Z1322,Z1322⟩,Z2435,Z3761⟩,⟨⟨(R Z350 u103 103),(R (R Z5728 u103 103) u120 120),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R u93 Z1490 93),(R (R Z7680 u24 24) u88 88),(R u93 Z1490 93),(R u93 Z1490 93)⟩,Z2647,(R (R (R Z4756 u14 14) u78 78) u91 91)⟩,⟨⟨Z595,Z6198,Z595,Z595⟩,(R Z1762 u100 100),Z2999,(R Z5036 u107 107)⟩,⟨⟨Z972,(R (R Z6478 u24 24) u88 88),Z972,Z972⟩,Z2204,Z3375,(R (R (R Z5127 u14 14) u78 78) u91 91)⟩⟩,⟨⟨⟨Z167,(R Z5375 u100 100),Z167,Z167⟩,⟨Z1358,(R (R (R Z7411 u24 24) u80 80) u88 88),Z1358,Z1358⟩,(R u113 Z2512 113),Z3861⟩,⟨⟨(R u65 Z446 65),(R Z5864 u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1509 29),Z7787,(R u29 Z1509 29),(R u29 Z1509 29)⟩,Z2754,(R (R Z4910 u14 14) u78 78)⟩,⟨⟨Z724,Z6278,Z724,Z724⟩,Z1832,(R u60 Z3061 60),(R (R (R Z5069 u14 14) u78 78) u120 120)⟩,⟨⟨Z1017,Z6525,Z1017,Z1017⟩,(R u60 Z2261 60),Z3501,(R (R Z5146 u14 14) u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17153 ok17153)
