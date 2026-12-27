import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1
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
private def s36483 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 3293509) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 127005875298439) (lf 6715371533333206204444) (lf 127005875298439) (lf 127005875298439)) (node (lf 57729259986953) (lf 810743595673223214) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638241477) (lf 7305586271203111387150) (lf 15638241477) (lf 15638241477))) (node (node (lf 110512261111943) (lf 3416479) (lf 110512261111943) (lf 110512261111943)) (node (lf 131403384971407) (lf 9298239962830412316700) (lf 131403384971407) (lf 131403384971407)) (node (lf 130306960629901) (lf 954862082686828596) (lf 130306960629901) (lf 130306960629901)) (node (lf 68726792429645) (lf 936857585150640164) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 14161207443) (lf 107213927071788) (lf 14161207443) (lf 14161207443)) (node (lf 11437512784544503480342) (lf 9298239963929923944478) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1761367) (lf 9298077857433082495048) (lf 1761367) (lf 1761367)) (node (lf 8389566565) (lf 972891882009591878) (lf 8389566565) (lf 8389566565))) (node (node (lf 10478164998020038606860) (lf 918844288233209928) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12953575583) (lf 9298239969427482083368) (lf 12953575583) (lf 12953575583)) (node (lf 1827027) (lf 7305586267904576503816) (lf 1827027) (lf 1827027)) (lf 3162371))) (node (node (node (lf 2483101701) (lf 3424597) (lf 2483101701) (lf 2483101701)) (node (lf 92919941079177) (lf 8855211860285916020764) (lf 92919941079177) (lf 92919941079177)) (node (lf 128107668906183) (lf 7822284274044454305838) (lf 128107668906183) (lf 128107668906183)) (node (lf 7986798663) (lf 1071971070053826574) (lf 7986798663) (lf 7986798663))) (node (node (lf 7453250302387237781643) (lf 878307490923020316) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 368681) (lf 7822194193255813709854) (lf 368681) (lf 368681)) (node (lf 16107839692) (lf 7822284278442500816950) (lf 16107839692) (lf 16107839692)) (node (lf 130307497500845) (lf 936857585284857894) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 99516339626117) (lf 963877534318641198) (lf 99516339626117) (lf 99516339626117)) (node (lf 9076653869361651925142) (lf 7379481348182792060968) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122610110881943) (lf 1135019264605683788) (lf 122610110881943) (lf 122610110881943)) (node (lf 1103514964915290292) (lf 1108015264664830060) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 14966579343) (lf 112163273048140) (lf 14966579343) (lf 14966579343)) (node (lf 614467) (lf 7822230229749414133804) (lf 614467) (lf 614467)) (node (lf 14832804045) (lf 1098979473275912200) (lf 14832804045) (lf 14832804045)) (lf 3277079))) (node (node (node (lf 13221666949) (lf 3490145) (lf 13221666949) (lf 13221666949)) (node (lf 3154468875) (lf 810733700068573212) (lf 3154468875) (lf 3154468875)) (node (lf 8560262138234951729288) (lf 1135002771931119662) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7584161833) (lf 936856484565254164) (lf 7584161833) (lf 7584161833))) (node (node (lf 774704907278172292) (lf 774706001822973982) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 16308953267) (lf 7527082316872943042590) (lf 16308953267) (lf 16308953267)) (node (lf 46734814781461) (lf 8855392018564662329398) (lf 46734814781461) (lf 46734814781461)) (node (lf 132507192058031) (lf 1044943977549987910) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 84023517546408279781031942) (lf 98966986031156) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 499739) (lf 7896026211044618059816) (lf 499739) (lf 499739)) (node (lf 5973401685) (lf 9298239994716249522262) (lf 5973401685) (lf 5973401685)) (lf 1112522164304265398)) (node (node (lf 29140078370853) (lf 116554675683395) (lf 29140078370853) (lf 29140078370853)) (node (lf 125908377215173) (lf 7822284272944942678060) (lf 125908377215173) (lf 125908377215173)) (node (lf 1826975) (lf 9076770936559321677832) (lf 1826975) (lf 1826975)) (lf 3178789))) (node (node (node (lf 13355786375) (lf 3309935) (lf 13355786375) (lf 13355786375)) (node (lf 130303739125901) (lf 7896125283639350624284) (lf 130303739125901) (lf 130303739125901)) (node (lf 12249124496039062568972) (lf 8855256909476329340980) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7449976939) (lf 1071957876451164182) (lf 7449976939) (lf 7449976939))) (node (node (lf 96217938911367) (lf 1080950779504255006) (lf 96217938911367) (lf 96217938911367)) (node (lf 134702591025317) (lf 7896125284738862252062) (lf 134702591025317) (lf 134702591025317)) (node (lf 121510599237829) (lf 954868679756595264) (lf 121510599237829) (lf 121510599237829)) (node (lf 16175194321) (lf 1099005864776204392) (lf 16175194321) (lf 16175194321))) (node (node (lf 5972860937) (lf 918839882200645667) (lf 5972860937) (lf 5972860937)) (node (lf 8389140541) (lf 8855337967672552390696) (lf 8389140541) (lf 8389140541)) (node (lf 119311374647496) (lf 118761215451224) (lf 119311374647496) (lf 119311374647496)) (lf 16980549869)) (node (node (lf 8412526040113556504708) (lf 138549404860512) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 98531217821735768159698950) (lf 1080958476085739564) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1990891) (lf 1071957875780075532) (lf 1990891) (lf 1990891)) (lf 3359031)))) (node (node (node (node (lf 1597573) (lf 3260743) (lf 1597573) (lf 1597573)) (node (lf 8486322021408760414342) (lf 7822176177757792567324) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 57730333745161) (lf 8855247898978539700270) (lf 57730333745161) (lf 57730333745161)) (node (lf 15906676901) (lf 936838891976294414) (lf 15906676901) (lf 15906676901))) (node (node (lf 900812293645844612) (lf 3539325) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1071961176664260774) (lf 7527028273677414498334) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8707854109071898132620) (lf 954862083492184116) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 110016382146554406048989228) (lf 1044949473765949476) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1946329107) (lf 94564442988588) (lf 1946329107) (lf 1946329107)) (node (lf 135802505339063) (lf 7084324435803647606824) (lf 135802505339063) (lf 135802505339063)) (node (lf 65426781003847) (lf 1080973869248675912) (lf 65426781003847) (lf 65426781003847)) (node (lf 7852433461) (lf 1107999870830952518) (lf 7852433461) (lf 7852433461))) (node (node (lf 990878240020267148) (lf 109957605818403) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1564855) (lf 7379481350381815316524) (lf 1564855) (lf 1564855)) (node (lf 999920077649821850) (lf 7969732104954111623176) (lf 999920077649821850) (lf 999920077649821850)) (lf 3350935))) (node (node (node (lf 4630618117) (lf 3424599) (lf 4630618117) (lf 4630618117)) (node (lf 128104447402121) (lf 7084333436405832597532) (lf 128104447402121) (lf 128104447402121)) (node (lf 128107132035269) (lf 9298023799943902789678) (lf 128107132035269) (lf 128107132035269)) (node (lf 16577798375) (lf 9003056021156922195982) (lf 16577798375) (lf 16577798375))) (node (node (lf 24740957888523) (lf 107212853329948) (lf 24740957888523) (lf 24740957888523)) (node (lf 532521) (lf 9297933719155262193694) (lf 532521) (lf 532521)) (node (lf 5839167571) (lf 7822320307239519846454) (lf 5839167571) (lf 5839167571)) (node (lf 8855504637150434525356) (lf 1071971071664439334) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 810733704834072708) (lf 1080959575597105187) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 106115288719541) (lf 783718700582027304) (lf 106115288719541) (lf 106115288719541)) (node (lf 135804116164807) (lf 117654187327566) (lf 135804116164807) (lf 135804116164807)) (node (lf 7986896951) (lf 9076861052532334362712) (lf 7986896951) (lf 7986896951))) (node (node (lf 1294492) (lf 1135019269370642508) (lf 1294492) (lf 1294492)) (node (lf 1663171) (lf 9297969755648862617644) (lf 1663171) (lf 1663171)) (node (lf 14832738461) (lf 7969876220142187741192) (lf 14832738461) (lf 14832738461)) (lf 3522841))) (node (node (node (lf 1543577607) (lf 3195235) (lf 1543577607) (lf 1543577607)) (node (lf 15772000427) (lf 8855247889082935050268) (lf 15772000427) (lf 15772000427)) (node (lf 5302231115) (lf 9298113871936450363438) (lf 5302231115) (lf 5302231115)) (node (lf 132506789404841) (lf 9076861015148939018260) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 918828892453707908) (lf 878300893987373086) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 64324987297813) (lf 810734800788160542) (lf 64324987297813) (lf 64324987297813)) (node (lf 64327135043605) (lf 9298122883533751631926) (lf 64327135043605) (lf 64327135043605)) (node (lf 1080995317913796782) (lf 127557308973160) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 100615985488007) (lf 1135014320561684532) (lf 100615985488007) (lf 100615985488007)) (node (lf 516123) (lf 7379562412976084877352) (lf 516123) (lf 516123)) (node (lf 5973401673) (lf 114359141621780) (lf 5973401673) (lf 5973401673)) (lf 7852597337)) (node (node (lf 88255274414894044026257412) (lf 1135023662652096579) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 117111747289221) (lf 9298023798844391161900) (lf 117111747289221) (lf 117111747289221)) (node (lf 193520556818524) (lf 7969633027961332547596) (lf 193520556818524) (lf 193520556818524)) (lf 3326245))) (node (node (node (lf 11208417415) (lf 3252619) (lf 11208417415) (lf 11208417415)) (node (lf 129753983303820) (lf 954848888547295260) (lf 129753983303820) (lf 129753983303820)) (node (lf 114912724082829) (lf 864790089736650804) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040943819) (lf 972891878788366358) (lf 16040943819) (lf 16040943819))) (node (node (lf 95668115988618) (lf 878307491728326696) (lf 95668115988618) (lf 95668115988618)) (node (lf 1098979476296319140) (lf 963857187447881758) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 119311307415701) (lf 1135012667535769664) (lf 119311307415701) (lf 119311307415701)) (node (lf 1085498367919587536) (lf 936857587298123844) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 153937533648904) (lf 107215269249088) (lf 153937533648904) (lf 153937533648904)) (node (lf 4094009373) (lf 9298077839840896450600) (lf 4094009373) (lf 4094009373)) (node (lf 778333) (lf 6124949611188743929864) (lf 778333) (lf 778333)) (lf 2023663)) (node (node (lf 88859811084653856798556166) (lf 1135039060579942512) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 127008023044231) (lf 8855392013067104190508) (lf 127008023044231) (lf 127008023044231)) (node (lf 1876069) (lf 7969876222341210996748) (lf 1876069) (lf 1876069)) (lf 3359035)))) (node (node (node (node (lf 1597575) (lf 3457353) (lf 1597575) (lf 1597575)) (node (lf 22542605918217) (lf 9297915703657241051164) (lf 22542605918217) (lf 22542605918217)) (node (lf 12101532535098123517960) (lf 7822239238048180518958) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 9003074085041038983332) (lf 972878684111962126) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1138699) (lf 878288799225069596) (lf 1138699) (lf 1138699)) (node (lf 8781505959233624260750) (lf 8855193846986918133790) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 61028197523471) (lf 8855401024664405458996) (lf 61028197523471) (lf 61028197523471)) (node (lf 139104127639725) (lf 1107999868549251108) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 5704491029) (lf 1135014320024813612) (lf 5704491029) (lf 5704491029)) (node (lf 100617327796375) (lf 7822194198753371848744) (lf 100617327796375) (lf 100617327796375)) (node (lf 103366625961301253300994070) (lf 1135019264605536332) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 134706483601589) (lf 1062968273274765400) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 10551960965571011592206) (lf 1135017065582231619) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1581121) (lf 7895990184446622285868) (lf 1581121) (lf 1581121)) (node (lf 8389402717) (lf 7969741112153366380552) (lf 8389402717) (lf 8389402717)) (lf 3514795))) (node (node (node (lf 9463472261) (lf 3440987) (lf 9463472261) (lf 9463472261)) (node (lf 128105521160329) (lf 7895990175650529263644) (lf 128105521160329) (lf 128105521160329)) (node (lf 128106595131529) (lf 7822338317239982850094) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040911047) (lf 828752501322055700) (lf 16040911047) (lf 16040911047))) (node (node (lf 42334217805837) (lf 89620667432988) (lf 42334217805837) (lf 42334217805837)) (node (lf 11216124835161132335144) (lf 7527055295275178770462) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 16309199059) (lf 7896125297933001785398) (lf 16309199059) (lf 16309199059)) (node (lf 1957999) (lf 891820490707484740) (lf 1957999) (lf 1957999))) (node (node (lf 954862087519248516) (lf 864790088797028387) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 864792845495992488) (lf 7822230227550390878248) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 9076798002144061571270) (lf 1135039055815114830) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 13798700558169410289718)) (node (node (lf 303139) (lf 117660831105102) (lf 303139) (lf 303139)) (node (lf 97926681115943860034904130) (lf 7822239236948668891180) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 6510338135) (lf 8560181037701221892104) (lf 6510338135) (lf 6510338135)) (lf 3473693))) (node (node (node (lf 2617368583) (lf 3178857) (lf 2617368583) (lf 2617368583)) (node (lf 1417261) (lf 8855256896282189807644) (lf 1417261) (lf 1417261)) (node (lf 15772246155) (lf 1080959575597514798) (lf 15772246155) (lf 15772246155)) (node (lf 128108474212521) (lf 9076536757075279380502) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 5301723147) (lf 918821190502998046) (lf 5301723147) (lf 5301723147)) (node (lf 11363716799950764670996) (lf 7822239229252087496734) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 102762974708232082422267924) (lf 900825485033406528) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 7584211049) (lf 135253890367606) (lf 7584211049) (lf 7584211049))) (node (node (lf 819742003734659206) (lf 963870381587324982) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1564843) (lf 7896071247040891846696) (lf 1564843) (lf 1564843)) (node (lf 6510288981) (lf 107764488560708) (lf 6510288981) (lf 6510288981)) (lf 206715971502168)) (node (node (lf 99517145063557) (lf 1080981565829988387) (lf 99517145063557) (lf 99517145063557)) (node (lf 8412670170696942895236) (lf 918828887218683948) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 106994141370981130044981282) (lf 936831195260567564) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3309863))) (node (node (node (lf 1122313) (lf 3424633) (lf 1122313) (lf 1122313)) (node (lf 3154436111) (lf 954848889352650780) (lf 3154436111) (lf 3154436111)) (node (lf 130306155323589) (lf 8855301945472603127860) (lf 130306155323589) (lf 130306155323589)) (node (lf 1941613) (lf 828753601907441700) (lf 1941613) (lf 1941613))) (node (node (lf 122889) (lf 92365419733032) (lf 122889) (lf 122889)) (node (lf 1499191) (lf 954849988864278558) (lf 1499191) (lf 1499191)) (node (lf 134705007206549) (lf 9298113881832055013440) (lf 134705007206549) (lf 134705007206549)) (node (lf 16443662515) (lf 1044949475913433156) (lf 16443662515) (lf 16443662515))) (node (node (lf 221195) (lf 105564055797824) (lf 221195) (lf 221195)) (node (lf 4362592311) (lf 954855486422417448) (lf 4362592311) (lf 4362592311)) (node (lf 778323) (lf 7969624018563054534664) (lf 778323) (lf 778323)) (lf 1958079)) (node (node (lf 96218610196615) (lf 6715326497336932417564) (lf 96218610196615) (lf 96218610196615)) (node (lf 8486466154191170060422) (lf 9298122878036193493036) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7047258149) (lf 1062963870664851468) (lf 7047258149) (lf 7047258149)) (lf 3408193)))) (node (node (node (node (lf 7158066364012550996100) (lf 3359055) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 2751766537) (lf 7084324429206577840156) (lf 2751766537) (lf 2751766537)) (node (lf 110514274869385) (lf 9297978763947629002798) (lf 110514274869385) (lf 110514274869385)) (node (lf 7047274567) (lf 936857583674245134) (lf 7047274567) (lf 7047274567))) (node (node (lf 13624254603) (lf 810733699330375708) (lf 13624254603) (lf 13624254603)) (node (lf 385065) (lf 6715389548831227346974) (lf 385065) (lf 385065)) (node (lf 12322920488879339913230) (lf 9298239976024551850036) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 139104396091597) (lf 972878685722574886) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 83418980840616371454885892) (lf 918841538044854318) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 135802505322663) (lf 9297933724652820332584) (lf 135802505322663) (lf 135802505322663)) (node (lf 135804250415315) (lf 963882476886474828) (lf 135804250415315) (lf 135804250415315)) (node (lf 134705544077493) (lf 1062977069367787624) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 10671546511) (lf 954875284275494988) (lf 10671546511) (lf 10671546511)) (node (lf 1581241) (lf 6715425585324827770924) (lf 1581241) (lf 1581241)) (node (lf 6241820701) (lf 972878683709308936) (lf 6241820701) (lf 6241820701)) (lf 3457297))) (node (node (node (lf 10000375941) (lf 3375457) (lf 10000375941) (lf 10000375941)) (node (lf 8560118005452542083208) (lf 6715425576528734748700) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 128107668906121) (lf 9298077843139431333934) (lf 128107668906121) (lf 128107668906121)) (node (lf 15503777959) (lf 972878684514615316) (lf 15503777959) (lf 15503777959))) (node (node (lf 95118293049477) (lf 1080971123422527516) (lf 95118293049477) (lf 95118293049477)) (node (lf 12282405043) (lf 783713203023888414) (lf 12282405043) (lf 12282405043)) (node (lf 16309182611) (lf 100062001217590) (lf 16309182611) (lf 16309182611)) (node (lf 13503521126143666995246) (lf 1062957276547874884) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 5838659591) (lf 98961281540148) (lf 5838659591) (lf 5838659591)) (node (lf 105565532881064) (lf 9297969753449839362088) (lf 105565532881064) (lf 105565532881064)) (node (lf 9076798002144061472918) (lf 1135023662652194900) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 16577781975)) (node (node (lf 1368227) (lf 131954482479182) (lf 1368227) (lf 1368227)) (node (lf 97926681115943859833552900) (lf 9297978762848117375020) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 6376054815) (lf 1071971069651173384) (lf 6376054815) (lf 6376054815)) (lf 3408159))) (node (node (node (lf 4765048839) (lf 3178861) (lf 4765048839) (lf 4765048839)) (node (lf 7315234829) (lf 900805693824106524) (lf 7315234829) (lf 7315234829)) (node (lf 42336231399437) (lf 7527091336166825705524) (lf 42336231399437) (lf 42336231399437)) (node (lf 8855486620552901755048) (lf 114361558548502) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 5301854223) (lf 954870333990141982) (lf 5301854223) (lf 5301854223)) (node (lf 99517816152213) (lf 7527136360068471586846) (lf 99517816152213) (lf 99517816152213)) (node (lf 119311307530389) (lf 7896125303430559924288) (lf 119311307530389) (lf 119311307530389)) (node (lf 16175194349) (lf 1098997068683182168) (lf 16175194349) (lf 16175194349))) (node (node (lf 963870386419851398) (lf 1135007169977540662) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 104465551409306) (lf 7527172394363048755240) (lf 104465551409306) (lf 104465551409306)) (node (lf 6510288969) (lf 114362363895876) (lf 6510288969) (lf 6510288969)) (lf 14020088513050675347516)) (node (node (lf 125906229502117) (lf 131948912312355) (lf 125906229502117) (lf 125906229502117)) (node (lf 56630687948871) (lf 8855355984270085161004) (lf 56630687948871) (lf 56630687948871)) (node (lf 1876163) (lf 891813890684928012) (lf 1876163) (lf 1876163)) (lf 3375413))) (node (node (node (lf 335881) (lf 3187075) (lf 335881) (lf 335881)) (node (lf 61027123585063) (lf 8855401011470265925660) (lf 61027123585063) (lf 61027123585063)) (node (lf 130306155323533) (lf 7896125296833490157620) (lf 130306155323533) (lf 130306155323533)) (node (lf 68727060930661) (lf 972878685588357156) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 10134659219) (lf 878307491996762156) (lf 10134659219) (lf 10134659219)) (node (lf 11437260579116744491030) (lf 8855401012569777553438) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 9003002018649834406036) (lf 1080969471202164800) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1108019665060905138) (lf 1107999870696734788) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 1269899) (lf 1080971125838446656) (lf 1269899) (lf 1269899)) (node (lf 4228309023) (lf 8855401018067335692328) (lf 4228309023) (lf 4228309023)) (node (lf 1827037) (lf 828743704423596040) (lf 1827037) (lf 1827037)) (lf 2072769)) (node (node (lf 127004935774343) (lf 9297870667660967264284) (lf 127004935774343) (lf 127004935774343)) (node (lf 57729259987013) (lf 6715425586424339398702) (lf 57729259987013) (lf 57729259987013)) (node (lf 7852564549) (lf 9076861010750892507148) (lf 7852564549) (lf 7852564549)) (lf 3522881))))) (node (node (node (node (node (lf 1106053) (lf 3342661) (lf 1106053) (lf 1106053)) (node (lf 6715398561535624495238) (lf 7379454319987958022172) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 57730333745221) (lf 7822230230848925761582) (lf 57730333745221) (lf 57730333745221)) (node (lf 15638241445) (lf 936831195394785294) (lf 15638241445) (lf 15638241445))) (node (node (lf 110512261111941) (lf 3441021) (lf 110512261111941) (lf 110512261111941)) (node (lf 105015105872015) (lf 6346436652957855711262) (lf 105015105872015) (lf 105015105872015)) (node (lf 8707854109071898132676) (lf 98962489589812) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 68726792429613) (lf 7969885242734605287460) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 14161436819) (lf 954870334929666092) (lf 14161436819) (lf 14161436819)) (node (lf 101717107957927) (lf 6420241649148895789096) (lf 101717107957927) (lf 101717107957927)) (node (lf 65426915254343) (lf 109957605867592) (lf 65426915254343) (lf 65426915254343)) (node (lf 8389566549) (lf 1044949476047650886) (lf 8389566549) (lf 8389566549))) (node (node (lf 10537312397) (lf 109956397858883) (lf 10537312397) (lf 10537312397)) (node (lf 1581247) (lf 6641611587432091074604) (lf 1581247) (lf 1581247)) (node (lf 1827019) (lf 936831194992132104) (lf 1827019) (lf 1827019)) (lf 3187075))) (node (node (node (lf 4630585349) (lf 3539285) (lf 4630585349) (lf 4630585349)) (node (lf 128104447402149) (lf 9297933718055750565916) (lf 128104447402149) (lf 128104447402149)) (node (lf 119310502125705) (lf 7896071250339426730030) (lf 119310502125705) (lf 119310502125705)) (node (lf 7986798631) (lf 1098992667818098702) (lf 7986798631) (lf 7986798631))) (node (node (lf 1155085) (lf 900805692213452828) (lf 1155085) (lf 1155085)) (node (lf 532525) (lf 7895981169550786134046) (lf 532525) (lf 532525)) (node (lf 16107839688) (lf 864791190456238134) (lf 16107839688) (lf 16107839688)) (node (lf 139104127393965) (lf 972891879862108198) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 117108525670533) (lf 95663954444323) (lf 117108525670533) (lf 117108525670533)) (node (lf 9076626847213796245654) (lf 783718699374067752) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804250415303) (lf 9298239989218691383372) (lf 135804250415303) (lf 135804250415303)) (node (lf 1135041811574325428) (lf 8707908156658962727000) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 8191210140077751713934) (lf 1080976068271767619) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 680003) (lf 7896017206044386557996) (lf 680003) (lf 680003)) (node (lf 16980353237) (lf 1107986672530669576) (lf 16980353237) (lf 16980353237)) (lf 3375385))) (node (node (node (lf 13221798021) (lf 3514795) (lf 13221798021) (lf 13221798021)) (node (lf 90068884478223274941366282) (lf 7822230220953321111580) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8560262142083443769480) (lf 7896161322331974303790) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7047028777) (lf 9002893894868871446548) (lf 7047028777) (lf 7047028777))) (node (node (lf 918820095354028164) (lf 878296495940796446) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 16308920467) (lf 810734799580200990) (lf 16308920467) (lf 16308920467)) (node (lf 64327403610181) (lf 9298113876334496874550) (lf 64327403610181) (lf 64327403610181)) (node (lf 16175194287) (lf 1062958376059502662) (lf 16175194287) (lf 16175194287))) (node (node (lf 100615985488019) (lf 98962489499700) (lf 100615985488019) (lf 100615985488019)) (node (lf 1007677) (lf 819747497601056808) (lf 1007677) (lf 1007677)) (node (lf 5973401685) (lf 1135039055815114848) (lf 5973401685) (lf 5973401685)) (lf 7986913385)) (node (node (lf 88255274414894044227608610) (lf 116561319559252) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 117111478853765) (lf 7896071249239915102252) (lf 117111478853765) (lf 117111478853765)) (node (lf 1585320401457348696) (lf 9076861008551869251592) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3195173))) (node (node (node (lf 10134610055) (lf 3342703) (lf 10134610055) (lf 10134610055)) (node (lf 130303739076749) (lf 918820092333621276) (lf 130303739076749) (lf 130303739076749)) (node (lf 12249124504285601153036) (lf 9297978767246163886132) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16040960235) (lf 1098979474215436310) (lf 16040960235) (lf 16040960235))) (node (node (lf 783713206178758790) (lf 1080971123556745246) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 134702591025301) (lf 918821191845249054) (lf 134702591025301) (lf 134702591025301)) (node (lf 134705007239381) (lf 963875879145553984) (lf 134705007239381) (lf 134705007239381)) (node (lf 16175177961) (lf 1108013064030961768) (lf 16175177961) (lf 16175177961))) (node (node (lf 153933104447496) (lf 918839882200670272) (lf 153933104447496) (lf 153933104447496)) (node (lf 4094074925) (lf 9298059825442386935848) (lf 4094074925) (lf 4094074925)) (node (lf 14564376788) (lf 1108015258624950299) (lf 14564376788) (lf 14564376788)) (lf 16980549853)) (node (node (lf 1368103) (lf 138546787385411) (lf 1368103) (lf 1368103)) (node (lf 127008023060679) (lf 1135001672419491884) (lf 127008023060679) (lf 127008023060679)) (node (lf 1925315) (lf 1098979473544347660) (lf 1925315) (lf 1925315)) (lf 3408183)))) (node (node (node (node (lf 1138823) (lf 3293511) (lf 1138823) (lf 1138823)) (node (lf 8486322024707295297670) (lf 7895963154052764991516) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12101532535098123534404) (lf 9297969756748374245422) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 16443547845) (lf 936839991487938574) (lf 16443547845) (lf 16443547845))) (node (node (lf 900812293645844612) (lf 3383707) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1071952929991475342) (lf 7822176178857304195102) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 8707854107422429315212) (lf 8855392017465150701620) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507057873101) (lf 1062963872275464228) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 3556941843) (lf 107213927219244) (lf 3556941843) (lf 3556941843)) (node (lf 101717107859607) (lf 7379472340983537303592) (lf 101717107859607) (lf 101717107859607)) (node (lf 47834326425623) (lf 1135017065582428232) (lf 47834326425623) (lf 47834326425623)) (node (lf 68727329169461) (lf 8560262136579375169606) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1302559) (lf 109957605818435) (lf 1302559) (lf 1302559)) (node (lf 12819226783) (lf 7527055302971760164908) (lf 12819226783) (lf 12819226783)) (node (lf 1810525) (lf 828753600028393480) (lf 1810525) (lf 1810525)) (lf 3416479))) (node (node (node (lf 2483200005) (lf 3539287) (lf 2483200005) (lf 2483200005)) (node (lf 101716168319113) (lf 7527055294175667142684) (lf 101716168319113) (lf 101716168319113)) (node (lf 114912455598217) (lf 900815589428756526) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638257863) (lf 9003074035555431710734) (lf 15638257863) (lf 15638257863))) (node (node (lf 3020136461) (lf 954848888547205148) (lf 3020136461) (lf 3020136461)) (node (lf 7583834153) (lf 6641611579735509680158) (lf 7583834153) (lf 7583834153)) (node (lf 7718232147) (lf 900819987475267638) (lf 7718232147) (lf 7718232147)) (node (lf 9298240007368015970476) (lf 8560262118987189125158) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 954848892909928580) (lf 1135002771930857507) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 101717107974313) (lf 8855220874082240544808) (lf 101717107974313) (lf 101717107974313)) (node (lf 118211661586583) (lf 1080981565829988430) (lf 118211661586583) (lf 118211661586583)) (node (lf 7986798679) (lf 9076861061328427384936) (lf 7986798679) (lf 7986798679))) (node (node (lf 12886196380) (lf 116553870327875) (lf 12886196380) (lf 12886196380)) (node (lf 1728707) (lf 7084369473998944649260) (lf 1728707) (lf 1728707)) (node (lf 16980353181) (lf 8560172030501967134728) (lf 16980353181) (lf 16980353181)) (lf 3375389))) (node (node (node (lf 2617319431) (lf 3228003) (lf 2617319431) (lf 2617319431)) (node (lf 11745452171) (lf 9297969746852769595420) (lf 11745452171) (lf 11745452171)) (node (lf 7181295691) (lf 963865984212058158) (lf 7181295691) (lf 7181295691)) (node (lf 128108608430249) (lf 7305649325995941199894) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 1171471) (lf 819741998096760862) (lf 1171471) (lf 1171471)) (node (lf 11363464594523139899412) (lf 8855247890182446678046) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 102762974726248130400632900) (lf 1080963973644025910) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1974385) (lf 129756332228716) (lf 1974385) (lf 1974385))) (node (node (lf 118208171532423) (lf 864791188510081078) (lf 118208171532423) (lf 118208171532423)) (node (lf 1007679) (lf 7527136365566029725736) (lf 1007679) (lf 1007679)) (node (lf 729175) (lf 114359142408212) (lf 729175) (lf 729175)) (lf 206716105818216)) (node (node (lf 99517413531813) (lf 1135023667417153620) (lf 99517413531813) (lf 99517413531813)) (node (lf 125907840311429) (lf 900814489917128748) (lf 125907840311429) (lf 125907840311429)) (node (lf 193520556818520) (lf 9002650696090946486284) (lf 193520556818520) (lf 193520556818520)) (lf 3162407))) (node (node (node (lf 13355901063) (lf 3342711) (lf 13355901063) (lf 13355901063)) (node (lf 1062944631225090188) (lf 963856087936253980) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 130305886871749) (lf 7822284277342989189172) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040943787) (lf 1062963871335940118) (lf 16040943787) (lf 16040943787))) (node (node (lf 95668115988614) (lf 918826688060915747) (lf 95668115988614) (lf 95668115988614)) (node (lf 1098979476296319124) (lf 86867861684254) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 134704738771093) (lf 7896161332227578953792) (lf 134704738771093) (lf 134704738771093)) (node (lf 7986913395) (lf 7969885260326791331908) (lf 7986913395) (lf 7986913395))) (node (node (lf 153937533632520) (lf 954868679756505152) (lf 153937533632520) (lf 153937533632520)) (node (lf 8389107757) (lf 954855485617061928) (lf 8389107757) (lf 8389107757)) (node (lf 761939) (lf 828739306377019400) (lf 761939) (lf 761939)) (lf 2023647)) (node (node (lf 88859811120682653817520134) (lf 6198817663272125448220) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1035945575462789314) (lf 9298113870836938735660) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7315726437) (lf 936857583540027404) (lf 7315726437) (lf 7315726437)) (lf 3391803)))) (node (node (node (node (lf 1204363) (lf 3391821) (lf 1204363) (lf 1204363)) (node (lf 2751782921) (lf 6420241642551826022428) (lf 2751782921) (lf 2751782921)) (node (lf 114912455614661) (lf 7896026214343152943150) (lf 114912455614661) (lf 114912455614661)) (node (lf 1892455) (lf 1071957875914293262) (lf 1892455) (lf 1892455))) (node (node (lf 80396297311661228071944203) (lf 878294296783290396) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 385069) (lf 9297915704756752678942) (lf 385069) (lf 385069)) (node (lf 12322920488879339946054) (lf 9298122882434240004148) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 130307900154029) (lf 9076770951952484466724) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 3556941829) (lf 878301994572759086) (lf 3556941829) (lf 3556941829)) (node (lf 135801968418983) (lf 7895981175048344272936) (lf 135801968418983) (lf 135801968418983)) (node (lf 103367511432038939215151126) (lf 954875277631717452) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 139104664461525) (lf 1071975472529522776) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10551960982613777399830) (lf 1135017070347386952) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 175926223028284) (lf 783720899605282860) (lf 175926223028284) (lf 175926223028284)) (node (lf 6510321693) (lf 882806691161735176) (lf 6510321693) (lf 6510321693)) (lf 3547567))) (node (node (node (lf 10000343173) (lf 3473755) (lf 10000343173) (lf 10000343173)) (node (lf 828755251310133384) (lf 783712103512260636) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 128107668971721) (lf 7896125293534955274286) (lf 128107668971721) (lf 128107668971721)) (node (lf 16040911015) (lf 936838892378947604) (lf 16040911015) (lf 16040911015))) (node (node (lf 95118293049483) (lf 85768349966364) (lf 95118293049483) (lf 95118293049483)) (node (lf 1466419) (lf 783713201815928862) (lf 1466419) (lf 1466419)) (node (lf 14295916691) (lf 918834385984782390) (lf 14295916691) (lf 14295916691)) (node (lf 62129856700463) (lf 114362364133444) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 1237015) (lf 864790088998453300) (lf 1237015) (lf 1237015)) (node (lf 105565532897460) (lf 7896017203845363302440) (lf 105565532897460) (lf 105565532897460)) (node (lf 8191327264458147414166) (lf 963886874932985940) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 16577880279)) (node (node (lf 319523) (lf 6443089987) (lf 319523) (lf 319523)) (node (lf 97926090784102505085681668) (lf 7896026213243641315372) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6510338127) (lf 972891877848842248) (lf 6510338127) (lf 6510338127)) (lf 3490077))) (node (node (node (lf 4764852231) (lf 3211625) (lf 4764852231) (lf 4764852231)) (node (lf 59926403964965) (lf 9297978754052024352796) (lf 59926403964965) (lf 59926403964965)) (node (lf 1053954476615417994) (lf 1135002771931267118) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 132506789159081) (lf 7305658333195195957270) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 2080497671) (lf 918841536971112478) (lf 2080497671) (lf 2080497671)) (node (lf 101716973740197) (lf 819742000042917918) (lf 101716973740197) (lf 101716973740197)) (node (lf 102762974726248130400518164) (lf 9298059838636526469184) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 7584194665) (lf 1044953873154637912) (lf 7584194665) (lf 7584194665))) (node (node (lf 963857191810515078) (lf 100066497658934) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1466539) (lf 864783493874843688) (lf 1466539) (lf 1466539)) (node (lf 5973385289) (lf 13960151067) (lf 5973385289) (lf 5973385289)) (lf 1024123)) (node (node (lf 125906229469349) (lf 1080981565829988419) (lf 125906229469349) (lf 125906229469349)) (node (lf 8412670172895966150788) (lf 7822338316140471222316) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892581) (lf 828752500785184780) (lf 1892581) (lf 1892581)) (lf 3326247))) (node (node (node (lf 73735) (lf 3449251) (lf 73735) (lf 73735)) (node (lf 7449468967) (lf 8855392004271011168284) (lf 7449468967) (lf 7449468967)) (node (lf 114912724033677) (lf 9298023803242437673012) (lf 114912724033677) (lf 114912724033677)) (node (lf 68727060930667) (lf 936839992964333604) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 106505) (lf 107213658783784) (lf 106505) (lf 106505)) (node (lf 65424633258007) (lf 8855392005370522796062) (lf 65424633258007) (lf 65424633258007)) (node (lf 134704470204565) (lf 963875879816708160) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577880275) (lf 1062963874422947908) (lf 16577880275) (lf 16577880275))) (node (node (lf 1286299) (lf 105559559266368) (lf 1286299) (lf 1286299)) (node (lf 4362592303) (lf 8855392010868080934952) (lf 4362592303) (lf 4362592303)) (node (lf 778315) (lf 828740405888663560) (lf 778315) (lf 778315)) (lf 16577847519)) (node (node (lf 127005338443943) (lf 7822131141761518780444) (lf 127005338443943) (lf 127005338443943)) (node (lf 1035945575395639430) (lf 1080958476085887020) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7852630117) (lf 1071971069919608844) (lf 7852630117) (lf 7852630117)) (lf 3440961)))) (node (node (node (node (lf 1089541) (lf 3440975) (lf 1089541) (lf 1089541)) (node (lf 7046766629) (lf 7527046286976412385308) (lf 7046766629) (lf 7046766629)) (node (lf 119311039013063) (lf 7379562416274619760686) (lf 119311039013063) (lf 119311039013063)) (node (lf 7047274535) (lf 972891878251495438) (lf 7047274535) (lf 7047274535))) (node (node (lf 11476787339) (lf 878300893853155356) (lf 11476787339) (lf 11476787339)) (node (lf 532527) (lf 7084324430306089467934) (lf 532527) (lf 532527)) (node (lf 100949364644899552838074382) (lf 7379562420672666271798) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 132507057627309) (lf 1044936279760633894) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 99516339626131) (lf 95662746656814) (lf 99516339626131) (lf 99516339626131)) (node (lf 135801968320663) (lf 6641611585233067819048) (lf 135801968320663) (lf 135801968320663)) (node (lf 119311441748119) (lf 8855401037858544992332) (lf 119311441748119) (lf 119311441748119)) (node (lf 1135041812513980628) (lf 1071984268622545000) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 12819095703) (lf 963882483530252364) (lf 12819095703) (lf 12819095703)) (node (lf 1597507) (lf 7084360466799689891884) (lf 1597507) (lf 1597507)) (node (lf 8389369933) (lf 1044936277747367944) (lf 8389369933) (lf 8389369933)) (lf 3522833))) (node (node (node (lf 11074117765) (lf 3408225) (lf 11074117765) (lf 11074117765)) (node (lf 1044936279962468488) (lf 7084360458003596869660) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 8560262142083443769540) (lf 963865983540903982) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 9076870068535266164902) (lf 1062950677062189076) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 112710479093893) (lf 1134992876326379548) (lf 112710479093893) (lf 112710479093893)) (node (lf 12148170899) (lf 8855220868584682405918) (lf 12148170899) (lf 12148170899)) (node (lf 8929188018558074372242) (lf 1080963973643878454) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16175194347) (lf 1098986073566904388) (lf 16175194347) (lf 16175194347))) (node (node (lf 5838921751) (lf 954862082686615587) (lf 5838921751) (lf 5838921751)) (node (lf 516157) (lf 7084369471799921393704) (lf 516157) (lf 516157)) (node (lf 9076798001593970114710) (lf 9298239993616737894484) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 16577781943)) (node (node (lf 1400995) (lf 138546787237955) (lf 1400995) (lf 1400995)) (node (lf 117111747322053) (lf 7379562415175108132908) (lf 117111747322053) (lf 117111747322053)) (node (lf 6375989279) (lf 1098992667415445512) (lf 6375989279) (lf 6375989279)) (lf 3440927))) (node (node (node (lf 9597689991) (lf 3309933) (lf 9597689991) (lf 9597689991)) (node (lf 59926403915789) (lf 9298059818845317169180) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928551661581) (lf 7822239241346715402292) (lf 59928551661581) (lf 59928551661581)) (node (lf 1049465172316979368) (lf 972878684648833046) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 5301985295) (lf 963857187447791646) (lf 5301985295) (lf 5301985295)) (node (lf 134702322573477) (lf 9298023791147809767454) (lf 134702322573477) (lf 134702322573477)) (node (lf 134704470319301) (lf 918839883542921280) (lf 134704470319301) (lf 134704470319301)) (node (lf 132507192107217) (lf 1108004267937939544) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1543675913) (lf 1135014320695902262) (lf 1543675913) (lf 1543675913)) (node (lf 4362575925) (lf 900812289685913640) (lf 4362575925) (lf 4362575925)) (node (lf 794713) (lf 972885277557686299) (lf 794713) (lf 794713)) (lf 14020088513050675216444)) (node (node (lf 125906229436549) (lf 131952334995552) (lf 125906229436549) (lf 125906229436549)) (node (lf 47834057990151) (lf 9298077842039919706156) (lf 47834057990151) (lf 47834057990151)) (node (lf 1925351) (lf 114361558466572) (lf 1925351) (lf 1925351)) (lf 3391797))) (node (node (node (lf 598025) (lf 3219847) (lf 598025) (lf 598025)) (node (lf 61026049777679) (lf 9298122869240100470812) (lf 61026049777679) (lf 61026049777679)) (node (lf 130306960629957) (lf 918833286473154612) (lf 130306960629957) (lf 130306960629957)) (node (lf 68727060930637) (lf 1044936279626416164) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 12013707411) (lf 900827139401121836) (lf 12013707411) (lf 12013707411)) (node (lf 11437512784544503578662) (lf 9298122870339612098590) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 9002984002601856041108) (lf 1135012667535917120) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2007157) (lf 8560262135479863541828) (lf 2007157) (lf 2007157))) (node (node (lf 1286173) (lf 1135012667535654947) (lf 1286173) (lf 1286173)) (node (lf 4228243487) (lf 9298122875837170237480) (lf 4228243487) (lf 4228243487)) (node (lf 1810643) (lf 936830095480487944) (lf 1810643) (lf 1810643)) (lf 1974465)) (node (node (lf 100617059360903) (lf 6346436651858344083484) (lf 100617059360903) (lf 100617059360903)) (node (lf 40136939708425) (lf 7084360467899201519662) (lf 40136939708425) (lf 40136939708425)) (node (lf 6778560549) (lf 828743704826249230) (lf 6778560549) (lf 6778560549)) (lf 3547567))))) (node (node (node (node (node (lf 1138821) (lf 3162439) (lf 1138821) (lf 1138821)) (node (lf 8486322024707362447522) (lf 7527028272577902870556) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 48933166948361) (lf 7896017207143898185774) (lf 48933166948361) (lf 48933166948361)) (node (lf 16443613413) (lf 9002686725987477143566) (lf 16443613413) (lf 16443613413))) (node (node (lf 92368171745412) (lf 3473789) (lf 92368171745412) (lf 92368171745412)) (node (lf 131403384938639) (lf 6420223629252828135454) (lf 131403384938639) (lf 131403384938639)) (node (lf 8117504253868195217548) (lf 1080962874132250676) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 59930162339885) (lf 9076689887159191650340) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 7748434236364146507923) (lf 94564442800163) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107957911) (lf 6641602578033813061672) (lf 101717107957911) (lf 101717107957911)) (node (lf 48934106488855) (lf 954873078608461896) (lf 48934106488855) (lf 48934106488855)) (node (lf 8389566517) (lf 1062963874557165638) (lf 8389566517) (lf 8389566517))) (node (node (lf 14832345237) (lf 109964249645128) (lf 14832345237) (lf 14832345237)) (node (lf 12819292335) (lf 6715398563727063498796) (lf 12819292335) (lf 12819292335)) (node (lf 1826971) (lf 7969669054559328321544) (lf 1826971) (lf 1826971)) (lf 3293443))) (node (node (node (lf 1409392645) (lf 3359063) (lf 1409392645) (lf 1409392645)) (node (lf 101716168335497) (lf 6641611578635998052380) (lf 101716168335497) (lf 101716168335497)) (node (lf 128106595147913) (lf 864786792409727022) (lf 128106595147913) (lf 128106595147913)) (node (lf 6912794663) (lf 1107999867072856078) (lf 6912794663) (lf 6912794663))) (node (node (lf 1946263563) (lf 900827138327379996) (lf 1946263563) (lf 1946263563)) (node (lf 7583834157) (lf 774706003769131038) (lf 7583834157) (lf 7583834157)) (node (lf 131955422757064) (lf 8855301946572114755638) (lf 131955422757064) (lf 131955422757064)) (node (lf 9298240007368016167116) (lf 1044949473900167206) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 117110136348821) (lf 95663954616366) (lf 117110136348821) (lf 117110136348821)) (node (lf 9076653869361651826838) (lf 7822203205952626606120) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 119311441649815) (lf 963886874261880910) (lf 119311441649815) (lf 119311441649815)) (node (lf 2023543) (lf 8781695132953935151192) (lf 2023543) (lf 2023543))) (node (node (lf 12953313437) (lf 1080976073842098252) (lf 12953313437) (lf 12953313437)) (node (lf 1614019) (lf 810742497369554988) (lf 1614019) (lf 1614019)) (node (lf 14832803997) (lf 7305793433487435923464) (lf 14832803997) (lf 14832803997)) (lf 3408153))) (node (node (node (lf 1105927) (lf 3539297) (lf 1105927) (lf 1105927)) (node (lf 11745468587) (lf 7896017197248293535772) (lf 11745468587) (lf 11745468587)) (node (lf 8560262142083443753096) (lf 954858784957300782) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 108807456308923179341512744) (lf 972891878654148628) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 918828891447050372) (lf 878297595452440606) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 8929043885775664726162) (lf 7822230222052832739358) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 48933972254741) (lf 963870382258569270) (lf 48933972254741) (lf 48933972254741)) (node (lf 16040943791) (lf 1098987173078532166) (lf 16040943791) (lf 16040943791))) (node (node (lf 118208171532435) (lf 107214464090164) (lf 118208171532435) (lf 118208171532435)) (node (lf 516147) (lf 8855256902879259574312) (lf 516147) (lf 516147)) (node (lf 6510288983) (lf 101165472743432) (lf 6510288983) (lf 6510288983)) (lf 7986913369)) (node (node (lf 88255274378863047984037892) (lf 1080980466318344259) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 125907571875973) (lf 864785692898099244) (lf 125907571875973) (lf 125907571875973)) (node (lf 1585320401457348696) (lf 828740406157099020) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3260709))) (node (node (node (lf 11208351879) (lf 3457393) (lf 11208351879) (lf 11208351879)) (node (lf 95119165653132) (lf 8855355975473992138780) (lf 95119165653132) (lf 95119165653132)) (node (lf 12249124504285601103884) (lf 7379562419573154644020) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 15906726091) (lf 936856484699471894) (lf 15906726091) (lf 15906726091))) (node (node (lf 86871016292486) (lf 1134993975838007326) (lf 86871016292486) (lf 86871016292486)) (node (lf 134702322458773) (lf 8855355976573503766558) (lf 134702322458773) (lf 134702322458773)) (node (lf 121510599237781) (lf 105559559356480) (lf 121510599237781) (lf 121510599237781)) (node (lf 16175177937) (lf 1108015263054217324) (lf 16175177937) (lf 16175177937))) (node (node (lf 1261056275651919880) (lf 918841539252813888) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 4094074909) (lf 918826689403387944) (lf 4094074909) (lf 4094074909)) (node (lf 14564376776) (lf 1108015261108060268) (lf 14564376776) (lf 14564376776)) (lf 16980484317)) (node (node (lf 30239724216359) (lf 138551552344160) (lf 30239724216359) (lf 30239724216359)) (node (lf 118210990497927) (lf 7896161321232462676012) (lf 118210990497927) (lf 118210990497927)) (node (lf 1990851) (lf 1107986672799105036) (lf 1990851) (lf 1990851)) (lf 3424567)))) (node (node (node (node (lf 1204359) (lf 3342663) (lf 1204359) (lf 1204359)) (node (lf 1384489) (lf 756690505747988508) (lf 1384489) (lf 1384489)) (node (lf 12101460469257547055112) (lf 7084369475098456277038) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 16443547813) (lf 882806691564388366) (lf 16443547813) (lf 16443547813))) (node (node (lf 109962438189190) (lf 112163272884259) (lf 109962438189190) (lf 109962438189190)) (node (lf 1071961176664260750) (lf 7895963155152276619294) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8707854109071898083468) (lf 9298113875234985246772) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132507057873069) (lf 1071971071530221604) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1946329093) (lf 1080971124496269356) (lf 1946329093) (lf 1946329093)) (node (lf 135802102669479) (lf 7527046293573482151976) (lf 135802102669479) (lf 135802102669479)) (node (lf 65426780905495) (lf 963882476215320652) (lf 65426780905495) (lf 65426780905495)) (node (lf 139104664576213) (lf 9076861042636729712710) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 34636696838159) (lf 109964249792584) (lf 34636696838159) (lf 34636696838159)) (node (lf 1564847) (lf 783720898397323308) (lf 1564847) (lf 1564847)) (node (lf 6510321749) (lf 7305658325498614562824) (lf 6510321749) (lf 6510321749)) (lf 3449251))) (node (node (node (lf 4630683653) (lf 3359067) (lf 4630683653) (lf 4630683653)) (node (lf 128105521160357) (lf 783712102304301084) (lf 128105521160357) (lf 128105521160357)) (node (lf 128107668906181) (lf 9298059828740921819182) (lf 128107668906181) (lf 128107668906181)) (node (lf 15638257831) (lf 9076861011850404134926) (lf 15638257831) (lf 15638257831))) (node (node (lf 5167620109) (lf 954870333855924252) (lf 5167620109) (lf 5167620109)) (node (lf 925737) (lf 6715398556030482104350) (lf 925737) (lf 925737)) (node (lf 5839151123) (lf 9298059833138968330294) (lf 5839151123) (lf 5839151123)) (node (lf 9298226494919463764140) (lf 9076843010646034153510) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 954862087519248530) (lf 1135002771931029550) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 106115288719529) (lf 9297942731852075089960) (lf 106115288719529) (lf 106115288719529)) (node (lf 135804116164759) (lf 131948912312398) (lf 135804116164759) (lf 135804116164759)) (node (lf 7986798647) (lf 9076870070726705397868) (lf 7986798647) (lf 7986798647))) (node (node (lf 1573022) (lf 116561319460942) (lf 1573022) (lf 1573022)) (node (lf 1613893) (lf 7527091331768779194412) (lf 1613893) (lf 1613893)) (node (lf 1135028616360984732) (lf 936857583271591944) (lf 1135028616360984732) (lf 1135028616360984732)) (lf 3391773))) (node (node (node (lf 4764803079) (lf 3309923) (lf 4764803079) (lf 4764803079)) (node (lf 15772016811) (lf 7527091322972686172188) (lf 15772016811) (lf 15772016811)) (node (lf 15772262603) (lf 8855401021365870575662) (lf 15772262603) (lf 15772262603)) (node (lf 132506789388489) (lf 936838892513165334) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 2080497675) (lf 864777994370547742) (lf 2080497675) (lf 2080497675)) (node (lf 11363716799950764785700) (lf 9297969747952281223198) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 102762089264516544363790356) (lf 1135007169977778230) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 62129856946281) (lf 130855843856494) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 118209782210711) (lf 100060793167926) (lf 118209782210711) (lf 118209782210711)) (node (lf 94905178124558540946620442) (lf 864783492666884136) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 53332287332425) (lf 114360216412196) (lf 53332287332425) (lf 53332287332425)) (lf 206716105818200)) (node (node (lf 95119098552453) (lf 117654187327555) (lf 95119098552453) (lf 95119098552453)) (node (lf 7822338331541218279556) (lf 8855337969871575646252) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 193520556802136) (lf 936830095748923404) (lf 193520556802136) (lf 193520556802136)) (lf 3211559))) (node (node (node (lf 13356032135) (lf 3375481) (lf 13356032135) (lf 13356032135)) (node (lf 129753983254668) (lf 1080949679992717340) (lf 129753983254668) (lf 129753983254668)) (node (lf 112713566560397) (lf 7896071253637961613364) (lf 112713566560397) (lf 112713566560397)) (node (lf 15772246187) (lf 1098992668354969622) (lf 15772246187) (lf 15772246187))) (node (node (lf 1006739465) (lf 918841537642201128) (lf 1006739465) (lf 1006739465)) (node (lf 1098977826827436180) (lf 1080950779504345118) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 134705007206597) (lf 954868680561950784) (lf 134705007206597) (lf 134705007206597)) (node (lf 16577896691) (lf 8560181070686570725444) (lf 16577896691) (lf 16577896691))) (node (node (lf 237595) (lf 954870336271843392) (lf 237595) (lf 237595)) (node (lf 8389107741) (lf 92365419823144) (lf 8389107741) (lf 8389107741)) (node (lf 761931) (lf 7305541231908302716936) (lf 761931) (lf 761931)) (lf 2023615)) (node (node (lf 88859811120685952352403462) (lf 6346391615862070296604) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 963880284776317062) (lf 963864884700430380) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7852597349) (lf 972891878117277708) (lf 7852597349) (lf 7852597349)) (lf 3350935)))) (node (node (node (node (lf 1597579) (lf 3457357) (lf 1597579) (lf 1597579)) (node (lf 7046766631) (lf 6641602571436743295004) (lf 7046766631) (lf 7046766631)) (node (lf 119310502125765) (lf 819750796135940142) (lf 119310502125765) (lf 119310502125765)) (node (lf 7449944167) (lf 1098979473678565390) (lf 7449944167) (lf 7449944167))) (node (node (lf 9597722763) (lf 878296495806578716) (lf 9597722763) (lf 9597722763)) (node (lf 7583686701) (lf 6420241643651337650206) (lf 7583686701) (lf 7583686701)) (node (lf 12322848423038629232654) (lf 1080962874132398132) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 132507057823949) (lf 9076861023945032040484) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 5704687637) (lf 864786790463569966) (lf 5704687637) (lf 5704687637)) (node (lf 135801968418967) (lf 774711501327269928) (lf 135801968418967) (lf 135801968418967)) (node (lf 103367511432038939215052822) (lf 8855392030659290234956) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 139104664461493) (lf 1098997070293794904) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10551960982613777399822) (lf 112155421147203) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12953575609) (lf 8855220876281263800364) (lf 12953575609) (lf 12953575609)) (node (lf 6241820749) (lf 891813890416492552) (lf 6241820749) (lf 6241820749)) (lf 3383707))) (node (node (node (lf 11074084997) (lf 3539291) (lf 11074084997) (lf 11074084997)) (node (lf 1044936279962468516) (lf 8855220867485170778140) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 119311039013001) (lf 918829987938271278) (lf 119311039013001) (lf 119311039013001)) (node (lf 16577781959) (lf 891813891221798932) (lf 16577781959) (lf 16577781959))) (node (node (lf 112710479093899) (lf 107212853477404) (lf 112710479093899) (lf 112710479093899)) (node (lf 3691421747) (lf 7822203200455068467230) (lf 3691421747) (lf 3691421747)) (node (lf 16309215443) (lf 8855355989767643299894) (lf 16309215443) (lf 16309215443)) (node (lf 61030076637231) (lf 972885284000301124) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 3691241495) (lf 878307492533633076) (lf 3691241495) (lf 3691241495)) (node (lf 101717040857256) (lf 810740298346299432) (lf 101717040857256) (lf 101717040857256)) (node (lf 9076798002144061571222) (lf 8855401042256591503444) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 16577880247)) (node (node (lf 352291) (lf 13087014990) (lf 352291) (lf 352291)) (node (lf 97926681079912863791333380) (lf 819749696624312364) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6510338079) (lf 1044949471886901256) (lf 6510338079) (lf 6510338079)) (lf 3522845))) (node (node (node (lf 2617434119) (lf 3309929) (lf 2617434119) (lf 2617434119)) (node (lf 3020201997) (lf 7527136358968959959068) (lf 3020201997) (lf 3020201997)) (node (lf 1679437) (lf 9298239972726016966702) (lf 1679437) (lf 1679437)) (node (lf 1080992019110461640) (lf 882806692101259286) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 5301723143) (lf 107212987547678) (lf 5301723143) (lf 5301723143)) (node (lf 101716973740181) (lf 8855256897381701435422) (lf 101716973740181) (lf 101716973740181)) (node (lf 119311307530437) (lf 918839882334961728) (lf 119311307530437) (lf 119311307530437)) (node (lf 1657386792662171752) (lf 1062968271664152664) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 963870386419851410) (lf 100062001127478) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1466523) (lf 8855301938875533361192) (lf 1466523) (lf 1466523)) (node (lf 729173) (lf 13960151163) (lf 729173) (lf 729173)) (lf 2072701)) (node (node (lf 125905424130181) (lf 1135024762163740739) (lf 125905424130181) (lf 125905424130181)) (node (lf 1630279) (lf 7896125292435443646508) (lf 1630279) (lf 1630279)) (node (lf 1925349) (lf 936838891842076684) (lf 1925349) (lf 1925349)) (lf 3244331))) (node (node (node (lf 4899020807) (lf 3506553) (lf 4899020807) (lf 4899020807)) (node (lf 7449468943) (lf 9298113862040845713436) (lf 7449468943) (lf 7449468943)) (node (lf 130306960662733) (lf 900818887963639860) (lf 130306960662733) (lf 130306960662733)) (node (lf 68726792478765) (lf 7969741127546529169444) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 149534520999944) (lf 1135014319756378152) (lf 149534520999944) (lf 149534520999944)) (node (lf 65425170161687) (lf 9298113863140357341214) (lf 65425170161687) (lf 65425170161687)) (node (lf 9003002018649834406084) (lf 8855401031261475225664) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16577880243) (lf 1071971073677705284) (lf 16577880243) (lf 16577880243))) (node (node (lf 1302683) (lf 107215269396544) (lf 1302683) (lf 1302683)) (node (lf 4362592287) (lf 9298113868637915480104) (lf 4362592287) (lf 4362592287)) (node (lf 680011) (lf 936826796945555464) (lf 680011) (lf 680011)) (lf 135255903944894)) (node (node (lf 100616656707719) (lf 711654509474201628) (lf 100616656707719) (lf 100616656707719)) (node (lf 1646665) (lf 1135001672419639340) (lf 1646665) (lf 1646665)) (node (lf 7315693637) (lf 1098992667683880972) (lf 7315693637) (lf 7315693637)) (lf 3473729)))) (node (node (node (node (lf 872488965) (lf 3457359) (lf 872488965) (lf 872488965)) (node (lf 7046766601) (lf 7895981168451274506268) (lf 7046766601) (lf 7046766601)) (node (lf 128107132035271) (lf 7527136368864564609070) (lf 128107132035271) (lf 128107132035271)) (node (lf 7449927751) (lf 1044949472289554446) (lf 7449927751) (lf 7449927751))) (node (node (lf 13624270987) (lf 819740898585133084) (lf 13624270987) (lf 13624270987)) (node (lf 925743) (lf 7527046288075924013086) (lf 925743) (lf 925743)) (node (lf 132505178579145) (lf 7527136373262611120182) (lf 132505178579145) (lf 132505178579145)) (node (lf 139104127590605) (lf 1062950678270148646) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 117108525670547) (lf 107214061289518) (lf 117108525670547) (lf 117108525670547)) (node (lf 7010591510958326464662) (lf 6715398561528040243240) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122610110881991) (lf 9298122895628379537484) (lf 122610110881991) (lf 122610110881991)) (node (lf 1135041812513980596) (lf 1071986467645800556) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 14966579351) (lf 112161125564492) (lf 14966579351) (lf 14966579351)) (node (lf 565315) (lf 7527082324569524437036) (lf 565315) (lf 565315)) (node (lf 6241755165) (lf 1062950676256882696) (lf 6241755165) (lf 6241755165)) (lf 3178773))) (node (node (node (lf 13221601413) (lf 3440993) (lf 13221601413) (lf 13221601413)) (node (lf 1044936279962452104) (lf 7379508363183486566428) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 7969930299079227113608) (lf 95663954706478) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1908841) (lf 1098979474081218580) (lf 1908841) (lf 1908841))) (node (node (lf 112711552835717) (lf 1135014318951071772) (lf 112711552835717) (lf 112711552835717)) (node (lf 16308936883) (lf 9297942726354516951070) (lf 16308936883) (lf 16308936883)) (node (lf 1744981) (lf 1135007169977630774) (lf 1744981) (lf 1744981)) (node (lf 132507192090799) (lf 114362498351174) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 47832446984211) (lf 954870335466537012) (lf 47832446984211) (lf 47832446984211)) (node (lf 499763) (lf 7527091329569755938856) (lf 499763) (lf 499763)) (node (lf 1777753) (lf 1080981565830070358) (lf 1777753) (lf 1777753)) (lf 16577650871)) (node (node (lf 1466531) (lf 138551552344142) (lf 1466531) (lf 1466531)) (node (lf 125907840344261) (lf 7527136367765052981292) (lf 125907840344261) (lf 125907840344261)) (node (lf 1827031) (lf 1107999866670202888) (lf 1827031) (lf 1827031)) (lf 3473695))) (node (node (node (lf 10134560903) (lf 3211631) (lf 10134560903) (lf 10134560903)) (node (lf 95119232770189) (lf 918820091125661724) (lf 95119232770189) (lf 95119232770189)) (node (lf 12249124504285601153092) (lf 7896026217641687826484) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 1080992019110232232) (lf 1044936278686892054) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 43433863667727) (lf 86867861594142) (lf 43433863667727) (lf 43433863667727)) (node (lf 134702322573461) (lf 900806793335734302) (lf 134702322573461) (lf 134702322573461)) (node (lf 117112149942421) (lf 8855355995265201438784) (lf 117112149942421) (lf 117112149942421)) (node (lf 16175194345) (lf 1062977067757174888) (lf 16175194345) (lf 16175194345))) (node (node (lf 5972877333) (lf 900825483422752832) (lf 5972877333) (lf 5972877333)) (node (lf 4362575917) (lf 7822320299542938452008) (lf 4362575917) (lf 4362575917)) (node (lf 729161) (lf 972885279906660420) (lf 729161) (lf 729161)) (lf 14020088513050138345532)) (node (node (lf 8412490009117514285188) (lf 131948912312387) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 98531217785703672605851654) (lf 963864884029276204) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1990887) (lf 972878683977744396) (lf 1990887) (lf 1990887)) (lf 3424565))) (node (node (node (lf 4899282953) (lf 3375485) (lf 4899282953) (lf 4899282953)) (node (lf 96218744414351) (lf 1080949679992864796) (lf 96218744414351) (lf 96218744414351)) (node (lf 121509793800333) (lf 8855355988668131672116) (lf 121509793800333) (lf 121509793800333)) (node (lf 68727060930605) (lf 1062950678135930916) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 14161191059) (lf 918828887084204067) (lf 14161191059) (lf 14161191059)) (node (lf 11437512784544503578646) (lf 1080950779504492574) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 9003002017000365523092) (lf 9298239982621621616704) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8389566579) (lf 9002983993249698086980) (lf 8389566579) (lf 8389566579))) (node (node (lf 10478164980977407000588) (lf 1135012667535679552) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12953575607) (lf 1080956277062631464) (lf 12953575607) (lf 12953575607)) (node (lf 1810635) (lf 6124994647185017716744) (lf 1810635) (lf 1810635)) (lf 16980517057)) (node (node (lf 127005875364007) (lf 6420223628153316507676) (lf 127005875364007) (lf 127005875364007)) (node (lf 57730333745223) (lf 7379508373079091216430) (lf 57730333745223) (lf 57730333745223)) (node (lf 15906709733) (lf 936830095883141134) (lf 15906709733) (lf 15906709733)) (lf 3178821))))) (node (node (node (node (node (lf 1204357) (lf 3211591) (lf 1204357) (lf 1204357)) (node (lf 8486285992611741450374) (lf 756690504540028956) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 57729259970569) (lf 810743596881182766) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906676933) (lf 828752500919402510) (lf 15906676933) (lf 15906676933))) (node (node (lf 109960357789828) (lf 3506557) (lf 109960357789828) (lf 109960357789828)) (node (lf 855780147877691534) (lf 6641584558137745408030) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8707800064226900869260) (lf 1135006070466002996) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 68726792233005) (lf 972891879727890468) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1220629) (lf 94568939520044) (lf 1220629) (lf 1220629)) (node (lf 135802102669491) (lf 6715389554328785485864) (lf 135802102669491) (lf 135802102669491)) (node (lf 65426915254295) (lf 963880277863219272) (lf 65426915254295) (lf 65426915254295)) (node (lf 7852564533) (lf 1071971073811923014) (lf 7852564533) (lf 7852564533))) (node (node (lf 14832345229) (lf 954873085252239432) (lf 14832345229) (lf 14832345229)) (node (lf 12819292319) (lf 7084333445201925619756) (lf 12819292319) (lf 12819292319)) (node (lf 1728715) (lf 936838891573641224) (lf 1728715) (lf 1728715)) (lf 3326211))) (node (node (node (lf 2483134469) (lf 3408215) (lf 2483134469) (lf 2483134469)) (node (lf 128105521160359) (lf 6715398554930970476572) (lf 128105521160359) (lf 128105521160359)) (node (lf 119311039013061) (lf 8855301942174068244526) (lf 119311039013061) (lf 119311039013061)) (node (lf 16040927463) (lf 8781623034677966864398) (lf 16040927463) (lf 16040927463))) (node (node (lf 5167489035) (lf 85767142006812) (lf 5167489035) (lf 5167489035)) (node (lf 925741) (lf 8855211861385427648542) (lf 925741) (lf 925741)) (node (lf 1728595) (lf 9298023804341949300790) (lf 1728595) (lf 1728595)) (node (lf 9298240007368016167084) (lf 1062963872409681958) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 117110136283269) (lf 107214061436974) (lf 117110136283269) (lf 117110136283269)) (node (lf 9076653868811560468630) (lf 7895990182247599030312) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804250415255) (lf 116554675683406) (lf 135804250415255) (lf 135804250415255)) (node (lf 7986896983) (lf 8781713147352444665944) (lf 7986896983) (lf 7986896983))) (node (node (lf 12886196380) (lf 1135019264605519939) (lf 12886196380) (lf 12886196380)) (node (lf 1630403) (lf 8855247897879028072492) (lf 1630403) (lf 1630403)) (node (lf 16980353229) (lf 936856483759947784) (lf 16980353229) (lf 16980353229)) (lf 3424537))) (node (node (node (lf 1006706695) (lf 3162467) (lf 1006706695) (lf 1006706695)) (node (lf 11611234443) (lf 810733701276532764) (lf 11611234443) (lf 11611234443)) (node (lf 1663051) (lf 8855392014166615818286) (lf 1663051) (lf 1663051)) (node (lf 132506789404873) (lf 1098992668220751892) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 918828892453707914) (lf 810734798842003486) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 1482805) (lf 7896017198347805163550) (lf 1482805) (lf 1482805)) (node (lf 51132995510293) (lf 8855401025763917086774) (lf 51132995510293) (lf 51132995510293)) (node (lf 16040911023) (lf 118761215950936) (lf 16040911023) (lf 16040911023))) (node (node (lf 118209782145171) (lf 1135006070465912884) (lf 118209782145171) (lf 118209782145171)) (node (lf 516139) (lf 9297978760649094119464) (lf 516139) (lf 516139)) (node (lf 6510288983) (lf 114358738968590) (lf 6510288983) (lf 6510288983)) (lf 7986815065)) (node (node (lf 88255274414891845003001860) (lf 1080980471888609364) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 125908377247941) (lf 8855301941074556616748) (lf 125908377247941) (lf 125908377247941)) (node (lf 1585320401457348696) (lf 936826797213990924) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3309861))) (node (node (node (lf 13355835527) (lf 3482023) (lf 13355835527) (lf 13355835527)) (node (lf 129753983303844) (lf 9298077833243826683932) (lf 129753983303844) (lf 129753983303844)) (node (lf 130306155323595) (lf 7527136372163099492404) (lf 130306155323595) (lf 130306155323595)) (node (lf 15906726059) (lf 7969876227838769135638) (lf 15906726059) (lf 15906726059))) (node (node (lf 95667109314694) (lf 1135014319085289502) (lf 95667109314694) (lf 95667109314694)) (node (lf 828761849185206420) (lf 9298077834343338311710) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 134704738771141) (lf 1080969471202017344) (lf 134704738771141) (lf 134704738771141)) (node (lf 16175145169) (lf 1108019661100728436) (lf 16175145169) (lf 16175145169))) (node (node (lf 153937533648916) (lf 105558351306816) (lf 153937533648916) (lf 153937533648916)) (node (lf 8389107765) (lf 8855355982071061905448) (lf 8389107765) (lf 8389107765)) (node (lf 14564360392) (lf 1108015258960576620) (lf 14564360392) (lf 14564360392)) (lf 139104597410012)) (node (node (lf 88858040197222780681601030) (lf 1135039055815114787) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 127007083520135) (lf 954857685445673004) (lf 127007083520135) (lf 127007083520135)) (node (lf 8929278100447367282850) (lf 936856484028383244) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3522871)))) (node (node (node (node (lf 1335431) (lf 3424585) (lf 1335431) (lf 1335431)) (node (lf 2751782949) (lf 8855193845887406506012) (lf 2751782949) (lf 2751782949)) (node (lf 12101532535098123534344) (lf 7527091332868290822190) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 15369543845) (lf 114361558482958) (lf 15369543845) (lf 15369543845))) (node (node (lf 109962438189188) (lf 711654507528044572) (lf 109962438189188) (lf 109962438189188)) (node (lf 1071961176664227982) (lf 756691605259616286) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 43435743043599) (lf 963869282746941492) (lf 43435743043599) (lf 43435743043599)) (node (lf 139104127639757) (lf 1098992669294493732) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 3557007381) (lf 1135001672419401772) (lf 3557007381) (lf 3557007381)) (node (lf 135802102669463) (lf 774711500119310376) (lf 135802102669463) (lf 135802102669463)) (node (lf 103367511432038939215151174) (lf 1080976068271784012) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 139104664576181) (lf 1044953874765250648) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10551816850382935736334) (lf 1080973874818842696) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1564831) (lf 7822203208151649861676) (lf 1564831) (lf 1564831)) (node (lf 6510321741) (lf 936839991085285384) (lf 6510321741) (lf 6510321741)) (lf 3482023))) (node (node (node (lf 4630814725) (lf 3391835) (lf 4630814725) (lf 4630814725)) (node (lf 128104447385737) (lf 7822203199355556839452) (lf 128104447385737) (lf 128104447385737)) (node (lf 119310502109321) (lf 918829986730311726) (lf 119310502109321) (lf 119310502109321)) (node (lf 16577847527) (lf 828744804740546580) (lf 16577847527) (lf 16577847527))) (node (node (lf 5167751181) (lf 963856087936163868) (lf 5167751181) (lf 5167751181)) (node (lf 925761) (lf 7084333437505344225310) (lf 925761) (lf 925761)) (node (lf 14430150867) (lf 918834384776822838) (lf 14430150867) (lf 14430150867)) (node (lf 9298240007367613317292) (lf 9076861025044543668262) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 954862087049461892) (lf 1135014320159031342) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 106115288703145) (lf 7084360464600666636328) (lf 106115288703145) (lf 106115288703145)) (node (lf 135804116066455) (lf 138546787385422) (lf 135804116066455) (lf 135804116066455)) (node (lf 7986667575) (lf 9076897092324469669996) (lf 7986667575) (lf 7986667575))) (node (node (lf 1573020) (lf 117653516173379) (lf 1573020) (lf 1573020)) (node (lf 46734412161093) (lf 819749695416352812) (lf 46734412161093) (lf 46734412161093)) (node (lf 1826911) (lf 7969885227341442498568) (lf 1826911) (lf 1826911)) (lf 3440925))) (node (node (node (lf 1543626759) (lf 3342691) (lf 1543626759) (lf 1543626759)) (node (lf 8633859947400709554314) (lf 819740900531290140) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 13758980235) (lf 9298122879135705120814) (lf 13758980235) (lf 13758980235)) (node (lf 132506789388457) (lf 7969732112650693017622) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 3154239499) (lf 900827138461597726) (lf 3154239499) (lf 3154239499)) (node (lf 11363716799950764785684) (lf 7527091324072197799966) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 102762974726248130400632852) (lf 9298239977124063477814) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7584211053) (lf 134154378739828) (lf 7584211053) (lf 7584211053))) (node (node (lf 118209782145159) (lf 954870335600754742) (lf 118209782145159) (lf 118209782145159)) (node (lf 1564851) (lf 7822284270745919422504) (lf 1564851) (lf 1564851)) (node (lf 6510288981) (lf 101166211096614) (lf 6510288981) (lf 6510288981)) (lf 206716105719896)) (node (node (lf 125905692598437) (lf 117660831187030) (lf 125905692598437) (lf 125905692598437)) (node (lf 8412634141899923931268) (lf 9298059827641410191404) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 876645) (lf 828744804203675660) (lf 876645) (lf 876645)) (lf 3260711))) (node (node (node (lf 7305658333200028598407) (lf 3408249) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1433647) (lf 1134992876326469660) (lf 1433647) (lf 1433647)) (node (lf 130305886871693) (lf 864790090944610356) (lf 130305886871693) (lf 130305886871693)) (node (lf 1071986469458493610) (lf 9076861016248450646038) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 122893) (lf 954870334661230632) (lf 122893) (lf 122893)) (node (lf 1098979476296204436) (lf 1134993975838097438) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 121510330671253) (lf 8855392024062220468288) (lf 121510330671253) (lf 121510330671253)) (node (lf 16443662547) (lf 972891881875374148) (lf 16443662547) (lf 16443662547))) (node (node (lf 253979) (lf 963875879145463872) (lf 253979) (lf 253979)) (node (lf 1564735) (lf 1134999473396236328) (lf 1564735) (lf 1564735)) (node (lf 761883) (lf 936825697433911304) (lf 761883) (lf 761883)) (lf 1958111)) (node (node (lf 100617059377319) (lf 6641539521041959993372) (lf 100617059377319) (lf 100617059377319)) (node (lf 1035937878814244998) (lf 8855401020266358947884) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7047258181) (lf 1044949472155336716) (lf 7047258181) (lf 7047258181)) (lf 3375425)))) (node (node (node (node (lf 1597587) (lf 3490125) (lf 1597587) (lf 1597587)) (node (lf 57727112241161) (lf 6715389547731715719196) (lf 57727112241161) (lf 57727112241161)) (node (lf 128106595147973) (lf 8855256906177794457646) (lf 128106595147973) (lf 128106595147973)) (node (lf 7986815079) (lf 936856484162600974) (lf 7986815079) (lf 7986815079))) (node (node (lf 11476770955) (lf 878297595318222876) (lf 11476770955) (lf 11476770955)) (node (lf 4362461225) (lf 6641602572536254922782) (lf 4362461225) (lf 4362461225)) (node (lf 12322920488879339945998) (lf 1135006070466150452) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 132507057823917) (lf 114361558679590) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 46732801187861) (lf 878307492130979886) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015642742935) (lf 8855211866882985787432) (lf 105015642742935) (lf 105015642742935)) (node (lf 119311441748167) (lf 9298113888429124780108) (lf 119311441748167) (lf 119311441748167)) (node (lf 139104664330421) (lf 1108004269548552280) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 86441664369572064459407374) (lf 112163272900684) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1581247) (lf 9297942734051098345516) (lf 1581247) (lf 1581247)) (node (lf 8389369941) (lf 114361558433800) (lf 8389369941) (lf 8389369941)) (lf 3522827))) (node (node (node (lf 13221568645) (lf 3318163) (lf 13221568645) (lf 13221568645)) (node (lf 1044928033423917192) (lf 9297942725255005323292) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 128107132035209) (lf 8855355985369596788782) (lf 128107132035209) (lf 128107132035209)) (node (lf 16577781927) (lf 114361558532116) (lf 16577781927) (lf 16577781927))) (node (node (lf 112711552835723) (lf 1080949679992365084) (lf 112711552835723) (lf 112711552835723)) (node (lf 7717969971) (lf 7895990176750040891422) (lf 7717969971) (lf 7717969971)) (node (lf 14430134419) (lf 9298077847537477845046) (lf 14430134419) (lf 14430134419)) (node (lf 61029808201775) (lf 1044942878038360132) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 5838725143) (lf 918841538447507508) (lf 5838725143) (lf 5838725143)) (node (lf 105565532897448) (lf 8855247895680004816936) (lf 105565532897448) (lf 105565532897448)) (node (lf 9076770979996205891734) (lf 1080980466318442580) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 135805995245751)) (node (node (lf 1351843) (lf 131948912164931) (lf 1351843) (lf 1351843)) (node (lf 97926681115941660810297348) (lf 8855256905078282829868) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6376054863) (lf 1062963870396416008) (lf 6376054863) (lf 6376054863)) (lf 3359007))) (node (node (node (lf 4764917767) (lf 3342697) (lf 4764917767) (lf 4764917767)) (node (lf 7315234853) (lf 864776896805077020) (lf 7315234853) (lf 7315234853)) (node (lf 59928551710789) (lf 7084369478396991160372) (lf 59928551710789) (lf 59928551710789)) (node (lf 1080992019110461608) (lf 891813891356016662) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 3154370575) (lf 954849988058832926) (lf 3154370575) (lf 3154370575)) (node (lf 134702591025331) (lf 9297978755151535980574) (lf 134702591025331) (lf 134702591025331)) (node (lf 134704738771155) (lf 7822338327135587500096) (lf 134704738771155) (lf 134704738771155)) (node (lf 132507192107241) (lf 1071975470918910040) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 963870385950048390) (lf 107214598307894) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1400987) (lf 9298023796645367906344) (lf 1400987) (lf 1400987)) (node (lf 6510288969) (lf 127555698122856) (lf 6510288969) (lf 6510288969)) (lf 14020088513050675347548)) (node (node (lf 99517413499013) (lf 1135024766928781398) (lf 99517413499013) (lf 99517413499013)) (node (lf 47834058006599) (lf 918828888426643500) (lf 47834058006599) (lf 47834058006599)) (node (lf 1990885) (lf 936839991353720844) (lf 1990885) (lf 1990885)) (lf 3178801))) (node (node (node (lf 73733) (lf 3539321) (lf 73733) (lf 73733)) (node (lf 25841409253391) (lf 963856088607408156) (lf 25841409253391) (lf 25841409253391)) (node (lf 121510062301325) (lf 9298059832039456702516) (lf 121510062301325) (lf 121510062301325)) (node (lf 59930564993069) (lf 114361558663204) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 1543675923) (lf 864785690951942188) (lf 1543675923) (lf 1543675923)) (node (lf 65424633159703) (lf 963857188119035934) (lf 65424633159703) (lf 65424633159703)) (node (lf 8117540287063797563540) (lf 9298122889031309770816) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16309182643) (lf 1098992671441977412) (lf 16309182643) (lf 16309182643))) (node (node (lf 1269907) (lf 1080969471201902627) (lf 1269907) (lf 1269907)) (node (lf 4228309039) (lf 963862685677174824) (lf 4228309039) (lf 4228309039)) (node (lf 104576584825608356753915930) (lf 7969633025762309292040) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 2072817)) (node (node (lf 127005875314855) (lf 8855148809891132719132) (lf 127005875314855) (lf 127005875314855)) (node (lf 48933166964805) (lf 9298239971626505338924) (lf 48933166964805) (lf 48933166964805)) (node (lf 7315693605) (lf 9002983962463372509196) (lf 7315693605) (lf 7315693605)) (lf 3506497)))) (node (node (node (node (lf 1409359877) (lf 3391829) (lf 1409359877) (lf 1409359877)) (node (lf 101716168335525) (lf 774704904257503260) (lf 101716168335525) (lf 101716168335525)) (node (lf 114912455614601) (lf 864786791201767470) (lf 114912455614601) (lf 114912455614601)) (node (lf 7449927719) (lf 1062963870799069198) (lf 7449927719) (lf 7449927719))) (node (node (lf 13624500363) (lf 864776894858919964) (lf 13624500363) (lf 13624500363)) (node (lf 4362444841) (lf 774706002561171486) (lf 4362444841) (lf 4362444841)) (node (lf 14027423944) (lf 864791189248278582) (lf 14027423944) (lf 14027423944)) (node (lf 139104127590573) (lf 936856485773213734) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 117110136283283) (lf 954870335063883822) (lf 117110136283283) (lf 117110136283283)) (node (lf 9076653869361651925158) (lf 7084333443002902364200) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804653084887) (lf 1080976068271931468) (lf 135804653084887) (lf 135804653084887)) (node (lf 1135041812513849524) (lf 1099008065410072684) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 12819095695) (lf 112156629106755) (lf 12819095695) (lf 12819095695)) (node (lf 581699) (lf 810742496161595436) (lf 581699) (lf 581699)) (node (lf 8389369885) (lf 1071957875511640072) (lf 8389369885) (lf 8389369885)) (lf 3277077))) (node (node (node (lf 11074183301) (lf 3473761) (lf 11074183301) (lf 11074183301)) (node (lf 1400875) (lf 7527082315773431414812) (lf 1400875) (lf 1400875)) (node (lf 8560226109437932765320) (lf 1080959575597367342) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7584161865) (lf 1107986673335975956) (lf 7584161865) (lf 7584161865))) (node (node (lf 112711552966797) (lf 756691603313459230) (lf 112711552966797) (lf 112711552966797)) (node (lf 12282388627) (lf 6715425577628246376478) (lf 12282388627) (lf 12282388627)) (node (lf 64327135158341) (lf 954863183003811894) (lf 64327135158341) (lf 64327135158341)) (node (lf 16175194343) (lf 972886383511928902) (lf 16175194343) (lf 16175194343))) (node (node (lf 47832447049751) (lf 963869282075697204) (lf 47832447049751) (lf 47832447049751)) (node (lf 499755) (lf 819747496393097256) (lf 499755) (lf 499755)) (node (lf 53332287348821) (lf 1135024762163822678) (lf 53332287348821) (lf 53332287348821)) (lf 135805189939383)) (node (node (lf 1351717) (lf 963886874261880899) (lf 1351717) (lf 1351717)) (node (lf 112713432342661) (lf 864785691690139692) (lf 112713432342661) (lf 112713432342661)) (node (lf 14967038111) (lf 8560262102494514708488) (lf 14967038111) (lf 14967038111)) (lf 3522847))) (node (node (node (lf 11208302727) (lf 3285391) (lf 11208302727) (lf 11208302727)) (node (lf 130303739125925) (lf 7822338307344378200092) (lf 130303739125925) (lf 130303739125925)) (node (lf 12249052438445024641036) (lf 819754094670823476) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 1080992018976014504) (lf 1062950677196406806) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 96217938911371) (lf 107212987695134) (lf 96217938911371) (lf 96217938911371)) (node (lf 101716973625493) (lf 7822338308443889827870) (lf 101716973625493) (lf 101716973625493)) (node (lf 134704470319253) (lf 9298077853035035983936) (lf 134704470319253) (lf 134704470319253)) (node (lf 132507192074449) (lf 1071984267011932264) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 5972877321) (lf 900827140743299136) (lf 5972877321) (lf 5972877321)) (node (lf 4362575901) (lf 900812290893873192) (lf 4362575901) (lf 4362575901)) (node (lf 119311441764553) (lf 118761215164443) (lf 119311441764553) (lf 119311441764553)) (lf 114852565098911132447113276)) (node (node (lf 8412526037914533249156) (lf 131954482479200) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 98531217821732469624815622) (lf 94564443078700) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1892547) (lf 1062950676525318156) (lf 1892547) (lf 1892547)) (lf 3522869))) (node (node (node (lf 4899282953) (lf 3391869) (lf 4899282953) (lf 4899282953)) (node (lf 131403384971431) (lf 1134992876326617116) (lf 131403384971431) (lf 131403384971431)) (node (lf 130305886822541) (lf 9298077846437966217268) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129722466349) (lf 936856485638996004) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 12013723795) (lf 918841537910636588) (lf 12013723795) (lf 12013723795)) (node (lf 11437512780695877238806) (lf 1134993975838244894) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 9003002018649834291348) (lf 918844281589432392) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 7852679221) (lf 9076861041537218084932) (lf 7852679221) (lf 7852679221))) (node (node (lf 10478164998020038606868) (lf 1135014321366990912) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12953575599) (lf 1134999473396383784) (lf 12953575599) (lf 12953575599)) (node (lf 1810587) (lf 828744803935240200) (lf 1810587) (lf 1810587)) (lf 16913400000)) (node (node (lf 127005338427527) (lf 6641584557038233780252) (lf 127005338427527) (lf 127005338427527)) (node (lf 48933166964745) (lf 7527082325669036064814) (lf 48933166964745) (lf 48933166964745)) (node (lf 16443580645) (lf 828744804337893390) (lf 16443580645) (lf 16443580645)) (lf 3195205))))))
set_option maxRecDepth 524288 in
private def p36483 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x431e00d8023003e38cc73f84e9074a1804862c42d07a1430e40590af03d143060c18039204141be1c3906ea17f060c001800d09d204aa85ec5270ac942ee09d83dea1733e7440350b79d1e132471950b580060034859c4eb21630b8c09750af906e1f4284ad0950ed23a42856c5210a361622855c27303d142a635390a78bc21c6a852c39d0bf2130c1db45398332055229bc5370b0214e27e3c06d1f8d428e2578534a1431bb430585e6a13f13141db509d8c16139c81d4f45874a3d1284dc023076a11540ad80f101e638cc70490971ba9426601c90978306415a84ac2f72119424e3a48e7705c63a3a00ec021003a3752848c6210a1a0f7a192c63500c20fc2191c323069e0c92847c03120bd42360d99084a11714941f85089800e000c0a850878006054a842c61b00aa07aa1f5c3a707d5420e11884390119420603383eea0ff074409382ee9f3701b47cd507d8a460faa391c15918e60dac5cd415986c20d6c1ae8ba882ab056400681548e3f03e409446af8e46175c38f46ab8d5e1754355507b8e0a1c2467850798c1e078226ec4dd0b1141de04a80c0a0eb1bb438e50738dda182c38e5071828603fc837c2ed06650c26184830706b141b60578df0a0d70e1418e506981f2054a833cec91d9a1b347654a6381b61acc710425b815e298a0e2c1b1004e096c0e2506581f204ba831c12505d5418604a80e2a0bf0254062505d8372082e31b820aa0b70dfc7d9505981ce091c04a826a8fcb21cc3f25057812a030a82ac17902e6030a829c4b10df1414604a80e4a09f06ec1238018a09b09bc364400f801e179a773c39f07b93b6e77387491db5412e15c8358a0931d147695047808204aa822c1b90c66179a821c64503d2410607588508faf21e43eb5003801a400a81fc245050d40f62658883104321cc410503b874a10bc01b83d0a0730e7c0d987cb100a07ac39783dea06f189c32b487f90fe1e2e3c590359076171a438c8830e9a1e363c68870a0670d843ac50318b221d5a817c39d076940b643c8804a05706c40e247598ea61d62814c05d010d409e11a823d03e2021a812cf570d91408e3778588a04303e409540c98892163c22f40c7818e0014064501f8b420eec242501d82de0de409a819281bb05bc1bd80dd0329406e389870d0bcd11961b586870eb91186230856d08c904c6289812d9f261eea047c12d000e04c2046c08f0006023280cc0410799405e009800d0b7e039280ac66908a514b6009809902ae14b42c443f380d60fca3d3c8730f4d4006292900087e70e9c297863507e5404e1c68774a02306e418582270411403e2f881c49fc30e9c7f044ed8a460fc226dc4db09da1622806c31b1fc9402e04d827d01c540262ff8656a00f0664802c1532007004c0725001883615927ffc2c106b13ff62d084889ff70ae418f4ff583323fd40714ff9808204ba7fbcec71d921d1c7684ff58026054a7f9c0f902ad3fc61d281b7008600627f7c4af0b113fb63078043079d200641b88009fd706647f4c1510026038a3e1c87b0f853f9e0cc80e89fcb1bb43a04fe38c563f6a7f0c52508360fc27efc0fb06b13f2e01f82e5025d1f260cc8fca8f131e243e440a182f202827cac09d01c91ede7ca87b69fbb0e9c1f64fdb874e0fba7ecc7610efd3f5e318863905113f1e1d38fc69fab073400c4fd38b3e164c5fa4fd18b6a16ec5ef4fbb9f761eda7e7c4950f1e1ef23cac7950f6d3f3630486a88eaf1d4c3ab4fcb81ca004c0a84fc9841618cc31b87749f8f18e41f74fc58c6e08227e1c1b904153f0607f81509f7f03e40a84fbd82f606ba40cc8191f77222c41c4fb98246047400c4fb786b21bd43a04fb58bc21c727d9c24505193ec62d084f69f5f0e9c1f94fad9f2e17227d5c3a70c720fca7d4c1b90c72082a7d3c7770ef633ea7d2c4af09f93e8e68f877b19b53e8644588188f3f217c3cf4f9f8dda1c6a3efc7790d462f123c9c7930fbd3e7643d87fe9f3718e41044f99907220964458824903b1eb441d478f8f1e20723cac795107217227cbcf4110753e56445887c9f271e344144f91900220dc3e34f8f8fba21cc3d74f8d8ffe21ec429485982ea05e407247b38ba21ecc42c4f8b8e0a0d9c3ad4f898cc61a9a7c3c7dd10e6220a7c2c24505113e0e31486549f03091435081cf04cd197e2ff871d0bba195232ec65d0ba6197a7bfc791110d3df605186711ef121963c788649eb70da47ad4f7586ca3dd27bdc1bb037a0d627bcc24504d12f3615782a317993dde35187669e8f1d4c7a34f758ea6167c382875a9ee70dc47a44f719ea20e4a7b7c7f10f5b22043d64f6d848a072c7b5847904cd3dae0e58264979f0d841ae8bce9ed31fc43edc8810fb53d9e1d483ab0b113d9623485889ec7150425484ce9ec302f40eb826a9ebf0b4c7ab4f5d80d60fba7adc59f0cfa1d727acc2b91eaf09141ac4f5582da167c0bf4f53820e059a7a8cf410fe13d3e2898f4d894e16227a5c795104a144a7a4c2b505f93d1e2cf875a9e8b182c1e848478f8203ae43c87ca81d303a400580ea8ff31e4c3fc47838f06211c2e84f4381f200627a0c88110fd3cfe02d80e49e7b1fbc79dc88b0f6d3ce605182689e6f174442887b390f2211a3c8c7910f653cd62d985c89e6705b42c9835f02fd3cc60b785b506ea064a2e6c44d0905172e2e685690b95) (ReplayFast.packedGroup 6 0x18ac1d380e307ea079c1f78d8683cf0f841098e8903da18ac1d380e307ea21240f383e105ee439c74844918fa617443f6884e886301ac84541e781c63a2426a85ff1d1e0f8402581b303da18ac1fa843100ce382413881e70fa61fb443584911d22188c37583eb0a021cc226cc4d90b11124674484d50c0239fc071840509223a1a26ace8903da18ac1d380e307ea1354743815f10933d7472644d587c206cc02591011d22188c0f587cd10f6212407183f51d1207b431586551cee10c40358e4d02b638cc85a84d51d1e39fc37585f9073a426a880c0e307ea3a240f6862b07e23934873c49121cd0fc61d3806b0a5e0fc2248ce8903da18ac1d3849101c50f8674481ed0c560e9c07183f507c239ca862c5a50b110fbe03083ee89230fd483e443183da038c1fa8fe31d110f8603683ee83db43140228e81073e3a241f08d8700ba017c02d8e4d1ce638240d986250862189c3148e8d1d2209ec248850d05ee07b2218c0e31d120f846c38e7704623a042188e7f07ee420c74350b78dba195284dc5d10dba1b8c84d43e19d02038c1fd8e7f07fe3a1c8628e8909aa38cc0ad90b71c9907b60f6910107c1431674080e307ea3a2473b90c51d0e0ffc1fb8d871cfe08c401b808aa18b3a2484190c4a18f09642fa845b0d1143166c3910d21893fa60d990cd03d20bc41378fe8a18b3a2407183fb1cfe1354719815b1c99135630084d4a17f06640a947e9800a43fa29cd0051c65135627490c48763222c3f4834c81c7038c1d880671c1201840788d86898718ac29c43b181c63a247408e7709aa017c739805b1c1209c4022805d1c9a18940d98231073e000c00590831d0e14141ef8807101621ec41b87ff0fa207b417882f7066a3a4431484311cfe057471982e31d1e429426185f900520ec46ea90bb88aa442a81dc2f107320cda18cc319207639fa26ace8901c6361c26a90b780c6441a84dce8d0cc23a2a26ad1151ce601147268e811b0e01e48818e910c52057c74390c702b638cc03786251cee0e7c001800d01e6375426a8183217e04ac73f8f9b21361ff485b8879219a201485d51159b0e019488350c9841a02327cdc31921913b9e30e84911dcd069e2f086c881c73a240d38d871f36038a802c033010d038e0d38d871d123a0473b8231010a401480880e31ce542be3b086a4a00b069c6c38e891cee08c404280331c66420c743815d1c99038e31280590366001400380311baa03bc704819901c60544802826f05e242bc4054f9b874e18ac21283ee89ff06e47cd44fb89f615ec27f50fd82ba43f2884c3a507a143f671990fb80660212857d0af03d943c632b90eb8baa1b22874c5870b0614c2867c03101091f5e3eb87ca89db00c40434431886243aa0d3ce892212069c73b84ed219e39348458e8702c238cc01c90e921e23a3a874c5f30bf23a2c8748e7ea19f433c0d350e3874a00f487141a7834e3a0218cc4e909d60c6473f41a781e203cc7048dd521f63a1c0b0815f1cee38cc72680390306066438f8fbf0652069a87dd11501e637540788e0900f213b46a68e7709aa3a4487d8e73037218b487e44d58bd2353426a511581e637540788e09222a3a1c0b0815f1cee38cc72680390306066438f832f034d44560798dd501e2382403c84ed0bd2353473b82271ce643ec74884d589aa39fc2fc8e8f0dda444c719815b1c9a0664293830f02a9444e17184eb0e4144461878336a21f0b541ac510d81e6375407890f91c111a263308688a217060c06144ed80f213b4884c0f31ba913b6276910781e23822845c62b074e422a882c4e50acd422e210908a89db43e427650ff83320392276ce4d09da3a04867c62b074e057c8678e8689db43fc2768e72a00b0e7c1ef85012009440e1cf82f721224334880d0af101513b62768e9121f706cc310804d01e203cc7048dd521f6202c41b87d1219a07a417882f704de3fac72650ff81e2382431681b91a9a39dc11390fd840e08241c2827d06060d6287dc39f2122393487cc19920a143a61d385fd007a105c871c47f079d438623e846d0b1114e630090e289db03c470490e11d0213b47438e7702be3934297830f0a7143868708e7321f23a1c02580f101e638246ea90e91ced405e80b8588a1f3438473990f91ced43a687d8625073e012c0d990e904de07a43e987ed101a0f7c28287c91c9943ee312839f05e20c3c8668e4d0fa614143f6880d07bd43e60798dd501e2382404a8625009606cc3148d4d218e135473f909b216e43de0f490f584de039a85bc0f31baa0e7c3e687d310f61fb43ff880d076a0edc1ef84550a02425c7f290b6a1370e7c02582f1061e433472687cd10f61ffc84d815b007238ca26ac3a50c0210b401e83cf07a211f423684d50b12147c2b244ed874e18a421084eca1c306e431490e0a12f00e407890971c1143ce0c1803901850c662fc8e8e86270c4c18c8358a1e3060c171871ea1df21ec42485d0a1db06e410450eb8c02196a874c09501cd439e0af8e86a1cb0e341ac50e3882e1952870ce77044e437e1868208a1bb0e7401183b6a1b7198c36450d98dae189c36450c5874a4312853d0a70d49435e2938ff2a1ab1bb43b0871aa1a709341ac50d18366188c17b81eaa19f10841f750c580824312866c1b30c4a07aa808c62d2021432e3b48e8ca19312f427483b71cfd)) (q (ReplayFast.packedGroup 6 0x11cc1e7405386a60d4418f401d81c63a040f3801d028201741db80531c121fa404243b781c63a040f380591ce6014c704801d028201741db87c90a3f0534260c1ef01d10ede00e80e31d02079c0298e09200e0502071c01d0282038c74384231fb1038e0a080e30e8e1d2473b8e911d1e14bc31a830f1fc907b607c90b0828339dc00e814100be07b474384c1076e079a260c01d03da3a1c0a0805f1c9a015c74083b78c72108c7ed41ed803a0504112805f21fa39320a0ce4d003a038c73981b300aa079c0308e7702823a1c0ae8e33042a0edc84287d30fda215c0f680e3042a079c30d801d07ea106473f85ef0c8a1d1c3758e90876f038c00e805503ce018410a81411d0e186c0d982f71d2218d41db8e0904e207a43e987ed10ae218c7ed83f51f350ede0f3801d00660184071861b0366021c10a83f5083239fc2f786eb0c8a214c428887b10f21ffc3e590f7003a00cc07185ef073a004c04a8dd500520edc85284bd21623a3a1f6c403105107b67ed80e30c6a21aa0a0c01d00aa079c03080e3084607b474882f7042a42343e7885f0f420fb429c80f70282062c84543ed803a108c03083a70a020fb220ac0611fb50ed60168828864b060c094801301810c6610a8804841318c47ed41ed88460e9c291832483cf00740718e810632079c1fa83fd07f23a1c73f909d1d1e1d0c20a41e79d0200740718e7703ce3a1c3a38e91212a173c73941e7863239dc8558e332186038c7408619073e007428f8e910e863a3c84e8e7f005a08247398215100a40e474688790ffa21441da81e70c8a115474586cb03d90e5633186a484130c6473b90ab1c66007407187431d1e427473f802d21860174740839f1a9a06e486a82250616201c19b83350406082443d839505ae17742ef85d30bb61ffc1ac83b7076a092c26084bd08aa1c6c22987632159147e8618e7701c63a0430c801d212a39cc10a880521950c660718e81003a353472683191c66057473b8e8710120fd41fc8e7f006e427474787431d220e642b2851f010e06b402d81a3069e41ba404ce4d063238cc0ae8e87218639dc07b8e81003a40ec73990d5212a08944048e9110be14343d08399066e0bc40a0818b03590c6674080e306320fd41fe83f9216a3a1a18cce4d1d02038c4248e73042a440c748903b0bd217b42f783191d1e39fc74384f30dda424c390503b9d02038c10a910320763a42424ce77003a089484a8848a1bf181c87150d780ba02127acc3851eb1426e07c909aa1ab007484a8e91044a017c0718e810c320e7c1ef90910a02393418584c0a187007407185ed0bde3a3c84e8e7ea16b39fc2748566a12b017c1128854a077038c30c8215100a3a3484a903b215f1fb43e941e7842a079a855c01d0066038c02e80f921663a3c3a18e91061e435a84fc38b0359426e18d8156a12f00cc8144319803a038c2f485ef0631173e07187691d1a06cc30c82150da209cc40281e90b9e1f4c3f688630d71422e1cc81aca0fb016c0435043810a410600280e6a077038c30c8857207520160d982730da2410a263d0410c89130600e8157000e02121eec02d073e1f343e9887b0fda1ffc40683dc87df00b41cf885310a221ec43c87ff100a0f761da83b707be0f7426384c10b6e11242bb83ef0a253f160dc831b1f89401e02e9006a0771bac322501983720c3431b8204a02f026c0734855837221527ecc5250ac93eae31a907c9ebb20ec40fc881103d20a61ce85ef213d13be1cf882889bb13bc26e4ee7873a0eda0f5c1b303d509ee0d98ee704f6430a105c06903720c6c1054d878c0a435200ecd871eba00727cdc0e30ed23a3430a86d10d72173c3224f5d81c6057c0b08e771c9a38cc07c87491d1e0b8c0798dd500723a260c1812890d71d1c74848298a0a0f7a1f0c1b3215500766c3801d07c238cc0ad8e4d00d644321f7c82910e620c21f0c01d1d0e0f8473b83ef0a46212674880e30e863a3c171878b87320ce21f7ce871cee00746c380e30f1617742e9863522260fbc748478b81e2139c704473181321622273c0671f5d0f463688644803b007474342838f16207a00ecd871d02013407184010c320e7c1f0821d003a39cc73b82830a020f7c40588370fa240ec86642839cee038c1f0863d0e6239342b2843f05063a443a18e8f09ce158a141c399222100766c38e770506038c7408d87009a212431e815b1c6600741e8843e90ab18dc86f48499cee361c398828385063932398cd8701c618f40ad8e330aca10fc27485628dd7038c36890ca89ab19942c443e181c618f411e83e11c9a08dc6c38283861601a46a680f11c1206647f58fc120160a0c1ac4415a17a3a421f0c0e30c7a08f411b8d87043a056c71983e100da18e47ed83f5082a39fc2f7847d0a463a4430b84d50c8a1d0c36586d31d1e3a2c1cc8fd889ab008c07185ef073a214c43d87ff076a115407990971ba911f60368faa87df1d0c74743e19b0e056c719804901c618f411b801d087e13a42b183d180820e940dc8d4d01e203cc7048dd500ca025484b801908fa11b407e9016803b038c74084010c320e7c10e85650a020f7c405883710aa0f8400d8023003a39fc1d284e920320f4423f85e903ce3a2a1f0c0e31d0218641cf84010a020f7c403887b0ffe3e6c2b341ed8c0a198c85741e78da61912071ce8903da) (q (ReplayFast.packedGroup 6 0x38b44398f21086a1f44405804507be14042b24027803600c4043900d009d006e772804f1bf2006c737900f041a08ac11882251d2a3cac7578255004e186c02a81b10f8203ac7428e2d00b641c41fa842301223c32838d00f041a3b941128eaf003639bc02a82311e56186c1158e951bf2009c12a81b10f8203ac7428e2d00b607a41379039a082021a807d00f009d006e027900d1bf20234772820d045608c41128e951e563abc2f8861b1fda1f0407588731c5a3c8402784350036400478650158dc2128a7f6c02704aa40aa00dc05900ba021c002801b006a00c474a8df904aa40ac7f687c09fd718340ef43ed8c0607720f6c8030f12071a027cf29009e0fb47868feb202a3a540f6801b006e00cc0188eff1c9237e41fb84c504aa39ca0f6cf29009e0fb4786901503da3cac02e90710109217e02c862507c107b674a885f03da3b9242fc01b006e00cc0188eff1c9237e4262825510bd07b61fe86191fd6017486b8087044a3abc02c87491e5e07b477f842b1e4107b681c84bd098a07b47245039805e17c442f8ee70ffa3e74075885303d20a543225015809e00d4772822b21ad3fae1068feb1d2a00d486b4feb8436083c7958eaf091b14e477243ed809e017479483ed003600dc01a803300623bfc74a8e491bf2131412a848d04aa217c7f18f2a90bf086c2018e72891b0fd42128e7304363caa1f6c04f091a40a2027c04f1e1a01841f68df9006240e2027ce6f1fd638b41f68df900623ca480a804f1d5e017c8408088809f1414027803104e2189442f8f2b211a203485790c91d09423628283df07ee42167908eff0c02038a42fc62507fa085442f83dea02b39bc2828e2d009e0fd480a8f2b0c320f7c40690af210a3abc10a8e84a10b0fd473785051c5a013c80a8f2b0c320f7c4038f9d00be3c842158eff076a392484090fa9fd70fb46fc803100b602141f68df91cde3ca4849908507ea423402a820d012a016c282862507be20348578feaa1270fb46fc805b09d941be31390b687db39bc79480ef1c5a0fb48375091806a021a837c05b20dd412601a826c9ce717ec8158f911dcd0fb60778e2d00b639bc794909107ea3c8420f9049086e43ec7868eff1e56392402b85050052186473983eca12303bc716820d07ea016c73790811d5e3b9411582311d2a3cac013825503621f04048908d891a3c32842ceaf2103089477250798c5a180c876820703be3d640ee507184623b92837c087006605747245049806e10ac044503b8c1e077281cc48d010d405621b8f20a02300d4042500f811a403621a8f20a017004c097448d883e3c82243c61b042e07a209ec4870afa1232048c62500b206cc1cf80eb205a3fd43ff83df012204f40004ff58c4a01647f6c0eb1fd743d40f44e7f850a18cc7e14857850a215a728ce510a0a39fa7f0c4b90dea041226cc4e509b113be02b84ee9fb318dc8064fc98b8e1e0441d4fc585720b9a7d4c18305dd3e6e16090529f1709342f34f7789e60f4a7adc66b1c9b025c1274e4b9c9a392a7a3c38906b13d1602e90689d2718c47d74e91873206ba15bc2b721dd3a3e1a9906a9d1b047c0824e8b8bf23b9a743c13b07bd3a1613881e89d030ae41744e7f8a1a3a4a728ce4f0a06394273dc2bb020939de02f80889ce339ec10a8e709ce742e41ef4e4d8a0a141c7424e3389e63d12704c5c10345375622780a09a9b0d4c193488b8f0a1f42440c09908da1f3a43dc86b0bde00b44298f9d1dcd21e679d819290e70144138861b03d121ae2f7864490d3181c1e74867879e13f2431c6dd0cb9217e40690af03d1215e3198206909f03e4838452d801614b2192c03906490c6630d831884f7187413d484d80c63faa425c0631fe91f2603187c8909306e47e440e3874a038a421c0692135210636790c6906f0e94850483580b2440a419c39f212120c63a19048836306c480744658ea611920bfc16d02fd063e0b7818e832b05bc0ca475f8ea61d7a0e1c1b1038507260d881c8838f06c40e3418182da06020bec16d02f90ece1ce83b287730e741dc419782de065a0c9c16f032506460b7819087bf0e7c1ef41e9836607a2417c7531eb51fee3a98f8a8eb71d4c3ad475d8ea61d721dac4030769024e3fd80928fcf1fec3f347bf8ff61efa3dac7fb0f691ea63fd87a88f371fec3cd4817908621023f6c843102d1e1e3f687868f0b20dc3c2480b906e202a40ac8671029204643388108f33219c3cc480f90e6203a3eec8730fb91e064408780869b22041a648139102204a3cbc88b0f2d1f8644587e0848721a4121400190f200022e8c84f0ba120b642685d09053212c2e84577906a15da3f5c8310aed1f5641985768f2f20b42bb4781905e15da1a6c7eb0699090e3ea824281271e5c04940018f0200023c2c78500011e1e3c3800090131d8430290a8900b017486747ff80b243323f4c3a721011f4e0db9078838b17dc0e247cf8752405206ec5bb01b91f2e0358fe08f430194805410582ee0412127c1bb049d081e0dc8206840b06e410244538752114a0c4c173031107860db81e083bf06dc0ef41dd836e0772101c1b904050f361d283cc87a70e941e942c5837a0b1225dc3ab0975068e0ba81a28dd70db47a343cf874a0f3a2e7c0691f890fc631a83f08a7301a480843b780da3ea20f3c3a51fd905062d38f7681c7) (ReplayFast.packedGroup 6 0x134729401f8bf63fb200dc01f0036011479086df09450ece0318f42836318940f4401ba13a06c4031801a836306c400dce6f008a006c6e1815f1e5210cc79041b18036370c07981b11bf1013e07d82c4808b01140278e94844b019473f40fd80c642fa027d09d0036370c0798df91e4200ec027800d00c639bc112815b1d123922027d09d012a00ec6b290ff01ca39bc1e882251c92060c1d980fd02510116027909d003606fc0228065046d011600d8dc3008a006c0df804f213a007c04a8237050a039a0d8d0f92139013e00f909d03620824027801b1b860f7474a80210f963abc02588731e424034209841b1e563bfc79481611c9210a413784870f9a03cc7ce87c31bf200e48554429a13a06c4033801b1b86039c04a804483633c8478685f10036370c1ee8e95004221cc21487c1205621440d8860f003e42743e58eaf0c4a013c21986391e5510a60278f0d003e42743e58eaf205a189400d8dc3009621cc07581e904de1ffc1ef8fe7027639ba0d8cf291e1a3c842148f2b0be2007c84e87cb1d5e1894027801b1b860f7474a802110e613bc3e08851036218e615386448853007c307804f0036370c1ee8e950042189c36f84291dfe13bc3fe90a520123cba277c01f213a1f2c7578625009e006c6e1804b10e613ba2f8c3dd1d2a17c4795801f0bd2189c36e86568c1f183c7958863003d183e00f909d0f963abc3128f2109460f7474a85f1009e006c6e18021003e42743e58eaf009621cc365864510a621443e180eb20560a4c243404fa13a007c00d8dc307ea08247868401009e3caa104c0670411013e00f86270c72013a1eec01f0036370c3e783dd07ea082478684011e563c8431386030dbe19621eec7cf003e0f7478682090c1e106c790460f90ae39242628f2f0c1e1d2479548578f9e0f74786801f0c623ebc00d8dc302c23ca42928e7687bb0f747958603003e189c31c86568f171324745460f807e424c77243dd9dca007c84e87cb1d5e18943e7801b1b86012c439878b044a0b7c1708e6f1c923cbc1e881610bda183c7f4801b1b86007c84e87cb1d5e18943e7804b1ac6359c1ee8eff0086077407490511ef1183e2f6801b1b8618940258873003e358c6b385d30baa183c77f84c907ba21ec0f486cb20991f3e84e80631cde3b94112878a8f97019442b47498e923ca20d3c5dd034d1c7e01d81dc8c731b7c79046158446077a2b0c6f1058914761038f5921d9131601f860d05ca077a246c5f11fd90f36307804307a50c9604c87ce81c719ac127404f8036370c1fa83fb201e1962023c5e10baa1c8200fc01b1b86007c022c0f31bf1009e28e85170b11007e0278f2b0036370c00f83f5080210242038f211e1a3ca477f803d08e6038c1e685d309d21f2c013401f803e006c6e180450092011c73790f91c59007e0278f2b064a3a542f8801f1e1a3cb400d8dc301e20c647168f211d5e0254033863921fe3f6c737841b02be3ca21f7c0390306430438f84bd058e07b477343258036370c84d83251c92007c786806720a20f4600d8dc302b64202192c01f1e1a0c94716803b074e06dc0338095003203f46b28f2120a20ece04a910b034211dc7b24325803603c46e140e38826038a00fc01b1b860134796804f1e5618544398d631ace007c01e80391dfe39242f783250c8a21ec262815b07dd0c960278f2b0da23cb200fc01b1b86426c04a801b1b860c94011801f1dfe392488584731e410c9604a801b1b860c9477f8f2108e60ecc8858f2902c239221d9c42708e6127a192cf2d009e3cac30a88730bde0c947ce885307a10c9604a8325009e3cac2f7902f08aa442c724804f1e5617bc00d8dc3009a3cb430a88731ac6359c0ad83ef07a10c960278f2b0bde3cb430a801b1b860c941da902f21763922192c04d0ffa40b42a583de809f006c6e1909d01e63c846fc8095009e10cc794815f1cde071e03190fe809f006c6e18f2101e637e48548eff004642748068f0d009e21cc1d9803b1d2a17ec192803b1d2a000c04a87fd10063fd43c481c71d5d0ece00d8dc31e4203cc6fc90a91dfe008c84e900d1e1a013c796861d009a21cc2468eaf04e607a43e687d11f3a202c1ef8501093e11541d984bd0a86158479450ab8bf640bc815845504a2417a246c01b1b8642a477f8023201a3c340278d6500ca187c74a85fb038e1f1c4008325a05e115424f41c78bf6006c6e18023038e40ac1638251064a39240ad848d1cdd42a6300842901c538ce0208e3281c700f40715079902a1f5230fc22320f10f8630f83e0a143060c83b509d8036370c84dc0f11c59424e116860305be077a846c5ff0ca94036315900c89df03ac81681e909de09bc7f38e6ea10b1134337508385720c82027c01b1b86013c1fd803d1dfd42060cc8e6ea0e306640319050a01f180477f4027804e39ba806c41d0fd139de0ad8e6e90e7006c03c8dc2844b006c6e1815b1dca0b7c72440918c72081a027c01b1b860fd41fd9084804f056c724401b809e4034864804f0036009c7868061084613b2013c01b0062013c77280270c3218947958eaf087208c473b4027809e3b9401390831e55009e00d8031009e3b94013800b00be016c7578e2d10e61f343e18f21086a02341158e9501220fe477f8473079a031427482511c9200ac0d84091809e009c02f8eaf00b6)))) (q (q (ReplayFast.packedGroup 6 0x470c1dd813d148e028c8bc4615848a3e144a089450b3645d43ad8a470df616947bc8267017237e40c1861509661ba427e842709f1477e1c983710552317c0f78b34a3bb02bc85251db849242128ecc1830915475e3bf91cb18de1b0c1c6867106c20aa41518b35174a1a6c7c28c7b03de166c62f875d23ab0dc47b851d38ff20e4a8e8c6eb020e1bec27d51cf85462e928e6c6c30ca61ba28e5c29b180d47262dc8194a38f0dd40ca51c58f5a45d28e1c0bf04d147063629084a37f02fc7bc51bd870e0d628ddc1cb22fe0b9a8dcc13302d146de09f85b9032546d60e5917f05d946ce09280bf0311432e33d90caa363074c11e51af849610a28d6c59f221520be417859f1efe442a8d5c1d30bcd46a61a9826aa34f0b6413551a583a608d28d1c18305cd465e0e5823ca2e307648aac24504cd1af635e86c10bcd38ce2d48e32a27f16948cb51198b66446285bc58d216d3a1630091549ce716e489f4d8186ca3602121c02f1ce505c60288e84812705c404941b5836a090a058c369016142d61b69178836301640d84ff58b2e3fd27ecc36b21693eae2938fd88c2b180c30a4edb874e3eaa419c05710651d1e76d87430e8e3b628b3c60922e140ee16e91669eef182c7bb4043808640ea3e9c0430fa546861c686c703e63e128cfc58f0b9102c62ce80b0a33b164c1b2855b0b8e2074898519b83ce437c132519983ea016c11b51979aae18240ef919582460622724c36d0b3e1eb47a0817f1c921baa43cc13310f1464e2cb811106da05fa8c8c1ef20d51a1633f8684a31f166488551758b3a45d28c6d1870bce0af47ab518b848a0e343618f5723130aec6fc518783e61b047c25185826a3cc28c1c5b10b26171a098c131032546062dc8137032510a61c28428a2ff0d4c8bec1cb04cd37e6144828d012a37e26b2cd6505d145ee1b08d62a2f3167c0c0517780ca4172796c04109ba3cb28bac0ad030145ce173811b209d38261c78e08a2e300ec13181e0a2df11ac23d8588a2db087c42a43018c0a451217fc301068a0bfa8b5c6610d7145a62dd8fcf0321459e07d85609eef01047bb5165805e17ec7734ff380ba3fca8b1c55d0ab6152c68350a78c0a429a8b0c4270949131e26381e89f2317ec7c8478b8bf600bc3c54f91805e3e4213dc05904f51e2e3c582c903d9457e01785fb205545760329050801f00440074f91a05e3e448154e878d4a02f435347ff81d640b474387fea2b717bc81751598e7a14ea7d6cfad0eb9355e01d91589a9f1ac43ba4d459a8a355c10b8d4ea2b3182413181dca2af18bc3644847908e40aa8aac41720dd454e01880c2a2a3167c1b6875c9e7b3cf41c9409180da02428a7c7b511121d7222cc4590f2d45360e68086803f00bc2fd914d003d450e30380370856450a8a6cf91205d436633190d8a29718b432b41ab82e605d40d54fb59f6a1a9a8a4c0590631123610d848ca28f01341ef51458cc641128a1c471079d21860b981750351216e42d8801205d202e4058860a22716d4889514186ea0e4a89fc137032144f604081f5047502c60588180a2771a2c34a85e6a273181c30284f4a26f1f943f951358cd21622899c1bb03720a1a898c5931b0144be0a2814b003144b629b853b095e159a895c4af0abe13da894c24b0519449e1d283a9090544962c790a49e6f1c3c38a85e68d0b1a1433b8f36a24717742e98720a243164c885511f8b26442c40e85c6a23b16cc88dc593221620742e4511981b2065488bcfbb0b951e6e3cd88449c670624719813ca22b02ec0c445838b0e160c29a5113832a44367dd85c6a2170da40558180a213128c09e4db59de236d41fd8f02a20f07bc145510383ea0c8a79bcf370c8944061928588a1ff019c29d428f8c1a0782145c28f06a20a2a232c58f10fe119287ec23b21f343d411950f783de0c8a87ac60303c1081631b8204a1df16443fd50e7896e0412871c0650405424e8498882a1ab19043a850cd86c607041684e49820e3922865c59b0eb9432637a804ea18f21c43754f879f0e0b32861c1ef051142fe15a82cca17716342a785c2a17318343048766a16f153c26750b58d0e166c3af50b18b361192855c345059d42962248462a13b1504381874ca13712a42a08512a1272084267508183f641aa83cc7851059413639a873b201f1a5c34685e6a01b222443950098e0a3c827fac3670e161d6a7f6c1cb05760b9a7f4c6411da53d0e0e582329e5f0ae41754f2d8c0e4422795c1f506391ec62cb874d0f621d6a794c44908b93c8615a8d7c9e1b078c17d4d7d86ce35f43ad419786f216e409f872f032e0bf477fc7e50f753b9631982049d5f1b0c1c6828900ca0a3274ac4b302093a2e7a0875a9cff099430481de9cef0db42cf86710eb939be0e582e89ca712bc2994a3d8ff628f2724c6fb05d538b622484969bf3019400c4dc39e8240c26c6c5450b953606087817e9afb3e1c1674d679e821fea6b2c35304cd358e2cb87030eb521ce38186ea90c7041c27b48579042132a26bc4d70b111f3e09d82fc8f9b41e422e47498e92117a3d8c78d11051d2640a87b08cb31fb4443463988a61622307c885102a118a2f8c26504921a92277c6050e3a1784352448789d61aba214c1ef050d0f763c7849487a31e643de4045808a0f4402c80571af90f460228d8d00aa3602022c0490096) (ReplayFast.packedGroup 6 0x1e448ba8a1f0a9642743a68be70df6418a931c59b05720d848bd875b17ce1bec83181aea4c30ae4361838d048a3d5c90b8eaf10b1497e2cd868723b949761c6890712162f5c91b913b248a470292dc37306ea2ae292cc35305b2099292bc1f5209d495617482eb03b20614929cf670bcd494609281aea49f082c424924d80ca3822925c1cb046a08f40408848a4930a6c1578c50a1d7174c8754225844a212403481a2a48f04ec0b3524586a60d5c7c5524386a60ba2920c0df003148fe146828b06a6210c175523d998a04dc569523b857a1be291cc2e905d600fc0ee5237920e242c2f349db93b6277c2f352358cfa2f5a919c48b084e1222918c1250b4a062413182eea45f0aec00c522d85b20622915c6c50d8e0e340ba85c11ece1dc67ab8f7b057a179a294c59b0b2e344a16ac6150efe070c29482d50b9b2f141498c2485ab1b0c5e2897112ea173433887710d161a5424e86e3229e295c0d688610b82473c41b82d524420cda8a7c36b0b3e453c8d642d5871a16a416a47718b9a19c45e28cdb0b3602bc3b890b0a4531c0c2aa874c8b9b1b0c5e2836b12e225d49148cdb093a4734374864d0c8e48ac52b859f235a1ed4444875b1ac61bec67685a10776120c2e683370b0e179c15c88370df148ae4ba83372436473c0d6522986d6166c34380af0eba1dc6442881508c6112467245298c2a1dfc0e187710a524442913c5a9031114b61ac92190b1114a629686e30a51355e6ab82ec8a53127436186950a5206ba912c6fb05d925063d38168906f1cec4a0452990c20e342d48f7b106e0cac0d685c11ece488416ac2d5031211bc05a80bb08fe16242948019087612cc25b856285ab3dec16a812102360d64911c24b003148860f880e105153d3e2d48361176a2f7c70e8371077604941c9912b03121fbc5f6846f104a16dc09d854b1e9d487e2538512906f218419b88370ed63d9c90d4837a3da404a296c1af0d861b94430838d05be0cac3298ff1024a16940d681890b82404c296808303a220da90ec28908860a3290dc173057245b290cc44d089e093a90ac38f035920de01e8445106e4852296c0c520be14b40d15215a25610fc31a87408a53404c2c486350de614a43a0520784960a428b6c38d0e761cd47c5cf7b1f160d623b8c6150efe070c3b8911185360a8c5c9484f86e6213a3b8c6150efe070c36187710656473424e8ff1035a06bc2e081250b4a404c0c4872501460a8c862c361176a2f5c5ef83710b3611241c987ef0fe220944098f4108be1d6c1d686fb225613f427d8bed094e14f42db813b0a253fc61518e1d86c22ed45f383711ee245ea3b8c6150efe070c16f444380ca43b216fc2a905462c520e1c4430ee2070c0d6916d12ea05d42e0838f0eea478412382491c3a3824888820b035e194c0e582df04da08dc2298187017202042c48101209d38768b68c251fe21ba43298e1c9fe305d41c791e1048e45b4073806500b61b9c7af8e1f984a387614c8b52838706b435f916d184a339406d82510d960fd42e0838f218a06bc16f8cdb0dba1b843b48e1d1c3e3fc471286810532072c30b864503860072862c38f02ea4784123835322da0664073805b00ca1b743b48327066e3d7e0e5823690ab060c136477188861dc2427c3711829110e36c81ad10c21a6c34685c1071e1dd47bd86e50dc621547049217061e44441f9820b039606bc11b808108861ce40ab8013109e040422990c51b0d110e0e584430a4e20dc3a048558dc61b94430838f1ef617043ba869710aa3d7c19b81af0396481c31b9214a40f072c34b868d240e110c41b800f0bce484e00a80e6906f0af4376873305da04942b144438d361a5c34684430876020c1d2883707a6403c09285a50de613e2903c3a724253d7e39d920690ab21847bd86970d1a3d7c7c280e110aa46340d781871ecd485e1c68fb2a42b08dc04080e7013602547b55213a01e019c3998faea4230af41ac520f8bae174c3a0520ba3520bb28fcc5a503111dc68b6877123f219343298647241548361ac8f7b0492179a905c1ad02ea17041c787752222068c19b920785721cd41ac82470492003c07351f9a2da1ba424e92070656072c13680a323f148260348848a40f45b48fa5203a40630f406c8ab8a40b2d948ba8a0ca3f7076413647718dba1b843b487710ede47ec0d6520381ae036c575520186b2091c07351fba2da1afc7f8832b039609b405181af05be47e614d91f89fe305d419b82b906b2091c0d791fb1c1205240a681431f5e3fc41368187017247fe7b3904e9fe3075c7f891fd810a10fa8fdc7cb1fce0c9a8fcc361182a30d41b8859b07261fc43d68f41216a45ec3ad8a33188a1bec09291b4a2db0e3436182451f0a3abc13382d322da3d5c2c28774a3ef41648fb8067088547de02d905890a700f41e947c38026055a0e1c8530f86070a8fac2a905362ca28f9c6f30bcd47c623c84a0a3df016c70451ed8b8206b28f5c445087601847d74f5f848a21847af8264a3d302fc0d751e781b216ec0ca51e5855e0a8c5f951e38abe394a8f0c26723bf0b4c1ac51d78d62473e2e0838f0ee9472e092818885bf16a405f818905be09b28bcc6c70bcd185664b8c6f23ae18524a0c7350bcd18566378c970efe472c8e786c3071a0d841228f8523be1fc43d68f411ac6322430a8c7b093a)) (q (ReplayFast.packedGroup 6 0x33ec4f0837d0e96072c4f28d13046607bc2948cfb0ef6495a689c1cb05720b9c7378033035205cc0c1812502360d641368d871a2527863a589e0a27b060c059922f05cd27860e5852919f627941c1877b1a862784119823d233609140f882671ed617f4430918b20a2416a7b6cf6b016644f24f0cccd1a862bfc4f0813500ba020402d8dff01ae39646298f6d094927864f289e10352466c1228fe11ed600c405980188e9714a43a550278c9a1a348c647ed847a08d402f905c8e9733ec1c081a514fe05d40e589e50ef6495c1228f5704ce3dac15e86710146409c0188039017a08cc11e82ef1a4218f437d83010b3a473c3928d2f0e9642943f68874a04f09147b581cb04ce3f840ba820d13ca27846fc8855231638242f486051f0217f430382ef0942409c759801d07ea0fbe01783eea4af350c8cdc29d18a53cae0a48f2a8a530e44294518b871a4aaa8b8c2b305d9344e92b831e8a5314a43bf4957a112435a4a9c38b1ead193634b91708a5314a44f289e11a2609140d7817325a23dac05c918a8a53344c96892bf035e09147b580b9017e072c1338173058e19348cd895306e20d847b8852892a7255c4a9918a8a53099c33885290eb2169409286fb09fa13ec2578564a5a3344c0d7817325a114a61328267017e19c4294875ca5a702e413252d1848a3d640d692cf87161b0c94e921ca59b053419052cb826a0bf2689cd130536314a964cf6b25870d4c1734d13858e19348fa81af25860cac0e582b905ce041c1b08d1311061e9c14d8c2b258f01ec2ae816a9a270cac0e582b905ce049473786fb0eb61d642cd85970ce2344c962c0bf255d4b0e163864d109e47d41b081af07261fc43f98f410f4e0a6c615807b0aba45ec0b58c45020e16948d992c30b3630d2961c75d0eb619c437d91b4a39716948e552c1840a0edc10180690a6d4afe1c2824503960cac0f782671f0a1b5c11a52bd86e20e4a912cf550dd6041c91252bb8492099a112c5c1071e089295cc2bb01f20b9a95bc35305d94ad61b0875aa5671cf43ba51a382e6468c1ac52b18d1642128d4d1a905cd4abe0e5826ca55b1b1c80952ab8d8e1b143b852a983964a9e34d826ca54b182417652a390264292950c7250ee94a7e0e882e6a53b0e343638289249f18dc8e74291871a17047b385e710aa1b1c1484225a49e08948e7529b871e1704772924f239d4a661af9174a52f1ac494ac725239d4a4e79d929186ea479a8c4c34f06a64622947c57b0b0e122a946c1bd245d4a2e5be90cb16c94a2605192878eba3dfc85a4f7d9e821eb42cf90b51efa1d72942c24906b14a0e02d8088a44f02fc913528188023b2293fc3d70929498602d8232a4830dec0ca4fe182ee0aec7ab4fab8b3e0db493b817e90ab038492046158c9a0b5430a88551f563f840d6523f8e7a0c827f0cbc50b9a170436190130e6a1cec4b8897519ca49f466d926124953eae326861505aa21540d68bc506d617342e086c320261c943d88ced071e339493e8cdb093a3f8406581a3035e0fcc2d48125077644ac2e7865308760a2c7d5923e8b9f173c14547b18e0615543d84fe1978a17042e686c319ca49f466d849d202625c44ba924b2442383c8e680df035e1a542d487c91fc23abc00c4fe18576046c08282eb1fc212cc38d527da16249ee32c925ea4c3127489d91cca4970a845a94eaf8242445242aceaf035a498415c838902ea0d640d791a3049225c44ba927b2496215293dc2b9071205d41ac81af234609244b88975239e492e82691fb106d3abe9258eaf0359492e0d68e1f071e1704329924aa393035c1bd91c8a4f3019407352779efe1baa92ac0cb1c11193632681aca27b02e400c464d8c2a0b543bf864d227a495488852738df61d6a935c3bb225549560d7838f02ea3dec2e0927306b209248d1926b239e49e493b92550d2e47ea93cc6ed1cde47d2935c6dd24d5495692a85e70e3616947b351a384ba468a939c84f06c20d4c1c987f11e8249cc13282d90312162c3ae92758ce209a2916c66f04d615f4916527386c2213c1599273239e1c941c987ef0fc20aec15e8353030e02e4059818324f20bf40998e0924ea1a5c0ec8266a4f30a6c60a5275871e05d47bd85c11ece00648e787c900ce49d493bc64724d549d63a0900f001e19bc2c385330abe1c6c8da91f4a4e70af41a9838f02ea3dec2e086bb0d7e1b64133826903b2061c929527182ae068a937c69703b209aa936c187017e4402935c38f0b82492c8fa513d835a44f488852698e360baa89ec17507120ae47bd8359048e44f40d7526781ce382242ac6bf07120ae418f83210db201a410381cb10aa0b9a89ec2b9053647d44938653039644f41738f4f8236048400c464d8c9a1dfc16a86151e9e06b2932c5bb2039498e056881521493d3e1518f4ea42f0d4c14450c58df61d327a7ceaf05be06bc5da83710d860d841c987f11e8238748e787250b8205d42d281250312028c86291cd0ce23d3c3ae859b17ad431624e90c49d5f1b0c8e785c102ea0e341228f57242e3e147bd8eaf057a18dc28e865303963dac8bf823d0d36403c0418f67030e415a326c77f05aa193430a525d86ea3cf48c0464d835a0a8c326509d877604f2326c6c3239e1cd439e873b0e4a49845f6909d24ba2f5c34a864d093a1ba284ec2b906c2498c44188870f1a) (q (ReplayFast.packedGroup 6 0x1d8417685c10242046c7b391ff106e413c926832685c33db40e181af0b5606b443088b10ece44f4387871505c20b5c05c833704ce0e1c0dd824923fe17047b38837064e41148e751ff833a05240a191fea40b1e9c0b551f58b320d7c8d1c11102fd22c68fa8f6d038621840d785ab11621d8489e91a324070d4c16d8266a27b09b41728188916316ac3b3825f06a644f445882eea27b0b6489e425f86b2097c17451f59eda485270fd1f51c3d44f6131818885a70b4c103502782223d8a7d4c1d725a527860eb89e09edb1de40e14f55815a05f2294c36d22e9147610e82131d350c064a087ba8387070c1c1921484070db47aa41c38a52070c101830112ea25c40d681750a3a3d5c0f88f6d035d1d2e25481308603080c0e18f850d861dfa101c399040606e40e182450e960c040e58f6b03e2099c0d4913d017e17642f1877b0d490c063a581c3035205cc7ac81c30e9606a410183010ba6176c31981ff20b641443bd8f7902e61a9491392591ead0c060b9824521da4874008918b0bae0764133826506023ea2458c18304c91d2e0e18203037209143a58175034a22c40e58f6b2512099c45a9027116a072c0ba81b90b823f847ab82bd24063ecc3b4918b06023e042fe82ef09420c9401c812b09b23fda901c8b5033221540188039017a128481bce591b2e35160ad8e369163070c101851d82ea091494e8f590a3a110c458485987f236b2101c399040621640e58233046a4a2c0d4485984061dec0e18f85048a0a1c42c80110e961b143638d4502e6462c0ec826704ca18147d44d45848a0a1c031901900b600447c29203240a40dc6a28770a40b000c00581d904ce099435080c2a4072a3c5a18a0d16da0de41b691e71efa1ee242cc24501ca2164828801504ca07648c5420383863e141228203065e072c11a8f6b04ce1b742fe86630d4a120491542038732070c12282870332080c80cc2b90639080e0e18245050e03849738199034a05d47c2874b259e4064101876900f2368c6bf82f71b15406612288f3141a462c90281d90d42099a101cb43055a332a0e1c203073206b410181c3203245ce1958224a0330e6480c92e306164b7c8e74d8780f615740b441c38386361c0d641c38a52361c61282990a52361c5a981cb02ea361c3bf81c3035e4ba411b86490c9e1b7437191cf22fe09b49428183001e1bb417641c38a52361c10182c70e961dfc0e181cb02ea25c44ba81af1eda4a148b982370c92193c36e86e30bce473c13686ed23df060c8da517399a215740438033006200dc91391cb04da336c67685670dca0ebc7774f6d86a60aec7b64e0186da48926c3c3990405249e1b6859f250d1e8693b90b4840f097c1ac42038a52080c4ba8971040e387c0e58927057207d417381af02421e82493c203035a089410348b180d23822103c5290406081c65181ad05720c744ba92d0840f14a41018c25040e072c11981ad259214a44b88975035e1e8402d808100c201740d18cd10b7e339467980db07ae04ec70047a183961e82103c5291c3e080e3a588b10406072c1039173057207d473782e70df606a40b992bf030604940c2811b1ed609b482786711b0e249c46f8f6713860c8406b85af0b2e04cc0c887b70ead45ce0e59173047a18b47e1806500d206a48f782e7030609b43719203253630549768ab8a5370a7466592ed15f947be0e59173047a18b47e1806503520d4c8bf8f6b0dc602fc90184a11c1d478e3a0876b23c545ce0e581b900be4b247e185df03521e8689e8f6b06a645ca103c74b04064a240d28a332512069414e877b14f9080e10388b1035205cc8f7820305724bac594807923460d643d08d7301de35aa101c20300d24bac5948c15157201e409a8d7e840f22c494d82b925aa22c494d80690636081c31991cea3df017c97348b18e964bbc0e58233046a4a2c0d48175251222d44588a3323de0ae418f8e6f250a18a437685ff0bcd4a260e5836d251239bc17386fb020e1bac7bf8f54a513167c1b6835322fe3dac3389288a5174b240e592d91cde0b9c2ff8183024a046c7b5826d0e3606ec12386e30bba179494552d9a59206f41a982bb22fe3dac2fe86e3017e02cc35285e30bb64a2e00c80810ca9480602e8150a3df4bbc0e582332592069494591ef02ea4b649008e08a5b305d40de8353057645fc7b585c11c12016c04a9057003212047b3528b82ea072c11992c9046a04cc02e819d010e1944329864b1ef64b6473782e7250a4084388928aa5b31d2c159835322fe3dac05190db239e1c9414e8ccb14fa0ddc85a92d905f94bce81b865725e318a43ba52efa5d62ca4156877b18a14bb609a8dfea5d70a7414c877b16f94ba602e91eea5cf43ec867808503ae0b9c972c35304c94b260e5803300624b22971d29b035946ce2d291b2a5c318dc0328206a5bf1f2c704500d86da3d543da900ca5431ac495052dd89761622945c71b0bce13c47b3520586da05ec9028f7f25154b6e16c8358a5b31f843d552d7910e1e448c952d5864218dc9268206a5a305240a181af02ea4afc8278358a57f075c09082e6a087016c821513d817244f295cc07b19a14aae95c925780ba055a4f0c03104c91d2e2948cfb073214a467d874b16fe1dec4f04d6583b235928cdc1fd0511463614682870c66344e02f90ec93c30ab46a1474b8a52) (ReplayFast.packedGroup 6 0x6ec0dc8288889707ec840806305150ade0e182b717ea112c1538d4288970e447d342b79eda0dfc0bc81a502e6070c3bd8f7b056e112c1b586790d8a1b1c15389df09224bac98a4679856e3db41bf817902e63dec33c85a52396049483193172346462233cc1790ef60adc22581a50cf1112e7b6837f02e63dec0d281c312164c5434186b10d8a1b1c22592eb26211a0e5da8aa5026a242c0b98f7b0d062f9c8e5906320fe4622341c7030aaa398c76c81550a4e14843ba42b79eda0dfc0bc81730ef63dec0d286fb056e1ac4362876f0d8e112c33c85a50e321c44929467986d60a9c248cccb15fa34dc6968d630f6e4992225cf6d04de070c4848905154a2ed45f98bdf06f23f4409a926501b24c543dc87bd0f7608347a0878f0fca125c24c856d08961d6c3ab833d0cf20be417e862303621ca424842b79eda0dfc0bc877b034a1d2c15b8353051a0a24032868320a2472a341cf6d1dbe16f4809872506d61ec41538d36856f1d2c1b58f6d06fe05e40b9877b1ef61d4c0d2826f0386434c1ac823f04964c546d186a7218e1c4415389d913ba2bf44ed816f0c2607cc14580cb0f92332c1bc8135031e398472f87b922d619d4341834d056e2172863c71b1dbe1bb4835c5bd0ee9368e2ec8da29dbf055476f82a719953b7e2b182a715fa4a2409a8e5a9bcb472c09292f48e973db41bf8179034a070c5528bb5026a0de43a582b306a60a3414480cb03c6063c77f82f88e97070c7b6837f02f21dec0d28aa5176a1d2c98a890b02e63dec1ac8de50496368a3a5c379026a1c443768be70eea15547e885bd17da1cbc3a54da3a60a4bc4306811b1b4600626f2c179038606943bd8bb5262a3db41bf817321a62a9409a8bf312163dec35385e703e60a2c3e48e610d9e397a6f0c28d22ba0a226d1c1f124c20a2a431c2e725e20772414c05b20a11ebe30486a68f5707cc14547a18ed20d643b8c27f063d0bd613e906a85e712bc2af85a1077613d212dc149028600620dad31300d20a1a0bcc1af1eda070c0bc82b90ef64c548c881b5054e1dc44ef86fb05d60ba401f902110c206a4795825a836b0dfc15c81ef063e464448587690e6a1cec39e8289051649140cc81d325e23d1411941799eda0dfc1c881c302f221843bd93151ef606d415387711a86277c53e86fb0e0602ac8a78d370ce2095c343907f1f4606a46e981d305e60d6412d824d24421b1c3b4905313b50bce1a982bd253a47042f3425b86fe3dec1758359023e488a0dacf6d06fe05e4430877b1ef6070c98a826f17ea242c4848905176a287c7e98bf302da0db412d86c50d8e1da43d080f3014a06a44318de10e062f9c83f81b502fe041c8d582ea836b1c0437e87530f561ebc3da87a711121d7436986731b461cb43a2882902d206d417a82f29b47368c76890c71dc537866d08ecf094610d421b8d9f8e8e3b82431c6fb249a1bac91b88870e221e448c98be68f432fd43d0870317ce37946ed872f0e8a128c5f6855f1bb9096e0e18bf5143e0db43bd8bf31fa6242c7b6837f02f221847bd93151bc203cc12d81a9239e1c943d88be710c61bec83f8d9f0eba221c3c8817f020e0bac1a982bb10aa0a326cfc6cf0da6367c7668edf218f10dc985486386da1ec45f385a10dd6431c443853d0a9615743c88bed179605fc25783bb10c537865fa8a1f06da2fcc7e990b50f6a22243ae86cf1bc105e67b6837f0386028c063877b262a4a7c3d086fb262e41dc0609133051a002c009801502f20264362876f0d8e48442f381d326320a9c6a18a7d0e06453c69b86710b420f1c308848326371944251531997ea1c0c5f381a90b4238242c484af02ad1e863d082a70ee14c5e01c803b05dd4a7e1a9824b018200e494f47719a861dc453e47a197ea1e8450f5315a62a2c541538b7ca62b0a841568bf2a6270a34143863321d93fbe2d08feea6231c0c5f3425b84b6287c0568bd681c7026c0714d338aaa34ca12dc0ab04b54c3e0999254a61b4c2c090803103114c2e97480869d5f16a47575309a1f6433c0c442f385e60ec291fc38f029a48fa3e7c72f0f9d4c1e25784fd09f2157c86f530582424a7a981c10702d54bf638b9062a5f71eec3d381669edb070c97d8f6d25f94c0697890230e354bfe0d2877ea5fb4bec0e18b93054e314297dc1c30ef6444297cc6fb020e3d8a4cec99d1342006297bc1731ece16a44d052f5a5e21c7c17352f185ce183417552ef80d6055a795c3871e5546f615c91bca22344442e652ed9e7639ca975c12520c646ae17782bd235548e6174860924714b9e11a823d00be3f0a971d21906b11a662d386990ecd4b7e1c881aea5b301e40b552d580b60212968c5bf03454b362db8fa1104a125c2ba8512a5930ae496652b182763d2a945c07b1795493638c8be7244b044480652158b7e05340d14f6d853a0a4c5f94771a4ee46b2170c6bb2561070e0e18f6d05c248540b985ab25161d9c34f8691244a0e348d0924d0ee14a6e0998166a5170b840e581c3244a1d848aa52898aaa34da926d1ed1ecd4896926922524914a1e2e08f66a49b48947b68cf91eda0a74612522b8c4e4bc2912c777038548567b681aea3470eac1d284fca27b00e40954f6f9ede0e4a098c5b9026122c62cc91a285c3070c7b681af0b5606b443088b105c21a7c348833705720e1c1ac8f7b05a6))))) (q (q (q (ReplayFast.packedGroup 6 0x16c4287539f9c2236640768ddca73b2e1c1b58c288f87002c3e1427786f605bc13b47f58fea1fea9c6c175271a068a9cdc0690a654e662a5813725f6460208bc709022d46be38291aea72f16746c042779e761f841d8818f04ee0be2181c35906060a1a91ed0c906b1241e483923ca72b18fc121536986f24da29c9c5fd1f114df6306871ca68b4df49a28c96a6fb1c149be5391865a0cbc162538f8c1207829c6c31506b14e2e2fe8234a5a7073496953878b4a13da18ac315270d4c76002931ca713001400180e4a3e73d9c8f98588a70f03fc9c2c6f5058904fe1bc813ea62304d498851958b4a02e48ca538380d23f029c0c4a11b2d4cc60879330a6ff16fc85141c196fa07045f9537d8e0632229b2c67d26c94dee1ad82cea6f30e440d65377807e09929bac107037e0b2a9b9c1990a694dc61b0875ca6df0534193536d8e4a1d329b5c1151ec54da63dd87e525954d9e1b393658e0a1d629b1c69b23854b2e15a92caa6c310d4802535f80e205a23afc3670ebd4d762e9860925cd48d63dc87db059d402e002900a9b473d048654d219b4634845fa867f1a85368e6d1867b2469368e6d18bf2a26f0ad41b892bd226e0bea99fc1cd267d4d6e0e7826ca69b1684245934d09114d660e78234a6af099433186090d49045e1b2811724714d5639785410e994d4e04e8452a6a31a4434f8836a69f004c00680e6a69b0eec251534b865a4cec9a4c76925d54d1e2d0858908da13f29a2c7091a714d0e338826ca48f152c92346f18de21c72911c36d24454d0601c8128a67f02f4132533d8dee12dc162431f85820c7a99dc1ef070a3e1299cc2c306b14cde009800701854cd63858597022a35f2999c00720ad4cc608a8a70a65f0d9c865532da4723dfc7fa4f8f9ede360208bc1171f1d4cae0e680bd04d94ca607381a29ee71cbc7b95327893626ca445c39f11154c9609b8166a5eb08d497a823aa647036473952b387124aca990c709059d4a2637d9288a63f00ec119531d8006039a98cc0cb242b0e1c90a531583de10a4145849186a61242445c059111606c2987d30f0851485e0c8813321ee46443b49216a6230de43f08f3b05f2063c0f180cb050d4c3e1a99190a61b12cc25882c481c70a0407152f5806a0a3a930d26124994bae0f7805321ee06642144f0d8e4a3c3295cc07101e93ed63028fb4a53f07ec143526386220a1a442d26311094a2e30181dea51306fc166527b8c0609b284ec49d213949863da88891ee9494e0df826ca49b167c6c0524b8c5a110a91cc3650b32045c0bf4f7d86da3df2911c5291efe432a8dbc379236d3bfe2e9871c827f04fc2dc82fd1dfe064a7c7cf8f059d481e15a859f021e35f28f2c007001a02128d7c59f1af93fae134826700763faa8d5c3ab074a13d28d1c03b00720b9a8c4ced122f33b3c3a18ec8a2bb376c6cb80ed1c1d070e78a8f170e863c3a0bcc179038508e697482389fa31b148bc41c3a2ba070c7e8516b82e616ac2e08f6707160ae48698f7b0e2a3cdc90d86c7239d05e63bb8178a2bb1de40bc514f800604aa899d2390ecd40868108862a18f0bac01f82e8a13f060c97a50818016000c0624ff18e2e168c3b34fd98792049c7d84fa78b42122c2c384fc9edb218c01a82e69dbf15742aa8d049c3b16040d1462f8bbe18bc90380189b471a1c68f47f58ad6144a3dbc24b016a3752129c2530eb10b5630185ff05dd05e60e1817905aa0ca41958fa685ab070c6d187b70fea05e46d181c3058e0b5495c82a325151fd66d181c30f6e070c6d18f6d035a05e419b877f0d86488436581af058e0b5476f836105462ed470e8bcb06e2472c2ae839301461fd43f987990f4e03d498781689dbf06b48e787250b820e2c0d788611ef62f144ba8edf19a20dac2d48eaf0f6215749868ced2396049405a9189003212cc2c4810508d244bc2b28db29fa347945e282a719f13e9e16f8f3fa4962f126d1c39902f125c6144828b04963cfa483c13b026a2bda3b8c5e10bb61d0230ac55f095e0ade1dd8fb082f305e415b87710c2924160a490808ee30ae47b681c3120a0a8c16f81ad1216241c8c893050ee1241615c8bc512ea25c41508b5323224c140d687719e5606640a191af00311d2e6d18ce48c2b185415b877e8c2b0adc0e186150f6d1a0e361828c8c2b1dc415e83530d961a0c15b81791eda070c16381ad0d86170494e8615239e0a341448fc70e4a1d040cc81e31f4e241437d874b05463b7e672927d1f4524167b682b303863b7c4824fa7857606f422a8eaf25ee215276fcff1095e14cc29e82a3176a0dc417d874d0fcf1f9c43b41db83b60bba3a5c2bb037a242c42a812105de07443a54da3a4fa336a482c2bb037a2f144ba8ce510aa3abc66d927b1fb1217631b87408ee30adc0e187710f6f2fd41518cfa8ee31a0c15b817902e63db43618f7b06b2092c0d685c10ee20bac090811b030a3d9c42a80191c121e86034828a8ee33db436191cf0b8205cc1ac824b1ef60b1c30a81c30dda1dc42ec85d325e21d04090811b225e21540d147718dda17040b9871b0b4a37949868f671f1648ac31b823a8e970b7c5e24683856e427c7b644918ed21dc215bc2b705723db41bf817902e61e8415b8f6d06fe05e40d281c30ef6124233cc90b054e277a248c17305720d64125844b01ca0a2c0f793148373) (ReplayFast.packedGroup 6 0x2a672180ab014602b41d383a51dd226341b6859f073616cc2e4883b0f5a3d0410186eb22a2358c3fd8107004a1bec2f986fd0ce204f44468999126e449c2af899b02120f641ed891911fe02a433a907892330e9409e8d59241623b47598399066e25947ac8297123102ae0558e430b5f42d4272c7ad1076505a055c0a31c8616bc05680ab09c916be2cf87550bc6176433886e522a21a944438475102e17242d785b50b663d9c0ba88d489cb390c4c6900d09ca168424e8e918b3e3a442e585c90a9e16cc4d64e9186da20ec7a08d631206271c7be829d123d1396721900d131a05ec3aa83a50b5a23fca0b883b224e10d42af84e5133616c474884e3233a23b490589369d2301e47488d92a01b0ea41d2848b28a2041c806820313321eb43da883b1112172c375853d0df646aaa28c3a50756514444388170b9614f42a784f7133151461b683a507561bac6b186fb09fa26623c8c59f0eaa17642f283a5289605e499687fb0e3a270c44384fb0f22041c1014e438eaa17642f2944b02f21c1438e817b002e00241d2810f0252390aa27c7031ded51362cf87fb2895249e4e189a10b42249aa25c179128947462ad85c6a24f1eb47a091d1040526364c69417224e0db41d2883b0f5a3d0410186eb020e1bec27d8986a38b1eb47a0820309921baa7d5c6fb020e3eaa893c53d224e2604a25836d0b3e26342e391c51075449e893944b931a16cc4c25127931a0db41d285cb283e20ec37d87ad1e82080c85a9151020e028c3388fa7130f22c44c3492787520e9489384850ce2028c4935449874e0e941ff8ee8a88f13241dc54458cc6199c1465443830643cc063801304a204ac25e8242941304540878a0896632cc408889fea8830dac33e85910eb950fe302876120e9222e2fa888aa87b00bc773543987c614c2263c2170096131a02fc05f0109222e0149438836706cc44550dd8bde101c86e543ba00603f23ffc61b00961ffc428543988b640baa1bc6710ead50d602c84c6a867095c81554318016114a028c051042a09c4263542f80be00d41108088a85b19ec7d6542b8c4e18cc11b404f85b2013a263c61b098d498e1a99262a853035c9d953b786d619f47d653b38b6a16449d953b58b6a3eb297dc385276d216e06c93b48a7f0444101881d0a7d1f5e09a92fb20390ac602c827307c21f5c158484188b600a442d8840a84f18743c141c9805e072229fc53f230507060e08c94a84b161c2be84f4a847168427a514f801a453a141c58d0b620a0c7b15421826a0de49e1520b8396482aa0fc59f0b863e5c37544d5a2721354352541da3a62112a0dc8712569115e2a787030b361d4c25485b1217620e441d881f1e82132c3ad87570682115c3cb5419902e505e2ad85caa82b0e4c3fbd3a70fed504e31583eaa10b1a3c84254118d3a1c4c3b3540f86b60e4aa06c5b10a8a171a849cff50e16424a975c32d25d53d562ce8f54a38309348e0513186ca44c2a05c021003937e60dc8df89f5b16447d6418186be0602752c21b041e3a9299cc177267135962ff8d64a8130dac3ad41819ede0602a03c8ad0e0622f2a02c7ad23253dfe7bf90b0a8070dd48c0540180d241a279cce49216a0d4c79c46f9857a1c4437c524181ae49029ffc0f101de35ba9e2c00b000603026e4d3c50b9135de27c84f70e3200f41e74d719ae235dc0798dc890a711fc4294ec19b260fe46ca4eb79d6e0fec7604aaf955e386a9fecefb27d736a49f58dbe9b233aac6df82151b214f5e9eb84fc9ae303bc0788d70a7f7161c2be84f8a7f30af482953f78b561d9a9fac3cd087d4fce2c8858f16d14fc61a982b924394fbe1db823aa7d3001c15d811f10c53a362598e8ca37b01ec0b44f0b82ea46f277dd3e91df60fec78553eda7d236a49f5c3f91b5d4fa620084071dd54eae2c8858d1395456e7a7928d27553e364358f8d22b54f9e9f38a190536284a9f3c2a3052628a29f2c1730b560d6416b8766a7c703cc6ee421d9b32087476953e18c923f0a9efc5ff0c060ba2755c213043a3aaa9eec5ef22910c662f68318a7b716442c68cf0a7b315442a38ceaa5bb1e343a74d8b9e6e1d9a28ec51d25ba08546c552dd8a3a366a73ac2bb057a4b720dbd28d05d60ba40db8f4e9b1339d46c8820f1b1139d610c82131ce9120e2d48482a7af079c17747958b6a1e540c852eda5da20e29eac2b907120c72746c2bb1d194f4e2da910d03214f4638c82e8a79f16442c9858f14cd135e27184d698374f3c154829918354f3e590829b16914f362c885930b1a29d2618d17b18614f2e3d680b0a7933c0478784011b65214e3038852863f0e2439a831ea78f0d7c1ae836114454f167dd8192a78716d48868192a76f20dc3ba5283806a4a0a7a3c2b91e8d2a6e9db8a9aa783018c0329018a77f16442c78ae6a7470a4c6114b09a7462c229dec5910b1e337a9ddc4a917d548be0b98b1f9ef648bc1ac4aaf81e236ca54dca9b05262aba584cb1f05320a4c5844b1f970e0a8458f53b98bba174c38d4f71a2f60d847b853b785460a6c54a53b58b6a0dd49d9c5c91f7606529d8c37105f54ebe74c82731dad4eb62c8858f0b1a345a9d5c189003215ec08253a99c2203c46cc52f185d61bb4934d2f124d14e9e40b85caa74b21b4412850ea7470a8c14d82a9160515662ad874e881b156403d840ca743)) (q (ReplayFast.packedGroup 6 0x232409284fc8f6b16cc6be85c8852f25b414b85a50af216cc01685c9107220ec79d8f41129e45ec95a891f11b21ed449e494f874e0eac4738375280646140c989d712b604cc8ac429792da16942bc85b3005a05cc2e48839107621143f087db1e821fe414b894f127a4ad24a7c9cb12920d6c08a870921560e4a14bc38f052e247c1518910923f45ec8588902852f0a5c1b0917b257a253c7ac839306e6247a14bc5d90bca1c6c14b895b06e24af419e8d9b053624ba6cdc6c31f0a3c34809429785723d64497829711ea0cac7374d7d86ea50726b3d3cb107525fe0ba928692db4b7c0164969915201f44de490b84363b22448c90b112124d63588496922f359c41d48e98bf21fea016c77b035a24d43bd88e9005a0a6448b402d8ef605d494389e50b5625fc2d2896d005a14f44b485b30b16170436190130b861c9441e878d245127963bd81ae926b1dec4b485b30ab606bc0d68861250e162c0c385a90b5616942e2896512fe25b441d87031e8249f481887fb11f219c4957893493bf16442c789a8939f16cc2da88d4936b036c71649a182e616a47b34975874a0eac493c5a109f924762ad9420921701f447348b59f76505a445c19523ce1d2606b891c8cf31434717454d8a9a1ddc33c944a880f101c75b8d9a8cf319e43a4485987520e9434d888a8cf319e44ba89e50a9a249c1d483a500fa22d446f858b0b36268434d885891bf1c141b087fb1afa22241a291d28e9319e44ba82a3121519e63bd854d8cf2277c2a682af12e915363bc944b058e153445a85e30bb217943bf871d13ca1c1446f86a50e92128478f48df8022005422a922725ee06942de80e511be26d44e7906901b204dc702454d9f7a1de42a649c39ea24502493c107124e512c08385d90bca0e941d582c7022a270c2d284fd0e3a36ae6ac877923d925161d283ab270d249e45a8927021e25146d5854c880f3b0420084071d6136ae1d283ab0e2e168c27e4da9856a1cbc09f4d6f874a0eac2d184f69ab305cc2d58f66927b1c0c382893c93b70ae419482ea933b0d8495e499785720ca41be831c903b20742e549378b8e16cc4cb49278222270a479c111133122b64e5807d115923be3cc80f4911716a442cc0bf09151ed62bf901d01ba253c7ac891e8ec704cc0ad81a3019603d2016c02d11421ed40c387628f6b00b445085a50b5616a44b2897512d216cc4bf896d12ea17642f283a50e36153c38190bb1dfa20ec22d8dc28ec700b445085ab0b4a25fc4b689750bb2179438d854f0e0637da016c97500fe00b44bf85a312da153c2d3896502f600241d28015018602b42e58de910761d8c3d68df709923d523c8c791134a1a1c48647918cf619f447f45f786fe40fa2a6c07d13c9100e2fb943282730e2498a407f8a9a0e941d38403081201fc37381388bf34e9c4434139874a0e9c201813908133bec1ff8409080a3bb2201c07f08061b9c2fc87908c8716f42c445f9874e0e9432183fd87ee0ff46d5407f80fe17e23c8c3a7074a4faa3a4c5e30bbe17642f289db134219ec4f24403874a0e9c1fa85df0bb2100c9f686551b7d100e2ec85df07ea0e9c3a483f7080619546d8474987ea0e946d484a300fd190e6d284031b6117e66d983a7074a3bbc1fd8f008aaf1d0c36a41c58b6a0de46e4407d80fa1d2429e85570f2104e61fa808b8bbe176432a407f8c860e9c1d288ee80fb022c03e807f0272071405190b50f6a2224a26439b880e21620e2c07d0e92005c0088009074a00540e283af133a04f4338888a838b01f403f87490bc6177c2ec83a70bca249c0e287b511124544858867108b648dc6f583fb07f209b46b7822f1bdd071603e8529124d04e610683a50b9620ec3d68f410272080c85a86eb22a2009405185f90ce204f4a2388030f12071400e924d126e072c8d688fe811701f43a483f5074a26346d3808b0b9620ec3d680f32169022e3aa85d90bca0e94a2581790e0a1c7477b407f8e920fd40088009011601f43a4807f073523be6d388ed87ee36b21cdc3f50bbe17641d383a51b4e36b41fc839a80ff01f43a488ef00fe20ec2e58643880a512203fc749074a1eb47a08643216a45440518671027a01fc47648ef8e9201fc47946438e920fd42ef85d9074e0e9409c8ee908020e6e32d8db480fb01f41cd454d87ea2632044cf7f016101f62a683a51ab2390c41d87ad1e82080c85a86eb22a2041c05186fb0ce23e9c8d6890300fa23bc9058e9080fb3564721883b0f5a42d40518f4122a219c41018107074a1bac37d8fa70e920fd40088009041a01f4044820d0e920fd42ef85d90cb6155c32185671b7d3a46898893c9c871d242ab85ca9ab31d241fa849e8b5f16bc294498d8022002404349199076172a446c37b285115363a4888d0a9a02ac2e5488da65a512a445d2d722a11d26016839ba4c2512a054c2b906523922016d417073600b4054898d074a20ec3d68f41238a080c85a86eb22a2041c05186fb0ce23e9c09e849d138e20bc748439b8152505c41d81398f5a3d0485a845b22a100b6a0b80a9131a0e9441d883d0f5a3d048e287a7040642d48a88999005a222c89387fd0a7a157c4cd8203021242d4446839b014a0004039813902d116be05687488157501441d40a99c8616bc05180ab131a1d542ec83a90bca0e9405680a9132e407c38d944f1359) (q (ReplayFast.packedGroup 6 0x15342f185d907520e94353848b030625d44a286fb0a7a205489585cb107220ec79d8f41108216443b9875b1186240419d91189083239c4de932313ad2056251808a8ee716941d483a5075616441b594090eba1bec33891d909f9138e1cc823c841f39c410d820f1d35022e045854d0ee600b427147739292002400a80c10752022c1d284830bc617643bc86a689c70ea41d28485112204f2045c08b0bc6176427186ad0efa1aa2271c77309c60e9c1d28f051de63c641fc898111f6002400a80c520d91dce271808b0ee61df440a88408ee7022c47c87728117153401684e30115210647d89810cfe263a271c5e30bb20e9c00483a5002a0fd44a486a912b610fc271801d03ba0884062895f11fe243477888411bdd23fe03f8df304b223fa486c5eb0012005406283a70d9a269448680af1bd645246eb495f80fe0e9c1d28f051e3a3bcc78c93dd1d4d138e3bc84e291ff01fc1d28ef50012005447f845b018a37ca419c3991d95138e1d283a712b610ec21f85e30bb2252435483f500fe005c00883a90bca1dcc4308f051e3a3bcc78c85fb12be3c7c38d84bd09c6157c26b943d12fe1dac3fe8153003640b44198e6a92bf1d0c765801b212a4524753495b929215344af85e30bb21aa41fa8009002a03142ad895a92bf002400a80c50872178c2ec89490d521de43b98df101e636da4adc07f074a3bbc7888f13108237b24a7c25504852526016854c908317d442048f980fe178c2ec86e90efa1ab2479c0112425233e06d80d9118922a62cb84a9022a424a03fc07f0a9922960978188902b263440a48939d923acc1fc8ebc8b872074898415184ae3e4203fc02d02a2170c03f853d0ede224c2a688cf0efe168c2d385cb10761eb445288f9115202c44798f3291f3225448181111e6522a615288b8914b228447c80b112c9224e4308f669123178c2ec89490d511e462d985c482a305443bc85c30a9a01fc29e8791117226e448685b3223d1e46153891100fa22523b9c79113d2244433f89a882a3257c03f81510ace05cc2d28f670b7a15920a8c96d02e60e0c448877306b2224c00a85e30b86093c0d2827f00fe0e9c00b80110756158c2de87690a7605441968052912705cc4a7477380fe25b42e18009002a031444881730bc6177c00b80110bca4e4444985a50abe472c4bf8f6702a60b143b990f70d91224e1c1807f0bc6177c1d38011075600542b185bd034a1da4072853b0d92498c7e045c38b8605cc44988a91149224e0b98893129f1694452c76f1ecd224e4a785e300fe17642b185bd114a01fc2f185df0d9205cc2b185bd112524be49788e6915316a42504893875649b47bc48918bbe17641d3801100120e944c245c38bc6177c00480150d92170c4cd895a8b87224445485e30bbe1b242a688bd048a25e403f853d0b2216cc2e1883b1e821fec44d82af11420ab444981cb04ce50dc4bc807f07521beca0382ad11260cbc73781cb06aa0bbc3b784d89123178c2ef86c911220054004895b818606bc12285e30bb209a447ac7790d4922464bc899b0bc6177c3648245071a15342c9807d137a3cd441d87ad112215fc2d083591396234c47a917f132523d624082ad1ed623d2448c07d0b2626f479a88391e76004400a897f01ca2244932895b0852264e15688f492f301fc29e85e30bbe22e42a6859300fa27a436489b90b66171441d88131326169c4bf877911c6216c4bc4993848a22e400480150186269405692752149261e08380a302f9261632b91fc80ff261403f85e30bbe261c4d088b90d92264c2a688a90b6611dc23a85a7117a4edc7bc88949343261c4c2807f0a9a178c2ef807d13421b244de911d122206a44bf847708ea3de24d0c987130a266e2d3899392fe06a24c3c4a100fd153e2a785ca930b01fc4b6c4a112bf1dbc4d0492f93ae472449748cf8ede261a452cd590d4901fe2f185df0bb20e9c1d286c9114a10f421d8657045208c4467807f035a20d62e0898680ff08342a6838d00fe0e9c00b8011002a069407293150ed205442ad8834919f08342a6807f074e005c00883ab035206bc2e087690a624bac2ad8157106922962a6807f0d6226142d9941710723e843b7896d12be233c452807d0ef2264a467c1a51342233c4c0899981b238b24b6c07f0a9a1dbca0b883b0f5a0e444b688a5130f35643bf496d8a9a01fc03e835f1e66264c0838d6f130d20d678b8f011d4620d4734494f87520e942d480bf090925262d386a6927b1b4c3a8493786b64af248fc5912841234e45e92391291225e44b807d125d20561d383a5102a36d41fc88598802369a40ac3a7074a3ba41cd8f028f6b171440a883e852f151c09b93c2805b1ddc4b68173005a0a5c2d489a1250e16f43da859111ce26f44eb83750a8a44623dac96d052e05cc2d49287134216f442c87b5005a216c01682a311850a5e016896d02e6277c14b89a9123e234c94385a51332153c8bd8887102e24da48fc02d0b6a247c2d289990a9e21fc8bd491f86c205cc7b385bd24ba266a3dac02d137a23544d883750f6a503214bc9df052e00b44b68173123e4a1c2d289bd135a153c2fc917a923f00b446a85b506ea26f4464d1d10f6b0d84a0e4683871a1a0a14bc96d052e05cc943802d0f6a216c47347b58b66172441d8f41074a0eac1b0917b256a1fec37d87b511b2) (ReplayFast.packedGroup 6 0xf420482510d4a176c33293f1041a465c84683f520a206640d084a109ae27a400e82431c82056c6d349e98ab6393c1218e6693bf098c17786050ec23dec7f086630db23a1c3528855017e06a2461c28d11860a1a4ebc03b13ad272e1bf8f7b048a09940eb8fe11ed63d644ef931310aa3de430482d913d2110c2ed877b0ef2272c35249e9848a09947bc860911ce153a4efc24504ca3de430488e70811272e91381a88813416c032854e85b309141bf82d924b223b216cc2450812099c1bf82d911db21841ac440980720dfc7f08245118a198c4309211081211fc3039099139510261bf824500723f8446286d923e221847ac837f030609144ef85d30d4242641438a0913d10ff620493c911da0ff46d24a09848a0dfc4ef86a121320a1c2fe8263007208348cb81f1010e0fd400e94431d6527a64e390ec93bf0dfc430824500723f844ebc8e7118906e614681b910a9273e2ad81789397222c14349c78016000c06149bd9e7a064a4dccf3b264516761108d1283031674056818093631a8c8e149ad8ea6165c3c0499981b206424c0c5b707ae12624bcc24d2109216e42d94171995216e41d8f41135a305c4cc8ca5199625e4667859126e219c442d8999136232924bcc9ad182e2664652885b0b56260465a897913630a8c7bc8bb6935b266414d8ca493531c5c9188ff090b7216c6658999194a16442c78ccf130232d242dc999194a26a456a8ccb10b632ea4d4ccbb0306061c0518ccb133232940b985b3282e20ec42287db10261fe414d8c1707160a8c1548bb7168a489c1228cb50b1e11244bc80c904ce0eb41ac81bf03960acc630835b281e0b34165834906961bec26487811982269625384fc933717fc7cf4999834a2b546658999176e22d460b85b507320e5c0b98779199e156c2c8836b0b8e20e441d8f3b1e8242c4a0487fb1ac632d437d8c6119823abc4cd81252396418c1a988c50ede4d1c65d84af01b239cc6634999834a2b5466585b5072e1de4667855b0b22171c41c883b1e763e847a092410ff6305c63089991982358c19d9119197526661228fa91fc246cc8e58cb5118a1ac44cc8cba916b16d445a9240934316c44a2499b802600340db49938e721ccc2f3498f8a8e460a4c6c5b5248126162d581232229260614d82a3182e2edc4bfc6a3237d25e66658cbb0ce2163c2d985c91076204c8928449015e2edc4bc829b182d25e6051818912f20e34122817306b2216c56a92592192473a4bcc5b30b9220e47d086b101de125a045c245050e3de40458264881f1434207497586b6167c7c7484786be3dbc45841eb8e0a506a010c0210422012c42381ea92db18a437a85e692d3084c1f0496580ce3f724afc6630c62179a4adc13d0fa600724a4d3b306763eb24a2c58d0b8d24be1df80bb0909182e01e885307a6182c3b343b38cca0264229400980120eca490c00925f506de00481b69227002490649118012362a486c0092519240e004915a9203002458f48ff801248ba47dc0091e9d23e6004935084b7002412d48f380123f4242ac00910a9239e004918a91c700247c548d98012491241bc009106d2356004904c91a700248b648cf8012486a462c0091bf1230e0049144917b002480746bd80121af245cc009225d22b6004913a9143002479b489b80123ee244bc009209d222e00490449083002480d45e78012179a00cc009003120d61cf94268f2b00e485047498b2e424a366c0f91d1119f6357907309ed18b6316867d173a19ec5d3467d8d0e19f463e462d98fe2ea433f8c988bcb18b41148d128bc7021c01981888bbf062427b84f9007a182c23683ce8bb304440be454d801209a413380951fa90eae1c1906a874f3de402142b194122cc214fc29f05562f62045c0090c12451203ec007210d00b6004831f1fa100262a6855b001200b404588a100fa06b2016c08b056200b415788b8856300b46d5807d0b9621143fc82b1055e0d844f442b1a2820abc471408b80123ef203fc6cd1f5901f62a6802d001220d200ac547222d00468bf82c48013002403e81a50a9a16442c58173011601fc008801501ca416c7b385bd0ab6172c41c8f3b0ef224ba03ec009034a2524045854d00fe004400a80e5139e416c03e82b111c60a7446242b18b9220e479d83a70756222c3ca837b06f204cc4898e73124216f48ac407d919e1d2446a40178ce24492004c08b04a20e4403f83a7070606a40ba91cf0b8225fc3bc85df112e17940d183991082082c06d80091c4238647058a63056100262a6855b1292172c41d8f410f5a162c0458017001212842ec84770b4209a409588ad06a64bc4469807d0bc5179603f81a9070605d48e7897f0bbe23ca2f1c7fb113517662f185d908ea1a922efc08b00fe177c00b80110012179482d82450a9e0d6418982c521da3dac8bf848120ad0ea61be83a8912b0ca47fd48918ab6170a420c77912d1153e1bf8f8485630a64158408b8ef2022c2a689490a9e01f444a88b9102b51043b9d419110d153e45e8911223a26f21d4c3292105022e3bc854d005a0694045854d2756153c41c883b1e763d041d489111186240c6b1833b23ce24021d4c54d01164eac1d4854f8b92153c2da88d8875320ec7a083a9054e27a21d4d44106d6358c4e343a58e065022045c3a50a9a022c01684a0874b1de44a481a50b4a)))) (q (q (ReplayFast.packedGroup 6 0xe741cf840a8f9b19ec3e6500f829e0c8a806c70909a13f7691586549fab1c5c0a04fd191ca26ec7c7c0d91f1d3f3e392850e825b16e47a8812d28050f0e1e1912a9f77053439e937e9dd70e741cf83bb05e6113477583e30bf53ee619e87ce938b0abc4e24f8f873e0e842dd8fcf03293e2e33893f6935b0e7c1d08494904f16e40b783a30742150c4d688269eff0dd44de4f7b86c24502413c8271ea13dbe15789b69e7b1cf485147d59e7a06521eec3dd0fa93d9e33d91509eb70e741d187030b2e40f48bd48578b2e215a7abc7030b2e132a42bc39d07460e843a9870310ae1faa7a8c3a3073e04dc28844d38b7e394a268c4d10ad6134a17bc2f701b6035c57642f7987e036455d402185ee00826f2c18326ee04ba4e7c1cf0c9e08f243acb57053230a238fc5b31bdd093e46a8920840321540d1404382e63d1c2d2812523963cdc02189cf0401025e8e581251bca09741734043812e0e1c15c82ed00760974021825b0e3e13f474685d50b02006412780e1034508060bc8201274e21d2100c7110e321bec8e5820126da3d3e8e788d51eb5080638887190df6472c04b85a5070e0ae40b980b91ca2244c7468019040223be9b6832686173cdc15c81252396355c477830b1d1a3d3c05c80b300320e1c14d82a9165a091442a929e9e9f23bc15c812523963cdc6ab82a905462c62185cf4f0616472c0cc82b91e6e06941c38f5104b602cc04b828716113d4609291cb007602e41768b090e321c4446a828a9e9f3cdc8e582b91bca468c059825a91df0ae409291cb1e6e355c0d28b5711de3d4412d80b31e9d3d4605c8f4f85422f22477c1a5057204948e58f371aae33ec2ad8b5700f2028c1c385c10b96068c41f80cb11dd3cde8e582b906564c1478580971e6e096c7464d579fe21c5c6ab4f3785720cac9828f2b00311c7e15c8f2f05da0cac38f4f1fa44e114a781c245057e099c7bc803b00313bf62d2884109f9005606c801503213bee8f792ae88b719c422d93f71eee13ac75a4ef786da3eb22a8c5511fea1d244438571102e42ea778c285012a49e272bc7030e12318a0f6c02f03d920768c985511039141e3bc81ae8a07141c2818e569ddb05e463a42119b32084473c422f845e4a0a6f9c6050cca179a0ddc1bb1be5257e0dd895e932706ec4c949cb8376272a2a6c1bb0a9900b60dd802c801306ec004492183762482488c1bb1221240e0dd890291f706ec8f948f9837623ea479c1bb11f1096e0dd825a8c5f06ec31748d5837623ca42ac1bb10a920de0dd8836917b06ec46a429183760a4245cc1bb11791af60dd86bc915b06ec45c48a1837622b244dc1bb114121060dd889a8bf706ec42045e78376179a00cc1bb003107b68b285fb03d9015602a90d09d8311246fc44bb8976393a75bc5b5276d3ac62c8887f1fe93a9e0e791549d37169c3b34e9183ae2432744c23b006a08d218bc31706220d62743c633050a436a741c761214d39d615f90e690e3164438288710ff538e6003800302ad36fe6df91309217242c00e496d9c72056c6cc496986b644da248c389092124be2d4892e8bb30d6c92e45998b3217624a9c17512a50d3e1a792628097012c4b441bd837a25b236bc6d7272539c601990d689af0e3426b489586fa2252366c0390d9939ae2d39410839317ec0e448d98bfe41d21a8c35111b1294642d8a50876711bc1d94e678d26476a148c17505210c0e1c283028c5f18dc3174e5186ae47fa727c17324d90fbe2fd83ee9c970d5473a4e43869e4fc270cc36326c938162fe935c9bf316dc93f4d658bfa35926fbc379259537ce2de901312f2264a6a7c18b035a1de41ea47e582821a8c05f9227098a09b21eac59107aa2dec6f98a9316de15b606c92ed1b190f562c88df3152615a42b683d516ae16f41c18b6f01b2156c2e5911910720de47d08b47092e1cf46a743d58b2237cc54983750b1a2dd425785690ada16f45b7911901b2479c29e87bd0f763cec3c787e50fde12541ea85311ca61c9439e8133168e0bf419e92bc9be716442c98a111be606945ab4df38b2237cc1578b809be716442c98a1127e61dec5ab829b05462cb458c8df1848a4d8a6f7d41d0b8d37ae1c183589bd319c41334dc98b7626f26e3c2b526f5370e85981889b7f1eb441d898e88130cac2044db1820e4b1a6d5c36123aa1d6a2a0c5970e061504a0d4da58b22270e1b089c30ff5366e7cb940c93af275c1a293349b1716d480e4d7d8b224ad2423c371108d35be2a5872f0e9935667a090ee9a2716d42ad8b1f8b22171a0ddc861163e06ec0d64ccf887a08c421d41bb837606f41c783588f23156c2c8879099831b748e74ca58b56062258fc397163d2d16215843509f52cc673e82551bbd2c7e0dd81bd11d92b5615b8183203d298e09d8f4893bf16641b889de94130ad499a49d793ae3fd24f4ce511c963a0a4efc3651f1d275e44487f9281d272e1c28245051a05cc1ac82bf0582022c05980b900311c6e0e6823289af1b0c3ba440983de3fea16cd3ff1aea03cc6e3426390c20dfc7f082451396098c13381d913ad098e4e5837f048a48447bd82d91fc2098c17787610c0a230c4ef854f118a02f438d84090dca1b8c45e8de1076618dc0d084d71fed10261bf82d91396098c1778761048a48443028f5702f2230c4ef8fe1118a02f44f0871b097a) (ReplayFast.packedGroup 6 0x2392185c30b0359116e1b887f7281e0e4c4a3835d2366243a178c12d0a22102c178845b12fa24543dac5b31375116e0d288e5114e0d2c7e842f18ef21f542888819111e16f442b89330b5605cc1ce839f0742171c41d883f1026207c40887eb081a25ac4ae84af0abe162477589630f6a227422e845b066606b417888f6911f16ac0b9839d07460e7c2e5883b107e207c408840d12ba227c4b5888f099613344b186fb020e4fdc652847f08f211bc77780271dd1227e2d584af0e2e0494410c55f09f1206648a85b30eee3dba3eac12d0a22102c4ea877912de1ddc15789d28c17036440c88ae8817102c4e687d512de182c816480f8b6611923eac9cd0c16236c7ad89bf06c216443ea893f008626bc4a885b306e237ba205c40b0c16102c4078821119a227c3bd88e0913f1f5446388bf11ae227c7ab48bf8b220e741d091cb0146505c41d88131e82117ca2088d123662302410c59110421fec4438817034a1e444b34821904206943a985910b7a05cc1d183a1126625ac25781252396259c05185b31e6a3f243da883b0682258c7a09273268d215e2d9896690433d5c41088831ac60d0442b85b3034a259a45dc38f0e7a4b22407c40b117e16cc3fb880e905726544d582f31305203e1b083910b7a1d5495e829b101e1cf44a6480f8efe135c48d47d58b2223a2205c7550b7a102c4b98361101e15a44d987d511ba05e44a1870510564af414d8955124a0abc39e84d713b920ae1cf83a10fde1fcc7d0878d0e9a1c948e7877f0d621b0c24d80db12491f56205880f136615a44b983610fa9206e26b877e8fab0dd406c87d4901f203c46e840b12e60dd40b783610ea60e8c1d0839311761fba407c40b0b7a0e3c4b9875502f2250c0f587250eea1dfc361882a8817102c3bd89dc881716f41cf83a1034a237446585690b2e27044d980d91f1e45a424a83790266206c4aa880f0e7a102c851855f1315232e0d288dd02de1d4c1d183a102f2250c3fd887d11771e5c2dd89b2914f0e8c1d0816f0b6a3f22451c4b7028a046c73d488f8b1e0e741d183a1111e117433893f70df6132c44fcf5d0b95223e40989188a23229c44f88bb114e227c46588b31146223c2da8510919722cc2c888bb8ef222ea305c5b50c15229e451888f06ea22cc88c88a69147228c0d748199032172a451c8b30b9620e47d088a31c12032c45388af873e0e84455c5b30929228e09688af11660e741cf883f10221034451883d0f4e20ec40f8391026606641cc8945115605a42af8071275122762c7839d0742268465248998b22166c4cf45118ea61442305c16f07420e8c3a985910f0220ec58f451187460e840b78fc8825b182c2888133027604b444e88cb113e1de445d85910b620e8c1cf85c7129620e444c8825209a0ea2465c12d25bd22fe2c88361119504b6096860b0a2222fc0998d5d11e224e24a5c5911b361fea49cc5b1073e0e8470480cb0b9640fc4b348f19272164409985b1073e0e844a58e09019623c44dd494b8266252a4d1c2af0eee268a4a5c5b1073e0e8415787771c12032c47889b6927316c448ac5c7108a1fe41d183a1122a3f241a48341072524561a58343072523de2c785c710723e843da88f70b1e3d4405191cb0b8e20e47d0893901de26b247bc58f073e0e844a58387015e23dc4b389ad208a124c06589150d623eca7a8c35b11953576096860b0a2222fc0d649098df60502465c3a3074237bc1a4834b1f9122fe09d8137026616c41ce83a1034a235c46585a51aba062408388bf11a2163c3da85c7015e20ec48488c110262104123927508b922fe2d28d5d0312041c1be83a3073e172c41c883d121220943d3884127424b642278725117e0cb419090f701d20d4c0504d5d8b62028c3da88d1017e02d405d88c106fa0e8c1cf85cb054220e445f8825065a4e84392832106460afc0fa801892130e8c1cf8839107a20943d393a125b21c9445f832d22051ed61ce83a10b1e1ed2478d03f0b951446305839f074616c42888f93107a505a305c8b30c1623740d2897311e21fbc7d08825121216dc4d9490987460e7c1d085110a1e04cc3928e09239e032c358932691e30aa447882af054627744848d5d0eee278a6aec99d12aa1efc415c29b12491efe361933a8c1716e47a8882b0f7e39cc06c89b2808316ac3058ca500823ddc1e9860727ed356e47281a512f9268605187b58f6a117a4a2c89f0ef2407a096c12d07460e7c1d089451166223c2d88f9913421c9441c91cf1f422094358851102663824065849b114d25166ad8d5d201a251446e504d8e4a4e82822c39f0742036c2e2903f903212527ccc3a3073e4e847cc89a0a01b0694806503d82f2250a806d03d128b16c48068944a07b3d6c4b9500d9076207c7ab4d5d87460e7c1d089e311ca16c44a288391f422094288850f02661c9470491cf01961ac424d89ba83cb079417f4d5b904e16c4280858d0b5612f41ce83a3074225142b188391076207c26684cb020e1bec0c493f710a635746ad8796904f1de43bb8973055e27723f5c115201904b61d183a102de04b42dc81371ea2209c4158f930f7e064c1a587eb0b1a25cc3bc89e2a05b069446d501f91763d5e1ce83a31ead0f761d1839f07423e3c06c85bb06960f723e6c39d07460e842cd87cc8b5f0e741d085aea03711342f3440b8c7e)) (q (ReplayFast.packedGroup 6 0x1a26096879110763d0437591510be619c43d690b5014614a48c9892504a2251435986b50d6e274434486fd0f65251606d879110723e842d98497088e0a7469a934d1a35250e69594172446489441d8d0d1a4a24fe3d68f41216a080c37591511273028c08386fb0ce224ce7d3934d125b0eec2b293fa924b24742d9829301b61e445f7883924461acc77b8fa10ce2125c2238914923b34ac4178bdc923728c414e8a78922b2f745ea879110761eb485a919301464d345f2490f86061dec6a0891b121e324c4488914921f505c41d87ad121e2fc48908914921f098c197890e92371dec6a0829d189d24560d28a7a91ef09d407a4303860606b2470c2a3274523762c88a790ab63df481a48d7a76e446c53c43c18ff62912181c1a9060634fc0bc8af70706323c1e0877b1a7a0e6446b887d1e7623741568b7691bb23742dd8d2891bb40744748cc491af1c141b390cb1c321d6468c8bed0ce246fa1e0c30318961dec14e8d3c860721840d4877b11c223dc1e089150b6a164448e8925276e172441d8f410606246c2da85910b9220ec7a093b711ae3d6415687fb1665235e1568b1286070c0c15688dc860716d42c885c910763d0441c8f3b276e0ca446b82450606032c4a481950ce219ec19d91c30eb61c1463c49258b222de42ad8cc700f2171c41d883d1e821e9c3fd816925b23244099810706523d1c15c83a9012e4bc248ac5b50b220dfc48e8399122a4edc2e4883910763cec7a088e912372ecc3fd826318b923a60f788e8922b16d42c8855b198e171c0f781391076032c7a093d30ff604cc9ea8c9087832be41e082ad15190f062c882a7282e2a8c41d8f410ff60f0456348f795f6350447b890f855a2dea47bc5b506fe505c41c8f3b203a3324478c1ef065a23a609c80cb242d23863bd81a910c2238447488f11a2620e479d898d189a0ab459348f18b6a164448e83991a2620e441d8f3b1e8226343fd8c4d180a4edc5c881cb182623947a348e995f20a7455b48e5a4864b0c37d818326861d5a470cafb116a313a46ec591123a2d0246dc0d706f6156c88948d797e22e8c2c889171a2523463fd8c04919b0ea4a008894919722e478148c7a6d24072460cf47065220dc0ec9242917f1a7c46a48b3848a4cec21488af8d62032c71647b581fe1ed244cc55b1bdd20ae6b18f9721751f5607f85f7069e1ed603481568b5f047415b440d9ace467a1f9c18b03510f061978262874718d41f943a1889a113c1cfc99309350e7625a85e6825b04b47de87d5073a0f04096859307460e843bc87b50ea605b47e485b3244a26aa1cec7790f6a0f04096859307460e843a9816d1f9216bc25e839d073e172c41d883f1e822044375840d0df60f042d985b1105626ba2d7c12d0782164c2d747b58782156c1e087b5025a0f042c985c710761eb41d183a102da3f241a188b1139220fc408839d073e45d420689a713220eec1cc8d50904f1cf41d447d58ab60f021f9cfaf07e61f360338e088c170e2439a877488b712d491d43c187821f52209d1cf095e1704704845b0a690f7639e84d687830f04382903c878304b493b812d0b3e360481e412d825a209c4578827025a22fc41385bd116605cc2d284af0b1204b429e841311ba0f0439e8583136604cc2dd83dd12e60dd44de836106b6278c205894287bb209c20988dd025a14f425783c10e7a26cc2dd85bd116605cc2d285890b06053c0b7877907ba1dec4f1884113ba1d4c22787cd133d0f06413841311ba05bc096855d131616f445981730b4a12bc2c4853d12aa0de409a83c10ef20e0c4f1875307ba041c0928943056a1c141b382cf0fb21f841d88f49047e1c941ac85830a620f947e043dd904e1de44f1841311ba04b42ae83dd13150f064138955082604b42ae898b116616944b983c10a2249ac37d889913c6102c41388dd12e6255409a837912860d6c30543c1904e104c46e8955026a04b42ae898b0b7a22cc0b985a5095e162429e839d073e049419983c110820f94729818300ba37640798d94878316f400584511f7e428c72a83c11325104e413812d0aba262c2de88b302e6169425785890a7a0e3c0d28fbb11820f0c0a28099013a027c8e58333271a0d648e785310ac213d43a38e8508263b2244cc8991b552306096853d104e3eec45985bd034a15744c581730b4a12bc2c484d31c1205e41f2809d066621048958413083240da45fc54b139922be2aa89c087bb209c257812d0a7a0adc1ee89b2914f12dc00c43dd82de22641ee489f8b7e22b40d1489d816a02ec00c488f8bfe17f49fb43c38b4a052c45688410785215e70484d300ce027442a80e6904f156c09648218e0a36aa40cc3e509a514462d284af1041102e25785a5113e1c5c7f881252396437c27e42f187664fda096c511025a102c17887d5904e278a305cdc913650c2e65285ab260e4fda178c7d5025a144420582f10b1a0c2c3bc860b12d61ddc4e2460b8a221f54178858f025a102c18587790c16268c4b1460b8faa12bc28882f10b1604b4205830b0ef205cc4c28e6b0b7a1624227844d132606b424dc5bd095e0e3c45691cf03464dfc22dc53b0abe0822185c58d0b1e15a44d389c913760c2c1c8860b1ab50c2e4be89bb0b7a0e7c1d0845b12b21cf4959877f09ae1ac449683730616251ca0787ef1e763e8406e849b2632) (q (ReplayFast.packedGroup 6 0x489c05f85a902e6019c47c8897089e4b6c135869b0d421a4c2f383e30946121479684888c0f1cfc31d45838b0619ba1e9c703099d0f361e983cd0c02181c8fb439b9b6a0e6c42c8ee895f3052c4568897014129160598a44903312bc40c8d7695ef0dcc7b848a58af612dc45249bb9ff200cc2204201871608022a8c1150aa1066e0b981450296066c18a89ba95d316ac0b9835904d60b1434884b50c7127364d7934f1399119e23382d8958f44d47334ab7878e508a546c14b033222b453dc8971ba90fa60a092270b5216fc0b984af232a13ac2c4844f089a22b442085fb07d2134a53cc5a5095e05cc03380e7013a1622535c14b028a225c5184a45817222b2518c145115a04bc05981890afa028250ec24525a5282e7e382091f0927162df80df138a21524f1c0b913bb00cc65249d5825e00640598ca493a725f49fb49d1935e2736820812e9393004c4e2c4b70c71270605c81cd04d9238605988e0937f0afc1ac49bd848a0992102cee5040a0eaa4ddc89706b126de2d990ba9367164c272c4e5221526be0068003025d26b60b982451fbe37924d5c4670941269e34287790521268e6f680ef1c3526860b988f924b2091c1ac499f8ab634ca4cacdf51bce13246e649918e121d423c1c78310a125ce3da82868fa31e143e848ef87161bec0b98eaf0e1e1c5415c8f0b11c6092c0fe825b11dd1a1614887770d09238605c80188d0b1a1447045af896616ba49ece090f6e096a48ec11502cd23463848115216d1a163428cf3055e34f2342c1af0d0a2344148893d055e06b41c6824502e60d64159855b0b9620ec42287db0ff225ac648835b12c64af469a8cc7232a2474214496b871a09140b983591f5245fc7f092110d3e23540dc493d835a0a44342897f19b2163c67a838d048a05cc1ac85ab11a2170467184a10ab616cc79a8973107220ec41e8fa110261e34459833312d64c342c4899127ee3b2c37d893c932319c4348912508a603bc06f8e0e9317494c168498380f205a24b9c38d048a05cc7ac921112e60cdc9f291a112fb1a7c34885e692e726a42b18ec692df4a543a6496b8ac61284763496782ea0cac0e582b91e8e4b0c79592bf048e046c00c49638e1204549bd495d8b66036c3598e2c92b30e1486148e192b22382468c8d116a20ab467a485d86261bd442e495985460a9c67a48e191c22f0a342c9590d0a308a4acc29b053a33d2277c4ef1fd522161b6859f0cf622148654955848a1b84372921d04ce174c0ef49458b6a25124a8c7851059245e48b8f34929b16442e48f972161251e3d68f38928b16cc574492580f603d2470c2af17dd234615782a916f1013e0b980bf244e0d64027826a8d0b0abc626412d825a1a123c3c12d0f0d00060968000905b04b441645d1825a17423c1c12d0f051e1609687848c9b18fc3a744638cf6118a268c38b02ea1a6c122864d1ef2484405e892487a30f4407a44cb875a13421e0c43b0c6a47aa181c3ad09950a4618183c105222344679877f12360a8c5f648d185220f04679829b18951ece34d80bf21390a4646b87b306060a4447082a311a20aa448d8bdd162616cc3c888450ff226745d983610b22170426b855b0e4a07ac4158ba31e6e2f9248ec2bf10a9246e122838b02ea170426b86c3253a0d647c286f506261d02468c8d105362e42468c59105360aa461d8b270f2220ec7a08d7d26e21bec3388efb11a1238614882a311ae0a442c887b3060623841578d2b17de1e4441d88451e821fe44ce885b048a05d47a387fb19212386157829b18990a4646b87b307820a44181445d86ee3d22148c17519c616cc470838b123a2f0c1228791107220ec3ed88131e82246c67a835905660a4463683671f5a50b43388cd9017e489c9ba826a852316cc2c887530522336433d942d089244943ab845d0682028c3cb91cb097e33aa148c38b1fc209140ba92111e8e0d642e080bf244e16a48d98eaf009e392c42a826b089e113470486a1120201a4148491b923a2f0c3c8883b1e82164448d8943848a0e2c0ba864d24223ea4492c6bd1fc206e248ec5b30b2205d41b593b719ea1e4493e883b19b23d043ad86fb0b821b0c41587fb19d631b48e581251d5e02d49a382a109662d449108018922b465c8b98f5e91c3338c4708bc318461e4441e878d10763d0440988391f42036c2d9859105322d4448a891d19b238b435891cf0e4a156c3fd8c6d2396028c852874d0ce21bec77d491da366246e3fd8c6c922b308c14c8b51053a33d467188e117861e4441e878d10723e8406d85b319d64f647588c6d0396243c66c8e2d0d62473c3929228921f02fc95348dd81460eb422f48d7878233dc18188d7055e350246bccf7071e17040ba829b189e135c15182a917e22dec12291870f7e3eda3d9c3c1035d1a2641b91ce87830f0469f8303034a29dc0bc9261191d0f06181890f0d1206943bd87b311ae0f044a18f7d10761e421e0c3c104c60cbc1568a0a91af34ac2d988dc8f671dec48d85b30f22235c41d8a1d17de156c3d692231dee2074a0f90b504061ecc3388be50df6028c0838915125a3e9a48dc91d14d51ece8d6852917a91a264878303034a1a22208c3ad00f618fc20843c18b221dcc1e046898ef6246c4a1879110761eb47a090b52326080c29486eb22a2028c08386fb0ce21a2462189331865) (ReplayFast.packedGroup 6 0x194c3b486e88d3f4c741e6843c89eb09a4136803f112d12162e985d70baa0b1481243e9964a2a2c4468b74839314dc0cdd1cf0412382202ac6c511ce1b1c34f8910809f06b4027805507d2102c3bb84a1090a14f47dd8333033629140c18e5902ba38da0cdcfbb071e0fa40b985bd0b5612bc2c4840b232a32946ed811d0392215c44f8e0f0336091c076853106b2365c81d930b083213d2242c04f0eee01541f484a1071e16f4257840b232a172c41f8799090a028c0598a450306393c44f92b301960ccc07a8d451cb112161f481730b7a16ac25785890816465465281c9242a0ccc6ed8ec71c1e157c076930b1b2d07261c785bd03320274433841308a64acc864928480ab06b42ad838f009e015402385ab0b7a05cc24289c90392091440c8e09242a28c45228005194a00fc574481981c220645bc40478d22011c9fb4819871e26b20e4c5cb107a1e9c02781c91c1204cc5228f5319490726027877700aa12142508041071e16f44e6931d03324d3c65289d503924ba4032806706660ce4959873d064e44b41a9843f045a436413344858eee02fc913897f0282273489180471c1248543648a6b0666473c4f18527273d01560d6804f090a156c02a4485914616f424280b9148a0802242c173071e091490889530b56329440c8b41117e473a02ac04f0eee12142508054839329140c188e125d240da02ac5cb107a1e9c41f879916660894020838f058e16f412889a11dde3b1c7518337041a072c00e81c90f8203ac02a80a3148a060c73487631c8901562d58173194a041c40c816700aa3c5a4d0c04111462ccc1c785ab0b7a05cc2b389a1148a060c47092e907ca40dc21f8337111e192c53c8589096a244c4be917e94f302cc1d9845304924f924d0c5cb107a1e9c65289a1020e4a6c70449a182e616ac1c78ca51032473c2de8867004e162425a89a1087e223c86c86271682244a4d0cca5071e4ba44d048678cd24d4a40cc7330e7225f44888b4125091216451838f0b5616f405f92270d4605047578a8d10b21c547048249090a264c5d1404f835a013c40c853d0b7a05cc25785a50b1246543bf8bc3013a066424d84d30e72019c53c8fda903316f4027838f103205cc25785a50b1246543bf8bd51786027424d84530e7a17549429075219214444334bc397860e3c704889f148a091c1344bd59786013c40c81730b7a12bc2d28589232a02fc9138df1158e113c84e810709364c2c39e89930666273c2e5883d0f4e4b1c60d481982e616f425785a50b1246548d99251239606b4059838f10323c7c2af83b30baa4a141e7920309f9013e2ad804e8c0b1814133404f809e06b25a8c7050e060a6c60148ad886608ea027c8ad071e16f43bf8bc3009e4acc39e9215029a1aec35f86dd0d864d3c5a8923f06460d4c778826896a30ce426588e11c9e466425a81cf0bcd132e1368269043e3532027c4cb115a1dfc3578333009e473c37086dd2311013e1c781730e4a013c9d685cb107220ec41e88450fc23d043c687f90e9a1d3c154863d0ed22d441228f8506b2078c1598bd52762395c6614bd58ff60d8438192bd18b52d465e1838f0b7a08945a893590476264c97482490cde1144073938c96a30a6c5968b250aa22c6a027c7390e660e3c05f92271be2013c4e682471c12227c2938033273d22b64568b33871e16f4959873d242a259c0a6899b8f962c9a456c77f1786250c451838f0b7a08944cd91cf0d761afc37086dd115a2914470818325d23d7c19b9036915b09a4136824703b2075c2f388ad112e227c25a90fe9337132c3bf8943044a2f0c451838f0e4a1da459980b301722914470889f03064ba4033899b0b9620f4154829b0f1a2cb49148b2496671ce4399817323f6264c48982492459013e57d804e8997132c59986af0efe0e3c5a880a3016602e4522889f0b96032c0c1883f107a1e643c680f50e9a1c948e786e11c8e056c7364b5197860e3c2e5883d0f1a1d3439291cf0dc23b3c134826d06660ce41a9821f26dd2cce83d8c730e0631aa267ce2d252e1d32265c4cb0efe250c2e5883d0f1a1e9c41f87991076207c41c8fa1275a228c1c784cf014602cc05c8a4511c2227c974806500ce060c06580f500f2266c43a8b4b169e2d3491485b30e4a475c716499b978616f45a891b5122a266c89644cf9786228c1c785bd255e133c2be8b33026605340b38337020e46a40eb87c915f12cce5e189431c124c745994bc38d1a1a5c4c98bb38db2473a599ce0911460e3c2de92af099e15ec2be8185166614ec033889704d12cce95787250e7a1ccc3a683370df649a4599835313261aec33744cf82e606240838b4125b20d649428b57169e091c38184531e9a133a265c0bf244e041c3bf869b255e132c2e54ba38a7614dc896858724652e464c9853a899720ec41e881f0f4e4b1c96c8b4916ae2d3c24e8703099604f25bdc2c50bba43b25bcc8e1194920662d288a324a2472c522881911c129e62df8067033246542d2855f14f2428c06f82011082228c5bbd12b20e614425a8c6531ebd2d061a991a696670764921926e964f0ae41934b13939e179a57dc6a10d26179a53dca7b0031003e39f8737001d13660b9856709b2113c4204485a44e046c75781730909216635181411f9609aa242c067090a225c908463b8d420ef494744859d5e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7d46b3420b80a612bc02783971a3610842af845109861df44e786530476465c1db820b1ca614dc661857920ea002c27c90f31aa1082e1db84af041601a443085311f862be42bc85dd1f7e1c7427c44c388a20e5c25082d920aa1de42af84af0b7a353411d82330ca2072c12e83590de22c6c72990a30986432427d4b1b895e1b3418a84fb098614c2210c49f0841275655e90ef155510860278d1b18da013c16c8d1b08422c6c82a89cf079e1df402983971a66030c123835913aa465c371917c93ab4f3c09980a30d9a1bc427d853d0b9620ec41e87a7237a2752699c4af0b4a060c05984f709fa42b41d9845323761bc49424b1b8006073427193e10465108602783971a3612942108c6c948b16fc6998588884316f4904823b245629aa029c04f00a62c6c21092151aba37340d492271b6a00cc20f8a449b6b3734251869b255e26bc8024d5d88422c6c029804f072e346c6ae849d186716f4959873d18662f945624c33839a4caca1590da88432c6c029804f084230cc21a841f0102020c6e680a11462069491384b71f7e3722619c4211636014c0278d1b1b9a159c251869b0dce4cac9578c33010e02844d7922688a3000c0e6845088432c6c0298d5d1a36013c6da841b086637341cb842103f136d60278b1b1b9a3542210cdb5035205142108005151936d60d2922721123efc83280691e85357658d804f1b9a159c6a8c55b1ae1289651b87fb1449324e1a9824906421cdc2f34af98b7e2be2619c41f00c20edc6194b1b809e1dec250805295f3051444b8de688a3138c119864b1f851086228889e80a7013c68d8db50842014a562c32306420afc0fa8a3083f316f41cb84e30476465c0e7884916f207e44308d448c570edc31544218ace373416c80810106108c518801308423324522cbe5028d10860c3839705b210bc0408083027a28c47028013096e350466485bd16f2489c7df853a830f10840c34a3d873620ec4eac9d50f5a29124eacf410f5a42d451e49c99f8e18aa029c04f0ef6014a38dc3230642088497245219bb20b620c3c42327dd014e6da856700a6061c6ec81f5029e02041f2806e830f014c0518db50ace14f468d804f030e33ac0d281830b9620fc3cc8c5d00e2020407a88e105ee3fb414e87791635061e0298db51a36013c43085210a36061c38d80310ef2354238dc04f1a3636d44308053030e06a428d85210ef21c6a452d3f509c51c6e6a88451844a1c6a0c3c5270a42159c29e8397034a061c8568451010248047e089c888a302cc22883b308a609248be804688a304cc1d586b108a201a411d82330c7a072c9d685cb158a20fc41e88650f1a26446498d5d0daa19ec14e8c0a88a33f04424835904ba08ca029cdb51a36013c2b3886105b2108c040808308a248540d48053028f16f439e853b07522292029c527028e306c44a805313aa310c1348c5b0d4911466da8567009e0b64040843900e214f41cb8d1b08a233ac0d28af9194a041c6fec5cb240a20f257cc5bd109208d40e58e0f05ee0a7458d44519b6a159c02782d9010610bc29e8d1b1bfa06a46648145048e2be41348c5b08a223d26fec13305b202040d28fbf240232947f693ad0d5e2b144cac99501de383a6e6c0bd1b9937b61f281f500dd379e9c68c4d0a61272694289c881430e5c66481a9048e02842df8f6b271a43a26ecd215035223840c18dd5828e39d2636cc6d19d5373605b80bf199137262de85329b6b346c6cdc55b1d8d35de2ad89a28c5729ac315823a8cc7381433188f494d708ec53582329acf08ec119860320dd346644b854c9927216ca108aca958b172c41d8f411a32324c56287fb15e9357663f8bff111a2b026adc405048535462d680c320aa1cc26a6c5bd10920edc9cd4d45984614ea6a0c013000e4d3c44f4d3f86b231349c285348423084474c4d3580ca016c11d4d338b7e068c0a58087113e026416c4d2b848a39fc7bc4d29803a3e447204475941e2dcc40e8b8088cf09b423384749a4b06640d44d1b8732013a68ccab5038a3042045c245137a022c6ea81cd26720062680c37f048a3de462d94450d4933d667a8f190da23c7267ac6cf0da63c6a675c1a9072e4b42671c1771fbd33260d48397113d17c62f8826c998f072c9218f6a998b06a40cc937e99870edc82e85369867453411a4bf980b640e258dc5cb10723cec58d85b5203a2fe4608855118312c6e6198ab495172c6c6498a8b150e3fd45494b1b964a2cb47fa8b1a992716d4886898c992305840788dfc9887092400c8451188531b616c8c5d830640da62dc2690c120992627cfff15f5313699e83589887006447080a0987716442c78c3898672af42a88aaa984712d499e89129837051c44b83169827193c9ac475f9f0e1d7a5f7c2b5021e0b3a055c0ab21750ebe6508c9d075e326a5f6c12b206d187e145861f0dd12f960a7814714612f7612485e685c309241704b798ed22de255bc719156d2f56257853100d6428a5e1cafb23f52e8e2d3891096f3399c4c944958b66112424a4b3391aa06ea574c73d064529ee1798fab0c290f762de83dc94f30f2405e813c83931cf40e44a6b8c0619520cdc523033529166808a5b272e31da23ac4750b11013e02781ae946329ec05b801893c7092413449ad848a43924d0c375281d084e6cb82131d2d22fe98590369033) (ReplayFast.packedGroup 6 0x17f493d41e786a6041444b40a1809e1dec0504187a1b60eda050c00b009e061c0f38399072e0adc15680a0856f16fc0d1880504bf383c0778dda83cf002c0c3804f072e0e6404881e71b9a16f412f81a90b52489c9848e7100c216f4038855b1346172c217883d027a1e9c1e786a116f1097e22a91e507ea09440d281a3151a39c401a80370c2a34a413292c30561079e005818700e2013c0f380a3100a33ac0d2855b03920bdc14e8b2301b22a120f3c00b03ce0adc2ad85cb107a1e9c41d8f41030e024402789a3087210bc211855f035221840388397073216f43bc83e915160fbc1e78769014233d4741899524b2097a1e7c3cf0a750fbe86b895705724afa1e7c57b2606062215bc58f1a9e2a220f3c861030e013c1cb8091001616fc0d281a321ae0adc002803504ca09242298d770abe079c85643cd8b7a4aca18ec0f11c450ade402904921ad07e69158d650cad024604884a30ef6013a048c00b03f203a42df804f1fce02440d28399263a02343bd87790cba14742ad8ec70ab6172c41d87ad10723e8432e85670336104c39987390ed20adc5bc8afb078e33d41cd8b60856f09ec67a886907362d6c590895d16b1024604892e1225909ee5c08a0f0a522d9a0fcc00b011a013c0c3877b0945061e02783990021014e2df8a450b12001401d83b32576114a008ce0f01e2365a005c00b01d22184005801100b6013c1cb8d1b0332061c0298bf901064d3c07388971a3202547ff88b90e7e1c6a0e4c5cb0f3603d20c3c00b1a3607e4029c00b033216fc430801100b6013c1cb8d1b17f2020c9a780e7112e346404a82651ed6313410393850a6a061c29d40118016013c68d80530ef6072407484af0b7e06940cc80110abe0bcc66285330dda18d49a7931d00ce2bec68c401180221cf44e4912c839303a443084af072e16fc0d2819904f6157c2998cc500ce4d3c98e8d19112e415c1328f6b040e04a4a1f938509f6105c0e4427b833216fc00882218e7a104a0e4c199072e138c11d81cf03ee324c1898412802318ac008912c80a7002c0278d1b03921dec074805303f34d3c0a685bf25661cf491f832306a60194743854c80a703a4029884d10c20e5c11081870b7e0e5c11281f90466192c32881cb16f23512110c5bf044a08ec119864b0ca2072c6118b790a69014e2b3805283cf1d942d641c9809e1dec0e4800b009e346c0f380e910c20e5c2df81a5029a128498e9057044209ec3258651192609a486c92b284f74c749a783971a6a229407388970a2e0f8c04e854d1ffe16244be85ac84434c749a784a10d3e0f340338445112e19442a68fff12be4aca0f3c00b01d2013c68d81c908a2002c42681a50942079a0e4c04f0ef607220f3d34f17d907262b3800b1a36013c0298fe703ce07240d441e7834a03a2029c62b109a14dc008d177047618a4535400b809e014c0f3800b0022157c04080831462004c2d78cc88023013c3bd800b03ce014c02783971a36004490a827b0352465439e8ac48023002c0f380531a36013c2d084af10c2373425185bd0b122b1c227800f19d6332484b81cd14f24cfc1e484fd0d461a84961865f0e3a1774973400f8b4216f400784af244e425c27484d9027a01843508b90801f12bc00882b7010d002e0f38053009e0e5c68d800b242a0fbc00780810106194c43081a91bb216940c48841023a13d41238c430db21a5c7ff82650bce08841f18606801f1df490a84af072e09ec0d485a5232a021c0fa9019063a304c1918353079e003c378868d09fa060c13443ef801648540f38053095e013c1f7855f0102020c0d48dd90b4a062408e84f5188644e447a43ef801648540f380531a3609ec0d49195010e07d4574427ba42a108484b91f90351002e027877b0015082e2e589411079002e02787790015028617b8e0e802300dc01984f68017079c02984af009e0e5c68d85bd041602842af88612052021c675800b001a01842d2853b0b121ccc229866500224a12050c5bd056e12841cb820b095e021c050827b0a6a33ac0c184a484f70e5c2de820b056e021c1fa8861095e353410684190a621da426190f30d9a02640e584dd003a0fbc13d44c3895e14c41fa8861097a0e5c1068251094a06a46648af90132072c17784db003a090c13dce171dd23bd413d8e9e894b12bc2d2851111c23fb433e4419884a106411a81cb039e097436683590de213ea050c8610b7a0adc1cb820b095e028467585a50312047426a84f4814316f415b8087094a02842d281a50312047490044a587c614bc1d58663076f278c36442b780ba0184729420b8062000c0e6884904da4e2c2f841e7809e0e5c68d81e704164854619869b139e4cac5f28ac50e7e324c8e181a88417079c0278d1b00a61dec25783971b9a0b6443084a30abe0bcc1dd82b720764a1410585fb07c6192c220420b90c20b642de8d4d08ce08ec0e5841d11b214c20f3c053009e0e5c68d820b076e1df44e781e70abe194c271823b039a07dc0fa88611836148437286e119263ffc18985830bcd079e0f3849f05b1079e21081e71bb207d4191852300dd079e4e781e703ee3f1c72985370b0a1cdc5ee831283cf273c80c8323047608cc6b3831d20ea1b8c0f3825d037a509433743b7876e128416c84211bda37621dbc4a5076e0b62210c14f1bb10ede2de92b31bb2)) (q (ReplayFast.packedGroup 6 0x13c27a83a507c630e461d8c2f0b66172441d88451e821fe44ce8c0f044230c2027c04f074a13d41f1844505462e32222c58f0b66172441c88451f421fe4222852f129a14aa297c2a3172d14ae4ce8b848a43156ca0a43e385360e9627a83a519aa156c67485cb10763d04858804f177d0e9627a93bd0b66148466f85c910763d0402783e3177a0e9466b452189ea1482291c5b30b92253441d8d5917350f8e11083e28a434ef42d9855b0b8a20e47d083e3088b16fc95992150d62111227ac1af0b7e05d400583e32566088490a931d01c6417c7a389cd194913768bd8f97136d1116065820487c70f8c005931d20be03a406584dd0a361ddc9de84451e6a16cc41c883b107a3e843d688131e821e3427a8e2d0d62473c39285210526497c6144521979214a4877922927ce2e6c8e58bc08a37146c61382a7170d146e14e8293178d145e60f829d19cd13d69de8bbd19be4474877940914aa319c38191cb19ad13a65c380af18391376252877709b9138666e82a71779111626d8c1e87c7002c1f1877709ba11141f1800b0eee13749de84e10dc2236c14984db15362eac79a80db1c12473c2ad883902661c942938e270fc209cc17f4445888a30a2270c3e300161ddc26e93bd09c22f241498c2889c3111446d829309b62a6c5de8f3501b6089441c8e0b1f4209cc10244dd85460a6c5c28c3b172e2e342ad837106c21c7a222cc1f170e111460e44db85262efa222c5b312990f8e0d681af0efe16ac7048225071e05cc250844509b2119c86b889f07c6137402084db09aa333c6cd44dd8b5616fc0b984af0816157c2c4809f1bcd136e65284670b5605cc8328d77087242b404f92db221e08d21f1c5bf07c614ac2978589239e19a436444d98b5638242df817305b2131426a843d008212bc39883c289ab149c22890ac898b16fc295852f0b12114619291ce888b38240a582250b7e002c22284510816159c2ad89a3155e130e018930a894b0abc14d82a31729121647c8ca488eb078401f803b1949119e01889dc88a30ccc20c8b08888b48ac15b442383aa184401b8236884305646f74419846a424411d4091848a0242050c5bd25661cf405044178abe428a110c14d04410fa67a083e887df00d401992c313c10fa673b8946879f017489642b7911e1952010c62300410ac66e280f31ae5084621a8536840b16cc71641fb8c9e179a0adce4102b639920fcc37d1ffd051e2af9028812307ec04888ec811716f43b4853a80a717dc0fd89ca801f1d9434886388017013c00585bd00a6003c959873d0d8e0dfc122839910c204ac7ff81a915f6470a007c053009e1dec005837f048a0e644308263135a313404581a9237e16a491380bf0d26190c81d8ce321923794132844f13560eac1798841227e003c0f88d668117013c430800b048a0dfc1cc8263189a014c2de81a5253a022c0cc8147075648747c08b78828f16f43b4853b082614d4505841b0846023c81b408b86fe091482d8dcd0346052c045931280a7013c2de800b06fe091443089ad00a64acc39e8fff057e235462d8399025606a447081fb201d04ae90a814d01430a141914053809e002c43089ad0ef21dec2de837f048a0e641318c4d00a606a40509003058a4e142eb85e107561a947278f788143416c7278d0080a7013c0058861048a0dfc1cc8263189a26b43bd84a10ef2069494e80530142037c0cc812b0abe16b432184530bc2199416293331ef104ae430824506fe098c62689ad0b7a14d43b493852192153c0039057137a167481b40a1848a4a741bf82630b7a416c2fb81a30d8a051424286a504ce16740084053809e002c430837f0732098c4d6877b094216f40298a0b033244b49c290c9000e22fa029c04f0ef206949e7800b048a4a74430837f0732098c626877b094216f482d85f71a02068c7e380a300a6271c0a28de70b5a138427684850a7a195451e85ca81230b040fe88ca80df07ec2fb400b809e1dec43080a10122002c250806f095e185417985a1098a190c25089ab08d209b2037c0a1094201bc02783990122002c2de814701d206a46e6922702561cf495981870c66189c1918e710a3904ae2de8397073207e41028211086a107c0954211856216f409592c1083a14720fccfbf1ce248244d781f90a39051e02785bd0142128403783970732024400581472086084487187cb256508462de851d086648ac32b86030ab608420a3c1a50b7a0e5c1cc8ceb1b9a48540a58225028e147491582b6876f48ac32b860304210ac6219851c828f10dc808820e80df01bc07485bf02ea3f9c98e934f01420244027877b0942051c257855f0b42215c2c44147809e1dec3bc806f01d20694005855b08ea172c41d8f41053a27f45968873164904ae29b85330c762de2037c04f0ef6013c1cb83990142024400584a11b9a04ac0d492270b7a01bc2158435083e39c429b853316f21a84947406f8ab635c42af841b0ab6172c41d8f41244e041c3bc83d51516048408d8a31056201bc0a382048563172c41e87a7253504ae430804f0b7e06946a081a30266052c54682b11ce2404430a82652586156c09542b1856212bc30a803f08cd0ac6099855b1ae2146c23381d70257172c41e87a70562059a050c0a101d2013c0d28fe70732002c821931d269e02442ad90370256157c76342b78cae) (q (ReplayFast.packedGroup 6 0x31c1568b0d065e1a1c2ad8a1b0f5a507c35090b50df641fc72480ef05762154707412d8016343c2d981a5078903d6005877b003603d45728a9d0ab6172c41d8f4128821de457340f580361dec00581a9025a16d40ac941710723cec80e80f5276e0bea0acc01b0ef606a4027800b025a0a9c0ac446786fe23c45b44159a82e20ec7a087790e7a2f6c156859102b21024586412d82e616d433e8bd90b7a156c2c88d1306d620aca10883b1a2a32d47a084af0b4a0f340968589064a472a1e2ca6522362f6217dc779196d0566a2087fb173904b633e90ef18f903d654e901d1759031e34f8a1a803703d415180c705f6013c00d8159001603d41c885bf0b1e04b406580df01c207542ad85cb055e20e441d883d108a2edc5f08fa110261e343fc85b30892081449b92bd0d622e9c1a183412026102c24287970e4a2fa4051874d097e117a0eac1990b560e2c0ba83cd01421b141408285138a3d1c7ff84670672235444781d4825b12840058e090266156c2e5883d0f4e05a46c3807109b22f32095c3c50106194422040f582b2006c2c7804f04de140409580c705f61de426284dd025a382406580af0a2216cc8cf8839107620fc7d088130f3238b485280f50cc219fc03d855b0d7104b62c78133015e14442d9919f107620f440987a70f1a429415086710cfe4fdc4bb86fb0ab6361c3a687510e5a1ca40964511854e339a26ec58f10b6327c33f9417015e4a8c41d44c58ef2128400585bf178e2efca0b85b3107220ec41e8fa110261e9c3c684c51c12032c71686b120261c9426ac6d10ab113162ad8779177e16ac0ba81331b0e05a40b38bbb00e2041c65280a3098a135406483ad08790bee063815925fe006a063c00b02b206bc3bc80b1818e128435582fb0ab6172c41d87ad1e8202c4858869085f70bec2ad8a230a2219ec41942fb815a1992095c5bf0716485439e83cd029a0a140958b27064e0e6419c877f05820afc0d788d50402223c23381d583aa08da0acc01b0b7e013c3bb83dd09ae1b0c39286770546002c2df838b02ea156c2e582a9107220ec41e88450fc21eb43c687f925321d3437d84dd06e24af44ce833d278e056458c857305fa0bec451922101be04cc0f1820111f20a240e892b689bb002c5d78a17177213744388bb1173212bc2d291cb024a1cda33bc5bf09ae1c943bd85010e7e1b0c3bb86cb04de02bc1d2855b0b9620ec41e88130f4e1e342ac863d19d2449433886770dd2127c1fa86b9019603c48dc8e088d7311242d985cb10723e844558e2d039218748a3880b0d711cfe2df84d70e4a1dec3bb817500162f242ad85cb10e220ec41e8b9b0f5a1e34294874d2452286437d8bc1095e16948e592510e6f190c04c80c5007a3e92398c58504fa265a348c2a7150119be1b182b5022a4c822ebc69108a515ce8098f0d0515103636087aa803706b400d800b0ef61034153800b00361de43bd840d0b1e156ca0b883b1e821aac2ef871f15520ab4337875715061bec381832f15423b2c76a85a5024a45847d2440d954e02bc1d287791601006e0d6800b081a0a9c005840d0b6a163c2e48839107e219441d8f411f42006c3bc85b50b1e172441c8f3b203a175c5dc857301b22eba00dc77b0b1e1cf41e687790d621aac39b873117c61b5400d87430ead10363bd858f0b6a172441c8fa1081a0f343bc86b10e6e2f844a68d308e6f0364102473197c619ec5f0471f95521fec54b471d870a412a38dd0fb1ed91b662958aa88d23093414445f99082062229ac99309ad005e0518016881b20e441d8f3b0f5a407429a40a9881a2aa2044c55b011202a455385f91ecd02a6930836d0112156c2c785b51a265084a16883b174e02a45db46698652098a288ca6d101e2882027c51100161a445c5804f0cd230dca0b883b1e8251043bc8c388d9b1de49e746a58bf25102350ca1b244a2f4a34fcd8117391a4e3bc8a6689cb2f442728a5c8d231444334800b05260a745ec46878ef22f6a33ec7791a45146e5ff8d811455144628d86690cfa144405783a518aa19fca0b883b1026449462043a58b1e0e92288c67d0cd2002c28d804f172a2e5c911867b1426505c41d8f4121de40c41568b830df61c0c5818b8f065e12bc2d281250a224f5a33ec04f0a3619a4149800b0cfa0a745fb467d8ab619f40d286868d1b1e0c32246878b9620e47d0858f11b62a9c4ae8a9e8cfb156c2e5883b0f5a14a414e8a208cdf2a9c91189ec8cd31dec02746658732376a331cb0121622a9a31dd01d10b518e62de8f3c8c57508465e46119a6242c45f0460f95861fec577427184e209d613a82731c15149629284528c0f2c148588b3883b71c6409381da8bbf19ec33f8aa88baf19ec33f8bb88b87163c51285c318163d9c604453594a202c45db45258cda0d62138cea904e2388228dc779009d118e2cd84628803161c29a4217842e1002252c4a50a35066e292819a86cb0d945f745af8b664eda2d6c5550fd516763aa8290812f0d4c04b458586fa412a2c1c54311510c4618893828afb002c4d3422f886e08ba2bdc05b219d15e6122842888130e1420445738b6a252229ac57d0bbd0a0e2a38282880310043ff41b9871606e2295c591119113d62ad83750b220d846f744458b260d7c6f743e3994e42c45d5404f809e06b21d2c94d21621a1c2b9860e809f) (ReplayFast.packedGroup 6 0x16c42c785470b8a20e47d080ad1236044c4da86b1239e22f42e0838f02ea1b9c4a5845718d616948ca8299165e05b47048e51271905b69a78d191a6a466418381cf250a20da089c94b17f502b64a58c68814f1de404481a5011205d418d89ad0566006c48d84a104de163c2be85470b62171441e87a7107e1e6441d881f10261eb441c85c1071e116405682f70b1e151c2d885c5107a1e9c41d8f41107220943f0884504ea1e6c224833d14a6292c09d84cd248e1cbc3e782ff0226042c28a8347014d02b612287e102ea02b48ba8f550a524e5c0b687630676142c13191e123be46f40b48671003a01e40f684608a171f3c63144598b1e15f42a385b10b8a20f43d3883f0f3220ec3d685c1071e19a49a584590f36142c2b9c2ad1421142e41d8f41265e117615689fe88b302b47aa8529272e1d8c4c18b38867f04ec397845c867b16c4997942d14720cec7dc431b811206943bd80890b1e15f42a385b10b8a20ec7a088390fc20c6c224845906760d0c19e83411f9212a419f850b146a170c51b867b0f9e1d5c51386fb0a11142e2c7857d0a8e16c42e288390fc23e8441d838f02ea25744da879b14e61ac43e791cf14a21cec39a82b90a121c64489433f8afa11641a185470b6211242c783411f9212b4255833d06760cfc2e2883b0f5a20e43f08f550a52041c28585730f9e30642efc1d706523f122b9c58f0a8e16c42e2883b102602b406491250bea1eb47aa810d0a52112441f879910723e84422895d136a036c4f386b50d6e23dc04985d100e61e1a285c58f0a8e16c42e2883b1e821eb441c8fa10e7e25742e144598b1e15f42a385b10b8a20f43c687a710763d043d688391f4245d422c895d136a036c54088b70f361ac435a86b7092a3b043ae875b239e1a0437d86fd0e4a20d4428850914a2133432285588a13075c1948e8086370c6c516829d14d90c6e2be85b10b1e151c2e2883b0f5a14a4620829d1a6109d653790ef148102260d6877904ea1dec355858f00360a442a385b10b8a20ec7a0881309420c6c33180890bbe3c442b182a70e3e2a7c8e580a321490c6e2c785470b62171441d8f4110723cec14b932306761844153868684eb1de42b9827505ef0e6413142758ae6006c0d4877b0b1e15f42a385b10b8a20e47d084a10c1e09d45778b0112ba2af213ac58f0afa151c2d885c510763d0441c87e11f421d4c3158275285a19ec4ae833b067a1d5c3e786fb0b322ab213ac44901d216c42c782f71576351c71684951f92142c28482751c06389418d81548c572acc14e8aec8c1f163c2a385b10b8a20e479d91c9052e39cc991833b05ee50b46204573835205cc00d880f135a0acc3bd858f0afa151c2d885c510763d0441c8fa1094218ac3078805160215cc0aa8ad702760e6472c457380a622bc2b948058b1e15f42a385b10b8a20ec7a088390fc23e84405932f285a0cec15687cf150e22cc55f462b83521dec2c7857d0a8e16c42e288391e7639cc8db93230196340402980a310b62014315480f8ef615f42c785470b62171441d8f4110723e8479d880f0c1e27544ae880b1601203e8e4880f10674c8c620480fa39239cc06c90ef1801202e8778aca900b163c2a385b10b8a20ec7a08813265e50b433d833b214a0a5c56147ff8266142c70480cb09291ec615c812523964bf41958d5681530e0c47440898f62022405447eb820e048c08e8167026608023d8c9ed216227e23cdcf410f5a1cfc8778a488ecb129c35041bd871e170491591cf1fca1dc490781bd05d91d0e95582328dbb246c2e0838f02d2059c0388107122a48ac37186dd236a3f948e7473f993244c4540473799de0a7461041f785720e2419581f68e533d043d68e0083af072c785824707120ae40ba928503b2075c41b825b239e266c70441f79cde226c39d81f71ff516661c482b902e60d64123928506524afc46081b7075201a47fd4459946e50b451a416d82da12a4458859902221162366c70926d51ae61b88fb925791a862d2818911ba13f234fc7e10f9d1a4e15c832b03960b9c97c8e6e8d23287442a85788d0f50b45f14241820e0bea067c241019e024a33fc2b906564c1412d919089d32f2422b8bc0874b13a461483a5170d11965cd846518e519f633e8fff0d2e22e435e919a8cfb09141c381731ef202cc0488359050e0384781467788ae3082266c13b1305029e0d980a701a2024a22cc4cd06861162303c94b0c0d15ce99d82ad152513160fe854e86bb006c4d342fb8a8e4c920eac1cb198e261c17740c78df635ba027cce921622efa01ec37b052d006e01e801b0016013c06387770ab6172c42287f9025a4af41ae8664825b0a8c5d640c78036002c01e804f054604b2027c4c505f6031c027921503aa15ca332c2af17b115ce02780c70a230f743bf44e586e20dd4567403d818e006c005803d09c1137631f8ec8807b1ddc063801b009e0bec00584c50b7e2ef42ad817319be4ef41b584d70e4a21c43d885cb18ce335c41d88a3095e16948e581251e82190c840875b0132006437d803d09f913661b590ef1ac6319c0218cd6898b031c0d644bfa77a508464e42fb818e06ba15dcce3025105666c08c66825b2f445ed8bad0b6603d61b8852a818f03d40d2804f00361dec07a812d00161b3425084e50b663cd441d80c7223616bc34940c78f5a)))) (q (q (ReplayFast.packedGroup 6 0x2a7c19d8349069620ac6be844915421bec3c081250ec902c65f88aa3128a13d2057c01707221dfc044858f015a151c00b85b10b8e21143fc88390fc2006c48d829b016202bc35c8c18815f006c020891b0b1e151c00b85b10b8e21143fc883b1e8226749b88d7d015e19c437d82a91df62c72058c01b0b1e005c02080ad01120a6c48d85470b62171c42287f9107a1e9c41d881310723e84058892b188211241548b2d12ce302ca07834706920d2c3c08093895612b43ff816900ee03c40798073040a125404991250192198430e87850bea20b2058c0170b6201041b0882b015e259c02182a9164902be2c78547002e16c42e3883b1e8235f437d852b0692252c3a9883d0f4e204c41c8fa100822d4460084490f02129c3ff8f530d4102b600d8290814f0e3c0ba82b903ae4a1417681f70e2e2c9202ac26725121d9a027c373281d010696f801780aa02242c7801b01621a142ad85cb107620fc40988650226013c2d58777094207b400b91cf0d621b1c36280af0ac63c5c053889b122219c40568040814f172c41d881f0b1e029c153826b173502be25085cb107e219441d88130b1e12f42fd93f70ce21aa4304801d00821b5415382ad177e18fc1218f2880832f1c8ee8ce6802f07b4089808900aa02c400d86850ab6013c3bb84a10b9620f43c687a71076204c41c88250b6217042c787250746005c020920f0ee206f435482a71fe22f045d5813b213501063d882b91e1645ac46780410ac6092c9fb888f0c1210ec7778f010cfe3c3c174801d07f22d241868ea4802f172c41e878d0f4e20ec40f88130b1e02bc1538b9b002e09ae3668bc0802f2efc3a687eb0df6329400b93f6815f172c41e878d1076204c5e38ce70e9a02bc37d8f8b224907b6089808900aa02c400d86850ab6013c0b6c7770949013e2e5883b1e82013c3bf85cb107a1e343d3883b1e82204c41c87e11f421704365816d074a135c39281ed07c604ec6b78169237a156417f85ed098d07b62e084d70e4a1b0c2e5883b1e820e3c39a873b03da010c78584e904960a84858867f16ad07b62d885cb107a1e343d3883b103e204c2c784650a461b345e4874d0ab233c405782a10df618f42d287eb224a03245ab8671075a07bc88384fd0512488406f84b306a2108c00c416d8b62163c1498299136a1adc06d84e917921ac476084bd0a46473c02191cb0e4a0f8c0519247019221ec2ac4113835e02c604481a50ef21dec02a80b081db455c3648633112902b69fb8f150ce2155a053cc710d9a33ba02ac01b014e02b43bb8089071e05d425081af0b5603b4089826b239e1ac402a858f0afa151c2d885c5107a1e3441d881310723e840b682ad04f21cbc78b81ed0ac509e660689b5193d09d6002800301721212135c58f0afa16c42a385c51072209441d8813107a1e9c3c680a7015a006c3bb8089094206bc0768725037a0e8c089838f02ea0ab40f680410ac63b1c2a3801b0ac63bbc19b8ccf0e9a15640e583af0c7e00743c5924683db094425e89a923963fc416980a30ce2156400e939508c106f6673885b089204ec6b792470a26426c37d8107094e1a84677411381da15f42a387770b1e16c42e2883d0f4e17040ba83331d8e158c08986b10ed23b440de89ad0fd64c347278ca4837b163c2a385b10b8a20e47d0816d0e5e0a7460641138b1e15f42a385b10b8a20f43d3883f0f3217041c78175239e3b343928113135a1fac18a8ca51c6e396405187628227163c2be85470b62171441e878d10721f841128e9709aa309c638885b04f2298a076c57d0a8e1ddc2c785b102ea03b43d88f590ac61cdc6af8d6109523f24224851681db1ddc2e0838f02ea044c35880ed048a26b436386c51ffe0afc4be85e727ee183438984bb04d503b62d5858f0afa151c2d885c5107a1e343d3883b103e204c41c8fa102da0ab4076874d0df64fdc33885171c5a03bc85240ed82ea0a7460f8bfb089238b4366849301960344610850d1c1246540b481670292050c728807701da042c47083170366375a0b6cce7136a309a089c57d0a8e163c2d885c5107a1e348e7872511e643149fb40ad814e022400d877f035e246c365858f0afa151c2d885c5107a1e9c0b680ad022630a4653829902761b745ab411392361b2c2c7857d0a8e16c42e2883d0f1a1e9c41c88250fc2044c606813b099a35bc39782ff0ab214548de87012869044e48d858f0afa151c2d885c5107a1e343d3883f0f3220e43f08fa108ae0a640898449136a036c35891cf0e4a07b40de8ca102761b720dec1cb24a2472c0de80a3257224520f6c58f0a8e16c42e2883d0f1a20ec4098839104a2cec0f6813b1ade494428986fb0ec9044e6708b4d193e49440e5813b1ade1cbc1bb86fb22e20bf2056c58f0a8e16c42e288390fc202b46148c73067e329a056c58f0a8e16c42e2883d0f1a20e47d080ad02260a644da80db0d621ad435b8ec1239e1c944a5874d0ab224c437e87010d1905b60d7891b0afa05b4021896710ea07b60f682990ced07b622b8b4e82db06bc48d86cb0b1e15f42a385b10b8a20f43c688391f4205b44bd8ce9185231cc4da80db0d621ad435b8ec1239e1c943a685590dfe1c1c14c868c82db246c2c7857d0a8e16c42e288391f4202b408989b501b61ac476091cf117a05b44a58c6510320a64597416d8afa) (ReplayFast.packedGroup 6 0xad414182a586e224dc34f87ee8507467452a4121864a2982089c017007a006c0898547012e048462c8ac1048704c42b594208243048427285d9281e2b3c3f782b50d3d048656c8da91939044e6588ae118f2336409a85b506b63dfa053d19d1499025e09d8137159d013e62c8ac1123e31fa020c4bf15b100f601e85c1014e05cc1c48017012e013c15c8f0b02261ddc121804122d6254c869824b27ee1aa430482ed0242046c0444041858e129414d804084871ddc19f84e08227044c04b877e8227044c053803d009e010c9d6801b012e1a14a06883b1e823c2c00b8283048602bc125867f05520a8c58642838536044a121cc311871044e053803d009e010c9d6801b012e1a14a06883b1e82005c66f877f09b22ef44a18967183a0a645a540ad8e120454141404f802e029c01e8097009e1ddc00d8685048602b408982a30cc902b62a387f7015a0a6c5ff4243812e029c01e804f0eee005c66e82ad1696090c60e84e1053f05cc4d682bf0d21090e04b804f0eee005c14e8cdc83ab16449b840ada81e0dcc1578c36809f025c01e80a7002e006c342877f0152013c05480af015a0a8c5ed40ad92960a8c5ce404f8a8e1fdc0568c7f009e30e2056c5b1129614ac1b98bfe8153319c4a58cde812f00f40d280a6807b06b43bc803d014e05cc7a3877b0652005c05680a915ce2b949df940d1076207c7a09441153a19a4558809715be1a4c14c8a88812f025c0e588e481531dec00b80a7007a0ca40568d8d03aa20e479d918106f639cc09b85470b6205cc7a382b90036090c05480970ac61284734909f00fa435c9ff4243987230dc75b8b8a83ab166433486fb107220ec79d8f4123020cec1bd8c3b0eb630e201ec1ad0ef2029c00b801b053e00f40ea82a50036005c053829f03aa00f4a0688391e760bf412182af15b1090ea0688391e76005ca01932319a90756121803d852200f49df81370b2216c40ea403da81a20f43d3883b1e8220e479d85470b62056409b8297007a39cc19d80cb055630e44c1846685a70cb405442ab8eba252c316805317fd0a7e00b801b0ef6090c14f82a58b224efc9de85d918fd0a7ea0688391e760ba40ac894b2806319a121cd1d19b22b846d28c7883ab0054688415984862b02053c017003607540d481590ef21ddc0538a65055e2952053c7771e160ae40ba83890b260cf42d8898f10761eb41a0835f1e6647d4083889906e60a7c15582a5014e2c345e9832b05a5029e15c8953014d0a7e78582b902ea30dc68a895305a60a7c1958b66868320ec3d685930eee1de478582b9067e2ef41b4918f02fe335c0838ff10e2e199c95286a8867f1de43bb8cdd0572254c14e8c1c867b1de4342415983aa005c00d877902b229543bb82af14c905662c98325281a20ec3d681591b021ddc1578c7c864b31e48ce85b31a190c6e1ec83db12a10c1e15c81d70e5107560ea81ae85fb2b94a018cdc85d32b9ca018cde83ab4f3c1c4801700360a44a06883b103e3d040d4817503aa0ae478582e905fa299ca208a1b0a12177c94282470df6041c7b18a5f024e1c6412d883707510bf636582b90652207c3d68e49040a075c28485df0df6041c7b1817d1a2e028c38c85f085d30ae419482e90ef62992174ce490ef6348a0ead3cf0036005c148940d10763d043d681f71b0231fc85a9151014619c43bd8c7d0c5a3de414e851a818f0cbc06381d485a73fc438b866705d2081c7e642798b461c5c899413186f21cbc098426b929632da121c94b15cd08168858bda82b3056452a41f794ce252c51f41ed8e164daa057c38702ea091433e40938f4e1332044c25b0401010615482af1656259c6044017808205ec00b801b015e1ddc4d38d8d107221143f087f903da005c02080af01121ddc00d89a7012617041c782af072212946c688450ff220f43d3883b103e20e42a385b10b1e0aa41518b1717c207bc224820503ee2e9a102c5ab02e6503c366834906962fa43cb87eb094e32942c483250132175a0fbcf0b049619fa049cd8d108a1fe441c87e10eee05ec04981ed8d7206f61578a5081273634422883d0f4e20ec40988390eee044c15787f905363e842a385b10b1e30fc494844905522cac4b38c09281e0d1c1a4834b01261e5a089c38f02e609144d68f591ffe0afc348929d12fa3fac9fb40c986564062058c44b11f102be00b82a3015e010400b83910b1e006c2ad80b1052216c42e38839107621143f087f9022603243bf411382261ae45dc41139e82204c2d8858f0ea60d844a5882b1afa26742958bb10df62e645d78349024a11243b28780819303242c785b10b8e20ec40f85c1071e05cc0898be3172e112436182a9163207bc883828901be093433f845317521084366834906962fac3c085a51e99044e2c785b10b8e20ec7a080c9107a1e342e08361129620ac9b8852b0ce20d2408986c309ae1c943a7863d0dd2127c0de80431e16092c154867f162106f62c785b10b8e20ec7a093710ce21ba46be86fb0ea620f43d38b9f17420aa422487eb0c0e1e045a281ef2442441c253823701be1f4c77e41139706010c5c740c98b1e16c42e388390fc20dcc064852b11323ee45dc40c98b1e16c42e38373107614ac44c842117c60d0c1a0804308924eec3c040b18b1e02c42d885c7107220ec79d88131e82500c38f86d91552)) (q (ReplayFast.packedGroup 6 0xc0a107c51d041e4ba4808432ba45643c2181c293162d08e606d92cc83af05b40d781d7060608e43bf430383ae1292139c3770e5e04ec3e785130566129c29641d78b821ddc0d783030686075c139833d000109ce2a387770b820e3c0ba85cb1076207c13982b900860cac9ed80010b524b8c1498bc9178202a408393011e5d09ce2a385cb10721f8406d829317561cbc09d82ff04e64b321a1c5470b6205d4674834d000216445df940d06d620e441d882b104a3d0467094090086472c09286fb193e4d1c397813b243d0c0e0d787770522156c00d857d03ca136c3bb93db0b66171c41d8f41107a1e3440f88391f42036c1498bc917821c0c818874d0ce21c948e786b10dc2125c22385750606120a0f2ceaf0b8205d48e583431fde02d438c844d073d075e0d78351161207940eb890f000107962a385cb107a1e3441c87e1035e1ddc14c8875167600046b7813b0e5e46cc38181e4869b151c2d88ce90002164491391b30b8e041c1a68ce086a315f458441e5994207945a7434d9eba02a21a5c3c9078e0e7a055cc850156322a1a4c11118910d1e1c79215079a22ec39e814d164e0cac3e540ab8b6602aa13acbc30bcd05b614d816d04ea1ddc1578c0884eb0a6c0b68c0b0b220a8c5c1857d281a20f43d383610b6220ac6018001055e302496f92270f66041c9638bfc82db0d1c13a839102d90d1e14d83470afa16c42a292df06920d844158b1f10763d040ea82a90ce200048d980bf255e2c921a4c00105520abc05f8b2d255231521a3d2df0a5e0d841518b8d0b6614844158371171e010c5c242e58b7e05d44c28fef1cd60e82171c5910b26292a13ad2df0473000408dc27502ea1a8c0a080bf244e46cc3f2870f0e2a0e3c08d8b4105c60b944b385c112262164112922b0472225a1a1c4af24a24d1c8e54341820e489a19fca7b09450cf634d92c4864b14f43a842fd8e0a1d34436886f104a3d043fa42f18e761cd445082aa84a70ad41b187f104a61f6c85f42e986a20a22129c7530fde1fc41d88f4104a50aae09e8ffd078e406a152c0f9208d0a362a5899e80e701cc7ed428386520ae49ef8657229618a444a427b8aaa26420ddc4af0c8504c63b493f911a904b60dd8e09239e0a2c42181308243169c204832b024204b43b3426b8b4e1d9c5d187150d8e2482096c38d0e2a04b2102c5490c9907de2e0868f0d3a048449088d50ec23e6a0d3c1a70c15076609e84890792113c00c41bb83761a3c34e8b3313261c3c22d41bb8b4e1d9c8e08ba30e2a1b1c0dd412d8e1e04b446a8ffb12f207f444d41bd9cd6169c36286c70ed223542fd84b120a61dbc74d84fd06aa45ba098ce6b071a169c4bc828d05160d4c1ab81f311c617ec25890531d3613f43b5916e825b1da44bc883682431a3c34e8836822716ac85c847480ab1f6c1a6823f00a903d61a982bd1185033e3e98406818f09141338f79071a3f840ec88c50d8e1b14473857f122102a625483d2812f025c1f540a786721c7419b409792ca01ca049c245070a26fa039c6311f8e0a2a020c173135900f62e292cd10710006000804102f6009401e801700361a143bb80a9035a170407a4041835e00963bc8001807a005c00d82910a8e009403980410002337c2e58839108a1f843fc86b88003006c1488017007a013c01280730082151c2c8940d107a1e9c26688450ff226744b0878d107220943f0813b02f616c4163872f248e35bc38185130a2a156417f816919ae15d4256804d0c3601dc8e5811901461e740758001019e07a2020c17b0a8e16c465b8c9d163e20e44228f3b0ff2010414d8c0f193a02a448d812c80e706bc012c093034a006c1488547009e00f400b93cf281a20ec41e87ad0f4e1e3404b802514ce133410280c716d1009600d8291002e00f4027809702764f3ca06883d0f1a1e9c41c87e10a8e0094266872f0ab2281417f81690c7a0cbc0f18120804b005c01e804f00360a4404b877b279e503441d8f410dd61bec8a885f30ce21eb41018109020e42d401280a3027620f43c687a710721f842a385b102d2029c90583c50e5e1bf42ac911f014a01cc33982ff0c3623f44a840a78a8e4f3ca06883d0f4e04ec0b4883b1e821bac8a885f30f5a080c08490b5004a1e3441c87e1099a0294039827b11d61e1c339872f0dfa15642e8861b05fd025e9e7940d10763d043d685470b6232dc526911f216a080c8a886eb175a028c08386710df63de49058c0f05322cf2049c04f00360a4401e80170226025c2a380a7012e151ca068093107220f419787e10f4e1e3439782ff0ab205a40f1863d024301c411d4113812e151c09040418a8e010404b82e91e62267456740a78ad604c49df404f809e006c05389a702f600f400b8779022617043bb80a901eb04ec2d585470b6205cc39785cb107220f441287a70f1a144c0b38d6f094e041c37d858905e23292054c1bd1939013e00b804f0036269c01e85b1015207dc62c80f518fd07de1358159856a0a92027c0a7034a006c4d3803d002e013a049c5472842503454480931079048665b8acf0b224f4c06c8cae809f151c02781591b5209aa053c03d002e006c0538779002e00f400d8291279e503441e87a710761eb42a385b103ee467462c8c7f027642d40798168814f04842d88547014e316451f8c6706e21112053c5b1014e) (q (ReplayFast.packedGroup 6 0x207c16e869305063fa454942dd854e2aa214ac18924d2178472642478a8e16c43bc811b15ea2b5ca0684a9048d005e22a801682db269c14a816c85b716442da93c30b8e04cc41d88271e825104a108cba852b03b4086804f0ef60a5216bc61505ba0bca14ac00b003606a443085bd07060dec2da8295095e3fbc8e58125089a4864236934724223ec438c853d1326179c2e583ab0c6220e443c808a852b1de4446800b06f616d406b81951e7620e485d8d3b052a2faa14bcaed0d4a2a7a0b6c0ed021a013c3bd81a9001605b4121c29d154d05b62de83830ef205cc005801b02da12bc8e581251fde4d1c226846925c61c64388855b1326179c16b82db0b960eac31386331076242c11a8f4115220796a208a9282db156c0b681e50d4a2bb20f2c36b0b660a540e5c82b15e505b614a8b00823716442c68af4821b046c3bd810d02da3014086804f155604dc2da8015180105b60868c09009e2aac280816d18163adc2be8b8282db1de408dc10d17f6156c086804f15560dd488c8c00821b013c076877b000206a43bc810d0afa46cc913855b0b6205b408385c7107620f440f87a705f62af40548ab4821b04342da855b03ca04940e58291026e090c08d89db0df60a5c2c8801518810a5e2da85c7052e20ec19d8f410eb63154162c2a7172d090e09b855b0485072e2ad810d0396046c88b8d8a83cb156c08685b502da50842e3811b10723cec0e5829123020cec162882b03ca311a162c833052107962da8eb710562e3a0e5c173069a0f320b6c5910b1a312208dcc19170a3adc60b410d957a2aec40a8a9481db06b4027c04f01da043400b8bfe821b013c076810d1812046c3bc8c0b0b22156ca0b86a510762e0c3d68f4100160694512887322a21bac1b6817f216a24e460140ed8236043402780250ef20b1414885b10a8e06940b681cb0b22503441c883b107a20943d6881f1e821e9c3c680ed0a7e0c1c85a820322a21bac05181070ce21bec905893303c903b62e0838102ea0c6c51782e101da289a18dc4a901520cac08385df144d072e2a385b10b821de41c08175146e164c4c78839107620f4412881f0f4e1e340e582e1183203b615c8509250a1c64076868885c3168419592471ade129c08386fb060616220e5cc490692409c92386fb0a1230620b6c2910a8e16c40b685910396503429f911f107624fc5c742c5801606942ad816d0b9620ec41f87ad1e8220440e59121103a42d410191510dd62e545c780a3020e19c437d8a7b1f4e10445c441cb946a1a94509416d972e26cc51b411b821a013c0b68bfb035e0b8434285b1058a505c41e878d0f4e20ec40f8839104a072c08d84a485c3002c25242c5802e3072086c77b0219079660884cd16490436027816d17f61ddc6148591183e16cc0008f35107220ec41e8825103e1e9c3c6855b021a1a140d781cb8ab630a42c885c102ea072c6068043184220ac05483412739072e2d4872f248e04ec1958d6f2136041c25386fb18424d1c0c4410d9852002c5c3939d223e20ac51481e5184104262ee8efe8157005c63340a58dee0b12027c369039605b402782e1074a15f43bc83a110763d043d688391f42029414e8c98814b15f400085b100160ea49128203216a45443758107021a042405180a50ce217cc37d86fd12663204055893b01b619cc18d86b309310ea614e8a48874b1dec17043a1a81a263c2c88a4a85c30da40e5816d035e013e00589a7009e06941d09227020e16a405f81a50a8e0e3c170869b0eee31a463987910b2220ec41e8299103e1e9c59780a9248e31ac62b9363121e270408e83531ca2073c44b883709963caa1d0c29d18e10da60e5836913ca072c0b681a505262e6a1b4c29d05262e9a1b1c2351d124e3a1afc3a31d26473a1abcb6f10e62daa1aac3d7130237e435885751f9e473a1a1c5a1078e13f2181c58706050cfe254832b82761cbc28941d383a64f42139c36b0d4a358c539424782761cbc7a58838847320ec41e87ad0f4e44845f5811102d5075e50b86a514a1072e0eb87790ef60e6413981a50b820e3c0ba800103960ae47a381a70bbe14241a69285048e473c41b873b0e3209d48a790c124cd072e00585c1071e05d4112823903961d0c11982351c124ba41f7922b269e416444b921115f508e6112857d0a8e002c2e0838f0656473c392920f25e6083c1ea940d107220ec19f83e917022d1c5b7813b0d6608e219fc343141e1acc503432b844a15f42a385c1071e1ac4195820f07aa503441c883b06860fa45a3833f16dd0d0e2a38a01140e0cfe09d872f04710c0e2d0892d09f909ce000830307321dec39285c10ef206941c7817504e60ae41a3858525c6269c2d885470b9620e441283430b4216242538513026638249e0901684e717041c7817506861684149829d14422fdc5f0855b0f2216cc41c883b0fc220943d68f411c9209cc85a9151057a0a4405186710e720cfc15543519fde1ccc4c9844f05561c6498b80c086071de40d28175239e1dec1cc8303069b03b4335858486070c0c4d38343053a16c42a385cb107220943f085a10b820e3c0ba829304e709cc5db4303844a0e3c6a08303069a0d0e14e8342869b473c2e0838f02ea3fbc209844f089a052c00c86c903a248ac11a434385260cf65108bf7244a2fa2181d1cf0b820e3c195820f053a) (ReplayFast.packedGroup 6 0x30438b8ff11cd63f5489981f70f6a090a060c77f0ac6156c704838b035e3abc3f2893d21ae046c84f8d708107030408f801b0a020b1c054838b02ea020c19780d51d1a215409381d120fe076c96182e70e22090c46a885d239d035606082c70152020c1978175023e1cc407080df003614041c585630ab61de41af8ec7094603549088901253a04ac3a082a481ab0cbc13181a50b624f342e3883d0f4e05d439883530502473c39292f1020e0354038816502fa04ec0eb820281ab035431e823881070e6416380a90182047c0ba873103a63a3442a81a500360e2c13181a10ef20a540ed92f3041e05b4121898f010620ea121c353057a235414441d3803614042ad8563058e02a406085c10ef20a540d2839904c609cc1078ec705c2197208fc1990183382408f832f058e02a40d28263003614041c5817504f238e43e1811b0486030486981d30ef21a9c9a6858705aa473c14588430c6e3f9417542d58ed21be446a4279a5d607bc3b4828a8487006c280855b0ac60b1c054811f02660cbc0d282630b6238e43e180c10ef24f342e3883d0f4e4d7c6b841f3871605d4869889b05d5055e0f9864b0475047e1cc8e09058e02a40ba811f1e8e12442e791ce823f090c00d8501058e02a4131811f27d2055c0d293c524ae0b62121c01b0a020b1c0548263023e4fa40ab806924ae4bbc13181a507160a1c0ce835304f2128c1dd82130882147429e80831231084e9ef92f28107020c0b6ca11141e281c2d789fa81071eb4041411f8732382400d82c70152098c280855b0ac60e2c0d2811f0572241417d411f9c72408408dc35312e5020e8908e491631006e041877b00350356197816c81070d744d3857d00360b1c05481a50486035408d808301be038408f85a1095e16fc0ba83470c8611340e3827504260cbc0cc84131d1a1ce4399835110aa37cc83f4213811a197414a839b04262d8c5018b61105e2c2a13ac5bf03361fa431a937284270e6410941c7895e05d42d08643089a0d2a041c2c7015206942ad82d704e60cbc763856703320cbc2e580830c7a10b421c8651206e1e5409e8f89067e473a041c0e101be0e2c0ba816d085e020c48690771202434c09e827d0f5e08d208dc2c70152071c13a85a1095e0e2c96881750c86113c44f812702360f247d290bd0e321c44152c8d5239d071e00d80d5048615f416380a907164b440a2814b242a06942df83990ab6071c1528567060e48ac32a86010bfa0b5489e813c860f0e2c968814b063613b44d142a5858e02a41c592d1242a052c0e3855b02ea172c41e87a7054a0c1c3288329113e092c894921111a90ca60418aae860f0e2c18d8083113e44a43b48ff6854b0e2c96881750a4e473c152842d0ca21b5c46a813d057a48448d1824b113d0a961c592d102664d7c18d41c7a6260d4c81091a3218e202409e82a5074e0b9a06ac243003615f416380a901aa037c07084a3023e071a16bc2ad05420cf208fc55f0c2a046c08f41c7858e02a425180e101be16fc2ad85cb05ae0cbc0e38307065205b431e841d0a6e0cfe3928239a5ba20f2101ca81054e288a0bec83b0f5a4f340be820301e608e2194c41f0106229c2994307886610d40b642d7834a0b1c054855b068e128c2df8273052a0b5c1cc82e18716083c21b83b685af10cc21a83990a390a56142924f088509ce2ad85cb10763d043d6829505c209cc8909193163109ce508827313f509d6257838b25a205140a585bf02ea157c16b82f302362adc86987110bce18bca1c40d58036090c0d285bf0afa0b1c054838b02ea0e6406a82751fde046c227889e84eb0b1c05484a307164b440a592150b7e05d42ad8275245610dc18386511ae211dc23c84690c8647041ce4307a5e64c4c1a993de84eb0b1c054855b07164b440a58133242a0c1c13a831b871605d411e823b2362074444f824b22524844362888a860f4c4c1a982fb8e3640848d18d7081ab128c1fa82c701520e2c968814b242a006c0d281750a7a400421984350a4e157c8e786b10d8e1b1406a823b236209fc908888a81ab172c41d8f4110723e842be82c701524c4c87683530a3a40848d180d505610b865ba8b730b5e2c4206ac29505c2123c06a42e181de03c46b640d581aa0a561ab8a0681ab16cc06a84930c42189430c8eac85073f1c20c411f823e00620b6c0e101be0e2c0ba823d02da08ea13ac0710415035606a826f05161ac424983df101a42bc0f480ef01e235a2121c779003505b613e81d1120103b619b886280d701ac1af401b858e02a4342801b01da06ba08dc4af1fb103b61c588a31d5e21543db889e815305b4076810d009e151c054837b222e4602054c77b0152046c00091b30351046e149824281531dec00085470b62046c3aa8591281a20ec41e881f1e821e340e5828305720ca472480a904ea27dc4f986930e0643544f5427585720e0c2808173244e02fc2cc9285119a4ee4376827481530ae43aa8aa113da02a40b985a9020e0a547a342838b22503441c88250a02158c000854702aa0a0c1708ad102760e6472d42e18a8e16c4254853f065627c2141c5b10a8e1644a068839104a20ec7a081cb048e20f43d3881f244e041c141924715a10a0e2c885470151091e550833f1531072ea20836b0395046e28085630a8e091c194877902362c0457a940d1076))))) (q (q (q (ReplayFast.packedGroup 6 0x6b43bc89a70196172c41c883b1e7620947a08e730b62006c053824680c3006c0348155008a06a475781ad07321de416380a90f6e01840f8890d01a9018600d81a9058e02a43db806902aa269c2b180451d5e06b41cc8779071a0a2c143876906a602c406a808100c2128c06040d5803223e40db81050dde49a2058c2c701520a2c362876f00d2006c2b18045035206b41cc88611ace08ec04180d5058e02a41c6828706a616a40c482eb204611a45574069808a006c0d48eaf035a0e643bc8861058e02a403480b10196038c0f8828520a20404038822901da16d42e588391e76065419d837910b6049c1538671276a2ee2076c0ed039219c412c8127154d04069f18d9881db05b42e585b310763d040538aa915421c0c08f40e381c604042e9907d14d502c603485bd008a006c0d48eaf035a0e643bc82c701520e343db80ed0b7a0b1c054838d05160a1c362876906a604ac03880b1010201841e7412b8ed216f46b3823b010612d4298841d155d01a62de8045003606a42d481ad0732218416380a90ace01a408081f1050a3e5480985190c85040607186512349038e1c6824321a60d644c980e3075501a62de8045003606a475781ad07321de416380a9071a1edc03480ed83e204ac47c890d25e2404a034c01b03520b1c05487b70ace011475781ad07320e34143835300d201c404080b191f2006487381330415029e0e582a7160101a62b3823b08660042022c01b03523abc0d6839910c20b1c054805f0ab6011202fc2b91e8e218c1258491016101160be801b03523abc0d683990ef201a44d3812d008a4b5410e83ed014d011600d81ad07321de40be8069134e04b40aa81a91d5e0b1c054838d008a04c427f805f03fe08741f68657241e03b40804131803606b41cc877902fa01a44d3812d03523abc16380a9071a0a2c143876f06a6218c10981071d5637f2096c5b107aa171c41c883b1e763d040968137026101a600d81a91d5e06b41cc8779058e02a41c685bd02ca01a496a821d24560fb42218d8880d3070c75787b700d206720e1c08d0cba0872034c5bd071a13fc034805f008a14dc10e81ff0ed2390c109419d8b7a0e3414582870ed20d4c431821311f208741f289570a6d05f600d81ad03521de42b1816502fa16d42e588391e760636156863a82fb006c0d48563035a1de40b282ad05422a9a0b6c29715dd059600d83d50b9620e441d8f3b1e8204b42da813102ca06541bc885b160e51045a3416581b2063458782db16dd04c62da81c513322cfa096ca9103ca2a0a034c06906223efc431412b84fe07c447f4121855a2a9a08fc59110fe40c2080cdc11b0a14346d740ed843227a200dc01b0001030678b8e690a1a3c02053d24b1b11011698983530496427c481401b8182011416380a9003614043bd81af1d5e472c053885520e23a32060c2c70152040407080df003614042ad8563008a0e2c0ba8199018216a475788f9034a240c42a890d020a161c47f86c304fa03b433f8b272612047c46986950dd21804241411f893a1b9c23985cb012e4ff441d883d1e821e3408f8d9116922d8c8bd8b5c823f23bc34c40ed858e02a4080838b01c2037c0608eaf034a23fc13e804502ea243486986c310aa066447c81050972129c48181a1003614042ad856309a21b2c076820d023e1ddc26b835f0e4a483c3a08f9f0c2648ac176822b02421ba423f83fd1cd23a8c7808f0f1b663bbc10b886a824314042ad85630b62127423985cb27fa20e441d8845104a3d043fc851302422f3c95e8cad22f632a2090c13b1935047e757890d11f206dc934876111361924374849d0831040606082c70152006c2808045014f38243db8eaf0b520e2c0ba819d04b6046c05386c3051601a447c8019031204042c483b30dd2187c29c82e6814f1edc75785a90dc20a2c03488f9014e0062060c9e50089029e0c481011ec9020e32586510bcd01160008083058e02a4060804503323a340d78eaf10a9011616380a90106006c28080c101c20d7c06f811f0efe029c09085c10b4e0e2c0ba85630ab606640d78eaf12d6240c47c8201121a2404082828104fa129c25c91cf0e821c94915812b0ece0bb423c885304564ff40228ea31e2a3c3c18c8f12825714042ad8563101204aa060c2c70152020c3bf80a70242169c00d8501071605d4704811b21a603043b3869d02ca04c4096416581061dfc16380a9014e05d41c5801b0a020484704811b21a6030408f85630ab605940b681831fe635c20b6c5a70ece32941768479045a087c14587690385059604181ae823f0b1c05480830efe029c09085c1003614041c58175023e382406f80e1035e23e4757896b120606dc100890d12021c5c40487150e1e07cc08282810ac6156c7a7922b094e1c94095c12710b6172c2d892b11071049e09386cf0da23c8a093cf270da63c9208fc1990036140416380a901061dfc0538121071605d408d90d301820bac928801b0a020b1c05480830efe029c090838b023605d486980c105d63fcc2b1855b035e03560c18d7081831c54387889b11aa1eaa053c0830b821dfc0ba82c70152030406a8337014e0934140826b0d3a248206ac0e101be06bc75787e5090a243484f40c1858e02a4041801b0a0205d470480c1066e029c0a181490496006475781ae818338243bf85a70716) (ReplayFast.packedGroup 6 0x14ba064c0a9007a000400a8685019202b406a82af1a7637c41518bea81ab00543bf807f002a00f4064801b0e4a1a142e08d8d01a316c42ad80010b5205cc41c883d104a1e9c3c687eb0e9a1bec1818589094e12cc2898133016a08042b2849d125d0326054803d002a1a14056835b01a2032462440d1800203441578c551b1a20f415187a7172e1ecc9138db1185903461ad80c986e61482054c55b007a05cc0008015015216f40648adb01a2006c2888725194e002c5e485cb107620f43ed87a70f1a19bc3a68cf10df612bc7f787eb089e071c49340d1802a02a4614801500160592064c5bd002a16d40648c290a2205b4392881a81930dec00a911919d102a62ad8001007a16a40b9801519ee16c40568cf100fe170467480a91852363400d8839107a1c9441287a70f1a1fac3a686fb0606162425384b3096204c4289850f194e04cc1eb873b0402334c05d80d10efd02a600a800119ee16c42ad8ce91b1a20e47d088250152334c14e8cfd0f660592054c0db06a901fe00a81ac807b00540d740258706043436384c4802b02a4064877905ee03540d280a9002a032406a800b052216c43bd8175135a0acc13782e30b9220e441d883f107a1f8440887a70f1a00942a381771efa2924520817f14721cbc3e78559007a0cec03f417fa69611720bbc175135a32645258177014a318c9238d6f032e041c08886fb18ee32341dd892682ef4d2c1568b3881ab00243bc877b002a032400582910a8e172c41e87a710763d0441c8f3b004a16c40548245070605dc2c880d5244e02fc8e1810719c6099433881050eba44fc19d91a1230204349238abe81ab3df452489ef236e28e4169845c81931de40648009002a02a43bd8025034a0b8c06a818d036628545cf941706da20742ad85b310763eb45d0941f0f5a19c437d90b502fe470405181071f4e4d341e483c7089e0e7c18141b38b5e20bc52040c98ef200540e181b30b220024054877b01922a5c2da8d130ab620e4a108f3b17320ab41698b04838700543bd81b30b2200240548acb174e156c2da8d13284220e46308f3b05a60a8459b41b380121dec64c82a71751032675b80c8831b00246428a49223a2e9a06ac00914962ea488e8c86802b1de400a8025034a02a42e08175058e0e0c0c6857d048a26b46df85470b9620ec7a081b30b220d9c2a8875b0eba035437d86711ef202f405b8089014a0aec9a34089857e02220d9c025034a02a43bd8dbf0a8e172c41e878d0f4e20fc4088839104a06cc2d882c7015a065c06a8a5b0b420eec0db8a53269615ca0c6c77b02fa06320dbcd6f248e04c437d81071349067690a814d0732028200ac779033a15f44a580a9033a00942be85471b7e09141638383002a27e42e580ad244e02fc8e1883d15ea041c13287a7248e44fc56b91a1021900562a38dbf0b6202a41228025058e0e0c09b81b7244e02fc8e1810719c609943eb8105227e46840868015197906de00a8a6e833b05f40ce82dd282e20e479d8d8b036e0a9c5dc41b7a82e20e479d85b501520b4c15382ad163106760d4877b036e067458041b782f61dec0ce85b501521dec5fb8d310ab644642e582a106f220e45c08a511e760b4a0d9c94b150100b699d81ef005904361228f7910c2313a054c7790152013c0be80a9034a013c3bd810d0afa06364488202821b02a40d2804f0ef636fc540829d146d02a60c6810d01521dec0d9859111b60a7456541b3916a2b320c6c18d0ef606cc005894b052106ce00582911b7e151c01281b30b9620e441e8f3b0f4e06dc14e8abc836f36fc4c68a370482489a0d9ca8118aa2c041bd9227020e4e620c6c17d031906768778887102e344c3c88aec831b1dec0c6829d0589065e03d8d870c7e103c102418d98aa2c041bd855b223234c20bec77321dd05de643856d15990346450849d091101de06c83d124c900f609d85470b62171401e8839107a034403b415380ba054a03bc7e1104a1e9c17f85130a2a13340b484ad00ee06ca0b6c8c7194d05961498bc8807b16c401e408b9f8e022a098c54b065504b62d081d882570d6c85f41258b2e07b2090c55b1dbd024e0bb8092823f043460340a9858e02a2052c103014904166f2808e820316945bb40f5937604ba076c1990fa900562d8801481c70ad491a926481ab4f345218a75122e29a2064cacb158616bc566406180120182060c2b5032d02d62d084f909f612cc1e482008163095c76540a785462ee2034c70926a901865cd911d18d1017e1518b98808b018c3d0401b8b82206a004c01b035a002416382f701510026022877b0011011600d81ac80130004004801b035204948e582c7015206b44308061134e151c16380a90012006c0d688610352472c092837f0732018405a8eaf008a01a402f84a30aca3b1a034c01920a23a3409c815480bf07c4040823b02ae194412188e30e22418a022c2c70152002400d81ad10c206a48e5812506fe0e640228061134e16c4757805f025a172c41c8f3b0542063409040618b4212bc2de8643268e113438c8711132623541d54045a39602d475781251fe21c5c735840b25fa1a3c23f82ef09f606dc15e80f503ba15940418d3480130b1c0548861003606b41cc877903523abc02280090ab60182004c38d057204e47a381ef08120324125800925e1018603480610036)) (q (ReplayFast.packedGroup 6 0x99408381c50ce2081c0df836705660b2c3ee888326cd0bbe17782e724c207120cacf3b0ae206521e4c13704c503760ed80dd03fd0f1608f81d70bb20daa000c00124b50ede0009330875f00049a243a980023bb20e0c00103810e96000890687430004690439f8002387a1cec001109d0e5600087de870300047d1436d80022e4a1b5c00115710da60008c5286bb00044914357800227621aac0011a850d460008a7e869b000460a434b8002293a1a4c00118bd0d1e0008cb286870004655433f8002328a19ec00119990cee0008d04865f0004578432b800232fa194c00119d90c6e0008c448633000469c43118002341a183c00114ed0bfe0008cf285f7000469e42f780022b72177c00113e90bb60008ae285d7000456942e780022b22172c00115f90b8e0008cfa85c3000466d42df8002334216ec00119f10b6e0008ba485af000463d42d580023222169c001191d0b160008c6e857b000464a42bb8002325a15cc00117690a960008bf4852f0004552429580022f7a140c00117ad09fe0008bc484f700045f9427980022f9a139c001166909ae0008b2884cf000458a426380022a3a12cc0011685091e0008b52848700045bf42418002287a11cc00114ad08b60008a5884570004523421f800229c210bc00116e1084e0008a0c841f00045b2420b80022df2102c00116bd080e0008d2e83ff000469641fd8002349a0f9c001197107c60008ce483db00045b641e5800230d20efc001146507760008c4a83b7000462841d9800230f20ebc001184907560008d1e83a7000453e41d1800234da0e6c0011995072e0008aea8393000464141c580022bfa0e1c0011a1506f60008d08836f000468141b3800226220cbc00119fd06360008c7482ff0004615417d80022f2a0bcd33b00121efc0bb40c38d2e4d6a004c009070a09140b98fff267615e446a829f20a2073c75385fd233100262bc8095048a05e400482670076030a004c69710c200220bcd33b0af207bc1228095138e4cdc82b91530a9a07341ca85fd046d05de12293571ef105b639c92ac82cf1b3c24b41659662095c12c8dd28263367c37d88310e8e3b8a089c0010b9903560008bc50e9633ea068c76d0e7a48f2064c00105bd031e0008c6f0e1233b205ec001222102de0008f3e816b0004668829b185502b600092488157000408f8c35182a314c053c59b104102460008b430c82216a03fc00102f101be000836705360e4c61e92930fdd0186040823680bf09144a98e9104c9013e12281f903fa2bec0d48175070a09147bc8359017a02dc15f885500de006200bc0df0f6d00561c28173048a3ffc91380bf1ef204341328c5b03fa00fc46181df0a9e338c07e832d0ed243da005c32d261d002612283851ffe1af41c280911f0900060048015002e002c03f804f00021a141ee857d00c202b402f85b305462e7a02fc52b06e2017a000c0ad0b225034030800b00fe013c000883b1e8207543388d7d0df620f43d38839104a16c41b0882b0a8a140405580170b82135c392801505462e8405381ae8157000400b800b00fe013c00a80aa815b018403f80170016013c3bb855b0b9620e442282a905461f843fc8b3917521efc2be86b918c501860058015002e01fc02785c10ab61ddc6398591000231a42d985c7107a1e9c41d8f4109ae02b4342857d0e721ccc3918061114220ac3ad8a3b238231ac37d8993095e1fac1a140ad802a002c00b807f009e17042ad877718e6164463485b30b8e135c3928501015a1c8c030882b1476034463540ad802a002c0278001002e02ae6f881ae815323847bc40178012005a01ec2450d463d840634017815600f400b80010152002c4bf80ad05462e9a056c2af015302a4055c0150efd02a6005801518e2005c05481af002a002c4bf82a7173502a600a800b0155005e005804f00fd002e01e801700fe002c056835b002a000405482e50d0a39ac2ad87770b8214846c68371094a20f43d387eb037a25e449082af10b502b600a800101520b9434285b11cd6156c3bb85a30b8205d46c68839107a20943d3878d015a2f1c25282a10fd62d5465281bd12f24884490889d10b612cc87081b6815b005400082e50d0a363441e878d0f4e20fc4088839104a02a42d88e6b0ab61ddc2d185c1032e129415387eb177606f41dd8979036e24845d540a98eee1a8c0a080bf244e1f949a6870d09e613ac226844f221217ec420808307ce4ba42204017802a06bc2ad800100fe002c3bb801701520d6c2ad85210b960d1441d8131055e0a8c5f440a986b60b1c3518141017e489c05486fb020e21bc3ed898a802f02b42be800b0eee156c00b80150b9620ec41e87db103e1e9c3c680b519de2f1c08a870904f616b4866816b258e1d3430b80231f1902d600a82c700fe002c3bb80ad0afa044c06480b50ab6172c41e878d0f4e20ec40f88391f42005408a870911a209ec0b3816b21aa1d342ba85710c7a04cc03887251c12473c06586b1050a125c11b8b4c819315f400a84a4815b01fc00587770ab600041638015015a33bca0b883d0f1a02a405ac2a7178102a63bb8047028225fc37d91230d9225ba053c5a902e61fac1818589094e12cc2898133040202d405d92330ac9002e0be80c901520d6c00a800b01aa14442908371014d04c63ed896281ab002c1ad852106e6) (q (ReplayFast.packedGroup 6 0x7fa004c07f057a0e641638033022e00242aa81d080670d5493081d30e0a0b1c0c180c71bc603cc0778da11c2a3b3c02d8033010e4d8421b8ed91b3e152c39e859c818f1abc27884df09d60424083835502e6069417280c7041603ec2a5859d0b7a1cf41e6864317aa44d47ca81390d91045e0a386af00130e4415e835524c2074c0b981a50b4a0b94004818901ba045c1c0820b0b361fec43e8f3b029a39cc2ce85bd079a12bc880414787220d5415e87051c7a045408781d103a603740d285a507020b9408b81890b36082c3fd88830f1a1d4431e8147029b032c06b813903b5051e70a81419a6a414207dc355057a1c140a08ed924c2074c0c180fb01e603bc6d08e151d9e016c9b04141857a1abc27984eb1d6a12f41aa81070e0a0d9c93081d30306048c07d80f301de05ac6cc8e110f4a016c3ed808705a20fd44a740fb9bc6121c6ee40dd857a07fc3bf85a9034a0b941c1817306aa0d5c08381170312489c1058399014603ec13d80dd0b3a16f4257861521c24d1c0de84a30cbe4bd47e3889281bb16ec06c870506ce04dc99182fd0f721ef43dd87270e563d043cc878d0eb224941f3875080131dfc03f82bd06aa49840e9870503120e6471e800904f63ed471d83a104ae02ec1478e30801301fc15e835524c2074c3bf839902821ee40d282e507221c1471e86af018e082c0c492270702166c79081cd001203720a0c2bd0e0a0d9c3ed8f4105a21fec3ac8257028d045e03f82bd020e043c0e9814106aa045c3d28f4105421fec0a3c27b0b36489c0ea41418ef20aa416e411780fe0af408781d3022a07442d2810706aa1dfc1c181a503120b941cc80fb130604cc09b81350b3a073439e85bd095e022e57483cd082e022a07dc355057a043c0e98173022a07442d281070aba152c0de859d020216f4257912b0eea220432140c780f2083406392d902c614f42a58133026a167431c81cc818f01fc15e870506ce1e8c3d28f3b0fb63d0416781c10ff60acc2b480412482076a034c35305e9011e1c2832d03de011c1a98289269206a2023cd25065a464201ec1af002705d469283990026473c01e8e8f042900f613e831280270a143b48322801f0b74153827f030a004c01e84a1008e06bc19f85c112a60e2c0ba807f0b564e142b080a506661d9c3ba8ed11d9e16240078e4f0e8a1cbc0638867000a3b1c17f81a3028e4572023c2dd054e09fc009824507163c2c0d7869100d20ce417f814d01424b4201ec5c104fe254c159839512fe00f40a091c104720b142b08117049e0ca2009c5c1035e0e2c16e82a704fe06144a980ff1fc2024c1229339020603ec009817512fe16ac65284a1001e162472784530baa176c8e7804706660fa48339037084a478a0c2c2dd054e09fc0ba82e3030a17047de8239008201fc162821d01f6040c91381890b120b84051844701e9087616e82a704fe0b8c7de823900820acc03f82c5043a170410082dd054e09fc1718fbd04720104159807f058a08742e0838b03320c543ba82230296052408d422391c228c40bb421da32a4cd4194421b8892117a0c2c1af0b4a0ca43bf82e3030a01fc16283f90b06045438582ff079a1abc3708e46842b0dfc3b4828883830af40e082d080a31dec1aa4049815e06ba011c2e30efe0a8c15482a50f7e090a00fc0491cf2007c10d86e71da5007e24e8023009239e422a80511bba007c12a8eb502fa450c1364051809239e422a847308150126011849d285e3a640248ed3042a08140288e1100b61062028c6cb01de01446ee85eb08f23b52024c6df045e4ebc145817e8047127436584551b32103c9d480f31bba01fc2398479007641c475a8ed51cb6008c2fa8049205e1ff4075821d0dbe4a2c1118ed7041a0f8474c421d9b32008c769821d1f1a081430986191a6a3f6c75f440f9cf2366424e8455043203cc1028ddd047a42a4205c4791d6a054476a44099bba373c0af8d6a83f719240fd43fd9d663af41fd8d9687f30b14171832914120cfa1f7c07b1b2a36641fb8d9287db063438281c28243159c0908ed8860b0c1418d411182220b521f5c2c504720ca499682e2849f39ac386824e87d31b2c16f84a31f0613721f3c5eb0c8a19d43c143e5895e12dc09743d38e0a0d847bd8f7f07a61fc21f1c2c50b060ca21eec77906d10f6e930807f023d0f662f08e4d03f10f566bf8e5b02c238ba1e9c5691d150a4e14e829304f50c161b4834d1412047a07ac4630cb24cba044c7050b361fec43e88831f421e3471692a10e9901a60d685c1035e06ac0348329232a03d40eb89ad053e0afc04482470402005c03c90d7060a4e02034c07f058a160c03440f5853a0b72034c2e3035e01fc16281ad022a150c034833f0eee0b7407a88230f524b64123829f07a30a740eb40f580fe12f40d782e3008e14042b181ad0b820b14034833f0eee04541e886cd0b5a001c00180b90b2a0eb465282e106be1a8c4bf87e52212069c04180f480d3150c09d891d0f5221dc03443d18a8612a425e82e300fe06b40d7838703e216dc1e881d712fe024c17084a1025e1a442ca84491a92352c12385770f524b621e8c4bd05c606bc2d5807f058a06b413785c10d9a16b42ca83ad05c202fc91386a3091626bc832844f26510f3e1c392151a822742165c1a900fe0b9c122837f02e602fc91389b1237e) (ReplayFast.packedGroup 6 0x10fc1cd801b8036007c16f402ba66e4d0200fc01f045a0ea43bc92610385007e04481a5003e0bdc1d4807f0056002403683430ef2070c1f68367036e038c93281070f72489c7a08e1902f901b600f8089034a00ac00482f7054e05f405f9227004a041c0bf837b00da4e644d3406d8112007c01580b500120a9c0be80bf004a489c04583cd00da40146b38633030d02d61cc808880db1cf42de8089029e44b4036839915d1022e15682048113006c16f401f803e0024015c01b0ef60b7a00fc07f031a022c1f6801f053a05fa00fc197003e022400d82df034a0bdc04581c3055a08141b381b304de02d40158342816b05e4153817c8117006c3bc82de803f006c16f867b003d022600d82df26ce007e3bc81c280374b7c04583a9003e0d0c15a8371072201fc1ad92bd0fde1fc43f987e10fb61e343e7896306220cec2de9379011205b405a87250036473c26b82b70d8a128c2fd9178816b0ad43e783110b7a05b47a481331c12038406f87e91082134c29e874d0df60c2c1f64089872202d200fd2df003e02240cb80bf054605f2044c39101561ddc1d481c3018e166c15189c302fa0bdc110891b0169007e96f80ab0eee0ea40e180c70b4a007c0cb859b11be041c0c4401f8156022c06380890e7a0bc42b29163003d02261c880ab0eee02240d640c781560cec1d4877713ae070a045c391035a01fc045877701570abc004408b87220ccc1c4877f01120c3405a82a30d863e140be4089803602d2037c3b7022208aa000c04f03ae02241b5800100dd0226044804f03ae0e741a6926103be1c141b38755058e4af46d580ab0fe215bc3ed82531b8e0d041b640898112013c0eb822113ae0c6a044c04f03ae49840ef87050eaa07742a585830636022c3bf8089111221dc95a90330e9a166c338872503ca473c37086bf018e1ecc05f8e331f360aaa063c04f0179022602781d724c2077c2c1831b0e0a022c2d2854b0b820e3c1b387f90f260e4c1a280bd059e4654083818903b2489c05985b703ca096c92a808881170d341ce82b51ade1f9c3e7404f8ef6013c1a683830e0a1d5404581a506d636a40ee85bd019a0834069408ba40e077a027c08b0ef60dac063804e81a7042c004408b834a0f6c0ef404f8012013c15781d6809f036c0ec800906d616ec074807f0ef2013c1b483db03be05cc2d2808b1ce606440ee8133079a1cf4069408b80fe047c3dc8f410116042e156826a81b701fc08f831b01b607741e2858307b9036e18d80e900fe047c2de83cd034e43ac384872121163852069c4af082e14ec89a817f0c6201ec36484150dc235d2045c36b07b6077c38283671fea1fec3ac831b0b1615a42cd80c701a6022c09b873d03b9022e3fd859b03ca15a42c58ff506360d9c382875906d60f6c0ef80d3026604dc0ee84af01b6471c0eb85bd065a022a06dc6710f723cec3ed87ef1342075c1be832d06420acc1a982cd2386095c1b640d383ca0dac10681730e0a0d9c163875507a606440eb87b90f760cb43ed87a71b0e05fc1dd80e91c1a38540a882d11c0e041c9be922707b20622066c36900fe047c382836707b6077c0b9835d069a0c141bc81351b5216942ce84af0b12111c01587fb0ad2064c46381d9018e1ef4392878f126a1dd2015c135056a0de443e88831e761f843ee818f1bee0be485f82cf01a6033439681e90056042c3e8404f823e1de41b4877b001217042de876f03ba058c19681d906d61c142a5804f0ea203a406d86d11c25058e2de81dd03b217041b5877906d2047c382877b001209ac2a590d5009f26e443640138ef20e0c1f9816305de05d42e0804f03be004c0ce89ad0faa068a027c1750012488c930811f05ae004c02785f682d70024156827282c7090493082da825704ac7b4893681b7031c1b580db0395053616282a305b501560a68054813f027c1ac415983e2036c0eb414d8eee0022064c33f05460ae205bc0c9016d01560198055067a0b8c0e2807f0576056446b833d071e0b8c03f82bb056a0d6c95e87f10fb6258c18c814d0266104c392876912d2078c08b8f8505460a920a6c2e30fde1f841b88f490e4a006c08bc29b06d1037614b81a50481035e17381a50455031e06b80d903b101560c581ad00671dec004c009039a031c172813506f205bc019814d056a0e0c3bc83550ea60d9c02a83b104ee08fc98881da80ab053400481cd00661de41aa8a0903a20d9c382805503a60ad416387d910fa0b3c3fd80dd022d015601980550299031e0a68033034a074c02ac10f0012073415a8779235e0d52019c14d05ba00240e68371281e1fbc79d805500660b9202ac2dd018e0b740a68009039a0dc4a0787ef0fc2015417d813b1ee501563bf816303b616fc0b682dd029a00240e68371281e1fcc3d387f10fb60d6c15a82c702d60ccc0e9896312fe0744250805513a63b3c18587330fd61d1476840559aa635542d5876100a905ae1b8818106ca24240ea416385360b720a6c07f057903ee1c688d505d1002607d80090359045e2cd81d480c7018c83440fb80120b740568093822e053407d877f0b56058c4bf80930d22128410580791b2e4ba49844163829a031c16e414d834a045a0a3c0f11bf5045e00481ae81f703ec16e80098ef2002207dc391035a0e440d7807f067202b414f80c7854609ea019c37523ce)))) (q (q (ReplayFast.packedGroup 6 0xebc71e406b80d61f341af40a7895e16842cf87051eea3c8444181070f1a185427b810b064902561788bb281171c142db805f00061c94045813103d61d342b593a480c3000c24f405180a20d4202fc6e1239d00a62f780290295000e4f2877b000501261338243041e49f40f6400380061b8424e807f035a0064329803b017a012406186e504d209243444049817a06b400c865300060e1c24e8861017200ac059825b0092017c4df88e080bf000c43080190ca61b840fa808104760c248e74049870e098412e804903ea0182024d0591c3a079a01dc019244202bc4ac81ef220e092c02480c5211e00ec11b404980fe02bc0a6877701aa008c15189d704f216942fc40038d96015403f805f0536000c000c001023d000e02f83910d96015424e80030256031a001c05f00920e4400186cb00aa0d8403f89e50eaa1b84430859b012a05340e48245143a1b9495e8dab1ef21fbc3f886fb014602cc79d881304364a441d682e7071648840dc835902063bf41d7409580be012436580a700a9012602f83910d96015424e8347019201242cd86e522aa06fc38283610eb6220c44487dd0ff20b341a2839280bf1dec02f409384c60a8406e405f80fe0b1436580550e0a0ccc1b3849d067e0b842cd80030ca61d5437283f901aa1fec44187dd0f1a42fc6b781ad037e0a441c7823522aa157c2578d4c809301fc1a44019873e000c00c82a9016e01240074019848e0e7c00182af016e01240494005811636ba001c07f000a0e7c05b8245000606ac0d681af033e038400c8007017246540548265020a081c9138b7b09421b6c7c24019816e00141cf81ad01be03840cf82450032338c05b81af073e06b4002819f0006489c4aa84a0800b0e7c05b8245035a17040be4003873e02dc122800302de06b2001c17f000615ec03f81810f9200ac81b4003816e0e7c00192d502fe0332001c245000a000c9c4805f20220992018c0950062039a0c2c183016906068f480b682ff01fc198417d871606d40d1405f819a017c1984031806203920b7c38b231a01fc198801082db36a415c416b801205740f7807282cb3be478481111b79058e15382af04fd02b605683d10011013e027811e82bb002414982a706d900ae0c1802a82570d1c03f837106c21d4c16b8705056a0e4c6d5812b0fde1fc42b781bf07623d0411f8de926cd035e02380d682a31da478b414b87ea3b9a0a2c3f507bd006e202801a827b157400d407580ea006a098c5490035046e1ff801a82230fec00d410d87ee006a085c63f003500563348014812f3f5c04b410986fe043207cc27512c9038e1b3875e81b7154c00d40d3848a0dfc1ac40cf8a4a162203dc07b0035031e17082a3050102d61ea896d02ba057c6bc40a582be08646ad8e64812f11f4273828681170f5c00d4073854e0ab4133404f809e0da2028c77d0d96011c9308050808f3ef43bd807301163ef4044817b00fe047c122804702d501ce7de808b00e60dbc03f834906f20ddc173811f02ea17043bd8245135a4a740e48009014a1de415d8885244a0b5c0b582d5267e3e042d08589158e113c2f393390dea080442a849b0235011e02384288117022c03f82db1f7a00244178779057501ce03f807305761de47de407380fe01cc08f8fbd0ef6022614e800880e701fc03982e702ea3ef40bd826f01120944122808b0012488c7be82d70fc6004c2e089ad06920acc91287cf05aa05ac1698fef267e3e04227808d96f2126a045c77b1f79022603f8fbd05b620bc019407382f60fca01bc581096649c201ac77b035e00d400d849d0ef6170426b920f0d9601543aa807f20ea0ccc0398291002e022400183bf125e38e42c38efd006d022601a801b0ef6170426b920f0d9601543aa807f20ea0ccc03986c301123824022803500361dec36580550eaa01cc2e0807f0666135c90790750062005c0448e090b52006407c81888113005c14880e10332215401b83bb09663bf201bc563075e3b1476c85051cc500c62e080350036127401b847f011200c426b86e3078100c6044803708fe11bc24086950d1600d400d849d02ea00c447d84d68063191c360817509ae01cc2c48637003e0a2c01888550966158a044c0370d2a1a2c2df853480e717041d184d6806f00dc0448245259d00de01a801b093a473201ac08b012e00d403980e107ea023404384ed006e04f405a86e3112502d67f18282812f01cc0d0803507ea1b2c1c5817500aa01fc3aa80c7012e02d430084d724561b8c32d91c103f61bcc87080cd9b2e03cc6ed409781c205d41048fe3012e1fa43748635021211ac23d80270261031e1fa83fd012e05b43f44035806a1b9c03980e10ef601fc1fa81af1be202dc20c823d1f8e033a01ac07f07ea01cc07081a10dca1b9c370877b09ae1c9427680c7011a021c20c803503c60594064814d12d209fa063c38b1f0a50bc13640b59b2e4a0475e40738ef601cc03f833280e701cc1fa8097018e10340ba85c10d86382434184d7051648840d7824d241e210c05a85a911f611a40c440c787ea023419b80110aca0fbc05b847308e20e9c136407387164b440a2814b0b7e0fd4039808b13ca16a400b889d003202d437386e509ae47044c981890796401420340b587ea0044276825e811701fc3bd833281131dec05b406d82ea162404e81a2803f) (ReplayFast.packedGroup 6 0x1c40d293892006022402485a900ea04bc02f9071031101d62578074811301fc012407587762b5421e80671f29008603f807b00c2015c0388779034a0cb4010807501121304119823b007e43d2044c32d00f601c402f814f01e60224830905f03de4c7a044c0cd00060e843558dde80eb01c402b806100f601fc0108779034a05e40744021865a069401080bf01d2055c08440218b52069419680211baa062444e80bb00ca01be87c8d3480430cb4037803f0fa643d49c78d35004101be19684c10465018602b839900a201640c18dd500be053c44e803c80bf01c41cc80b480af01fc03881a502e6015c9c487c9200603a41bf83990b7a34fc04d80e500ce14cc1f280b480af01c41cc93a9073201640c1805680b301c407882b080af05840a3405180e20b645578183192100f603084a0804b1de40d2803d04c6004c0048043094202fc012829d0001010e00482a704cd00f601e8779055a0a640048057009d00f601e801300e6002201ec1a502f6024a01dd071030620a481b40179fba006c32e401383161dec0d64005800a1dec002807f0ef2004c0448000802700140d280b700fe1de4137877b007a00241cc813900a220bc00940058b8206bc00c800503de005c02186c309ae182c39d80fb003600ea021c1af0032001414f81630011005e00b877f000a170402c81f7018a3a6a00bc005035e005c02c85a500321b0c883922112b221041a9818903323a5444e400580b206bc05680051c1205240a18043113a017c04a812c80bf382402c82210006017c2b29163061e38440778ddc8087016411089a70a9602b402c81af00c2001470481430292010c3bb800105361694162815905c6044c3828e0f1c3646544708dc31c45001602c81af008602b43bb8221134e032c03782c505c6152c382800505c2166c3fd887d110607c47d0878d0b6e133a002c059015a08844d3806f0a9601ac0f880750006159403d8bf9000901d602c81af263a4d3c110806b015a169400c85c1070e05d403a8cc11766473c35f86bb003e3e6c1609023013a039c12d81f5064d007e15585e7113a0f1c974801e80eb02b40d7805905e202fc05e406f80b206bc05680430eee0a6c000c00106d1014612182ad00a2002202dc4ed0bc50166011805900b6003e055800e80b7016401180ac80b301fc0d2877900dd015e6f8806080471dec0d6877b00fe015c3bb83af0d5e008c28880c7079e016402d8329058a0454723405b80b6275c57b811e80b70a6c18d4059822e0b8a011c0570ef61ddc02c82e30046045a02cc77b0d0a170403f805900b60b547b8854106e61c9426b811e80b71dec342858300b201fc3bb86af075e158c14681fd01163c5202cc07f0ef60f8c34240578d9601543aa807f0ef60ccc1d786af0242000c767404b813e033a017d2e9019900660d2801880530cfc0ac813b1c1e066472c4027818602e200ecddf01e63674765805b086a10dc2158ed51dba3ae400e90fb1c760ed44018789091a404473e401d9bbe3b2c0798d9d086e3b742158eb9086a3b5400e854b083e3b0c21b8edd0c32051402b80591cbe3a743e4851f200d00764038f9d0aaa00a200dc0e10c02194400e8fc70452006c013401d8c06038400e801b0c0217f432786510ba608341198415005e1f0407580a500ea083401787c101d6012a052c5d3082a43ac137804b80963a5a03ac26f17f209c2025c1b11d7900be75980b122bd009e7598ebd0222365a010d0511f2a122a00dc0e1044e08c430186010bfa193c328820d003a00bc00d80c908061f0407580268037006c01082310c0210c4025815b1b4d012e00d84310096194403d404b8036008430182310c0200bc00e85fd0bfe08346db8dbb1af6360c20182c9099203dc3e2879f008e046200dc60304621804017801d044e17f4328820d003604f46d9401b814a01d400d8ea31e22100c3e080eb00963c4c1048e1b02e2188c0a840a580ea3bbc7798da71d3e100c12b87c101d6012c77a82091c2e05c431180db1df20fc4052407580ea3bbc6d3811b1dd101d603a801b02223c0203acdad021a36ca010c0210c06007410682310c0200bc32885fd0192100c3e080eb00e9032606a8ef280eb089c11886010c9e19441068027804e194432782310c02089c10680750206012c06490eb04de07a431180dd02c9040e74f81111d41037602587690193032477a40279b4e36b46c780dd036209bc87540218ca24414218860304621804017801d044e193c328820d004e115476d85e90012159c25e82a720561f1c40083b91b4e3a7c73280211df1009e43086510baa174c01340e18c9e4c6a013d4131fb650c401340dd81ba36b46c7885f1b71037608880c900963a8206acf05022236da064c1111e0d027e04f8588805f0074a05802f1b4d031e37083cc818b470412740c3821e011a05cc033035d02ce1538008806706a40198175016601fc11580b90d961de41a88705018609144d6808f018a1bc43068604818b0e6405c834b1d9e128c25082f3060e03b409d8e6281870a9c12040b9835202de05b8213055a00ca05bc32d016600f409c40b38ef6002414e81de815f01fc177408f8a0e023a054c0470455023e047806f873201ba047c3eb011e0c6410f832b05aa0dc44ba408f811e0d24423822a811f275c19e89df06a101be357806f011e)) (q (ReplayFast.packedGroup 6 0x3e003802323f206ba005c1af000e008c2d28009a5d2016a003c00f0016009c00a807f0152004c00482a7053a02e44d38779070602bc0278175000a006c12280d300d64a7400b8007004203fc1618741003900860ba80d30b8203b41004007800e38e49c2801d873238d433c8e3e802f338c094803f00724b92009c3f3001700540058015034a004c1d2877900fe269c06b81c505d6152c39782fd0b6e072a009c013034a00543bc807f0012005c1538043052d005e0d28009055a098a00ac07f002e00740078021002a0baa010c01d002e003c3bc80af02e6071406b82b514120cbc2d281bb088e07143828009054e0a5c14e836b05960bb433d859b01ea038c05181bf137900563bc80af002a002200ec00f034a00cc02382c700121de4026800f0ef200140d28033008e0b1c0138009003a00f4153801b02ea26b43bc83991c6e00ac8648177239d00760078779000a06940198047058e023c01385bf02ea00247f7844f038e0a9c00d82ad003a09640538242803b09147c0933f0119006e15c82a51fa64022007c1ad001e02b200bc18b035206b4009c00b072e00843bc81a5002e004c016801b014601dc2de800900fe072410182b5266a07f415384af052a09147278de08037008400b8013026a002c2de839900361da400e8d7f1cb2405420f8210803b0e6403f81a521121f2412f84a3007a16a40c48fbf20ca157c5ea401b8016005c00981350ef200b41d58399072e002401081a5054e006c6bf8e6112e21b442f28e5c803701fc3bc81a502e60c5402280d31f7e0a9416d81891412169413c401780161de4004807f002b01343bc83cd0732002403f81a502e612443628deb03f2235400a8317029e0d3c83893891f2a316c00b8025202a00f400d85a9077a0d8c2454017819a41f4042808306c608d400e81bf12b60e8200ac73d014243dc02980728027002c3bc85bd07320e5c004807f06920cf415382b9002a04cc01d824500820acc99a832b0092005c009810b1d9101262de8173082e0344080401580120a9c15c8173002a034c01dc29d069900563bc833d001201fc1a4870506ce002c0b982b3266a0cac2d281bb088e07cc06c85bb03221ee43de8f410f1e059c3ac400b87320e5c004807f00421de40d28291026e002c0aa8015053a013c1228041012e0acc01d81f30a960c04991403b826e4c4409f87a30a0605a200ac291001201fc153816d05b5002e00a8399007601240ae800b21ee01a43b48958807700ec0d2807d00ba021c0a982bf1e8a00541cc8397001201fc0b98deb009205740f790d309220c7c041836319ea4bd421a8b45051a049a024c0150ef2002403f804380c6013201dc0150ef20a4409b839900fe00840d28d7f02aa01f401681ef00c643f2016c009053a01fc02740158ef20a4409b8399001201fc0d2802d23ca054c1568073053a09cc121826b1b521c1412282591cc60054277402d80fe1de414881370b720e640048021034a35fc156807302aa09cc121802506ce00ea010c021034a01240aa8779052201e402b82630b72090c03f8273008601c407881910f72207c09282170b4a00b40c4802500c100b602b802100f21de4148807f04e6090c0d28263008616e407881910f723d04016807b00b20144001800900e64cbc05f820e80b341c402440578042069402b815500930e640244057865a008403d80710ef2012402f8059019a015c42580030b5205e435583a10039017e1968049005a00840d2818301e250ec02f4063802a05e202fce1102c237ea02bc021034a01640318188809300b4038818501e61022021c02d004201e43bc829100e2069409983a50792057c196818527c500b60108779052206940168043026e0a5c3bd80b2808700b403c804300ae0124196802d004201ec03881a528760044219800302d608ea02bc049005a015c032832d00f601c40b588ad00bd0196196807b0006017a02bc02d00f2010e3bd804280930694010802d00fe1de407882910ef6002415382db0572030414b402d87320124010807f00f601c43bc81a500ae10cc001823d047600240e78065005a0132032c3a502aa397436880f101e639846ff8ef11b9d015e03d8071034a015c32980110282033202bc07100ae04cc62e80cc80af00840d2805702aa017a02bc07f00ad018608e818301fa0b6202fc07101e631746e840578ef2002403880cd017e05e4026c29d009d0126010807f00f21de41488071034a0f241318273048636a42dc836704b200943bd8009073200ee00880cd019602fc0c8820f1b461ee2010c07f00420124026803b004201c43bc83af0d5e0c742b384330006002427180f11c5203cc3698dcb22ce38aa026c03b0ef201fc02b804d075e1abc18e403b804200ec02b81a50ef214f4065807f00f2098c1398243042e045499a8ff50e920d140ca887c809b01fc02b8779004201ec35783af0a0200942138003083610cc19a8ebb1dc23b1430c8091009a05144038f9d21ba01e41398a090485015e02480208077008401d80498abe01ea01dc07f00e2069401d80490b520694913818901764144032839900dd00ee03f87790d5e0ebc01d4049a01626bc072403b87320694079803d007637d2009c013094500860308021009201fc0d2938901d234ac0c1907100bd01263bc8079004201fc03d806100ae) (q (ReplayFast.packedGroup 4 0xccc005838f0b8205d4001865300021f0c0cc800d09ae473c00882250d7602047f980370b12114c3d992f50605003600c8005062a483c00680410025003618a8019071e05d400686530006206410387ec801b38e400c865303c21fb2000c00700061b2c00280550eaa01fc199800b0d0a382400680df00020a6c014400d800e01fc0028333035e006400785c1001a135c073400d800e06bc00c86530006008c2d2800500fe0ccc005800d002a20640c4891b22ce1fb200ac07f000e001400583330032003c0738013800a483c3b880030d9601543aa91cd006a1ab2007c6531a6900360018183005e2102005c07f000a0ccc00386cb00aa1d5401184af0b7e002c2af838f035e16940068e09082601b4269810100ce2102006c175095e16fc2d28589000606641e1809904bd002e0ba8007004612bc2df807f000a0ccc0d785a50b1201ec00581830802066c00787c9225a1ce4399800d0986004a006c3b300321134018846903f6003400f4013807a365a007c099071e382444f90bd01761142005c38f02ea001c01184af0b7e01fc0028333035e16942c4800b001e048c009915d113e113c01e4013835e003c003802302460474005838f02ea12bc2df807f000a0ccc2d2858900321f2407c8855225a4e1439c873306b2012c3368b132431) (ReplayFast.packedGroup 1 0xe1dec0d68007000a01fc199800b004606bc2d2800122c6159403d80091b3100060d78019000e008c2d2800500fe)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36483 : (runProg 6 (evenMask 217) (s36483,get4 s36483 0) p36483).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1.H1 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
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
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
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
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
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
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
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
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4441 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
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
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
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
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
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
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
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
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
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
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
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
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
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
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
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
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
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
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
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
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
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
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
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
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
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
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z6137 := (m.poolC false [6, 39] [12] 0 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [12] 0 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6495 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6501 := (m.poolC false [27, 39] [12] 0 0 (by decide))
  have Z6503 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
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
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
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
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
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
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h12 h24 h28 h40 h60 h64 h72 h76 h80 h94 h103 h112 h124 h127 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s36483 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z3639,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z982,Z5076,Z982,Z982⟩,⟨Z1828,(R Z5513 u103 103),Z1828,Z1828⟩,⟨(R u113 Z2551 113),Z7059,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z177,Z3875,Z177,Z177⟩,⟨Z1190,Z5188,Z1190,Z1190⟩,⟨Z1970,(R Z5625 u103 103),Z1970,Z1970⟩,⟨Z2751,(R Z7531 u40 40),Z2751,Z2751⟩⟩,⟨⟨(R u65 Z447 65),(R Z4340 u103 103),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1385 u28 28),Z5308,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2189,Z5759,Z2189,Z2189⟩,⟨(R u60 Z2957 60),(R Z7769 u40 40),(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨(R Z695 u16 16),Z4556,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1582 93),Z5413,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2318 109),Z6770,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3317⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3710,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1018,Z5098,Z1018,Z1018⟩,⟨Z1852,Z5535,Z1852,Z1852⟩,⟨(R u49 Z2589 49),(R Z7148 u40 40),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z244,Z4148,Z244,Z244⟩,⟨(R u24 (R u8 Z1213 8) 24),Z5215,(R u24 (R u8 Z1213 8) 24),(R u24 (R u8 Z1213 8) 24)⟩,⟨(R (R (R Z2080 u72 72) u103 103) u112 112),Z5656,(R (R (R Z2080 u72 72) u103 103) u112 112),(R (R (R Z2080 u72 72) u103 103) u112 112)⟩,⟨Z2779,(R Z7597 u40 40),Z2779,Z2779⟩⟩,⟨⟨Z502,Z4400,Z502,Z502⟩,⟨Z1409,Z5330,Z1409,Z1409⟩,⟨Z2222,(R Z5809 u112 112),Z2222,Z2222⟩,⟨(R Z2996 u124 124),(R Z7810 u40 40),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u80 Z759 80),(R Z4604 u112 112),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5436,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 Z2360 109),(R Z6836 u28 28),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3427⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3762,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u29 Z1056 29),(R Z5119 u103 103),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1868,(R Z5564 u103 103),Z1868,Z1868⟩,⟨(R u60 Z2646 60),(R Z7249 u40 40),(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨(R Z294 u72 72),Z4195,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u93 Z1293 93),Z5238,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2145,Z5689,Z2145,Z2145⟩,⟨Z2820,(R Z7699 u28 28),Z2820,Z2820⟩⟩,⟨⟨Z538,(R Z4450 u112 112),Z538,Z538⟩,⟨(R u29 Z1471 29),Z5357,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u60 Z2245 60),Z5858,(R u60 Z2245 60),(R u60 Z2245 60)⟩,(R Z3049 u124 124)⟩,⟨⟨Z894,(R Z4655 u112 112),Z894,Z894⟩,⟨Z1752,Z5457,Z1752,Z1752⟩,⟨(R u127 (R u109 Z2424 109) 127),Z6867,(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3824,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1131,Z5159,Z1131,Z1131⟩,⟨(R Z1947 u40 40),Z5594,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u49 Z2682 49),(R Z7349 u28 28),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z343,Z4239,Z343,Z343⟩,⟨Z1348,Z5279,Z1348,Z1348⟩,⟨Z2173,(R Z5725 u103 103),Z2173,Z2173⟩,⟨(R u128 Z2874 128),(R Z7720 u28 28),(R u128 Z2874 128),(R u128 Z2874 128)⟩⟩,⟨⟨(R u12 Z580 12),Z4517,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u29 Z1504 29),Z5378,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R (R Z2290 u76 76) u112 112),(R Z6603 u40 40),(R (R Z2290 u76 76) u112 112),(R (R Z2290 u76 76) u112 112)⟩,(R u128 Z3195 128)⟩,⟨⟨Z934,(R Z4702 u112 112),Z934,Z934⟩,⟨Z1791,(R Z5484 u103 103),Z1791,Z1791⟩,⟨(R u113 Z2515 113),(R Z6988 u28 28),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3647,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z986,Z5081,Z986,Z986⟩,⟨Z1838,Z5517,Z1838,Z1838⟩,⟨(R u113 Z2555 113),(R Z7087 u40 40),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z190 u72 72),Z3879,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R Z1196 u88 88),Z5199,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1974,(R Z5633 u112 112),Z1974,Z1974⟩,⟨Z2757,(R Z7540 u40 40),Z2757,Z2757⟩⟩,⟨⟨(R u12 Z460 12),(R Z4351 u112 112),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1393,Z5316,Z1393,Z1393⟩,⟨Z2203,(R Z5779 u112 112),Z2203,Z2203⟩,⟨(R u60 Z2962 60),(R Z7774 u40 40),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R Z722 u94 94),(R Z4569 u112 112),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u127 (R u93 Z1592 93) 127),Z5421,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R (R u109 Z2328 109) u125 125),Z6799,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,Z3328⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3719,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1025,Z5104,Z1025,Z1025⟩,⟨Z1856,Z5540,Z1856,Z1856⟩,⟨(R u113 Z2603 113),Z7160,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z255,(R Z4160 u103 103),Z255,Z255⟩,⟨(R u24 (R u8 Z1218 8) 24),Z5220,(R u24 (R u8 Z1218 8) 24),(R u24 (R u8 Z1218 8) 24)⟩,⟨(R u45 Z2084 45),Z5665,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2783,(R Z7608 u40 40),Z2783,Z2783⟩⟩,⟨⟨(R Z506 u76 76),Z4405,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1440,(R Z5335 u112 112),Z1440,Z1440⟩,⟨Z2229,(R (R Z5823 u103 103) u112 112),Z2229,Z2229⟩,⟨(R u60 Z3003 60),Z7825,(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨(R (R u80 (R (R Z825 u72 72) u76 76) 80) u112 112),Z4616,(R (R u80 (R (R Z825 u72 72) u76 76) 80) u112 112),(R (R u80 (R (R Z825 u72 72) u76 76) 80) u112 112)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5441,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u109 Z2364 109),Z6841,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3439⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3767,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u93 Z1077 93),Z5123,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u45 Z1873 45),Z5570,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2661,Z7285,Z2661,Z2661⟩⟩,⟨⟨(R Z299 u72 72),Z4204,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1327,(R Z5242 u112 112),Z1327,Z1327⟩,⟨Z2156,Z5696,Z2156,Z2156⟩,⟨(R Z2836 u103 103),(R (R Z7706 u28 28) u40 40),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z555,Z4464,Z555,Z555⟩,⟨(R u29 Z1475 29),Z5363,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u60 Z2250 60),(R Z6201 u40 40),(R u60 Z2250 60),(R u60 Z2250 60)⟩,(R u60 Z3066 60)⟩,⟨⟨Z908,Z4667,Z908,Z908⟩,⟨Z1756,Z5462,Z1756,Z1756⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),Z6894,(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3854,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1145 u88 88) u94 94),(R Z5165 u103 103),(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨Z1954,(R Z5600 u103 103),Z1954,Z1954⟩,⟨(R u113 Z2719 113),(R Z7370 u40 40),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4272,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R Z1355 u94 94),(R Z5286 u103 103),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2177,(R Z5730 u103 103),Z2177,Z2177⟩,⟨(R Z2889 u88 88),(R Z7733 u40 40),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),(R Z4524 u103 103),(R (R (R u12 Z590 12) u16 16) u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨(R u29 Z1508 29),Z5388,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2297 45),Z6718,(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R u128 (R u127 Z3242 127) 128)⟩,⟨⟨Z959,Z4716,Z959,Z959⟩,⟨Z1811,Z5490,Z1811,Z1811⟩,⟨Z2522,Z6994,Z2522,Z2522⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3656,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z992,Z5086,Z992,Z992⟩,⟨(R Z1844 u40 40),Z5525,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨Z2574,(R Z7121 u28 28),Z2574,Z2574⟩⟩,⟨⟨Z194,Z4124,Z194,Z194⟩,⟨Z1200,Z5204,Z1200,Z1200⟩,⟨Z1996,Z5639,Z1996,Z1996⟩,⟨Z2769,(R Z7544 u40 40),Z2769,Z2769⟩⟩,⟨⟨(R u12 Z472 12),Z4364,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1400,Z5320,Z1400,Z1400⟩,⟨Z2211,(R Z5794 u103 103),Z2211,Z2211⟩,⟨Z2982,(R Z7798 u40 40),Z2982,Z2982⟩⟩,⟨⟨(R Z746 u16 16),Z4583,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1606,Z5425,Z1606,Z1606⟩,⟨(R u45 Z2332 45),Z6811,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3737,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1035,Z5109,Z1035,Z1035⟩,⟨Z1860,Z5552,Z1860,Z1860⟩,⟨(R u113 Z2613 113),(R Z7204 u28 28),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z267,(R Z4170 u112 112),Z267,Z267⟩,⟨(R u24 Z1223 24),Z5226,(R u24 Z1223 24),(R u24 Z1223 24)⟩,⟨(R u109 Z2115 109),Z5674,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2787,(R Z7688 u28 28),Z2787,Z2787⟩⟩,⟨⟨(R Z511 u76 76),Z4425,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R Z1460 u76 76),Z5345,(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨Z2236,(R Z5833 u103 103),Z2236,Z2236⟩,(R Z3025 u63 63)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4628 u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1733,Z5447,Z1733,Z1733⟩,⟨(R u45 Z2383 45),Z6850,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3455⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3793,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1095,Z5134,Z1095,Z1095⟩,⟨(R u109 Z1917 109),(R Z5577 u112 112),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2670,Z7318,Z2670,Z2670⟩⟩,⟨⟨(R u8 Z304 8),Z4219,(R u8 Z304 8),(R u8 Z304 8)⟩,⟨(R Z1333 u28 28),Z5251,(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨Z2160,(R Z5712 u112 112),Z2160,Z2160⟩,⟨(R u24 Z2847 24),(R (R Z7710 u28 28) u40 40),(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R Z559 u76 76),Z4491,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1490 93),Z5367,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u12 Z2255 12),(R Z6495 u28 28),(R u12 Z2255 12),(R u12 Z2255 12)⟩,(R (R u60 (R Z3078 u28 28) 60) u64 64)⟩,⟨⟨Z923,Z4677,Z923,Z923⟩,⟨Z1762,(R Z5473 u103 103),Z1762,Z1762⟩,⟨(R u49 Z2505 49),(R Z6924 u40 40),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3505⟩⟩,⟨⟨⟨Z141,Z3860,Z141,Z141⟩,⟨(R u24 Z1154 24),(R Z5173 u112 112),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1962,Z5604,Z1962,Z1962⟩,⟨Z2734,(R Z7490 u28 28),Z2734,Z2734⟩⟩,⟨⟨(R u24 (R u8 Z359 8) 24),(R Z4295 u112 112),(R u24 (R u8 Z359 8) 24),(R u24 (R u8 Z359 8) 24)⟩,⟨Z1360,(R Z5293 u112 112),Z1360,Z1360⟩,⟨Z2181,Z5736,Z2181,Z2181⟩,⟨(R u113 Z2928 113),(R Z7742 u40 40),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z4534 u112 112),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1554 29),(R Z5398 u112 112),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2302 45),Z6724,(R u45 Z2302 45),(R u45 Z2302 45)⟩,(R u128 (R u127 Z3246 127) 128)⟩,⟨⟨Z968,Z5061,Z968,Z968⟩,⟨Z1815,Z5497,Z1815,Z1815⟩,⟨(R u49 Z2526 49),(R Z7011 u40 40),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3680,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u24 Z1001 24),Z5091,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1848,Z5530,Z1848,Z1848⟩,⟨(R u49 Z2578 49),(R Z7137 u40 40),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u65 Z227 65),Z4139,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u24 (R u8 Z1207 8) 24),Z5210,(R u24 (R u8 Z1207 8) 24),(R u24 (R u8 Z1207 8) 24)⟩,⟨(R Z2002 u40 40),Z5648,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2774,(R Z7581 u28 28),Z2774,Z2774⟩⟩,⟨⟨Z484,Z4388,Z484,Z484⟩,⟨Z1404,Z5325,Z1404,Z1404⟩,⟨Z2218,(R Z5802 u112 112),Z2218,Z2218⟩,⟨Z2992,(R Z7803 u40 40),Z2992,Z2992⟩⟩,⟨⟨(R u80 Z755 80),Z4596,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u128 (R u80 Z1651 80) 128),Z5431,(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,⟨(R u45 Z2336 45),(R Z6832 u28 28),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3395⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3758,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1039,Z5115,Z1039,Z1039⟩,⟨Z1864,Z5557,Z1864,Z1864⟩,⟨(R u113 Z2617 113),(R Z7241 u28 28),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z290,Z4176,Z290,Z290⟩,⟨(R u93 Z1281 93),(R Z5230 u112 112),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2128 109),(R (R Z5682 u103 103) u112 112),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R Z2809 u63 63),(R Z7692 u28 28),(R Z2809 u63 63),(R Z2809 u63 63)⟩⟩,⟨⟨(R u12 Z521 12),(R Z4439 u103 103),(R u12 Z521 12),(R u12 Z521 12)⟩,⟨(R (R Z1465 u76 76) u124 124),Z5350,(R (R Z1465 u76 76) u124 124),(R (R Z1465 u76 76) u124 124)⟩,⟨Z2240,(R Z5845 u112 112),Z2240,Z2240⟩,(R u127 Z3042 127)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4636 u103 103),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1737,Z5452,Z1737,Z1737⟩,⟨(R u45 Z2395 45),(R Z6859 u40 40),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3462⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3810,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u24 Z1111 24),(R Z5152 u112 112),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1931,Z5589,Z1931,Z1931⟩,⟨Z2677,(R (R Z7345 u28 28) u40 40),Z2677,Z2677⟩⟩,⟨⟨(R u8 Z309 8),Z4228,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1341,Z5259,Z1341,Z1341⟩,⟨Z2166,Z5719,Z2166,Z2166⟩,⟨(R u128 Z2868 128),(R Z7715 u28 28),(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨(R Z563 u76 76),Z4507,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R (R (R u93 Z1499 93) u94 94) u125 125),Z5373,(R (R (R u93 Z1499 93) u94 94) u125 125),(R (R (R u93 Z1499 93) u94 94) u125 125)⟩,⟨(R u12 Z2260 12),(R Z6538 u40 40),(R u12 Z2260 12),(R u12 Z2260 12)⟩,(R Z3180 u64 64)⟩,⟨⟨Z927,(R Z4693 u112 112),Z927,Z927⟩,⟨Z1782,Z5477,Z1782,Z1782⟩,⟨(R u113 Z2509 113),(R Z6983 u28 28),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3563⟩⟩,⟨⟨⟨(R u12 (R u8 Z158 8) 12),Z3866,(R u12 (R u8 Z158 8) 12),(R u12 (R u8 Z158 8) 12)⟩,⟨Z1166,Z5179,Z1166,Z1166⟩,⟨Z1966,Z5619,Z1966,Z1966⟩,⟨Z2745,(R Z7515 u28 28),Z2745,Z2745⟩⟩,⟨⟨(R u65 Z434 65),Z4328,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1381 u28 28),Z5299,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2185,(R Z5743 u112 112),Z2185,Z2185⟩,⟨(R Z2942 u125 125),(R Z7746 u40 40),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4540,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1565 29),Z5404,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2313 109),(R Z6753 u28 28),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u128 (R u127 Z3294 127) 128)⟩,⟨⟨Z972,Z5071,Z972,Z972⟩,⟨Z1821,Z5509,Z1821,Z1821⟩,⟨(R u49 Z2530 49),Z7029,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3641,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z983,Z5078,Z983,Z983⟩,⟨Z1832,Z5514,Z1832,Z1832⟩,⟨(R u113 Z2552 113),(R Z7060 u40 40),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z183,Z3876,Z183,Z183⟩,⟨Z1191,Z5193,Z1191,Z1191⟩,⟨Z1971,(R (R Z5627 u103 103) u112 112),Z1971,Z1971⟩,⟨Z2752,Z7532,Z2752,Z2752⟩⟩,⟨⟨(R u65 Z452 65),Z4344,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1388,Z5313,Z1388,Z1388⟩,⟨Z2197,(R (R Z5763 u103 103) u112 112),Z2197,Z2197⟩,⟨(R u60 Z2958 60),(R Z7770 u40 40),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u80 Z708 80),(R Z4559 u103 103),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u127 (R u93 Z1583 93) 127),Z5418,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u109 Z2319 109),(R Z6771 u40 40),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3318⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3715,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1019,Z5100,Z1019,Z1019⟩,⟨Z1853,Z5536,Z1853,Z1853⟩,⟨(R u49 Z2590 49),(R Z7149 u40 40),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z247,Z4151,Z247,Z247⟩,⟨(R u24 (R u8 Z1215 8) 24),Z5216,(R u24 (R u8 Z1215 8) 24),(R u24 (R u8 Z1215 8) 24)⟩,⟨(R (R (R Z2081 u72 72) u103 103) u112 112),(R Z5658 u112 112),(R (R (R Z2081 u72 72) u103 103) u112 112),(R (R (R Z2081 u72 72) u103 103) u112 112)⟩,⟨Z2780,(R Z7605 u40 40),Z2780,Z2780⟩⟩,⟨⟨Z503,(R Z4401 u112 112),Z503,Z503⟩,⟨Z1410,(R Z5332 u103 103),Z1410,Z1410⟩,⟨Z2223,Z5812,Z2223,Z2223⟩,⟨(R Z2998 u124 124),Z7818,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z776,Z4607,Z776,Z776⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5437,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 Z2361 109),(R Z6837 u28 28),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3432⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3763,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1065,Z5120,Z1065,Z1065⟩,⟨Z1869,Z5566,Z1869,Z1869⟩,⟨(R u60 Z2648 60),Z7254,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R Z295 u72 72),Z4196,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u93 Z1299 93),(R Z5239 u103 103),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2150,Z5691,Z2150,Z2150⟩,⟨(R u127 Z2822 127),(R Z7700 u28 28),(R u127 Z2822 127),(R u127 Z2822 127)⟩⟩,⟨⟨Z550,(R Z4451 u112 112),Z550,Z550⟩,⟨(R u29 Z1472 29),(R Z5358 u112 112),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u12 Z2246 12),(R Z5864 u112 112),(R u12 Z2246 12),(R u12 Z2246 12)⟩,(R u60 Z3054 60)⟩,⟨⟨Z905,(R Z4656 u112 112),Z905,Z905⟩,⟨Z1753,Z5458,Z1753,Z1753⟩,⟨(R (R Z2456 u40 40) u64 64),Z6876,(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3825,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1140,(R Z5160 u112 112),Z1140,Z1140⟩,⟨(R Z1948 u40 40),Z5596,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u113 Z2708 113),(R Z7350 u28 28),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z347 u72 72),Z4240,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1349,(R Z5280 u112 112),Z1349,Z1349⟩,⟨Z2174,(R Z5726 u103 103),Z2174,Z2174⟩,⟨(R u128 Z2877 128),(R Z7721 u28 28),(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z4519,(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R u29 Z1505 29),Z5380,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R (R Z2291 u76 76) u112 112) u124 124),Z6681,(R (R (R Z2291 u76 76) u112 112) u124 124),(R (R (R Z2291 u76 76) u112 112) u124 124)⟩,(R u128 Z3196 128)⟩,⟨⟨Z936,(R Z4703 u112 112),Z936,Z936⟩,⟨Z1799,(R Z5486 u103 103),Z1799,Z1799⟩,⟨(R u113 Z2516 113),(R Z6989 u28 28),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3649,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z988,Z5082,Z988,Z988⟩,⟨(R Z1839 u40 40),Z5519,(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R u113 Z2556 113),(R Z7099 u40 40),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z191 u76 76),Z3881,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R Z1197 u88 88),Z5201,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1975,Z5634,Z1975,Z1975⟩,⟨Z2763,(R Z7541 u40 40),Z2763,Z2763⟩⟩,⟨⟨(R u12 Z462 12),(R Z4352 u112 112),(R u12 Z462 12),(R u12 Z462 12)⟩,⟨Z1394,Z5317,Z1394,Z1394⟩,⟨Z2204,(R Z5781 u112 112),Z2204,Z2204⟩,⟨Z2965,Z7776,Z2965,Z2965⟩⟩,⟨⟨Z724,(R Z4571 u112 112),Z724,Z724⟩,⟨(R u93 Z1593 93),Z5422,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2329,(R Z6807 u28 28),Z2329,Z2329⟩,Z3331⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3724,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1029,Z5106,Z1029,Z1029⟩,⟨Z1857,(R Z5546 u112 112),Z1857,Z1857⟩,⟨(R u113 Z2604 113),Z7164,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u8 Z261 8),Z4163,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R u24 Z1219 24),Z5222,(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨(R u45 Z2095 45),(R Z5667 u112 112),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2784,Z7612,Z2784,Z2784⟩⟩,⟨⟨(R Z507 u76 76),Z4413,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1441,Z5336,Z1441,Z1441⟩,⟨Z2230,(R Z5824 u103 103),Z2230,Z2230⟩,⟨(R u60 Z3007 60),Z7835,(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨(R (R u80 (R Z826 u76 76) 80) u112 112),(R Z4623 u103 103),(R (R u80 (R Z826 u76 76) 80) u112 112),(R (R u80 (R Z826 u76 76) 80) u112 112)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5443,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u109 Z2365 109),Z6842,(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3451⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3769,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1082 93),Z5125,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u45 Z1885 45),(R Z5572 u112 112),(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨Z2664,Z7311,Z2664,Z2664⟩⟩,⟨⟨Z300,Z4207,Z300,Z300⟩,⟨(R Z1328 u28 28),Z5243,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z2157,(R Z5698 u112 112),Z2157,Z2157⟩,⟨Z2840,(R (R Z7707 u28 28) u40 40),Z2840,Z2840⟩⟩,⟨⟨Z556,Z4471,Z556,Z556⟩,⟨(R u29 Z1476 29),Z5364,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u60 (R u12 Z2252 12) 60),(R Z6203 u40 40),(R u60 (R u12 Z2252 12) 60),(R u60 (R u12 Z2252 12) 60)⟩,(R (R u60 (R Z3074 u28 28) 60) u64 64)⟩,⟨⟨Z920,Z4668,Z920,Z920⟩,⟨Z1757,(R Z5468 u112 112),Z1757,Z1757⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),Z6898,(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3857,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1146 u94 94),(R Z5166 u103 103),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1956,Z5601,Z1956,Z1956⟩,⟨(R u113 Z2720 113),(R Z7372 u40 40),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z4277,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨(R Z1356 u94 94),(R (R Z5287 u103 103) u112 112),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2178,Z5732,Z2178,Z2178⟩,⟨(R u49 Z2895 49),Z7734,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),Z4527,(R (R (R u12 Z591 12) u16 16) u28 28),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨(R u29 Z1509 29),(R Z5390 u103 103),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2298 45),(R Z6720 u28 28),(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R u128 (R u127 Z3243 127) 128)⟩,⟨⟨Z960,Z5057,Z960,Z960⟩,⟨(R Z1812 u103 103),Z5492,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2523 49),(R Z7001 u40 40),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3672,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u24 Z995 24),Z5088,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1845,Z5526,Z1845,Z1845⟩,⟨Z2575,(R Z7124 u28 28),Z2575,Z2575⟩⟩,⟨⟨Z218,Z4128,Z218,Z218⟩,⟨(R u24 (R u8 Z1204 8) 24),Z5206,(R u24 (R u8 Z1204 8) 24),(R u24 (R u8 Z1204 8) 24)⟩,⟨(R Z1998 u40 40),Z5641,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨Z2770,Z7550,Z2770,Z2770⟩⟩,⟨⟨(R u12 Z473 12),Z4376,(R u12 Z473 12),(R u12 Z473 12)⟩,⟨Z1401,Z5321,Z1401,Z1401⟩,⟨Z2212,(R Z5797 u112 112),Z2212,Z2212⟩,⟨Z2989,(R Z7799 u40 40),Z2989,Z2989⟩⟩,⟨⟨(R Z747 u16 16),Z4584,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R Z5426 u112 112),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u45 Z2333 45),(R Z6829 u28 28),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3738,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1036 u88 88),(R Z5110 u112 112),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1861,Z5553,Z1861,Z1861⟩,⟨(R u113 Z2614 113),(R Z7207 u40 40),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z281,(R Z4171 u112 112),Z281,Z281⟩,⟨Z1254,(R Z5227 u103 103),Z1254,Z1254⟩,⟨(R u109 Z2116 109),(R Z5675 u112 112),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2797,(R (R Z7689 u28 28) u40 40),Z2797,Z2797⟩⟩,⟨⟨Z512,Z4427,Z512,Z512⟩,⟨(R (R Z1462 u76 76) u124 124),Z5346,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨Z2237,(R Z5838 u112 112),Z2237,Z2237⟩,(R u127 Z3037 127)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4631 u103 103) u112 112),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1734,Z5448,Z1734,Z1734⟩,⟨(R u45 Z2384 45),(R Z6856 u40 40),(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3456⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3794,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1102,Z5136,Z1102,Z1102⟩,⟨(R Z1920 u103 103),(R Z5579 u112 112),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2673,Z7323,Z2673,Z2673⟩⟩,⟨⟨(R u8 Z305 8),Z4220,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨Z1335,(R Z5253 u112 112),Z1335,Z1335⟩,⟨Z2162,Z5715,Z2162,Z2162⟩,⟨(R u24 Z2853 24),(R Z7712 u28 28),(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨(R Z560 u76 76),(R Z4494 u112 112),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1493 93),(R Z5368 u112 112),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u12 Z2257 12),(R (R Z6501 u28 28) u40 40),(R u12 Z2257 12),(R u12 Z2257 12)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z924,Z4679,Z924,Z924⟩,⟨Z1763,Z5474,Z1763,Z1763⟩,⟨(R u113 Z2506 113),(R Z6948 u28 28),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3506⟩⟩,⟨⟨⟨(R u12 (R u8 Z146 8) 12),Z3861,(R u12 (R u8 Z146 8) 12),(R u12 (R u8 Z146 8) 12)⟩,⟨(R u24 Z1155 24),Z5174,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1963,Z5606,Z1963,Z1963⟩,⟨Z2736,(R Z7493 u40 40),Z2736,Z2736⟩⟩,⟨⟨(R u24 (R u8 Z365 8) 24),(R Z4296 u112 112),(R u24 (R u8 Z365 8) 24),(R u24 (R u8 Z365 8) 24)⟩,⟨Z1376,Z5294,Z1376,Z1376⟩,⟨Z2182,(R Z5738 u112 112),Z2182,Z2182⟩,⟨(R u113 Z2933 113),(R Z7743 u40 40),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4535 u112 112),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1555 29),Z5399,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2303 45),(R Z6737 u28 28),(R u45 Z2303 45),(R u45 Z2303 45)⟩,(R u127 Z3254 127)⟩,⟨⟨Z969,Z5066,Z969,Z969⟩,⟨(R Z1817 u103 103),(R Z5499 u112 112),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2527 49),(R Z7012 u40 40),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨Z35,Z3683,Z35,Z35⟩,⟨(R u24 Z1002 24),Z5093,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1849,Z5532,Z1849,Z1849⟩,⟨(R u49 Z2579 49),(R Z7145 u40 40),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z232 65),Z4140,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u24 (R u8 Z1209 8) 24),Z5211,(R u24 (R u8 Z1209 8) 24),(R u24 (R u8 Z1209 8) 24)⟩,⟨Z2003,Z5653,Z2003,Z2003⟩,⟨Z2776,(R Z7582 u28 28),Z2776,Z2776⟩⟩,⟨⟨Z491,(R Z4391 u103 103),Z491,Z491⟩,⟨Z1406,Z5327,Z1406,Z1406⟩,⟨Z2219,Z5803,Z2219,Z2219⟩,⟨(R Z2993 u124 124),(R Z7804 u40 40),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u80 Z756 80),Z4600,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨Z1659,Z5432,Z1659,Z1659⟩,⟨(R u45 Z2337 45),(R Z6833 u28 28),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3399⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3759,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1040 u88 88),Z5116,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1865,(R Z5560 u103 103),Z1865,Z1865⟩,⟨Z2626,(R Z7243 u28 28),Z2626,Z2626⟩⟩,⟨⟨Z291,Z4183,Z291,Z291⟩,⟨(R u93 Z1286 93),Z5231,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2133,(R Z5683 u103 103),Z2133,Z2133⟩,⟨(R u127 Z2815 127),(R Z7694 u28 28),(R u127 Z2815 127),(R u127 Z2815 127)⟩⟩,⟨⟨(R u12 Z522 12),Z4441,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u29 Z1468 29),Z5352,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2241,Z5848,Z2241,Z2241⟩,(R u127 Z3043 127)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4643 u103 103),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1749,Z5454,Z1749,Z1749⟩,⟨(R u45 Z2397 45),(R Z6860 u40 40),(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3816,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1114,Z5155,Z1114,Z1114⟩,⟨Z1943,Z5591,Z1943,Z1943⟩,⟨(R Z2678 u124 124),(R Z7346 u28 28),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u8 Z310 8),Z4231,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1342,Z5266,Z1342,Z1342⟩,⟨Z2170,(R Z5720 u112 112),Z2170,Z2170⟩,⟨Z2869,(R Z7716 u28 28),Z2869,Z2869⟩⟩,⟨⟨(R u12 Z567 12),Z4508,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u29 Z1501 29),(R Z5374 u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u60 (R u12 Z2261 12) 60),Z6541,(R u60 (R u12 Z2261 12) 60),(R u60 (R u12 Z2261 12) 60)⟩,(R Z3181 u64 64)⟩,⟨⟨Z929,(R Z4694 u112 112),Z929,Z929⟩,⟨Z1783,Z5479,Z1783,Z1783⟩,⟨(R u113 Z2511 113),(R (R Z6984 u28 28) u40 40),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3564⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),Z3868,(R u12 (R u8 Z159 8) 12),(R u12 (R u8 Z159 8) 12)⟩,⟨Z1167,Z5181,Z1167,Z1167⟩,⟨Z1967,(R Z5620 u112 112),Z1967,Z1967⟩,⟨Z2748,(R Z7516 u28 28),Z2748,Z2748⟩⟩,⟨⟨(R u65 Z440 65),Z4332,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1382 u28 28),Z5301,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2186,(R Z5745 u112 112),Z2186,Z2186⟩,⟨Z2946,Z7748,Z2946,Z2946⟩⟩,⟨⟨Z671,Z4545,Z671,Z671⟩,⟨(R u29 Z1567 29),Z5406,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2314 109),(R Z6756 u40 40),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u128 (R u127 Z3299 127) 128)⟩,⟨⟨Z979,Z5073,Z979,Z979⟩,⟨Z1822,Z5510,Z1822,Z1822⟩,⟨(R u49 Z2532 49),(R Z7042 u28 28),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3642,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z984,Z5079,Z984,Z984⟩,⟨Z1833,Z5515,Z1833,Z1833⟩,⟨(R u113 Z2553 113),Z7065,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R (R Z188 u72 72) u76 76),Z3877,(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨Z1193,Z5194,Z1193,Z1193⟩,⟨Z1972,(R Z5628 u103 103),Z1972,Z1972⟩,⟨Z2753,Z7537,Z2753,Z2753⟩⟩,⟨⟨Z455,(R Z4349 u112 112),Z455,Z455⟩,⟨Z1389,Z5314,Z1389,Z1389⟩,⟨Z2198,(R Z5769 u112 112),Z2198,Z2198⟩,⟨(R u60 Z2959 60),(R Z7771 u40 40),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u80 Z710 80),(R Z4560 u103 103),(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u93 Z1590 93),Z5419,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2321 109),Z6772,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3325⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3716,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1023,Z5102,Z1023,Z1023⟩,⟨Z1854,(R Z5537 u112 112),Z1854,Z1854⟩,⟨(R u49 Z2591 49),(R Z7150 u40 40),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u8 Z249 8),Z4152,(R u8 Z249 8),(R u8 Z249 8)⟩,⟨(R u24 Z1216 24),(R Z5217 u112 112),(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨(R (R Z2082 u72 72) u112 112),Z5659,(R (R Z2082 u72 72) u112 112),(R (R Z2082 u72 72) u112 112)⟩,⟨Z2781,(R Z7606 u40 40),Z2781,Z2781⟩⟩,⟨⟨Z504,(R Z4403 u112 112),Z504,Z504⟩,⟨Z1411,Z5333,Z1411,Z1411⟩,⟨Z2224,(R Z5817 u103 103),Z2224,Z2224⟩,⟨Z2999,Z7819,Z2999,Z2999⟩⟩,⟨⟨(R u80 Z806 80),Z4608,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5438 u112 112),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u109 Z2362 109),Z6839,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3433⟩⟩,⟨⟨⟨Z88,Z3764,Z88,Z88⟩,⟨(R u93 Z1070 93),Z5121,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1870,(R Z5567 u112 112),Z1870,Z1870⟩,⟨Z2651,(R Z7265 u40 40),Z2651,Z2651⟩⟩,⟨⟨(R Z296 u72 72),Z4200,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1304,Z5240,Z1304,Z1304⟩,⟨Z2151,(R Z5693 u112 112),Z2151,Z2151⟩,⟨(R u127 Z2828 127),(R Z7702 u28 28),(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨Z551,(R Z4452 u112 112),Z551,Z551⟩,⟨(R u29 Z1473 29),Z5359,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u60 Z2248 60),(R Z5986 u28 28),(R u60 Z2248 60),(R u60 Z2248 60)⟩,(R u60 Z3055 60)⟩,⟨⟨Z906,Z4659,Z906,Z906⟩,⟨Z1754,(R Z5459 u112 112),Z1754,Z1754⟩,⟨(R (R Z2457 u16 16) u40 40),(R Z6890 u28 28),(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3829,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1142 u88 88) u94 94),Z5161,(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨(R Z1950 u40 40),Z5598,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u113 Z2713 113),(R Z7354 u40 40),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4247,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1353,Z5281,Z1353,Z1353⟩,⟨Z2175,(R (R Z5727 u103 103) u112 112),Z2175,Z2175⟩,⟨(R u128 Z2880 128),(R Z7725 u28 28),(R u128 Z2880 128),(R u128 Z2880 128)⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4520,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u29 Z1506 29),(R Z5385 u112 112),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R (R (R Z2293 u76 76) u112 112) u124 124),Z6682,(R (R (R Z2293 u76 76) u112 112) u124 124),(R (R (R Z2293 u76 76) u112 112) u124 124)⟩,(R u128 Z3198 128)⟩,⟨⟨Z941,(R Z4704 u112 112),Z941,Z941⟩,⟨Z1800,Z5488,Z1800,Z1800⟩,⟨(R u113 Z2518 113),(R Z6990 u28 28),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3651,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z989,(R Z5083 u112 112),Z989,Z989⟩,⟨(R Z1840 u40 40),Z5521,(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R u113 Z2557 113),(R Z7118 u28 28),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R (R Z192 u72 72) u76 76),Z3938,(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨(R Z1198 u88 88),Z5202,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1976,Z5636,Z1976,Z1976⟩,⟨Z2764,(R Z7542 u40 40),Z2764,Z2764⟩⟩,⟨⟨(R u12 Z470 12),Z4356,(R u12 Z470 12),(R u12 Z470 12)⟩,⟨Z1395,Z5318,Z1395,Z1395⟩,⟨Z2209,(R Z5790 u103 103),Z2209,Z2209⟩,⟨Z2978,Z7789,Z2978,Z2978⟩⟩,⟨⟨Z741,(R Z4572 u112 112),Z741,Z741⟩,⟨(R u127 (R u93 Z1594 93) 127),(R Z5423 u103 103),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u45 Z2330 45),Z6809,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3333⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3733,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1030,(R Z5107 u103 103),Z1030,Z1030⟩,⟨Z1858,Z5549,Z1858,Z1858⟩,⟨(R u113 Z2605 113),Z7165,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u8 Z262 8),Z4164,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨(R u24 (R u8 Z1220 8) 24),Z5223,(R u24 (R u8 Z1220 8) 24),(R u24 (R u8 Z1220 8) 24)⟩,⟨(R u45 Z2096 45),Z5670,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2785,Z7621,Z2785,Z2785⟩⟩,⟨⟨(R Z508 u76 76),Z4415,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨Z1444,Z5338,Z1444,Z1444⟩,⟨Z2231,(R (R Z5828 u103 103) u112 112),Z2231,Z2231⟩,⟨(R u60 Z3008 60),Z7844,(R u60 Z3008 60),(R u60 Z3008 60)⟩⟩,⟨⟨(R (R u80 (R (R Z828 u72 72) u76 76) 80) u112 112),(R Z4624 u103 103),(R (R u80 (R (R Z828 u72 72) u76 76) 80) u112 112),(R (R u80 (R (R Z828 u72 72) u76 76) 80) u112 112)⟩,⟨Z1712,Z5445,Z1712,Z1712⟩,⟨(R Z2381 u112 112),(R Z6848 u40 40),(R Z2381 u112 112),(R Z2381 u112 112)⟩,Z3452⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3773,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1083 93),Z5129,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 Z1905 109),Z5573,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2666,(R Z7312 u40 40),Z2666,Z2666⟩⟩,⟨⟨(R u8 Z302 8),Z4211,(R u8 Z302 8),(R u8 Z302 8)⟩,⟨(R Z1329 u28 28),Z5245,(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨Z2158,(R Z5700 u112 112),Z2158,Z2158⟩,⟨Z2841,(R (R Z7708 u28 28) u40 40),Z2841,Z2841⟩⟩,⟨⟨Z557,(R Z4483 u103 103),Z557,Z557⟩,⟨(R u29 Z1483 29),(R Z5365 u103 103),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2253,(R Z6370 u40 40),Z2253,Z2253⟩,(R (R u60 (R Z3075 u28 28) 60) u64 64)⟩,⟨⟨Z921,(R Z4675 u112 112),Z921,Z921⟩,⟨Z1760,Z5469,Z1760,Z1760⟩,⟨(R (R (R Z2461 u16 16) u40 40) u64 64),(R Z6909 u40 40),(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R (R Z2461 u16 16) u40 40) u64 64)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3858,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1147 u88 88) u94 94),(R Z5168 u103 103),(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨Z1957,Z5602,Z1957,Z1957⟩,⟨(R u113 Z2726 113),(R Z7374 u40 40),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u8 Z354 8),Z4280,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R Z1358 u94 94),(R Z5288 u103 103),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2179,(R Z5733 u112 112),Z2179,Z2179⟩,⟨(R u113 Z2921 113),Z7735,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4528,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1510 29),(R (R Z5392 u103 103) u112 112),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2299 45),Z6722,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u128 (R u127 Z3244 127) 128)⟩,⟨⟨Z962,Z5058,Z962,Z962⟩,⟨(R Z1813 u103 103),(R Z5494 u112 112),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2524 49),(R Z7009 u40 40),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3675,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u24 Z996 24),Z5089,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1846,(R Z5527 u112 112),Z1846,Z1846⟩,⟨(R u49 Z2576 49),(R Z7125 u28 28),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z221 65),Z4132,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u24 Z1205 24),Z5208,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R Z1999 u40 40),(R Z5643 u112 112),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z2772,Z7559,Z2772,Z2772⟩⟩,⟨⟨(R u12 Z475 12),Z4379,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1402,(R Z5322 u112 112),Z1402,Z1402⟩,⟨Z2214,Z5798,Z2214,Z2214⟩,⟨Z2990,(R Z7800 u40 40),Z2990,Z2990⟩⟩,⟨⟨(R Z748 u16 16),(R Z4591 u103 103),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u128 Z1639 128),Z5427,(R u128 Z1639 128),(R u128 Z1639 128)⟩,⟨(R u45 Z2334 45),(R Z6830 u28 28),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3341⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3741,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1037 u88 88),Z5111,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1862,(R Z5554 u112 112),Z1862,Z1862⟩,⟨(R u113 Z2615 113),(R Z7239 u28 28),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z282,(R Z4172 u112 112),Z282,Z282⟩,⟨(R u29 Z1255 29),Z5228,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2121 109),Z5676,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2803,(R Z7690 u28 28),Z2803,Z2803⟩⟩,⟨⟨(R u12 Z518 12),Z4428,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R (R Z1463 u76 76) u124 124),(R Z5347 u112 112),(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,⟨Z2238,Z5839,Z2238,Z2238⟩,(R u127 Z3038 127)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4632 u103 103) u112 112),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1735,(R Z5449 u112 112),Z1735,Z1735⟩,⟨(R u45 Z2386 45),(R Z6857 u40 40),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3458⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3799,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u24 Z1107 24),Z5139,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1924,Z5582,Z1924,Z1924⟩,⟨(R Z2675 u124 124),(R Z7343 u28 28),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u8 Z307 8),(R Z4224 u103 103),(R u8 Z307 8),(R u8 Z307 8)⟩,⟨Z1336,Z5254,Z1336,Z1336⟩,⟨Z2164,(R Z5717 u103 103),Z2164,Z2164⟩,⟨(R (R Z2861 u40 40) u64 64),(R Z7713 u28 28),(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩⟩,⟨⟨(R Z561 u76 76),(R Z4495 u112 112),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1494 93),Z5369,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u60 (R u12 Z2258 12) 60),(R (R Z6503 u28 28) u40 40),(R u60 (R u12 Z2258 12) 60),(R u60 (R u12 Z2258 12) 60)⟩,Z3158⟩,⟨⟨Z925,Z4687,Z925,Z925⟩,⟨Z1765,Z5475,Z1765,Z1765⟩,⟨(R u113 Z2507 113),(R Z6951 u40 40),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3521⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3863,(R u12 Z150 12),(R u12 Z150 12)⟩,⟨(R u24 Z1158 24),Z5176,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1964,(R Z5612 u112 112),Z1964,Z1964⟩,⟨Z2743,Z7494,Z2743,Z2743⟩⟩,⟨⟨(R (R (R u8 Z375 8) u16 16) u40 40),Z4308,(R (R (R u8 Z375 8) u16 16) u40 40),(R (R (R u8 Z375 8) u16 16) u40 40)⟩,⟨Z1379,Z5296,Z1379,Z1379⟩,⟨Z2183,Z5739,Z2183,Z2183⟩,⟨(R u113 Z2934 113),(R Z7744 u40 40),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4536 u112 112),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1556 29),Z5401,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2306 45),(R Z6740 u40 40),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u127 (R Z3263 u125 125) 127)⟩,⟨⟨Z970,(R Z5068 u112 112),Z970,Z970⟩,⟨Z1818,(R Z5501 u112 112),Z1818,Z1818⟩,⟨(R u49 Z2528 49),(R Z7013 u40 40),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3684,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u24 Z1008 24),Z5096,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1850,Z5533,Z1850,Z1850⟩,⟨(R u49 Z2587 49),(R Z7146 u40 40),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u65 Z233 65),Z4143,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u24 (R u8 Z1211 8) 24),Z5213,(R u24 (R u8 Z1211 8) 24),(R u24 (R u8 Z1211 8) 24)⟩,⟨Z2068,Z5654,Z2068,Z2068⟩,⟨Z2777,(R Z7583 u28 28),Z2777,Z2777⟩⟩,⟨⟨Z492,(R Z4392 u103 103),Z492,Z492⟩,⟨Z1407,Z5328,Z1407,Z1407⟩,⟨Z2220,Z5805,Z2220,Z2220⟩,⟨(R Z2994 u124 124),(R Z7808 u40 40),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u80 Z757 80),(R Z4602 u112 112),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5434,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u45 Z2338 45),(R Z6834 u28 28),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3760,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1041 u88 88),Z5117,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1866,(R (R Z5561 u103 103) u112 112),Z1866,Z1866⟩,⟨Z2628,(R Z7245 u28 28),Z2628,Z2628⟩⟩,⟨⟨Z292,Z4184,Z292,Z292⟩,⟨(R u93 Z1287 93),Z5233,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2136,(R Z5685 u103 103),Z2136,Z2136⟩,⟨Z2817,(R (R Z7697 u28 28) u40 40),Z2817,Z2817⟩⟩,⟨⟨Z528,Z4444,Z528,Z528⟩,⟨(R u29 Z1469 29),Z5354,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2242,(R Z5853 u112 112),Z2242,Z2242⟩,(R u127 Z3044 127)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4644 u103 103),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1750,Z5455,Z1750,Z1750⟩,⟨(R u127 (R u109 Z2420 109) 127),(R Z6861 u40 40),(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩,Z3464⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3820,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1127,(R Z5157 u103 103),Z1127,Z1127⟩,⟨(R Z1945 u40 40),Z5592,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R Z2679 u124 124),(R Z7347 u28 28),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨Z320,(R Z4235 u112 112),Z320,Z320⟩,⟨Z1343,(R Z5272 u112 112),Z1343,Z1343⟩,⟨Z2171,Z5721,Z2171,Z2171⟩,⟨(R u128 Z2871 128),(R Z7718 u28 28),(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨(R u12 Z569 12),Z4515,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u29 Z1502 29),Z5375,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u60 (R u12 Z2262 12) 60),Z6543,(R u60 (R u12 Z2262 12) 60),(R u60 (R u12 Z2262 12) 60)⟩,(R Z3182 u64 64)⟩,⟨⟨Z932,(R Z4695 u112 112),Z932,Z932⟩,⟨Z1788,(R Z5482 u103 103),Z1788,Z1788⟩,⟨(R u113 Z2512 113),(R Z6985 u28 28),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3566⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3873,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1186,(R Z5183 u112 112),Z1186,Z1186⟩,⟨Z1968,Z5621,Z1968,Z1968⟩,⟨Z2749,(R Z7517 u28 28),Z2749,Z2749⟩⟩,⟨⟨(R u65 Z441 65),Z4333,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1383 u28 28),(R Z5303 u112 112),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2187,Z5748,Z2187,Z2187⟩,⟨(R u60 Z2947 60),Z7751,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R Z693 u16 16),Z4547,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1580 93),(R Z5408 u112 112),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2315 109),Z6766,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u128 Z3305 128)⟩,⟨⟨Z980,Z5074,Z980,Z980⟩,⟨Z1826,Z5511,Z1826,Z1826⟩,⟨(R u113 Z2549 113),(R Z7045 u40 40),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3644,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z985,(R Z5080 u103 103),Z985,Z985⟩,⟨Z1834,(R Z5516 u112 112),Z1834,Z1834⟩,⟨(R u113 Z2554 113),(R Z7084 u28 28),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3878,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R Z1195 u88 88),Z5195,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1973,(R Z5630 u103 103),Z1973,Z1973⟩,⟨Z2754,(R Z7539 u40 40),Z2754,Z2754⟩⟩,⟨⟨Z459,(R Z4350 u112 112),Z459,Z459⟩,⟨Z1390,Z5315,Z1390,Z1390⟩,⟨Z2199,(R Z5774 u112 112),Z2199,Z2199⟩,⟨(R u60 Z2961 60),(R Z7772 u40 40),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨(R u80 Z712 80),Z4564,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u93 Z1591 93),Z5420,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2322 109),(R Z6798 u40 40),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3327⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3718,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1024,Z5103,Z1024,Z1024⟩,⟨Z1855,Z5538,Z1855,Z1855⟩,⟨(R u113 Z2602 113),Z7154,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u8 Z251 8),(R Z4159 u103 103),(R u8 Z251 8),(R u8 Z251 8)⟩,⟨(R u24 (R u8 Z1217 8) 24),Z5218,(R u24 (R u8 Z1217 8) 24),(R u24 (R u8 Z1217 8) 24)⟩,⟨Z2083,Z5661,Z2083,Z2083⟩,⟨Z2782,(R Z7607 u40 40),Z2782,Z2782⟩⟩,⟨⟨Z505,(R Z4404 u112 112),Z505,Z505⟩,⟨Z1412,Z5334,Z1412,Z1412⟩,⟨Z2225,(R (R Z5818 u103 103) u112 112),Z2225,Z2225⟩,⟨(R u60 Z3002 60),Z7823,(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),Z4615,(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5439,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u109 Z2363 109),(R Z6840 u40 40),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3434⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3765,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u93 Z1076 93),(R Z5122 u112 112),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1871,Z5568,Z1871,Z1871⟩,⟨Z2660,(R Z7269 u40 40),Z2660,Z2660⟩⟩,⟨⟨(R Z297 u72 72),Z4203,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1307,Z5241,Z1307,Z1307⟩,⟨Z2154,Z5694,Z2154,Z2154⟩,⟨(R u127 Z2831 127),(R (R Z7705 u28 28) u40 40),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨Z554,Z4463,Z554,Z554⟩,⟨(R u29 Z1474 29),Z5361,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u12 Z2249 12),(R Z6137 u40 40),(R u12 Z2249 12),(R u12 Z2249 12)⟩,(R u60 Z3060 60)⟩,⟨⟨Z907,Z4660,Z907,Z907⟩,⟨Z1755,Z5460,Z1755,Z1755⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6893 u40 40),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3830,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1143 u88 88) u94 94),Z5163,(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨Z1953,Z5599,Z1953,Z1953⟩,⟨(R u113 Z2714 113),Z7355,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4248,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R Z1354 u94 94),Z5283,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2176,(R Z5728 u103 103),Z2176,Z2176⟩,⟨(R u128 Z2883 128),(R Z7730 u28 28),(R u128 Z2883 128),(R u128 Z2883 128)⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),(R Z4523 u103 103),(R (R (R u12 Z588 12) u16 16) u28 28),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨(R u29 Z1507 29),Z5386,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R (R (R Z2294 u76 76) u112 112) u124 124),Z6683,(R (R (R Z2294 u76 76) u112 112) u124 124),(R (R (R Z2294 u76 76) u112 112) u124 124)⟩,(R (R Z3209 u94 94) u125 125)⟩,⟨⟨Z957,Z4713,Z957,Z957⟩,⟨Z1801,(R Z5489 u112 112),Z1801,Z1801⟩,⟨(R u113 Z2521 113),(R Z6993 u40 40),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3654,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u24 Z990 24),Z5084,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R Z1843 u40 40),Z5523,(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u113 Z2558 113),(R (R Z7120 u28 28) u40 40),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R (R Z193 u72 72) u76 76),Z4123,(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨(R Z1199 u88 88),(R Z5203 u112 112),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1990,(R Z5638 u112 112),Z1990,Z1990⟩,⟨Z2768,(R Z7543 u40 40),Z2768,Z2768⟩⟩,⟨⟨(R u12 Z471 12),Z4363,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1396,(R Z5319 u103 103),Z1396,Z1396⟩,⟨Z2210,(R Z5792 u103 103),Z2210,Z2210⟩,⟨Z2979,(R Z7797 u40 40),Z2979,Z2979⟩⟩,⟨⟨(R Z745 u16 16),Z4576,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u127 (R u93 Z1595 93) 127),Z5424,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u45 Z2331 45),(R Z6810 u40 40),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3335⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3735,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1031,Z5108,Z1031,Z1031⟩,⟨Z1859,(R Z5551 u103 103),Z1859,Z1859⟩,⟨(R u113 Z2612 113),(R Z7177 u28 28),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u8 Z263 8),Z4167,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨(R u24 (R u8 Z1221 8) 24),Z5224,(R u24 (R u8 Z1221 8) 24),(R u24 (R u8 Z1221 8) 24)⟩,⟨(R u109 Z2110 109),(R Z5672 u103 103),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2786,Z7625,Z2786,Z2786⟩⟩,⟨⟨(R Z509 u76 76),Z4416,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1450,Z5341,Z1450,Z1450⟩,⟨Z2235,(R (R Z5830 u103 103) u112 112),Z2235,Z2235⟩,⟨(R u60 Z3009 60),Z7846,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R (R u80 (R (R Z829 u72 72) u76 76) 80) u112 112),(R Z4627 u103 103),(R (R u80 (R (R Z829 u72 72) u76 76) 80) u112 112),(R (R u80 (R (R Z829 u72 72) u76 76) 80) u112 112)⟩,⟨Z1723,(R Z5446 u103 103),Z1723,Z1723⟩,⟨Z2382,Z6849,Z2382,Z2382⟩,Z3454⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3774,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1091,(R Z5133 u112 112),Z1091,Z1091⟩,⟨(R u109 Z1906 109),Z5575,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2667,Z7313,Z2667,Z2667⟩⟩,⟨⟨(R u8 Z303 8),Z4216,(R u8 Z303 8),(R u8 Z303 8)⟩,⟨(R Z1330 u28 28),Z5249,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2159,Z5703,Z2159,Z2159⟩,⟨(R u24 Z2844 24),(R (R Z7709 u28 28) u40 40),(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨Z558,Z4488,Z558,Z558⟩,⟨(R u93 Z1489 93),Z5366,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u60 Z2254 60),(R Z6406 u28 28),(R u60 Z2254 60),(R u60 Z2254 60)⟩,(R (R u60 (R Z3077 u28 28) 60) u64 64)⟩,⟨⟨Z922,(R Z4676 u112 112),Z922,Z922⟩,⟨Z1761,Z5471,Z1761,Z1761⟩,⟨(R u49 Z2491 49),(R Z6921 u28 28),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3503⟩⟩,⟨⟨⟨Z139,Z3859,Z139,Z139⟩,⟨Z1148,(R Z5170 u103 103),Z1148,Z1148⟩,⟨Z1960,(R Z5603 u112 112),Z1960,Z1960⟩,⟨(R Z2731 u125 125),Z7390,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R u24 (R u8 Z356 8) 24),Z4288,(R u24 (R u8 Z356 8) 24),(R u24 (R u8 Z356 8) 24)⟩,⟨(R Z1359 u94 94),(R Z5290 u103 103),(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨Z2180,Z5734,Z2180,Z2180⟩,⟨(R u113 Z2927 113),(R Z7741 u40 40),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4531,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1553,(R Z5395 u103 103),Z1553,Z1553⟩,⟨(R u45 Z2301 45),(R Z6723 u40 40),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u128 (R u127 Z3245 127) 128)⟩,⟨⟨Z967,Z5060,Z967,Z967⟩,⟨(R Z1814 u103 103),Z5495,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2525 49),(R Z7010 u40 40),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3677,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z999,Z5090,Z999,Z999⟩,⟨Z1847,Z5528,Z1847,Z1847⟩,⟨(R u49 Z2577 49),(R Z7129 u40 40),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u65 Z226 65),Z4136,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u24 Z1206 24),Z5209,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R Z2001 u40 40),(R Z5645 u112 112),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2773,(R (R Z7580 u28 28) u40 40),Z2773,Z2773⟩⟩,⟨⟨Z478,Z4380,Z478,Z478⟩,⟨Z1403,Z5323,Z1403,Z1403⟩,⟨Z2217,Z5800,Z2217,Z2217⟩,⟨Z2991,(R Z7801 u40 40),Z2991,Z2991⟩⟩,⟨⟨Z750,(R Z4592 u103 103),Z750,Z750⟩,⟨(R u128 (R u80 Z1642 80) 128),Z5429,(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,⟨(R u45 Z2335 45),(R (R Z6831 u28 28) u40 40),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3370⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3756,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1038 u88 88),Z5113,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1863,Z5555,Z1863,Z1863⟩,⟨(R u113 Z2616 113),(R (R Z7240 u28 28) u40 40),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z283,Z4173,Z283,Z283⟩,⟨(R u29 Z1267 29),Z5229,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u109 Z2122 109),Z5678,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2806,(R Z7691 u28 28),Z2806,Z2806⟩⟩,⟨⟨(R u12 Z519 12),Z4436,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R (R Z1464 u76 76) u124 124),Z5348,(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,⟨Z2239,(R Z5843 u112 112),Z2239,Z2239⟩,Z3041⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4635 u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1736,Z5450,Z1736,Z1736⟩,⟨(R u45 Z2393 45),(R Z6858 u40 40),(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3800,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u24 Z1108 24),(R Z5143 u112 112),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1930,Z5587,Z1930,Z1930⟩,⟨(R Z2676 u124 124),(R Z7344 u28 28),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R u8 Z308 8),Z4227,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1337,Z5256,Z1337,Z1337⟩,⟨Z2165,Z5718,Z2165,Z2165⟩,⟨Z2867,(R Z7714 u28 28),Z2867,Z2867⟩⟩,⟨⟨(R Z562 u76 76),(R Z4496 u112 112),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1496 93),Z5371,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u60 Z2259 60),(R Z6510 u28 28),(R u60 Z2259 60),(R u60 Z2259 60)⟩,(R Z3179 u64 64)⟩,⟨⟨Z926,Z4688,Z926,Z926⟩,⟨Z1770,(R Z5476 u112 112),Z1770,Z1770⟩,⟨(R u113 Z2508 113),(R Z6963 u40 40),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3545⟩⟩,⟨⟨⟨(R u12 (R u8 Z152 8) 12),Z3864,(R u12 (R u8 Z152 8) 12),(R u12 (R u8 Z152 8) 12)⟩,⟨Z1160,(R Z5178 u112 112),Z1160,Z1160⟩,⟨Z1965,Z5615,Z1965,Z1965⟩,⟨Z2744,(R (R Z7514 u28 28) u40 40),Z2744,Z2744⟩⟩,⟨⟨(R u1 Z408 1),Z4327,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1380,(R Z5298 u112 112),Z1380,Z1380⟩,⟨Z2184,Z5741,Z2184,Z2184⟩,⟨(R u113 Z2939 113),(R Z7745 u40 40),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4537,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1564 29),(R Z5403 u112 112),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2312 45),Z6741,(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u128 (R u127 Z3292 127) 128)⟩,⟨⟨Z971,Z5069,Z971,Z971⟩,⟨Z1820,Z5504,Z1820,Z1820⟩,⟨(R u49 Z2529 49),Z7019,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3708,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1017,(R Z5097 u112 112),Z1017,Z1017⟩,⟨Z1851,(R Z5534 u103 103),Z1851,Z1851⟩,⟨(R u49 Z2588 49),(R Z7147 u40 40),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z239 65),Z4147,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u24 Z1212 24),(R Z5214 u103 103),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R (R (R Z2078 u72 72) u103 103) u112 112),(R Z5655 u103 103),(R (R (R Z2078 u72 72) u103 103) u112 112),(R (R (R Z2078 u72 72) u103 103) u112 112)⟩,⟨Z2778,(R Z7589 u40 40),Z2778,Z2778⟩⟩,⟨⟨Z495,Z4396,Z495,Z495⟩,⟨Z1408,Z5329,Z1408,Z1408⟩,⟨Z2221,(R Z5807 u112 112),Z2221,Z2221⟩,⟨(R Z2995 u124 124),(R Z7809 u40 40),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u80 Z758 80),(R Z4603 u112 112),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5435 u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u45 Z2339 45),(R Z6835 u28 28),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3761,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1042,Z5118,Z1042,Z1042⟩,⟨Z1867,(R Z5562 u103 103),Z1867,Z1867⟩,⟨(R u60 Z2645 60),(R Z7246 u28 28),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨Z293,Z4191,Z293,Z293⟩,⟨(R u93 Z1292 93),Z5235,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2144,(R Z5688 u112 112),Z2144,Z2144⟩,⟨(R u127 Z2818 127),(R Z7698 u28 28),(R u127 Z2818 127),(R u127 Z2818 127)⟩⟩,⟨⟨Z531,Z4447,Z531,Z531⟩,⟨(R u29 Z1470 29),(R Z5355 u103 103),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2243,(R Z5855 u112 112),Z2243,Z2243⟩,Z3045⟩,⟨⟨Z883,Z4651,Z883,Z883⟩,⟨Z1751,(R Z5456 u103 103),Z1751,Z1751⟩,⟨(R u109 Z2421 109),Z6863,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3823,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1128,Z5158,Z1128,Z1128⟩,⟨(R Z1946 u40 40),(R Z5593 u112 112),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R Z2680 u124 124),(R Z7348 u28 28),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z340,(R Z4236 u112 112),Z340,Z340⟩,⟨Z1347,Z5278,Z1347,Z1347⟩,⟨Z2172,Z5723,Z2172,Z2172⟩,⟨Z2872,(R Z7719 u28 28),Z2872,Z2872⟩⟩,⟨⟨(R u12 Z574 12),Z4516,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u29 Z1503 29),(R Z5377 u112 112),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2270,(R Z6601 u40 40),Z2270,Z2270⟩,Z3183⟩,⟨⟨Z933,(R Z4696 u112 112),Z933,Z933⟩,⟨Z1789,(R (R Z5483 u103 103) u112 112),Z1789,Z1789⟩,⟨(R u113 Z2513 113),(R Z6987 u28 28),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3570⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3874,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1187,(R Z5185 u112 112),Z1187,Z1187⟩,⟨Z1969,Z5623,Z1969,Z1969⟩,⟨Z2750,(R Z7523 u40 40),Z2750,Z2750⟩⟩,⟨⟨(R u65 Z446 65),Z4336,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1384 u28 28),(R Z5305 u112 112),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨Z2188,(R Z5756 u112 112),Z2188,Z2188⟩,⟨(R u60 Z2950 60),Z7761,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R Z694 u16 16),Z4548,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1581 93),(R Z5410 u112 112),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2317 109),(R Z6768 u28 28),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u128 (R (R Z3316 u112 112) u124 124) 128)⟩,⟨⟨Z981,Z5075,Z981,Z981⟩,⟨Z1827,Z5512,Z1827,Z1827⟩,⟨(R u113 Z2550 113),(R Z7057 u28 28),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3633⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36483 ok36483)
