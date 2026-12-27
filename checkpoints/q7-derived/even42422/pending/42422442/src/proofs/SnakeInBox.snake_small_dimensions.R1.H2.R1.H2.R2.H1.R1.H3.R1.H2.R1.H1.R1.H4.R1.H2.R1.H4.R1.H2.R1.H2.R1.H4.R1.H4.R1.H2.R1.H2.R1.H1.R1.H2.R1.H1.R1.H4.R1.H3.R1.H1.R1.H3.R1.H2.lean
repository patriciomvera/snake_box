import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1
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
private def s21811 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 100066027552796) (lf 57349) (lf 57349)) (node (lf 810742502000967812) (lf 1062939682415673380) (lf 810742502000967812) (lf 810742502000967812)) (lf 100344827939109294114947140) (lf 135805928259766)) (node (node (lf 9740205152083657170948) (lf 112162400469046) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 131403384938639) (lf 1062977064535949320) (lf 131403384938639) (lf 131403384938639)) (lf 1098999269653250196) (lf 3211559)) (node (node (lf 117108257235091) (lf 7084369463003828371480) (lf 117108257235091) (lf 117108257235091)) (node (lf 516139) (lf 127556636950560) (lf 516139) (lf 516139)) (lf 16980353237) (lf 3375485)) (node (node (lf 84122774184073) (lf 7822320306140008218676) (lf 84122774184073) (lf 84122774184073)) (node (lf 614467) (lf 17181868264) (lf 614467) (lf 614467)) (lf 15503777959) (lf 83570400452632))) (node (node (node (lf 7158066364012550996100) (lf 112160789856286) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1035927981061849222) (lf 138005219672132) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 8707800064226900869260) (lf 9335178535360133824700)) (node (node (lf 7453250302387237781643) (lf 123158724870216) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3557187621) (lf 140753998282764) (lf 3557187621) (lf 3557187621)) (lf 6510272597) (lf 3408193)) (node (node (lf 7822230218758660702340) (lf 711654505716105244) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 2056363) (lf 16510779424) (lf 2056363) (lf 2056363)) (lf 1153045214564942032) (lf 10940022812)) (node (node (lf 18143888187405) (lf 747682759421771784) (lf 18143888187405) (lf 18143888187405)) (lf 8412670172896167502018) (lf 68726792233005) (lf 86868935335966))) (node (node (node (lf 10000375941) (lf 95669054717996) (lf 10000375941) (lf 10000375941)) (node (lf 59926403915789) (lf 17181925608) (lf 59926403915789) (lf 59926403915789)) (lf 6510223433) (lf 3482023)) (node (node (lf 918828892453707914) (lf 138553498501216) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 3691405351) (lf 1044926382947483668) (lf 3691405351) (lf 3691405351)) (lf 1558296054108602394) (lf 3490125)) (node (node (lf 100615985504407) (lf 810734801861902366) (lf 100615985504407) (lf 100615985504407)) (node (lf 12953559197) (lf 135255500832806) (lf 12953559197) (lf 12953559197)) (lf 1925283) (lf 12080144436)) (node (node (lf 122606218043535) (lf 1130534357884059662) (lf 122606218043535) (lf 122606218043535)) (lf 40136939708425) (lf 7584210991) (lf 954873085252239432))) (node (node (node (lf 10134560903) (lf 116559910174766) (lf 10134560903) (lf 10134560903)) (node (lf 8707709974640019669132) (lf 747672307484590088) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 1744981) (lf 3375389)) (node (node (lf 10134659219) (lf 1008889885857480728) (lf 10134659219) (lf 10134659219)) (node (lf 3691421721) (lf 1153052356557783062) (lf 3691421721) (lf 3691421721)) (lf 1810525) (lf 3408225)) (node (node (lf 7896026205551489900678) (lf 963870381587218472) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 516143) (lf 1098992671575900230) (lf 516143) (lf 516143)) (lf 16443547813) (lf 14362894422)) (node (node (lf 10625756950164884652056) (lf 16846225440) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 128106595131529) (lf 16577880275) (lf 95667712540696)))) (node (node (node (node (lf 1106053) (lf 116558702215196) (lf 1106053) (lf 1106053)) (node (lf 8412526040113556504708) (lf 138005219409956) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 114912724082829) (lf 2072827)) (node (node (lf 109960357789828) (lf 12214730806) (lf 109960357789828) (lf 109960357789828)) (node (lf 12886327468) (lf 1108016359344553992) (lf 12886327468) (lf 12886327468)) (lf 1540278906820018198) (lf 3457325)) (node (node (lf 86321931657349) (lf 8265006119719660945432) (lf 86321931657349) (lf 86321931657349)) (node (lf 1548467) (lf 127557308121120) (lf 1548467) (lf 1548467)) (lf 16980353181) (lf 3506557)) (node (node (lf 84122707067016) (lf 954862084565925940) (lf 84122707067016) (lf 84122707067016)) (node (lf 1663171) (lf 140753999069292) (lf 1663171) (lf 1663171)) (lf 128108541542600) (lf 900827138327379996))) (node (node (node (lf 2483101701) (lf 10604118046) (lf 2483101701) (lf 2483101701)) (node (lf 2751782921) (lf 138005219688518) (lf 2751782921) (lf 2751782921)) (lf 7449747527) (lf 25636487230)) (node (node (lf 9887797112474035109892) (lf 117661435084876) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 99517816152213) (lf 140747018076174) (lf 99517816152213) (lf 99517816152213)) (lf 6510272537) (lf 3178821)) (node (node (lf 30238650343447) (lf 954848888546983964) (lf 30238650343447) (lf 30238650343447)) (node (lf 4362575925) (lf 1044942876695887908) (lf 4362575925) (lf 4362575925)) (lf 106994141370981130044981282) (lf 10603749406)) (node (node (lf 121506572181645) (lf 1062934733338279944) (lf 121506572181645) (lf 121506572181645)) (lf 8412670172895966150788) (lf 139104127590605) (lf 918841537910636588))) (node (node (node (lf 13221666949) (lf 109962706092076) (lf 13221666949) (lf 13221666949)) (node (lf 90673421238057828838834188) (lf 135255768793115) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 62128917192781) (lf 3178761)) (node (node (lf 3154239499) (lf 6641530511643681980440) (lf 3154239499) (lf 3154239499)) (node (lf 135801968418983) (lf 1153035863748902932) (lf 135801968418983) (lf 135801968418983)) (lf 2056413) (lf 3375445)) (node (node (lf 118209782161559) (lf 7822284265248361283614) (lf 118209782161559) (lf 118209782161559)) (node (lf 16980091061) (lf 1153052357631524902) (lf 16980091061) (lf 16980091061)) (lf 1876069) (lf 12885450816)) (node (node (lf 999903581552459918) (lf 1062934734143586324) (lf 999903581552459918) (lf 999903581552459918)) (lf 5436416069) (lf 131407344877742) (lf 1135017070347386952))) (node (node (node (lf 11208351879) (lf 138550143057966) (lf 11208351879) (lf 11208351879)) (node (lf 11142328850567594852390) (lf 1062924286098145288) (lf 11142328850567594852390) (lf 11142328850567594852390)) (lf 12544200348022960848916) (lf 3522845)) (node (node (lf 14161207443) (lf 6715389545532692463640) (lf 14161207443) (lf 14161207443)) (node (lf 450601) (lf 127554354970656) (lf 450601) (lf 450601)) (lf 6510321693) (lf 3539297)) (node (node (lf 1677910037) (lf 1008916274136809512) (lf 1677910037) (lf 1677910037)) (node (lf 12953575583) (lf 135255501094982) (lf 12953575583) (lf 12953575583)) (lf 7449927751) (lf 1335408)) (node (node (lf 319523) (lf 138004682096672) (lf 319523) (lf 319523)) (lf 1044945627757707400) (lf 139104664461525) (lf 109961363914776)))) (node (node (node (node (lf 1597573) (lf 138548935098396) (lf 1597573) (lf 1597573)) (node (lf 88859811084653856798556166) (lf 1062940781927301158) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 130306155323589) (lf 208915598770268)) (node (node (lf 1138699) (lf 116561118134336) (lf 1138699) (lf 1138699)) (node (lf 3691421747) (lf 1044926382410612748) (lf 3691421747) (lf 3691421747)) (lf 135804653068487) (lf 3522863)) (node (node (lf 117108257235077) (lf 918817894384107544) (lf 117108257235077) (lf 117108257235077)) (node (lf 1564851) (lf 129757942218784) (lf 1564851) (lf 1564851)) (lf 1843297) (lf 3408255)) (node (node (lf 237595) (lf 8265105220901695832128) (lf 237595) (lf 237595)) (lf 97926090784102505085681668) (lf 15906726091) (lf 85769423708188))) (node (node (node (lf 4630618117) (lf 12885426216) (lf 4630618117) (lf 4630618117)) (node (lf 11745468587) (lf 138005219770448) (lf 11745468587) (lf 11745468587)) (lf 1504262754050588742) (lf 141304157438144)) (node (node (lf 112711552835723) (lf 117661971955796) (lf 112711552835723) (lf 112711552835723)) (node (lf 134702859460757) (lf 1062977064938602510) (lf 134702859460757) (lf 134702859460757)) (lf 6510256153) (lf 3342661)) (node (node (lf 84023517438318590189256710) (lf 7822239228152575868956) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 4094074925) (lf 1107999868548939812) (lf 4094074925) (lf 4094074925)) (lf 1876163) (lf 11543085091)) (node (node (lf 990895282651873420) (lf 85221546655756) (lf 990895282651873420) (lf 990895282651873420)) (lf 127008023060679) (lf 1135037413930598572) (lf 963870381587324982))) (node (node (node (lf 2617319431) (lf 123156845821996) (lf 2617319431) (lf 2617319431)) (node (lf 15906218155) (lf 138005220016238) (lf 15906218155) (lf 15906218155)) (lf 15034097864) (lf 3326217)) (node (node (lf 783713206178758790) (lf 6715326495137909162008) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 135801968320663) (lf 1071939182068498454) (lf 135801968320663) (lf 135801968320663)) (lf 2056415) (lf 3359067)) (node (node (lf 100615985488007) (lf 954849989938020382) (lf 100615985488007) (lf 100615985488007)) (node (lf 1564735) (lf 1044949475913236548) (lf 1564735) (lf 1564735)) (lf 15906709733) (lf 13423370312)) (node (node (lf 53328528793629) (lf 1062934734277804054) (lf 53328528793629) (lf 53328528793629)) (lf 114912455614661) (lf 202317723713644) (lf 1135019264605519939))) (node (node (node (lf 13356032135) (lf 112162266251316) (lf 13356032135) (lf 13356032135)) (node (lf 11745452199) (lf 8781388844198808289288) (lf 11745452199) (lf 11745452199)) (lf 134705007206597) (lf 3490079)) (node (node (lf 46731190542357) (lf 774702706307989528) (lf 46731190542357) (lf 46731190542357)) (node (lf 532533) (lf 127554489204768) (lf 532533) (lf 532533)) (lf 8389369933) (lf 3408241)) (node (node (lf 2214797333) (lf 7379508371979579588652) (lf 2214797333) (lf 2214797333)) (node (lf 864796144030826654) (lf 135255501176912) (lf 864796144030826654) (lf 864796144030826654)) (lf 16577798375) (lf 16912449603)) (node (node (lf 1466531) (lf 16846340128) (lf 1466531) (lf 1466531)) (lf 15772262603) (lf 1135041812513980596) (lf 123155503644696)))) (node (node (node (node (lf 1597575) (lf 98966650126366) (lf 1597575) (lf 1597575)) (node (lf 127005875364007) (lf 138005219426342) (lf 127005875364007) (lf 127005875364007)) (lf 130306960629957) (lf 141304224719085)) (node (node (lf 13624254603) (lf 138551351017536) (lf 13624254603) (lf 13624254603)) (node (lf 12282388627) (lf 1062977064804384780) (lf 12282388627) (lf 12282388627)) (lf 1108007568553951382) (lf 3506491)) (node (node (lf 117110136348821) (lf 963853890657894424) (lf 117110136348821) (lf 117110136348821)) (node (lf 1466539) (lf 135255768793120) (lf 1466539) (lf 1466539)) (lf 141302345490641) (lf 3539327)) (node (node (lf 1302683) (lf 954875278705459276) (lf 1302683) (lf 1302683)) (lf 117111747322053) (lf 59930564993069) (lf 900806791725080606))) (node (node (node (lf 9463472261) (lf 14362001448) (lf 9463472261) (lf 9463472261)) (node (lf 15772016811) (lf 138004683096174) (lf 15772016811) (lf 15772016811)) (lf 1504262753647902734) (lf 3219847)) (node (node (lf 112711552966797) (lf 123159664394326) (lf 112711552966797) (lf 112711552966797)) (node (lf 1098981675319574676) (lf 1108016359747207182) (lf 1098981675319574676) (lf 1098981675319574676)) (lf 794649) (lf 3293511)) (node (node (lf 87421443301523) (lf 954849988058611742) (lf 87421443301523) (lf 87421443301523)) (node (lf 8389107757) (lf 1044942876830105638) (lf 8389107757) (lf 8389107757)) (lf 1892547) (lf 11678277678)) (node (node (lf 10551816850933027127318) (lf 127553751859214) (lf 10551816850933027127318) (lf 10551816850933027127318)) (lf 8486466154191170060422) (lf 1135037413527748780) (lf 1135012667535679552))) (node (node (node (lf 2617434119) (lf 100067235512366) (lf 2617434119) (lf 2617434119)) (node (lf 12684992653) (lf 666607513789169672) (lf 12684992653) (lf 12684992653)) (lf 14295916691) (lf 3195157)) (node (node (lf 95668115988614) (lf 819738698689347608) (lf 95668115988614) (lf 95668115988614)) (node (lf 1107986125593821334) (lf 1044949472826228758) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 1728667) (lf 3490139)) (node (node (lf 6715326495144419672198) (lf 900815587817930792) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 4228309039) (lf 134155989450820) (lf 4228309039) (lf 4228309039)) (lf 16443613413) (lf 14228414548)) (node (node (lf 35736342732825) (lf 138001863180320) (lf 35736342732825) (lf 35736342732825)) (lf 114912455614601) (lf 203417369329714) (lf 85772107743256))) (node (node (node (lf 9740205143286557491204) (lf 12080513076) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 16040452263) (lf 1153012773199069192) (lf 16040452263) (lf 16040452263)) (lf 990909030104334484) (lf 3260709)) (node (node (lf 83418980840614172431630340) (lf 6715425574329711493144) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 532505) (lf 127556502716448) (lf 532505) (lf 532505)) (lf 15101305037) (lf 3252619)) (node (node (lf 2214797321) (lf 7896161322331974303790) (lf 2214797321) (lf 2214797321)) (node (lf 17248559293) (lf 135255769809004) (lf 17248559293) (lf 17248559293)) (lf 16040911047) (lf 900803493190197272)) (node (node (lf 88255274414894044227608610) (lf 1130494776941264932) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (lf 59928820162629) (lf 1135041811574325428) (lf 10469310492))))) (node (node (node (node (node (lf 155653) (lf 105563585773596) (lf 155653) (lf 155653)) (node (lf 1026919682631049378) (lf 1130533259848810532) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 100344237589254090412032012) (lf 135805928128694)) (node (node (lf 110511187370119) (lf 116560447045686) (lf 110511187370119) (lf 110511187370119)) (node (lf 8781505959233624260750) (lf 134155988959240) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 1761367) (lf 3260711)) (node (node (lf 99516339626131) (lf 7527136356769936703512) (lf 99516339626131) (lf 99516339626131)) (node (lf 516123) (lf 1071965570347876384) (lf 516123) (lf 516123)) (lf 14832803997) (lf 3391869)) (node (node (lf 84122707067016) (lf 8265042163909842763828) (lf 84122707067016) (lf 84122707067016)) (node (lf 680003) (lf 1108016366055440492) (lf 680003) (lf 680003)) (lf 128108541542600) (lf 1134990677303123992))) (node (node (node (lf 1089541) (lf 116558836432926) (lf 1089541) (lf 1089541)) (node (lf 8486322024707295297670) (lf 127556637646918) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 8707854109071898132620) (lf 3129454)) (node (node (lf 1155085) (lf 13422690376) (lf 1155085) (lf 1155085)) (node (lf 4094074917) (lf 891790796242812942) (lf 4094074917) (lf 4094074917)) (lf 712789) (lf 3506497)) (node (node (lf 7822230220957683957892) (lf 6346391615862070296604) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 2056347) (lf 17181868064) (lf 2056347) (lf 2056347)) (lf 140752589668560) (lf 10469531676)) (node (node (lf 85835946946058649289785356) (lf 1130512367248523272) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 7822338331541218279556) (lf 139104127639757) (lf 1134993975838007326))) (node (node (node (lf 11074117765) (lf 98967589650476) (lf 11074117765) (lf 11074117765)) (node (lf 11068532865973856059428) (lf 1071986464089030764) (lf 11068532865973856059428) (lf 11068532865973856059428)) (lf 7583965257) (lf 3514795)) (node (node (lf 7527046286980775231620) (lf 16912449648) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 4228309031) (lf 1044942875622146068) (lf 4228309031) (lf 4228309031)) (lf 1827037) (lf 3408207)) (node (node (lf 118208171548823) (lf 9297969747952281223198) (lf 118208171548823) (lf 118208171548823)) (node (lf 16980123837) (lf 140753058971686) (lf 16980123837) (lf 16980123837)) (lf 1990851) (lf 12215148598)) (node (node (lf 855771350710796430) (lf 137998641659924) (lf 855771350710796430) (lf 855771350710796430)) (lf 5436416071) (lf 909359) (lf 963880277192015939))) (node (node (node (lf 11208302727) (lf 117659421818926) (lf 11208302727) (lf 11208302727)) (node (lf 1433647) (lf 891787497707929608) (lf 1433647) (lf 1433647)) (lf 5704933445) (lf 3391773)) (node (node (lf 12013707411) (lf 83570400231448) (lf 12013707411) (lf 12013707411)) (node (lf 450613) (lf 140753864146966) (lf 450613) (lf 450613)) (lf 6510321749) (lf 3473761)) (node (node (lf 7896026205551422750854) (lf 100063074762792) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 516127) (lf 1062977068696698950) (lf 516127) (lf 516127)) (lf 15369543845) (lf 15033720928)) (node (node (lf 10625756967207516225560) (lf 129752774836256) (lf 10625756967207516225560) (lf 10625756967207516225560)) (lf 128107132035209) (lf 16577880243) (lf 98966247473176)))) (node (node (node (node (lf 1138821) (lf 117658213859356) (lf 1138821) (lf 1138821)) (node (lf 1368103) (lf 936839992360697894) (lf 1368103) (lf 1368103)) (lf 130305886871749) (lf 2056435)) (node (node (lf 900803497552822404) (lf 138550679928886) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1573038) (lf 1044913188270882828) (lf 1573038) (lf 1573038)) (lf 135804116164807) (lf 3522861)) (node (node (lf 99516339658901) (lf 9298023787849274884120) (lf 99516339658901) (lf 99516339658901)) (node (lf 1548459) (lf 1062963868517138464) (lf 1548459) (lf 1548459)) (lf 15101321431) (lf 3539325)) (node (node (lf 10268885128) (lf 7822338327135587500096) (lf 10268885128) (lf 10268885128)) (node (lf 1728707) (lf 135256306729070) (lf 1728707) (lf 1728707)) (lf 15638249672) (lf 918820090991370268))) (node (node (node (lf 4630585349) (lf 138549069316126) (lf 4630585349) (lf 4630585349)) (node (lf 2751766537) (lf 140754334302278) (lf 2751766537) (lf 2751766537)) (lf 5436399631) (lf 141304224555201)) (node (node (lf 9887797121270128132100) (lf 123158993305676) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 134702322573477) (lf 1044942875219492878) (lf 134702322573477) (lf 134702322573477)) (lf 712777) (lf 3195205)) (node (node (lf 47830836387863) (lf 6641602571436743295004) (lf 47830836387863) (lf 47830836387863)) (node (lf 4362575917) (lf 1044943976207532068) (lf 4362575917) (lf 4362575917)) (lf 1892581) (lf 13087522846)) (node (node (lf 846763051944411276) (lf 1130533257969762312) (lf 846763051944411276) (lf 846763051944411276)) (lf 1630279) (lf 139104127590573) (lf 107213927350316))) (node (node (node (lf 13221798021) (lf 112161729380396) (lf 13221798021) (lf 13221798021)) (node (lf 11068532865973856010252) (lf 135255769178220) (lf 11068532865973856010252) (lf 11068532865973856010252)) (lf 123709085556937) (lf 3211529)) (node (node (lf 3154370575) (lf 6715317487938654404632) (lf 3154370575) (lf 3154370575)) (node (lf 135801968418967) (lf 135255500685332) (lf 135801968418967) (lf 135801968418967)) (lf 1810587) (lf 3424599)) (node (node (lf 100615985488019) (lf 7527172388865490616350) (lf 100615985488019) (lf 100615985488019)) (node (lf 12684992669) (lf 140753864278054) (lf 12684992669) (lf 12684992669)) (lf 7315693637) (lf 13087801408)) (node (node (lf 8191210140077751713934) (lf 138005085061140) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 44535120437257) (lf 16040935598) (lf 954875284275494988))) (node (node (node (lf 13355835527) (lf 100067638165556) (lf 13355835527) (lf 13355835527)) (node (lf 11142328842320922066958) (lf 1071931485487104008) (lf 11142328842320922066958) (lf 11142328842320922066958)) (lf 134704470319301) (lf 3359007)) (node (node (lf 7748434236364146507923) (lf 7084324427007554584600) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 450585) (lf 135250936365088) (lf 450585) (lf 450585)) (lf 6241820749) (lf 3162467)) (node (node (lf 2214797335) (lf 109958679560232) (lf 2214797335) (lf 2214797335)) (node (lf 12819292335) (lf 1108015263993659462) (lf 12819292335) (lf 12819292335)) (lf 7449927719) (lf 917571)) (node (node (lf 1351843) (lf 16375832608) (lf 1351843) (lf 1351843)) (lf 1044949476249747592) (lf 139104664461493) (lf 112160387203096)))) (node (node (node (node (lf 1138823) (lf 10603528222) (lf 1138823) (lf 1138823)) (node (lf 88859811120682653817520134) (lf 1130533259983028262) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 114912724033677) (lf 208915598770236)) (node (node (lf 1006739467) (lf 117660629778496) (lf 1006739467) (lf 1006739467)) (node (lf 12282405043) (lf 1044942875085275148) (lf 12282405043) (lf 12282405043)) (lf 135804116066455) (lf 3391797)) (node (node (lf 117110136316053) (lf 9298077831044803428376) (lf 117110136316053) (lf 117110136316053)) (node (lf 1564843) (lf 16376463392) (lf 1564843) (lf 1564843)) (lf 6510321697) (lf 3441023)) (node (node (lf 253979) (lf 7822338331533634011208) (lf 253979) (lf 253979)) (lf 97926681079912863791333380) (lf 15772246187) (lf 107212853608476))) (node (node (node (lf 2483200005) (lf 13422362664) (lf 2483200005) (lf 2483200005)) (node (lf 11611234443) (lf 129757942603884) (lf 11611234443) (lf 11611234443)) (lf 1504246260973486094) (lf 17248813248)) (node (node (lf 95118293049477) (lf 123159530176596) (lf 95118293049477) (lf 95118293049477)) (node (lf 134702322458773) (lf 1071984264193359886) (lf 134702322458773) (lf 134702322458773)) (lf 696393) (lf 3162439)) (node (node (lf 84023517546408279848181778) (lf 819741997224230942) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 4094074909) (lf 1062977066414997540) (lf 4094074909) (lf 4094074909)) (lf 1876131) (lf 11544059948)) (node (node (lf 8117414155484147122316) (lf 127553751842828) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 118210990497927) (lf 1067481769849749676) (lf 918839882200670272))) (node (node (node (lf 4764803079) (lf 11543642156) (lf 4764803079) (lf 4764803079)) (node (lf 12684992677) (lf 140754334629998) (lf 12684992677) (lf 12684992677)) (lf 5839167571) (lf 3195149)) (node (node (lf 86871016292486) (lf 7822131139562495524888) (lf 86871016292486) (lf 86871016292486)) (node (lf 855784546461073558) (lf 135249996808214) (lf 855784546461073558) (lf 855784546461073558)) (lf 1826971) (lf 3391835)) (node (node (lf 118208171532423) (lf 918828887084204072) (lf 118208171532423) (lf 118208171532423)) (node (lf 4362592303) (lf 1098992671441682500) (lf 4362592303) (lf 4362592303)) (lf 16443580645) (lf 13691543628)) (node (node (lf 35736342749209) (lf 90170355646496) (lf 35736342749209) (lf 35736342749209)) (lf 128106595147973) (lf 1657386792662171728) (lf 963886874261880899))) (node (node (node (lf 7305658333200028598407) (lf 116560312827956) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11745452175) (lf 1153011673687425032) (lf 11745452175) (lf 11745452175)) (lf 121510330671253) (lf 3244321)) (node (node (lf 46732801155093) (lf 7084333434206809341976) (lf 46732801155093) (lf 46732801155093)) (node (lf 434217) (lf 135251070599200) (lf 434217) (lf 434217)) (lf 6241755165) (lf 3457393)) (node (node (lf 1677893641) (lf 7822338316140471222316) (lf 1677893641) (lf 1677893641)) (node (lf 1581121) (lf 1108015264664748112) (lf 1581121) (lf 1581121)) (lf 15638257863) (lf 16913031292)) (node (node (lf 1351717) (lf 17181138976) (lf 1351717) (lf 1351717)) (lf 13758980235) (lf 1135041812513849524) (lf 10201464856)))) (node (node (node (node (lf 1204363) (lf 100066161770526) (lf 1204363) (lf 1204363)) (node (lf 819750800901554310) (lf 127556503429188) (lf 819750800901554310) (lf 819750800901554310)) (lf 130305886822541) (lf 141304224719037)) (node (node (lf 11476787339) (lf 112163608428616) (lf 11476787339) (lf 11476787339)) (node (lf 16308953267) (lf 1071984264059142156) (lf 16308953267) (lf 16308953267)) (lf 1108003719927611542) (lf 3522875)) (node (node (lf 117110136283269) (lf 9298122867041077215256) (lf 117110136283269) (lf 117110136283269)) (node (lf 1466523) (lf 140753326932000) (lf 1466523) (lf 1466523)) (lf 141302345474257) (lf 10939990040)) (node (node (lf 1269907) (lf 1130484879457419272) (lf 1269907) (lf 1269907)) (lf 112713432342661) (lf 68727060930637) (lf 918821190502998046))) (node (node (node (lf 10000343173) (lf 15033172008) (lf 10000343173) (lf 10000343173)) (node (lf 8633859947400709554314) (lf 16846323944) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 1712209) (lf 3260675)) (node (node (lf 774704907278172292) (lf 14362214486) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1098977826827436180) (lf 1153052356020912142) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 598041) (lf 3375437)) (node (node (lf 100615582834835) (lf 7379472335485979164702) (lf 100615582834835) (lf 100615582834835)) (node (lf 8389107741) (lf 1044943976341749798) (lf 8389107741) (lf 8389107741)) (lf 1892515) (lf 11677491246)) (node (node (lf 10551816850933027127310) (lf 138004279705614) (lf 10551816850933027127310) (lf 10551816850933027127310)) (lf 1035945575395639430) (lf 1957999) (lf 918844280247222339))) (node (node (node (lf 4764917767) (lf 105564793733166) (lf 4764917767) (lf 4764917767)) (node (lf 15906349229) (lf 8707529810309797806088) (lf 15906349229) (lf 15906349229)) (lf 16309215443) (lf 3277077)) (node (node (lf 783713206178758790) (lf 900803493189976088) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1107989974220062870) (lf 1062977065475473430) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 2056395) (lf 3539291)) (node (node (lf 7895918115861830975622) (lf 900819985864507432) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4228309023) (lf 135255501078596) (lf 4228309023) (lf 4228309023)) (lf 15906676933) (lf 14227767363)) (node (node (lf 53328528777241) (lf 108862053597216) (lf 53328528777241) (lf 53328528777241)) (lf 128106595147913) (lf 16577896691) (lf 86871619387416))) (node (node (node (lf 9740205152082650513412) (lf 138550545711156) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 16040583343) (lf 1044942874816839688) (lf 16040583343) (lf 16040583343)) (lf 1098999269653364884) (lf 3309861)) (node (node (lf 83418980840616371656237060) (lf 7084360455804573614104) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 335897) (lf 135253084110880) (lf 335897) (lf 335897)) (lf 16980386013) (lf 3449251)) (node (node (lf 2214797321) (lf 954858786031042606) (lf 2214797321) (lf 2214797321)) (node (lf 140750441922748) (lf 134156392398958) (lf 140750441922748) (lf 140750441922748)) (lf 16040911015) (lf 918817891968114712)) (node (node (lf 88255274378863047984037892) (lf 1130512369127571492) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 44535388872717) (lf 135805995245751) (lf 94568469331996))))) (node (node (node (node (node (lf 155655) (lf 109961632350236) (lf 155655) (lf 155655)) (node (lf 1026915284114751620) (lf 1071946881670430756) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 100344827939109294114947084) (lf 135805122822326)) (node (node (lf 110511187370117) (lf 117659958689846) (lf 110511187370117) (lf 110511187370117)) (node (lf 12953444525) (lf 140753058725896) (lf 12953444525) (lf 12953444525)) (lf 5839151175) (lf 3309863)) (node (node (lf 117108525670547) (lf 7822284261949826400280) (lf 117108525670547) (lf 117108525670547)) (node (lf 11584834534455200006170) (lf 135253218344992) (lf 11584834534455200006170) (lf 11584834534455200006170)) (lf 16980353229) (lf 3416479)) (node (node (lf 84122707067016) (lf 900818889037381684) (lf 84122707067016) (lf 84122707067016)) (node (lf 1614019) (lf 135256306712684) (lf 1614019) (lf 1614019)) (lf 15638249700) (lf 864776894858919964))) (node (node (node (lf 872488965) (lf 117658348077086) (lf 872488965) (lf 872488965)) (node (lf 2751782949) (lf 138004280164422) (lf 2751782949) (lf 2751782949)) (lf 8707854107422429315212) (lf 3129406)) (node (node (lf 42333143932939) (lf 138551887888456) (lf 42333143932939) (lf 42333143932939)) (node (lf 3557072917) (lf 1071934784021987342) (lf 3557072917) (lf 3557072917)) (lf 5839167513) (lf 3522881)) (node (node (lf 7822230220957885309060) (lf 711654510547943452) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 9224227824150015983770) (lf 1044926384021225508) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 140752589652176) (lf 13087506460)) (node (node (lf 85837127663781805736280084) (lf 127553751810056) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 8412634141899923931268) (lf 139104127639725) (lf 112163272884264))) (node (node (node (lf 13221601413) (lf 100067101294636) (lf 13221601413) (lf 13221601413)) (node (lf 11068532857727317475340) (lf 1130534364192292972) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 7584096337) (lf 3547567)) (node (node (lf 918828892453707908) (lf 702645107438092312) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 3691307031) (lf 1044943975133790228) (lf 3691307031) (lf 3691307031)) (lf 1810643) (lf 3457359)) (node (node (lf 100615582834823) (lf 7084369466302363254814) (lf 100615582834823) (lf 100615582834823)) (node (lf 12685058221) (lf 1108015261846175782) (lf 12685058221) (lf 12685058221)) (lf 1990819) (lf 12214362166)) (node (node (lf 999886538786652302) (lf 127553751908372) (lf 999886538786652302) (lf 999886538786652302)) (lf 44535120453641) (lf 16040935654) (lf 109964249923656))) (node (node (node (lf 13355786375) (lf 123156980039726) (lf 13355786375) (lf 13355786375)) (node (lf 34637770711055) (lf 936823494652723208) (lf 34637770711055) (lf 34637770711055)) (lf 6241820741) (lf 3473693)) (node (node (lf 14161191059) (lf 6420241640352802766872) (lf 14161191059) (lf 14161191059)) (node (lf 4362526745) (lf 140753998364694) (lf 4362526745) (lf 4362526745)) (lf 6510321741) (lf 3490145)) (node (node (lf 1253401) (lf 1135007169977434152) (lf 1253401) (lf 1253401)) (node (lf 12953575607) (lf 1071984267951456326) (lf 12953575607) (lf 12953575607)) (lf 9003074085041038983332) (lf 15033172035)) (node (node (lf 10625756967207516209176) (lf 138004547862560) (lf 10625756967207516209176) (lf 10625756967207516209176)) (lf 1044949476249747652) (lf 139104664576213) (lf 100065759117336)))) (node (node (node (node (lf 1204357) (lf 123155772080156) (lf 1204357) (lf 1204357)) (node (lf 30239724216359) (lf 127554490163238) (lf 30239724216359) (lf 30239724216359)) (lf 130305886871693) (lf 2056427)) (node (node (lf 109961364447366) (lf 109964048269376) (lf 109961364447366) (lf 109961364447366)) (node (lf 1573036) (lf 1062926485121400844) (lf 1573036) (lf 1573036)) (lf 118211661586583) (lf 3408175)) (node (node (lf 117108525703317) (lf 9298059816646293913624) (lf 117108525703317) (lf 117108525703317)) (node (lf 1548443) (lf 135253889515552) (lf 1548443) (lf 1548443)) (lf 15101321375) (lf 3359103)) (node (node (lf 10268868744) (lf 7896161332227578953792) (lf 10268868744) (lf 10268868744)) (node (lf 1613893) (lf 140753999085678) (lf 1613893) (lf 1613893)) (lf 15638233288) (lf 918841536836894748))) (node (node (node (lf 1409392645) (lf 11543085096) (lf 1409392645) (lf 1409392645)) (node (lf 1400875) (lf 138004280246352) (lf 1400875) (lf 1400875)) (lf 7449747471) (lf 17249042656)) (node (node (lf 95118293049483) (lf 13691125836) (lf 95118293049483) (lf 95118293049483)) (node (lf 134702322573461) (lf 1044943974731137038) (lf 134702322573461) (lf 134702322573461)) (lf 712729) (lf 3260741)) (node (node (lf 47832446984211) (lf 9297933718055750565916) (lf 47832446984211) (lf 47832446984211)) (node (lf 4362575901) (lf 1044949473765752868) (lf 4362575901) (lf 4362575901)) (lf 1925349) (lf 1335336)) (node (node (lf 990878240020267148) (lf 1130534357481406472) (lf 990878240020267148) (lf 990878240020267148)) (lf 5839069255) (lf 139104127393965) (lf 963869282075697204))) (node (node (node (lf 1105927) (lf 116559775957036) (lf 1105927) (lf 1105927)) (node (lf 11611234469) (lf 138005219999852) (lf 11611234469) (lf 11611234469)) (lf 14027423944) (lf 3227913)) (node (node (lf 96217938911371) (lf 702645112269930520) (lf 96217938911371) (lf 96217938911371)) (node (lf 105015642742935) (lf 1108015260638216212) (lf 105015642742935) (lf 105015642742935)) (lf 1827027) (lf 3211609)) (node (node (lf 118208171532435) (lf 900806794409476126) (lf 118208171532435) (lf 118208171532435)) (node (lf 16980091053) (lf 1044943978355015748) (lf 16980091053) (lf 16980091053)) (lf 7315693605) (lf 13423108168)) (node (node (lf 18144022470681) (lf 1130493676490096662) (lf 18144022470681) (lf 18144022470681)) (lf 4899512329) (lf 16040902830) (lf 963882476215304259))) (node (node (node (lf 11208417415) (lf 105565196386356) (lf 11208417415) (lf 11208417415)) (node (lf 11142328850567594852366) (lf 135249057284104) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 117112149942421) (lf 3408159)) (node (node (lf 1220629) (lf 7822194189957278826520) (lf 1220629) (lf 1220629)) (node (lf 4362510377) (lf 140748494503968) (lf 4362510377) (lf 4362510377)) (lf 8389369941) (lf 3285391)) (node (node (lf 1677910025) (lf 1135019264605519912) (lf 1677910025) (lf 1677910025)) (node (lf 12819292319) (lf 1062977069367787600) (lf 12819292319) (lf 12819292319)) (lf 6912794663) (lf 1597552)) (node (node (lf 1368227) (lf 16509042715) (lf 1368227) (lf 1368227)) (lf 1044949476249731208) (lf 139104664330421) (lf 116558433779736)))) (node (node (node (node (lf 1204359) (lf 94568603549726) (lf 1204359) (lf 1204359)) (node (lf 88859811120685952352403462) (lf 1071947981182058534) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 130306960662733) (lf 208915598639164)) (node (node (lf 9597722763) (lf 123158187999296) (lf 9597722763) (lf 9597722763)) (node (lf 12148170899) (lf 1044943974596919308) (lf 12148170899) (lf 12148170899)) (lf 1108007568553951430) (lf 3359035)) (node (node (lf 99516339626117) (lf 7896161310237346398232) (lf 99516339626117) (lf 99516339626117)) (node (lf 1564827) (lf 16510681120) (lf 1564827) (lf 1564827)) (lf 6510223393) (lf 3473791)) (node (node (lf 221203) (lf 9298077857433082495048) (lf 221203) (lf 221203)) (lf 97926681115941660810297348) (lf 9224444023324234301610) (lf 1134992876326379548))) (node (node (node (lf 4630683653) (lf 13690830888) (lf 4630683653) (lf 4630683653)) (node (lf 15772000427) (lf 138004548878444) (lf 15772000427) (lf 15772000427)) (lf 1504262754050588686) (lf 3187075)) (node (node (lf 112710479093893) (lf 14227996756) (lf 112710479093893) (lf 112710479093893)) (node (lf 846776247694688404) (lf 1108015260235563022) (lf 846776247694688404) (lf 846776247694688404)) (lf 696345) (lf 3211591)) (node (node (lf 84023517546404981246148614) (lf 864777994169024542) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 8389107765) (lf 135255500816420) (lf 8389107765) (lf 8389107765)) (lf 1925351) (lf 11543273516)) (node (node (lf 1302559) (lf 138004279689228) (lf 1302559) (lf 1302559)) (lf 963880284776317062) (lf 1135037413930401964) (lf 954868679756505152))) (node (node (node (lf 1543626759) (lf 138550008840236) (lf 1543626759) (lf 1543626759)) (node (lf 11611185293) (lf 16846340340) (lf 11611185293) (lf 11611185293)) (lf 5704933395) (lf 3490067)) (node (node (lf 95667109314694) (lf 711652311524687896) (lf 95667109314694) (lf 95667109314694)) (node (lf 1107989974220161190) (lf 1044942875756363798) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 1728715) (lf 3440987)) (node (node (lf 118209782210711) (lf 954857684640038952) (lf 118209782210711) (lf 118209782210711)) (node (lf 4362592287) (lf 1062977068562481220) (lf 4362592287) (lf 4362592287)) (lf 15638241477) (lf 13690830915)) (node (node (lf 53328528793625) (lf 91269867290656) (lf 53328528793625) (lf 53328528793625)) (lf 110514274869385) (lf 202317723713616) (lf 117655261069379))) (node (node (node (lf 1122313) (lf 117659824472116) (lf 1122313) (lf 1122313)) (node (lf 12819226791) (lf 7674593206973476683784) (lf 12819226791) (lf 12819226791)) (lf 134704470204565) (lf 3178789)) (node (node (lf 46732801187861) (lf 7527055291976643887128) (lf 46732801187861) (lf 46732801187861)) (node (lf 434201) (lf 891820483057057824) (lf 434201) (lf 434201)) (lf 8389369885) (lf 3482023)) (node (node (lf 1677893641) (lf 954857686519414828) (lf 1677893641) (lf 1677893641)) (node (lf 1441187619047702560) (lf 1071986469256413292) (lf 1441187619047702560) (lf 1441187619047702560)) (lf 15638257831) (lf 711652308504789016)) (node (node (lf 29140078370853) (lf 17181925408) (lf 29140078370853) (lf 29140078370853)) (lf 1053954476615417994) (lf 1103514964915290292) (lf 138548666662936)))) (node (node (node (node (lf 1335435) (lf 105563719991326) (lf 1335435) (lf 1335435)) (node (lf 1035927981531652258) (lf 138004280148036) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 8707854109071898132676) (lf 9445872513900345000124)) (node (node (lf 13624270987) (lf 116561655005256) (lf 13624270987) (lf 13624270987)) (node (lf 8929043885775664726162) (lf 1108015260101345292) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 1108007568553853078) (lf 3350935)) (node (node (lf 6641530511650192507012) (lf 1008889886931681304) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 2056371) (lf 135255903027232) (lf 2056371) (lf 2056371)) (lf 123709958095056) (lf 10201096216)) (node (node (lf 1269899) (lf 137997836353544) (lf 1269899) (lf 1269899)) (lf 117111478853765) (lf 68727060930605) (lf 954849988058832926))) (node (node (node (lf 11074084997) (lf 917544) (lf 11074084997) (lf 11074084997)) (node (lf 1417261) (lf 16846340328) (lf 1417261) (lf 1417261)) (lf 6510223437) (lf 3350935)) (node (node (lf 918820095354028164) (lf 138552827412566) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 1098981675319459988) (lf 1062930883167911956) (lf 1098981675319459988) (lf 1098981675319459988)) (lf 12691792315561036808216) (lf 3391821)) (node (node (lf 118207768879251) (lf 774706004842872862) (lf 118207768879251) (lf 118207768879251)) (node (lf 12953559221) (lf 1044949473899970598) (lf 12953559221) (lf 12953559221)) (lf 1990891) (lf 13087653934)) (node (node (lf 10551816850382935736334) (lf 1062934733740933134) (lf 10551816850382935736334) (lf 10551816850382935736334)) (lf 1646665) (lf 925807) (lf 918844288233209928))) (node (node (node (lf 4765048839) (lf 109962840309806) (lf 4765048839) (lf 4765048839)) (node (lf 15906218125) (lf 8781325793804024987656) (lf 15906218125) (lf 15906218125)) (lf 14430134419) (lf 3162391)) (node (node (lf 1543675923) (lf 918817891967893528) (lf 1543675923) (lf 1543675923)) (node (lf 4362526773) (lf 1071984264730230806) (lf 4362526773) (lf 4362526773)) (lf 1663131) (lf 3318163)) (node (node (lf 7896026205551489900690) (lf 918834384642424872) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 516151) (lf 1108015263859441732) (lf 516151) (lf 516151)) (lf 15906676901) (lf 14228676692)) (node (node (lf 53330676293661) (lf 114359611818016) (lf 53330676293661) (lf 53330676293661)) (lf 128107132035269) (lf 16443662547) (lf 10200875032))) (node (node (node (lf 79791760605869319544422404) (lf 105565330604086) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 16040452239) (lf 1044943974328483848) (lf 16040452239) (lf 16040452239)) (lf 1098995421161226388) (lf 3326245)) (node (node (lf 86321931657363) (lf 7379508360984463310872) (lf 86321931657363) (lf 86321931657363)) (node (lf 516157) (lf 140750642249760) (lf 516157) (lf 516157)) (lf 15101304989) (lf 3187075)) (node (node (lf 270361) (lf 7084369478396991160372) (lf 270361) (lf 270361)) (node (lf 565315) (lf 135255904026734) (lf 565315) (lf 565315)) (lf 16577781959) (lf 954846689523949592)) (node (node (lf 88255274414891845003001860) (lf 127554355945508) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 59928820162573) (lf 135805189939383) (lf 95667980976156))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 112160655638556) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1026919682161262724) (lf 1130534359360454692) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 114912724082885) (lf 1112522164304265398)) (node (node (lf 83572078723204) (lf 123157516910646) (lf 83572078723204) (lf 83572078723204)) (node (lf 1425580) (lf 1108015259832909832) (lf 1425580) (lf 1425580)) (lf 5839052823) (lf 3391789)) (node (node (lf 117110136283283) (lf 7896071238244798824472) (lf 117110136283283) (lf 117110136283283)) (node (lf 1564861) (lf 140750776483872) (lf 1564861) (lf 1564861)) (lf 14832738461) (lf 3473789)) (node (node (lf 10268885140) (lf 9298059832039456702516) (lf 10268885140) (lf 10268885140)) (node (lf 1630403) (lf 140753864851564) (lf 1630403) (lf 1630403)) (lf 128108541542600) (lf 900805692213452828))) (node (node (node (lf 1409359877) (lf 123155906297886) (lf 1409359877) (lf 1409359877)) (node (lf 22542605918217) (lf 1062958374113345606) (lf 22542605918217) (lf 22542605918217)) (lf 8707854109071898083468) (lf 25636487230)) (node (node (lf 42334217805837) (lf 116561923440716) (lf 42334217805837) (lf 42334217805837)) (node (lf 11363464594523139899412) (lf 135249459937294) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 794711) (lf 3547567)) (node (node (lf 1237015) (lf 918820090991149084) (lf 1237015) (lf 1237015)) (node (lf 1548349) (lf 1153012775078117412) (lf 1548349) (lf 1548349)) (lf 843877) (lf 10940039198)) (node (node (lf 85837127663781805736280076) (lf 138004279656456) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 8412670170696942895236) (lf 130307900154029) (lf 864785690951942188))) (node (node (node (lf 11074183301) (lf 105564659515436) (lf 11074183301) (lf 11074183301)) (node (lf 11068532865973856059404) (lf 134156257550444) (lf 11068532865973856059404) (lf 11068532865973856059404)) (lf 62127843418185) (lf 3383707)) (node (node (lf 1171471) (lf 6420169582758764707864) (lf 1171471) (lf 1171471)) (node (lf 100617327796375) (lf 1044949472692011028) (lf 100617327796375) (lf 100617327796375)) (lf 1810635) (lf 3539279)) (node (node (lf 118207768879239) (lf 7896026205547059920926) (lf 118207768879239) (lf 118207768879239)) (node (lf 12685058205) (lf 1108016361357819942) (lf 12685058205) (lf 12685058205)) (lf 8929278100447367282850) (lf 12886237248)) (node (node (lf 999903581552459926) (lf 138004279754772) (lf 999903581552459926) (lf 999903581552459926)) (lf 4899528713) (lf 131407344877742) (lf 1135017065582231619))) (node (node (node (lf 10134610055) (lf 11677859886) (lf 10134610055) (lf 10134610055)) (node (lf 61026049777679) (lf 127552475889672) (lf 61026049777679) (lf 61026049777679)) (lf 5704818709) (lf 3490077)) (node (node (lf 12013723795) (lf 6641602569237720039448) (lf 12013723795) (lf 12013723795)) (node (lf 532535) (lf 747687700647411744) (lf 532535) (lf 532535)) (lf 8389402717) (lf 3514795)) (node (node (lf 13745439023113) (lf 900825483422728232) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953575599) (lf 134155989467206) (lf 12953575599) (lf 12953575599)) (lf 1892455) (lf 15033983072)) (node (node (lf 303139) (lf 130852286480416) (lf 303139) (lf 303139)) (lf 936859236700815496) (lf 139104664576181) (lf 105563317338136)))) (node (node (node (node (lf 1335429) (lf 10469900316) (lf 1335429) (lf 1335429)) (node (lf 88858040197222780681601030) (lf 138004279902246) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 121510062301381) (lf 2072701)) (node (node (lf 109961364447364) (lf 112163071557696) (lf 109961364447364) (lf 109961364447364)) (node (lf 1466419) (lf 135249325719564) (lf 1466419) (lf 1466419)) (lf 135804116164759) (lf 3457327)) (node (node (lf 99516071190661) (lf 7896125281440327368728) (lf 99516071190661) (lf 99516071190661)) (node (lf 2056381) (lf 140751447654432) (lf 2056381) (lf 2056381)) (lf 14967038111) (lf 3383707)) (node (node (lf 1269787) (lf 8265096213702441074752) (lf 1269787) (lf 1269787)) (lf 55531042086981) (lf 16040960235) (lf 963856087936163868))) (node (node (node (lf 2483134469) (lf 12080021544) (lf 2483134469) (lf 2483134469)) (node (lf 3154485291) (lf 1062963871671484496) (lf 3154485291) (lf 3154485291)) (lf 7449665551) (lf 17249042624)) (node (node (lf 112710479093899) (lf 138552156323916) (lf 112710479093899) (lf 112710479093899)) (node (lf 103915996881045) (lf 8781587005880947834894) (lf 103915996881045) (lf 103915996881045)) (lf 794709) (lf 3293509)) (node (node (lf 47832447049751) (lf 7822203199355556839452) (lf 47832447049751) (lf 47832447049751)) (node (lf 8389140541) (lf 1098992669294198820) (lf 8389140541) (lf 8389140541)) (lf 1990885) (lf 1597480)) (node (node (lf 990895282651873428) (lf 138005219180552) (lf 990895282651873428) (lf 990895282651873428)) (lf 98531217821732469624815622) (lf 1135037413930598604) (lf 1135006070465912884))) (node (node (node (lf 1006706695) (lf 117659287601196) (lf 1006706695) (lf 1006706695)) (node (lf 11611234445) (lf 135255903395950) (lf 11611234445) (lf 11611234445)) (lf 15034097868) (lf 3293449)) (node (node (lf 96217938911367) (lf 6641539518842936737816) (lf 96217938911367) (lf 96217938911367)) (node (lf 135802505322663) (lf 127553415413782) (lf 135802505322663) (lf 135802505322663)) (lf 1827019) (lf 3277145)) (node (node (lf 118209782145171) (lf 9298059819944828796958) (lf 118209782145171) (lf 118209782145171)) (node (lf 16980091037) (lf 1098987173883461700) (lf 16980091037) (lf 16980091037)) (lf 6778560549) (lf 13422362691)) (node (node (lf 35736342749213) (lf 138004279771158) (lf 35736342749213) (lf 35736342749213)) (lf 5436416009) (lf 62129856946257) (lf 112163273179212))) (node (node (node (lf 13355901063) (lf 109963242962996) (lf 13355901063) (lf 13355901063)) (node (lf 11142328850567594819598) (lf 1044925282630533128) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 134704470319253) (lf 3473695)) (node (node (lf 29139004497941) (lf 7895981166252251250712) (lf 29139004497941) (lf 29139004497941)) (node (lf 4362510361) (lf 936839987327189024) (lf 4362510361) (lf 4362510361)) (lf 6241820701) (lf 3375473)) (node (node (lf 1677910025) (lf 1135023662652096552) (lf 1677910025) (lf 1677910025)) (node (lf 12819226783) (lf 134155989549136) (lf 12819226783) (lf 12819226783)) (lf 16040927463) (lf 16912769148)) (node (node (lf 1400995) (lf 16510050336) (lf 1400995) (lf 1400995)) (lf 630859) (lf 1135041812513980628) (lf 117657945423896)))) (node (node (node (node (lf 1335431) (lf 95668115193886) (lf 1335431) (lf 1335431)) (node (lf 100617059360903) (lf 1130534359494672422) (lf 100617059360903) (lf 100617059360903)) (lf 130306155323533) (lf 1711436585126035516)) (node (node (lf 11476770955) (lf 12885819456) (lf 11476770955) (lf 11476770955)) (node (lf 16308936883) (lf 1044949472155140108) (lf 16308936883) (lf 16308936883)) (lf 999917328870719638) (lf 3391803)) (node (node (lf 117108525670533) (lf 954846691403137048) (lf 117108525670533) (lf 117108525670533)) (node (lf 2056383) (lf 17181769760) (lf 2056383) (lf 2056383)) (lf 1585320401323032608) (lf 3506559)) (node (node (lf 1286299) (lf 9298122893429356281928) (lf 1286299) (lf 1286299)) (lf 97926681115943859833552900) (lf 1941613) (lf 864777994370547742))) (node (node (node (lf 4630814725) (lf 14227767336) (lf 4630814725) (lf 4630814725)) (node (lf 11745452171) (lf 130857454231662) (lf 11745452171) (lf 11745452171)) (lf 1504262754050555918) (lf 3195139)) (node (node (lf 112711552835717) (lf 138552693194836) (lf 112711552835717) (lf 112711552835717)) (node (lf 1098981675319574692) (lf 1099009160492466190) (lf 1098981675319574692) (lf 1098981675319574692)) (lf 794697) (lf 3260743)) (node (node (lf 84023517546408279848181766) (lf 918821190502776862) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 4094009373) (lf 1108015261711958052) (lf 4094009373) (lf 4094009373)) (lf 1990887) (lf 13087637548)) (node (node (lf 18144022421519) (lf 1062934733606715404) (lf 18144022421519) (lf 18144022421519)) (lf 1035937878814244998) (lf 9298226494919463764140) (lf 105560633008192))) (node (node (node (lf 2617368583) (lf 98967723868206) (lf 2617368583) (lf 2617368583)) (node (lf 15906218149) (lf 17181884571) (lf 15906218149) (lf 15906218149)) (lf 14430150867) (lf 3522835)) (node (node (lf 95668115988618) (lf 774702701744554008) (lf 95668115988618) (lf 95668115988618)) (node (lf 1107989974220161174) (lf 1044943975268007958) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 2056403) (lf 3473755)) (node (node (lf 118209782145159) (lf 1135001672419213352) (lf 118209782145159) (lf 118209782145159)) (node (lf 532543) (lf 1071984267817238596) (lf 532543) (lf 532543)) (lf 15638241445) (lf 13691805772)) (node (node (lf 53330676293663) (lf 107762541953056) (lf 53330676293663) (lf 53330676293663)) (lf 128107132035271) (lf 202317723697232) (lf 1135024762163740739))) (node (node (node (lf 9740061028098481635332) (lf 123157382692916) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 11745419407) (lf 1044926382142177288) (lf 11745419407) (lf 11745419407)) (lf 1098999269653364932) (lf 3195173)) (node (node (lf 83418980840616371656237074) (lf 783709905562746904) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 532521) (lf 936856480001851424) (lf 532521) (lf 532521)) (lf 15101305045) (lf 3539315)) (node (node (lf 204821) (lf 900815590502498350) (lf 204821) (lf 204821)) (node (lf 17248559295) (lf 134156258181228) (lf 17248559295) (lf 17248559295)) (lf 16577847527) (lf 819738699561877528)) (node (node (lf 88253503491431971867082756) (lf 747687708499165220) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 1679437) (lf 9298262528114529304756) (lf 86871887822876)))) (node (node (node (node (lf 1597579) (lf 109961766567966) (lf 1597579) (lf 1597579)) (node (lf 1035923583015338118) (lf 1062957274601717828) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 8117504253868195217548) (lf 9445872513899808129212)) (node (node (lf 13624500363) (lf 117661166649416) (lf 13624500363) (lf 13624500363)) (node (lf 1482805) (lf 1108016359612989452) (lf 1482805) (lf 1482805)) (lf 9076798001593970114710) (lf 3375425)) (node (node (lf 7822230220957885309074) (lf 1134990677303492632) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1400987) (lf 140753461166112) (lf 1400987) (lf 1400987)) (lf 140752589668572) (lf 13087473688)) (node (node (lf 1286173) (lf 738675560167014408) (lf 1286173) (lf 1286173)) (lf 117111747289221) (lf 62129722466349) (lf 963857187447791646))) (node (node (node (lf 13221568645) (lf 16912449576) (lf 13221568645) (lf 13221568645)) (node (lf 59926403964965) (lf 17181769883) (lf 59926403964965) (lf 59926403964965)) (lf 7583965261) (lf 3449251)) (node (node (lf 918828891447050372) (lf 15033303136) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1499191) (lf 135249862590484) (lf 1499191) (lf 1499191)) (lf 761931) (lf 3457357)) (node (node (lf 87421443301511) (lf 7379481342685233922078) (lf 87421443301511) (lf 87421443301511)) (node (lf 12953559213) (lf 1062977066549215270) (lf 12953559213) (lf 12953559213)) (lf 1925315) (lf 12080930868)) (node (node (lf 105014031999119) (lf 1071941932995690510) (lf 105014031999119) (lf 105014031999119)) (lf 4899528773) (lf 7584210991) (lf 954873077803057219))) (node (node (node (lf 9597689991) (lf 112161863598126) (lf 9597689991) (lf 9597689991)) (node (lf 130303739076749) (lf 738665108095631368) (lf 130303739076749) (lf 130303739076749)) (lf 8929188018558074372242) (lf 3277079)) (node (node (lf 82814444134824463330082835) (lf 954846689523728408) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 3691421737) (lf 1108015260772433942) (lf 3691421737) (lf 3691421737)) (lf 9224371956932425629850) (lf 3375457)) (node (node (lf 7896026202252887867526) (lf 954863182198259752) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 4228243487) (lf 1044949476047454278) (lf 4228243487) (lf 4228243487)) (lf 16443547845) (lf 14362001475)) (node (node (lf 53330676293657) (lf 15570526240) (lf 53330676293657) (lf 53330676293657)) (lf 114912455598217) (lf 16443662515) (lf 94568200896536))) (node (node (node (lf 9740205152083657170950) (lf 109963377180726) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 96218744414351) (lf 1044949471886704648) (lf 96218744414351) (lf 96218744414351)) (lf 9003002017000365523092) (lf 3162407)) (node (node (lf 99516071190675) (lf 810731503327019032) (lf 99516071190675) (lf 99516071190675)) (node (lf 499755) (lf 936857579513495584) (lf 499755) (lf 499755)) (lf 14832804045) (lf 3219847)) (node (node (lf 204809) (lf 7527172400960118521908) (lf 204809) (lf 204809)) (node (lf 581699) (lf 16510779624) (lf 581699) (lf 581699)) (lf 16577781927) (lf 963853888912908312)) (node (node (lf 88255274414894044026257412) (lf 138004279885860) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 59928551661581) (lf 135805928259798) (lf 98966515908636))))))
set_option maxRecDepth 524288 in
private def p21811 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x137a672c1490315338e16482cf064933862a88cd4844307b41104cdf8ae633761e98cb499b71804297858499b315442c240818b1e16ca03fcba90649000603f80010101335e1be802b072917262b785c899ab15c42c24cd38bb618642f74c6f84720c92355cc6f0d552cbe2a98cce965b2cbc5964bf197e21612668c5db0bfd333e2ba858498eb07a42b68212966307a40b682c518ea01fa597cb31165e33362b88c42849f096412783248dbb1b74342449d8a7a17ba24dc49b099a1272665c0711849332622b8498976f176c2af85468d6f0e145db413186fe0ebc098865f0d6d193e03e82db8dba193a16cc2d906220b6a663c039192d33162f782970be5330e006800902b11bb60f48229042231cc03e465f8dda197a15ec06b076d0aee15e83090575330627b8cbf8a161472604c071181132f60a1850f093132ee086850308f532e622585f8996f0f7465ac5550b05058601c8087002602fa0aec161002a0572659ca6704562ba25dfc1eb008608022fcc4f70a3917ce2fc852f0be516e600d80af177d16d62dc852d0b6932c638386898dea1a22657c62f0a451a2e3858bcf0d4e1a2a656c22f04d932ae23684de9953176c2f84ca78bb6157c2f84ca589f618ba651c36b05a53286070815a993f14ac64ec52d0b8d324e35e87050d851a1e649868683f7079c017824103f5326e04a80d4993302540684c97812a02fa302c6090c61180e30185370c0932562d6862c99271c143884c8f820a323a111c57f0445324606a8233012a0982292c38509ee13e41d445238a4a130c291469b860a1a9c34d4c8f8a062e4a646c6010bfe0b4424b41b1832e06c2645c3670b8d3226286851c990f06740cb80bc990b02540694c8383de08cc0104c818fb61f640e887f098ff15ec2e44c7d8af2171263dc28518cd31e61bf805d075d31de149832498eb084c639c6470c9131c603d86778cee31be37f864a8d671acc37e864898db1fe40e8881298d7225c40781cf105131a62a3860b0bc2137a633c7f91062073c40946af8ade16120ffc1e70d5e07fa1c9c37d0725319637e86b298c7079c0fd4c6183421fe262fc7db039e1f9a62ec3350c25177630585dc98b7094419245dd8bba137a62cc5ed0c39315e1f784e5080503160a1850f03950306060800b01892ee61b68bb898ab13fc1cc841e86b7064c1ad81290371314e0c9835f019606ea628c5e90bca151a627c3390b42185a626c51706ea187e37286e70d45071e0cc81c6824b13c42cd86f0823f141430f408f823e0034092408d811e00240464c4b80920e8a31cc64b0c6f001c31c86368813026420480be877701bc1dd4c498a2e189c5ce86de87770e1c249857d077511c61eb858a88d711ac23884de988f15d41104c4583da15d410f427f813609fc0684c438aa6161214dc29b0649310627f8422987f0a4c16a4c3d870a07ac02580209877115c26f4c3987a619f261bc55b08320ea232cc6ff0cb130d62b1804b074930ce37f867698630f5c33ec573185d18f631e867c81430674050427584ea09c419246cf8dda1b3a1dac387076930be1c383b6984b0e1c6174bb5855615842ef85f68cd73094335466f8c8219ba362cbb50d8930be2c083b6985b15fc1104c2b81c20562614c44b0a39199e27e8666984f0d2c0d74c258e1e1b7a611c117020a0082610c1010222008260fc53d0be106be28181ae983b13fc23c4c1b8afa30661c383ba982f301428b4c15870e16041dd4c03832e300a609c1ed0b02088a608c4f90896107a600c1971801196e376865a981f176c2f74c0d8c12187a605c6ff0d5530262c08220980f198c37046418c821b12602c7030dc118fe31f86ca97f7065c5fd4c038a0e30061a081b08d5f1abc36e867a97ff14142124b978a0e2e5a5fdc50917f52ff60cc819d01a52fee1a781b097f30cd430a4bf788962fd445145cd86c617325fac43b0b951c365ce86248ba71c342e94bf38aee17122c6c52b0c01162e2c5852b0b192fc6295852d0b892fbe321870897db15dc300470d8e1a1c3c3774beb979a16743838be98ba61bce32086f2979b0cdc5e64be78c4a18d65ce87008b9716f42e5863497cb1c443818be386662ef25f0c32b17352f7e18c828297bb02d40d84bdb83de07c41924bd9865a2e6e2de8b9a97af0fcc26f4bd58c120d342d6862097a71a84331c7050cc5072606781c88d271c143494bd187120e2c26f4bcf8b3a091a5e6c4f50b3a185a5e5c293179308c41a28324978f064427a81a4978b1c0c3504bc3868e042c5c94bc18196207a5dfc1b1035a0d1c0904bbd89ea18525ddc11303192ee60cc8141038d2ede2af83a68d4b19d4323c6fd0cfd173631385cb8e1a191c37785d481b3172c29a85cc81af035c00980d88c8b191435246918c8a1a42375c6470e1a18d62de86228a5318d43758528976b1bd438a4bb3828a062a5d8c62704da2ebe38a868f8dea1a3a5d6c5bd0c4d2eae2e0862697530d9c3174ba781c200825d2c19903912e8e22b847a8de3174c30b86f10e071c143814ba18e1e19aa5cfc7170ce31b9c3384b9d8e1e1c3225fc70d0e2a191c32087010d8a185c25f843497370d5c313837517331c34387869e972f065c05c8667869606c2321c6430ccd2e562228516835f065c08681ae9727065c0d74b91832213a419681dd03492e3e2ca831f09bd) (ReplayFast.packedGroup 6 0x1c54e803901120f642168b72800f04c45a28c09057e018c4a38acd07222ad4049802d0cb60f641dc8089011a120c01f803d02ca05245ae8b3715be0df40f3805501ba001c09a465b87222ad45b9865b02630e4455a8b7902620f8c1ed89608dcf09541024131826201846a88089007a2cdc112883282632de456f86e7128e2b340b480dd1aa20e4455a856d090e04c40db8b1898c32a745668b19035631824b0c96116d5354e01e82009aa32de41de8d5116ba0efc5b585730b0e154c5c24d51877a0e4455a85550dba1b940328b831a4710bc5b549478076251c56f8cf380c20604043496188562dca4a3cb19024e00ec1c88ab5036e25845b98cf316d6126c2438b7907c634ac5a282d9058a251c691845099e725845b9803b00ca35524b0c96116f1331e03283db011125861c88ab508561b9e5b586a980ca33ca33cc42b16d5196e5a28b8f085a2e0a1c8c05f07222d7436e8b7887230e4433c8b3716f2017c01e80870d520ef41c683db07c6155c5b58b73040a081c12a829f153a10841fd865b159a060456f849b090e22a232dc03102ca119c36a865b0d591aa61c8805f011200f459b8679844a2de46228b448723017c3548acd16f231145a286dd16ba00d42338391001600f401c8b37153a153c373808d02ca0a940fe86790cb7196c6a980fa8dcf017c1de83db072a35445b5439180be02241de83908dbb00fc1f080888d53017c01d8089077a0e445ae83e116f10e4602f86e716f231145a2808907b60f8c5b586dd012a15ec3548391159a060456f849b090e0b641628960872300d42338391072a0fdc2a78cc704aa2cda36ec6dd16e535561ec80889aa7068458c4d518af61aa26a0c10b068e141c5c946dd88760e3454e842788420fec41a4121806e0e540fe84610241108621084c7084d1b5601a8d408af715b402e86470dba0842140c2810af5016e02d86d49a9f0a4c15a4d4d8afe087a11cc2390a8d352e30d85f29a9311d41d44d478a6a16ba6a2c4cd08f1350e2b78cd89a83119c1c84d3f8a921aba462c1a1118934f6131828a9a7700e40434d3989ee11e269bc4b9094e1fba69ac4f9083934ce08380ea91a306dc4684d3186822e4a697c369038534b614a80ea9a57018c0444d298ae2334220fc47909aa107a693c4cf0a392e3e0318b8e9a4b0e941d1855f08f5348e28681c49a3f11d435b4cf780ca0ed265ac56f196933be1f980a0800f197c0034c8d87f60e4a62cc5510b05315e030808897bb0db45e7c50d174906b627e81ac976f13e42904b8f84f215ee2bd821e8e1f196c00343b98b020ee2382c57f191904c602d81308ddb014437646ff80ba33ba37cc60d171d1bde19c8bce8deb0e1468f46e780be021a372c56f0b0d1b6e1c28bb68db3017467b46d78c123162369c43d18ad06960c881a48377064c0dd46a78a0e2f720fcc1e703f107de0f381f683fb079c0fe41a78322069a0d1c19103450e461be8390872f0df41cb41bd832606f20dcc193037108560f48214841f07a410743af86fe0eba108c1e9042107261b781c881bf1a9c06f46698d4e19a234bc6e70d2d18ee373863a8d831b9c372469d8dce1b02328c69d0ca11afe37a86be8caf1c1432b46558e0a195235ec7050d791a6638786988ce71be433946538dfe194a2ecc6f70bb1130636d84c08da31b5c26046998da2130234bc6d90981195e36984c0860b1a6418246558d2e0c1206fc65701bd18ee32a80de800f18ec0034ced832e33b2690c4fd191131d602e8c74857b0e1c15e41fb8a9a07ea062c1990189047e304811e98970e146254c37870a30da13fc06904fd199e0cb866681d7066c075423b83de08ea10fc1ed043d08760f6821c87eb0e241fa41ab832e06aa0d6c197035906ce0cb81b2841307ac104420783d6081a101c1eb040508160f58204843707b410d43a3870a0e8a1d4c3850751165630685948c3b182430e43b9870e0ee214ec1f10539117e1c5845e840307ac10041c5833207120e5c1990395070e0cc81c28c4318243104bbd86762ef21d2c38507490e861c283a0985b01b46164cff8afa33fa622c0691889304e0388c12986b0e1461a4bd58a0a2f5268fc4130749347618c831305a9346e22b84949a3304e40104d17855a0c9268ac0651831343e26083051a1e1b62689c579185d3446031808697970dac5e54d0f8dce1a62090c29f0241343626284949a170fcc2114d0980be021c00580d4985b07b41688c2c8b73141c2dc46d586fe1b5260ac071182932ae07284de88e711cc6554d0783d2099c108439586fa0e52109c1e90425334e1a48324844701b40f682d104451bee2ac8cd28dab121c1d746cb89821b2c37d86d49a0b01040104d038132137a680c59109bd1246355807c891712442454cff870e01bc24983b899fb15cc1dbc38700ca0eda67dc3bd0b151bf600d80da8cff19fc37e864900ed1a56387869506092cc61148b308b1315c42c4852f0c012fc62b78bf099df121c6774cf98aa20202677c37f045215b46778cf7858a31d267ac5db0c0133ce1c3857307b60eda604c1ed181133c60c0808a988f07b462344818076021a23ec47d098a12021d3c385074d33be35c83ae99db140c0d64ceb89aa33a62678494996b0f8465a465d8dfa1972622c2771889339e29c853b00411b7613180d48d731b7435c448b8916)) (q (ReplayFast.packedGroup 6 0x9ee098836b01b10786003818b02ca361c5668007150e2ad4027852716ba00ac03d864d0ce61924323864b181607dc6be8b450262038458c8b851b22362c6c28b891b1a07840da827b06e20afc109856716f2171c2a98d8f8a7a17d26c6c1f7033e363c0914371826209ec1b84b898a2218cc5c44d878262361c1b380d882b307dc0708acd000e2a1c55a804f0a4e2d74015807b0c9231946be8b4502b20574037848316d615b41d74d8b9b222b340038a87156a013c2938b5d005601ec3258c331b1a07da6c3c007150e2c640bc8373159a2ad4027852716ba00ac03d864d0ce6192c6198c0b03ee361c6c580e10a2207940cf8b851b2236146c781231b1b0a7c6c64d8f800e2a1c2938b5d00562b3455a804f00f6192c6058393186607dc0238041166e2a740538c629b17001c5438b1902f21f746c38007150e2b3455a804f0a4e2d74015807b0c96302c5c28d91072a363c6c54d918a4e2d740fb854f1ad22cda6c7c007150e149c5ae802b159a2ad4027807b0c962e1461981f7095e0b8c43b8d8d83fa0acc59b4d8b895e128c44381491171361e58c8d7d168a2ad456f82d903860b140db881a959b001c5438527079a2d72397cd7d168a001c1148a868a4f2de455a872f07ba149a397c5550dca04c233cc0430409149e33c8b7283ef2b340038a8702e635f45a28229004e2ad402781f700ee192432385270422098c1434527956a001c543804f1afa2d145668027045205cc3978b7300ee192c6058527079e362c5bc8007150e2b3455a81730e5e2dcc2158b6b07a606343f4472f959a001c54381731afa2d141148027156a013c03b872f166e35b60988d8716f131862b1804b04091cbe3258c33000e2a1c0138131054a07f45bc854f0ade35b233ec377064907de33e8acd000e2a1c0b98d7d168a08a40138ab5009e08f419f80770c9630cc0fb8b3704aa318233ec67d0a4e2b340038a8702e635f45a280270e5e34f437641f7854a07da397c67d0a9204c41de86e516f119f65bc8d8d16e62b340038a871afa2d141148027156a1cbc32486470516098c33e472f800e2a1c027872e8cfb35f45a28007150e08a455a804f0422083c2b682c516d62b7c1eb867c9b1b001c54383cf1afa2d140038a8704522b340138ab5009e05cc03b864b16f204c42b78c0b08562dac6a88cdd16b9348e2b18d229b1735445ae41218a9e04826c4c50f1749361e2ab86ae9b0b001c543802b08c20f341ca4d838bbe0a7233cc3d30cf1196e2b1804b0cb5247621e891c9b0301141d14d7f8ac6012c1d44d7d826209e46be40e581ca117a6bec0d9026135ee29e852d0be935de012807a9adf09dc1434d6b804a013c03d4d69808e0acc6b14d2380960e9a098c13116f11bd62aa83dd0de9347e02589469923012468f46f5808a1bd25c1c56916b929362aa8d768e5f001c543872f00ed19f6037867c8cff153c1c944278ae635aa098c58b084e2cdc33f83bd000e2a1c0988a9d004a35ec5268b8300f6192c60585691a462d722b4c54f1919109e67d84270ae615a2213c5570b0e109c33fcb7319f60f5c2b4cb6b170615a40038a8702622a740128d7b149a01ec324842f0c8e2ad46228b45107a170410844278cfe2d740988a9d149a10ec213467f99f6155c5268b830cfe32445b988331a470f4c2148b6a99230f742c3467f99f629345c1857316d610a45b983dd106509661f8859483cf0a4c16b4131800e2a1c0988023005235a459b41319ade35ec5268b83000e2a1c0988b450ad6079c324807d077a348c5b58573057a161c55a855704ce2cdc33f821083cf2e0c2b58d7b149a191c6b2821115be098c1338287156a095412c8067192104c60988b83188a2ad421781e69af7001c5438051009e2d146228ab49ae315ac1084d6f800e1cbc543467f800e2a1c014867e9a47001c5438d23078201145ae472f82f22c62098cb73170635bc5c18131170615ac526872f1631341616c8b31858a256a397c007150e05e439783c51ae22daa397c7dd0e5e1cb404a8007150e0144598800115be192403386470422098c068818d027234126b7cb45188a04c26aac56b00a2099c03d8c73042129365c18a4d16f200240038a871aaa35ba6b5c3d7057935566228ab5085e35545b54a4d970635ac54e8a4d1ae733ec5bc4d71800e2a1c66f847116ba0f2c5b94d6d996e2d72526c007150e35c45bc8d6d000e2a1c5268a4b1ae62b7c6b78d7980da251a6b9c00702da2a1a6b8c007150e00946b98b6b1ae22ad402780790c96194c5bc8007150e024c6bc8b37044e2d140388d55885a35526bcc573000e2a1c0128557040a08f405583f71aee2d741fd8b7307ae161a6bbc3d3074935d62c0821e9ae710bc55a8d7196f2001c5438c451adf08a45a24d6b800e2a1c6b58d6d84562cda691c007150e0ef41e283c11a4535ae5bc8d6984aa35626b3c035054a07f26b2c059058a084a6b1c561040d358626184989abf14ac1024d5d82262e8a6adc13d01d535662ab82049aaf133428e463d806e153c6a882a50d6218f40fe4d5598622dca6a8c4670729348e5b98b5d0aaa1bd24b0c48707860eba4a3c5750aae196e110821f040e2f2c10243918ac6081a0f3c47116d504c62168ab4800f04c45a28b8f17060e4455a80071a4504d601f83df0111001e0988b45171e2e0c0318391156a) (q (ReplayFast.packedGroup 6 0x7740ef87d89c2305340a980209c1f064427486569c1b115c23c45eb89ca10122f3c5e70bd6151a705c36d0a1e05540e34e098a6e14ac2fa4e0787da0f9c2b98c189bf70db40a081c29bdb143c0a181c49b9f143c0a181c6980f301c28b424b816a06ca122c24b05fe0912650c80303a2207244fcded113e32826cec34f0c39227e44f881f1b9e36744464db78a1236da6f9c5091be5331666282b49bef14246fb4ced821a33b26e9c3471ba5373e44f888d103e227c6fd8dce9c0b367c30b4e03821a11e2700c147031537ee1788dfa9bff167c6fec43f1b6137ee4378df989fa2f0a6fbc10b1be537d658c86249be70d3c5c94df1869e2fec20b811e9bdf032c2e1826c9bdb227c4464b99973218926f5c50b1bcb18bc28f4dcf900a073c446489f913e228a6e6c4fb1b9908762bf821c9b7f139c5fc4cd388ba03aa44fcdbf103e227c6694d8d86ce0a1a669cd8d068206bc45084af1139227e669881f1092227c6f2859d1b9d37a601d80889bcf36a45e64de5914a37861a1862b0acd227e43f85bd19a6207c6df889f1bc1378e1a18c0c9bc321246ed87110e0621746f08805068213f45c9810b10de0b7c4194de186ce2f34452834317d718ac1bd4bc18e22376a44fc81f19a621245f58bc1037a227a5f5c3630a162fac3158ddb114a1c442ce83390e06174c30b843b09c214725f5c51f0a4613f427d843b100a2fac45241bd86c606f26efc0690435377638a8da495632b6c0db8ab09bb70d8c3134dd9973a375e1af8baa9bab16ec09244bf8b7a12fc5d64dd3821606aa6e8c59b1b9711242e946918aba081221ac0cb04da1a4421a4dc38c5618746068d8f8ab2363c2d94dbf903e334c4518dbf0fd207544508dc31b9537363158c0c9b8713f41a088490b3a370c31588a49b9736fc669881f11461fa40ea88a10c9a0d0427e88491b9637344528dcf867236a43094dcd8c56303420b85229b97212444d8dcb114a18ac6b64dcb867213c46e4cda90c2d371e27886169b7f36fc40f4dc5867a0dea0dec12f0c522e7c0de4dc38b2e167460688a49b8315741014dbf8fd207344024dbd89ee2a1a6ddc7150de611142ea4db98ac215743104247845e091a6dbc34f181936d62ce8db0989f13c46274db3869e06ba6d8c3571b35085e10b8ca29b5f0d5c3124cd399a6207a6d6c3630c4936ae1b18be7177936a63808da7973a36961b18bac9b470a4c15c4da18ab60e9a6cfc6970e1136760eb88a0978b2f1430b4d9b8b7a174a6ccc72f0801365e27e86671726010405680fd004136562af83a499a7334c44681cf1942075c4028c2711422e5c27e889d0946227c2858d93889a14726c8c45901d5363645081d11009362e5fd850904ba3032669c2851146334c1b188a110ba07442df88050c4e2e5c38a889b0de611242ea4d8788ae125a669c33f19a6159c43f82e91065334e66988a306c62eb431588a50e2220146c2c703177935f608982b89ae716fc2e9468d8a5e1a326b6c44d0a4534fe2768bf89a7b1c0c3084cd3972e334a2e9c5d30c4d19be337843499a7226c14288a301b211344bb80d710ba10fc5e08aae9943207c0e987e8974f14345dc493f86c20d8c49f49778b7a25da5c4c3630c4a2e7c0dd46c58d8a10c25c2c3ef16e52e0e2ee85f496f303bc0d24b738c4e1b1421a4b6b89da1852202c3ef08092d7608c8b92968b18d430a4b378c6a2ad234ec69d0e2d2c6634b871695bf170c31449778b8625da566c4fd1a612ad61ae8624953b133423b4a878a16147a524c4f70a3d1b1e1ae8be717f11a4634886c691a315f41db472f8d3a1c2237ec56104051b261fa84de8d1b14f42d74677808e0802339c5570405193627e8c008b0f13f40d843b580de0ed22b3c36506f5149e02883c70ada01f435983ae88d3060465044658fc2032c3ed4371807a0812148c677000106a60208123032e06a426f428180ce2e9a0fbc56d042107962fa85ef0526334a0b6c6990d9211a20acc0e3053904c603386fd02c5001e5bc813102b207dc140806b19362a746b98007150e05b45a280510e5e35b459b802900f6192c60581e507ae0f4c5c18b72850304c413e815883ef2dac0fb813102b205b45a2856d1ae6001c5438d6d166e00a4028872f018e16ec524807b0c961924619864718c607f463a821106620a441ac822f0caa1a34136427b8ada00a4028807b0c9619246058c330c8e31941c9839518c607f463a8211075e0fbc229846506620a441ac822f1a1d07de5bc8d3f026107960358d1283c7155c2c341e18aae16120b6c069050105663978acd000e2a1c55a804f0a4e2d74015807b0c92191c6be8b451b0e056415f81e282b307840b681e502b22e940ac81f701c22b340038a87156a013c2938b5d005601ec32486471afa2d14098850f02be01bc5b5856d0422098c06c41e582da059458c827b159a001c5438ab5009e149c5ae802b00f61934339864b18162e146c8839503ee03846c28d8b1b1a12bc17381e484f72b340038a87156a013c2938b5d005601ec6c386490c8e35f45a281e39a7a083a0b6c007031635f45a28adf058a001c543816d03c22ad458c81c311a107860038a871afa2d140f08b1902f209ec0f18adf058a1f920f1c1e1000e2a1c58c817904f605643f281b51b0e2b3455a804f0a4e2d74015807b0c9a19cc5c482e703c5) (ReplayFast.packedGroup 6 0x26c11d4a3f873211f2519c11903652486281892084b308d412c4a2f8c8a0dd2513c36d06491b9e02186e693930d1c4e44a1f8b36371a508c10b068e06ca506c3471725282e1b08d7280b715b402d4a01832e38624fec0511c4916e600585b893ef0d845d549e388ae380a2f5c43d0bd5276e0ed8e1693ab0d346c5456986662de2017c02f0ad1065601a8d5081bf065406f463b832a18ea4e8c3371341106619d84188cff00dc33f41f780ba07da234c06108d127262818b5c937b0da45e746a7832e1a9a0e4c19903910ab61a081ae84bf157412f40e3855a038a348c55f0d2126e61a18dcc936f14246ce43b980e20ee24d4cb9d1b5926961b48dce934313cc70e499f8a1a147a4b0c4451b3524de0d88e15017d24865c981b1012a308a07cc1170365024e1a58d96805b024c01680f8825704ac0dc47a587de13ac26046b9974a227a358c32f16d5106627a81a6823f16b408f425f8086097c104440b8816106426f40e381c6360a090cc0b18660482348c0491a9119ee1f08cfc8ca300dc2a783948c9f0184070818102bd016e02d86b91ac910460e681d510190f1614f85f2863f275c1df89da862b00dc2a78c62861b0f7420840f381e605cc327867a81e7153c6b340f181e61f8c07887fe81e703d407987d884f3305c30b40d180861e92011c0a501a2008c348892119c20c342dd869104ae04b4004831f062a2ff413c430d9a86293a098c04b0259008e05280d1026203441e2855d025a095c02380230096080c6b789a51372013c50d89c5079a05fc03c86510d621b541fb85b5061a0c6c15c8619147d0f161e289a4924324844cf8225134115e62bc89a4924f18cc30e4921845608a44fb4579941a089c4fe43c584522832098c9a5045627f2068c1990af2034444f8131078a07b40318e2f184a38c2352c149030d0f162ba8c588263034413d858b0d49034613d85790336134c265819d01a21a941f1851d078a0894596851502fa04c21e2c4cb09a61474505851502fa066c0ce81318ec604c404180850ece0082068c57909a6132c068838707b20f1428e808502fa04c2068cb8f00c60344348892081a306740cc827701a124864dc8a23085e28da3d2c55d04be08122bcc9df0af21a444ea4579844a15e2352c9fd044a2832348c57519b115e64e9827b807a04b20c7cc5f0fb104c60cc8197190104b612b8690814b04b40528a2f026226a41f18a3282631e9426984d90262125c09680750f4a15e41f48a471a52292a098c12d0f4a15e45138a1f0d4a28042a783bd031e04c413d8a11185a292a098c6a502611e9609680a5145e0f5c51946a59466155c66a8a4a8af30294517812d07ba28ca096c12d1c461a944de806b00be15e2352ce23025a1a944e8806100de15e2352c1270d4a284418a831b0332278c0db82d3058a206a352ce23025a01c40318579944e0f1c4d4412d94660294517812d135230c4513819913c60f1c44f427985060a1a096c4dd099604b436e8425089904b601c8088814b02940968cdf146504b613c812c878b066c0ce81ed00e20082108c039017904c61158a00814b10ec26584dd083a287c13c89bd0262280405289b70422321c11e803913520f2c027822b0a9e00dc1d7cc7118c509e60988a01014a26dc21d84dd099606740cc8211047a0ebc035827901a2287c20e826304fa09dc01b854f190e290c50880390ad626a411380510d4a318a1d7c199075e09f406b43af944e10a45214279814a26dc022806b19ce3374519421189ba065c265819d018202ec022841c826302944db8043032e067412a80ba825b35ac4de40a584f226f410880a512c22842052c579135208a409881eb0af226a413c89bd0876137426580a30846066c0cb819d014a30f450f83fb0f4a249c0108047078a278a052c02500a201ec3248c650c8e192c0f484dd0996028c2118197033201ac0338a2713a20dfc2b68c75075e04bc09689371242029431b4131826228ca4b0c2771c7504c613c89bd0262311450841319402272450f82110af226a41138130842315e41e789a8826315e44d48051004a09e44de819900f619243238c651c4206641e98a270ada31d44b083af04220afc4e8848304c604c24e4c5791352009413c89bd079615a43588c450ca22844028822700f515e613c8e37137909e613c89a9085a10ac5218a270af2019461783db14650f160d089c884f30f1464682791aea35ae2158a26878b284471e83c4991b10b452143c5991a0f141e58a271466337c50f4c8d885a290c0128d6b0c96302c2158a27146615e466e8585143e15246464e3d9466089c5008557085a1abc5214e3b833a066403480da9c73209c0e6880c9c6f017c5fe4e3589ea0cec30b4d7580e235d2387cab5173e0d6a07cc70f01f11bfe1e386fe9c67065c0cc87250e56073c3a54e3194360efc51143a58ab600fc1ef83a48b93163c2e44e2f833606741c2803f004138b644d8805014e212247ec173054a23f2715c1490311307e60f85b09c532e546d386de8d4b1a941084e278ec212843ae44118ab60e9620883a49c4b08a40bf807c99cf066c0ce8ce685230a440fd4e238332388644f89e29c3f1aac03d46d78a020d2436b465b8b0201c432d4e1d814e069a70dc55b0ab211da70cc503013a025426f830f0361385e2748b789c2b2fec0208df29c27)))) (q (q (ReplayFast.packedGroup 6 0x3b4619c86148187004c00480c29ab703fc6ad4ecf8abe0ea25f7cbef189d3b361aa812a9d971a446404ec98b02151a763c5091be60acc7604b5d88362d72762cc2d09293b0e1968c4c9d830d243104ebf86220c1c15b4ebd86ae313275dc5090c413ae61ab8c489d6f026c1924eb589ce13a44084eb3958e068454b44118a221042699c4b71d65116622c8d329d6712e43f44eb183b61c92513c199144d339e6738b92893f0e2c2a185390c02127a0d3c32d034d390e1978e429ab711746ad4eaf896e1e22756c4e509c6229a49bc1491c2d16de2848bfb012a24da24ec559093a16da4c6cc630a6e17ba483c5530aae0ada482c907120a12a44c64907896212844834eab86ae2512208c4110fb6076c3fb4411882207443ec47cb89ca138c3e54a618692179c31042978fba07544094295852a0c7414b8a609a670a546994d5b852a356a418c83103ba1fe2662c691056d2d762ad8b5c964b0d146624935926a0bdc1738932925b0cb4195832f1259245625c891494ef019401e8088922b129c257891494df29bc112822b14ed29be592822914dd3aa625c84b711b5384e709880303b61f9a753c55f0bdd3a9625384af1319328665081dd03ae1fda617cbdb185e0c92751c4af096e2272750c4af116128be29b852b0bdd234e25c84af11a525161978a2f1b0519ae28b866b037524d649a82e91289393672681d503be2072726c7db03ae1f9a2edc2b90bb633f67268cfc9d3f0cac1978854949f004c5274bd393a22f4c50646878a8614c42fa4247848e1a1c4fb4665814e167c3324e559caa1c5273ac4cb1cea008a74ec50118a2187274dc59f014e091264ec6af0ade327274cc9f70c6a287a5dfcbbf0cee06aa74bc2c904e93a560d785f493c7140c4f140f3805603ca165c0b3021206aa073c2cb01cd393e0058e4e9d27002c00480d2949700f4043429d97a2292c26f40e781ce178c14e4e91818e37ea5d7c5bd170909ae5d7826a9d1f2cdc69f4e8d828e017c0c54c8d8a1e3232612c34b18490ca61948b9a81f3140c1a580b301f118a61ae86289b1b36341bd4e8b81462fea309c59d0c253a2619483749d0f33d42ed8e6e98d315f46344e8589e22fe2723c3631c8e189208fc34d023d3a0e37985d49cff13fc2128e7f08453a0600d801501a939fe1cc84508bbf177c2f8411d8082047273ec451161d39ee6e78602826f006c00680bc82671c3434f4005826e00140994e79866a287a73bc29905ad1bb61e3856d0dd939d62cb8de29c7715cc2a349a186da38ea332c2470cca2682134c5db1c121802105c20b04d1307e2ac8c1e8603155c103426f84e23472135c26f060209aa739cbe717c513be2a985850a6e17c207ac33309de03d40d24e7180760472737c52b0be10e4602583909cdb154c2f84e6b87b2125a734c04300820ad2733c34906f539961ab8bac8abb0d242ae86209cc7004c00480be9cc3007c00880ba9cbf0d8c0dc4dc7869217b42808620983b0d8c0dd411b873e046c60e40cf86de033a386c3570e1919e61a38678819f371c06780610385394e729803d056919e608586791ba5397611b80af19dd396e1978b9a9cb3115c72bc3991839395637985d094670d1c51981190cf1394e15a8e4d040931be3068c6e9ca3115c27f839908ed054629a85b0829705440a58020971f182c5c74c3b89fe30ea727c00901a9092e28383470495308e2ed858d0bdd283619583748b7327241a381970a0e350435385b91846283233cce4d0cf20ad2726c2b50ac20ae2513c293144d157615b855d18c5392e19c8b6a9c93133c24b4e478e2e19c40954e45973a27da721c35706e939065ce8adf86c22b7a71fc50f039538f61fc867e84db0d842df826c883b13fc20e4e3b8a1e05540e54e378b7e2c7231cc63900f938c626b84c908f138be3198c0c9c4b14245fd825d0c41388e0a282169c4314e429f85c49c3b0da41bd4cdb8ae2336a5e3c33b178d38662de8b1e9c2f0a4c16946438146190a6e6c1c700ce2e9208ac345022a02cc0d54dc7810e34ec01d81aa99872e7455a4b9f8b862c72573ccc300c2021a530c45f09bd04be1b18ab5025e2e7a52fca5f045608a45734a5f94c2089452f4d9d95e208a45334d9b85520c92593c6710e2e2b7a53cca7904562c9a321c6430831057e030815e9b2f018c6a64d8b80c60882517ca2f0e1528ce2818a3298270dd434f8b9d15bd087610e8c13043601b424d41a381da068a6c1c32f0c29181630289f48347028c0d14d738286061a51fc5ed147d35be262849681f7017c033818481ef051c1d9849a800703ec00180f6973f2e7c0dc4d6b898a13542124d678c1a08d41924d198d3e0dd209fc13f1a31354602f8088984b02e46124d498b2e184a62bc18d18ae061a65dc4571975345627a833b1a2a0692638c0cf18e1092e08a824a9a8707cc15a4d1597de2ef2332c6890cc9087e036821e99fb17bc15c4ce7820604540104ce197a60dd2521c4ff1485337600f80d2991b38440e34c8186320c2c15b4c71819a0082631c2b70572317e0238204985f0a540104c258a0e06ca611c10300412ff65c98bfd036108e65ed82390649305e0218d5897fb010405f4bab83622e4c0208c96971f0a5c1924b79838e2e9403380d496bb01141d44a4f8036057a525c5e10a8d291e1f68d1507c9290e1cc841c8477) (q (ReplayFast.packedGroup 6 0x1dcc3d48b868f5717bc15c852308761db439583630b7a174c2cb89b91e1517be15c852313b22f4215cc9d9070e0e1431582b909f22fdc64483e519b90ae631589d90a7e14c41c38543070a16bc3d583e50f8a1f243de82b90b36227c64484f70bde2dda3d5c62b0a7e14c42d787ab15ea2fbc05247ab8c5631a23d4c7a90f9e16843d547a98b3616743d44cdd8f92227c15c4c698a7e14c42d78a3517df3c2c3b64bd188961d42583c50b092d1e4e1b48d88882b14fc29884150f252aa639281cf0e552a9627e851e94330dbc6e749d9802200641de8089070a0e1c4ec8a1914a70f1c1e68b4c93d70efc53d41ff806e07fa4ecc5310a720ef41c389eb077e27624f5c5310a720ef41c2858314f527662c18a7c8f2713ec2d742b98eba183c29f85310572276427c84fd0b5e1e343c9859b087e2c2a4ecc2b913d614fc29c8c890b8a294c29f85390b8a0e1c581842d13b22a8a529c42b0852276455249eb8a3a142c5298b0c93b3006466e431f88522c1215cc2b90ea2183c3ae82b9063e14fc29c844b13b21e343e784fd13d617142de89e893b3183c3ae82b9063e112c29f85310b5e27642cd876c93d714fc29c85c5070e00641c4838b003e2bd426f8b07163e143421780d31551276658d89e515e90c7e29f853100220e1400f819713ae1e2418f844b017a1e342d789b107fe029218fc4d30a62150c2fc85ef13d50ae61c3838513b20c7c15c49d99432278215cc9d915ea0e1c50c82b895eb0e241c585190a36137a4ecc9d9070e0efc58349d993b20e1c1c283c315e91d763ae838514322be43ae83bf0eba28641c38b0094330ef429c85310b05268e5f789d092cf13d46cc8e348ebb259c50c875c92cf268c4b34a19943229043b34af786de071a520ca4109ea145c6c286e092cf29044ec89670c1e18b24eccaf712ce0e1428c851b13b2275c5e84af7870a2bda529c5390a8617fa520c751087628c61c2838707ca28ae29c85310b0928661c2838b09ee11e44d6c0ed1a29268e2338d1492cf0e1457e4003834205c4001495b8a5614d42d943af80a600a41d749598bda35f2462c3390b3a139c30b461d974e39ea018c54b0061155e582848715a50ae658483c3160104c627d861c809b04c402685571dfa28c42b88a2c809b013415c8a550b16290215cc55707ba31a4026c04d0aae0ae46b48bf7186a0f741ef8efd061e132451e89c7134e2e4c4f0817f031a15fc7748a0f136a08a446242b98aae0ae44ac8d228573155c15c895987ba28ea15cca3b0aae0e44187831d0572044c630808d1dfa013418e83170ae215d416a89af14a6268c4ad88db12b20b941428966934715d42b88229143104c6515843b0aae3bf40988eeb07c238ec2b789a3085226b2775c43b09a2132428e8c698c1218b45204a538ade15c45284a2b8aae10ec0988efd0ac60e1426884c903d6294c71d856f0a3a28aa529c0750c1a136c19184d1099231a41f54a2b8c1218b45298429145500c60188f048aaf3bac2ab8a3a8c9f0afc241864e9dd715847754a558c1218b22abc5570b0a15c47758a549e171dcc2cd875692b325ac2df89589e130f8c2c54eeb8c1618246b48e310bdd29de30686090b5d013667d804d14ee38e64d383c7144926ee2088e390fe1085670987f1112a07644064131826230d2026c3bd011a29dc0268cfb14490136784805f00c2018c0268cfb1376283c4e78f0b04c615b40b282c5042a1a0c32f89e1036e3baa785c60d1e16171c2bb8a3c9e1726ec2178a389e1300f41de808888470f0c512413189b613240988ee9084529de71d8a77143a13441c381eb0992183426d83230ac631a66348a3c94ef38ec1e689a7077a29da71dc1eb0aae38ea764ceef13c129162e28a448c0f183430583871d91097e159825e85a3182c2bf82d10c0d38ee306860b070e38ea783c38718d112462488cd69e0b0ffc1c94077804a01da63ec60d18f93c0e1e68a1c9e0332844138895039e203277fc52b0bfd3bf6306860b03d60e142b185469df7289450e83c1134d3be6691844b1afd18761a1861c9c3713dc70d42798892166c13c4ef79dee230c2d088ac9def167c2ce88ae9deb0d040d542038aae095c1014b2786c22c9c6294ef38b7e3122626c35518993bc619c859d04f119ae273866a9ddf071c44f4eed8a1a0da40e34eeb890e0012678c02b0a960e520ffc54f03fd016e112805a94f3018401d8cf094e729e4114822514e53ba612a8c60982f095460b4ee786ce371263cc56d18f133865c881dd19c12e665cc8e4294eb089453a499989aa131c23b497592ea16844cc4ee58a16361a771c91111e2029c466439789fe11da0ffc1ff072d3b6e01d8d2a9d6b0cf475f837a92af167c4ab4e1b88ee133428f4c8d86d2323230ec62b0c392e8e27b8ba29a03386c2d7860d1a0135f61498d7c92c313a476d880306ae3ad42cb8961101d3ad62748edb1006138c4048eb51b8e0bc43ff4edb89d23b6c40784b90fb2269437787f69db713a476d4ee1896e201276fc4b90fb13b7628886329b4f16a42f486208ddf11142eacda70dde16f42ea4edb894e202a76cc33303493b5e1008203001214ac1104e25869a389251fc113147d380e2818e029d9b074c7664e1d8682387276ac4f7133d276e19989da9b8713ec6e14e05865e381213cc4e704f13b4e15b8c910569) (ReplayFast.packedGroup 6 0x1d9e0cb836506822f6a3abc5ed1ab91106220844511451d4677b884b10a6166c42a474b889e11441ee84248e7b11143f947378a22111448e8910817b004c00480bc842f0a4c10b472b89ee0e6460884d508f11c962558bf68e3f13b432b46ed86de2f3a355c4e503ae0d542d0865a8d0f0dbc2fb466b8aa6303a2c3c34109fa161c3358b9288ff2e946e6847e893311740a684988cd73bb42dc89bc8cb70cbc5e283748c0f170c62445f78a1a2f3c00881c68be31c0c30a45e7810a020c01045b9812a01040084077974a0c1c0d8404f809e01da016cbc7005a10622c8c50b1a3501160228b5d0752157c31042818b2202641fa401180220a022a3c0111919150e0088ce68a7300445304531802230ba28ac0111d39052e008814a827f004409f44a5802216e224fc01118e108e6008823888ff004449040938022024a230c0111c2111660088c20884700442f344158022320a1e5c01118a10f16008854680430044010438b879638f212ec25d192d022e691839101162eec1c58cdf0116298c0bf8c35080e2bfc1e787e88717022c2678d23186a101c2fc84dd072201345dd8b010cb63674754896909762382045c011186a0fcc6918391009607ac1c583c50116008422c8d5b076a2c021e2c06516010e2e61a804b011219ec2038aff00be2a8c2168cb516050e2602389468437353416b821a85a30134241848714120b444e6412181c2060401d8120870f234424b43858c16132430484d70be217cc2af8478863317cc65384788053162c01442b982fe1bb2014c31900520ae471c8a3d0c160c5c18e8cff0afa0b4c30042b9863200a4507804d13fe269c1158317063a28f415c8cff139e0b4c59842b9863201344ff89a7045628f415c843b0b9625aa15cc60d17e60e12014c4d1062e00a476489a71c723c0c0f686070abe28ea014c38b009a27fc4d380290456182451280531c720e1c0b2807d0c96302c6198a3b071228742a782b919ad0e26026860b061e182418e8c910abe0ad42f843879c72269c1c48387009a27fc187831d056a23f44e34389934e3bec4f081790fd100be01786ab1aed0c660468319145a01344ff830f09a2132418e89e10712060415a89c70a3a0a9428a898308460e2e67f8a3c87130c5c4f084d11dde0c641c48a1d070e061a1c4c3c914590c66026830f063a0e2463e806514720e2c18c82b5021e02221c5c065009a27fc1528de9138d0c664f0830f0992135c1c58181138e2e4c18c8a1d08f2119c2de898887170c5c18e89cf030e00ec69582d3141e0b144354389944a278402689ff061e132418e84d70712060415a89c717260a9418c8a1d08f20efc23389808633271c02689ff06420c3c01f83a5063228d420989b504c20684120892a871328944f084d1062e061c77783bf143a0e1e6488a3a870b28b451c842914490c6626484d71a490ae60fe84610789079e30585710bfd04ce22b8476823f0c6418582b481a707d4122401f920a263c4c884a51211004615c8767003e1d5c1c280110d0e2764257870d0f8219844f180d31d5e10540768b9081a71a1c00882b90ece034c3ab838513c6044c4ec85f70f11004615c8767070e007c0f384e7002218cc099811e83cf0ae43b38757070a0e2c3e58e03093d047e3b9811f03ce1cda1c3c01f05721d9c0698a310876145c38686de83cf007c1ab80d3141903ce1b6814103cd034e15c876701e600443e78757070e034c71340f380220ae43b38be50e49034e4e487570a62150c0d787bd08fd007e008874a803308ac0794011857200444ec8751089e28c2008c01900220ae43b38b97003e1c7c4d28538803f00445cb82b90ece2584603876d0a2e1bac36f40198eda004415c87671c4200641c48385003e1cac55480d3050a1cf45f485c106be2abc2278af50a0e02e45f784250cd616b43b94af585721d9c3b6872b12c22bd47144c0785722aa43b3476186ca079a3aec3611de5099e5798b1d04ce2a9a38fceb10e3d0046008875785721d9c25c871e802300444d2868785721d9c29cc4a70ec110562988543070a1d5a008c41508760ae43b38011180e1d741b3834306f614e429885850ece2bd43ae8e6107120e14589861917fe113a008c2b90682004405fc62d1b1900461568341082a004400f8bfb0a1237dc05f84170d0e1882603cc070e560d7c39e475d95ea1d72603caf512c21cf4779876c8ebb1d74392441594621052505c59f14152fbe15c876718022bd25f4c73d01961caa520c3fb153111fe1c2838b021a11fa3e4c35514191e263c48a410f912f960ee874a97a3301c4e84665866e19923e7c7cf0e952bd639281d10e552aa6222876c945713a41968c4c8ebb1d743b94a1f8d7e1b8a3e7c1d70e551e3621e8516893f13a4272878c870f0e1c28781431c16127a202c43f08091f165fc8e410e011ef61a785f08f570d3c0d9447f8a0611fa3d4cbe51b591d5e23e85f10bef0e141c585ef8a0211e22e2c2930a7f0d9416942b99456105415c8387070a0f9429f876d08961d2c3ab8773065e287c3808b9d1cc914fe3b685bd0a7e0e141c383e50a72171427d860908760ae41c4838b0bde38cc26f8af50a1a1d2c1ab8aa90c4e36dc38a859717d117be58f89e715e910564ec8750857314c42a182b90a4617bc3d5850d06d2147c1bd84fb09ee105419f833d0bee))) (q (ReplayFast.packedGroup 6 0x2bac0128af3044a009c55f8cfb002229b453c8d0515a5009e0128af300322bac67d800115f6089431e4019802229b400c81e10ade2c740088a6d0d520c7a00ccf09161900460128af300022bec015801900221a1416d89fc80330064575800115f60ef41e08b050ae6078a008c02515e608a4028800115f600ac70f801915d6000457d802b00222c140138ad300de30c45868b21005e152c003820305662afc36a8c1707f62a3a017c00115f60e4c0ca83f907f62afc003825f151d009e00c8aeb004a2bcc114805100022bec1628d65041e15ac1318b1d0b92001c0188c17151d00460128af3045231d416081f704c61b6400c8aeb0022001c2e48b9e802301440008afb005607a42a58cf10726004432589fc80232b4c0f5800115f60df44f6838f032a2afc03480470c6e02440648011154d00660128af3045201440008afb005627b42a7802700322afc019864b0c92302c619864718ca19fc328831503fa13ac11e82a1054600bc586804b084e2c140fb8c7518f208bc161845307de343a025cb210aa608f40008afb0cfe0fdc3288c650c8e0094579854f03d20df44f68aa7009602040038031047e16645478e6318622c142b681f718f214a413284530d361762034c45501be1e92025caf3163a099c6b8402f80022bec33f83f7004a2bcc028802b005e0e2c5478007008233e412e8b1d1aaa2a9a019c02515e601440008afb004e08a4015807a804f00041e68afa804b2cbc5904001962a0004536812100d1000658a803315a60004582806f187100060138b1500e22bac4f7804900662b4c3b38af3045201440f480e102fe07ac07689ed13e20dfc1e3804b154e019c2dc8011151e024404e8025000218e415c85270c96192424184850ca6191c63a82bf05860b040b1863b038211cc6bf83f7015202ac19b822f0609012e0258b148067009c58a807115d605fc03a89ef024e062c0398b050dfe2bcc019838880e7009c58a83d319222c82038cb1500e2337c5824071962a01c4113807280e32c54038807395e631140258aa680e3009c58a83c7009201c458686f5061a2a3c003854d04820eba038c42b04262a9a013c0271629017e01f83d500ca0222013c027154e155402f8a6d0cf60f84372891c80d32a9c33d8b050aaa0f84034405f804e017c553855500e20f743728cdf123901c65538b0d0856193a02fc027154e017c569806f160a012e025855507ba01a6372842f1639017e55f8175004e01d4093818500ea00cc575805f15e601cc113857307a6236c65b83cf1619017e553857500e232dc582804b88562c32019c0090066126c2ab87ee8067305c09683ab0ae60f4c5268cb71a46022c6204027957e00cc033805f00d601a45698a6d160a2bcc0b3802712120f1c03c86b318f100ce4f889ef00662bac61c8b050eda2bcc0258abf024229b40138175078e04b460b8d590602001c547823d04a6093403c864b0c92194c6328c790aae01f4586842907fa2c74055827d0122036c0df853080fb0f742c5407980a201e2019cabf00663114579403380662c142138213161900ce0908a6d0066084c58686f5151e05d41e3822700a201f41488649000e15ec005830c8c9f30e45824213962a084c1e98b05162a155421486af1639084e58a812114da089c1e788328243017c36e405d8ada017409086810d6a084c3278c78923b2c742178b049213019c03585568347133c2668c550346395a20ec44b08391f061a78eba892300ac2484389809a0e223dec3c713d51db60268d1e8ecf01346bc4763807633ca24cc50f09311d661b28c3e826713dc0994753869225622d3c55114ed10362828da68503103414042598b4e09623a6c04d13f11c9e0268a028e4301344fd471b809a281a309c04d1411150e1a18dc286370d1c2a1429586360a52198c3310c25174e0868c248b770a6409d8ca28a8b150429d8c8a86b715143a3835b0e4216ec3de81dd123a1c6c3b18ba7121116ee3b485450e8e0d6c5ec87208a8b0d6c39087690c12150429d800f003a0d0c3e087270ba61d8c0e8896106c615145ed84dd0ece16ec2e38c49050a12bc25b843b089202ec3ac874d18aa1d4a3b3c1eb0c120d0c5ed89d3001e007449085bf0e720a1405d873313620904011872c8a8b1da42a0853b0a8a0d9c1b28c8b0e72180471b45d38c5626e42cb87c10e4e0d0c304853b03de15140f88de10c02295c19283670e720d7c3b485bf0ba610ec291435b8ed218242a0853b0a8a1db44a3876706ce1ce42e385bf06b61d8c315860117190d6e3e087270eda0d9c39c86090ece1d0c4fb87170ce225a41ad871a92d30d3c0d784af0eb1251e3b687690e8e25ac4c7894712d22f84399496b8e8e1db41a782f90e3637e44b5873f13061ce41b582dd0e85260e1318982931f1d1c3b6836d121125a64b489d493130cb467049839c4a0a224b5c5330a8a37e474a47c1833218243e0496986ee18ca4a3c7270ec6075c3a34945888a28aa495c4fb191109ae2df8adf041a09aa490c1ef03e2279c4f48324923b073c393490985ce1d0a482c5f909ee2a7247ec7031b7d238627389448f5714243d547cf867209e23e5c5c3019606f21adc1d506b5173e31385cf0a2d1f061b4834317b51ef63a381d90e411e2657682a51a2914fe0f681f10a7d1dce22585228edb065c304834f17b5) (q (ReplayFast.packedGroup 6 0xa8c3e3429183220e0c1c084f50cae12ac38882908547099c14e816d0172378430180010956227a095c363039a04aa133c29d03223bb4093826709ea143405c820309561f1a14ec16d0ebd0a466d6879884cf0e0c1c086cb05b509966ed842d183905b60b6825d853a1d220b6c25d09fa0484285851d04061dac21d816d04ce0afa12ec16d0a16080c132876b0e4609743b8426582da02e4175876a82db09940b6850b01720df457e851f1b7a148c20783a10abe2c8a132c76b0c56142c1328291075e12cc25d87710a1602e4391875b0e3a0e246c285bd17821ca2148c2650c561f443c580b90f7612ec6d5829085431c446d642658a16048413282a30f35099628584fd04ca14720b6c31b0172142c0b684fd1b250a463cd89a50ef505b63b5850b063605b2101c4fb0c56147a0b6c29102da02e4101429189c20a4428f416d83220c0c0b6878a840716f41bf838104060a843618351087210c406384430d710a4614e82910c561e1427987b285230a443ca84f30fa10c6e28584f90a3a2fd43b542a382420ebc14e879706820a8a132c43b04ca19046ee429d8ed60a7418d43af89f22fdc28e439d8a1633221c9c07900420e7c23c429d88860a721c7c02909bd0a761bf838105390e2e25584bb0efd0e266f681431992115c1adc4970afa0af218dc0b90e9d0c1605c84b30e9d0bae223874e82db0dfc1c0843f02da2eb2151c4bb09661dd40d7879c85430e0c1c082a084bb0df41c0825c817302e422582eb06e60a8a05cc30501720c6a18fc39d1c190c6e394892b0ee107de1cc81f6860b02e4394850d060a17e43ad430581721ca4690872309ea064417583830702367c35842eb8e920c14160877105d60df41c0831b0876112c3b5825d0ea90c6e3a483050a1a17e43ad84a3096a1d7c4d2871c861b10fc5b9430581721ca2175c0b90e521d24166c1210e450b0e28684fd0a410b0631584fb133d0afe1be837f07021e8c3d084f10b3616f42008c93086102e605c82bf0c561d2416080b909f60dfc1c0876b0b7a369438987150c7e190421c82c3036e32fc16642db87060dfc24442cd87060dfc244875e85870e043b585bd06fe369438a86410872032c38c8645058202e427d86090f9232fc28e84d30e761cd43af82f1025e1d045e58744858302e415f862b08960a8a15fc2bf0a46112c3aa42bf8ed6099e1bf838104cd0a8e1bf83810e921dac15f829d82da3992133c43f1b4a05b62de86c481731dc414e82c1054613f41b980b904ce12b40c987d502da36943e98711059a080c27887cc84cf142c65f82b90876099c3aa42a38546064c3c884ad0f1e142c6d28711040613c415c878a85830a7417c874882d31c4431240b98546064c1c1838101da05a416182db1cbe19b4381871f040613c417c87850f6a0b043d9844b1cae02e426a87a714860ce46a442db83a61d22161c0ed05462b3439142c18f6a1cac3d942a383260e0c1c081cd09ea1a6432b86610cda2f1c0e681691cbd0a763b882a303260a7416082c3159a03b4166875b02db0df41c1838109da05b2166cb970572133c22589c90732290c60f890485871dac6d281930e22080c27a872285831dc4151829d089632ba14ec29d057f1d5421f876a853b064c1c1838104ce1ecc3bd829d04ca1d6c38f86c284cf064c1be8383070213c434c86bb0802100c2cd80a30f6e193413342a38ee20a8c3b9819307060e043b5875509e2166c70242b989f230a2151c3730c5d0a8658c8bac853b0ab4133c267052313d4278878a84cf064c1c183810da21904132c37f070210c42de876a84bf166c71a425d8b36259a120c50f1b0d089e19e8c768427153c1e68490841b2a141148b4284070e041c1865683ef13fc68a8bbd01da1c24321841e83eb168c02d41f185ce0bac17188fa83df139c36341ed865e139c5a28dae83d70d3c2db41e986563af20f1ca8904522d1a0f0c237014107060238300837f0d2c0d8419586222f7a015c6a30d821a7c5ce835709ce173c015417592ee2c7a007c00f0b71059e00785e68297003c343413f801e17da096c00f08fd0486007858681bf003c2a340db801e0c6a064c00f0a7102ae007829c8153003c28a4093801e3c1a048c00f0295022e007813e8103003c252407d801e127a03dc00f08c101e6007845880e7003c2114071801e024a034c00f0db5017600783ca80b7003c1e24021801e0082028c3611761012e27e8cbe80671674018c44509ce1bc2017c6b10e1a1c0200ecb451b59005e2cd84f106ae196a007c72d001e0bdc3a3400f8ed20d6c017837906ee003c39f872d002e0a1439c85410a7607b40f585c70b7e00745ed8a15044a281200ec71b044a285a00bc7690ede150429985b10e6616740fa80a50e4e2f6a007c37706f21da41ad876f0a8214cc0f6800f03de005c00e80310b621ccc2ce80a50a621c9c50982250e5900c61bb8379050a1ce439681f103d60ad43b485410a7616fc2e38031041a0894114874314e21d8c29f403183da003c0f78017003a285450b8530805f1da40f6802f067a0dec2a2836506ce1d0c39c85bf16920834396402f8e5a0bcc39f402b89ce196a013cc091d890096282862080330b341638324802301bc60c4001962a009c55f801915d633ec0088a6d004a2bcc0008afb044a00ac1ed8b0500b60174569402b8032) (ReplayFast.packedGroup 6 0x94e126825306490a6e0858186839704240598ef480ef182c14d402d80ee00b20c8ce450e01052e1ee847681b70f942be8a46812313d42b44033867200ca018cc030d4e323c057809104cd00ae01580db00620b0444983c1039504a62df8dbb13ed00c645c88bb088a172a015c1910c5e064444981291172036c0158031101607641e087ee806322ec0c88893117a04a445c832f0062036c1a584fd0cce0b0c5cb8b93016602b421d88a9029604942df8862825306444498031117a00ac0ee880b172e22a445d859b0251064606d81911072072c5d382e91109072e41c82fb0fdd064631680db06d200c419f88390ace371444282df10e900c645e884f0062224c45d862f01b6167409488b90a1a36d46fe843b176e22a2094c4451b6100c642788bd01b622ec2ce80310242202c5e687070de60c0a018c84f117a22ec2ce8339117216f401840db825200ac06d88250322224c0e7880b1bee072a0c8c129104a064445c89b90b2e36b438a86f311760c0e2de85d0832304a406d8825005607444058db31d4104a645e80db0252209401581911126075c45c8df903970bc443a419181b604a40e588b91bf206420e5c129104a0d8c0e58285172e22ec43188a90b7e37420e5c84f11760a8c41241a387422ad2094c8bb104a00ac40581cf112604a4427828510c60e846eb4129904a072c40540db904a00ac3f781d303aa224c45c80db117a18ac0d181291109068e1b282eb0321036e0c888250fde22ec01581cd1016272445884ed03463b4406d861085fb032c123c5c305b505762ce824682530574094860315c9003e6f9800f17f50b9606381c98b8610f45c2416d966e2daa09fc43d07de314c06585c30cdd036e427859b060500ae015813f0fdd00ae015882506fe22e406d82c1071504fe015882506fe22e406d82c105f9036e015882506fe22e40b6880b0242224c27e83c50fde036c427834b0cce2e4c05980ad027e0db4172888481b70f143f7802b104a0dfc45c816d10160484449850d0712218c37681c9019a036a1e2c02b104a0dfc45c816d101604841c5c3c11125036e015882506fe22e40b6880b09fa036c43a812105de224a0b6c8bd0716224c19d816c87832e9c1738884871722f41c583c1050a218a1e0cadf07433614388438b917a213c45d8383979a0e06375870086ff0dfc1c1834f07010e261ab832b18250e0e45e84e707063aac449438386fe0d041c0c4af116206bc69b437f92c222ec5ca85bd088a3a0c371432d888a16f475c4305888a3bc2181cb9711510b362cd8d3c805700ac5938862805700ac0c8c87505e620e2015c191005622e46fc87ef059a22f4387888506d60bac17ec2f911250bae3158e66859b0d8c1668b9911250b361428acd109e046445d83390b3a22c427681a30c2d00ae0c8802b117a14245e18d36805722ec16688930056390a166c285109e0a8e46281a38e060a820c8c80b0322213c19b81a311720a8c45e88bb059a2e6c44942cd86920d9c5f542a38322213c0e5cde71175068e40588bb09d238a20c8c28511260cb40b6cb9b117505a61cd8e0680ef0a8c03b816d09d20e0c1c08e0f0e2219b4370851704ca05a41bf8191134a1ca20c8c191059a05a40b6807709d20a8c1c183811c1e1b8428b843b039619a438884a7096e2ad43cf843d0f9a1f0c3d88a3f17721eb419981a2832305a41bf816d00ee13a41c1838103221a5c38482eb05fa26945de830485fb05b403b84e907060e040c886970e122ef43d142eb82da01dc27482a307060e0470786e10a2e19b43888264859b05a41bf816d00ee13a415183830702383c37085170cda1c4417589a504ca0c0a0b4c38900ee05b4274838307020a8c0e586691c1e1b8416684a7096e1dfc3bc845702d20bf40d280ed1cae1e343bd416980ee05b41c183811c1e05a21c4c4b902d90dfe3a4816d00ee0e0c1c08e0f0e2236ba151c07702da07743a482a306d20a8c1bf83891b9e1d7a1c4c37f02da0e0c1c080771c1e1c4455a82a303b61ddc705877e86ff129c0b642a380ee05b40e88728839701dc0b684e903220e0c1c084c081730da428782a30f2501de05c80770ec9045e287807b039501de3918077022d0c9e0418bfb016b02bc05a80208523154c2a887c0820b06bc1838dce80ef041403b84b90f060ab43dc89c905e21eba03bcdb3097212dc08283270ef20a443ba80771be50df638886bd1d161b4a148c4b90f0236942de84450e2a19041484327860a12e42538db30efd0c6e50f8516860b129c3eb42cd89720b32181c4af0f390bae25382ea820b0414253875e85d712bc3e94105820a139c1c18381022e06bc18383271b9e1854380869903261ca208bc4af0eb503ee04a818501f600e4010410589721c7203bc50f08ae041408b8077140201ec01083b3048101de28784570a06065c0e28ba500ee01ec18b8d0285b708bc02842cd895e1df215fc50f0f260da45fd8df30547003c0e3429d8a12115c2f6811908f50a461bf83810861040e22e814d020634b2133c36f00fa070a12eca1f080504b61a08369025905b63b280b9860a05b405c825d04ce0a443e187d3055a0e2a148c25d04ce0a4405c829d09561efa14ec0b9055a12ac44f87991c8e1de2133c26702da02e43c384ab0f1d0a4613382cd04b9099e12e829d095602e414e82670522))))) (q (q (q (ReplayFast.packedGroup 6 0x2dc1cd8d6b19d22ffa2afc44f17aa15b41f1855f098200240308e171ac50876316821d089e16b42b683df07b20f8c57384c104aa35ac7248bfe8adb113c2828bd50b5a297c6ce825508e21d2c6668cea8abf0f8c52584c08aa3176c3b0454788ae17ba2a2c3eb07ce155435745419afe3b2a29fc52f0b190f2e64783ca8a77116c30040a18466028223cc03f007611e229cc06100ca361a299c5fb00b514c611184968a53332c46882d886330c6423d45278936116c5f64521831a1a441f44515845629d2260cae9044a2bc2214c03f1d9d10065968225167905de0bf817714b109e62958d4683ff29941148aee815b013419f824d0cf9006e76e80ad08021b5c0ff801b001e200c44b889904f203c4219427990060cec13c888e880307fc213426b8a021d5a0ffcedd080202b4214800f13ea27cc5e5843303fe10ac173826a8923055c0a780b0886714442208e7c885307fc288800f080202b431980d9163e12bc25b8977085210ae0898e588853170c43041ff815a100476e83f7053e003c11e8d3308fe12bc728839903fe3962134c26901f5100600785110c660df6288844f04ba2c3a1a6c457092a01bc66441ff85662bf40ff8aec8193141406440ad8036003c056896106fa21b440184af112210a437086630d7a1c0c76c80ed1cb2223c1f7843d17c622641a685011c1a0e3420085971dba3032214cb95112d0fee1f7843d08650df6178801b12c2003c1adc32d10f10a762578808848312bc43940f1935a3962056c0f50882006c4b0800f015a0d5428b86e90c8a3a2451587fe815b02b425b881e815b0a74007801b1dc2144428780f1069a02b40a18ea308ae14041208cc9036615f44d08cf5124d03c64b085170dc2198c07889db08ae0b9c1ad81b31c161f921adc9a107f50a7625b886e8367050c287835b197902b670580ac81eb12dc44640f18cc61c0c0d98d83102222dc07a887a816310ac058802081df03c440487ed01de21ca12ec445087a22b20f8c43d115d071e2d28d7b0f8106fe04e83f4815b06fc0f880ac837f07c417c82f111f102b648082f512f9006e5cb80ad04ba006c14e81bf13c60e340e3837d1b5d071e1788870837f02b412e801b053a12e40c4c2f10fc504a625c87ea803702b45cb8ead001e14440948ea308fe062400d80fb01f206fc0e38269895e2c9c43041bf84d62ad40df871681f312bc453401b9af6142430481970a1e2ee40a18ded003609a407c41898a12042c21481470106062212ec0ad084e2e5c44784e5001e12e43f389e3021a0e343d5878d087a0fbc051825c837f1b043c641b39122226469f886c81f3126c252806b079606fa056cb97015a06cc07c84c10922278a260c0ad1a6506ce75180ad8696130428180f90a2a278c0868cbb0abe06cc056841f0a42329c2ef80f719a60f2a290c0f90696140c08681b3015a107c6ad81670311145626089c909721f8c270c2f10fcd134e44882f110e5130624f84af03da2242214c34b0216356c21444a5898a358224fc4af116d12466ca8cba891314ac2b883a907d111fe25784b90fd901a603483e8885710ac010446189ce138c45b430186020e441f4445987be109222ac4af12f510e66b385ae885b01346cd442b882a33ba00dc01b08ba1b2218dc31b0da5107e0a3841e885306cc1e5c0ad0795071e1a5819704620dac03b8633136e36dc2d585f4829b051c24b8065030904a631989b68167143c1b78ba5038e053403e400f8a22003c0598f01050a02cc09481d1101e1ff42df84450b99108e0f788008253003c28880b31e020a1400788290252205a059c00f0166108c1428e4c884702cc142834b035e108c0eb8427895e2242211c34b035e003c07d441f827a0082172c4af0fd902ce00780b305ca0d621fec82903aa1fca172c00f05c90d6640b81d50fc10b965cb81ab042a0a6e25c87da83571fac0ea8820816702cc0e581ab1ab6374c0568021028e0a6a0d5c0b303560ab46f980fd17f602b40e581151d4506ae05982ad03560a0625788608357003c05981ab172e0ab475684af116e21cc45a8bf91bb21c0210ac35f019607220d5c2ad01f5045601081671c0102ce1a5800f1c9a06bc05981d701f712bc41140b3801e2e5c40e885b06be032c140400f8332143c705821506962e5c07d836f04622e940e380cd001e01ec0598115035606fc02384c904c20c94346815881f7085407d8153857e14443168e1c81f703ec10a835903be1f841728e0b0fca143c5d281c5062605340a983fd00420454207c2dd0fc50b961a98b9705ca1faa1acc7e7081e031c42d8e0b10fa0d645cb8280881f382c43e850f174a071418983fd00f60454170886c87fb02b405084c7037d0a0642d81c9111d03ee6f68143042a03ec6f68e0b1bbe08542888143020a143c140863117f63a3464d4281850217cc5718b4b058a21f41fdc2f110d503ee081810b01f6374a140c1990a122fec6db89b7050216ac5c1426b895e220a10ac26b06de373c2888285042909ae135883105ee382c174887c84d7382c4d28793018e0fec0ed87e50fba1f8413587f287f71ff43fc880104d6203a1eacdf10a450f4e225839907cd0f2e059802081d31784074845e878b13e428c844b071d0f0601f818c871716f401942cb86960b2a1bfccb10ded0cbe05a8c028587139c28b8c05189d) (ReplayFast.packedGroup 6 0x7741a98bd3131222bc25384b7095e03b401588a51cb222da2d5c4a1005516960ef87e2872713fc1c9458f827639da2c6cb33044a2cfa2c3cb3f04522a022c2c58d07920f3c53d457b84360b4a080c29902023642123c0c7048d150e1b08dee8a13256c66c44eb82f205ac52e44bf8526241c2c28ccf0ae21d62232c5ed1ca1118e1a48e2e819316a406441c1869e14246dc81c0863f008403c831e88a70d842d5420b845a082c68e4403852619e2166c0ff021e0082011c509178636cc6db8d8f136d005e3f880170fd6008c16683cb0242382c4de80c70fe61f643f287f5087e166c19d84be859b1fac16687f300460f2c3fa859b09e21f6c3ec833b1b910f2e2858202859b1fac01182cd1b7a272431587f30fb61fd42bd87e2859b008c1b687f30fb61fb41b182cc86db142c55242cd89d618ac5d687f5059a1c42011c7eb0fe6008c1b687f501861f621b6c02306da1fd427889c902421f6c3f18381866a00721b6c0770055030e1c0825e80ef128c3f640238fd60b0431580230fe601dc14285bd01ae03642328aba80ef01dc09885e5137218ac4ad80c10b0e17fc55040778c56275431583431b19008e3f9862b026226e41a1860901860a1406c836d06ca15642cb82510fba008c03b81e481870f2c09889b90ab20b04315834312b616cc29e85ff0b4a030a1e5c62b13aa19340cb81311372156431584fb068618245fe85b30a86025c2c782270fe60db6301836c818703641b688d51dc623dc2e180cb153e2ae40618c9886db16f45c640178fd61f9c00b87f10b5e1fcc1e5836d08060dbc3f0436d887e0f2c1a985bf05ce114c1b687e488a72f3c0638b84880716c45e7430d87de16f418643cb8fce1fac3ed87f306aa0fbc0c9818f08a600ac285843f07de16f473287150c8210c41d587110cce028c20187ed13920f2c6c387e302ae0b743f244038d7a13ac32b84630805114e22981898fda27240c445b1887e031c1ab8bae8b5f1fac3f987e71bfe1f7a229c4eb08a516ae2df83ef087e16aa25fc35d097d16ae0658b72824b10fc0924435887e10d2298c33b0be10c2e185823717f9114e2298df4802f1fc400b85990fe60d0c31585310b4b0d9c1bd45998fce0bdc3ee458d96a20f3453f453181b2386206ec3ed0ae60f9a00bc7f10fd6005c06e87f50b1a23c429889a30e0223345ce81211b5a23522c6c7f501ba16d42c6864d1cc61f7c62787070d12028c2cd8d3b048a29a411587dc8b1b166c0608a8d0b0f1f6405387de81bb1fac3f980dd0b0e04843ed45878fea0a143f087d906763a6206ec2850fea166c27887e11bae34f4388402d81ba00b200bc0171222244c72d8902802f1fcc3fa80170fcd15ee6d48e788adf028c069c59d118a32c4069455d8a0217b42ae456d8c3e1242126c44f13b9047e126811e8a7708dc0e444b1895200aa1acc4a904d304a401542238c06000210acab5110104a6094801b89721cdc10a84b90a1e006c1b78ba5018e382c1f787e50fe616f41ae8b72842b0a6c13482230972003c3ef84110fe62fec2cf80a3042909a625c800f0fbe1fcc15187f4844712e429d84b909ca145c36f8b9d1b4a1fca0e4c36b18ed00ce2e08032835712bc426401b8392088c00d81ab0fd6143c0ed8807025a12c445341c98392088c00d83590fc2143c134812d0962218210acda50d3a17aa0e4c01b0392085221ac22f06be0fbc2e084348abf2054224c449141509a60ed87fc842b085411181d50535085610a87da844704a421e855f04d2088c16188688abf09a4007884083931e4c06381c88aa7154c1fa453191e2313c48f439b8a621252111c43d04450afe2de886684471394111801b001e139415f851709721b8433186df173a2b7c1cd45538b260c9218fc501063d14ee22487f283930d840e4449189ca1e320bbc17d02ed0f2e1a583ca885b0abc216422786ca089a20ec39908390e46007802a86fb075c6264259801e212a00dc25900360df40ef87ea86fb0964007801b0922217a00dc1ff0035096621e801a846b08cc11a83f480370e4400d837d04b212e447a425984b212461c4884a86fb09641c8801b06fa139425c81e911c90e6e47289d1118d0e4625c88f312060df612c826989ca0d8430342599c9a08240ef8e0b05ce1f92104c4b90fcd07fe21e888e8383082402380430f55003e00d8285001d02c621e880680d321a4065882a801f006c03489a5001e035c0ff82ad12c20704058825883ff003c00d8069134a09a20e0c511011b162c2208451161101a6034800f06fa2e5c4b084b90fe61f8439e875c810f00fc1d4406980d20e6c288862d08fe115c280808708f23442043c5110c5a140400d833f001e021c65982571b8e18841c88d691c19021e288862d0036003c6228ccf0f26154c1488bd512c20962034c5110c5a11fc2808457001e0e6c00d808d0382342423c879300d2021c29c84cf03fe325452141ff84ba04a427282228383003c2888d9d14be15b412b81ff1b8e09740e08e58811b162c0468d9c873712e43ee425984ba088e12c82230eba04fc456425990521d7440b422390ce38a440b421d8a76126a03bc36500ed02c672c81110202045400980b0816f01e40c64069889e0ddc3c9821d01b218b412c855f1aea02dc03480631a9a126a034cbd5093615fc6668068816f35d42d684910446)) (q (ReplayFast.packedGroup 6 0x2fc00d8249017e003400e84111392234a05fc51101ea183c05f40f58b6603d20b6cdcf0b6d03d600e882b003a12bc253802b04d6208a00ec00d035603d40eb81d502da23ac4858339003905b600681a7035603d44e481d711322244423833902da100c43e41a7834e06ae07a8511017f0cf405f41a7801a06d465040f5801a03d40ea86ef0fe503d60068df703a21bbc407400d853e003400d40f386ba0c32075cab5111102c61828896801b023400680b10c120d240d380eb04d6088a075c08d016203ac6fb80fb12c212bc71488b4816302c44e481aa816302344b081ab022607b4253802b0162204425b88a51cb222bc0f88bd0816302340d5811301e6129c01580f5037607b44b08ed10e021c245ce86c10a2e12dc046811303ee201472c80b083ef10ec4d1821503ee110207ac0f50b02396444741ed811a06ac4b088550ff60cec25384b700562124215861510961c243608490835706ac24f84af060a22d20ddc08d001a14440dd8a5513e906ee19e81a7852601b472940ff856e013403640f381e6272407580f301fe0d5474f800d011a06ac751846106fa0dd434f8ba10376031c2db8d5b02ce397407c86ab03e103fe0f6882a81e7003404680f30b6e356c07f8113034e046c2158089028e061a0d3c35512c224b41be83750d421c0c0d388110ff6313c40341a792c214c40f840ff86aa2584496829d03563a8c12c816701f20dd434f86a11742198c0dd81a7018e028c12540f386e603ac04685b701f6044c3528934801b03ac04685110316063407f810f01e608343168609069201b400681470b420884295857518be32ca106c0f3011a0634087818b041a093410c40f3811a06345dd808d021603ac079424d829216da079c0f312c20cdc28b89a90dbd03ce257893880db0a4c71180f3059900360b1800d00da16e210cc37f162d03ce0ce853a801b32cc6ce806d02c608840068d5e81d70dbc046824d052605040798e23194608646e78bb91bf6133406682cd030603ac133803d19a20aea134c2b11a2d09361b7808d1b9e088a046c345053e006c046851104d20b64142860517961cdc12642d9811a0b641c8434586b209a60468345053e006c118851104d218b414283910c0a0b644f981c884d30a1423141a581da0692046c08d04d2129c1ac8129121e115447787cf123509a6046812904d20a4c2ae891484d30b641344433981215446c540c98a5614b4064408d88fe0234253802b0866394472c82b11b1a0a32046c5110c5a11fc2ae8293044614443168465011916862dc8d9c8abf302411085518afe126a224c2930392013415b44458b36101221aca530f7a29f21bfc06d188d0d1e4838c62866f111441e42d98906088a106c20d1ab229ca0d2c33709d20692144c293067a09d42e2421d843a125a125c23719dd092609480b308fe046e22b811a82070dbc081824b00fa397408b413f8946208a02ac4831a6d00ce19e85668037129c015828900aa06c4019813f05b207441af819307ee006c19e800f068e37dc156810b1ba6028c1bf88c30492214a1a3c80f068e1fea124c22f04910dfe007843506fe06aa21ac00f086a215216cc00f0abe20a212cc29d1346127a124cc4f06721684124413f80aa096409f803284b300cc02a81b104b2003c16c89230892249216cc8150cca20a212cc03307ee006c6fb839107ee16d4288843d089e1d4458540338512015401985c705b207442e48807067a37dc156810b114e22bc12c833902da220414981490aa117266a081d1001e0bf43fd45c78b8e00ca16cc2d90065171e02a800f164e075417e87de806701540d885c7001e00cc13580fa806720ac40a80331051171e0d8829a86ff08bc1bf88c484931c0438386950d120a3c6a182488b03003c40188991346211a22ac35912310b66593805485031114414405590ae0d4c0d8805505b21154156828085b316c41a982d900aa210414085811346129c25b802b10be10ac42e4581855a1ff202ac2d903da216a016c055005a0692144c39105110b661a981b105b221a222ac81703a21ff216cc2d9102e07446fb87fc85b3205c43484a7095e0b644bc875304450b666fb826b08aa38a427484e3125d09060a485fd05b2160424d421b843617120d8c1b10482171c2d9885a8b8f06c41a945af8a6e39ba0d8c5af036212e43f145c18fc6076c3ff45b99ab2297a0d8c1b10b5f09042d785b3934a16da2d7c5b10b6e211c1b085c315be1c543478ded018e32b22d2c00f1d4906c62d281b085cb128c44841b189720b943ec40b98a0e34c405c81b0890b121421845a58b5a169469b847f08ca34ca2d6c1291a6d16962748adf0e221c0c25c87f5067618521a3c5bf0b3e372a0eec1dd1d850906120885704820d1c1a985b704d60a021a9c4b90fc10d1e12081ed10d109061a983470b4a16b41a781af048116b63ff81dd0712129c1c888428b4b1f8c2d28389108612b41c84353868e07b443d4347868e16c41a98df70b5a07742d987fa8b5b129c257802b04d60e24426435386e614441a9847e88c714142d6846286a718cc36b43478b5e0d1c1a981af1786130c5dc85b9093d0d4e2e0835303be0b964e482e486a70d4c47045c189721fd22dcc02f05ce220a2dbc4a7005516ce11785c305ce014474888008b5f07b440885af10aa16c625383908b5f) (q (ReplayFast.packedGroup 6 0x1741fe8297015203140ea8b971806205400680a301a62062054c05d052e0ff405485ad172e300c2b781aa81530a140dd407d83da01f408680c5172e003443680a90056382c0e040a989520432046c1ed00d60234054820d00ba02a40ea801b09ce20643e288168153139c05487c50fc102a600d87e2811b01f40d881ed00d61f9c254802b1c1607bc43e407d83da393402e407b85c61702035c06b03da3b7a035c05d00d601ec1a0807d0fea03140ea8c030d4e02bc41580df096101f605482ad001e16ac45b407b913201ae03581ff03da0a6c02e86ef07f901ae02e8e1517f601ac72687e7018a2e5c057884700fa00ac28780b300f60714123885a80fb01ac25487e680d702a461385a480bb01740f6808c80bb01ac02e84b9028501ae10a806b09d201741ad886c80d701740e887fe80bb01740f6821903d212e425784a700561fb43fa80f11a6501760f681dd00d60d9c0aa81a5094e11fc25c802b08ae07dc28284e90c1201ac0f881990a1e137c39e83f107e6145c37086631db203b42a3847b073e017408b807d00f612642be8d86834b074425c82e3119505560f681dd0686182425381a503ee1414015847f081a115c0aa84b903e313a40f841558332055428784df19920fc42fe853283bb07b40d2820906ae0bbc274873d03b9069625381a50433074476f4215842a01aa0e8c4b903a100c61a08030842b0a1405441d183a207b40a141d183a2085415682f30fb9085625381a500561fb40a984e303e31f6c71487f283a307c40e884e083e307c40d287e706521fca0f8c29f03e101ae25c84a700d606943f0420d818a02e4258406b897201ac0f6836112c2170c39e8c48821b07b43f3406b821a01ac0ffc4a702a600aa035c10d094e0e4403587df07121f9a0fbc129005507c625084d283db16c4054410d83da129c1c8810c83db07a4593886703da0e44054835283db38a4271896110c207b472387e083db174c05441e9825216da0e8cc27015107063f382e110f904a6094800f015106ee05481b3801a1f8a0d5c0a90fbd06961c880a882eb032c3fe4143811a1f8a09dc06102b5022e04581c4825f006c09781d1119104be00d81b1119d03ee06c8174813b02741c9401f803e023207cc33d097d0336026825281730d0405c401b853e006a062c16506b102c62be8488815302a407d806b0162205427480f8816302c409780a903a213a412e85170dbe1b845ce866313a2369445640b1825e02a4066813b094e0744274802b018a069472c40a981520334156880f0152033409782ad00d6003405889611c5102c615680b105e61fe209dc12f027612dc0e884e91c52228a09dc0a9019a0ab4770412f80d60436006881905e6204a07dc06b0152033415680fb05e631b2082c1671766008207dc00d00d602a406682ad016103e67148852819b12bc45a806b0dde208a058c81903a21ffa054c0b1108e033405480b101f604bc082810d094e00ac4f1838d027603e444c413b89ca1eac05181ff063504be0588426820b02a4058888e81f307fc16140b1816204bc0eb810501f20034421412f81f201ac40a40f9835603e2082c56d06aa075c74440f980d6003406ec2f1103102c6054806b016220840eb835511c222ba058c0a9019a00340e080b1021a21c4288863304ba113c56482a5165902c607c80a980d604ec08280cd0a22207405886331b6e12bc448810d0152050c3d5802b082e106c09784ab10fa223407a832701b904ee09d800d05e2210a09dc13b03570d5419581050e1a3462054c34f1b6e168c054413b820a01ac00681ab05e204ea0d5c06b019a04141958511095e129c01586331b6e050c5cd8950828704344f1841b0f5504ee4a083051285041603580fb108e075c40a40fb81f6041444b813b0546226209dc0fb019a36cc213410580d6207407dc06b03ae20a407d882b050236d207dc0cd00d6075c6d980fa82032db45a883ff152d03d609d8100819b01ac65080cd037620742748e29112d03360358ca1019a03d40358ca1001a2514178887881eb13a4035828103d20cb449e40cd994206ea04ec19d01390316330866317422e7437082650a2d02fe091819b195502c642380b11131027627f84df07e60e4a035c4a7017e01ac07a84a70056041404e80c503e207fc6d78711087a361440340c580d603d4253802b0a1e050c22b8497075637b40638dcf14320d4431287150c8210dc2e183fb10bd027607a84a700560274035c0f5094e0034288802b1bda03140f684570a1e050c24b81b300d6035472883f3012a307c73f40c588ae143c0a1849706de03140d9806b019a06aa0f6c4570a1e050c24b8cc90afa06643048c3b07e2017472883970366102c71f83070049027628781431992115c24b81990c12140424581ed134204040d9806b013a0c7a0f6c50f028633240cc8457092e1404304848b0afa180429e83f5013a37b20ddc80f0ff62f8440141ab80f2395a0d3cadf11fa1c4207ac0f5036212bc2db89a51c16224416e888282db170c15f4103894600aa05fc9a5005500763ff8423102100360068513017e0074006801f025200ac1ac8e13139205b200fce1313920a7c00d8e4d0a22040c015801f03be05b625087ec803b0a7c0b681a71392007407d41a7817e003414f8ca102db06c407ac36f02d902fe05f8d37053e) (ReplayFast.packedGroup 6 0x2e7425a87f3174e03aa0d8c0f7025e3b5441441af833e183c31741a79c1606aa0cfc1a7033e22220d3c12f1052382c01581a7095a1fca0cfc12f033e20a20d3c0f7025e20a45d38889033f02e40d1880e825f03dc0cf81a70fe606bc097880f00360ab401588b50796230c2768380825f04bc0d780f71bc222240cf82df1079069e0d580f70a16067c0d388c301ee36b425d8711075e1c0c74288ac834f069c0d7c89705e2067a0d3c1a7035712b401541a781ee18ac25a8dbd1169067e07b8879034e225c0cf88c3026217b445a81a589460f2c015419f835622240cf887901ee1c3c6d581a50fe506ae41e8879034e225c1b280f703560bac46141ab834e225c43c81ab050a214c1508703052636ac725880f146622d20d5c1a7112e21e407b81ab118636ac40784fd17860bec3f941ab86ca0a4c19e860909f618ac6f18e7518b60a1a0d3c2f71079067e43c81b501ee069c1b981d3033d069e44b8dad01ee069c28587110e0606ac0d7880f04062ef446141af86da03da0d5c7150d1e1c44381887901ee18ac4618bbd101e272445a8b6b1c960bfc42982850a86219a0d3c87901ee00ac0d3862b1b5a230c3888703177a203c4e484a31169069e0158879006622246e283670f96219a0d2cdf9101d067e6358df90fe5060e17c87f282f30f641db412f9b56230a07fc15118b1033e2918ca50a3903260cc8a2709be09cc2c9823a814f0a4c07f8da280d703f400cc0ab0032029c1bc80af14aa0bcc17d805500d602a2057c0ab05d20432053c0ab1dce0bcc02a406b80da353a00cc285014e1bf46e08019016203dc0a9859d00d60d0c0124019814e02ac14286fd1aa619dc3398dc1009a161c76b8271170e02941bc812f0032060c05440a783e60a141b38179014e03dc058806b0b3a0ce405280c9015e272406784ed0c2e1c1c34482450486028c116842d1de90326053806b01ee0a14058817918c207cc2ce8e350e0e1a2437982451d36028c07884210876175a053c367067a05e407b828518c2013405381530192141401286e7084a0aac21084cf09ba0c9421d85bd04e617345d280c4814f05e414280b11d8e02bc0cf8d59040a032407880c1014e2a620cfc179007a011c097818d015105e62cb80f702e716f40b8ce550c45057620e84cf19710546295815082a71d444dc80f10162167c07b412d8902394a090c31d009a0ad205cc153134a02e4006850f025a04840aac4b5019d054e090802b003612b40544143895a0032097c12f14d205c452d412f82e605e455e41298e5e39e208bc00f05ee02aa085c01b02161a94015411587c200fc1d34017890e2c02006c00d002d0436006888681fb003443240f7801a22fa078c00d1155034e00684bc819f003445940c5801a209a058c00d10a102be006880c8157003441d40a9801a1fc2046c9cf090e289203ec4fd178600c2038c50b05710176305860d00b501161cc8a430c3211da018c0150519008e2098d80803b00344504015803a0a1400e81cb172e006c015802309fa32fc038844d003600ac00a80130229008e00e8b97003600ac4d2801f801a22ac432882708a622fa00ec01d003e13f400d8deb0055007e00d802b003a01c41a584fd05962e5c0d78667197e142c02281c70c12004c00d802b032e11341fa80f70766020c05883e9052202aa00ec00d10ee0bc444a401b803637e400f401b803601f400e801b01190076436801b80360ab400e80310046128c17182f312bd008e15681210046128c17989388047064c56680fd01da0ab46f0828500ba0cd42518dad06c61c44349870318ba008c1978e23051e0a9c32a823f05e6255202ec4a305e625ba00dc2f100360b8c43e401b85e200c402e801b0c1e17cc3178ba70152128c4a440a996462e9c2558381113e13b4278877313150176613828c80370bc400d4031801a21dc01882f1001d007602e8df9003a02a403ec2ad00f902a602e8df9003a21b4046c2f7105d01f6251887280f72cdc30a406b801a230200fc9c9003d017600e84a300aa00344e488b280ab003443b402392ea16742cd8972803b0bc400e885b055a015200ec01d0046017432680a3055a01ac5cb8335094622d40ae884c80d70cd425188b51d32229a02ec023066a225c2518891184e33b442380a3045e1a2c198401d801a2254156801c80470bc4011405589462182011c0550036008c02e862b07a9008e00d80550046017615684a3116d008e31589d50045015600d8031855a007e006801d894622ca00dc8991b660b92007c895001b07b402e800d03be075c1b987db001e00ac0948e0b003e103c3f2400f83da0152006c01b03da01740cf841103b6129c015800f1c16003403d87e4803701ac0f6803100fa006c02e801d0b820a14006401d80ba104414f801d0fb1006e02e808d0036104400ec60f003a382c258408d80ba231c0d3812e80fb00c40f68e1300b900c60f6806b011a01f4054820d015e2e5c006803111ce0e2c47f4031815e300c05180a902a600ac25080c5019e00c406988e305be2222069c8c501a61c0466188d8819f245c06988de818b2e5c47688d700620b7c47440af815e0a140d940af81521444227873d02a600ac1a080cf06ce065c14f833509420a145df8b2d0fda140c096830b17fa2eac2688d2f064a293c16385150506238c6ea88dc8153)))) (q (q (ReplayFast.packedGroup 6 0x200c27980eb0b7a10fc31287110e2a195c3208484847f003c285802b003612b43f3423b801e142c015801b177a200a11cc33f0acd08c624d83d9025d042e27b862b0686042c291422f833a066c0b3422383ae3352110cb0103be2be210dca870433131425288d1160d085628585230a3e0f646b74177894605da106c43f01d5082e0f8817782ee208a104c1ef005507a610481e903be2d4a104cb4f03562d82102cb5903be2d9a0ffc50b03620e1c09741f780fa003a00bc017159d034e1de80d283eb0ef41ca4001879a00020f9c443000107c6259800083df12ac00041e9878600020efc3bf0001054e2cb815282df13ac0b741dd84620c2a048ca110121071628581c4839713c4222405780ae072a0ecc2eb001d03a624780e882430c3c09041158aaa04520e3c0f11d81070e39285f8805b0cec0164169801205a20ddc1b11cad06ae1e48000834f115c1a68cc9027a02720bbc809039e22420afc55309bd056e1f4801f08961a420aac50b038d05062928cbe8267050440e81cd100504763018b7e822f01840af8bdd02b5042e606851f074a351207fc18d02ee003207ec58507da000207dc447000103c627d800e815f0eb400040a995622c4204bc50d001d01ae15c800e80ab0dbc5e7800e806316447438132803f0fac0dd8000803310d4000400f815e003c00f80a901560064007401f821602aa00cc9c902a9003e02a80190156003c01882ef0151006605580b900d6006400f406b815601ac1318b97050d02466008030803b12ec000c1c3003a000404b81aa80030244000889e812f0074048889f0a1e0ebc0ec80fc81230074048850d075e007404882c1114a03fc0d38805083238b4075889b050a097c0c8885c8003143400081dc8123024400e80f103be207a048c81f022e007404880fb026226e404b8d8e81f703ec0484117822e226a048c0f101fe069c402811d0122229208ec86f012f025c07ec00101f9025e40f811d03d200ca021c04d0086095405d819d012e089a0f4c1a7100a36ac00e862b022e265400e862b0002243472381f3132d047640f80ff003a00040d3880510fe07a40768bc703de18ac08e41ef83e200720f4c223103e21fc00e8001034e20145d185ed1b560476387890c81f70a1407d40ff803a03fc0f482c1103d03ee00e862b01f503fe334870b0cc22e7407f811d03d2069c402894d179a24ec5d68285127d07a633182a0823b03fc33182a1129d03fe07f801d01e2047466081e8823b007401584a3023a13dc44e411d803a322407fc01d0a1a07ba078c0010fd102c609b811c8003007405880f11b7a0f2c4d2889f01fe07d4611800083eb162c58940ff86ca159c0a486a50612062c76d82d281e3007405881a7100a03c407f8567174e378419f889f114a0a7c3c486fd164503fe07882e310fd03c605881f7113e07d40fb889f003a02c44c280f10ace378419f898712e2167458d80ff183e2e02078c0f103ef007405883691daa371401584a3130107d60198222816307d431580b083eb22940fa887f034e068c40240b1834e02c20fac1a701622e9c31588a5103e069c6d58804834f069c283801d03ea006c0158bf7197d07d63f481f50386007405c889f034e077e0f981de83eb070c05c881e83e7142c1d741f19b7a088a0d3c8a3003a07cc0d381f103ee07d473c886e83ef1c1c35f8701034e070c32680a303e607dc278840483ef2e740e180b91b4a252a0f8c1a7038627240f880b903e6207c69e82a0834f069c45241f58c2207c44e48c5d12fd069e0d38d6d0c5622320f9cd6d03e618ac0e141f3914a166c44d41f189da13c44c941ef875e11320f6c62f1da907a625a889c83bb0ebc006411783de070c00e83f703ba045c00681e90a1626a433081ec83df22942788dab135220143808bf9139221ba0f6c1b5113e18ac36b8aa5100a13cc2b4886e83d306d444f81df9c8e00aa08bc363036a227c1568de1100a13cc31287110e2e198c3388e5f024e061c07681131db2045a0eec1b5113e088c0ecc44d1981070e44681a785ee20ca0a2cd231da505060e981d90fed045e5e3898681fb227425a87e881e3227c11140c585260d9410d40ab8156045a058c633015701ac07880c5164e02bc0788f01003203c406280ab01fa0bf405840ab81e2031478089bb01560cfc075836506f6295407e862d0b7e0bcc02a80f90282036451b414185260d9419f89f70e2a1a3c2df835f044e03346b3822d0466047c640820b04da0b3403981b7028a15dc56e40f181e2045a086c33d1a9d03c6075836903ba04340d380a9028226945dc81c30056130c26780c700d616f416d826306c202c47278e8109560c3419f801d01e2159c082818b192a025422c8d0a834f07740d3810c83bb0ba405541db813e0c920ebc52f1dfd07562d78cd080bb017411c41d181d607444ab896c83a316742cd8952839715ac6834133826601245d141c79a1a147a0e2c59101ce361a0e0c5a903e906ee0dd83cf078629f20ddca7f078e2d7a0d9c5bd01d505be535816f15a106c62628d56835f2b040d08a90833f096c21c40259b420e8c35b80248307131c693412f894a32fa07bc52b131903ae07b812f105203ac46182c1112e067c5d38182833f222407b80eb118604bc41482c105ce225a075c1af033e225c07b812f105206c445a86b10e02) (q (ReplayFast.packedGroup 6 0x2060408e8f115d02060d2800e80f702044408e0b005601ec0a14081810221c403d82e100190206040888f001e008444082c1115e02e40d1880680f7003c040888f058222bc05c880709ea0cec5d3807b1101020600782f9001a2e9c17388808063006c42382f7105900be6de800e8037006c015802f005a2152017c01b005600c442680db102a00bc422836309da2f9c5de8bf90ff6210c07b808102ae085c143402f956a18d401740db934a12d43ef4031801e006c015850b01b620547058793108a031c1ae80eb006232e4186884a806313dc6448e0b005200c422640db81d6003c660843b0ba902f6660850b02923b94664818b0afa05e2017c00f096a34fc5de87df108637e43fd402d8796003a00dc0ff005a211c06d8843005e20546d687110e2e1c0c338801b0fbe04ac4e487fa8037003c00d81130ff606340858bbd10a900be0168847001e0da428682c1005e18740e18042805f12b43ef402d817a21541b9800f005e213401681ed102900b66d787170ce21c4433180bd10aa00bc1ab80e506e61cc400782f90fbe01f43fd84f5039e06e40168b88817b039442182e7108a36bc38b8671017a205476687df0ea603fe251884c817b003c5d380bc81cb036c178884681b7003c25687df00361fec19980db10aa13d43d4807b102a2e9c42240db801e37841718844817b0be43ef40a581962162049cdf90029010e0a985b5000d008619e800f00660d94149862b0086142c01080cd009a35fc04984f708ae16d43a880a50191024e1498365067a0a1404980bd1c2e053c0ab80ad033a30f2066c293067a331408640bd9aea0e6a049c4d509ae136422d8325019a09746404021801e010c28580330c560a4c19e802101260a1407c80db1aea0e6c1f4845708b6018c05e8cfc81b70d9419e8e170eb224dc0ab849307d21d8c5258d4e812703e400780330c5616d43a880a500860084149833d0126036c51a827481b70a4c1b2833d1c2e1d6449b8157092604b41f4409381b205b45ba4021801e00cc3158293067a00a42c580210b6a1d4408b80a502e209d46ba4021801e00cc2c580290086382c07b80210c560a4c1b2833d050a024c06d80e5064a359c128811b01fe385c53c801881ff03ac13f8c7f01fe2d5c5a6842f155503fe07f8a9b152a10bc54540ff87fe201c457885f03222ef206dcd7502e1024e07b803300420a4c19e8d4f04ae02b4052810713bd010e149833d0086036c0494043808600cc07f833d1a9e0484149803d1ca6047c0568a27033608bc09d8d110b89024e0078033008603e419e8d4f01ee008431582930126088408b8257015a046c083c9c5143626cc1ff81a1100d010e149833d0086036c08341178b6a1d4408d41078126162c00c8de914f2018c2e240e59446077c50d40db986a3b4a049c3b902e1010e00780f700660084315829306ca0cf40218093099613dc28d83250a8203e407e83e500ca02f41438763051102f614287630189024e0078033012603e4142833d01ee0d94149862b0042010c06c816d146e00cc07c828505260d9419e8325019a08cc11a8c8104761a445e780bd09be177423780e4817b146407e80db08d21d82049c33d01ee0d94149800f006618ac01080430b6a1d440528325012602f463140c983b6057a05ec1d70179024e149833d06ca0c9434880f9012614ac0eb876105aa09bc10f409385260cf41b28325006618ac04980bd84de0a1a049ccd1181e15fc2be8113020e11bc70b83e907ca11a408b85190191010e1918321009a0adc02185b50ea2001c6948a34808709842ac819e80430a4c1b2833d017a030409b8e690086008420a8285190e043415b8099044e03e40628d670d22132426880290ec60fa46ba87590926075c04940f7801e05ac27e81dd032e0cf4566811903660d9c0ec80f7171e37e432680b902c105ae0d9816b001e193405180b902de2084415881706c2189c38880eb0d7a072a0b7c00f159a04641b1826b10c2229c065830d01d505ae0078df9001a193456680b903b218ac1b289d501b2398c58f8c2b02d62b820b0c00d050a16d473181610ea230ac0b78bed000d03de1b382930392112414280f718de12743a88a4484d7003c6fc84b50019099e5aa8a4116d90996640822684bf07c441142598a360e3a000c9d70002299a02bc3b50031013e12c800116ae2ce4555805718e6013a10cc50b1812009c58341db83b6137a0f7c0ff189603f208dc11b16a902ae0f48cff16fd007605584f903de007400641ef8156052410c818a82bb0a4c19e85c50bb6062c0878d2a8157057405541718b8a33fc3ac415d89fa003a08dc1df16c502be0578b5e81bf3acc5844077805603ac00785bd03de01dc2cb817080ef00340ae8076806301c44de82c10a1a06646608c3b07e6101c06f8999023616bc15e803084bb11ac753425b985a157a12cc0011525094e55681df1555093601c8c568497077c54942498a7e2dfa123ca2f16fd091600d802a8487077c5ad40b3844201241e04095812a321405980d4847f06843fc82e9100108ee06b80d500ce3bb20d7c523001d064e11281ae8207003c2858102808b003c285802b05ca003c286881d06c6142c01586250e221c0c0c984cf098613340f784ad08961f9c11d8899008a1dca0c9c00f111e0fbc286881d06c6064c285802b047e) (ReplayFast.packedGroup 6 0x6dc09185f303d62ab2060c3d907c60644007816702fa135c24d818700be08bc03184331b2e0b3c11b8ce316ce09a46a5408b87b20f8c007816702fa135c26a8191093608bc1128b3b0866365c16782c904ee3a5c1bc80c080e70f64007816702fa116c26b849b00be0f8c117806300e62d3456b854f006e022c59d84331b2e0b3c11b81e516cd022e1128059058a022c6b2820f0ad6098c06c8b6481171a0461981fd053e17d45b3407387b20f8c595406381b602fc07a84570a7211e40bd80730111017e06d805f01ea14e409a405f807e017c2b181250281017e08a805f1656045406d805f007e2c040e0800100163544044841f01162ab40318ad7036e2cec11282c51265070608a80db00be01ac2148b6681830784127828c817702ec060809902e106ee24d857101b60872005c00b002602220d9cac303be2b120d8c3f900f505d60ba87f6835b07cc07541a580a606745eb412f88ae05ea012c05b01e2014c043805b01ea00940d281af01fa060409786fb00b6014c03d820d16dd02ae075843f00f5009601285590156016c02980f101ea06b4592849c835b09ec0c64025831a061c02d805301ea0094078808703560f940f440ab80b6014c078808700b603c407a85f3031a061c029802501560f940d5c49316fd02ae07885f3015506960248c3683471adc5bf419f8afa091a011cb5503562db2007c023001d024e049800e833708640074191842a003a0c1cee5001d05fe118800e82fb2c1c007417b9a72003a0bcc1bb001d056e0ad800e80e301c400741719a6a003a0aac155001d05be0e2800e8097012c007416b8582003a097c12f001d05060a0800e82c306c4007415f8306003a0aeca49001d033e067800e82af2a1c007414f954a003a0a6c203001d052e2c8800e82771dcc00741318c3a003a096ceed001d04ae098800e824b3be400741219c36003a08fc9bd001d046676a800e822f37e4007410b9bc2003a083c64d001d03fe5d3800e81f706b400740f59982003a077c525001d03b6644800e81cb17e400740db8a16003a05fc4f7001d02f6315800e8163112c007408f8a3e003a046c51d001d01f628d800e80eb1464007405389f2003a026c00f009a134419184db09ae132428f83c500a601d404982fb001901d600780530992134419184db09ae147c12c83c50c1216d43a88727045628d41f189aa80a7003c30484d10992147c26d832309ae0f140268053001e182426884c91bc9014e07b80eb00f620bc41f85bd066a0492026c00f09a20c8c26d84d70992147c12c83c5009a0c84305860900fa0594317807507c60f742d383d703160634070805301f20524046802b03ce001c09189af0082023c13081d080a7134426b8cdb092a00ac4d7808f0c2628a451084a300a6084a047c22b04521c84168874c80eb003c26884c90a3e0c8c26d84d704b20f1404780b100ea148451d40b1801e023c26884c90a3e0c8c26d84d704b2269c1ef860b09a20c5c304831d09ae28ec51e870501620b4c0a4818102420752058c609184614fc71881131951027607587f9010220fa047c00f09a20c8c26d84d70992147c12c83d903160eec51e408d9cda052a03ec00f09a20c8c26d84d70992147c12c808f00fa0f641f1812109a2135c3b18497011a00aa03ec00f09b60c8c26b84d10992147c1e2800d00fa003c26d832309ae1344264851f078a00340bd817f1339023e00784d10646136c26b84c90a3e09641e2804d0642182431780bd07b20f7c04e80bf0162023c7388d0108ee0384011826103aa03160a98006817f0e144e540bd801a132426b80bd070a02fc23d80ee817f270c0bd899a817b0034026832106461344264860909ae02c40478d0104c21d444d5817b13c902760768e3101dd007600e807a80330fa400c409187a6003a043c27919b101f60be899c80e7060473540258ab6021a011c45d160d005601180250c5e00040a4836503161a9405e8083010a03142bd8299050e005409140258c5a008e0008149001e08540c5401d81f603aa000c00108a20092000c0e50052009400081490a16146c67285290d4a361c583803b003a135405f80910046162c1024025829200940c5405b997e003a012c149001307fc0074001801e00046f080bd0011000607280010c5d00260078029029201cc2f94001801e01f428580e5029213ec30c861b0a3a11340008ce5004a03fc0048e09076e2c1a012c03f0049002622e80ff1ad600e4091824c8003003c072850b09f61474226861900fa2e9c014814901ea115c1ce80db1b0e17942f4809d0bfa2344665805b0b06004c004814d07e21be4103847518762ffc06c8579017631ec00040ff801e00a40a48073831601cc35240e5801e33940a4821a803b007454381490a52007465f849b0bf6090422680e502ba18ba072c1c1038d01ce0a4850b0a52125c26a849b0436090415886fb00da03646cb8e170b8a0c4c317859500e5036e28581490226361c2948e2a818703ac040c0c300f701ec4388081111e03dc40380db115e03940d1888081cb01ec43880810042223a06dc07b10e20204447800f0c561b5c0d288a681030bdc41a407b80f60bc4447407b80f60bd4006407b80f620840078081114e0ab440387a9115e378417188808103003c04088811bc222bc19a8b6b0e022e7403d8dad1041))) (q (ReplayFast.packedGroup 6 0xcf4166802700a601c40d28157091a003c00c83110289009e0138029007201440c6815b003235fc75f800f1d69009e014818b0926123408b8149031a00b406d8b7f0566009c537809c805300bc0c5818d01c200fc01680db0be600f408380290126042420481a901d22dfa01ec5f301c2048c02481ab003100be017818b028e0634070803f005a269406d8165065e01c40208111007901062f98123009201040238e930032332c6898a6f009e2a0a028c44d03dd003e0c6818b028e0b34087833d029200fc02d805100e2003c0d1405b833a036c00c80fd091a124c03e8b7f01c6076a017c18b02920634028801909262dfc071848d028e00fc06d80bf005e02dc0ce805b06ee00ba028c18b02920634348804916fe123c02880bf022600bc07383770316107c0ce803f01b6016e1bc81da80a3012429f83a8807f1324026805a806f05b406c833d0072045c015803f0332025c0b5812d023e0da409c8b79013604c45c78a5108be069401b403f805600e408b805d06ca042c149803f067a035c0b680d900be27044df8325045a014440b80511b5621a202fc0690742188a02ec02b02da036401c811700ba017c09f80a50c521c443818603171a2ef405e806880bf00e409f816d007206f4251888280bb20043fb8175037900e601c811300ba015e055803b8b9603aa01cc03b022600e201ec00f034d00ee089817b02c2015c7848113025e015c67b8c57007a017c08686030075017e089847d0bda02fc0bd84cd0c5e023a02bc113025e06142c5805680bb02c40bc402381b2008a02cc0d902da2e2a02ac0d901d6128c2de81e3106d0136187804c8097036413e8054808739cc40c403f8946202201dc24316d100e60c6803f18ad00c605e81ae8053012c1224025835e3c242c5833f07ba00942388029005600c401c401d89de00746214039806e12b4090800d177613ba01bc4a3006b22dc061880880630cfc0d78471005200ac0498142805305542b38cda804b0a1464e814d0256036c694802382da2e32010c133031d00765dd8a2e802b000c1d580db00a601ac000845708f2060c0a58029001d001600280db00d6053400a89a501ae03640b682870126027455982e9014a206a005c00b07be018c00280db029a01ac04182850b6a054c00e811700420274021825b0a7e0dc42c6401d8be62dda005c005010a000c1d580db02c2125c0a480db011a05841f280ef0a7e1252002c0030756036c1f18161006900060018001000a002c0c080230756162c1268221049608fc0d9400b8016000406d814d00060eac24d8c23043a00742c58005004a0a140b68b7a804b03ac0a88031023616740f888b6804704f40308181009603ec05a844c8017162c005401d8a4e05f2005c00500060eac11081f70016082c50c8ded1d1a0352007c0db083e123c0d24005807e0e9c35b811500020922001c0390006057c02f802502e2003c0118b4d16a200740128b5500762ca42a68af901b6023407884c9035e012c031848302ca02145ad8493030e2b545ac85f3006e0a7c02e8b39044a0b14002867503f207ec11e80bb1525001602c86470cba083c0028263036a06dc06b8aaa80bb061c219806d1b2d00ee01d849316b500ee0c38d6916b1008e35480db0072000c04680f102c2017c03184950cd62d3a007c0db0072000c02f8161001e008c1ed8035892a125c0a48cda8047008c1f2808501b6023407884cb099206bc03180351ae6061c20f849300762dfc2b08d63176a0dc45d48bc88077057c06b828704aa028201ac023006a0f941d880db011a132c0d7818102fe00ec14586010a7e178c05683708077008c042815f004a05c402580630076048c09b80eb00f610fc080403b81b6023407884cb099206bc16682af055208dc03f4035810a036c04680f109921a9400a80cf050a0804157806c80470f941d8808501b6023407884cb09920094025806300460524352801502fe0dac2fd80cf006a0b2401d8265056201b201dc1af0be615941bc805c806b0dac2dd89370245008e01283e5010a036c04680f102be05c40b0819b0046124c01d803501b62694067403b96da100459e8ad9058a258c4ae859b12c900d601a81b10b1900d603d83f904ce2b6c04a80a912660b1459f4023804a008c06d808d0906059425281811596119c01a81f50d5a1b3c06940238a9e152c599400f8072000c0af805f004a05c40b0804b00c6000400580891bd2066c108803d001e1aa401181b1165a2cf456380df0165003e0b080db092a162400782208073017c03180611d1a01940418ded000206ec110825315ae06dc12f4003800600ec0c3803901f60214000803d00be018c0398c0909261aa459a8acb16b6022c5a080b3844a119c494408b8116064c260408b88ce20da039cf09007600e407d80850002017c03180b3001f2d345628a9508ce068449482e91261000e02f848302ca02241ec83e3001e06045a68b01158a119c01a80d30d9a302c32c81f50a9e2d9c2a58b2b1ac62d8c14f80d100062a52007c08907c60f640c3800f1ad22d9a007c08907c60f645958089001e01ca01bc2b11a95003e2a480db01120f64007818700d6017c1f18063090605945a68ad70116030459d8059058a00dc6b2820f0ad6098c64f8b64806f00dc58086810d0630cc32f831503fa001411e829f16ce) (q (ReplayFast.packedGroup 5 0xe06d802b01b600140228009012e000c081882300720372001c009000e0d8c6d687170ce206e409380030315001e06d8009048a025c02281cf0056001c01c87ff05da319a004c00901b600ac0058e470b31002e00480db0056025c010800b09460624022400b83a60112004c0db0056025c25687da800f00040bb4005800212b403b4003800200140018083010a07dc02b80150056001c6338009162a331c2ab40099836075c66a8016800f015c001806b00020bdc0224003800e0eac0018cf6800f001c22680150411001e004802b0b16001a002c09715ee0012003c1ad015d00161458001800200143018007017a0d0c6c682850045001e007801b01d6000401580050c0609140038039094620241c188b6800f03ac003804b0b7a002a007c001000a180c142816d01b200dc005cb8b09de2df2002c10b01fe00041228005047200cc0034005800a0de408580ff06ca0004122800b050a001c01c80a7052628bc6688e5303020b5a003c01b000e03ac179887b0b3a05ca005c10b01fe000412280370016215c43488170f521ff2005c001048a042c01b80ff01b2035c0b6800b02ea01a406583610085002e55984ef156d001e409883f0ff21ea44174005800a00041044005800a002c00f80190162003c1bc807500fa14840c6818b009203840088301000a002c00c800f031a0004122818b01c2012400f80b106f201d403e85210022048c2368377017a013408e8105033a11cc0648d010132027c073800704c2054a008c001007235fc1d482b7019a14b414a81bf07ea047c0098162801f002c0c6800502b62e02005c00b00023054002818d0316038403783bb1832003c0b1816b0232067a007c36505aa0c242b3400b800230541228005031a062c070806f0776002c02980b101da03f40b4816307321d64091400b8002062c0378c190a6a14dc1dd818d01c20de41bb80bd182a001400580fd009a01d403e800f02c6066408f81bf09be117c01c807902b23ada007c0050eb216bc5bf400b831602ac1dd800507a22dc2002c0050016003c0c6858b01f2000412283650b1e0044058809102d2048a008c00f0016042c00e8087000e054c1428058801f001400082450b16003c03580b1012204ec04b83e702d20de40158555031a062c66780e102c6048c0c580670062002c2a2801d00aa0a140ca8346801f002c0008bf1001e0a1401b816d171613bc05e8024801f1424062400b8002088a002c573000200440c540018002162c03880568003003c016800100060eac06d80bf0072115c68d818303020c62000c00f0002002c00240018002003e01f80db031a062c0a380290072) (ReplayFast.packedGroup 3 0x4002807b000603ac2cd8da50e2a1bcc00440018002001c00280eb0006020403d87f7020e03dc05188190252072a000c007000a03ac001808100020034256802b00f6047c05c8e0b018e03cc4004003800a001c000800d095a00ac25a800b017a01ec07588b7000620ac08f8e0b018e03cc44540038006001c00580bd01d616f4002807b07de0394026843b08ae02fc000800d1b4a114c38a871710d21904338836708620eac0c181271cbe07344088197068203dc0b780c8801700140038001001a12d40018007029e05340ae80050069001e0758bf5000d002618180ea800f000c06740058006014c046843b0075))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21811 : (runProg 6 (evenMask 217) (s21811,get4 s21811 0) p21811).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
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
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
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
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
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
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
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
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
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
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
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
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h8 h28 h39 h44 h60 h63 h64 h72 h80 h84 h88 h103 h108 h120 h124 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u92 := (R u28 Z1413 28)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u39 Z2396 39) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u59 := (R u60 (R u44 (R u28 Z3062 28) 44) 60)
  have u58 := (R u60 (R u44 (R u28 Z3068 28) 44) 60)
  have u52 := (R u60 (R u44 (R u28 Z3072 28) 44) 60)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s21811 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4756 u8 8) u72 72),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z930 u84 84),Z6382,(R Z930 u84 84),(R Z930 u84 84)⟩,Z1945,(R (R Z3047 u124 124) u127 127)⟩,⟨⟨(R Z167 u8 8),(R (R Z4840 u8 8) u72 72),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1193,(R Z6869 u52 52),Z1193,Z1193⟩,(R Z2188 u108 108),Z3500⟩,⟨⟨Z489,Z4991,Z489,Z489⟩,⟨(R u29 Z1474 29),(R (R Z7455 u52 52) u80 80),(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u109 Z2361 109),Z3873⟩,⟨⟨Z593,Z5610,Z593,Z593⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z7841 u52 52) u58 58) u64 64),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2617 113),(R Z4107 u120 120)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4775 u8 8) u72 72),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z986 u84 84),(R Z6564 u59 59),(R Z986 u84 84),(R Z986 u84 84)⟩,Z1973,Z3209⟩,⟨⟨Z244,(R (R Z4863 u8 8) u72 72),Z244,Z244⟩,⟨(R u28 Z1309 28),(R (R Z7036 u59 59) u64 64),(R u28 Z1309 28),(R u28 Z1309 28)⟩,(R u44 Z2243 44),Z3615⟩,⟨⟨Z509,(R Z5057 u84 84),Z509,Z509⟩,⟨(R u93 Z1497 93),(R (R (R Z7486 u58 58) u59 59) u80 80),(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R Z2485 u80 80),(R (R Z3978 u8 8) u72 72)⟩,⟨⟨Z682,Z5978,Z682,Z682⟩,Z1759,Z2754,(R Z4239 u120 120)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4799 u8 8) u72 72),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1114,(R (R Z6672 u52 52) u64 64),Z1114,Z1114⟩,(R u39 Z2035 39),Z3335⟩,⟨⟨(R Z297 u72 72),(R (R Z4896 u8 8) u72 72),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u28 Z1362 28),(R Z7221 u52 52),(R u28 Z1362 28),(R u28 Z1362 28)⟩,(R (R (R u45 Z2312 45) u47 47) u61 61),Z3677⟩,⟨⟨Z544,(R Z5243 u120 120),Z544,Z544⟩,⟨(R u93 Z1529 93),(R (R Z7621 u52 52) u59 59),(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u113 Z2517 113),(R (R Z3999 u8 8) u72 72)⟩,⟨⟨Z768,Z6156,Z768,Z768⟩,Z1822,(R u39 Z2797 39),Z4564⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4819 u8 8) u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1146,(R Z6780 u80 80),Z1146,Z1146⟩,Z2136,Z3451⟩,⟨⟨(R u65 Z434 65),(R Z4947 u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u28 Z1416 28),(R Z7394 u64 64),(R u28 Z1416 28),(R u28 Z1416 28)⟩,Z2329,Z3759⟩,⟨⟨Z563,(R Z5357 u84 84),Z563,Z563⟩,⟨(R u63 (R u29 Z1568 29) 63),(R Z7773 u58 58),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,(R u113 Z2557 113),(R (R Z4028 u8 8) u72 72)⟩,⟨⟨(R Z799 u8 8),(R (R Z6328 u52 52) u80 80),(R Z799 u8 8),(R Z799 u8 8)⟩,Z1860,(R u113 Z2933 113),(R (R Z4737 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4761 u8 8) u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z934,(R Z6396 u59 59),Z934,Z934⟩,Z1954,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R (R Z190 u72 72) u84 84),(R (R (R Z4845 u8 8) u72 72) u120 120),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨(R (R u88 (R Z1251 u72 72) 88) u120 120),(R Z6879 u59 59),(R (R u88 (R Z1251 u72 72) 88) u120 120),(R (R u88 (R Z1251 u72 72) 88) u120 120)⟩,(R (R Z2215 u47 47) u59 59),Z3531⟩,⟨⟨Z496,Z5007,Z496,Z496⟩,⟨(R u93 Z1485 93),(R (R Z7462 u52 52) u80 80),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u109 Z2365 109),Z3878⟩,⟨⟨(R (R Z615 u92 92) u108 108),(R Z5634 u120 120),(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z7848 u59 59) u64 64),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R (R Z2678 u84 84) u124 124),Z4152⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4780 u8 8) u72 72) u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u28 Z997 28),(R Z6596 u59 59),(R u28 Z997 28),(R u28 Z997 28)⟩,(R u39 Z1983 39),(R u63 (R (R (R Z3237 u47 47) u59 59) u61 61) 63)⟩,⟨⟨(R Z269 u8 8),(R (R Z4870 u8 8) u72 72),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1341,(R (R Z7081 u64 64) u80 80),Z1341,Z1341⟩,(R u44 Z2249 44),Z3632⟩,⟨⟨Z518,(R Z5081 u84 84),Z518,Z518⟩,⟨(R u29 Z1501 29),(R Z7525 u52 52),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u49 Z2505 49),(R (R Z3983 u8 8) u72 72)⟩,⟨⟨Z715,Z6010,Z715,Z715⟩,Z1763,Z2777,Z4336⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4803 u8 8) u72 72),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1120,(R Z6681 u59 59),Z1120,Z1120⟩,Z2044,Z3351⟩,⟨⟨(R u39 Z316 39),Z4908,(R u39 Z316 39),(R u39 Z316 39)⟩,⟨Z1401,(R Z7271 u64 64),Z1401,Z1401⟩,(R u109 Z2316 109),Z3707⟩,⟨⟨Z548,Z5261,Z548,Z548⟩,⟨(R u93 Z1533 93),(R Z7629 u64 64),(R u93 Z1533 93),(R u93 Z1533 93)⟩,Z2522,(R (R Z4007 u8 8) u72 72)⟩,⟨⟨(R Z774 u80 80),Z6214,(R Z774 u80 80),(R Z774 u80 80)⟩,(R u44 Z1829 44),(R (R Z2836 u103 103) u120 120),Z4584⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4824 u8 8) u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1170 u24 24),(R Z6788 u80 80),(R Z1170 u24 24),(R Z1170 u24 24)⟩,(R Z2161 u58 58),Z3458⟩,⟨⟨(R u65 Z447 65),Z4954,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u60 (R u28 Z1422 28) 60),(R (R Z7405 u52 52) u80 80),(R u60 (R u28 Z1422 28) 60),(R u60 (R u28 Z1422 28) 60)⟩,(R u45 Z2333 45),Z3764⟩,⟨⟨(R u44 Z569 44),(R Z5377 u84 84),(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R u93 Z1582 93),(R (R Z7785 u52 52) u59 59),(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u49 Z2587 49),(R (R (R Z4034 u8 8) u72 72) u120 120)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z6336 u80 80),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R Z1868 u108 108),Z2989,(R (R Z4741 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4766 u8 8) u72 72),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z959,Z6430,Z959,Z959⟩,Z1962,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z194,(R (R Z4852 u8 8) u72 72),Z194,Z194⟩,⟨(R u29 Z1255 29),(R Z6965 u52 52),(R u29 Z1255 29),(R u29 Z1255 29)⟩,Z2232,Z3543⟩,⟨⟨Z500,(R Z5025 u120 120),Z500,Z500⟩,⟨(R u93 Z1489 93),(R (R Z7474 u52 52) u80 80),(R u93 Z1489 93),(R u93 Z1489 93)⟩,Z2435,Z3882⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5738,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,Z1734,(R u113 Z2713 113),(R Z4175 u120 120)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4788 u8 8) u72 72) u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 Z1070 93),(R Z6624 u59 59),(R u93 Z1070 93),(R u93 Z1070 93)⟩,(R (R u39 Z1998 39) u47 47),(R (R Z3313 u124 124) u127 127)⟩,⟨⟨Z283,(R (R Z4883 u8 8) u72 72),Z283,Z283⟩,⟨Z1352,(R Z7158 u52 52),Z1352,Z1352⟩,(R u44 Z2255 44),Z3641⟩,⟨⟨Z534,Z5131,Z534,Z534⟩,⟨(R u29 Z1505 29),(R Z7544 u59 59),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u113 Z2509 113),(R (R Z3989 u8 8) u72 72)⟩,⟨⟨(R Z721 u80 80),(R Z6042 u80 80),(R Z721 u80 80),(R Z721 u80 80)⟩,Z1799,(R Z2782 u120 120),Z4491⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4808 u8 8) u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 Z1125 88),(R Z6696 u59 59),(R u88 Z1125 88),(R u88 Z1125 88)⟩,(R (R (R Z2081 u72 72) u103 103) u120 120),Z3359⟩,⟨⟨(R Z347 u72 72),Z4925,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1406,(R Z7303 u80 80),Z1406,Z1406⟩,(R u109 Z2320 109),Z3733⟩,⟨⟨Z555,(R Z5294 u120 120),Z555,Z555⟩,⟨Z1553,(R Z7742 u52 52),Z1553,Z1553⟩,(R u113 Z2549 113),(R (R Z4012 u8 8) u72 72)⟩,⟨⟨Z781,Z6274,Z781,Z781⟩,Z1845,(R (R (R Z2862 u24 24) u52 52) u64 64),Z4615⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4829 u8 8) u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 Z1175 88),Z6802,(R u88 Z1175 88),(R u88 Z1175 88)⟩,Z2179,Z3465⟩,⟨⟨Z472,(R Z4962 u120 120),Z472,Z472⟩,⟨(R u60 (R u28 Z1426 28) 60),(R (R Z7417 u52 52) u80 80),(R u60 (R u28 Z1426 28) 60),(R u60 (R u28 Z1426 28) 60)⟩,(R u45 Z2337 45),Z3827⟩,⟨⟨(R u28 Z577 28),Z5433,(R u28 Z577 28),(R u28 Z577 28)⟩,⟨(R Z1604 u127 127),(R (R Z7806 u52 52) u59 59),(R Z1604 u127 127),(R Z1604 u127 127)⟩,(R u113 Z2603 113),(R (R Z4043 u8 8) u72 72)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z6344 u59 59) u80 80),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R u109 Z1905 109),(R Z2994 u124 124),(R (R Z4746 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4771 u8 8) u72 72),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z980,(R Z6444 u59 59),Z980,Z980⟩,Z1967,Z3195⟩,⟨⟨(R u65 Z227 65),(R (R Z4857 u8 8) u72 72),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1292 93),(R Z7022 u52 52),(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R Z2238 u108 108),Z3595⟩,⟨⟨Z504,(R Z5043 u120 120),Z504,Z504⟩,⟨(R u93 Z1493 93),(R (R Z7481 u59 59) u80 80),(R u93 Z1493 93),(R u93 Z1493 93)⟩,Z2469,Z3886⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z5798 u120 120),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,Z1749,Z2744,Z4215⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4793 u8 8) u72 72) u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u93 Z1083 93),(R Z6660 u52 52),(R u93 Z1083 93),(R u93 Z1083 93)⟩,(R (R u39 Z2003 39) u47 47),Z3320⟩,⟨⟨Z293,(R (R Z4889 u8 8) u72 72),Z293,Z293⟩,⟨(R Z1356 u92 92),(R Z7168 u59 59),(R Z1356 u92 92),(R Z1356 u92 92)⟩,(R u60 (R u44 Z2261 44) 60),Z3649⟩,⟨⟨Z539,(R Z5201 u84 84),Z539,Z539⟩,⟨(R u29 Z1509 29),(R Z7591 u52 52),(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u113 Z2513 113),(R (R Z3994 u8 8) u72 72)⟩,⟨⟨(R Z747 u47 47),(R Z6146 u52 52),(R Z747 u47 47),(R Z747 u47 47)⟩,Z1815,(R Z2786 u120 120),Z4547⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4814 u8 8) u72 72),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u88 Z1135 88),(R Z6749 u80 80),(R u88 Z1135 88),(R u88 Z1135 88)⟩,(R u109 Z2116 109),Z3413⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R Z4940 u84 84),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨(R Z1410 u92 92),(R Z7371 u52 52),(R Z1410 u92 92),(R Z1410 u92 92)⟩,(R u109 Z2324 109),Z3739⟩,⟨⟨Z559,(R Z5330 u84 84),Z559,Z559⟩,⟨(R u29 Z1564 29),(R (R Z7756 u52 52) u58 58),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u113 Z2553 113),(R (R Z4022 u8 8) u72 72)⟩,⟨⟨Z789,(R Z6312 u80 80),Z789,Z789⟩,Z1851,(R (R (R Z2916 u58 58) u59 59) u61 61),(R (R Z4733 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z163 u8 8),(R (R (R Z4834 u8 8) u72 72) u120 120),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u88 Z1181 88),(R Z6817 u64 64),(R u88 Z1181 88),(R u88 Z1181 88)⟩,(R Z2184 u108 108),Z3493⟩,⟨⟨Z483,Z4979,Z483,Z483⟩,⟨(R u60 (R u28 Z1432 28) 60),(R (R Z7447 u52 52) u80 80),(R u60 (R u28 Z1432 28) 60),(R u60 (R u28 Z1432 28) 60)⟩,(R u109 Z2357 109),Z3854⟩,⟨⟨(R u28 Z582 28),Z5566,(R u28 Z582 28),(R u28 Z582 28)⟩,⟨(R u88 Z1647 88),(R (R Z7835 u52 52) u59 59),(R u88 Z1647 88),(R u88 Z1647 88)⟩,(R u113 Z2613 113),Z4083⟩,⟨⟨Z905,Z6352,Z905,Z905⟩,Z1936,(R Z2998 u124 124),(R (R (R Z4752 u8 8) u72 72) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4757 u8 8) u72 72),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z931 u84 84),Z6384,(R Z931 u84 84),(R Z931 u84 84)⟩,Z1946,(R (R Z3048 u124 124) u127 127)⟩,⟨⟨Z176,(R (R Z4842 u8 8) u72 72),Z176,Z176⟩,⟨Z1200,(R (R Z6871 u52 52) u58 58),Z1200,Z1200⟩,Z2189,Z3503⟩,⟨⟨Z491,Z5003,Z491,Z491⟩,⟨(R u29 Z1475 29),(R Z7457 u80 80),(R u29 Z1475 29),(R u29 Z1475 29)⟩,(R u109 Z2362 109),Z3874⟩,⟨⟨(R (R Z612 u80 80) u92 92),Z5612,(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z7844 u59 59),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R (R Z2675 u120 120) u124 124),Z4115⟩⟩,⟨⟨⟨Z35,(R (R Z4777 u8 8) u72 72),Z35,Z35⟩,⟨Z988,(R Z6578 u52 52),Z988,Z988⟩,Z1974,(R (R u63 (R (R (R Z3232 u47 47) u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z247,(R (R (R Z4864 u8 8) u72 72) u120 120),Z247,Z247⟩,⟨(R u28 Z1318 28),(R Z7073 u80 80),(R u28 Z1318 28),(R u28 Z1318 28)⟩,(R u60 (R u44 Z2245 44) 60),Z3618⟩,⟨⟨Z510,Z5058,Z510,Z510⟩,⟨(R u93 Z1498 93),(R (R (R Z7487 u58 58) u64 64) u80 80),(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R (R Z2486 u80 80) u108 108),(R (R Z3979 u8 8) u72 72)⟩,⟨⟨Z692,Z5996,Z692,Z692⟩,Z1760,Z2768,Z4247⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4800 u8 8) u72 72),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1117 u24 24),Z6674,(R Z1117 u24 24),(R Z1117 u24 24)⟩,(R u39 Z2036 39),Z3337⟩,⟨⟨Z298,(R (R (R Z4899 u8 8) u72 72) u120 120),Z298,Z298⟩,⟨(R u28 Z1365 28),(R Z7251 u52 52),(R u28 Z1365 28),(R u28 Z1365 28)⟩,(R u109 Z2313 109),Z3682⟩,⟨⟨Z545,Z5245,Z545,Z545⟩,⟨(R u93 Z1530 93),(R (R Z7622 u52 52) u64 64),(R u93 Z1530 93),(R u93 Z1530 93)⟩,(R u113 Z2518 113),(R (R Z4002 u8 8) u72 72)⟩,⟨⟨(R Z771 u80 80),(R Z6176 u80 80),(R Z771 u80 80),(R Z771 u80 80)⟩,(R u44 Z1823 44),(R u63 (R u39 Z2807 39) 63),Z4567⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4820 u8 8) u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1148,(R Z6784 u80 80),Z1148,Z1148⟩,(R u44 Z2138 44),Z3452⟩,⟨⟨(R u65 Z440 65),(R (R Z4948 u84 84) u120 120),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u60 (R u28 Z1417 28) 60),(R (R Z7396 u58 58) u64 64),(R u60 (R u28 Z1417 28) 60),(R u60 (R u28 Z1417 28) 60)⟩,(R u45 Z2330 45),Z3761⟩,⟨⟨Z564,(R (R Z5359 u84 84) u120 120),Z564,Z564⟩,⟨(R u63 (R u29 Z1569 29) 63),(R Z7782 u52 52),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,(R u113 Z2558 113),(R (R Z4030 u8 8) u72 72)⟩,⟨⟨(R Z802 u8 8),(R Z6330 u80 80),(R Z802 u8 8),(R Z802 u8 8)⟩,Z1863,(R u113 Z2934 113),(R (R Z4738 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4762 u8 8) u72 72),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z936,Z6418,Z936,Z936⟩,Z1956,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R Z191 u84 84),(R (R Z4847 u8 8) u72 72),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R (R u88 (R (R Z1252 u72 72) u84 84) 88) u120 120),(R Z6895 u52 52),(R (R u88 (R (R Z1252 u72 72) u84 84) 88) u120 120),(R (R u88 (R (R Z1252 u72 72) u84 84) 88) u120 120)⟩,Z2229,Z3534⟩,⟨⟨Z497,Z5010,Z497,Z497⟩,⟨(R u93 Z1486 93),(R Z7463 u80 80),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u109 Z2409 109),Z3879⟩,⟨⟨(R (R (R Z616 u80 80) u92 92) u108 108),Z5718,(R (R (R Z616 u80 80) u92 92) u108 108),(R (R (R Z616 u80 80) u92 92) u108 108)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z7849 u58 58) u59 59),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R (R (R Z2679 u84 84) u120 120) u124 124),Z4155⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4782 u8 8) u72 72),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u28 Z1003 28),(R Z6600 u64 64),(R u28 Z1003 28),(R u28 Z1003 28)⟩,(R u39 Z1984 39),Z3306⟩,⟨⟨(R Z270 u8 8),(R (R Z4871 u8 8) u72 72),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1342,(R Z7131 u52 52),Z1342,Z1342⟩,(R u60 (R u44 Z2250 44) 60),Z3633⟩,⟨⟨Z519,Z5089,Z519,Z519⟩,⟨(R u29 Z1502 29),(R Z7533 u52 52),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u113 Z2506 113),(R (R Z3984 u8 8) u72 72)⟩,⟨⟨(R Z718 u80 80),Z6012,(R Z718 u80 80),(R Z718 u80 80)⟩,Z1765,Z2778,(R Z4356 u120 120)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4804 u8 8) u72 72),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1121 u24 24),(R Z6682 u59 59),(R Z1121 u24 24),(R Z1121 u24 24)⟩,Z2067,Z3352⟩,⟨⟨(R u39 Z320 39),Z4909,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1402,(R (R Z7281 u52 52) u59 59),Z1402,Z1402⟩,(R u109 Z2317 109),Z3719⟩,⟨⟨Z550,Z5268,Z550,Z550⟩,⟨(R u93 Z1534 93),(R (R Z7631 u58 58) u64 64),(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u49 Z2528 49),(R (R Z4008 u8 8) u72 72)⟩,⟨⟨Z776,(R Z6224 u58 58),Z776,Z776⟩,Z1831,(R (R (R Z2837 u103 103) u120 120) u127 127),Z4596⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4826 u8 8) u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1171 u24 24),(R Z6789 u80 80),(R Z1171 u24 24),(R Z1171 u24 24)⟩,Z2170,Z3460⟩,⟨⟨Z455,Z4955,Z455,Z455⟩,⟨(R u60 (R u28 Z1423 28) 60),(R (R Z7409 u59 59) u80 80),(R u60 (R u28 Z1423 28) 60),(R u60 (R u28 Z1423 28) 60)⟩,(R u45 Z2334 45),Z3765⟩,⟨⟨(R u28 Z571 28),(R (R Z5378 u84 84) u120 120),(R u28 Z571 28),(R u28 Z571 28)⟩,⟨(R u93 Z1590 93),(R Z7789 u59 59),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u49 Z2588 49),(R (R (R Z4035 u8 8) u72 72) u120 120)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z6338 u58 58) u80 80),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R Z1869 u108 108),Z2990,(R (R Z4742 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z4768 u8 8) u72 72) u84 84),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z960,Z6432,Z960,Z960⟩,Z1963,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R u1 Z195 1),(R (R Z4853 u8 8) u72 72),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1281 93),(R Z6995 u52 52),(R u93 Z1281 93),(R u93 Z1281 93)⟩,Z2235,Z3564⟩,⟨⟨Z501,Z5027,Z501,Z501⟩,⟨(R u93 Z1490 93),(R (R (R Z7476 u52 52) u58 58) u80 80),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u44 Z2448 44),Z3883⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5754,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,Z1735,(R u113 Z2726 113),(R Z4176 u120 120)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4789 u8 8) u72 72) u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u93 Z1076 93),(R Z6654 u52 52),(R u93 Z1076 93),(R u93 Z1076 93)⟩,(R (R u39 Z1999 39) u47 47),(R (R (R Z3315 u120 120) u124 124) u127 127)⟩,⟨⟨Z290,(R (R Z4884 u8 8) u72 72),Z290,Z290⟩,⟨Z1353,(R Z7159 u52 52),Z1353,Z1353⟩,(R u60 (R u44 Z2256 44) 60),Z3642⟩,⟨⟨Z535,(R Z5196 u84 84),Z535,Z535⟩,⟨(R u29 Z1506 29),(R Z7552 u52 52),(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u113 Z2510 113),(R (R Z3990 u8 8) u72 72)⟩,⟨⟨Z722,(R Z6078 u52 52),Z722,Z722⟩,Z1800,(R Z2783 u120 120),Z4519⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R Z4809 u8 8) u72 72) u120 120),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 Z1132 88),(R Z6700 u64 64),(R u88 Z1132 88),(R u88 Z1132 88)⟩,(R u45 Z2084 45),Z3373⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4930,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R Z1407 u92 92),(R (R Z7305 u59 59) u80 80),(R Z1407 u92 92),(R Z1407 u92 92)⟩,(R u109 Z2321 109),Z3735⟩,⟨⟨Z556,(R Z5318 u84 84),Z556,Z556⟩,⟨(R u29 Z1555 29),(R Z7745 u58 58),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u113 Z2550 113),(R (R Z4014 u8 8) u72 72)⟩,⟨⟨Z783,(R Z6294 u80 80),Z783,Z783⟩,Z1847,(R (R Z2864 u24 24) u64 64),Z4651⟩⟩,⟨⟨⟨Z139,(R (R Z4831 u8 8) u72 72),Z139,Z139⟩,⟨(R u88 Z1177 88),(R Z6805 u64 64),(R u88 Z1177 88),(R u88 Z1177 88)⟩,Z2180,Z3471⟩,⟨⟨Z475,Z4968,Z475,Z475⟩,⟨(R u60 (R u28 Z1428 28) 60),(R (R Z7421 u59 59) u80 80),(R u60 (R u28 Z1428 28) 60),(R u60 (R u28 Z1428 28) 60)⟩,(R u45 Z2338 45),Z3829⟩,⟨⟨(R u28 Z579 28),Z5474,(R u28 Z579 28),(R u28 Z579 28)⟩,⟨Z1606,(R Z7810 u59 59),Z1606,Z1606⟩,(R u113 Z2604 113),(R (R Z4044 u8 8) u72 72)⟩,⟨⟨Z883,(R (R Z6346 u64 64) u80 80),Z883,Z883⟩,(R u109 Z1906 109),(R Z2995 u124 124),(R (R (R Z4747 u8 8) u72 72) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4772 u8 8) u72 72),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z983 u84 84),(R Z6546 u52 52),(R Z983 u84 84),(R Z983 u84 84)⟩,Z1969,Z3197⟩,⟨⟨(R u65 Z232 65),(R (R Z4859 u8 8) u72 72),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1293 93),(R Z7023 u52 52),(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R Z2239 u108 108),Z3596⟩,⟨⟨Z505,Z5045,Z505,Z505⟩,⟨(R u93 Z1494 93),(R (R Z7482 u64 64) u80 80),(R u93 Z1494 93),(R u93 Z1494 93)⟩,Z2475,(R (R Z3974 u8 8) u72 72)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5964,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,Z1751,Z2748,Z4219⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4794 u8 8) u72 72) u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1091,(R (R Z6664 u52 52) u58 58),Z1091,Z1091⟩,Z2030,Z3323⟩,⟨⟨(R Z294 u72 72),(R (R (R Z4890 u8 8) u72 72) u120 120),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R Z1357 u92 92),(R Z7169 u64 64),(R Z1357 u92 92),(R Z1357 u92 92)⟩,(R u60 (R u44 Z2262 44) 60),Z3671⟩,⟨⟨Z541,Z5212,Z541,Z541⟩,⟨(R u29 Z1510 29),(R Z7599 u52 52),(R u29 Z1510 29),(R u29 Z1510 29)⟩,(R u113 Z2514 113),(R (R Z3995 u8 8) u72 72)⟩,⟨⟨(R Z748 u47 47),(R Z6148 u52 52),(R Z748 u47 47),(R Z748 u47 47)⟩,(R Z1817 u103 103),Z2787,Z4555⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4815 u8 8) u72 72),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u88 Z1136 88),Z6759,(R u88 Z1136 88),(R u88 Z1136 88)⟩,(R u109 Z2121 109),Z3417⟩,⟨⟨(R Z352 u103 103),(R Z4942 u84 84),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R Z1411 u92 92),(R Z7383 u52 52),(R Z1411 u92 92),(R Z1411 u92 92)⟩,(R u109 Z2325 109),Z3741⟩,⟨⟨Z560,(R Z5353 u84 84),Z560,Z560⟩,⟨(R u29 Z1565 29),(R (R Z7757 u52 52) u59 59),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u113 Z2554 113),(R (R Z4023 u8 8) u72 72)⟩,⟨⟨Z790,(R Z6314 u80 80),Z790,Z790⟩,Z1854,(R u113 Z2921 113),(R (R Z4734 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R Z4836 u8 8) u72 72),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u88 Z1183 88),(R Z6842 u52 52),(R u88 Z1183 88),(R u88 Z1183 88)⟩,(R Z2185 u108 108),Z3495⟩,⟨⟨Z485,Z4980,Z485,Z485⟩,⟨(R u60 (R u28 Z1433 28) 60),(R (R Z7451 u59 59) u80 80),(R u60 (R u28 Z1433 28) 60),(R u60 (R u28 Z1433 28) 60)⟩,(R u109 Z2358 109),Z3861⟩,⟨⟨(R u44 Z583 44),(R Z5568 u120 120),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R (R Z1655 u80 80) u92 92),(R (R Z7837 u52 52) u58 58),(R (R Z1655 u80 80) u92 92),(R (R Z1655 u80 80) u92 92)⟩,(R u113 Z2614 113),Z4087⟩,⟨⟨Z906,Z6368,Z906,Z906⟩,Z1937,Z3041,(R (R Z4753 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4758 u8 8) u72 72),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z932 u84 84),Z6386,(R Z932 u84 84),(R Z932 u84 84)⟩,Z1948,(R (R Z3050 u124 124) u127 127)⟩,⟨⟨Z182,(R (R Z4843 u8 8) u72 72),Z182,Z182⟩,⟨(R u88 Z1229 88),(R (R Z6873 u52 52) u64 64),(R u88 Z1229 88),(R u88 Z1229 88)⟩,(R u44 Z2191 44),Z3505⟩,⟨⟨Z492,Z5005,Z492,Z492⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R Z7459 u59 59) u80 80),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,(R u109 Z2363 109),Z3875⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R Z5613 u120 120),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z7846 u58 58) u59 59),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R (R (R Z2676 u84 84) u120 120) u124 124),Z4147⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4778 u8 8) u72 72),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u28 Z991 28),(R Z6580 u52 52),(R u28 Z991 28),(R u28 Z991 28)⟩,Z1975,(R (R u63 (R (R (R Z3234 u47 47) u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z256,(R (R Z4866 u8 8) u72 72),Z256,Z256⟩,⟨(R u28 Z1321 28),(R Z7078 u80 80),(R u28 Z1321 28),(R u28 Z1321 28)⟩,(R u44 Z2246 44),Z3619⟩,⟨⟨Z511,(R Z5069 u120 120),Z511,Z511⟩,⟨(R u93 Z1499 93),(R Z7495 u52 52),(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R (R Z2487 u80 80) u108 108),(R (R Z3980 u8 8) u72 72)⟩,⟨⟨Z694,(R Z6006 u52 52),Z694,Z694⟩,Z1761,Z2769,(R Z4280 u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4801 u8 8) u72 72),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1118 u24 24),Z6676,(R Z1118 u24 24),(R Z1118 u24 24)⟩,(R u39 Z2038 39),Z3339⟩,⟨⟨(R Z299 u72 72),(R Z4905 u84 84),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R u28 Z1368 28),(R Z7259 u52 52),(R u28 Z1368 28),(R u28 Z1368 28)⟩,(R u109 Z2314 109),Z3684⟩,⟨⟨Z546,Z5247,Z546,Z546⟩,⟨(R u93 Z1531 93),(R Z7625 u59 59),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u113 Z2519 113),(R (R Z4003 u8 8) u72 72)⟩,⟨⟨(R Z772 u80 80),(R Z6210 u52 52),(R Z772 u80 80),(R Z772 u80 80)⟩,Z1825,(R (R (R Z2834 u103 103) u120 120) u127 127),(R Z4576 u120 120)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4821 u8 8) u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1165,(R Z6785 u80 80),Z1165,Z1165⟩,(R u44 Z2147 44),Z3455⟩,⟨⟨(R u65 Z441 65),Z4952,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u28 Z1419 28),(R (R Z7397 u59 59) u64 64),(R u28 Z1419 28),(R u28 Z1419 28)⟩,(R u45 Z2331 45),Z3762⟩,⟨⟨Z565,(R Z5361 u84 84),Z565,Z565⟩,⟨(R u93 Z1580 93),(R Z7783 u52 52),(R u93 Z1580 93),(R u93 Z1580 93)⟩,Z2574,(R (R Z4031 u8 8) u72 72)⟩,⟨⟨(R Z803 u8 8),(R Z6332 u80 80),(R Z803 u8 8),(R Z803 u8 8)⟩,(R Z1865 u108 108),Z2978,(R (R Z4739 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4763 u8 8) u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z941,(R Z6426 u52 52),Z941,Z941⟩,Z1960,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R (R Z192 u72 72) u84 84),(R (R Z4849 u8 8) u72 72),(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,⟨(R (R u88 (R (R Z1253 u72 72) u84 84) 88) u120 120),(R Z6941 u80 80),(R (R u88 (R (R Z1253 u72 72) u84 84) 88) u120 120),(R (R u88 (R (R Z1253 u72 72) u84 84) 88) u120 120)⟩,Z2230,Z3538⟩,⟨⟨Z498,Z5019,Z498,Z498⟩,⟨(R u93 Z1487 93),(R (R Z7466 u59 59) u80 80),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u109 Z2412 109),Z3880⟩,⟨⟨(R (R (R Z617 u80 80) u92 92) u108 108),Z5732,(R (R (R Z617 u80 80) u92 92) u108 108),(R (R (R Z617 u80 80) u92 92) u108 108)⟩,⟨Z1712,(R (R Z7851 u59 59) u64 64),Z1712,Z1712⟩,(R (R (R Z2680 u84 84) u120 120) u124 124),Z4156⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4784 u8 8) u72 72) u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1042,(R Z6608 u52 52),Z1042,Z1042⟩,(R u39 Z1987 39),(R (R (R Z3311 u120 120) u124 124) u127 127)⟩,⟨⟨Z281,(R (R (R Z4872 u8 8) u72 72) u120 120),Z281,Z281⟩,⟨Z1343,(R Z7139 u52 52),Z1343,Z1343⟩,(R u60 (R u44 Z2252 44) 60),Z3637⟩,⟨⟨Z528,Z5100,Z528,Z528⟩,⟨(R u29 Z1503 29),(R Z7540 u52 52),(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u113 Z2507 113),(R (R (R Z3986 u8 8) u72 72) u84 84)⟩,⟨⟨(R Z719 u80 80),Z6016,(R Z719 u80 80),(R Z719 u80 80)⟩,(R u39 Z1770 39),Z2780,Z4447⟩⟩,⟨⟨⟨Z88,(R (R Z4806 u8 8) u72 72),Z88,Z88⟩,⟨(R u88 Z1122 88),(R Z6684 u59 59),(R u88 Z1122 88),(R u88 Z1122 88)⟩,(R (R (R Z2079 u72 72) u103 103) u120 120),Z3353⟩,⟨⟨Z340,(R Z4917 u120 120),Z340,Z340⟩,⟨Z1403,(R Z7285 u59 59),Z1403,Z1403⟩,(R u109 Z2318 109),Z3726⟩,⟨⟨Z551,(R Z5273 u120 120),Z551,Z551⟩,⟨(R u93 Z1535 93),(R Z7735 u52 52),(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u49 Z2529 49),(R (R Z4010 u8 8) u72 72)⟩,⟨⟨Z778,Z6240,Z778,Z778⟩,(R u44 Z1833 44),(R (R (R Z2838 u103 103) u120 120) u127 127),Z4599⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4827 u8 8) u72 72),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1172 u24 24),(R (R Z6791 u59 59) u80 80),(R Z1172 u24 24),(R Z1172 u24 24)⟩,Z2171,Z3462⟩,⟨⟨Z459,Z4959,Z459,Z459⟩,⟨(R u28 Z1424 28),(R (R Z7410 u64 64) u80 80),(R u28 Z1424 28),(R u28 Z1424 28)⟩,(R u45 Z2335 45),Z3823⟩,⟨⟨(R u28 Z573 28),(R Z5388 u84 84),(R u28 Z573 28),(R u28 Z573 28)⟩,⟨(R u93 Z1591 93),(R Z7803 u52 52),(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u49 Z2591 49),(R (R (R Z4036 u8 8) u72 72) u120 120)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z6341 u59 59) u80 80),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R Z1870 u108 108),Z2991,(R (R Z4744 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4769 u8 8) u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z962,Z6434,Z962,Z962⟩,Z1964,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R u65 Z221 65),(R (R Z4854 u8 8) u72 72),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1286 93),(R Z7003 u52 52),(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R Z2236 u108 108),Z3589⟩,⟨⟨Z502,Z5036,Z502,Z502⟩,⟨(R u93 Z1491 93),(R (R (R Z7477 u52 52) u59 59) u80 80),(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u44 Z2453 44),Z3884⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z5759,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,Z1736,Z2731,Z4183⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4790 u8 8) u72 72) u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1077 93),(R Z6656 u52 52),(R u93 Z1077 93),(R u93 Z1077 93)⟩,(R (R u39 Z2001 39) u47 47),Z3318⟩,⟨⟨Z291,(R (R (R Z4885 u8 8) u72 72) u120 120),Z291,Z291⟩,⟨(R Z1354 u92 92),(R Z7165 u59 59),(R Z1354 u92 92),(R Z1354 u92 92)⟩,(R u60 (R u44 Z2258 44) 60),Z3644⟩,⟨⟨Z536,(R Z5197 u84 84),Z536,Z536⟩,⟨(R u29 Z1507 29),(R (R Z7555 u52 52) u59 59),(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u113 Z2511 113),(R (R Z3991 u8 8) u72 72)⟩,⟨⟨Z724,(R Z6080 u52 52),Z724,Z724⟩,(R Z1813 u103 103),(R Z2784 u120 120),Z4527⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4811 u8 8) u72 72),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u88 Z1133 88),(R (R Z6704 u58 58) u59 59),(R u88 Z1133 88),(R u88 Z1133 88)⟩,(R u45 Z2090 45),Z3408⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z4933 u120 120),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R Z1408 u92 92),(R Z7356 u52 52),(R Z1408 u92 92),(R Z1408 u92 92)⟩,(R u109 Z2322 109),Z3737⟩,⟨⟨Z557,(R Z5320 u84 84),Z557,Z557⟩,⟨(R u29 Z1556 29),(R Z7754 u52 52),(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u113 Z2551 113),(R (R Z4015 u8 8) u72 72)⟩,⟨⟨Z784,(R Z6298 u80 80),Z784,Z784⟩,Z1848,(R (R (R Z2865 u24 24) u52 52) u64 64),(R Z4679 u120 120)⟩⟩,⟨⟨⟨Z141,(R (R Z4832 u8 8) u72 72),Z141,Z141⟩,⟨(R u88 Z1179 88),Z6810,(R u88 Z1179 88),(R u88 Z1179 88)⟩,Z2182,Z3488⟩,⟨⟨Z478,Z4970,Z478,Z478⟩,⟨(R u60 (R u28 Z1429 28) 60),(R Z7444 u80 80),(R u60 (R u28 Z1429 28) 60),(R u60 (R u28 Z1429 28) 60)⟩,(R u45 Z2339 45),Z3830⟩,⟨⟨(R u44 Z580 44),(R Z5490 u120 120),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R (R Z1630 u24 24) u64 64),(R Z7833 u52 52),(R (R Z1630 u24 24) u64 64),(R (R Z1630 u24 24) u64 64)⟩,(R u113 Z2605 113),Z4055⟩,⟨⟨Z894,(R (R Z6348 u64 64) u80 80),Z894,Z894⟩,(R Z1920 u103 103),(R Z2996 u124 124),(R (R Z4749 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4773 u8 8) u72 72),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z984 u84 84),(R Z6548 u52 52),(R Z984 u84 84),(R Z984 u84 84)⟩,Z1971,Z3207⟩,⟨⟨(R u65 Z233 65),(R (R Z4861 u8 8) u72 72),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1304,(R Z7029 u59 59),Z1304,Z1304⟩,(R Z2240 u108 108),Z3613⟩,⟨⟨Z506,(R Z5047 u120 120),Z506,Z506⟩,⟨(R u93 Z1495 93),(R (R Z7484 u59 59) u80 80),(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R (R Z2483 u80 80) u108 108),(R (R Z3975 u8 8) u72 72)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5972 u80 80),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,Z1753,Z2749,Z4227⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R (R Z4795 u8 8) u72 72) u84 84) u120 120),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1095,(R (R Z6668 u52 52) u59 59),Z1095,Z1095⟩,(R u39 Z2032 39),Z3328⟩,⟨⟨(R Z295 u72 72),(R (R Z4892 u8 8) u72 72),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R Z1359 u92 92),(R Z7197 u80 80),(R Z1359 u92 92),(R Z1359 u92 92)⟩,(R u44 Z2264 44),Z3672⟩,⟨⟨Z542,(R Z5218 u120 120),Z542,Z542⟩,⟨(R u93 Z1527 93),(R Z7606 u52 52),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u113 Z2515 113),(R (R Z3996 u8 8) u72 72)⟩,⟨⟨(R Z750 u47 47),Z6150,(R Z750 u47 47),(R Z750 u47 47)⟩,Z1818,(R u63 (R u39 Z2795 39) 63),Z4556⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4816 u8 8) u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u88 Z1137 88),Z6775,(R u88 Z1137 88),(R u88 Z1137 88)⟩,(R u109 Z2122 109),Z3422⟩,⟨⟨(R u1 Z408 1),(R Z4943 u84 84),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u28 Z1414 28),(R Z7384 u52 52),(R u28 Z1414 28),(R u28 Z1414 28)⟩,(R u109 Z2326 109),Z3756⟩,⟨⟨Z561,(R Z5354 u84 84),Z561,Z561⟩,⟨(R u63 (R u29 Z1566 29) 63),(R Z7761 u59 59),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,(R u113 Z2555 113),(R (R Z4024 u8 8) u72 72)⟩,⟨⟨Z793,(R Z6318 u80 80),Z793,Z793⟩,Z1856,(R u113 Z2927 113),(R (R (R Z4735 u8 8) u72 72) u84 84)⟩⟩,⟨⟨⟨Z165,(R (R Z4838 u8 8) u72 72),Z165,Z165⟩,⟨(R u88 Z1184 88),(R Z6850 u52 52),(R u88 Z1184 88),(R u88 Z1184 88)⟩,(R Z2186 u108 108),Z3496⟩,⟨⟨Z486,Z4981,Z486,Z486⟩,⟨(R u29 Z1468 29),(R (R Z7452 u64 64) u80 80),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u109 Z2359 109),Z3866⟩,⟨⟨(R u44 (R u28 Z584 28) 44),Z5587,(R u44 (R u28 Z584 28) 44),(R u44 (R u28 Z584 28) 44)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z7838 u52 52) u59 59),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2615 113),Z4095⟩,⟨⟨Z907,(R Z6378 u52 52),Z907,Z907⟩,Z1940,Z3045,(R (R Z4754 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4759 u8 8) u72 72),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z933 u84 84),Z6388,(R Z933 u84 84),(R Z933 u84 84)⟩,Z1951,(R Z3051 u127 127)⟩,⟨⟨(R (R Z188 u72 72) u84 84),(R (R Z4844 u8 8) u72 72),(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨(R (R u88 (R (R Z1250 u72 72) u84 84) 88) u120 120),(R Z6876 u59 59),(R (R u88 (R (R Z1250 u72 72) u84 84) 88) u120 120),(R (R u88 (R (R Z1250 u72 72) u84 84) 88) u120 120)⟩,(R u44 Z2198 44),Z3528⟩,⟨⟨Z495,Z5006,Z495,Z495⟩,⟨(R u93 Z1484 93),(R (R Z7460 u64 64) u80 80),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u109 Z2364 109),Z3877⟩,⟨⟨(R (R (R Z614 u80 80) u92 92) u108 108),Z5615,(R (R (R Z614 u80 80) u92 92) u108 108),(R (R (R Z614 u80 80) u92 92) u108 108)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z7847 u58 58) u64 64),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R (R Z2677 u84 84) u120 120),Z4151⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4779 u8 8) u72 72),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z992,Z6582,Z992,Z992⟩,Z1976,(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64)⟩,⟨⟨Z267,(R (R Z4869 u8 8) u72 72),Z267,Z267⟩,⟨(R Z1332 u58 58),(R (R Z7080 u59 59) u80 80),(R Z1332 u58 58),(R Z1332 u58 58)⟩,(R u60 (R u44 Z2248 44) 60),Z3620⟩,⟨⟨Z512,(R Z5079 u84 84),Z512,Z512⟩,⟨Z1500,(R Z7500 u64 64),Z1500,Z1500⟩,(R u49 Z2490 49),(R (R Z3982 u8 8) u72 72)⟩,⟨⟨Z695,(R Z6008 u52 52),Z695,Z695⟩,Z1762,Z2770,Z4327⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4802 u8 8) u72 72),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1119 u24 24),(R Z6678 u58 58),(R Z1119 u24 24),(R Z1119 u24 24)⟩,Z2042,Z3341⟩,⟨⟨Z300,Z4907,Z300,Z300⟩,⟨Z1400,(R Z7266 u52 52),Z1400,Z1400⟩,(R u109 Z2315 109),Z3688⟩,⟨⟨Z547,Z5252,Z547,Z547⟩,⟨(R u93 Z1532 93),(R Z7628 u59 59),(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u113 Z2521 113),(R (R Z4006 u8 8) u72 72)⟩,⟨⟨(R Z773 u80 80),(R Z6212 u52 52),(R Z773 u80 80),(R Z773 u80 80)⟩,(R u44 Z1827 44),(R (R Z2835 u120 120) u127 127),Z4583⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R (R Z4822 u8 8) u72 72) u120 120),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1167,(R (R Z6787 u52 52) u80 80),Z1167,Z1167⟩,(R u44 Z2151 44),Z3456⟩,⟨⟨(R u65 Z446 65),Z4953,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u60 (R u28 Z1420 28) 60),(R Z7398 u80 80),(R u60 (R u28 Z1420 28) 60),(R u60 (R u28 Z1420 28) 60)⟩,(R u45 Z2332 45),Z3763⟩,⟨⟨Z567,(R Z5363 u84 84),Z567,Z567⟩,⟨(R u93 Z1581 93),(R (R Z7784 u52 52) u58 58),(R u93 Z1581 93),(R u93 Z1581 93)⟩,Z2575,(R (R Z4032 u8 8) u72 72)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z6334 u80 80),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R Z1866 u108 108),Z2979,(R (R Z4740 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4764 u8 8) u72 72) u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z957,(R Z6428 u52 52),Z957,Z957⟩,Z1961,Z3158⟩,⟨⟨(R (R Z193 u72 72) u84 84),(R (R Z4850 u8 8) u72 72),(R (R Z193 u72 72) u84 84),(R (R Z193 u72 72) u84 84)⟩,⟨Z1254,(R (R Z6944 u59 59) u80 80),Z1254,Z1254⟩,Z2231,Z3540⟩,⟨⟨Z499,Z5023,Z499,Z499⟩,⟨(R u93 Z1488 93),(R (R Z7467 u64 64) u80 80),(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u109 Z2421 109),Z3881⟩,⟨⟨Z618,Z5733,Z618,Z618⟩,Z1729,(R u113 Z2708 113),Z4167⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4786 u8 8) u72 72) u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u29 Z1044 29),Z6610,(R u29 Z1044 29),(R u29 Z1044 29)⟩,(R u39 Z1996 39),(R (R (R Z3312 u120 120) u124 124) u127 127)⟩,⟨⟨Z282,(R (R Z4874 u8 8) u72 72),Z282,Z282⟩,⟨Z1350,Z7148,Z1350,Z1350⟩,(R u60 (R u44 Z2254 44) 60),Z3639⟩,⟨⟨Z531,Z5108,Z531,Z531⟩,⟨(R u29 Z1504 29),(R Z7543 u58 58),(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R u113 Z2508 113),(R (R (R Z3988 u8 8) u72 72) u84 84)⟩,⟨⟨(R Z720 u80 80),(R Z6024 u59 59),(R Z720 u80 80),(R Z720 u80 80)⟩,Z1789,(R Z2781 u120 120),Z4463⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4807 u8 8) u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u88 Z1124 88),(R Z6694 u59 59),(R u88 Z1124 88),(R u88 Z1124 88)⟩,(R (R (R Z2080 u72 72) u103 103) u120 120),Z3357⟩,⟨⟨Z343,Z4924,Z343,Z343⟩,⟨Z1404,(R (R Z7301 u52 52) u80 80),Z1404,Z1404⟩,(R u109 Z2319 109),Z3729⟩,⟨⟨Z554,Z5275,Z554,Z554⟩,⟨(R u93 Z1536 93),(R Z7738 u58 58),(R u93 Z1536 93),(R u93 Z1536 93)⟩,(R u49 Z2532 49),(R (R Z4011 u8 8) u72 72)⟩,⟨⟨Z780,(R Z6272 u52 52),Z780,Z780⟩,(R u44 Z1836 44),Z2843,(R Z4608 u120 120)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4828 u8 8) u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1173 u24 24),(R Z6800 u52 52),(R Z1173 u24 24),(R Z1173 u24 24)⟩,Z2172,Z3464⟩,⟨⟨Z471,Z4960,Z471,Z471⟩,⟨(R u28 Z1425 28),(R Z7415 u80 80),(R u28 Z1425 28),(R u28 Z1425 28)⟩,(R u45 Z2336 45),Z3826⟩,⟨⟨(R u44 Z574 44),(R Z5401 u84 84),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u93 Z1593 93),(R (R Z7805 u52 52) u58 58),(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u113 Z2602 113),(R (R Z4042 u8 8) u72 72)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z6342 u59 59) u80 80),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R u45 (R u39 Z1873 39) 45),(R Z2993 u124 124),(R (R Z4745 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4770 u8 8) u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z979,Z6436,Z979,Z979⟩,Z1966,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R u65 Z226 65),(R (R (R Z4855 u8 8) u72 72) u120 120),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1287 93),(R Z7010 u52 52),(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R Z2237 u108 108),Z3591⟩,⟨⟨Z503,(R Z5038 u120 120),Z503,Z503⟩,⟨(R u93 Z1492 93),(R (R (R Z7478 u52 52) u64 64) u80 80),(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R (R Z2459 u47 47) u64 64),Z3885⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5777,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,Z1737,Z2734,Z4211⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4792 u8 8) u72 72) u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1082 93),(R Z6658 u52 52),(R u93 Z1082 93),(R u93 Z1082 93)⟩,(R (R u39 Z2002 39) u47 47),Z3319⟩,⟨⟨Z292,(R (R Z4887 u8 8) u72 72),Z292,Z292⟩,⟨(R Z1355 u92 92),(R Z7167 u58 58),(R Z1355 u92 92),(R Z1355 u92 92)⟩,(R u60 (R u44 Z2259 44) 60),Z3647⟩,⟨⟨Z537,(R Z5199 u84 84),Z537,Z537⟩,⟨(R u29 Z1508 29),(R Z7559 u59 59),(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u113 Z2512 113),(R (R Z3992 u8 8) u72 72)⟩,⟨⟨Z729,Z6082,Z729,Z729⟩,(R Z1814 u103 103),Z2785,(R Z4539 u120 120)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4813 u8 8) u72 72),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u88 Z1134 88),(R (R Z6710 u59 59) u64 64),(R u88 Z1134 88),(R u88 Z1134 88)⟩,(R u109 Z2110 109),Z3410⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R Z4937 u84 84),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R Z1409 u92 92),(R Z7364 u52 52),(R Z1409 u92 92),(R Z1409 u92 92)⟩,(R u109 Z2323 109),Z3738⟩,⟨⟨Z558,(R Z5325 u84 84),Z558,Z558⟩,⟨(R u63 (R u29 Z1557 29) 63),(R Z7755 u52 52),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,(R u113 Z2552 113),(R (R Z4016 u8 8) u72 72)⟩,⟨⟨Z787,(R Z6310 u80 80),Z787,Z787⟩,Z1850,(R (R (R Z2866 u24 24) u52 52) u64 64),Z4687⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R Z4833 u8 8) u72 72),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u88 Z1180 88),(R Z6812 u52 52),(R u88 Z1180 88),(R u88 Z1180 88)⟩,(R Z2183 u108 108),Z3489⟩,⟨⟨Z482,(R Z4975 u120 120),Z482,Z482⟩,⟨(R u60 (R u28 Z1431 28) 60),(R Z7445 u80 80),(R u60 (R u28 Z1431 28) 60),(R u60 (R u28 Z1431 28) 60)⟩,(R u109 Z2356 109),Z3841⟩,⟨⟨(R u44 (R u28 Z581 28) 44),(R Z5547 u120 120),(R u44 (R u28 Z581 28) 44),(R u44 (R u28 Z581 28) 44)⟩,⟨(R u88 Z1641 88),(R (R Z7834 u52 52) u58 58),(R u88 Z1641 88),(R u88 Z1641 88)⟩,(R u113 Z2612 113),Z4075⟩,⟨⟨Z904,Z6350,Z904,Z904⟩,Z1924,Z2997,(R (R Z4751 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4774 u8 8) u72 72),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z985 u84 84),Z6550,(R Z985 u84 84),(R Z985 u84 84)⟩,Z1972,Z3208⟩,⟨⟨(R u65 Z239 65),(R (R Z4862 u8 8) u72 72),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1307,(R Z7032 u59 59),Z1307,Z1307⟩,Z2241,Z3614⟩,⟨⟨Z508,(R Z5052 u120 120),Z508,Z508⟩,⟨(R u93 Z1496 93),(R (R Z7485 u64 64) u80 80),(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R (R Z2484 u80 80) u108 108),(R (R Z3976 u8 8) u72 72)⟩,⟨⟨Z671,Z5974,Z671,Z671⟩,Z1756,Z2750,Z4231⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4797 u8 8) u72 72) u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1102,(R (R Z6670 u52 52) u64 64),Z1102,Z1102⟩,(R u39 Z2033 39),Z3333⟩,⟨⟨(R Z296 u72 72),(R (R (R Z4894 u8 8) u72 72) u120 120),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1360,(R (R Z7200 u59 59) u80 80),Z1360,Z1360⟩,(R u45 Z2299 45),Z3675⟩,⟨⟨Z543,Z5225,Z543,Z543⟩,⟨(R u93 Z1528 93),(R Z7618 u52 52),(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u113 Z2516 113),(R (R Z3998 u8 8) u72 72)⟩,⟨⟨Z767,Z6154,Z767,Z767⟩,(R u44 Z1820 44),(R u63 Z2796 63),Z4563⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4817 u8 8) u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1140,(R Z6779 u80 80),Z1140,Z1140⟩,Z2133,Z3427⟩,⟨⟨Z429,(R Z4945 u84 84),Z429,Z429⟩,⟨(R u28 Z1415 28),(R Z7390 u59 59),(R u28 Z1415 28),(R u28 Z1415 28)⟩,(R u109 Z2328 109),Z3758⟩,⟨⟨Z562,(R Z5356 u84 84),Z562,Z562⟩,⟨(R u29 Z1567 29),(R Z7770 u52 52),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u113 Z2556 113),(R (R Z4027 u8 8) u72 72)⟩,⟨⟨Z796,(R (R Z6326 u52 52) u80 80),Z796,Z796⟩,Z1857,(R u113 Z2928 113),(R (R Z4736 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z166 u8 8),(R (R Z4839 u8 8) u72 72),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1186,(R Z6857 u52 52),Z1186,Z1186⟩,Z2187,Z3498⟩,⟨⟨Z488,(R Z4987 u120 120),Z488,Z488⟩,⟨(R u29 Z1470 29),(R Z7453 u80 80),(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u109 Z2360 109),Z3868⟩,⟨⟨(R u44 (R u28 Z585 28) 44),Z5608,(R u44 (R u28 Z585 28) 44),(R u44 (R u28 Z585 28) 44)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z7840 u52 52) u58 58) u59 59),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2616 113),Z4099⟩,⟨⟨Z908,(R Z6380 u52 52),Z908,Z908⟩,Z1943,(R (R Z3046 u124 124) u127 127),(R (R Z4755 u8 8) u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21811 ok21811)
