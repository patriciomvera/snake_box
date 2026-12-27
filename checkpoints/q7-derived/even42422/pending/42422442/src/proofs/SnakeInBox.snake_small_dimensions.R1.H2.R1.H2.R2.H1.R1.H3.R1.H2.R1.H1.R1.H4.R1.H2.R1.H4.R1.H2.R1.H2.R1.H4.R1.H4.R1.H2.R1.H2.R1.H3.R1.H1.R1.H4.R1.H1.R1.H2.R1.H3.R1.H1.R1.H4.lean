import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s26428 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3416479) (lf 1071975471858434118) (lf 57349)) (node (lf 1071961176664260750) (lf 9371810767442782191646) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 44535523156041) (lf 9371954901322555981888) (lf 44535523156041) (lf 44535523156041)) (node (lf 68727329169461) (lf 138003206504528) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 5167489035) (lf 819750793317302307) (lf 5167489035) (lf 5167489035)) (node (lf 516157) (lf 8265006130714777223212) (lf 516157) (lf 516157)) (node (lf 136354476007624) (lf 9371954913417183887446) (lf 136354476007624) (lf 136354476007624)) (node (lf 16712016057) (lf 8781541966586139164680) (lf 16712016057) (lf 16712016057))) (node (node (lf 5838659603) (lf 1135014321366990912) (lf 5838659603) (lf 5838659603)) (node (lf 175926223028272) (lf 9150503890549486485550) (lf 175926223028272) (lf 175926223028272)) (node (lf 1843417) (lf 137998239137806) (lf 1843417) (lf 1843417)) (node (lf 3326223) (lf 118759605043220) (lf 3326223) (lf 3326223))) (node (node (lf 1026919682161262724) (lf 1117015863829921888) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 128106595147913) (lf 7896071254737473241142) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040960235) (lf 127553751547942) (lf 16040960235) (lf 16040960235)) (node (lf 3457357) (lf 14495907878) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1335443) (lf 810737553727979550) (lf 1335443) (lf 1335443)) (node (lf 16308953267) (lf 1116979577060179998) (lf 16308953267) (lf 16308953267)) (node (lf 1728595) (lf 9371954905720602493000) (lf 1728595) (lf 1728595)) (node (lf 69827109511223) (lf 138005219836022) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 43432789794823) (lf 1144009973803499566) (lf 43432789794823) (lf 43432789794823)) (node (lf 2056383) (lf 1116987273641574444) (lf 2056383) (lf 2056383)) (node (lf 1728715) (lf 85221278351368) (lf 1728715) (lf 1728715)) (node (lf 2089087) (lf 972867688861040652) (lf 2089087) (lf 2089087))) (node (node (lf 963870386419851410) (lf 112155421147171) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 46734412161093) (lf 9150593962542034059310) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925283) (lf 137998641709076) (lf 1925283) (lf 1925283)) (node (lf 3309861) (lf 8560027923010472411158) (lf 3309861) (lf 3309861))) (node (node (lf 7046832137) (lf 1144052856904466556) (lf 7046832137) (lf 7046832137)) (node (lf 7181295691) (lf 1008906378532208694) (lf 7181295691) (lf 7181295691)) (node (lf 15906676909) (lf 16846094384) (lf 15906676909) (lf 15906676909)) (node (lf 3539285) (lf 108863999754288) (lf 3539285) (lf 3539285)))) (node (node (node (lf 11074183301) (lf 1134993975838007326) (lf 11074183301) (lf 11074183301)) (node (lf 134702591025301) (lf 9372080983420424912926) (lf 134702591025301) (lf 134702591025301)) (node (lf 12544308438262509764628) (lf 9150593979034708475980) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 136905775308983) (lf 828752500516749320) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1171597) (lf 1144013272338382900) (lf 1171597) (lf 1171597)) (node (lf 8389107757) (lf 7527082325669036064814) (lf 8389107757) (lf 8389107757)) (node (lf 1024093) (lf 1130534357481406472) (lf 1024093) (lf 1024093)) (node (lf 16980582625) (lf 6051207674188580175886) (lf 16980582625) (lf 16980582625))) (node (node (lf 156136825651212) (lf 117658683621454) (lf 156136825651212) (lf 156136825651212)) (node (lf 56630151012359) (lf 9298023803242437673012) (lf 56630151012359) (lf 56630151012359)) (node (lf 15906676933) (lf 891797948437413910) (lf 15906676933) (lf 15906676933)) (node (lf 3277107) (lf 101166076002340) (lf 3277107) (lf 3277107))) (node (node (lf 26941055082509) (lf 783713201815928862) (lf 26941055082509) (lf 26941055082509)) (node (lf 100344237589254090412032012) (lf 9372080996614564446262) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040943791) (lf 138002669437008) (lf 16040943791) (lf 16040943791)) (node (lf 3162467) (lf 129756868476976) (lf 3162467) (lf 3162467)))) (node (node (node (lf 13355835527) (lf 918841537910636588) (lf 13355835527) (lf 13355835527)) (node (lf 135802102669491) (lf 8264952087519248678956) (lf 135802102669491) (lf 135802102669491)) (node (lf 135804116164759) (lf 1135030259721961550) (lf 135804116164759) (lf 135804116164759)) (node (lf 206716307161192) (lf 1044909887320358920) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 14161191059) (lf 105558351306816) (lf 14161191059) (lf 14161191059)) (node (lf 4228243487) (lf 9371765740242601426990) (lf 4228243487) (lf 4228243487)) (node (lf 15101321375) (lf 1130511268005314572) (lf 15101321375) (lf 15101321375)) (node (lf 3326211) (lf 972891878251429902) (lf 3326211) (lf 3326211))) (node (node (lf 303139) (lf 136350381572180) (lf 303139) (lf 303139)) (node (lf 57729259987013) (lf 1116991671688134708) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577798375) (lf 1130531060825522212) (lf 16577798375) (lf 16577798375)) (node (lf 3506497) (lf 972885282657959972) (lf 3506497) (lf 3506497))) (node (node (lf 26941189316623) (lf 9371756724247253647390) (lf 26941189316623) (lf 26941189316623)) (node (lf 8707854109071898132620) (lf 963875879145553984) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 130857723298000) (lf 1130531062973005892) (lf 130857723298000) (lf 130857723298000)) (node (lf 3309935) (lf 135254427238518) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 1106053) (lf 3539325) (lf 1062977069904658536) (lf 1106053)) (node (lf 35737416622125) (lf 9150485867354883948574) (lf 35737416622125) (lf 35737416622125)) (node (lf 1513254010252525640) (lf 918844280381472840) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 139104933028021) (lf 1130533262801600592) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 9887797121270128132100) (lf 900815593925050414) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 516139) (lf 7527172396562072010796) (lf 516139) (lf 516139)) (node (lf 1007709) (lf 9298276029010826690656) (lf 1007709) (lf 1007709)) (node (lf 1040507) (lf 1062968268442927112) (lf 1040507) (lf 1040507))) (node (node (lf 5838921751) (lf 1144021520621748288) (lf 5838921751) (lf 5838921751)) (node (lf 1581245) (lf 963865983540903982) (lf 1581245) (lf 1581245)) (node (lf 843811) (lf 891797947900542990) (lf 843811) (lf 843811)) (node (lf 3522841) (lf 7674728321559367811092) (lf 3522841) (lf 3522841))) (node (node (lf 30239724199943) (lf 1135030259721961539) (lf 30239724199943) (lf 30239724199943)) (node (lf 119310502109321) (lf 9371810780636921724982) (lf 119310502109321) (lf 119310502109321)) (node (lf 9224444023324234301610) (lf 130852286480422) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3178833) (lf 107764488110118) (lf 3178833) (lf 3178833)))) (node (node (node (lf 4630585349) (lf 918823944785068062) (lf 4630585349) (lf 4630585349)) (node (lf 64324987412501) (lf 1008893184392724510) (lf 64324987412501) (lf 64324987412501)) (node (lf 102158438002440724053245970) (lf 1117004865827618892) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 69826975260727) (lf 1130534364192292972) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 9961593097067773902854) (lf 864790095440904244) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 1400987) (lf 1144008871808499756) (lf 1400987) (lf 1400987)) (node (lf 1663131) (lf 882790748243132424) (lf 1663131) (lf 1663131)) (node (lf 14093884496544365527102) (lf 1044912086343614476) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 153933104447496) (lf 1008918473160097827) (lf 153933104447496) (lf 153933104447496)) (node (lf 125907840344261) (lf 9372062977818008420398) (lf 125907840344261) (lf 125907840344261)) (node (lf 7852597349) (lf 138001058529300) (lf 7852597349) (lf 7852597349)) (node (lf 3326247) (lf 118759605059606) (lf 3326247) (lf 3326247))) (node (node (lf 3154485291) (lf 7084324430306089467934) (lf 3154485291) (lf 3154485291)) (node (lf 13758980235) (lf 1008906378532257846) (lf 13758980235) (lf 13758980235)) (node (lf 130307497500845) (lf 138004547862576) (lf 130307497500845) (lf 130307497500845)) (node (lf 3359067) (lf 129754720993328) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1105927) (lf 783720896249823267) (lf 1105927) (lf 1105927)) (node (lf 9002857885867424759972) (lf 783720898397323308) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 65426781003799) (lf 9372062994310682837068) (lf 65426781003799) (lf 65426781003799)) (node (lf 140204310323415) (lf 74770012225544) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 14026907785) (lf 100060793061411) (lf 14026907785) (lf 14026907785)) (node (lf 12685058221) (lf 8264952088618760306734) (lf 12685058221) (lf 12685058221)) (node (lf 1826911) (lf 1130481581190922252) (lf 1826911) (lf 1826911)) (node (lf 2040033) (lf 7231862345302922264590) (lf 2040033) (lf 2040033))) (node (node (lf 1288081174635470870) (lf 136352529055822) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 98531217821735768159698950) (lf 918833285667848244) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15369543845) (lf 1098963531296833558) (lf 15369543845) (lf 15369543845)) (node (lf 3424565) (lf 118758262046756) (lf 3424565) (lf 3424565))) (node (node (lf 90671650296583557193433100) (lf 9150368773764572102686) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 114912724082885) (lf 7896107289032050409536) (lf 114912724082885) (lf 114912724082885)) (node (lf 140203773452463) (lf 138004280049768) (lf 140203773452463) (lf 140203773452463)) (node (lf 3309923) (lf 1062977062656868400) (lf 3309923) (lf 3309923)))) (node (node (node (lf 73735) (lf 963864884028997667) (lf 73735) (lf 73735)) (node (lf 1107989974287311026) (lf 7084369473998944649260) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 8191327264458147414166) (lf 1144052852273938510) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16712130777) (lf 936849886690279432) (lf 16712130777) (lf 16712130777))) (node (node (lf 172051) (lf 107215269298240) (lf 172051) (lf 172051)) (node (lf 12953575599) (lf 7896071250339426730030) (lf 12953575599) (lf 12953575599)) (node (lf 1843297) (lf 118757658820620) (lf 1843297) (lf 1843297)) (node (lf 3482023) (lf 738671705970737172) (lf 3482023) (lf 3482023))) (node (node (lf 1351843) (lf 138551552344148) (lf 1351843) (lf 1351843)) (node (lf 57729259986953) (lf 9150548929844295155764) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577781959) (lf 10402267174) (lf 16577781959) (lf 16577781959)) (node (lf 3195205) (lf 8560181053094384680996) (lf 3195205) (lf 3195205))) (node (node (lf 61026049810471) (lf 819741999237611550) (lf 61026049810471) (lf 61026049810471)) (node (lf 61028331806791) (lf 1144019866924728384) (lf 61028331806791) (lf 61028331806791)) (node (lf 7986896979) (lf 1130517868967493702) (lf 7986896979) (lf 7986896979)) (node (lf 3309941) (lf 972886384317087812) (lf 3309941) (lf 3309941))))) (node (node (node (node (lf 1597573) (lf 3441023) (lf 1597573) (lf 1597573)) (node (lf 1466419) (lf 7896125284738862252062) (lf 1466419) (lf 1466419)) (node (lf 123709085556937) (lf 1008916274136907848) (lf 123709085556937) (lf 123709085556937)) (node (lf 9298276040563618513076) (lf 1130537660848177232) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 13758472325) (lf 95663149309998) (lf 13758472325) (lf 13758472325)) (node (lf 1564861) (lf 918828887621337132) (lf 1564861) (lf 1564861)) (node (lf 1810643) (lf 85221278965768) (lf 1810643) (lf 1810643)) (node (lf 2056427) (lf 828743704692031500) (lf 2056427) (lf 2056427))) (node (node (lf 118208171532435) (lf 109956397858883) (lf 118208171532435) (lf 118208171532435)) (node (lf 581699) (lf 1144009971320078382) (lf 581699) (lf 581699)) (node (lf 1990885) (lf 1044920335231418382) (lf 1990885) (lf 1990885)) (node (lf 3473693) (lf 8781587009179482718228) (lf 3473693) (lf 3473693))) (node (node (lf 2617548809) (lf 1135043456478969976) (lf 2617548809) (lf 2617548809)) (node (lf 8560262142083443769540) (lf 918834384776822838) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 68726792429645) (lf 16845832240) (lf 68726792429645) (lf 68726792429645)) (node (lf 3162451) (lf 129754720993318) (lf 3162451) (lf 3162451)))) (node (node (node (lf 4630814725) (lf 86867056025630) (lf 4630814725) (lf 4630814725)) (node (lf 11363716799950764670996) (lf 9150548917749667250206) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 1089988771729391762) (lf 1008918473160163404) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 65427854778423) (lf 639585917098639368) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 11745222795) (lf 963869282075574307) (lf 11745222795) (lf 11745222795)) (node (lf 4362575925) (lf 9371909854331165917228) (lf 4362575925) (lf 4362575925)) (node (lf 6510321741) (lf 936833943771676680) (lf 6510321741) (lf 6510321741)) (node (lf 2089213) (lf 1098979473544347660) (lf 2089213) (lf 2089213))) (node (node (lf 1302683) (lf 1117004870861127756) (lf 1302683) (lf 1302683)) (node (lf 918844288368394372) (lf 9297978767246163886132) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7315693605) (lf 118757658886164) (lf 7315693605) (lf 7315693605)) (node (lf 3309867) (lf 882795691481808932) (lf 3309867) (lf 3309867))) (node (node (lf 15772000427) (lf 7895981169550786134046) (lf 15772000427) (lf 15772000427)) (node (lf 59928551710789) (lf 8265105215404137693238) (lf 59928551710789) (lf 59928551710789)) (node (lf 69826438324303) (lf 138005084799024) (lf 69826438324303) (lf 69826438324303)) (node (lf 3318163) (lf 936856480001851440) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2617368583) (lf 878300894926897196) (lf 2617368583) (lf 2617368583)) (node (lf 30239992635415) (lf 9150368781461153497132) (lf 30239992635415) (lf 30239992635415)) (node (lf 12618104419007622332438) (lf 136347495596110) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 9372063017957968363734) (lf 118756382916616) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 1204243) (lf 1116992774085738550) (lf 1204243) (lf 1204243)) (node (lf 1564735) (lf 7084369475098456277038) (lf 1564735) (lf 1564735)) (node (lf 6510338079) (lf 1130493675819008012) (lf 6510338079) (lf 6510338079)) (node (lf 3162371) (lf 8560027918612425900046) (lf 3162371) (lf 3162371))) (node (node (lf 14966579351) (lf 139651063988302) (lf 14966579351) (lf 14966579351)) (node (lf 127008023044231) (lf 9371864822732938641460) (lf 127008023044231) (lf 127008023044231)) (node (lf 7047274567) (lf 137999715532836) (lf 7047274567) (lf 7047274567)) (node (lf 3359035) (lf 1098968476816900132) (lf 3359035) (lf 3359035))) (node (node (lf 130303739076749) (lf 7084360459103108497438) (lf 130303739076749) (lf 130303739076749)) (node (lf 130306155323589) (lf 918839882334961728) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040960209) (lf 138005085356148) (lf 16040960209) (lf 16040960209)) (node (lf 3195245) (lf 1044942878038360132) (lf 3195245) (lf 3195245)))) (node (node (node (lf 13490004101) (lf 1008913530458210348) (lf 13490004101) (lf 13490004101)) (node (lf 1107989974220161174) (lf 8264961094718503436332) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 9076798001593970114710) (lf 1144031961552699476) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905775325369) (lf 1071957875511640072) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 5704687637) (lf 1008911880586788928) (lf 5704687637) (lf 5704687637)) (node (lf 12819226783) (lf 9371810776238875213870) (lf 12819226783) (lf 12819226783)) (node (lf 1585320401457348688) (lf 1062934733606715404) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3178765) (lf 972867689397911572) (lf 3178765) (lf 3178765))) (node (node (lf 3557138469) (lf 139651063988308) (lf 3557138469) (lf 3557138469)) (node (lf 57729796874249) (lf 9298167918430513791028) (lf 57729796874249) (lf 57729796874249)) (node (lf 13282196222757368004680) (lf 107762541953062) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3211591) (lf 1044953871812460580) (lf 3211591) (lf 3211591))) (node (node (lf 91276186993368266130636814) (lf 9297978755151535980574) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 43435743043599) (lf 1135012667535818816) (lf 43435743043599) (lf 43435743043599)) (node (lf 16577880275) (lf 1130531063107223622) (lf 16577880275) (lf 16577880275)) (node (lf 3375481) (lf 9002947964452679057476) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 1597575) (lf 13086916643) (lf 1597575) (lf 1597575)) (node (lf 12282405043) (lf 9371864810638310735902) (lf 12282405043) (lf 12282405043)) (node (lf 1712333) (lf 9150548940839411433544) (lf 1712333) (lf 1712333)) (node (lf 69827109511283) (lf 129756868862060) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 1171471) (lf 1008913530592428078) (lf 1171471) (lf 1171471)) (node (lf 2056381) (lf 9371864818334892130348) (lf 2056381) (lf 2056381)) (node (lf 1827027) (lf 1130485978969063432) (lf 1827027) (lf 1827027)) (node (lf 14020088513050138345532) (lf 738667307924226060) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 118209782210711) (lf 963880277192015907) (lf 118209782210711) (lf 118209782210711)) (node (lf 1630403) (lf 1144009971320127534) (lf 1630403) (lf 1630403)) (node (lf 1892547) (lf 1130534357884059662) (lf 1892547) (lf 1892547)) (node (lf 3408159) (lf 738672805482364950) (lf 3408159) (lf 3408159))) (node (node (lf 7046750217) (lf 1144050653250650179) (lf 7046750217) (lf 7046750217)) (node (lf 8560262142083443769480) (lf 9150503894947532996662) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15906726093) (lf 138001997414448) (lf 15906726093) (lf 15906726093)) (node (lf 3342675) (lf 127557845188646) (lf 3342675) (lf 3342675)))) (node (node (node (lf 13221568645) (lf 1008893184392585246) (lf 13221568645) (lf 13221568645)) (node (lf 103916265447573) (lf 9298167906335885885470) (lf 103916265447573) (lf 103916265447573)) (node (lf 64327135043605) (lf 8265105227498765598796) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905775538359) (lf 972858892499451912) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 96217938911371) (lf 1008913530995081268) (lf 96217938911371) (lf 96217938911371)) (node (lf 4094074925) (lf 9298276000423524368428) (lf 4094074925) (lf 4094074925)) (node (lf 8389369941) (lf 1044920334828765192) (lf 8389369941) (lf 8389369941)) (node (lf 17114800321) (lf 1044953870201847820) (lf 17114800321) (lf 17114800321))) (node (node (lf 6241296397) (lf 1144026468625399884) (lf 6241296397) (lf 6241296397)) (node (lf 1630279) (lf 864790090139303988) (lf 1630279) (lf 1630279)) (node (lf 16443580645) (lf 85222217793558) (lf 16443580645) (lf 16443580645)) (node (lf 3457327) (lf 1044925280483065892) (lf 3457327) (lf 3457327))) (node (node (lf 8633859947400709554314) (lf 9371720695450234617886) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 44535388872717) (lf 9150593966940080570422) (lf 44535388872717) (lf 44535388872717)) (node (lf 61029808201775) (lf 138001864130628) (lf 61029808201775) (lf 61029808201775)) (node (lf 3473761) (lf 1044943972181000240) (lf 3473761) (lf 3473761)))) (node (node (node (lf 9597689991) (lf 878307491996762156) (lf 9597689991) (lf 9597689991)) (node (lf 11437512784544503578662) (lf 7084360466799689891884) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 135804250415303) (lf 1117010363385823310) (lf 135804250415303) (lf 135804250415303)) (node (lf 9372058511608756486326) (lf 882780298319101960) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 3422740499) (lf 1144014371850010678) (lf 3422740499) (lf 3422740499)) (node (lf 8523358271) (lf 7896026214343152943150) (lf 8523358271) (lf 8523358271)) (node (lf 8523604047) (lf 137998104920076) (lf 8523604047) (lf 8523604047)) (node (lf 3227907) (lf 9076536752677232869390) (lf 3227907) (lf 3227907))) (node (node (lf 1843359) (lf 123156241842260) (lf 1843359) (lf 1843359)) (node (lf 8486466154191170060422) (lf 1135006070466002996) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449927719) (lf 891802894427799588) (lf 7449927719) (lf 7449927719)) (node (lf 3375425) (lf 118759605174308) (lf 3375425) (lf 3375425))) (node (node (lf 1062952877763674252) (lf 7896017198347805163550) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 130305886822541) (lf 9150503900445091135552) (lf 130305886822541) (lf 130305886822541)) (node (lf 1941737) (lf 1130517868833275972) (lf 1941737) (lf 1941737)) (node (lf 3162479) (lf 118761215950928) (lf 3162479) (lf 3162479)))) (node (node (node (lf 11476787339) (lf 1135014320024813612) (lf 11476787339) (lf 11476787339)) (node (lf 105565532897460) (lf 7527136367765052981292) (lf 105565532897460) (lf 105565532897460)) (node (lf 123159866687688) (lf 1135043453861691476) (lf 123159866687688) (lf 123159866687688)) (node (lf 136905641238745) (lf 8560172030501967134728) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 12080816274) (lf 1116998268757762112) (lf 12080816274) (lf 12080816274)) (node (lf 1441187619047702576) (lf 918829986730311726) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15101305049) (lf 738675560569667598) (lf 15101305049) (lf 15101305049)) (node (lf 3326221) (lf 1044916484390125588) (lf 3326221) (lf 3326221))) (node (node (lf 125906229436549) (lf 1135024764781297750) (lf 125906229436549) (lf 125906229436549)) (node (lf 110514274869385) (lf 7379562420672666271798) (lf 110514274869385) (lf 110514274869385)) (node (lf 16712016073) (lf 114359611818022) (lf 16712016073) (lf 16712016073)) (node (lf 3342663) (lf 8707908128071660404772) (lf 3342663) (lf 3342663))) (node (node (lf 131403384971407) (lf 7896071241543333707806) (lf 131403384971407) (lf 131403384971407)) (node (lf 100948774286038799349235726) (lf 9298122889031309770816) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 68727597867109) (lf 1130534361642156102) (lf 68727597867109) (lf 68727597867109)) (node (lf 3187075) (lf 972891882009526342) (lf 3187075) (lf 3187075)))))) (node (node (node (node (node (lf 90117) (lf 3441021) (lf 1044953874765250640) (lf 90117)) (node (lf 130854635823246) (lf 900806792530427934) (lf 130854635823246) (lf 130854635823246)) (node (lf 53331750412365) (lf 9298276011418640646208) (lf 53331750412365) (lf 53331750412365)) (node (lf 112434528969722038816768052) (lf 1044949473161969744) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 3020005381) (lf 864786790262095907) (lf 3020005381) (lf 3020005381)) (node (lf 499763) (lf 9150449846254446313516) (lf 499763) (lf 499763)) (node (lf 778333) (lf 9298276023513268551766) (lf 778333) (lf 778333)) (node (lf 16711884985) (lf 972891877848776712) (lf 16711884985) (lf 16711884985))) (node (node (lf 2080563207) (lf 1144019866924613667) (lf 2080563207) (lf 2080563207)) (node (lf 175926223011888) (lf 9298077843139431333934) (lf 175926223011888) (lf 175926223011888)) (node (lf 1843409) (lf 101165472792590) (lf 1843409) (lf 1843409)) (node (lf 3408153) (lf 1044936278552674324) (lf 3408153) (lf 3408153))) (node (node (lf 8412526040113556504708) (lf 1117015860944044099) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 119311039013061) (lf 8265006136212335362102) (lf 119311039013061) (lf 119311039013061)) (node (lf 15906726059) (lf 138004279394342) (lf 15906726059) (lf 15906726059)) (node (lf 3490125) (lf 127550328537126) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1597587) (lf 864780749256523806) (lf 1597587) (lf 1597587)) (node (lf 16308920467) (lf 1134993975838097438) (lf 16308920467) (lf 16308920467)) (node (lf 5839167571) (lf 112155823816780) (lf 5839167571) (lf 5839167571)) (node (lf 66528440279127) (lf 1130533264412213352) (lf 66528440279127) (lf 66528440279127))) (node (node (lf 43433863536647) (lf 1144021519413788718) (lf 43433863536647) (lf 43433863536647)) (node (lf 1466539) (lf 1135001672419491884) (lf 1466539) (lf 1466539)) (node (lf 2056403) (lf 137997836484616) (lf 2056403) (lf 2056403)) (node (lf 14093884496544902529118) (lf 8560027917512914272268) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 963870385950048390) (lf 112161125417036) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 97926681079912863791333380) (lf 9298167915131978907694) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990851) (lf 85222083657748) (lf 1990851) (lf 1990851)) (node (lf 3326245) (lf 101165136396310) (lf 3326245) (lf 3326245))) (node (node (lf 1333122667527847972) (lf 6420241643651337650206) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 5302214667) (lf 1116992771199713334) (lf 5302214667) (lf 5302214667)) (node (lf 16980484301) (lf 127553751547952) (lf 16980484301) (lf 16980484301)) (node (lf 3359063) (lf 114361557975088) (lf 3359063) (lf 3359063)))) (node (node (node (lf 13221666949) (lf 1135014319085289502) (lf 13221666949) (lf 13221666949)) (node (lf 103915996881045) (lf 6641611587432091074604) (lf 103915996881045) (lf 103915996881045)) (node (lf 1761367) (lf 9298167931624653324364) (lf 1761367) (lf 1761367)) (node (lf 140204310421719) (lf 7674584199774221926408) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1171593) (lf 864791194952532022) (lf 1171593) (lf 1171593)) (node (lf 1024061) (lf 810743595673223214) (lf 1024061) (lf 1024061)) (node (lf 15101305037) (lf 1130537656016338952) (lf 15101305037) (lf 15101305037)) (node (lf 16980582593) (lf 738668406764765198) (lf 16980582593) (lf 16980582593))) (node (node (lf 1279072875734794252) (lf 117660831105102) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 98530627489893313900199942) (lf 9371810779537410097204) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15906676901) (lf 1130512368188047382) (lf 15906676901) (lf 15906676901)) (node (lf 3309875) (lf 882795691481890852) (lf 3309875) (lf 3309875))) (node (node (lf 59926672416805) (lf 783713202218582046) (lf 59926672416805) (lf 59926672416805)) (node (lf 100344827885064449117683724) (lf 7527172407557188288576) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 17114718439) (lf 14497022107) (lf 17114718439) (lf 17114718439)) (node (lf 3195235) (lf 130856380121136) (lf 3195235) (lf 3195235)))) (node (node (node (lf 13355901063) (lf 94568939372588) (lf 13355901063) (lf 13355901063)) (node (lf 105015777091735) (lf 9150395803058917769260) (lf 105015777091735) (lf 105015777091735)) (node (lf 135804653068487) (lf 1144037459110920270) (lf 135804653068487) (lf 135804653068487)) (node (lf 16712130805) (lf 1098953083654111240) (lf 16712130805) (lf 16712130805))) (node (node (lf 14161207443) (lf 107215269249088) (lf 14161207443) (lf 14161207443)) (node (lf 8523341871) (lf 7527136368864564609070) (lf 8523341871) (lf 8523341871)) (node (lf 17114587351) (lf 891797947766325260) (lf 17114587351) (lf 17114587351)) (node (lf 3350935) (lf 1044953870336065550) (lf 3350935) (lf 3350935))) (node (node (lf 319523) (lf 136347495596099) (lf 319523) (lf 319523)) (node (lf 40136939708425) (lf 1135006070466052148) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638257863) (lf 1062939682415673380) (lf 15638257863) (lf 15638257863)) (node (lf 3522881) (lf 8560172045895129923620) (lf 3522881) (lf 3522881))) (node (node (lf 61026184060967) (lf 7379517371482252951582) (lf 61026184060967) (lf 61026184060967)) (node (lf 8707854107422429315212) (lf 1008911876090347584) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7986913395) (lf 1130533261996294212) (lf 7986913395) (lf 7986913395)) (node (lf 3482023) (lf 1099005864776204392) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1138821) (lf 3359103) (lf 1071984269159415912) (lf 1138821)) (node (lf 4362477615) (lf 9371846796239801221150) (lf 4362477615) (lf 4362477615)) (node (lf 1513262256791076940) (lf 918844280784126024) (lf 1513262256791076940) (lf 1513262256791076940)) (node (lf 136905641205941) (lf 1071971070926241872) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 11610988683) (lf 918829992434565166) (lf 11610988683) (lf 11610988683)) (node (lf 1007679) (lf 7896107278036934131756) (lf 1007679) (lf 1007679)) (node (lf 778323) (lf 9372063005305799114848) (lf 778323) (lf 778323)) (node (lf 2072827) (lf 1071975467697684488) (lf 2072827) (lf 2072827))) (node (node (lf 47830836371475) (lf 918844280247222307) (lf 47830836371475) (lf 47830836371475)) (node (lf 1581241) (lf 1008901980485697582) (lf 1581241) (lf 1581241)) (node (lf 106994141370981130044981282) (lf 1130512367651176462) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3375389) (lf 972885281584218132) (lf 3375389) (lf 3375389))) (node (node (lf 56628540203047) (lf 1135030264486920288) (lf 56628540203047) (lf 56628540203047)) (node (lf 128106595131529) (lf 900819986669961270) (lf 128106595131529) (lf 128106595131529)) (node (lf 1941613) (lf 138004682096678) (lf 1941613) (lf 1941613)) (node (lf 3211601) (lf 114361557975078) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1409392645) (lf 918841536971112478) (lf 1409392645) (lf 1409392645)) (node (lf 64324987297813) (lf 1116979577060229150) (lf 64324987297813) (lf 64324987297813)) (node (lf 16309215443) (lf 1135019264605536332) (lf 16309215443) (lf 16309215443)) (node (lf 69826975162455) (lf 828739306377019400) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 9961593105863866925062) (lf 918841538447507508) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 2056363) (lf 8265105209906579554348) (lf 2056363) (lf 2056363)) (node (lf 9224371956932425629850) (lf 1130511267736879112) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 17114783983) (lf 1062926485121531916) (lf 17114783983) (lf 17114783983))) (node (node (lf 18790662164) (lf 1008918477656555596) (lf 18790662164) (lf 18790662164)) (node (lf 112713432342661) (lf 9372080992216517935150) (lf 112713432342661) (lf 112713432342661)) (node (lf 7047258181) (lf 882790749048438804) (lf 7047258181) (lf 7047258181)) (node (lf 3457321) (lf 972891878788300822) (lf 3457321) (lf 3457321))) (node (node (lf 90068884478223274941366282) (lf 7527046288075924013086) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15772246155) (lf 1116992771199762486) (lf 15772246155) (lf 15772246155)) (node (lf 139104127393965) (lf 130852286480432) (lf 139104127393965) (lf 139104127393965)) (node (lf 3391835) (lf 130854232637488) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1006706695) (lf 783720904101576748) (lf 1006706695) (lf 1006706695)) (node (lf 9002857885867424759956) (lf 783720898799976492) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 65426780905495) (lf 9372081008709192351820) (lf 65426780905495) (lf 65426780905495)) (node (lf 140204310323383) (lf 101164196872200) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1712269) (lf 100066497560630) (lf 1712269) (lf 1712269)) (node (lf 16980091061) (lf 9150395804158429397038) (lf 16980091061) (lf 16980091061)) (node (lf 6510338135) (lf 698139315498287116) (lf 6510338135) (lf 6510338135)) (node (lf 2040001) (lf 7305649321597894688782) (lf 2040001) (lf 2040001))) (node (node (lf 1288081174635470862) (lf 138549404860494) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 127008023060679) (lf 7896125296833490157620) (lf 127008023060679) (lf 127008023060679)) (node (lf 1892455) (lf 90170355662884) (lf 1892455) (lf 1892455)) (node (lf 3359031) (lf 1044925280483147812) (lf 3359031) (lf 3359031))) (node (node (lf 90673421238059478307651596) (lf 9297942726354516951070) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 130305886871749) (lf 8265042170506912530496) (lf 130305886871749) (lf 130305886871749)) (node (lf 1144045712696983726) (lf 129754721378412) (lf 1144045712696983726) (lf 1144045712696983726)) (node (lf 3342691) (lf 1099005860212703280) (lf 3342691) (lf 3342691)))) (node (node (node (lf 73733) (lf 963864889196724268) (lf 73733) (lf 73733)) (node (lf 9076653869361651925142) (lf 7527091331768779194412) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076798002144061571222) (lf 1008923970718318676) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16712130745) (lf 118759604944904) (lf 16712130745) (lf 16712130745))) (node (node (lf 172037) (lf 963875879145439267) (lf 172037) (lf 172037)) (node (lf 12819292335) (lf 8265006131814288850990) (lf 12819292335) (lf 12819292335)) (node (lf 1585320401457348688) (lf 138003205947404) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3514795) (lf 828752501322055700) (lf 3514795) (lf 3514795))) (node (node (lf 1400995) (lf 139646433132579) (lf 1400995) (lf 1400995)) (node (lf 57729796874309) (lf 9298122882434240004148) (lf 57729796874309) (lf 57729796874309)) (node (lf 1108016365787996358) (lf 16844718118) (lf 1108016365787996358) (lf 1108016365787996358)) (node (lf 3227973) (lf 8781541981979301953572) (lf 3227973) (lf 3227973))) (node (node (lf 61026049810447) (lf 7896026205547059920926) (lf 61026049810447) (lf 61026049810447)) (node (lf 44535523106831) (lf 963875879145603136) (lf 44535523106831) (lf 44535523106831)) (node (lf 7986896947) (lf 118760544624710) (lf 7986896947) (lf 7986896947)) (node (lf 3162487) (lf 8560181070686570725444) (lf 3162487) (lf 3162487))))) (node (node (node (node (lf 1138823) (lf 3473791) (lf 1138823) (lf 1138823)) (node (lf 3691421747) (lf 8265060166213724373022) (lf 3691421747) (lf 3691421747)) (node (lf 14027432137) (lf 1117002666804412488) (lf 14027432137) (lf 14027432137)) (node (lf 1135043461982863540) (lf 1130538760359821392) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 13758734477) (lf 107214061338670) (lf 13758734477) (lf 13758734477)) (node (lf 1548467) (lf 8265060173910305767468) (lf 1548467) (lf 1548467)) (node (lf 1810635) (lf 698134917183275016) (lf 1810635) (lf 1810635)) (node (lf 2072701) (lf 972858892767887372) (lf 2072701) (lf 2072701))) (node (node (lf 118209782145171) (lf 109964249645128) (lf 118209782145171) (lf 118209782145171)) (node (lf 614467) (lf 1008901980485746734) (lf 614467) (lf 614467)) (node (lf 1876163) (lf 1130531059349127182) (lf 1876163) (lf 1876163)) (node (lf 3490077) (lf 9002947938064399990804) (lf 3490077) (lf 3490077))) (node (node (lf 7046750245) (lf 1135043453861691459) (lf 7046750245) (lf 7046750245)) (node (lf 7969930299079227113608) (lf 918834385179476022) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 68726792429613) (lf 107762541953072) (lf 68726792429613) (lf 68726792429613)) (node (lf 3227987) (lf 134152767569958) (lf 3227987) (lf 3227987)))) (node (node (node (lf 9463472261) (lf 89620801552414) (lf 9463472261) (lf 9463472261)) (node (lf 101716973740197) (lf 9298122870339612098590) (lf 101716973740197) (lf 101716973740197)) (node (lf 64327135158341) (lf 1117004865827668044) (lf 64327135158341) (lf 64327135158341)) (node (lf 113039213253971786519593014) (lf 7231790284410349322248) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 10671480967) (lf 963869287243235380) (lf 10671480967) (lf 10671480967)) (node (lf 4362575917) (lf 9150593961442522431532) (lf 4362575917) (lf 4362575917)) (node (lf 8389402717) (lf 1130517864806744072) (lf 8389402717) (lf 8389402717)) (node (lf 17114833089) (lf 972885281047347212) (lf 17114833089) (lf 17114833089))) (node (node (lf 1269907) (lf 1135019267223158860) (lf 1269907) (lf 1269907)) (node (lf 8412634141899923931268) (lf 9371765743541136310324) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852564549) (lf 1044920335634071572) (lf 7852564549) (lf 7852564549)) (node (lf 3391789) (lf 891802890870767652) (lf 3391789) (lf 3391789))) (node (node (lf 11745452171) (lf 8264916051025648255006) (lf 11745452171) (lf 11745452171)) (node (lf 42336231399437) (lf 9150548930943806783542) (lf 42336231399437) (lf 42336231399437)) (node (lf 69826438324271) (lf 135250333057072) (lf 69826438324271) (lf 69826438324271)) (node (lf 3375457) (lf 118760409694256) (lf 3375457) (lf 3375457)))) (node (node (node (lf 4764852231) (lf 819749701120606252) (lf 4764852231) (lf 4764852231)) (node (lf 65424633258007) (lf 9297942734051098345516) (lf 65424633258007) (lf 65424633258007)) (node (lf 12618104422856248573974) (lf 138546787287118) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 9372063017957968363702) (lf 1071931485487153160) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 1543675923) (lf 1135007172595253302) (lf 1543675923) (lf 1543675923)) (node (lf 4362592311) (lf 7527091332868290822190) (lf 4362592311) (lf 4362592311)) (node (lf 6376054863) (lf 85221546704908) (lf 6376054863) (lf 6376054863)) (node (lf 3187075) (lf 8707601871202370748430) (lf 3187075) (lf 3187075))) (node (node (lf 14966579343) (lf 117653516222499) (lf 14966579343) (lf 14966579343)) (node (lf 1035945575462789314) (lf 98961684283444) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7047274535) (lf 138001058660388) (lf 7047274535) (lf 7047274535)) (node (lf 3391803) (lf 1107975676205858852) (lf 3391803) (lf 3391803))) (node (node (lf 846771849111306380) (lf 7527082316872943042590) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 114912724033677) (lf 918839882737614912) (lf 114912724033677) (lf 114912724033677)) (node (lf 1958121) (lf 891820488761327684) (lf 1958121) (lf 1958121)) (node (lf 3244397) (lf 1098986073566904388) (lf 3244397) (lf 3244397)))) (node (node (node (lf 109960357789828) (lf 1116987276527599660) (lf 109960357789828) (lf 109960357789828)) (node (lf 106115288719541) (lf 9297978762848117375020) (lf 106115288719541) (lf 106115288719541)) (node (lf 123709622509769) (lf 1117015860944044116) (lf 123709622509769) (lf 123709622509769)) (node (lf 16712114409) (lf 7305793433487435923464) (lf 16712114409) (lf 16712114409))) (node (node (lf 5704687637) (lf 1008911876090257472) (lf 5704687637) (lf 5704687637)) (node (lf 17114325167) (lf 7527172397661583638574) (lf 17114325167) (lf 17114325167)) (node (lf 193520556818512) (lf 1130533258238197772) (lf 193520556818512) (lf 193520556818512)) (node (lf 3195149) (lf 81367081992212) (lf 3195149) (lf 3195149))) (node (node (lf 88255274414894044026257412) (lf 1008923977362178134) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12101532530700077006856) (lf 9371954894725486215220) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 16712016103) (lf 138001863180326) (lf 16712016103) (lf 16712016103)) (node (lf 3227975) (lf 1062968270321975332) (lf 3227975) (lf 3227975))) (node (node (lf 91277957943850287122169894) (lf 9371765731446508404766) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 61028197556239) (lf 1144019866924777536) (lf 61028197556239) (lf 61028197556239)) (node (lf 9224480056519836713138) (lf 1062958374113345606) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3424633) (lf 9076734940747651481668) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 1204363) (lf 136350381572163) (lf 1204363) (lf 1204363)) (node (lf 12148170899) (lf 86867056377886) (lf 12148170899) (lf 12148170899)) (node (lf 15101206729) (lf 9371909869724328706120) (lf 15101206729) (lf 15101206729)) (node (lf 66528440377431) (lf 138004548747372) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 25840603750411) (lf 1135002774548742190) (lf 25840603750411) (lf 25840603750411)) (node (lf 1564851) (lf 94563637772332) (lf 1564851) (lf 1564851)) (node (lf 1827019) (lf 738675560167014408) (lf 1827019) (lf 1827019)) (node (lf 16980549869) (lf 828752500785184780) (lf 16980549869) (lf 16980549869))) (node (node (lf 118209782145159) (lf 1008916280780783688) (lf 118209782145159) (lf 118209782145159)) (node (lf 1663171) (lf 9150548926545760272430) (lf 1663171) (lf 1663171)) (node (lf 1892515) (lf 698140415546802196) (lf 1892515) (lf 1892515)) (node (lf 3440927) (lf 7305649325995941199894) (lf 3440927) (lf 3440927))) (node (node (lf 3288637449) (lf 1144050657881211000) (lf 3288637449) (lf 3288637449)) (node (lf 8560262142083443753096) (lf 9298077847537477845046) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15906726061) (lf 114359611818032) (lf 15906726061) (lf 15906726061)) (node (lf 3375445) (lf 130856380121126) (lf 3375445) (lf 3375445)))) (node (node (node (lf 10000375941) (lf 1008913529518686238) (lf 10000375941) (lf 10000375941)) (node (lf 134702859493557) (lf 9371954882630858309662) (lf 134702859493557) (lf 134702859493557)) (node (lf 12544308438262509879364) (lf 9150548943038434689100) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 140204444672215) (lf 828744803935240200) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 96217938911367) (lf 1116991674574110772) (lf 96217938911367) (lf 96217938911367)) (node (lf 499765) (lf 9372062976718496792620) (lf 499765) (lf 499765)) (node (lf 761941) (lf 1130531058946473992) (lf 761941) (lf 761941)) (node (lf 2089185) (lf 1062968268711362572) (lf 2089185) (lf 2089185))) (node (node (lf 156134677839884) (lf 10939433038) (lf 156134677839884) (lf 156134677839884)) (node (lf 47834058006599) (lf 7896071253637961613364) (lf 47834058006599) (lf 47834058006599)) (node (lf 15638241477) (lf 85222217875478) (lf 15638241477) (lf 15638241477)) (node (lf 3506479) (lf 1062939679260983332) (lf 3506479) (lf 3506479))) (node (node (lf 1417261) (lf 6641611579735509680158) (lf 1417261) (lf 1417261)) (node (lf 59928820162573) (lf 9298167919530025418806) (lf 59928820162573) (lf 59928820162573)) (node (lf 69826438094895) (lf 108864000450630) (lf 69826438094895) (lf 69826438094895)) (node (lf 3490145) (lf 1071965570347876400) (lf 3490145) (lf 3490145)))) (node (node (node (lf 10134560903) (lf 900827139401121836) (lf 10134560903) (lf 10134560903)) (node (lf 11437512784544503578646) (lf 7527082324569524437036) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 119311441649815) (lf 1135024762163740750) (lf 119311441649815) (lf 119311441649815)) (node (lf 2039929) (lf 891787497708060680) (lf 2039929) (lf 2039929))) (node (node (lf 5570224147) (lf 900827140743299136) (lf 5570224147) (lf 5570224147)) (node (lf 4228309039) (lf 8264961095818015064110) (lf 4228309039) (lf 4228309039)) (node (lf 6375989279) (lf 101165472776204) (lf 6375989279) (lf 6375989279)) (node (lf 3260675) (lf 118756785569806) (lf 3260675) (lf 3260675))) (node (node (lf 1843393) (lf 123151745450051) (lf 1843393) (lf 1843393)) (node (lf 1035945575395639430) (lf 1144013269854961716) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7986798663) (lf 1130512369127571492) (lf 7986798663) (lf 7986798663)) (node (lf 3408193) (lf 1044936279626416164) (lf 3408193) (lf 3408193))) (node (node (lf 8707709974640019669132) (lf 8264952079822667284510) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8707854109071898132676) (lf 9298077853035035983936) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15906709713) (lf 118760410406980) (lf 15906709713) (lf 15906709713)) (node (lf 3211631) (lf 1062963873617641552) (lf 3211631) (lf 3211631)))) (node (node (node (lf 7453250302387237781643) (lf 1144008874291871788) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1116998273120780468) (lf 864785691690139692) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 136354476007638) (lf 1144050653250650196) (lf 136354476007638) (lf 136354476007638)) (node (lf 136905641238713) (lf 7674737322161552801800) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 12080816260) (lf 1116999922857476160) (lf 12080816260) (lf 12080816260)) (node (lf 1441187619047702576) (lf 918829987132964910) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1843421) (lf 85221680922638) (lf 1843421) (lf 1843421)) (node (lf 3162383) (lf 882806691967041556) (lf 3162383) (lf 3162383))) (node (node (lf 810742502000967812) (lf 1135024762163740739) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 114912455614601) (lf 7527136373262611120182) (lf 114912455614601) (lf 114912455614601)) (node (lf 1117020816129425608) (lf 138002668584998) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3457353) (lf 9076843009546522525732) (lf 3457353) (lf 3457353))) (node (node (lf 104465350082702) (lf 8265006123018195828766) (lf 104465350082702) (lf 104465350082702)) (node (lf 100949364644900102929465358) (lf 9371909865326282195008) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 68727597867093) (lf 1130537660177088582) (lf 68727597867093) (lf 68727597867093)) (node (lf 3219847) (lf 8560226107782356140102) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 90119) (lf 3473789) (lf 1062968273274765392) (lf 90119)) (node (lf 1071961176664260750) (lf 7896107270340352737310) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 53331750412361) (lf 9372062987713613070400) (lf 53331750412361) (lf 53331750412361)) (node (lf 136905641320629) (lf 1130531063778312272) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 5167489029) (lf 864786796906020910) (lf 5167489029) (lf 5167489029)) (node (lf 1007677) (lf 9298023798844391161900) (lf 1007677) (lf 1007677)) (node (lf 761939) (lf 9372062999808240975958) (lf 761939) (lf 761939)) (node (lf 136904835801273) (lf 8560226073697495678984) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 3691241495) (lf 1144019869408149568) (lf 3691241495) (lf 3691241495)) (node (lf 1581247) (lf 9371864819434403758126) (lf 1581247) (lf 1581247)) (node (lf 843877) (lf 882790748645785614) (lf 843877) (lf 843877)) (node (lf 3424537) (lf 1062950677062189076) (lf 3424537) (lf 3424537))) (node (node (lf 3691372583) (lf 1117015865977405536) (lf 3691372583) (lf 3691372583)) (node (lf 114912455598217) (lf 9150449851752004452406) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040943819) (lf 129752774836262) (lf 16040943819) (lf 16040943819)) (node (lf 3359055) (lf 129749620228134) (lf 3359055) (lf 3359055)))) (node (node (node (lf 7158066364012550996100) (lf 878307491057238046) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1482805) (lf 1144001175227056158) (lf 1482805) (lf 1482805)) (node (lf 5704933395) (lf 963882476215320652) (lf 5704933395) (lf 5704933395)) (node (lf 66528440148023) (lf 1130534363923857512) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 43433863667727) (lf 819754099167117364) (lf 43433863667727) (lf 43433863667727)) (node (lf 1466523) (lf 1144008871808450604) (lf 1466523) (lf 1466523)) (node (lf 1728667) (lf 101165472743432) (lf 1728667) (lf 1728667)) (node (lf 14093884496544902529086) (lf 101164465389580) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 963870386419851398) (lf 112163272900684) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 97926681115941660810297348) (lf 9371954891426951331886) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990819) (lf 101165472841748) (lf 1990819) (lf 1990819)) (node (lf 3162407) (lf 101165136478230) (lf 3162407) (lf 3162407))) (node (node (lf 1333122666856742920) (lf 6641602572536254922782) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 99740291179273090748661770) (lf 1135007169977630774) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16980484269) (lf 138004279394352) (lf 16980484269) (lf 16980484269)) (node (lf 3424599) (lf 14497022000) (lf 3424599) (lf 3424599)))) (node (node (node (lf 13221798021) (lf 1144003926154002462) (lf 13221798021) (lf 13221798021)) (node (lf 134702322458773) (lf 7084333445201925619756) (lf 134702322458773) (lf 134702322458773)) (node (lf 65426781003847) (lf 9371954907919625748556) (lf 65426781003847) (lf 65426781003847)) (node (lf 140204310421687) (lf 972867688592605192) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1712271) (lf 878307492667850806) (lf 1712271) (lf 1712271)) (node (lf 12953559221) (lf 810743596075876398) (lf 12953559221) (lf 12953559221)) (node (lf 16980353229) (lf 1130538755527983112) (lf 16980353229) (lf 16980353229)) (node (lf 2072801) (lf 738668407435853838) (lf 2072801) (lf 2072801))) (node (node (lf 1302559) (lf 123151745400899) (lf 1302559) (lf 1302559)) (node (lf 98531217785703672605851654) (lf 8265042163909842763828) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16443547845) (lf 1044920335768289302) (lf 16443547845) (lf 16443547845)) (node (lf 3326259) (lf 891802890870849572) (lf 3326259) (lf 3326259))) (node (node (lf 59926672416781) (lf 7895990176750040891422) (lf 59926672416781) (lf 59926672416781)) (node (lf 100344827939109294114947084) (lf 900825483825446976) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040911023) (lf 16846094520) (lf 16040911023) (lf 16040911023)) (node (lf 3228003) (lf 134154915053616) (lf 3228003) (lf 3228003)))) (node (node (node (lf 891795199122014343) (lf 107213927071788) (lf 891795199122014343) (lf 891795199122014343)) (node (lf 135802102669463) (lf 9297969755648862617644) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804116066455) (lf 1135043453861691470) (lf 135804116066455) (lf 135804116066455)) (node (lf 136905775554793) (lf 882806691161735176) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 7748434236364146507923) (lf 105564055699520) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8523341855) (lf 864786791201767470) (lf 8523341855) (lf 8523341855)) (node (lf 14967038111) (lf 936833944040112140) (lf 14967038111) (lf 14967038111)) (node (lf 3416479) (lf 1071975468100337678) (lf 3416479) (lf 3416479))) (node (node (lf 352291) (lf 136352529055828) (lf 352291) (lf 352291)) (node (lf 57729796874311) (lf 1144013269855010868) (lf 57729796874311) (lf 57729796874311)) (node (lf 16577847527) (lf 1130533259848810532) (lf 16577847527) (lf 16577847527)) (node (lf 3547567) (lf 7674737337554715590692) (lf 3547567) (lf 3547567))) (node (node (lf 61026184060943) (lf 7527091324072197799966) (lf 61026184060943) (lf 61026184060943)) (node (lf 8707854109071898083468) (lf 1116998268757852224) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7852679251) (lf 1130534361507938372) (lf 7852679251) (lf 7852679251)) (node (lf 3178869) (lf 1099008063799459948) (lf 3178869) (lf 3178869))))) (node (node (node (node (lf 1204357) (lf 3383707) (lf 1071986468182671468) (lf 1204357)) (node (lf 4362477613) (lf 918821190637289502) (lf 4362477613) (lf 4362477613)) (node (lf 1513262256791076936) (lf 9371864833728054919240) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 139104664461493) (lf 1130534362313244752) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 13758472331) (lf 918841538044854318) (lf 13758472331) (lf 13758472331)) (node (lf 417835) (lf 8265042159511796252716) (lf 417835) (lf 417835)) (node (lf 12765696389844770111562) (lf 9372081019704308629600) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 2089211) (lf 1108004264716713992) (lf 2089211) (lf 2089211))) (node (node (lf 47832447049751) (lf 918844288233209928) (lf 47832447049751) (lf 47832447049751)) (node (lf 1597507) (lf 1116988373153202222) (lf 1597507) (lf 1597507)) (node (lf 1892581) (lf 936833944174329870) (lf 1892581) (lf 1892581)) (node (lf 3391773) (lf 7674737328758622568468) (lf 3391773) (lf 3391773))) (node (node (lf 88859811120685952352403462) (lf 1144037459110920259) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 128107668971721) (lf 7896107283534492270646) (lf 128107668971721) (lf 128107668971721)) (node (lf 68726792478797) (lf 138005084799014) (lf 68726792478797) (lf 68726792478797)) (node (lf 3244369) (lf 14497021990) (lf 3244369) (lf 3244369)))) (node (node (node (lf 4630618117) (lf 86866653634590) (lf 4630618117) (lf 4630618117)) (node (lf 11363464594523139899412) (lf 1134993975838146590) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 14430134419) (lf 1144026463994495052) (lf 14430134419) (lf 14430134419)) (node (lf 69826975162423) (lf 972854494452875272) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 9961593105864873598982) (lf 98961684070435) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 2056347) (lf 9150548925446248644652) (lf 2056347) (lf 2056347)) (node (lf 1810525) (lf 891797947497889800) (lf 1810525) (lf 1810525)) (node (lf 9408965512754617893054) (lf 1107962482066325516) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 18790662152) (lf 1008918479804039244) (lf 18790662152) (lf 18790662152)) (node (lf 125907840311429) (lf 7084369478396991160372) (lf 125907840311429) (lf 125907840311429)) (node (lf 7852630117) (lf 936833944576983060) (lf 7852630117) (lf 7852630117)) (node (lf 3506473) (lf 90163175014436) (lf 3506473) (lf 3506473))) (node (node (lf 11745468587) (lf 774706002561171486) (lf 11745468587) (lf 11745468587)) (node (lf 1053954476615417994) (lf 1135007169977679926) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 9298226494919463764140) (lf 138004682096688) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3440987) (lf 134152767569968) (lf 3440987) (lf 3440987)))) (node (node (node (lf 4764803079) (lf 878297596391964716) (lf 4764803079) (lf 4764803079)) (node (lf 9002857884217955877012) (lf 7895990184446622285868) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12617996332616565440534) (lf 117653516222542) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 140204310192311) (lf 882780298319020040) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1712265) (lf 100061195821110) (lf 1712265) (lf 1712265)) (node (lf 16980091053) (lf 9297969756748374245422) (lf 16980091053) (lf 16980091053)) (node (lf 6510338127) (lf 1130484879725854732) (lf 6510338127) (lf 6510338127)) (node (lf 1843393) (lf 7674584203072756809742) (lf 1843393) (lf 1843393))) (node (node (lf 10551960982613777367054) (lf 138546787237955) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 118210990497927) (lf 8265060178308352278580) (lf 118210990497927) (lf 118210990497927)) (node (lf 7449944167) (lf 137999715450916) (lf 7449944167) (lf 7449944167)) (node (lf 3408183) (lf 1062939679261065252) (lf 3408183) (lf 3408183))) (node (node (lf 95119232770189) (lf 9371729702649489375262) (lf 95119232770189) (lf 95119232770189)) (node (lf 112713566560397) (lf 9150485886046581620800) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040960233) (lf 138004548485228) (lf 16040960233) (lf 16040960233)) (node (lf 3178857) (lf 891820490707484740) (lf 3178857) (lf 3178857)))) (node (node (node (lf 598025) (lf 1008900880973791267) (lf 598025) (lf 598025)) (node (lf 1107986675685277846) (lf 819749695416352812) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 9076770979996205891734) (lf 1117010363385823316) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 136905775456473) (lf 1044936277747367944) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 434197) (lf 963875884313002048) (lf 434197) (lf 434197)) (node (lf 12819292319) (lf 9150449847353957941294) (lf 12819292319) (lf 12819292319)) (node (lf 1585320401457348688) (lf 1044920335097200652) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3547567) (lf 7305649324896429572116) (lf 3547567) (lf 3547567))) (node (node (lf 1466531) (lf 139648916504660) (lf 1466531) (lf 1466531)) (node (lf 44535120437257) (lf 9371909858729212428340) (lf 44535120437257) (lf 44535120437257)) (node (lf 1908841) (lf 12349300774) (lf 1908841) (lf 1908841)) (node (lf 3293509) (lf 972891879727824932) (lf 3293509) (lf 3293509))) (node (node (lf 34637770711055) (lf 8264961087021922041886) (lf 34637770711055) (lf 34637770711055)) (node (lf 52232238784527) (lf 1008911876090396736) (lf 52232238784527) (lf 52232238784527)) (node (lf 16577896691) (lf 138003206422598) (lf 16577896691) (lf 16577896691)) (node (lf 3252619) (lf 972891881875308612) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1204359) (lf 3506559) (lf 1204359) (lf 1204359)) (node (lf 3691405331) (lf 9150503881753393463326) (lf 3691405331) (lf 3691405331)) (node (lf 14027432137) (lf 1135017065582329928) (lf 14027432137) (lf 14027432137)) (node (lf 1135043461982748852) (lf 127557845606504) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 112711552835717) (lf 1008901980485435427) (lf 112711552835717) (lf 112711552835717)) (node (lf 1548459) (lf 9150503889449974857772) (lf 1548459) (lf 1548459)) (node (lf 2056413) (lf 698136016694919176) (lf 2056413) (lf 2056413)) (node (lf 14020088513050675347548) (lf 6051207673089068548108) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 100615985488007) (lf 109956800512035) (lf 100615985488007) (lf 100615985488007)) (node (lf 680003) (lf 1116988373153251374) (lf 680003) (lf 680003)) (node (lf 1876131) (lf 1062934733740933134) (lf 1876131) (lf 1876131)) (node (lf 3522845) (lf 1044953870738718740) (lf 3522845) (lf 3522845))) (node (node (lf 3288653833) (lf 1135043458626453624) (lf 3288653833) (lf 3288653833)) (node (lf 8560226109437932765320) (lf 7896125297933001785398) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 68726792233005) (lf 138001863180336) (lf 68726792233005) (lf 68726792233005)) (node (lf 3277139) (lf 936856480001851430) (lf 3277139) (lf 3277139)))) (node (node (node (lf 10000343173) (lf 86867056287774) (lf 10000343173) (lf 10000343173)) (node (lf 134702322573477) (lf 9371909846634584522782) (lf 134702322573477) (lf 134702322573477)) (node (lf 46734814781461) (lf 1135019264605585484) (lf 46734814781461) (lf 46734814781461)) (node (lf 113038991888536552793096246) (lf 7305577260705321746440) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 11745222791) (lf 1008905279020367907) (lf 11745222791) (lf 11745222791)) (node (lf 532541) (lf 9298167914032467279916) (lf 532541) (lf 532541)) (node (lf 794717) (lf 118757658787848) (lf 794717) (lf 794717)) (node (lf 2089209) (lf 972886380558991372) (lf 2089209) (lf 2089209))) (node (node (lf 1269899) (lf 1135019269370642508) (lf 1269899) (lf 1269899)) (node (lf 1026930679425286276) (lf 7527136372163099492404) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 6778560549) (lf 1130537656821645332) (lf 6778560549) (lf 6778560549)) (node (lf 3457325) (lf 936838887815561252) (lf 3457325) (lf 3457325))) (node (node (lf 15772016811) (lf 9150359766565317345310) (lf 15772016811) (lf 15772016811)) (node (lf 59928551710733) (lf 9298122883533751631926) (lf 59928551710733) (lf 59928551710733)) (node (lf 69826438291535) (lf 138005219033136) (lf 69826438291535) (lf 69826438291535)) (node (lf 3408225) (lf 1044942872669356080) (lf 3408225) (lf 3408225)))) (node (node (node (lf 2617434119) (lf 864785690750451747) (lf 2617434119) (lf 2617434119)) (node (lf 65424633159703) (lf 9371729710346070769708) (lf 65424633159703) (lf 65424633159703)) (node (lf 119311441748167) (lf 139646433132622) (lf 119311441748167) (lf 119311441748167)) (node (lf 9372063017957968232630) (lf 1098953083654029320) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 3422724115) (lf 1135007169977540662) (lf 3422724115) (lf 3422724115)) (node (lf 4362592303) (lf 819750794927980590) (lf 4362592303) (lf 4362592303)) (node (lf 8523604055) (lf 137998104838156) (lf 8523604055) (lf 8523604055)) (node (lf 3195139) (lf 8781388847497343172622) (lf 3195139) (lf 3195139))) (node (node (lf 8191210140077751713934) (lf 117658683621460) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 963880284776317062) (lf 963869282075787316) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7986864231) (lf 882795697320525860) (lf 7986864231) (lf 7986864231)) (node (lf 3506491) (lf 891813892295540772) (lf 3506491) (lf 3506491))) (node (node (lf 1062952877763674276) (lf 810734799580200990) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 130306960629957) (lf 7896125303430559924288) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040927441) (lf 1130512371275055172) (lf 16040927441) (lf 16040927441)) (node (lf 3309933) (lf 118760544862278) (lf 3309933) (lf 3309933)))) (node (node (node (lf 1006739467) (lf 1116999921515298860) (lf 1006739467) (lf 1006739467)) (node (lf 136901614297269) (lf 9371765739143089799212) (lf 136901614297269) (lf 136901614297269)) (node (lf 136903762043081) (lf 1135030259721961556) (lf 136903762043081) (lf 136903762043081)) (node (lf 16712114393) (lf 7674728314962298044424) (lf 16712114393) (lf 16712114393))) (node (node (lf 98966046916740) (lf 1008913531800387648) (lf 98966046916740) (lf 98966046916740)) (node (lf 17114325151) (lf 900815588220796974) (lf 17114325151) (lf 17114325151)) (node (lf 193520556802128) (lf 1098963530625744908) (lf 193520556802128) (lf 193520556802128)) (node (lf 3244301) (lf 101165002260500) (lf 3244301) (lf 3244301))) (node (node (lf 99517413499013) (lf 1117010366271782998) (lf 99517413499013) (lf 99517413499013)) (node (lf 119310502125765) (lf 9372062981116543303732) (lf 119310502125765) (lf 119310502125765)) (node (lf 15638257865) (lf 108862053597222) (lf 15638257865) (lf 15638257865)) (node (lf 3260743) (lf 1071975469576732708) (lf 3260743) (lf 3260743))) (node (node (lf 91277957943850287122169870) (lf 7527136360068471586846) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 61028197523471) (lf 8265105220901695832128) (lf 61028197523471) (lf 61028197523471)) (node (lf 2007157) (lf 1130533262130511942) (lf 2007157) (lf 2007157)) (node (lf 3449251) (lf 1044953873959944260) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1335435) (lf 774708756708950046) (lf 1335435) (lf 1335435)) (node (lf 16308936883) (lf 963857187447881758) (lf 16308936883) (lf 16308936883)) (node (lf 1712329) (lf 9150593976835685220424) (lf 1712329) (lf 1712329)) (node (lf 69827109511271) (lf 138005085618292) (lf 69827109511271) (lf 69827109511271))) (node (node (lf 43432789794827) (lf 1135014320159031342) (lf 43432789794827) (lf 43432789794827)) (node (lf 1564843) (lf 963864884029276204) (lf 1564843) (lf 1564843)) (node (lf 2056415) (lf 85221278269448) (lf 2056415) (lf 2056415)) (node (lf 16980549853) (lf 7305649320498383061004) (lf 16980549853) (lf 16980549853))) (node (node (lf 819742003734659206) (lf 1135017070347386952) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1728707) (lf 9298122879135705120814) (lf 1728707) (lf 1728707)) (node (lf 1990891) (lf 738675560972320788) (lf 1990891) (lf 1990891)) (node (lf 3473695) (lf 7674584207470803320854) (lf 3473695) (lf 3473695))) (node (node (lf 7046832165) (lf 1144052854756982908) (lf 7046832165) (lf 7046832165)) (node (lf 1663051) (lf 9371864823832450269238) (lf 1663051) (lf 1663051)) (node (lf 130307900154029) (lf 138002668585008) (lf 130307900154029) (lf 130307900154029)) (node (lf 3391829) (lf 1062977062656868390) (lf 3391829) (lf 3391829)))) (node (node (node (lf 11074117765) (lf 1116979577060089886) (lf 11074117765) (lf 11074117765)) (node (lf 101716973625493) (lf 9298275992726942973982) (lf 101716973625493) (lf 101716973625493)) (node (lf 12544200348022960848916) (lf 9298122895628379537484) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 136905775440087) (lf 972859992011096072) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 783713206178758790) (lf 1135006073083625524) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 8389107765) (lf 9372080991117006307372) (lf 8389107765) (lf 8389107765)) (node (lf 8389369933) (lf 1062934733338279944) (lf 8389369933) (lf 8389369933)) (node (lf 2089153) (lf 828743704826249230) (lf 2089153) (lf 2089153))) (node (node (lf 156136825323532) (lf 5637783619) (lf 156136825323532) (lf 156136825323532)) (node (lf 56630687948871) (lf 8265006135112823734324) (lf 56630687948871) (lf 56630687948871)) (node (lf 15638241445) (lf 101165472858134) (lf 15638241445) (lf 15638241445)) (node (lf 3178801) (lf 1071946878649942052) (lf 3178801) (lf 3178801))) (node (node (lf 26941055131685) (lf 6715398556030482104350) (lf 26941055131685) (lf 26941055131685)) (node (lf 59928551661581) (lf 9371954895824997842998) (lf 59928551661581) (lf 59928551661581)) (node (lf 13503516619794991923246) (lf 138001998348358) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3514795) (lf 118761215098928) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13355786375) (lf 918828887084204067) (lf 13355786375) (lf 13355786375)) (node (lf 11437512780695877238806) (lf 810742496161595436) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 135804250415255) (lf 1144031961552699470) (lf 135804250415255) (lf 135804250415255)) (node (lf 66528440393833) (lf 936823494652854280) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10134659219) (lf 918839888039215168) (lf 10134659219) (lf 10134659219)) (node (lf 4228309023) (lf 9150404811357684154414) (lf 4228309023) (lf 4228309023)) (node (lf 8523603999) (lf 138001058463756) (lf 8523603999) (lf 8523603999)) (node (lf 3293443) (lf 118756785651726) (lf 3293443) (lf 3293443))) (node (node (lf 15033958558) (lf 123158389325908) (lf 15033958558) (lf 15033958558)) (node (lf 1646665) (lf 963869282075836468) (lf 1646665) (lf 1646665)) (node (lf 6912794663) (lf 138003206144036) (lf 6912794663) (lf 6912794663)) (node (lf 3440961) (lf 1062950678135930916) (lf 3440961) (lf 3440961))) (node (node (lf 1062952877763625100) (lf 9150395795362336374814) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 8117504253868195217548) (lf 9371864829330008408128) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1941713) (lf 138003206406212) (lf 1941713) (lf 1941713)) (node (lf 3244399) (lf 127557845844072) (lf 3244399) (lf 3244399)))) (node (node (node (lf 1155085) (lf 1144021519279570988) (lf 1155085) (lf 1155085)) (node (lf 136352328261814) (lf 864785692092792876) (lf 136352328261814) (lf 136352328261814)) (node (lf 136354006221000) (lf 1144052852273938516) (lf 136354006221000) (lf 136354006221000)) (node (lf 136905641107641) (lf 972886380290555912) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1237015) (lf 1135012670153392192) (lf 1237015) (lf 1237015)) (node (lf 175926223028284) (lf 7896125293534955274286) (lf 175926223028284) (lf 175926223028284)) (node (lf 15101272273) (lf 137998239055886) (lf 15101272273) (lf 15101272273)) (node (lf 3211535) (lf 891813891221798932) (lf 3211535) (lf 3211535))) (node (node (lf 1026919682631049378) (lf 1135024766928781398) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 128107668906183) (lf 864791189248278582) (lf 128107668906183) (lf 128107668906183)) (node (lf 7449976939) (lf 14496784422) (lf 7449976939) (lf 7449976939)) (node (lf 3162443) (lf 12348424230) (lf 3162443) (lf 3162443))) (node (node (lf 130854635823274) (lf 9150449838557864919070) (lf 130854635823274) (lf 130854635823274)) (node (lf 100949364644899552838074382) (lf 9150593972437638709312) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 68727597867061) (lf 1130538759688732742) (lf 68727597867061) (lf 68727597867061)) (node (lf 3375485) (lf 1044953874094161990) (lf 3375485) (lf 3375485)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3506557) (lf 1071975472529522768) (lf 77978150488493595035746308)) (node (lf 3288719405) (lf 8265042151815214858270) (lf 3288719405) (lf 3288719405)) (node (lf 53331750395977) (lf 9372081002112122585152) (lf 53331750395977) (lf 53331750395977)) (node (lf 139104664576181) (lf 1062963871671484496) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 5167751181) (lf 878307492130979886) (lf 5167751181) (lf 5167751181)) (node (lf 516147) (lf 9371810775139363586092) (lf 516147) (lf 516147)) (node (lf 761931) (lf 9372081014206750490710) (lf 761931) (lf 761931)) (node (lf 1024123) (lf 1044953869933412360) (lf 1024123) (lf 1024123))) (node (node (lf 5838725143) (lf 1144019866924638272) (lf 5838725143) (lf 5838725143)) (node (lf 12953559225) (lf 95663149400110) (lf 12953559225) (lf 12953559225)) (node (lf 876647) (lf 1130511268139532302) (lf 876647) (lf 876647)) (node (lf 3490073) (lf 7305793440084505690132) (lf 3490073) (lf 3490073))) (node (node (lf 6912598055) (lf 1135030262339436640) (lf 6912598055) (lf 6912598055)) (node (lf 128107668906181) (lf 9298023804341949300790) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040943787) (lf 138004547862566) (lf 16040943787) (lf 16040943787)) (node (lf 3457359) (lf 134148203610150) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1089541) (lf 900827138461597726) (lf 1089541) (lf 1089541)) (node (lf 29140480991253) (lf 963857187447930910) (lf 29140480991253) (lf 29140480991253)) (node (lf 7718232147) (lf 1008918473160114252) (lf 7718232147) (lf 7718232147)) (node (lf 69826975260759) (lf 1130538761970434152) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 9961448981879698046982) (lf 864790088797028387) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 2056371) (lf 1008900880974118956) (lf 2056371) (lf 2056371)) (node (lf 2056395) (lf 138001058430984) (lf 2056395) (lf 2056395)) (node (lf 14093884496544902398014) (lf 118756651433996) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1543675913) (lf 112163272949836) (lf 1543675913) (lf 1543675913)) (node (lf 97926681115943859833552900) (lf 9298276001523035996206) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 8929278100447367282850) (lf 101165002874900) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3309863) (lf 118757322522646) (lf 3309863) (lf 3309863))) (node (node (lf 1400875) (lf 6715389548831227346974) (lf 1400875) (lf 1400875)) (node (lf 15772262603) (lf 1144014369366589494) (lf 15772262603) (lf 15772262603)) (node (lf 15906480301) (lf 129752774836272) (lf 15906480301) (lf 15906480301)) (node (lf 3490135) (lf 127555697705008) (lf 3490135) (lf 3490135)))) (node (node (node (lf 7231862348606289805445) (lf 1144001175226966046) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 6936804533563976614036) (lf 7527055302971760164908) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 47834326425623) (lf 9298276018015710412876) (lf 47834326425623) (lf 47834326425623)) (node (lf 135805995245751) (lf 9002749773083725561864) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1155209) (lf 918834384642424867) (lf 1155209) (lf 1155209)) (node (lf 12953559213) (lf 7896017207143898185774) (lf 12953559213) (lf 12953559213)) (node (lf 138553499295948) (lf 698136016963354636) (lf 138553499295948) (lf 138553499295948)) (node (lf 2072769) (lf 828752500919402510) (lf 2072769) (lf 2072769))) (node (node (lf 1288081172555022350) (lf 123158389325902) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 98531217821732469624815622) (lf 918833285265195060) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16443547813) (lf 1071941933532561430) (lf 16443547813) (lf 16443547813)) (node (lf 3391797) (lf 936838887815643172) (lf 3391797) (lf 3391797))) (node (node (lf 59926403915789) (lf 8264925058224903012382) (lf 59926403915789) (lf 59926403915789)) (node (lf 100344827939109294114897932) (lf 900825484228100160) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 17114718383) (lf 127555698122856) (lf 17114718383) (lf 17114718383)) (node (lf 3260771) (lf 135254426697776) (lf 3260771) (lf 3260771)))) (node (node (node (lf 1122313) (lf 107213927120940) (lf 1122313) (lf 1122313)) (node (lf 855785096552530070) (lf 9371756731943835041836) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 9076798002144061571270) (lf 1144050653250650190) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16712130793) (lf 891813890416492552) (lf 16712130793) (lf 16712130793))) (node (node (lf 1220629) (lf 105558753960000) (lf 1220629) (lf 1220629)) (node (lf 12953575607) (lf 864786791604420654) (lf 12953575607) (lf 12953575607)) (node (lf 17114587295) (lf 1130517865075179532) (lf 17114587295) (lf 17114587295)) (node (lf 3449251) (lf 738671705299648532) (lf 3449251) (lf 3449251))) (node (node (lf 417827) (lf 138549404860500) (lf 417827) (lf 417827)) (node (lf 44535120453641) (lf 8265105214304626065460) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040911047) (lf 1071946881670430756) (lf 16040911047) (lf 16040911047)) (node (lf 3178821) (lf 972886382169604132) (lf 3178821) (lf 3178821))) (node (node (lf 25841409253391) (lf 819741998834958366) (lf 25841409253391) (lf 25841409253391)) (node (lf 44535523139599) (lf 1135012667535769664) (lf 44535523139599) (lf 44535523139599)) (node (lf 7852679219) (lf 936857584546742342) (lf 7852679219) (lf 7852679219)) (node (lf 3277173) (lf 7674737355146901635140) (lf 3277173) (lf 3277173))))) (node (node (node (node (lf 1335429) (lf 3408255) (lf 1335429) (lf 1335429)) (node (lf 1369129474381430828) (lf 918821191039942686) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 1513262256791060552) (lf 963880277192065096) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 1135043461982863588) (lf 1098992668690514000) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 11610988677) (lf 107214061289518) (lf 11610988677) (lf 11610988677)) (node (lf 11585104751533025017898) (lf 918828887218683948) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 1827037) (lf 9372081032898448162936) (lf 1827037) (lf 1827037)) (node (lf 2056435) (lf 6051171644292049518604) (lf 2056435) (lf 2056435))) (node (node (lf 100615985488019) (lf 109956397858851) (lf 100615985488019) (lf 100615985488019)) (node (lf 565315) (lf 1135002771931119662) (lf 565315) (lf 565315)) (node (lf 1925349) (lf 1130517865209397262) (lf 1925349) (lf 1925349)) (node (lf 3440925) (lf 972891878654083092) (lf 3440925) (lf 3440925))) (node (node (lf 3288653861) (lf 1144037463741677664) (lf 3288653861) (lf 3288653861)) (node (lf 128107668906121) (lf 8265042165009354391606) (lf 128107668906121) (lf 128107668906121)) (node (lf 68726792478765) (lf 12349300784) (lf 68726792478765) (lf 68726792478765)) (node (lf 3342673) (lf 127555697704998) (lf 3342673) (lf 3342673)))) (node (node (node (lf 4630683653) (lf 107212987547678) (lf 4630683653) (lf 4630683653)) (node (lf 11363716799950764785684) (lf 1144001175227105310) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 16309182611) (lf 963882476215369804) (lf 16309182611) (lf 16309182611)) (node (lf 69826975031351) (lf 639585916427550728) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 10671480971) (lf 98966985932852) (lf 10671480971) (lf 10671480971)) (node (lf 9224227824150015983770) (lf 9298122878036193493036) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6510321749) (lf 1130512367248523272) (lf 6510321749) (lf 6510321749)) (node (lf 17114833145) (lf 1062950676525318156) (lf 17114833145) (lf 17114833145))) (node (node (lf 18790645768) (lf 1117004865827602467) (lf 18790645768) (lf 18790645768)) (node (lf 1026932878649893058) (lf 8264961099116549947444) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 7315693637) (lf 1130517865612050452) (lf 7315693637) (lf 7315693637)) (node (lf 3244331) (lf 101166075920420) (lf 3244331) (lf 3244331))) (node (node (lf 11611234443) (lf 774706002963824670) (lf 11611234443) (lf 11611234443)) (node (lf 1679437) (lf 1144014369366638646) (lf 1679437) (lf 1679437)) (node (lf 1957999) (lf 134150821412912) (lf 1957999) (lf 1957999)) (node (lf 3490139) (lf 891820483057057840) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1543626759) (lf 810742494416699427) (lf 1543626759) (lf 1543626759)) (node (lf 1499191) (lf 8264925065921484406828) (lf 1499191) (lf 1499191)) (node (lf 12618104422856248672278) (lf 123151745450062) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 135805189939383) (lf 936823494652772360) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 114358739894408) (lf 963870386754863158) (lf 114358739894408) (lf 114358739894408)) (node (lf 1135012671898681516) (lf 9371756733043346669614) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 8523620447) (lf 738675560435449868) (lf 8523620447) (lf 8523620447)) (node (lf 1144052860462039232) (lf 972867688995258382) (lf 1144052860462039232) (lf 1144052860462039232))) (node (node (lf 10671546511) (lf 138551552344142) (lf 10671546511) (lf 10671546511)) (node (lf 127007083520135) (lf 9150503893848021368884) (lf 127007083520135) (lf 127007083520135)) (node (lf 7986815079) (lf 90170355744804) (lf 7986815079) (lf 7986815079)) (node (lf 3424567) (lf 1071946878650023972) (lf 3424567) (lf 3424567))) (node (node (lf 130303739125925) (lf 6715425577628246376478) (lf 130303739125925) (lf 130303739125925)) (node (lf 121510062301381) (lf 9298059838636526469184) (lf 121510062301381) (lf 121510062301381)) (node (lf 1958125) (lf 138004682702958) (lf 1958125) (lf 1958125)) (node (lf 3211625) (lf 936856486981271620) (lf 3211625) (lf 3211625)))) (node (node (node (lf 13490004103) (lf 1008900885470511148) (lf 13490004103) (lf 13490004103)) (node (lf 1107989974287310998) (lf 819749695819005996) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 9076798002144061472918) (lf 1135024762163740756) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 136905775456441) (lf 1062950676256882696) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 696341) (lf 963877535526600768) (lf 696341) (lf 696341)) (node (lf 17114325175) (lf 9298023799943902789678) (lf 17114325175) (lf 17114325175)) (node (lf 193520556818524) (lf 1130531059214909452) (lf 193520556818524) (lf 193520556818524)) (node (lf 3383707) (lf 7674584206371291693076) (lf 3383707) (lf 3383707))) (node (node (lf 1351717) (lf 139646433132611) (lf 1351717) (lf 1351717)) (node (lf 57729259970569) (lf 9150593965840568942644) (lf 57729259970569) (lf 57729259970569)) (node (lf 8121032807) (lf 16845832230) (lf 8121032807) (lf 8121032807)) (node (lf 3162439) (lf 8560226089090658467876) (lf 3162439) (lf 3162439))) (node (node (lf 61026049777679) (lf 9150404802561591132190) (lf 61026049777679) (lf 61026049777679)) (node (lf 61028331806735) (lf 1116998268757901376) (lf 61028331806735) (lf 61028331806735)) (node (lf 16443662547) (lf 1044943975603830854) (lf 16443662547) (lf 16443662547)) (node (lf 3277175) (lf 8560226106682844512324) (lf 3277175) (lf 3277175))))) (node (node (node (node (lf 1335431) (lf 3539327) (lf 1335431) (lf 1335431)) (node (lf 92487031301390908245950482) (lf 9298077834343338311710) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 15101206733) (lf 1144024264971288648) (lf 15101206733) (lf 15101206733)) (node (lf 2023543) (lf 138004280311912) (lf 2023543) (lf 2023543))) (node (node (lf 918828891447050372) (lf 1008901984982138926) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1548443) (lf 9298077842039919706156) (lf 1548443) (lf 1548443)) (node (lf 1810587) (lf 1130481580922486792) (lf 1810587) (lf 1810587)) (node (lf 14020088513050675216444) (lf 738667307253137420) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 118208171532423) (lf 109964249694280) (lf 118208171532423) (lf 118208171532423)) (node (lf 1614019) (lf 1135002771931168814) (lf 1614019) (lf 1614019)) (node (lf 1990887) (lf 1071941932995690510) (lf 1990887) (lf 1990887)) (node (lf 3359007) (lf 738672804811276310) (lf 3359007) (lf 3359007))) (node (node (lf 7046832167) (lf 1144050655733727352) (lf 7046832167) (lf 7046832167)) (node (lf 8560262138234951729288) (lf 8265060179407863906358) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 13429720636300764741676) (lf 108862053597232) (lf 13429720636300764741676) (lf 13429720636300764741676)) (node (lf 3293523) (lf 118761215098918) (lf 3293523) (lf 3293523)))) (node (node (node (lf 11074084997) (lf 107212987596830) (lf 11074084997) (lf 11074084997)) (node (lf 103916265447589) (lf 9150593953745941037086) (lf 103916265447589) (lf 103916265447589)) (node (lf 64327135158293) (lf 1144026463994544204) (lf 64327135158293) (lf 64327135158293)) (node (lf 136905775538391) (lf 7674512142180183867400) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 11745353871) (lf 1008905283517022260) (lf 11745353871) (lf 11745353871)) (node (lf 8389140541) (lf 9371954890327439704108) (lf 8389140541) (lf 8389140541)) (node (lf 6241820749) (lf 138003205914632) (lf 6241820749) (lf 6241820749)) (node (lf 17114800353) (lf 972891878117212172) (lf 17114800353) (lf 17114800353))) (node (node (lf 4093812749) (lf 1144026466477916236) (lf 4093812749) (lf 4093812749)) (node (lf 1026932878448541828) (lf 864790089736650804) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15906709733) (lf 738675561106538518) (lf 15906709733) (lf 15906709733)) (node (lf 3359023) (lf 118758261964836) (lf 3359023) (lf 3359023))) (node (node (lf 15771984011) (lf 9297933719155262193694) (lf 15771984011) (lf 15771984011)) (node (lf 59928820162629) (lf 9371909859828724056118) (lf 59928820162629) (lf 59928820162629)) (node (lf 69826438291503) (lf 107764488822852) (lf 69826438291503) (lf 69826438291503)) (node (lf 3440993) (lf 118760543928368) (lf 3440993) (lf 3440993)))) (node (node (node (lf 4765048839) (lf 864785697394393132) (lf 4765048839) (lf 4765048839)) (node (lf 11437260579116744491030) (lf 6715425585324827770924) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 122610110881991) (lf 1008923970718318670) (lf 122610110881991) (lf 122610110881991)) (node (lf 9372063017957162926262) (lf 101164196954120) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 5570207763) (lf 1135014320695902262) (lf 5570207763) (lf 5570207763)) (node (lf 4362592287) (lf 819750795330633774) (lf 4362592287) (lf 4362592287)) (node (lf 6376054815) (lf 85221546786828) (lf 6376054815) (lf 6376054815)) (node (lf 3219847) (lf 9002749776382260445198) (lf 3219847) (lf 3219847))) (node (node (lf 1581215) (lf 117660831105108) (lf 1581215) (lf 1581215)) (node (lf 1035937878814244998) (lf 1008905279020580916) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7449927751) (lf 891802896575283236) (lf 7449927751) (lf 7449927751)) (node (lf 3350935) (lf 936849888569327652) (lf 3350935) (lf 3350935))) (node (node (lf 1062944631225090188) (lf 810734799982854174) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 121509793800333) (lf 8265060184905422045248) (lf 121509793800333) (lf 121509793800333)) (node (lf 1958097) (lf 936856485035114564) (lf 1958097) (lf 1958097)) (node (lf 3342701) (lf 1044943977549987910) (lf 3342701) (lf 3342701)))) (node (node (node (lf 5033271307) (lf 1135001675037114412) (lf 5033271307) (lf 5033271307)) (node (lf 136902151184565) (lf 7379562415175108132908) (lf 136902151184565) (lf 136902151184565)) (node (lf 136904298930377) (lf 1144037459110920276) (lf 136904298930377) (lf 136904298930377)) (node (lf 16712114361) (lf 972885280778911752) (lf 16712114361) (lf 16712114361))) (node (node (lf 10000416900) (lf 1116998271643877440) (lf 10000416900) (lf 10000416900)) (node (lf 1581121) (lf 8265042160611307880494) (lf 1581121) (lf 1581121)) (node (lf 1843423) (lf 698140415144149006) (lf 1843423) (lf 1843423)) (node (lf 3293453) (lf 118757188304916) (lf 3293453) (lf 3293453))) (node (node (lf 125906229502117) (lf 1117010368419266646) (lf 125906229502117) (lf 125906229502117)) (node (lf 128106595147973) (lf 9372080995515052818484) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638241481) (lf 138001997414438) (lf 15638241481) (lf 15638241481)) (node (lf 3293511) (lf 1108004266595762212) (lf 3293511) (lf 3293511))) (node (node (lf 91277957943849737030778894) (lf 864777995511398430) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 100949364644900102929465414) (lf 9150548936441364922432) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 68727597867123) (lf 1071965573368102982) (lf 68727597867123) (lf 68727597867123)) (node (lf 3539321) (lf 1062968272469459012) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 1597579) (lf 878296495940796446) (lf 1597579) (lf 1597579)) (node (lf 12282388627) (lf 1008893184392675358) (lf 12282388627) (lf 12282388627)) (node (lf 1843409) (lf 9298167929425630068808) (lf 1843409) (lf 1843409)) (node (lf 69827109511255) (lf 135254427000950) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 25840603750407) (lf 1144009971319816227) (lf 25840603750407) (lf 25840603750407)) (node (lf 1564827) (lf 1008900880974069804) (lf 1564827) (lf 1564827)) (node (lf 1826971) (lf 137997836402696) (lf 1826971) (lf 1826971)) (node (lf 9335178535360133824700) (lf 7674584201973245181964) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 963857191810515078) (lf 1144024269602144328) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1613893) (lf 9371909855430677545006) (lf 1613893) (lf 1613893)) (node (lf 1925315) (lf 85222083575828) (lf 1925315) (lf 1925315)) (node (lf 3490079) (lf 972867689532129302) (lf 3490079) (lf 3490079))) (node (node (lf 7046733833) (lf 1144052852273938499) (lf 7046733833) (lf 7046733833)) (node (lf 5302231115) (lf 100061195911222) (lf 5302231115) (lf 5302231115)) (node (lf 15906676941) (lf 14496784432) (lf 15906676941) (lf 15906676941)) (node (lf 3424597) (lf 107764488110128) (lf 3424597) (lf 3424597)))) (node (node (node (lf 13221601413) (lf 1134996726899245086) (lf 13221601413) (lf 13221601413)) (node (lf 134702591025317) (lf 9372062969021915398174) (lf 134702591025317) (lf 134702591025317)) (node (lf 12544308438262509879316) (lf 9371909871923351961676) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 136905775440055) (lf 738665108900970504) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 9597722761) (lf 1135006070465912884) (lf 9597722761) (lf 9597722761)) (node (lf 499757) (lf 7084360467899201519662) (lf 499757) (lf 499757)) (node (lf 761933) (lf 1130533257969762312) (lf 761933) (lf 761933)) (node (lf 2072825) (lf 7674512145478718750734) (lf 2072825) (lf 2072825))) (node (node (lf 156136825651220) (lf 13086916686) (lf 156136825651220) (lf 156136825651220)) (node (lf 47834057990151) (lf 9150449850652492824628) (lf 47834057990151) (lf 47834057990151)) (node (lf 16443613413) (lf 882790749182656534) (lf 16443613413) (lf 16443613413)) (node (lf 3244337) (lf 1098968476816818212) (lf 3244337) (lf 3244337))) (node (node (lf 59926403964941) (lf 7084333437505344225310) (lf 59926403964941) (lf 59926403964941)) (node (lf 100344827939109294114947140) (lf 9298276005921082507318) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 17114718443) (lf 114361558589520) (lf 17114718443) (lf 17114718443)) (node (lf 3539297) (lf 127557845188656) (lf 3539297) (lf 3539297)))) (node (node (node (lf 10134610055) (lf 918828892922937388) (lf 10134610055) (lf 10134610055)) (node (lf 11437512784544503480342) (lf 810742496564248620) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 135804116164807) (lf 1117015860944044110) (lf 135804116164807) (lf 135804116164807)) (node (lf 206716307161204) (lf 118756382998536) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 12013707411) (lf 918841539252813888) (lf 12013707411) (lf 12013707411)) (node (lf 8523341879) (lf 9297978763947629002798) (lf 8523341879) (lf 8523341879)) (node (lf 15101321431) (lf 882790748511567884) (lf 15101321431) (lf 15101321431)) (node (lf 3318163) (lf 972886380693209102) (lf 3318163) (lf 3318163))) (node (node (lf 1335331) (lf 136347495596067) (lf 1335331) (lf 1335331)) (node (lf 44535120453701) (lf 1008905279020630068) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040927463) (lf 1044925283906158628) (lf 16040927463) (lf 16040927463)) (node (lf 3473729) (lf 7305793448880598712356) (lf 3473729) (lf 3473729))) (node (node (lf 1433647) (lf 9297969747952281223198) (lf 1433647) (lf 1433647)) (node (lf 8707800064226900869260) (lf 105558754050112) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1908945) (lf 1044942876092203076) (lf 1908945) (lf 1908945)) (node (lf 3285391) (lf 129756869099628) (lf 3285391) (lf 3285391)))) (node (node (node (lf 3020005387) (lf 810743593928343587) (lf 3020005387) (lf 3020005387)) (node (lf 136352328261812) (lf 7896071249239915102252) (lf 136352328261812) (lf 136352328261812)) (node (lf 1117015867454570696) (lf 9150593984532266614870) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 16712016089) (lf 8560181037701221892104) (lf 16712016089) (lf 16712016089))) (node (node (lf 2080563219) (lf 1135012667535679552) (lf 2080563219) (lf 2080563219)) (node (lf 1441187619047702576) (lf 8265060175009817395246) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15101272273) (lf 85221681004558) (lf 15101272273) (lf 15101272273)) (node (lf 3244303) (lf 936849887495585812) (lf 3244303) (lf 3244303))) (node (node (lf 1026915284114751620) (lf 1144031964036055126) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 119310502125705) (lf 864791189650931766) (lf 119310502125705) (lf 119310502125705)) (node (lf 7315742795) (lf 16846094374) (lf 7315742795) (lf 7315742795)) (node (lf 3391821) (lf 114354578391078) (lf 3391821) (lf 3391821))) (node (node (lf 130853629149326) (lf 9298023791147809767454) (lf 130853629149326) (lf 130853629149326)) (node (lf 1712209) (lf 9298167925027583557696) (lf 1712209) (lf 1712209)) (node (lf 66528305913909) (lf 118761215713360) (lf 66528305913909) (lf 66528305913909)) (node (lf 3391869) (lf 1062968272603676742) (lf 3391869) (lf 3391869)))))))
set_option maxRecDepth 524288 in
private def p26428 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc641ac4431863a10c20bdc16902f5055609881548d3f1a2c34f47c185861f02199c31706650cbe18b832ea0d30c5c8345037898a40da871c05300ae3b0a0eec3d30665075e0eb829503b942fe1bc90648f5f123414790bf0f5d43862b49064a19f00e41bc8072a18f017483250c18ace41927a3c51d06893cd62a090ce8e4f3d1c79a81970e4d40a61759028a17f1ef43aa47298eae1ca2857c3a907c13dbe2b28f6ea15b138c838479d90021e7217cd03105f141ce2f784ab01c610c2192c30f06493dbe35586508d3714fc34d44638086420a22fc46308bd3db6394850b0eae1f2a3edc06321591f0e2de850b0fb61fec3e14f65899e41ca7abc57d0b791f463fd87d08e4f3dbc86087269e3b14cc21c86028e4f1c9c7b646fb8ff21bea3eec7ed0fb93bbe0e2852f077a434a393c72706ba390a766c03500e5390e28084808ea320343a8828e8e4f1c9c766805d1c853b363938f6f1eca3d5c72190bf1eda3cd402c8ecd1e8e0784024855d02c60e3c870818d049e3a7e185827c8dab034c01586d49c87431c721476d8bda1942393d0c71c863dbc39383578632158c1c083568e4f3dbc8608f65218e390c7b78f571dde3a7c78e8f6d1e6a01cc2ae805702c61c9c061824f1e8e3b340f0876d03193a7e74f8eef871e3db274fc073004e00d40198eef1d3e034c0618f471d9a1b5479a4727a18642aa36ac55d00ae058c188807503c242bc37086dd0daa1d5c3d887fb0ef21c9c37e8347031a04340534335862e0cd2870c55d00ae1db286fc34521bb02ac86dc6ff0ee5436615181faa1af0a540fd50c987164322867c317007e433a86ac26504f9434e2be8596a15b158c18c837d2159434628c851b0049433e1ec8332a19b0f5c1e684aa88bf117c255476d86221ca43ab8779068e110c23e46df8dbe1db2865c56306ee432629d857aa18f3cd40ca8f46a17314ec85c50c583c616f2861c15704f943067ab90bf8d0a3db285cc31721711a6e2f6869b0c1d42f63868718a17706d415750b980860e1c19a50b78076420a31ac5e30c6942d6004801501ed14763b487708933126c1ed446f8a3a172a236c46d093211ba3b1c3170ec509be02d807284db09b414d826ea16714e433c857aa16314e433d857aa15f013c03a80068dff1fb437f50ad88b60d62855c00d001204723f5c009023d0d4e18c83528f9b01841ab46338d12133c17286a70a9f40640a44125824a2d041608a58824b0adc15882b314c904860928015024114a62a785290bc615c43e687f90fd618ca30ac169007a05ea309c6150a22184a39ac7e30e6942a62fe85ff17e1429e0d481f4830715240c150a58b961782851c2eb04cd037606e811e8caf1a3434586ce8cab195428b8656a143096c408874f8fea1d3a84fc61f177942760b581af0049426e2ae834586220d1284cc31100ae0d1a3f3c7df0fcd425e02180f68e7f1fb439f4db58ede1e226d8cdb10cba36d284ac37106ca32ba849c1ad03f510ee21d88030f3f1fd43cf5091862e0e2401c83348be3149c34785f109551ffe16a82fa8d2b130434a86e58ffe1b94847c7b509dd1a562608694a11b0b5417e508b856a0bf23f9c8030cbe1b9e37387f286470c3c191476f8ff21dba844c49709520f72843c47108f917be34785eea10b0c3c295836b064517be2f784aaa107037407b4487890e13ba840c2dd020a052283fc2e1014a052a83ec6890c3e1a8a83dc2c10b2a1a6283cc4f1090f0bfc1e3c7bb0f7a1d821e1c3c3090e0f1a07dc44f0f4a1c6a07cc0f9001a03ea83bc169006e151c11f8180a0eb010c19846d7800e1b5c36a435b80c60d6a839c4f10d521c1640587b288cb1fd4382435b863211942b4835aa0e30bcc356506f8a760cba836c221055d41ae10c82688d5b1a3435647e9862e05a402280248fb31fe43ec46df8dbe1fa268bcd191a2e12aa834c549008a0cca833c7b10ed91c8e2b1906481bf037c15746e38dc61c8a03dc13500f50d5618c8354a0cb0c641ab5063898212d455a4717a0c61c5a38ec5af04011ba6374871c8d2b1a1c34a5063901a1eca3c2c1ad04011bbe26684b507f21bbc3c2506186320d6a829c5a720a5417e261841107b941760d685a503b1416e3b586f58fda1bd282cc80d0f091f4e3f687d2a0af17b4307505589860f723b4c7fb0ed11e8e40687a2a0a7104c1ef47878e1a1ed2374c6e90f0d1cce40087328ddf1bbc3d984f0a0a340843da47a78f7a1e9a3d2c6e70f49413e163903aa09b1d243fa870ea09717f415e8696a09306b40fe50478606201a822c07d0b1640ea821c5650ca5410640587fca06b0aec81a503f84e20a8c102503d82d605b4157503b835a076281cc3a9095540de34582cd0b561a7a3e0c6870f8140d634384c10bfa1a5a819d02305f940c63ad870d90021c32817d02305f540b616481d28e8f20043a3502b86360c7425550298432409e0d682c9055d4096260813ea04740843ad47c189821a5a3b1c54506691c963fc87248ddb1bb43b146d38da61f0428547398fc61ce239bc80d0e6d408640087fea03f1d6480ec80d0e2d406e0a59019902a1c7e3de871e90172034405501780fa076280ac2c903a9404e17f8713901620343ac46eb899a134451043038dd61c4a180c30305020c02808c4b5056a04fa27ac3a707b513ce27a848309e5403e2c482a90955) (q (ReplayFast.packedGroup 6 0x26e01687ee80ab015439380d5121e026c7658ec502021f1c2af80c71d1e029c7638ecf0d0a11fc86485cd09f23b4c0eb83e5038a2a22080c09b01aa243c76580550e4e031c7478505014f0ebc1dc87c51d91026e06a856d00aa029c033872706920c441f5805301363c5c0638e9700ea06943968707021602a437e86ff0ee60d141a1850902021b5c015812e821701d402983eb062203fc083891906861dc43b986d70f1a00b4798900f0f89026e1a4872707d6029c02a80d521ca1dc43bc872907ce031c842847d181e15740b180530622112c085810d031a078404d8e991ea61b5c337802d0a763d0a23ec727014e01541a483eb07ce031c84290e50ef21ca42ae8053020a06340f08f40864b14cc19243e7a1ca1dcc37f805307d63c640f080ab00ea0d660638e948693035448787f51ecd04de09b8a05020a2e3209bc109020e278a06ac0d500aa029c3938911018e04dc1f5907c826f3bb4027907d1dae04dc79c8e971e5a154403a83450ee61bfc3c680a9015610240838207075e41ec1dd8a8b00723cec2d08332826f0c4402781631d3a439484287710eea1de408280ff020e1e64394818d03c2026c7a58e990dae0d1c0138f430ec63d4409b865b08fa3d2209bcc190cd618d47a9405587ce3b0c05383e71d820d64393805514ee243c76581370aba14ec3e283af1e421a14337847f21923b64274855f08961f1c1a48db508153c861f38ec694ef3d8c53b8ed580ba00e40394ea3852209c236cc6d901551c0638080aa8f8b00e43c7c53b06650f9e1f387f506b10f9e4888359014e1c9c1f3804f0f8a3a747aa80c70f1e3b5483e807503c2065c1f580ab0dfe1dcc1a4844b1ef619c423e4e9d8aa615747b447c59e660d9479c478f9d460d9474e43599d9e1c9c1ac80a71eb224443e28f1f0a76013c0638f491d4201d43378f6707d63cdc7bb855d03c2112c05590db069119be2b0866f0af51c0620587010f1d3c6e2258f769ddb3c5c79081971e311db62b086650ed93b5e7ad8f2f032e3d026adc43918151b6637f86d8868f00b42a887ef0a3a0d1a6acc02d0fde15447a347bd8f1a1daa1acc7bd00ba0d647b0836b1ee1244602e8354921f01741ac47fb89ce05523f6c3a900f51ebe6ab8d5b09550f9e79083651e35079e175903e82730a8c13840a78e4e016c137800d004e00e401980a70272047c0918145049e079c0ab83e71d1e3b2476283b921c63b0c282855d0f8e157c76390b11dae14cc19187670e4a063410587fa8a0b3b0c84d83ed92221dca1f3c3eb210a014c1f58e971e6241ec03a80a90dfa1bfc3b4877303db0c8c282834483cf09bc006805b023e029c1ac815908f23d9a09cc05b014e0d6413780390e4e1fd43de41379d960d7c76440a784de003402d9073023e1fb40a28035006600e40138727014e03567688ec3032e3b12053c3eb07ce0fb47b48d591d3a3d7c7768f3300ea0c3c3f7816300a21d9c36886fb01ae03540538139026e079c0f687ae8fdb1c9c137803900661fb4013890f1da23a3c76483b90fde3b9e3b589118f1a1022487c05b04de003408f814520e61c9c01c80330fda00d4013890f122241f402990851d2e3cc47738f3900ea1fbc07486d10ecd421602990e50ee61bfc05480ad00ea078474c507d9ed23ccc0cb8f448fdb016c3f6507b9d2e0ee4798507380b60d523f6c3550fda3da41b58f5ea0971d6417e500f875e1022400c80121353dae2a883449eab3d6c1b28f549ec73b441b28eca9dab3d141b28f4a94ef3b441b58ec8901b15441a288019b6a10323fdce8f1d8a17340eb8ed3038a29da3fcc15b08fd1fd6280867f08fd1fbe1dc90848fdb0d941af8f628fc7150419947df80561b5a3e5c2eb04d11f263e38ecb07de3daa3e3c3eb07d23b523e2cf6706ca3dc23decf6706be3d823ddc24f02410d662b183588f6312d427747ada05641ca294c65d0a511eae348900e83bb0c5c0ee47a98d0e41ea0b9c4d520f905860b08172864f0c3c193418d82c606321a3c311068d1a9634486a48d4f1a2435346a38d121a8a3b2c68720951a5e343869686870c441a1434986220d2234cc6870d311aa634486a88d37198c34d47158eca1c52384c7650e111e0e3de87ba8eaf1ef43c147078f7a1c1a398c7570e611b863ab86e08e031d5c38046f98eae1be23a2c7b10e891b763d886dc8eef1ec43bb46f78f621bda3c0c7e30f011dee3f1877a8e571f8c39547498fea1d223bec8010ef91d0640087408eff20043bf4791901a1e423a5c80d0e951d0e3ef87428e5f1f7c39747998fbe1fba36dc7ed0db51e363f6878c8de71fec37947538ff21d4a1d2c7f907491b463fc86d08a171f2c28547978f92142a3cac7c70a151e4e3e2850a891b1eb424647918f5212323bec7ab091910a63cc84288eab1e4c21447538f2210a23a2c79708511d0e3ca8428874b1df41d2428f8eaa0a3a3a0c753051d085e3a182168e631d1410b472f8e82085a0d5c73103551b6e39781aa800f1b6c00346d98db2001a368c6d1000d1b7636e80068dc31b8400350e58aba015c1f583448f9b0c643e6418382d2060a84dc057213541fe26d907ea0eb0c5c83a506f862e41ba072c13301c917ce34785f2837305ac0dc43ad86360eb20c0c169030105f60b4817c82ff05a40bf4331862e0cc219bc317066d1626348858886b3) (ReplayFast.packedGroup 6 0x347a678cd67031e3622426c0ed14b5207e24b84a9026a04cc3f483e3070a00dc14b82a903b2207c649819519a5207e09a8131038a21341de881f148d213665481951ae10e1614b82a903b244941c2481f817a44d22ead137224233c21c2c5d5070a0a5c15481d9053e07f440f9135109a44dc8998cf0a26f07040e28d62a26b44d40f281e11b1144d6254849f092e129467d81e31a2d207e09a8131017917561c282970552076414f81350262369c66b8dab1a9e071c0fe8d69109a07bc05e8cfe870b0a5c15481d90952125c40f8da719ae44d46a7838507c235a40c985d51b450e166a781c7026604d442f83bb077a366c6c98317004a14546b48333070a06446505135852e0aa40ec9124a267334c6638ccf03c2070c4265125826604d4892512399a6063c0cb8ccf0a1233b240fd123052e0aa40ec8133026a207c0e181c5199e44960bf81690a26009240fc297055207648919125092e12a41f1881f10be0314897513185ae0bf242fc133026a217c4308024a25f44bc1dd83b719bd44be67283bd1bad207e1548133053e04d409881fb109a207c0128863103a44bc42f481f82622194430881f225f029468283bd198d449609981350fd24494896d127071644a6894912b831e066c64e51299a96065464d5127a24e06740cb8d4aa24f357c0c78d80a24b04d40998317004a145425484970666175c1f05123826604d46c29123004a05a48925123852e0aa40ec8d85224644960c78d62a247144c0bf485b883a216a426c133026a21344258024a243070c6674147820e051a88fc087028144762cc859f0a4d446e18e831908d1446625990330d311d3e3a7875ca22f1a442c284aaa22b12d478b51138222045c0125111899e1a2425a877ca21f06cc100510d862e0c6c1ed50eb896243aa885c4cf1d861c1427751098996133c5fd4ec385be3b0a883c78709dd44163c384f0a20715d41a58390a203128424d846aa1ff052c7f7c71709dd3a167f78e8506c63fea79dc35f06da399a101c423087d072e1598209039507fe101829d03fd1ea62588f3b0f51072e0d481caa1fb168c1ed50fb88461e4287cc5af05d207f287bc4b30ec943d621680e4a1cf439c40150f385ca13743544231857205c41184f478a8605fa116c0e71e8d06f60de822c8fe71fcc3e050f18cbe3b2c353471d81321c7239dc73b03e943be2a1817c8e771c7c39d4ec3899e3b0a876c4bd0f5143ae1cf83c4a1d3185c13850e78f3e10fa872c6dd0f2d436e2d0859b0a4d3d5626a8f54a1630b64353508590123b3a83ec2bd0c021a5a3d3c7a7089d41ee047808b004941ce10c824aa0b7126c1f0503f8a820cd2817d02f0d2d09b630b80fd04d940ee26e8ec69d3b12e432f8e9d0d2d403e17d90230d313e0e25083e09ef71d5c1df4f77873e0efa7b4c5c705e607f27b1c80b0d513d860c88f829ebf1c543d04f598dda1fda7aac61f0d4d3d4e16184c10b161a627a3c5f504953cf61cf83fa9e77201c79cc78309d53cce2d38f3181260762790c6e907f53c7e172901b0d4d3c6e2dd86a89e2f03b409f4eed849a3b6615181d4828701f40a14ed3897217ec34b4ed189b23b1a767c5fb0f813b2e37388109d9318bc3534ec785be3b0e31086a69d8302dc1004e9d8dce200a3d3c7a710293a5e2b490c68eaf1d5c4034e958e1a1c0a747c04102f5356607e861704d5306629e817c981f018c1aa4b8d8a7a2a2e01b817e94ef0184860432588720c920eec5490706077228ec51d2135115e2a484568f8f01043e34a05807a033a48cc0410a8e09140c0490f807e0cc2406c549008a0cda3fac75b05f9161e2c381b888af011419a445588ae115425547ef89fe11e23efc0430ec5077601f81dc8f8f14f43ddc23d030114d629a83228f330e9c2c44779843209aa3bac53b06691dc62b1868506fa15ea246c79f09191cb62a381808e0f143483246ff806e01ca31ac2c9207514ce04983de8a1314f40bf450587d6203227cc5490301124e14e81d887cb15240bf435780ba0d5a1efc3df09260f921acc5a70bc10d0e78d8f1e860f05140ae423b805a0ee406a41ed89de1df43da40d588121e2c3c487690ede07b2068c219048d02b60da8526814f08ec183827e80ab029c76180551d8a3b3c1c781971da1029e02a835d0e4e03541f58053014e3cdc1c783891e7215441a287730f1a031c83d8408814f0354029805506ba1c9c87287790e52157405381e1031a0fac3b986ff015a041406a805300aa0d7439390e50ef21ca42ae80a703c20fac3b986ff015601d41a18358814f0354393805506ba034478c80a707163d0c06390e50ee2058c02983eb0622421474c8075005a03fc36b40a780aa0d7406a872721ca1de439487730dfe157402983eb014e0784056818d0686041477640a780aa0d7406a872700a60fac7a48389018e029a23ec30b06910346872877102c6014c1f5831100b6031c8428e99028a01d406e811f1dd203443ef4343868602b206ac05506ba1c9c23e8f33070201741bc80d51e72031c798907b1d2e10243de809a88fb015423e907d071e3d9a23fc52f00ea00b40e2808920b60c8a23ec37f07023dc40cb8f4887cf026c3b487cf0a5615c21a4c4e902b90d0e0a287bb031906962b39060821717b43318f6e8203130c1ed40d587de41842b38f3c814f3d2c7a18d591d31))) (q (q (ReplayFast.packedGroup 6 0x6540cc8da28ee3137481d901921011cfe0d08d808dc705e400486e28de705e400486f3052e0aa439f81d90dc6328239fc5d90de73274650819719711b8e28491288da341a41e8c3d103b1176e1d987908bab18ec233447d9bb638541b08dea82f317540b04005877200120b0c5db08fa0584013873f02f10e1668881e11b0105e60b086e3053e0aa40fd8385052e11f40e981790da2146c42581c1010e355c44590bf21111b460b0838508fa05e439086d106ba449c254849f092e129439186f28e4304cc09a831700720092368c1610dc60aa41c2829708fa074c0bc84a9093e125c25283dd224e1b441c086f38de635d2368d1270952127c24b84a50e461b44379c18f0f5d1b8e23e86e302c10e1623e81610dc60a7c15485db03f612a4379829708fa074c1c2817902c2009c24b87210faa0f743b883b9109a21740e08071151121766a590e319f215741f5807503c2437a426c133026a009442f884d12451f5614f82a903f61c8409981350072009439f87d4909b07041f58cf88fab44b4444472186be1dc401c87208ee335546828d7103820fac0f08a488e430d7481f46f38bb60aa423e80270952125c18b83dd070a058414f81fb0de61c8439fd1350b9a449a23ec38502f2058401384a9055204cc14f8497026a05a43f4803707ba009423e85db03f61bcc39091350b9a1cfc6c08cfb1ae20d941f5805304751cfe0f081971a211c86446888f07720fac68246f399a6331c1f581e1111d176e061817888fb0c640bc816119c6374c1dc80c3063235d4154829f03f634240f0888c870b35e40bc8161026604d41c28197031e380c3938dbf02d21fa401b87c720ee00946eb8d2d1c1e10e444981e1018634321c2c2a9053e030c0fd400586be00b4204823b0f160014379808882f30aa41c2829f026a04c423e8179019d11f60b0802708fa17342ed46f587d21022378c13102b91b466bc8d711a960ee40e08a888bb744cc65c438588fa0e1465c913302c111f623e8133026a17542ed87e90da20dbc1b88dd68da332c41b58ca88bb705840d084fe8aff15042bf447d82c2068423e45d58bba009a23ec0270bba17546548c93026232c404d83b90ed61e34652847d081d17560b08133026a1fa427fc19d19350e96066839082c305846d184ff074a05846d1803707e115fe1e8832e8a6305d40e943a5874a05846d180cd09ff32840cc8d68884b04cc07b43338a820e0c1e88332874b05846d18133026a0e94012816907e3353c0c98d6887c71404185815c874b366c0b08da319ae12a424b83170632364c1ee8d9706d60ee4486839501361dac3c683b906d6030c20483eb19fd0e162ed8026864f0e2c19a417d826604d4868417983fa02f20b0c5d9004d01de1c386850af5009e1c28077004e364c0228039008f353c65081911ad1009e03b8cd71b4e0e1414b82a903b212a424b831f0a5e0ef41f18047038e353c6cf80411a46009c0be85471b5e10e40768b48804f00dc6508041052e0a940bc802706de0d8c6d18d970ac61dc4193824a804f0104691803719420c3c01383230ece0584485806900fe44920b0c0411a4600dc65081330262049c69d8d8f2156047c139847302b9011e24b84a9063e0f8c03b8cd71b4e0ef41c2829705520764023804102c2363a193c35d2166367a0b0c1611a4608fc42641619a461f546d74047892e12a418f83e300ee335c6d383bd0a5e0e1414b82a903b205840238d8f01f20904548869f1b5e2a5c2fd8a950d06367a0b0cd4f004e00d469180ed02c21c8483380ef064d01de03b8385074a32f401b8d63031e36121d2c077032a361203bc385052e0aa40ec8531224201dc1d28497007200d425483e30baa07141f883bd152203bc69843f18072376a1d2c077224232d203bc297055207641c28531224217540e280270952125c66583a507c232c41dd80cf00ee362465483f1151229dc65683650ba632e21f8c387033a32e203bc1c5077604c44d58c91026a14bc1f8835d06461dac37a873f017a01dc54843f1951229dc1af8cac874b448414b82a903b20e142988ccb192217540e280270952125c09883ff19be0c7c187852f077a0f8c42e89ab09fe03145498c9509a212d4276807508fe1ecc044835d0de21bd4860876b195a0c9c66786d1084a1e442bf83f10749337e14b82a903b20e142989121199644ac6c44ccf80a6359a665c5d50952125c01c83e3199e36240668039006a34ac0e2912f033a01c46658dde999f125c254803907c600d401b81c5077a333c68e818f1a3d333e0778a90999700dc01a8ccb0abe42ca665c297054a093442645d5992600e401b80350baa333c0ce8ced0abe332c674838f2165332e6658ccf19be0a5c1528cf5049a43fa890d121226f0684899c1951b01449607486d0a243174c29847d588722a4223fc3bd08fd14c6154829f03fa14c221ac7d520ce0c8a03bc4bb0132077c044820f151e01dc16b82b509b6052c38c870d0efa10d409f50ff887208ac52f4d899b12011401c8c9a9b1332a401b8d54903f134487f45318a62207c8944d67818a3252678c131083e0572298c81f0a621b8e667818f19a514c624b84a9070a00e41f182970552076440f8cf10baa00e42988d55077a291c0f18d4a8a6300e40c78531077a35c2298c18f0a6200d42be80270b2e1f5c371816101da) (ReplayFast.packedGroup 6 0x9aa6a5c0fd04e1352626e90809a8f12f41dd86989a8b0b4c17e4d41856e1a5a3ccc64d0d5907a60f486a48b3316643cc41db8592076c12345c98b9241c269fc5a703ad34f626c8f1a9a77332c40b4d398f5e35640a44d0d82da343238ed0f30e3a1b8a69bc3bd1f9d34ce34c90470a6934c6810870d098214d434c8d2d80fa162c31a4d2b891e416a692c69103620aba146c2c902ee182c12442598b5e17820f4c28d03d2096268fc1330436409a05dc4c10586347c09f40b9817602e2691c5fb1d39347e82387c08397072c39ac7350e21347626384aa9a37183c1254d1785ae222c3794d15a03e052a674c32919d102b61518295055202b2688c2a3052a092205cc0b90049087610e85f2853f0a7c19248718492092c020817e90df21bc43885268c7718ec8564d0d8436009239dd07f05c21cea325c4650259191632586449a1333a4004803920c20e620dcc3a7075206e2682c03f073502b681e80ad055d340e01e850899f30b5467c4cffa0620c0267dc3e5049933e61698ada99ef08741574cf5855e40f40d8852699c70b246714cf182ee075a676c88b210133ae00d812299d30e6c1c8805d20c133960ba81d699c7075466fc233055d1f963f2860299b7139c17a86ac99af180c3f387948c8b19142934cd383621e62667c2d32065332e37682fc998f0b5c0a54cbd85da0aba086c10d1973135c0a44269997209a20edc2a303b532e631c863f0a4d32c61648177035a07522e0c5c10b8a149a11dc35f047532b63448f6499530adc88c434786ca0d1a444c3ff111120060268800994b100c875414789ae051a03bc53b00ed328626e8f1e99270aec78b40a78cee029a3a2c3150e891d5618a87548ea70c543a94743862a1d0a214c3150851085e0b382168e63059c398472f82ce1cba0d5c16503551b6e0b286da8ff70afc64947af89ba1fea336c2df0f5d14d6161866c806300c429a4c9d897241f2192c02f0649326e1fa855703ca3d5a1f2c04507c91f161c587c4830701140c14c9585ca407440584dd0ff6052430b80fd08d5324e25f911e992312fc17e9031223d26ae25a885f857613bc3c391148ff70b94353422d858613043869021027e08b43e047f9897203bc161813e8f5f1354764473f899e13ba39ec4cb0f611c966758ce9095503ee07d81488e0b0a440ea46f389ae041c0a446f189de1b7e38286a68dab0bac0fd468585923b64124466f856e3b4a336c4c10281010e021903e8a0b11143be43d585ea1fea12fc3cb07aa12aa12ec25f050e097227fc5610cda15ea24fc00920c911f602f80bc884b37ac6ed835f1bfd0f8e1fa8de6841f03040fd402787c6176439f85d9004e1bcc6508cb909fe04de01e8136808f44a402341d1841e074465c43858c9a09c214fc6df1e39083e1078d810322357a107c199033e352a0e8cc9d0326326a09bc54303a205fa013c02700b60582013c027006a1092013c1370a6e009c1c2829f019a0e3c039805900ba031c848820f1a4a36fc6818d6d1b76336c6db835f0daa34f214fc0271b8504de09b80271b8d04de0138d8f032e35b2013c2a9053e009c0b0800900b2017402d81fb1a7234ec67b8d41032e063c0f08d451a6e17343e390771a8e04dc68d8d4907ea34fc1f8c439160d009e0138385801200cc0bc42a581ee0932013c027019a03f424f829f054a12940b0805900ba0e1429b83f108fa0e3c342866f04e211c43fc827c88fb03f424f84a508d235f40c7805487e3173429b805d00b20fc4037866e82c30334063816087e3127c07e84a508e20a7c15481fb1b3633fc6cb8d691b5636cc42f81ef08962c221c2d12707e2368a013c0cd0a8606040bf81d1004e05e4037903e826f0e2c81f402783a205e411e90770a8605a409b806f004d04de0bc806f041e05e402e8059026d083e254849707ba05e402c805d1b3633fc66b8d931b2e0fac3d74137853e0aa40fd81790092141409b84e9070904de07e849f094a04c4378827304ee1204234847d026d009e252817900ba01640248019037603f424f82a50b9a19bc23885f3004e166c17b815b0a4e11e42a58d7d135644d4107873d0e4a063412a8e1e935712a424b83dd02f2016402e8d9b19fe335c6c98d9710be1eba400c36306890f8e6e58e1902620f8a3d7c3b906be01bc604470180fa019c0674027804e12a424b880107c20aa414b829f02f207640048049019e1bc4037805d09d207ec3808cd719fe366c6d38d970f5e0eec1f587c518120d7c6c947018952125c1f087011c0e33946868d79038a0784523818f225e0f943934701a24626ac68a8d851be601d40f083eb0e02021c52449ab8776071453c820b148d1b8e26e814a804f20041548297004e0764371402780b2009a371c6f302f200243718d690322353c284873e8dc71bcc37191368f7b1ef41914801900205e402c89ab0de52d2626082c30d3126ae2ec873e921741fc445d01f05f9200667888009113213442fc3ef07d637da42ec4c10d312136254849f092e12946868d1707d23422400c0cf02f2017402482a90b9e0a7c10086f109d2176436487af04fe449c282823d070b0e146ba81971bdd1416688819719f50e162828e0307d60e12282c1970a0a35e21c2c3851a661f560778b068a0b0d9428247af9b4633fc6cd8d691b2e0fac1b288008e7f1ebc39f8d688f5f)) (q (ReplayFast.packedGroup 6 0x460638687f8a2ff411c876516785ae1bca80bc70d0a6a01f416481d9054608b27ebc22d0a6a0a8c80b4fb985ae422a38bc71709e106de0db85889ccf39941b08e669f6b3ed41b18fb89fa33f441b18fd69fbb3f747d2515da2ca398673b91671d0d396e8ae8e87032e394272cce611cb20d8472d517d85961a7a79ccf3910291b7e36f84f0a2f7133c39f82d91ec73d8c3d9517981c203da727c18f0336393a8b4c16922d145de6cd82371b4a45d66519173833235aa8b8c2d91959329e6538d90a2df0b0c542516d86de3fb226bc13109ad329e65381a11b91450611687b49b27364c8a0516b856a05028b2d1651fea0d8c7fe516982d607528b3c3611cf945961b4836f1fd1458e25984af12d1458622b83de9fbb39ac0d08fdca2bf14e429e8248a2bb06540d08f989f1b3ca47f082551f1908d61648234a2b712c4257892699230afc64846f1899e1bc28accf491f02064472f4d939b2645640cb8e4aa2b3364c73651578cee09328aad1551ca2063c72251558336065479b515385c234528a8c03b012d453e3fd89a8a29b0244012514b8a862a2a3abc2a3052a1d5a7edc2c9049533d61648cf49a6f34dc7ed514997b21fec54151479ff2400c1b48e829ddb0b2477645418a820cba7f7c29b052209327adc03504991c5e38b81489a2b13447f7814899bf0b5c68a4237846e337a0cfcf5b228e064c0cf8e4aa28f39040cc8f2e9eb73d6c7c781911cd945162a2860ea2870a8c14a824ca2833df472b81991f4d44fe25984b117b53e6e0f281e11f3544f60f78fc29aeb05a40b68d74a27706147c5502f856e40ba6bac5250a2a35d2753c66f056e40ca68dcea7038e3d2265ec4f10e2e052a2f6c24b0bda32f468d51399e4e397c0938ef6a26f1e0c2794ceb8ada1782009c01319d51c76405901d035a0bac38e51358ff644be8188df2a23f0b6416b8a3a8e9303cc3a49044a1df0b84379461587ca43bc30a83de90bb0b0c38690210a6a217403e911e845f17fc1175121a25e44845b8512f8bfa44ba899c16d0042005c08f82709d973b2c330508985d64222897c5fb16bd04a60948148a25b0adc34c512b885612aa2f8c5690be144a60d482b90e81449e033812c88df145c2374dd385ca374c7aa4cff99fe324a3a7cd450e9e0972892c2cd055d448e0c081d6865b0cb41ef422f857608bc82251218bfe31d288fc58b03ad421617482c721093c761728f1c9d4b0b64752442f885e17ca88cd01d10161c7287fc2b121a107a610981e8a1d741148238c9ca1c7369c649422f81e608ba850c1092141437e3868c9283d31a2431081e8a1a30b6417e50bf8eb2202c7aa50bb85a60b645de50b3820e04aa6f5c5ed0ca51e6617787989b7f158c293422785da36fa0e4c227039107e66f5870e80f307e403c47498e161c3c3a887490379419e833905aa1430b7c31790a10cd942ae2a190aaa15b14f40c050ab806e0602844d01d101634e4151871ca10b06b481d880f0e321c7283ec53d03ad41c62c583dea0cf1c544049034a0b713046495045857612ec079813ea0770b0c260870d204240ea38ec2e50e39043616e810ca07714d48228698a04b1c3409f501f808a13e2117d04d045d406e4038303192500f601e872c807700f401d82469b033f3c6c08bbc9f9f3f3c645862519013f3e310862f18fd062e0c587589ecb1c2c6d7c80b1b5e1a9a7b0d0831c1d3d7e125804104913d5e26e82e502911b8e17286e29e3f00e41ef47579c1e00dc12343c387861d5c8764f1d85fa407c6a44f1b99b609941ea4f1786960e6276cc5af1d9302640ff4ea59a761aa274ec16b03f93a56851805f03fd387e7d48f41038e3a9270cd0f305ca137480d4e0f848e32f40bf42698432182c1344d8f8d2242ea129c80b1b1e1a2416e901d10161b8c12980990ea2069c1004cf7822a043c012425385be13743d782530291161e3478cf680f301e42c34e078bee1b4a701c42d095537de0e38f409be70acc17f4def8e3637ae232812a84d70bb41354de7925624b401241b983720f8269cc4dd05ca40744058d38997b091c2a3824a89af086465e40fb89ae03ea438c2490a8621c2094c1290e35377e26285a30d3d374e40a871f0de5062e40587ae8313062c0c490e49b770b8c6dd41e985b6202c3a581e90ea1372e27281549b8f408c3e0444189761102018c3b7006111060778440825311940944dc381de35a26dfc4e5023205526ddcd3d153d36de16d82e3177936ce18188148e6b1cd40e445998b7e16626d7c4d917c536ae273902a9ae3157c6b84da7a0620bf26d1ce95025d338e25d8ce2853f178c14f4d9b9b363d2c7b08e609b37366c0cc819f1e59367e25d82b519c703bc09f465f80b207ea11ac2a3046a075224bc6210cbd08ce34582c919c6075424b823f0d3d073e1648233039d366e71f81931c91365e07782029b2706840ca8f8e9b1f16bc879464b8c961c6a6c4c2c32049361621586370c0a087207dc42301f5153e17284dd0a9e43ca6c0cbb90c3e2ec26bec3611cf5355e1728d569a630b0c6984d798432099a699c2c3098234ca0e7c1cf055d35d630782489ae315843564d6d8e1a14d26b4c2c3204a1c548424d67886212aa6b1cf5f0405357e1718f549ab3016c0914d57835a07ec82480990b5e1b8c80c90f29aab0bc48134cb18b4232c2135c6410232) (ReplayFast.packedGroup 6 0x103e2a88777000a032427f80590aa6196c3f0809b032e1dac3c6840f09d2195c1858d6e8fc3196c03e82ab05320764347868d1c4614bc27e81c50ece2a646c1876f2132110c30f8f6f1c4d154e03e82ab0532076419c83e71c46071454a8a890aa60e422a8c5cf00090f9e2a883e68477014c1f5823a8fbb344c680819719f9001600287dd1c5236b42ec802d1c491f7600287dd198236b40ca8d8a8fbb1ddc1db858b000a032427f85e100b21a44155868f053205a429e8b8d0e0e0fac68c80bf03b100b60cb8d8a800b032427f87770fba1f843bb83e9026e032427f86910d16150c2d681bb000a00b41dc802f99b2065c66a402d8eee0fa409b80c909fe1a4434585430b5a06ec002852b00b200b4191876914ed00160028cee805b150c09b802f005a333432c8cdc94ef0fa402c878b08111f8606484ff0eee17843eec3e90d221a3c0b4853d0fba149c49283b70bb236a415582a11b0e07f40f1888e8fbb0fa429e80590d220aac34782a102d215d438383b70bb2361c6d481fd03c62bd23bbc7bb1bc21ddc2ec8de28eef03246ec8c971bca0fa464b8de50aae03243ee87bb1bc214f46ec84ff00b21a4434781690e0e29dc1dd87e119c21ddc1a2804d1811325e3ee858b0f76378429e869105561a3c14c81690abe149c008817f03b235cc6ca8195181302fc6554a778f76378429e80c909fe0164348868f02d21c1c6ca8a770a96157c6f28d730afa431253bc6910d1e1a2c293894f0b1a174c6f285570b7a078c6b947079812249438347dd8f7637840648dd900b2341c1f58a770ee61f746ca4a77a13635ca3eec7dd1936174c6f247bb9ae6065c6ca472980a60fac7b547259c3604dc39247078aea149a27ec02d23891236211848d040507762a381dc81931c1c27e80c88e0f177c338cdc909fb19c427e86d18d0629da338c5df1c2e35fc0cb8da0819336e42ef852b00b217742eb8dcd1b22329c6e784350192337232cc0410f75154e3418dc884ab381c3b341dd8d1e1a2c307418d85560a6412a405986ba01640ee855320d206342ef865906ce0d8c6ec465999660d7c655418d80b20d742a99069031a07746578dd506da177c6f4455383ba0d7422b85df09ff129c24a83dd026e0f6a0eec4ff00b206348dc8cbb1be20d9c8e181dd1c0913fe0c680590aa60d74155829909fe47041f2906901261b422a9d09519660da46f444ff831a016484a84ff06d20d8465581dd196513fe0c68059212a32bc6f4836f03ba375212ac0c903b101662a98059031a033402d801906ba1a44155868f05420a9c0b481fb0ce20ccc8df86591bd2342c6bb8d431b3237c40f0853d09fe149c1388dfd0abe09548de8df88cb3154c0c680cd0ce246fc199805b00320d74348868f093a128c0b486590a7a149c28684ff0ae6421a338c35d07ca41a415582991e6507760ee83e48cb337841af8e048aa70d7437f43339bba37b41af8e00831b0d7419991cf03190cce0f782059b7e47320f7c1a122e506360c6835d2395063618c86910556129c34782ad093a0a8424a868d054e05a418791d10a560dbc19985f10a4e152c2b385530092018c030805d06a232641388205192e327c6628cc104aa07bc0b18ad915aa2b840c685b10c4e3db22a9d1d106de0d7437f850b993e065c6514333a3a20dbc1ae85470a861434295830f05420a9c3e687070092018c02e8c99193e32dc65f8cc3192e154c1998cc10afa07bc2858cc50ce2099c32c450b82c6178c12a850b0e5206328e8cdbf239a32ec1ae91cf80ba1bfa6dfc1690a7a36fa8e6cd83032a369232cc68f0d1a15a432c51c9883a236a338c68f0d1a19c48e451cb88ae32aa8e4c56908b219420eec04505560a640ee4a778616195a199c69105560a84346856714ee07ec2e541dd83ba0ccc0ec51c78a0638026dfc6910d1e0c646df51c5877a0c8a32cc4590cb1470e70b8369196d470665b8ded06c6377222dc45b181d46fe8df836506d637528dfcde906c237628dec3ef15a946ee348868f02d20c5c2a48526a37337c46f0836319751ef61db852f0f7a103a750c1c31d4100061af83b70a5e0d140008322a36f1cfc1e38d44a36b03bc0fc8ce2a3370b64259919aa36703bc6c491b18f0e1cf201ec23f007946be02d8ecca35b0e9c1f0432780720c9a84cc55d213110d61de802d086a3bba8d5c2f9202134ee69d90b0a353133c79c90b0a34f39bc7ae81911f21469606383de8dbf133c36f51a3a20a04f28d0c10505ba3452275c4c109d641443e050718f6a1c348108535169201f483850bd9b1242f40a450a1842642828cfc2d9233b4664278519b856e1cfc8cccccb0f7d45f6304917ca32f0bf48cad1370ec1464e2b18352a3230ac417e516f814a3c8288ac4cb09dd439e64e860121cd0536172814c9f6b0b8c3784faf9f6a0dbc1b48fae9a7b0ad48b7442f85c634f2154c2bb2229088e111842e852f0aa4013858b052e076206ac35f01a9463e16f8ad09f130ad47c45155a2aa45628c6cdc3145d3d8e2678f6309dd44f616c82d505a62b827cdd165228e3b7673b836b1d0d1f7e12487df048d3b6e7cd8edb1dca078c76e4f9b9f3644f47c0518b85821a5a8c4c01b01ed461e15f8140a30b0b44157516f857e45ba534c7fb14d13e266d381409cbb39740c88f7e9ccb3e240ca8e64a307133c26884cb1469)))) (q (q (ReplayFast.packedGroup 6 0x56441b450789a6251a27fc40906460fc416184c11b8625dc27ec42319c603bc21cc70f0f3e10f21f8c47309f90c8e20484c108720ebc20183ed0f6a0fc423a83231b8624fa21cc409098210e43da850b07e211d427f443987fe0c5c386853500fa408421c8b4887070e0c1ff850709462574260850b0f6a40845a483170e1a14d403e851d8b160f7c493450b89de133449f44a387fe128c493450787060c4420483ff0586130418c8317064a1ed424e84ff08ea0fc44968ce30e2a20245a4858b07be15e4063839489ff12742608dc3130a13bc266894887e30fc4277449d88120ffc23b84a31b8624c2204c3ff06320c5c1c8857909fe102424e875b05861aec36685071b8625c486888e88a0f266c86888fa89ff0ffc18b8319072215e420484fd930a370c4ae44a389860ab224ec3ff062e1c3481083ed0a6a2d2403e858b07be249c49683251bba376c23fc4f709f640aa204c3ff062e10241e887b50e1a40841f68535169201f421cc58b07be103e3fc892688130ffc18b8319072215b41c9831d09920fc488d846701fa185c2bc8067058604b48da87090fee19844b243f1899a132c4a143ed85860f9e38690211a8e14d21e8c4c109dd0c8e498840312910c46191891b06220c8c48d84c107a21ed448983d3899a13ba1e8c3ff05860c5c38690210a6a2d2403e8d470b160f7c486438387720edc699437ba08e2d22192c70d2042362421c87c08647245c161815b02b2236c41382d71b4e1fe2188c2c309e61ed43868ce3122d0ab618d8317221a0f742c5807d1a650a867328f9e800b0fa4002425580663412102cfc708963c9a0f7ceb70e4e07047de41dd9d0e39140ce8e5e83433ebc72c400586be1474018400183420014700800107ca20341e982ab05320f420d0c00103420e0c22b41a180b200146e0404d858640cc5a4402d809a3642002c001101a15240169091000a0f942d38e1a809b065c6b7402d809a068401682051b3206546bb402d800215b401681a1809a32bc6df802e80b31404368404d800246ec02c81a1009a36946b5855f1b5a0fa484d87730f1a10246d083af03dd013602c8001237606840ee800507ca01342af8e230b4e2032026c04d000246ec2a58059032a360c6c583e9068a1dcc3c686f5075e35fc0f7c38720d1077615582a11946327c65d855f03fa33041f481e30aea2bd2016c02d203d06862b68001203e00b428540c981920f920c6c3eb07d2346206ac5670bc103260499068813736cc217402d80ce0aac15682a1194e06848bb40058002162c1f282ab0532076400083e501262032001c1ef2399000600180011b7e00148b98da4800700046df800503420322000c001000637c400281a11b31000e00280011baa00a400180590bb237d429783b706461dac3e9802d0376434c2e98df8805b00046ea80030bb237d41db80050052016429783230ece14f418786910d1e05a460c85090022149c12a8dfb047e36f2002c00307fe13fc00080590d220aac347829902d2001429e8dbf1baa32bc5c685d91bea07641db85d31bf21c1c05f803c800b0014016403d87de342a016c0011be236640cb8d76800b0354002850b013600f470d83190d221a3c0b485430a4e159c0168dac81371eec2a6800300b214ac01e818d0ae21f3c3b4809b094e127424a84a30e49063632d81dd06321a4425382ad093a12540b48e1b1c3a150c32e85f11c4100f602e80370079001606a831900060ffc27f80590d220aac34782a102d2388c6f08cbb026e150c67785271b4a0ee46c185671c4a07f40f1800515e5035602c802f01aa37840618d13018e369423f8cee81ab017401b80d5007a377206ac003076e00dc2c5831907fe13fc02c86910d1e05a42f085670a4e151c06a8d7f1b1a01741bf8ecd1ab6348206ac05d032e368401ec37f00e500be2858cba800b0dfc70b40038002000c017858b000a03540c68df1007a32ea0c6cdbf195e06345c640d5800a000c00080d50bbe37c212ac54b0abe15846fc8dfd1aee15f42f181630da503560028204819306546c14005800600148ba80011b3200f601b805d06f601ca002c005000500be000802f0bba37d2017cdbf0ce200146b58199019a328a002c1970342033464f40039af600046f48dbf1c0a065c6ce4001800203240018e051b3a065c6bd40038bb214f40008777019213fc02c869105561a3c15081691c12174c70685570afa000c29385611c2635ec0028ce71b3a07f40f181951966370405f90770f8e343c7088d2f07ea0fc2002c1630a5e0c4434683bd09fa1d9c3b786d32132178c30d86271c02384433c8c48800700442848001019238242e98e0d0afa155c3bb852f0622016415582990d1607646e087c70d0200f46978e1108720c944b4881904aa2592000c0050ba61ddc00083b70772000c711813719dd000e00285cf0eee00041db8da9032e361a000c05907ce000409b8cef07da00bc664400187ce1ddc02c840f1c46369467780011a26360c0ca80bf19750006297805307d6102406a878b0f12000c3e887690ede1bec00080ab0a0e081c2cb440f87ce016401783ed0fb900be017840f1ad6068405f8c9e881f06640cb80bf19450fb61f583ed0e510f9e00287770aa2103c02c868f1b52369429784fd07ce1d9c32d8d6b0ede066484c8ca31b22110c83b8f6f1b61) (q (ReplayFast.packedGroup 6 0x152c09f452b86360c5c1ff852b0b9e0f6c1ef853310a1216604c8e1890a301f4256847709d216bc40c81a110a212d47b182d902ae2402428c679103243cc06b880f10f21c348c3484390b21fec46f483b8002075241bd1050ff5209e15f81c50281206606b89a08fcb0ad46a247e1856e121a3eec2b11a891f3e25a87248f771c3415447b981ae22723c5c319062e1e2c74283610f1b0da473a478b86320c5c7f382ad1ff51dee0838d148deb0d7437a477789de1dce15b91988d9b0bcc3664553880613c223bc47705ee13a40ae81310aa612b43588753099a1dbe27787b50e1a1dae2a590108ed3035c4ca47678f0e338a3a9c0d7129d11de35e86b108ed1cee25984b112691ca626684d1105d1c9627687098f0e0aa233cc0d710850e961d288de8aa71a346d5440f8aa619e447a82b50022008c00f8019081e1bec6f384bf027e1c343ad82fd081e0b64358898e8e0f05c41068f408df71064295c4c50a551bd6240837a8da704bc232875d05f9197632e8fd11cd91b460d480a50e751b362e382008cf3035c363898a8ce3408c898461b85b2186a2b8c2c50ae11976733836906de3f3232bc5fb205d186e15890bf21a117c67a88f3f032a391a2ead031027d15c610c82730495158615b8d448abf0b9c133455381de25722a8c0ef124d152e06b80ef12d1148e1718f628a17035c4b443f181de468a1d2c40311c50c7618e815b06f61b141f88900863b1aec291850b05b20e942bc8319063a035c15a86c5129e265426c82fd0eb2202c8588f550c2e141c4be452b86360c5c87e452381ae1b144d0451d927243b443e43a586320c5c28583a5072d142e1bd83f10d8a2472283c4df08cd13f606b891c89f706740c78f98840b08147db447f89be11a223bc0d7120110961749092881f035c4c5437b86f60d7400c801100e50ec60e08eba86f70c5c18c83b122ca177c1bd43b186f6177c1d8440989c612aa1d8c319062e39821bdc319062e0dec73b8e7d06be3a0a1bdc319062e0dec1b3836d1fd10dee18c83171fda0d8c7fc433381de0c6c18b8ce3027a0afc03e905310f1035e06b81a10a020c6418b833308fe140c212433386320c5c2818332855b0dbc6be41a181ae0d7400c801100e6068406b83b106ba14642898319062e0ab47418e751cf60d841bd42ad86ba1464289831908120d7c1b58e7d055a39fa204c35d0a32144c18c83171cee39cc1b282ad1cf10ec603680d686f73a14156c67f0af5068615681a112b90dce1bd8d88868345fc3fd41a1819603341ff80d708320dcc27987b50e1a40840d085351692071426084f30f661ed480e870d20420d046498b4911562494430858b0c6a2234105907f11be055c4154373819a0ffc06b84f30f721dec0d0831700da0dcc0cb8e4c83430c6418b85df03410c963a987e4864705940b38740855b0ffc1568311830213ca156c2ad21d60ffc349851f0a32144c01180190022148c00f88b9019605e420c8de7098e251c1cf83110b16165443781d70c6a000444c902b06461c2c3fc4323a03a202c83f842f1076139c4c7431189823dec5a442ad87fe035c19083250f6a13cc20c892c81af0c4419182ad07e2035c20e895d0046004407b80ef1e1d035e188841d055a0fc44ae80ef055a0fc44ae80d7062213043438319062e35a46c489850e161c5423a880912e62d2421185070b161e4433f83b1072a469449643f18a020c8c27d91c707e2140c6ff43f189ee40aa1dfc2c5061b0864139822c855b0c8c279830d055a0c4418b87b50e1a408429a8b4900fa162c1c1c41507bd0c3606b830d0f6a0d0638690210a6a0ef45a4430d864613ca156c32309e6035c3da8325124d06068c087b481af13f40c083110586130418c831701ae11dc2bc839081af0c8c18b81810622130406b82ad091e0c3483884f0861b0c6418e84cb099a133c4a1838312a1035e18c8323062e3f9c6eb8dd90302102426086930d0e0c34263902b099213c43d987b50e1a40846c485350f822d24015852d081e02042c683b50f22035c2f283bf086e1d14214893f10321e5c1a086e0877f11147f986691fd90e0e23a85d483030c8c20482c309820fc40c085350e1a1c543da880909e213344a48ed3127d060603e84fd064610241f886930a26148c18b8181077e142c3078383127d142e191840907e213f403e8181077e0c5c16184c1099a13c43da902116923b4c28e43bf89820c5c498894907be13342c584f120a22d220c0c07d064610241f884c10d0e144c0088085010e0204295894910ea13341cf84f10f661ed43c8877f204221741df87c1030216342f282250a1514ae191840907e213cc0408087010a01f426087b30f6a40843e08b490eca17dc1da858d0a1740845a4858b0f8214b43868d8906460c5c27e840907e21304343850b0a5621947d890170c6a0c2c447820b11c514ae18c83171fce0c34266879101ae3e540b180570aba4392285c5130022060442e885089ff0c2c80b44fd883a0c42251c70d0f6a13ca24ed137100d102628183171bb2375c23f43f186460c4420e89850d26144c291831712ba183c1c1c5fb1fe10c8e18882c3098210241c1832308ee0fc427e849d094513f626082c308120c8c23b84ff12b911de23a847712e613f44ae43f187da0c8c20483f109fe25744ab850b02b623a2285c71922ce) (ReplayFast.packedGroup 6 0x141239fc4b50e7d22e615b900e8bab0ad42ea850491570b64451c2b10982438a44ecdef0291226680e907e912745bc83f488f856a369c67140fb820e03ea446c1c5011122261f2914b07bd1c160d6870520910d5603083548b0316042b38526910f12bc277471789a21c5a008c01119e921f60088d0c90f3004467b4269802209a205cc011017102b600880ac8c8b004432248678022436a2e0c0110b812196008911290c3004488e485b802241ea426c0112139149e0088526804b004401246c38d863b941f590008d870fa41f78ede80b309d4835402d80b200b436146e58966133c372484384120c5a41dc4b921cd209601c83309033202c21747eb856e333c6a047e1902e1bb46a247b98002354c6e8822b1a511bee00086fb1aa233640e38da88d871b0c3dc4005800a3662361c6c30cfe390a3dcc0591b911de60008d508eef13047c4476f833a063c6c1476b8b961da628683348df700043b486fb1ac91da60e181c119e51d4e0008197033a3532394c19d0e4d1bee0e28cd080b3016436140059ad636746d48dad000a365237ac0011ad635440c88ca28d8736846bf8001031e35722a8c0ef0279147e1518295048d13e602283e50c6a13e2289c011011a4532285c00d0fd50ee61dc850b1d6e0edc759450b877611de1de8fec8773401475d83b91fed103e217901920fd0e9630f90b0863b086469c43198eb244c218bc2d9099e12cc3f041a1896a054e39f803d878e1412011c0b705e21e1200fc4b30eed00668cc84ee80230064008875280330c7420786fb22b6004423b801f0a26238c49f843309dd004618e840f099a00441ff841d0832456c2768019007a008c219891680470c740118018807b007c8e480238d7e1bd200cc31d081e1334008841922b60ffc00c84ec80230c7420784cd0022458c27780198f6a1c343b5801f0341004618e840f08ee007c37d915b002224241d284f30f661ed4405870d085e221c28f884280231bec01e831d081e007c008815d02a6139400c84030aa1006600c831900461afc23d8ff907ea401a011cee10d7e11ea008c31d081e1bec266915b09de0044219892680230c74207803d003e006418c80230022100c07b815d1e223c340a983f51d7d00f618b803d0d861bec18e801f02ba12b4207847700321ca43d987b510161c3480884330aa2142c3fd82f1016e08040d688668e530c741e9840e88670ad43b34317807a1b0c37d8023002203dc256831d081e133423b801f062e23a448488df074a1a24077839f1e1207b434e84331e251b0e18e801f0d8606860d089008d870c7420784cd095a1dba01ec31d081e11dc00f815d096a04c4815868b007a02dc3dc88190cf30b8c2a5c5bb1ec500f600c803c8a3f007c00c81ad0a3e2094297c2f11d81147e26784ef0f66007c8d0871d1189142e4b8842f1125141615a90d086f70b9c1bd44fd84e641aa00fc6cb003d035e79c8ec2803f056c20786c708ee1da440c84cf096a13bc3d9875302b6103c00f880b1d8610bc06b88d7113a1c7443e401f803e0ffc0ad840f08ee106427e80d70a9513f60ad840f003e11dc2898419096a0ffc27687b50e1a141427e885a8a0b0afc3fd8551027d13f636186f486f709cc3bc433385ca1bca18dced70a0a06740c78f8e803f007c36380d710f1007e1bd801f02b6103c18d831709fa0f741ef84ad098a162c23b85130a1613bc3da870d20422d24199451d896a207a27ec15b081e01f40ab8729096a0afc883814086f713f41bd815b0d96120228cc2bf19c5144e267888e89fb1b1c27e401f803e1464289851f0d9615ea00fc67902b6103c008801f08ee025c25a851f0d8e1764297838f019e026428e452f8022007c04b835d00320c5c7f690051f7a401c75b84358a5e10d233cc15b081e20ec28f838f109a026425a84770d8e14760ab86790e52207c27782e50f6a2684810851c909b004400f8097019d147e00c851f0a26178436385ac90771b1c28f85130b5a0c5c18c839307222e340ad840f0032213441d840310c221941f48fb703863d9a432cfc303863dd2426c0190632004400f900d1f823ffc7b983e910ca070404b8eba8dcb1b9434c483b929e24942ca8864905f0aac41d418d86ca0dc4739403d807a063470683f51a1d00f600c83191bf200f46f443e3911221341f18e0a8f171c9c7278e5c8e7700040e9452b9e5e3d040ca8e408a0b3df40c98fa680330064207831d8a020c7200cc5af00321e2c295882f0e7645c42828cad05ca21f60ab8678905f1e2c00c85af096a1b1c8b885058a5612d43c58019099e16bc65684f105ca0b8c4468505104a221c415c0b7044d1e2e295878b003216bc0ab83a5096a45ea3c5c0190a5616bc3c582e522b63d8a3c5c82f080620aa00cc4770032242436388188033175c23b852b1272174c2e7801909621e2c27987b50e1a082c10688a310fa226403e916a9133144c008863522451e2e23b852b113224e200cc47706320c5c00c839500ce0c043ae8465025e03bc4b840198032004448f840700e61e2a44cc40312a1223e2668950911b0b6416f88c48a0b1a242d787b30f6a202c82c86a90d460b6446f88ef11c60e7c28283f690eb133c4d54851899e1a8a41bc4a30551152e39d8935134221e426788368a571bec29584770b5e206426784b5195a13c414087b50e1a))) (q (q (ReplayFast.packedGroup 6 0x201c0e9830305920aa41c245f18b16212c2f8807d0b4a34cc47e45f18b16212c0b5816903a60b3416488fd122e22a2212c5f1109605ac0b486c1058e214c21246c18ede208c360882911f91b06411816b02da1a2c16691690b16009c15782eb05e6230c482815d0ee21b0447b482982d2217440787191236211448245f1909605a415a882905ae2074898875b0ec221743c1886b0be212d426884ee90d705ac0b681690d160b34486916903a6162c03e8027114a0abc179893690531dbc0b5816d02d221ac34582cd121a45a40e988290b1601f425f8027230a3e22435c2b502d21dbc41f885d0eb60bf4422890090b321743fa48538182074a425c04710ae082c425876f0c8120764a4913083fb05ac0fe4641808e215c422890110f620740b5864110e6244c17581fd83fa07ec2d788588c8322bc43584dd02da0ad478e888b10a603f432086fa915f0ad468b48a5897e3e22450c169031f14ac0c7819b1c9521160b58f6890670be40a04821856a46aa40dc2d905aa22823dcd0e90d4d1bee17582708ba317440ff4671856a12fc09f45f18176261a1c2c10d11510a1e0b681690592091a086c0bb056a1bec484810d116e22f445784b51286201c404919b0f061bb44609115110e351445984d1114a0e14410410d8df602ec143810d130d0a1e48482b5096a17c4338822f050e438a338c4b5056a259c81a86711272201c41982d905a61e0c4b688cb222a0e144aa46fb856a1ee425a86fb12ce22f4822870d0f6a1cf44bc88bb21c51bee40d88af0df640448d9870d11661d6c3da8561110e229426888f51041206e87584b50df640442a2870d05ae0b4c3da883311961cf447a89548f7302ec4c388b7021b43ac4ac40bb8d9204343dc80bb10351ee635d8159056a240417e875b0e1a24d442281590c2e0ad417e8759203a223c28a800f004214940b6816901ee183c419824d1eae0a446a587b8908b1b2446288cf05b21aec42248cf856a0bf43ad870d0ff20ad417e875b0e1a1d6440586bb127624d426c90b0918b043440dc81b11770b5c16c82d3107e26741c288d29037223c4b3467d8eb61c346cf89668be3264445d90eb12c1043635d810c817717c437d80ba82bf093433e8246821b1b2415a815f021a233c16c88c5103626444ba84d5111e22ac282804d12721d64296880b0d5242c42be862b0c4e335a462c8cf05b22344462897891a3233c16c85250a36194415a816d02d2130446b89390baa17d42fe80e71166093414881592265233e4ce8845932e0ad4467875b22622112467d0211d9e25b2086c8cf12fe23643f28759203a0434422c1591089233e16c85050eb2202c4688f55119e3b444a048d192ea19b446849498eb24074405891a928f0adc898467189660adc3388764928712cc6a04877903a0f4443b493f85a6223a49ccdc705f924d66cf896c92371b8c76c90f29227214c40e877110f50e16176816d02320e121e8c4d107a11ee689887590eb640743868d9f1196420426d893a8edf05ac17889308ea7011c0ae412b820a04aa37dc0ef0df51bd62e98cda8cff171c0ff461185fa3d64330418b831614122afc67f1f4909de2e68f4e808f0c140ad86cb04ee011c345868d0c22157c4ce88751179157e02382770d96056c2af46118042003c07a85150a4a1a2c30888b7122603b469a455f8042003c07a81570a2a149434586110d1a0c2c3dc88bb116e230441084b305ca1dc468a88a501fa157a002c51b0a2a15ec0b48d510dea43241c081610ba617640024277808e0a6413b82990d160c2c6ba44a782d2129c6d28d51032635aa253c1690ea61dbc6b04277801e00840b6816904ee129a0b0c00f002e10740394047808e0c240b5801702da0584157404782d605b418482af02d2011a484c5f1132222f42ff89668be3246c45785fb117506462f889091f0e06447314931816e07ea496cf37032e3dc2493c1691ef23e740c78fc8924b3d747d481c11d5d247e295891d9cae06447be491b8bfa18044b049178982406c5a44913930222dc2fe8986921b16ac16691689213066c0c78e548e2710bc38987fe8f9705b43e5455f82da157a480c2d705b2211247dc2d30a8923d60b682ed02321904138453f85b214fc64e46b78d6e03bc35b86fb81da22ba35bc15b02b21bec36088af11ca056447a883f11561adc42248f592ce0b5c45146fb8d821adc25d86fb1152175446046fb85764114875870d11fa20fc3ad91308d5b1ab437d8f0d06da3c1a37dc36306ce3c22356ce351c660d7c71b434386863d9a2a2c2bb21c514fe40486ed2321129e07b8246892b0f1c18043db89a2137426d8c62841f171c356403b85d206b401d820f052d0a9e08282dd096a345201dc03b0182109201dc03b05d2409c0d682c503a605d4153887d016207ea153c2e9016a424a05cc2011d3a02e201dc2e9058a056c0ab803b054e0004124868f0d16183c33a8dc480770a9c000824701ce092401682ab094e1254345868d0a8a457c305853f105e10741ed85e1007616bc37d88fb20c623d488c82e50e1636245518ab5152e100c65648fb957a2aa46e18aba91eb26d44db8d69135d00ee8a8803b2311222e445814891df0b54104913491d31c346cf48e384121ffa29cc53920ad237e216811108d5236e32486430a4d0f1e1e384ee91af0b64462cf550e26) (ReplayFast.packedGroup 6 0x1934107465382921ad44c1443b8876256a322c157107114ae18a83130d1214aa320c4d51d491706272803102a9149e26c894487fb0ff4374814a8a430c5418984d103d913ee05980af002d0c660738570829305240ad86c90d8a23e427d88fe83cf3dec876414982b2149c0a485211279052629081490d7625ba0a4c4db05ae0c64207884b203a202c0a5814921e61ebc04c80fd0b5e185c310889103ce233218cc6c906321aec4cc43198d92056441e85c109ba130418c45c18d8a264a2d6c4bf0a890c6615b8313062a1a2418c45818f221c2c671455f8a4225ba295c4dd0f2114a615a82f91925146e28d8fb88a4f148441a452592c614861878315087312ec07784391b3d146e474875a84d7086413545158eb6464221dc4c1061e0c5476785fb0875144e376850489f7370c47343198f220c62253c30f062a17ec25c843b0cdd11b627d892c839b073411b43c798ee32348758b72870b0c4c18a877c8703327441d880709161e0c44342a5a2422dbc6398601191109a62d3904e84b30034137423984323f6a115c041215907f605b81fe82db0564505416b8be6124425083e110190016002858082d3001446d4161800a144a086c00510f103d600282688177001432240a7800a219a03bc0050b81011e0028720806300144324025800a2182010c00510b500760028526802f0014012400f808a048a002c10d02da00c4023851b02d605a400785d90d02177c2e9827f202a001400b815d09ae0b2c43d80c3018222cc03b83df003a218c4a5834112450076018800f0ba61a04023801702ba09fc08685d902d205ac80a800502da135c165887b01821dbc2ef83df003a225c18084b5099a0f1a007c00f002f1b140238017017623f447b8dc311c9005e0b6803104ea1ada007c031008e005c053810d0cee22ec35f816d04ea05a46cd8161001e0084061838501ea057445088f50456015208ec58b04b1029e0b4810d1b3600c4023827f0186031c053811d0602215a08ec031008e09fc0b4810d1b36129c06380a70a421454292851b10de019c3ae876108ca1e0c09680fd023a0b2c36783d510ed0476018804704fe05b40b584d702b9029e0b581692059005e0b4810d1b36011c0fe80c302ba05a40868d9b002e00c4253804704fe031c0b0800f00e60d740b6824f02d6135c11380a70596015445d86cf10f61a8435585cf023a071c75485291d5907f635f816d006209d40dd8169021a366c2538047002e031c0bc875305da226a086c16d008e04342d682eb108a1dbc48281fd104505b6018804704fa1afc364816d021a16b446188fd11e21dbc25991a1104505b6018804704fa1ad440d868104f2148428d816b02d2366c0b080c302da0a4411c81fb214a00c4023827d0d0222842c588850062011c13e86bf0d6a22a4026867c82db05a4018804704fa003c33b8279004205b4152411d82d2249c7a681931f0900c60b4831b0ba6047445e81690636157c018411d83fe030c29540318ca605a418d856d0a36145400b80210af623042ec85d3108a1f2c74e870505a20ba4178811d0c8214ac018820d07020e3c236872c8ca705a418d851b0a4a199c2e988c1108a3a741758652918300c445ec0470b5900c629581690636146c28a857b07020e2c1ae85d30bbe17647a08fa91f463eac7cf8fa107d200c22d6c10d0b5922ee0b48f511f0e064c7e546d18b761b42459c16922b122860b48ee91de6064c77c488581de2392086c20d021916b64428207021900762908515001e00742d680971142215c4598eaa8e5b241447b872d11d9206e45d89010ede206a45dc90505ca0b8c411876f110922de0768ef48faf0bfc42e875a8df31be43eb48b391fa165446e41cb810e072c3fd48a9856a206c17f48a190ae021c46e48978a42146c28a852511e221bc49588ef112d226e167903c90f71b3c78d827c84db202c80e84dd029209b43d7452b82d214ac450891c90e7131434f472d8c3e3b2c7aa46d9809e01d436c421f843e43d2018c3b71dce00c22a4c5490cb10f0e2ca83c2824708fc396400d801a0024091486b899e3a92429d1b10551212e3ac8504907f075c80f83de905f0bac8494487856a121a3bfcf01024e39aa3a6c5ab206e24640eb426984ea09a22a8c4bb0aa10e9626783a48e9304c46aa42ad86d60ab2360c29b21b117c627288de841f0bcc10744fd85ce13f20a6c4dd029902b614e80ac85330a6441744258b3a334a182c2bf0e9106260b1818884d30bac13441cf8002073a11bc001046d02b615580ac844308842f94287a1121d62141c2cd0b563cc212bc0931a7d0436425816b02da109408682c722d2162c0138257060a20a212bc16b02d20b1c0e9807d22d2162c2f882571a66226a12bc2c722d2162c0b5816903a601f4699816b02d20b1c0e9807d012624cc25f8853028204f4140828301ce0a1c13982570e9a1dfc360425791a6061412b810502ae20fa2f8c5f1117a0aec0b58169058e074c03e8093126612fc0a088538e221e04360c16b02d20b1c0e98093126601f48b4858b0d82056c4c346c1994a252a2f8c16b02d20b1c0e9807d22d2162c699410d909605ac0b485f122d24054166810d02d245a416688fd02d640541c290eb11c917c6212884b0d8217c2414c68b22491b062c5816b02d2169405d820b1136225c6998b4900fa)) (q (ReplayFast.packedGroup 6 0xe7c26685530f661ed4386902116921f046c48c930f2216442f280e906491c9689f86b5099a1c9427640078dde001c2dccbe5093b2f9c1decdc317bd001e377800701472f6c5ec8dc317a5001e377800715de2bb424e8ae6800f1bbc22183bd073e133489f84ed0f661ed482c870d2042452469e87fb19c6050409f8a8510aa021404080e90d0e1a640f686970b1a16442fb87430f2a001c2dc80a31175210669e87fb19c629f21dec4cd0dde44fc1de85530e4b1ecc3da880b0e1a10bc45943bd8dde44fc41188e10b36133427687b320b21e64392827b101a18043098fe51d620ef47e9482385ea023c04580c10b811e662728799044e16bc42247258dde0b2489f84ed0f6a166c3928bf104fa208a392d13f09da1edc23287b50e1a1fe40778b87025e09f4033886f22751bbe3778ae317a2133425a84ed0f66202c358842f17b91bbe35f86ee87e3021c1f846ef89621a2c272813109d2239c57284cd073e13b439287b30f6a2afc40590590e1a1fec52286b115e24444420842105da04641138099018a1bbc45d83390b5e11c42348647090216942f0857710ad239e35884b10262239c1768119044e026406280c111d22fa426782e30dbe1c94476c61704e22cda474c4b1099a13b439287b30f6a416438688bb0ff616ec5a18a87059616945f981d70aa220340bb8d3704c209c2473c4b10756133427687b30f6e202c232842f17e603bc097806704fa236a472c1190c9a09c2471c2b311c523862cd81d691bf16443cb4845813222ea420c4cf1082211206bc4cf01ad0eae5f28be922162df20dbc3ab036d237615d812491b3408446c48db90de21da46ccf531045235641b8b7484c3191c32782609177133479e41d3846e074a130c26111751026346840891a714dc83e4499891e1262468c2a301ca2132271c4e30f31233e50c91a117392336215825e919706bc03d48c5939626ec87b89c89187278487b8a3e844310ac11048c1869a0192089c113043d0886323822088db2efc8d08a3c832711b47a48f8103263efa06fc13301bd22fe7878e83024e3caa45ec4b309622c0a45dcd25003922ce5f987f9180d06060c0888691530e4401c8398914306c42cc489b85b20b4c4f948978a0a2c12448c2d905aa2c42442c2d305aa2b5243dc0ef186d0fe6266839f08060fe224ec49d1d9d19f6271867c812b025441f487980721f8a0edc1331c05029e053801d02ee076a43bce691f1606547d1486f8bbe364a020c1d903ae0104426486789a232f208dc11b0226005a432c4cd0b0118064328b3f180618045f74865a1522d042fd8b388b37166c2d0816910c7173c66d4861909a076242dc20b060109ae13a826a8b5316bc7b14271843209c22cec5a90b3a00721cbd0ad203e0e5a304c609206d010e1ee804307c1215e10c864f0021212e2668c68908f17ec21f46758cea1a0c12546638cc619ac12548458d5220ec2dd8aed1d862b423c6ce85055a1e347f3484185c6463a41ec1170062213403d43819686301487b8c0681e303c41c0483b97ca3b0c5be483998ca3b0c5d2463b8b8e18ea41ac2a916d120ce809842e8e670ad441941c98e660ac416a81a9039244a23c9c52d0f250f0619083c0905b0cac1ef46a385aa1a8a3c9c79321a5206e268881a8dbb1b743cb48238e1a3f5a40dc4cd14391f9e26c8ea48fc30b641698bb68fa714b4301c6030fce1e523e5c68f20d91f0e16c82d714691e4e3e987928db331c42178c4c8293052436c418982920622003c149000d1b860a486e08f2705243c9479782921e5a3cac1490f291b760a486dc8daf052436b47b185ae0b544e2429989b61dba05cc2f10262169c16481ad196218d42c38299012a01dc68f80b88edf0b7408280ef21791d4e17885c720911a8e1698ad88ab716d4351855b07ed1cb616a85448e432ab41a08c3a86330c646c4470582920b043d987b51016408487987af23161a642f185550a5a163c3e146e9843208b235bcb1b0eca2b1a350c1850ca7082c7be41cb8b2a072a322c39f20fe02942dd8f208c7b16ec752463785b20acc21782092025047625986e5023a3d8a2c0ced320a2221a2afc4030b7645c2293c2190a4b09cc8a04521856e1f8476344a785d6355a18ec4c10e161ff44138b48862b1c6440787af1eae0c4e30b80fd06f50c3e1738273063905262938149061e149447c430f8a42052418784b5062a0c4c25381ed0d0e0a2c142801911fd129e2908149061e13344a688e1094e24f2290c6b10a41149e35a85218a4e05242af8906870b1c2c3d987fd0a6a351c2784149861e12d418a83130a420e1434381ed099a05240ab882c8a431acc0a4852702ae211a1c2c14902ae21020a4c30f096a13442c083850a4213bc343828b0f661ed468a901d0e1a03f40a488ff020e324c840897b117e2354326837a870b160418784d10a4e12d44cf8687070a1ed43d8414985ee05140a4815c8b030c3c25a8581050a14822c0c30f096a134427787b50e1a0514293814902ba1acc671896e8a4f0c3c26784b5062a0c4c34481ec887718f431b801c861f052421d898d12b6149c0a4830f11e60ad421d898d0d120c5418984bb0b0114ae139803a861f05244ad80ef09760c3c18a852b0f3610f2295c1490876263429586448877052421d86b1131108be109822e8877052421d86528cfb) (ReplayFast.packedGroup 6 0x2722136c007120a07ac136804f051e055c16284f30f6a1c3435e8a4112260c2618588d8851f13cc3da90210d7a12c446a815712461d944f0426d809e13cc3d9880b096210bc0ab89e701ae2882027c6bd0962051413688f5096209b414784f30f6640747ab86e3009e12c41728f630de215543da90210e1a468407f888111d10a3e8d08ade84db13cc3da90210d7a12c41148309061609b414791a117810a3e258870d11b2468448b426da34223545e08765166508a625882e110ce027c27987b3203a41fc8a987b520421c344058fb51ec6155441c91a1113203fc464861911bd07ae13684f30f6a1c343d9880b000e055c35e890503d608a41628273126609cc1628742845313cc3da902102ae1af449188c302ae13cc3d9880b085e20dc4ea41eb84da13cc3da87b3203a001c35e8905096241fc495892d09e61ecc3da892b05c2219c80e907f10160b9c87981eb06160a3a069c4f30f6a1c343d982c31b1213ac3a880d30bc608a4398428f8d121e0c3d98d3904220a3c161883716b124ae80e907f05ce1af41628273125524ce48988d914811d0e3868157085e1d0c46c8a22925b20dc5ad492b843234e41168c6884db001c0ab86bd000e0c2c27987b520422414003892d04da24aa496c4f30f6a249c41b82c5159d09b6279826d0f6524ae46289cb058a1ba2136c2e504d9249e8108b2b165243b487b8a5511b22b3a032c0cf00ca0082491c83713bd24760628eda8e871fec4d6471789e61ecc82c880b099e156c34482e521e61ebc38b81ed0b6217a407f8742922f1fec53a49138ff626e2486c0ef163124262668552920b1b1c00348fda00e3ef40f28ee091eb2b848d089cc91c3208c47045538962154a44dc2d711351996166905c8a73199429c488b856a24e234fc2d71115101e16685a50d3d101616a82d315a504760d08a1881470b5416c82d71399001e003840712121ad461684cf014623f46114007880e001c08e840511ea2bcc26686b5181a10bc40a8783110e302a480cb05014a207a31ec5af1d49047648284070146001c48483ff0d6a240431e8c2b185a15e408e463d8d6a133415a890d099a060457d84cd0302133431e8c36921b0ad4581863d189524264828407014623d46148af918560b547538c2291eb241420380a3099a23d414082d516022c0c2c08afa920f0ad47524905880e028c4828af905aa223c611490581461ac447a890185aa0b6458248f5899a1fd2448c4b500311fd625a86ee880f101c00380a30fea23d208ec2b702391fd620186b511220ad448083ed0fe9240635a889111f3223c62948f5880e001c051840311ea0b545868b0f1b862c1a47ac2b50806223c17e8c5307da1d6a478c2b507da0b543fa4407800e028c35884030342224447c40a3800e028c2038bd1080a2f0a203c40708062f12476c0ed21790f9e16183e70f69028e00388ed01461ad447885790d6a0ffc2018be715ca2fa416182e30239028e00388ed11ea028a47fc18903e307cc1f781f091eb100c2dc43bd877a2f92476c3490d6223b4478cbdd15c60b8c5e885bb096a3d8a476c0070d62100c5728be9099e12c435f83ab05da04644d588ed1f692266268871709da04143d98899174523be3fd8a8691d31f042f188df8a6a2d2404280810b1a164436e48bd835e06c41d64897859209f446c485b99262742003c0070691211655d834118912106543834117b90fc689f83f1108a133c27887b50e1a0c444208bd287e32f6c6038bf1150a133c1f8484586222fca3ccc0ef1041157e1698c9087e312c41f84433896a13cc3d987b510161c348a481bb17ba087e8858b7a83771fec5348ec3150d06ae3fd8c9314b1001e0d58897000e06ec58188bd15f2133427887b50f7e4084376856115a62bec33780f1160209ac56041bb8356225c00381bb099a30ac1888c22837712d427887bf0dda216a0d5c007112e110c3cc81ab037623c425884cd0aa61ed4810870d0f664164405839f0ff640446cf8a5514a621240749171235244442ad912d0b6217a43a288de837706ec4778aa306222a6a0ddc2d5056a12c4266855f20f2082421941ab8f3212c447488f5096213342a987bf0dda1ed4810870d0f660e7c0dd8443056a40448b58d9f1926039c074808111fe1a1c8968d410ac21e442c685e50e8a06ac10b87510a0a44f45678119044e087c059884491ff141459548f785922362478ca4906822c3a459caa1068231923ccc79911d22c3c1888b06910746548464799896213342a987b320b21e643df86ed0f6a1c3444188b288672aa421984ec912f1ac400388f111ee2be426684b509e21efc376889691ef0b5425a88f7096a133427887b30f6a202c386842f10f64042478c4b10d62001c478889111ed23f6219888691ef23dc26788f9911e315247bc2b5233923d658888f3899e00f427848f189621ac400384cd0aa61ed43df870d0dda220c2828d9f163123a616a84f311cf1efc15a8cca917712d439248b38fca367c56b4883899a2186258872585aa1bbe15a8018800f1bbc003872517cd21168108b490b16217401082c902ea2182392c31117bd001e00386ef0e4a133489f844315c6220c577839f0d0e1ad4578855306221ecc3da880b20b21e4438690210ab636243e08b4901d21794296858d0e871d143cb4725800e1bbc39243258d0e))))) (q (q (q (ReplayFast.packedGroup 6 0x18b4314852d0b1e180a35cca950ee229aa1d5c2e5096a133c1d586b90ee23d8c40f84ef17361c1646383ef0e091c5e50a910b13c9171e0d684b5099e0ba488c884e8a971b1c25a84cf0b8e152c27745c7899e102425a84cf09de248c3d943118e16407440586e321e60fbc18840d78d96035a230cc9313a50eae6498b4e81af055c06b4311985628344908a8f09661c141e840d781a6001c35e84eb099e1b1c22184b509e21ecc3da901d101640841d5846101ae420437190f31736231c5cc83f306221f042fc871681af285406b89e488c3133c36384b509e21ed438687b308c2152e3da87b304e642241df8a1688c312d4649892313a510264d589d28757034c0038c2b0a96283461490f7211209cc5a340d38756034c00384e9041f139410785c70d620bc409880b70a5e0f5488781b508c20eb4263840891e710843c844a3899a133c5f443ab81a6001c05b82270cca0eac251840311e624d455248f385b232444478a9a89470eac00380d3016e089c33288f3126e157c2518916926f29d449f8aa891e712c48b883f18b5e07f21d5c00701a60eac33283f108061afc069815714f60d045f343f1800e034c0ab83ab0cca1afc1f84665816e0bc484944f3896223b45f484338f6a24221d5c0d3000e0bc405b8dcb022e044411384b1126e19941d58433080613cc47989358abe2e9a479c2d9192113ce15a8934886712c421982b311e613ca495c2d31f1123ce15984b1099e467a219c8f314ea0ad449543ab800e034c17880b71b96044408b89370cca055c11384b1075610ca332c0210cc924de49980d2926b2a9426782d9003124ce0ab892d89d21b3a279d19709e60b4c3da870d122d21164228c8e92570b4c8cb43ab88060eaa491c30b21111b5616c8a3e816b02c405a8016827304e436a40d381a60d2244dc6bf0f6a1efc49186ed1136422a491c70d13fe34c442d490589a21ecc3da87bf203a1bb48408fb9035a2e245c39119052240ea480c71d0e1523b63868c07192640ec1648b4291ab1fec5438d9f15511e1e4f4910b1455034e36580d28e631ecc3da901d0e1a420448b44ed89a212c4398878709d9230e64987fb14c51ea64d589de8eab13444d540d3800e1af406987550f521b1c52047a9899e08cc2f287b50e1a1fec375c6c7136d11b664987fb134908ce26782e9096206b42f287b30f6a202c3868c930dd61ea401d823313e23b0c23642338b4a08ca3d4c9cf1d862772375c6eb0a56277a3aac0070d7a034c26887550f5217943da870d11671fec3638abc8f53001c06986bd0eaa1344459901d0f52420425884ef0f6a1c343fd86c714e522ce26884b1109f1ecc27747a9800e1af43aa84d1211209cc25884ef09621ed43868c930ff61b1c532475589a20ba425881ad0bca1ecc88c87318f6a1c3464987b3203a420439886c717811cc6375852b16ed1bae41780c10cc9179625884ee870b0b0c258838485bb324c3fd8a6681b7041416e88ec81a71b2c35e80070886034c06d85e48a4b12c41a09067010226e44d284cf221613bc29289a68103419c1a083d101021ecc3da8a67109e4074405870d20423d5c87987af020603fc36dc55511d117960ef83410586370c83385e5058a02044dc88c3135a133c10c82732282154a040d0671b860b0c1a08687096213441e891a10f661ed438690210a6a04fc3e08b4901020ed407380e90bea17dc2c681ed0eaa10a42b886db0e6229d4172875081b70b1c48080da81a71a4c00382e908861bac42280d3116517962588a6714ba213c4d286e5073e100c2c8871681b7235427940d388060c442678687073e100c2a987a90f661ed44da901d1016408488882c304a60b9488c8f570f5e1f042f280db0852069c06946eb8dd60b1c480855318ce42145104901a0761ed2467c1db002d230e25889ad136a269c20180d6913313345524787880631a235ccc9314b51ace44387870a3113ae25a8c491432134446784ef0f6a0a3c81090f7077e2d42147c6c70d7a312a027cc931581001e003804f051e13ac3638b0289d7001c25a8157000e013c14784eb0d661af450c82e112011ace61686b3185513ae0ab84eb081e1b1c50b44eb8d8e30aa147c04f000e13ac57c84cd051e1af4582428f8d9612cc3498b0109de442c3d987b515a640744059021051e3d5c3d790f701fa185c1bd8ac089d7001c0ab84eb000e013c44c84eb0966001c02782e10d721af448048998d7a286235cc6bd185913ae003815709d5152e614910b172113ae003804f0d960b8c25984eb0a962832275c2e30966103c614877107a23ed468a8b910f6a185c07e902106f643dc5a3404f89d6013c48280071132100c5888b0f0d72055c46a8b0c913313ac02789050806226458744eb800e241402784eb0d96001a275c4030962230c27586bd18d113ae0ab84cf144626ac27591531f6a0c4c5ac48c382ae230c46ac40311aa370c50d48d5896213441f348c389620fb43da86eb09dd226626784b107cf0f9c2774867964e43b45284839948243b44dc4743899a133c51245a1965643b452a44eba3422e92147d02102ae2314162815704e6086411689ca84db12c427887b520422cac59487a911ea1d9452a8acf058e09cc493404f800e1b2c02741eb8b4233c2027c1eb000e1af4482804f04da0a3c0ab89cc851f12c40ab89bd01ae) (q (ReplayFast.packedGroup 6 0x408438688a716822cdc47483ed073e0cfc1fb423391d62fe45f08385073e100c2a9880b20b2156c1fb83fb0f6a2144029870d204223a40748d8883bf077c119873d0f661ed480e870d229e0ccc4774233a21208a653f87fb0e1a1ed411441df89621afc0ef873d0f661ed41d583b30e3a23b20efd10917f627e45fc8385203a1c746a48b80810301a42588007010204c417880b703be442427787b50e1a324c11988ef168606b41638784846712c488484ef0f6a1c343fd8c930f66202c05b82f1026208cc16e914902e616bc0ff42dd835a1e142d78173167e0b1e65882c90473161c03b423397ee2cec53f910b19620b240d6878517021f2c03b41df82ae020603484e902ba001c8c180810e7a077c36387b50e1a1fec81084b1046620e416e8abd077e1cc2119c2c7207613b452041df8e7a1ed438687fb0f66202c258809f0cda077c4d3846d04320b14139822d0dd5077e163903b04650206003918303be12c40408c85135613bc4278b6d0f6a086429582c50e1a14944594081800e1b1c8c181df096208e439084ef0f6a1c343fd89b101022aba11cc2e9230612c40d682390b4213bc88587b3223227aa11cc2c7230614ac2f287b30f6a1c7481d87a8813f0b943bd4069813e1afc0344229910e2faa034c007013e0e042588229047222c4265873d0f661ed43db874b0e1a4084232815715e2240c5c48c0702121a1c16185351b121a6407483b50f220614213812d04ba01a431888de8473001c04f8381045208e439e87b3101619b40ab8ad1085e2df211cc4cf000e027c1928380845312c40ab822917f6301c39e82c310821ed438690211926362434b8b4301ce17d413a82388453055c32d84b107ce1cf43d987b510161c348108c930ff608a45428d3d10aa29148d986e50d2e3ed42c685910c4e18ac301422982ae1b7c5778229157d1b7e0ab842f166e09d416488d917cd0f9e267832582ae196c2588bf903020c945f043b38e1a1fec36589ff135208a442d438189d21b2c0ae422984ea23da04fc09f0962001c1148157221213bc3d987b510161c343ce838107ce2fec5f9842301de338c2a8843d050a0ecc0f643e782ae0f9c6af8f550502338c57343e782ae2ba42178be0870312c4003809f0452055c88484ef0f66202c136caed180a10bc5f2422989d206ee363815c813f001c13684b10452027c1c0889b10d244543d987b510161c340ab81ba8703027c1f38844845312c411486df113622c488a87b52042055c6038897070122c60ab8bfa9137133c88584ef0f66202c44d8d5f02ae2b4244dc15717011b7e36f83e78962133c1f384f10f66202c44d866d02ae2e1244dc15717ed08a62589183045226ac27788f50f6a213c35c89e114822804184c2c90611213e5db91a1146908a6258884f221613bc3d987b5101608a46e98d5f137908a656c8bb513d60fb4114484f8b421cf43d9901d101619b419989ee8b432ecc5188c83210240741c2426d800e09b4258809f0b42213c43491150f6a1c340ab88ee90d3321c1a08ab0909f12c426789ab09de1ecc3da880b0e1a1fec4278d5f14a6290c1df8a44909f055c53f45a189621c8439e87b50e1a1fec4619149077e2ae204fc4b12306027c27787b30f6a4074386902112261fec2d090ef1561027e258884f09de1ecc3da880b0e1a40843fd809f1ba6357c4d1409f8ff612c44d88aaf149a21a4172881f1a2a1ebc04f80ff0c3a23a2427c7210e7a1ecc3da901d0e1a0ccc3fd89b48e431c84641426d926609b241ac4cb0e0b133462e46df82ae301231dc1570d9d0f9e258815707ce300a1bdc61f1f6909b6003918309620dec1368a41140226ac27782c713c218ec3da426d800e460c1bd84b104da13bc3da83ed190e2cac35cc2e10ef509b6003918306f612c427887b3203a09b45fd90ef15e109b6258918309e21ed43868c93058e09b4170877b16da18ec643437b89620dec27787b30f6a202c386902119261b7c3828d5f137e272c35c88c48e0b27e451986b913b11b7e4fe8a3d0d72277231dc27311b10dee25882e50ef61b7c3828f63135613bc3788d150aaa1ed430b861901fa03fc081870d20420fb431d837b17f11c1625882e50ef61c1484746df89620b943bd84f10dbe32b43d987b50c2e155480e870d20423d5c64980fd01fe040c38286190c760dec47588e917f11c16386883517ee320c35cc27311ed18ee5b588b111bd18ce3ac831d1be518a616982d713c9171e16b8cec8a9744fc8d08b7a84a70ad425a84d105ae0062107cc931669001e10786bf000d035e5ee8a7917a6133c3594007800e083c31d80d301ae094c05b82270a962f745ce82d3111e30da2a5c4b502a6133c275cbdb03022f4a1d5c90511350c462668018843f087c5ec420f89d2001c06980d70622094c17880b7041e089c6e58bdd173a03f425a82b505a61f948cb8f890eba0ffc03e8465224e033a153ca19054e2e72188c00701a6035c1888253016e089c25a84cf09de1efc37683ab221614145bd43ab8f7e1bb43da870d0a0a452208ec11d13e90c46003866504a70d2406bc6cb02ae034c06b86bd09d5035e0ab86c701ae001c069854b096a0ba40ef87170b8e0c441d582250d72094c62387711735094e17281df04a61dc47b183d10e0a207a129c2c1125e2e6428c8253020a1ff43198b492316) (ReplayFast.packedGroup 6 0x125420288270ea629aa0fcd1150f66407426581f904660adc314801883db2e545ea82d303da1fd2145c2d30fe908ce2a589f4841f12cc896404f807a1ac402741ed899a3092027c20f000e012401e814703da132c0278bdb0fea0b5419e8b02809f013c01e820f096a001c024814703da44543da90210e1a132c1618b49035608cc00c849505aa209c19e8a46846746cc0248bd2843f0f5406780fd224d013e25a8007009200f40a381ed222a1ed43868c93166a0ad410784cb00320b5419e804e841f051c1a441f9942e459c5ed41ed896a30f45ea82b704a6284461284cd00320b5419e8afc828f1af401e411d899e0b7c3178081090a1bc206bc4b5013d02063368109046500f625a80070092020401e91150f6a1c3480881a110f500f661f84cf185e00f44434081896a035c35f811d09960204024815709d5035e0248081023a051c499868b222a1ecc405815717ba2f6410f8d5f04322b8c3a480d682ef06cc00b4147a22a1ed43868157041d04760408049000e055c5ea40818102012408e86bf096a44543d987b5203a202c3868c93028e05dc4fa8a19142e0b140f6866d13c907b613a86e882ef44543d9901d06661b2c5ee414788c20ccc5a8411d896a051c04080490d8e04720a3c081009212d40a382a7013e1c5a0a3c049000e460c25a8177028d04765ee809f023905de10c91150f6a13a436782c504e608b4147809f142d051e88a87b50e1a1ecc80e84090666324c5a84081800e460c0248c3f096a2f540038049142202043658c3a81030b9488589ab0de234545ca83131695012e07681f88093012c35880488097012c35a8048809702040bb8007009207b40a382ef067a12c426584ef0f6a1c3433880e90ff61edc23290210f661e8c82c886714922124529839f0d0e250c3be85f705160b4409683f908a6012c31188e8828f051c266886105ba0cf605b867e82ef012435880490d6a05da142c2d5232107b619e808082ef01240a984b1000e01240408177099613bc3da879d0e1a1ecc0f682ef050a2c5a177c2d509620e120f6c007009202040bb833d05de12c426584ef0f6a0bdc42e81ed0176225a0f6c687099612c427787b5204244b4386916b076a07b4213901101d2324c1f687b708ca1ecc3d19059158621fc14582d1025a114c1fb83f900961b6a177c4b105dd0cf617b834885df132c27782d50ee505de35a817709621d4c177840318b623c458442ef85de133462d8b09056e220a177c4f10f6a1bbc81082d50d462c7435b81ab817621720bbc15302ee206c3d8801e82ef094c51940818102001c0d581770962132c27787b50e1a1fec25884cb09de1ed43ce870d0f660a1453e42d1867e0cf446f428b81fa111c1ea809907f105de53f828b0ff5051e54e834118b502060a380810356012400386b5096205dc26584ef0f6e11943da86b105a20424177840304fa04b403388da85df225c5f342d1912e2e1a0bbc6b117c213342a987b517f21ad444b4153835a3da20a3c1ab01020124003814700921ac425884cb09de1ed43d9834901761e74386828510ba2fc205dc68d0592135c0d782ef043204c4692817702ea02ec0868270828f051c3588bf8828f2f84266818117d502060a98049000e06ac04084b1099613bc3da870d0f6640741688099016e051c42d42d1835a1b32145c70d08662f820d5c6bd0091054e024800702a606ac0a984b1099613bc3d987b502ae1e74386828b16720a162118ce30aa203bc142428b8962132c42f41ab82ae020659d8081106d054e25881530d7a132c27787b708ca1ed4386885b0d7242cc0768abe82a7054c40d85e482a71ecc3da901d0e1a054c15489d882a712c40d5840302a506ae26884b1035641fc0a9cc9316a901a615982b114cd01260a98069000e012414584b1099613bc3da870d05ee2352145cab10e0a1fec38687b5110e31c2024c4b100920a2c26584ef0f6a1c3415a8ce30dde0b4c5d7428b8fc20eaa024c4b107020ecc26584ef0f661ed480e870d22ce1c94024868b04320ad40a08ce300fa0a2c3a48b188517273414b902880930ad425884cb09de1ed4386814100fa1ecc80e91670e4a086416483e705162cac024827504590a2e16481ad0e761d22024c2c90962132c27787b50f6640748b387250f7e1bb41f382b50e1a050403e829705fa0a2c168901101d2039c3db86e720422cac44f89271652250c34c885d0bee0ed40ba823703da06bc210810d11a2012446f86230ade19821f3ca41207627321d9c253146a0ecc1fd8b1e87670b541d5c88f18e10e0625883810756132c27787b30f6a4074386916707660f9c1fdc0b7105d0f9e64989e087670aa456743ab89622db4649870d0f6a242462e438189620b541c0838589961bba1c0c54516d90c96397879485bb29341a08b1c82a701a42588152850b10f414285da858f0eec71642338c5e1e9a114c6d70df9077e0778bf283571f3c563413f8cda26f46af89ee8103100c5f04069800e01a404084b10d9644240ef813f04521cf43d987b510161c340d588ef0cda29a413a82190d7e1a2438687fb20b2202c2588d3d150a050437283ed045a0ed414a87910a5e16bc53d8851088a0fda09fc1df016e0bc40989109096206b435f878509e616bc119873d0f661ed47b1880b20b21c341408851192604fc31580e9058e))) (q (q (ReplayFast.packedGroup 6 0x20fa08fc4190c2904660c381f30a9a068a068c2931d4502a676e8e828117018c08f400b8016051a034c07100de005a032c6c700ca131403490370b56024c0ae86b10506075c151829d035e04643048081047e091420c8d2b07c2128404580d1021a02a208cc06900ca024c2d581d70832407c299406580d206ec33281bb02ae1afc03240d1826220a404581af006102a632a847b03aa2ec47f0909f1771022e07284fb02a902060478ce480cb01a405485a50d620904068827d0286020434e8235024605d448c81bb03aa02a40348235059a046414e81d9011600c487a802109f6032c063806511820d442408deb1f1904660ea81bb026201a441481af117a00c408c41d58caa3f3c23d8fe08233046427281310d1612ac0aa84fb085a0462091c069037604c405482cd0d1607540eb8247117a023c8bc90830956139408cc65508f63e32040c069037602a4358824101a2050c13e85a5059a1a140ba811904960a6c151821b03b213ec04585c1030a194c0404119815201a4358824101a209f42d2868502ea36dc0a182cd01ce420c091829d03b202a403485a50d0a203420384ad0d62031c08c4123815201a42d28685101a101c256848f0d6206ec0aa80c3023304645eb818511b60a841db8f9081a306ec0548069059a1a2c10c82ed09ae06bc0fb80d102ea048c086826681a302a40dd82ed00d20b340fb868b09ae06bc2d281d7011e0434101822901a109065758b25045e2c4a114c0a90c1a181c0dd82ed00d21ac42d28131059a09c41308f6f0eda11ec48e85e084070864120826683ef1a2c16684d7035e0bb410c85a5080e124424781f702ea04340aa80b311a208f413341f783ae3bb40479083018205520a1cb8319f2223c5d44119911e175463b40a98d8e01a408c866502b9014602882290151046608c8aeb167a2f5c3588c0117c612fc04d8c928233050c16c811903ee14143ac881916ad07de16c811905b246443ac880b085e16b4613414383ee0b540a186b116e507de3588b2482871ac42d68c4482332bfc2d68ac880d31b1c358806905a22a02034c069059604646ef85f5098a168c8be86c703ee050c1018bfd17060b7c31084971b5e1fc2101c069023213142d1917d028607dc15982d9111e0bf46398ba90eb2188440590b109b2313a0a1c1f70d1201a416581191bbe17d42d18419098a1b1c34582a717da06ec0dc8bf5057e03bc25d84d5040612343d0839d0e2a050c1f042a783ee01a416581191bbe17d426285a322fa106434581bb03720ac463982a718fd0ac616c88d7111e31aa0fbc6b10d8e31dc60081f72176223a0fbc11900d20b2c35885a318ee377c2fa8419098a1a2c0fb81b919020a9e28c80ef0976358a0fbc6c70d62300463b911f111d05361728689035216ec0528741029a07da0dcc4d7044e030405b81b882331b1c08c8aa702322a043588ab7045f0b6444741198d7e046209dc3db2101046636381190d6230045eb8bfd02762e0c16f86211eca1fea040cc0117062fd426a8080827704640ae86b118022f5c09d8227016e2f8c3fd809b15d504ee08c815d17ae1ac46008bf517fa1fec385880b02e6357c2d781fd15d5046609d82d9045e0b74159813b05b20bf43ac880b0232188485884d9054d08be0ae813b05b20ac411780b7044e0ae416ecc9118810ae616c82b305fa1d643ad880b0e1a3d543fd8c38856318dc16c82a79922309a09dc6b102761c343ad820d060103ee172861f01f508be6488afe839302c488741bd83b60582034c6c7037a2a0403482a6837b01a40de8b3d165e24fc5af41bd8d7e06f40348b83045e2ff20dec0690d7e09ec07c80ed1a4e072416982130d623bd40de875b060a43fc63b41c9977207245d441bd85721d1c0de874082771fec622411999222e5a034c6c70d7e046403486b105ba2adc35f82d914c20ac413f813b050e20ac4d942dd8d7e01a435882dd16e62dbc0ae88d7016e089c5b342dd84fe08343838e8f116d01a635f806902332a0459e8bfd03922fb2034c6bf023209fc034421189ba191209dca611566186c555411985b204645908b6f1566082429484bb18e5046616c82b505fa1d6440581191b76293a08cc2d902ba04644478b1282330b6417e875910163d5417686890c6e06a41048c5702322d5c2948751090608443dc40698d622c9455b8c0104120b540348b7311c61d6c89a813b188a01f42d184191c3e060c1ef408197da2fd4211808084632c940c28bbc845f08bc5f641c98bfe03cc822904d046104ee3869187027612240e442a794e20b4c15342d1956e0b64153c88f154d04e61758138850f0a1c17e428b873e0a2a0b3c4bf0e6505960b281670ea10a3e21188468517134c87d4251896e0e7c20083c0829b09440a6425d89ba1a244798c9483db07b41a94233810e1cd43fd41f984121b420f6c3550333159c0ff4147801202f2027c5fd1115012e0258c92809307b401e86af009e07e40a380490331013e0fc8147009e01245bd82b50e7a1ed43868ce3172507e60a381f883db07b435a803c83f3013c0248007172a2f54169888f185d07b60278049000e051c0f681f90333042425a91150f6e1b9c23287b30e96132c09682330c4a19840cc825c84670a2c5ec41f98092013c25a8147000e00f40f681f9222a1ed4810870d09962e6c5bd912d0fea) (ReplayFast.packedGroup 6 0x1e5406c872e8407081c7d2414d885e203c40988150e721c7c0a641f198a6103c63e41d5881e30120dcc4b3095e28b20b1ca850d662fc2040c08103721b1c5668019137613440b141b9810200644dd8253157d020604086cb0079029e44389c28103006401e86c70102272459384d1043d020636382c50d7a12d404084d1234213bc3d987b5203a202c3869021014e0b9c10c8273045a34e459540a795c22b7c44086e31eae43cc3d785351b121f045a48075020603fc2be86190c3a00ac2fc86dc810312d416289cb139a133c88584ef0a4e26f201ec3490033055c01e80a700321ac45728aef099a075201ec157014e006455f803d01022ba425a8af1099e44543da879d03aa2bbc16585a310e617d46cb8ae6810302040f88aee8103139425a841915e204c434582cb0d7e168c262887315da1834303910b15a20bb410c82270372215c00880af006202041a5823483e32bc426781d583022b9a053c157014e00640ea8b37099a1ac40f58b4083ab055c0ea41eb83022ce20eac0a700322d0c59b84cf085e20543c188871671061e0e38a56814f029c00c81f10092055c358825703aa02ec35a84b50b72133427787b30f6a1e8c3868187112e2e1c5f881eb17f107c635a81f100921ac40b584e908f6080a107c57719d1080e0ab8d3d096a10642dc84cd09de1ed4386902119c6050453e8bf100fa2d242c58827038e0f7c1f28f4883e31ad4358815703e22f9c5f88d3d099a07de3b3888683e312d40248419077a133427781810f661ed45bf8bef14fa1cdc386902105b606a46c485350f822d2407480eb00fe17dc2fc858f104e06240f88f7e83e7033478f41eb884606be0848625089d061e5f787f91805029e00c80a7030e012426684b502ae13bc3d987b510161c343ce842f17e6146454390370b5610642fa8533063e11020c3c0a70032061a0d5c5191579061e25a867902ae1334603818117e5029e00c81ab0d7e061c17184cf00921314165868b096a055c27787b30f6a202c3868be517be20ec6af80a70832168c28c81b9153906ae00c8187099e055c5f3818117bd061e0ab8be8828b133c25a84ef0f6a40847b1868905861b9434b83230f2500660a28019030e2b2c0d08acf0d622b346e18ac4830f1ad40a28019159e133c35f8acd02c70604562414585aa12d415a831105aa00644478b5280a306045b240318126169c8b08256803300640b1804900a21ac40288031096a09143da87bf0e1a408437690110fca1f542668145041e19bc24a882715ae06ac525414581de2c5a028c03103ee068458f403180621ac4018816b028a0144337902104810146018816b056a2b5c0288b06828b00c40b582b515be2c3c028c2d300a100c632d82f709d210640a282c90b4e024c79980810a661b3c151829d035e00c43a68ddf1b9643d40f58762828b10640d08a55028a2cac34582cb0b4613140dc913d030d051625a8b11028a13343da84950e1a40841014163809200640b181f2848b12d4277873d099a2c220f9c1f30d621ad40d18b27043f060458a41f3843e1afc0a287b50e1a404407782b5096a2c6458b83170dca07cc4138a4a848312d43ad87b507a61f9456a41638032058c0b586b10d6a2c9c56e8b0d05a6133400f41638032058c135821f83422ca20b1c019028a44f44734145896a1cfc27784cd1621006600c816280a31334448401980a20ad425a82d506220ad425a82d500320b54265888f1899014612080510c2e19243558643000e009420c82b505aa33ac30840518482001c0ea8419056a12d435882d50622336c2d7816b096a0b540a2821f14da2e9410481a90c66208439b8f89005603a403f8050843f336c2d787e50eba11943ac8737096a0b547c4807d111e087c54d80990412429a0c3c2b5096a061a120c2b5096a0b540c3c1a1111e00642668c5482c7061c0b1423f898e1eb2114c4cd18b507ae20a80b309f6058441641d585923ccc0d785a701021064299809303d6228412b84e705ea05a42e08457046a13ec1ba85f0830f1ad40c341a38996133462c418785aa22ec266888f18a105ae17a88e482c7058c0b586bf05aa061c4478c7a830f12d416a8049014f169404082cb012640dc12b84191e6614cc0f5874d0c0e08fc0d88335014e15d40ea416b82d60b5435f8abb04121e6463d416b899e0ad435f818705aa2a8410481a282c701240d0816305aa08a404982c905ee13a42d384191e660f7c695808103d60a8c14e81b1035e0c7c0b585cb0aca159c367823500b209040c0848b087109065d7814718e108d62e0803108e210b427d4229856a12d4425801883e7024c15a84cf05920bdc2748f3303d60a8c0d8863d02d7024c20c85a707be095c1ac86cf0ae6199c339816b003907562d48358830f16ec4354163856a058c0ea8187157a0604554418790d616ec55181811535058e16a8209104203a416a8209104203bc0b18c7b11c61d843c1873d05aa082441080ef096a1d6c386916b00fe00ac3ac8737101606a436c826b18fa2ebc62a8687205e22e426687510a5a179c2c788ff20f1058e47187610f061d64405842f1086061c632405183e607d40b180508407209c10741f78e7a1ecc3da880b0e1a0e94486901083ab133c44c41a3896a121a0c3c6bf18d2133c4438c52828f132c0a1c2d3003d048e20c80930b4e)) (q (ReplayFast.packedGroup 6 0x5244ee417390a602c426580d7096613bc3d9901d0076459c0a340d7813e1ac442980b10076277c01d82530d7a2d0204fc8530996035c01d805110a602c426584b30076027c0a3c18113ad035e42980b10076051c36389df01ae2dda0a3c853016200ec0a389d101ae2d0a0a3c853016200ec12981a113c102c64298019067a214c01d84cb02e6055c35f823903d60124429801902e61afc332803b02ae237411c84b3099613bc3da90210d32162c38680b705e202c420c8443028e14d403e80cf07be34ac019818302aa0154086818684732d040d08b7682e705cc0ab8693125905ce0ab823910a6006401d8b43167e1cf43d9880b07e205ca11cc04910a60064332803b016e106426584430e7a12d415a81a10f6a12545338b770e1a168c0a0807d0382033c1ef818300a907560ea8be4829327544ef886513ad02860a4809d87e6028404e87910dc211242f48428846b169c12b811f012618d2119c2bf046507ce25c828e835f136c4494033806607ca018c4190061048e25d8d96823f048c08f40d385ae06ba047c08f01a5088e0408ac8800f0894003420f8972195a103c111107903ce15d84af01e604f20e9c1d3040b346c0e28ea083a73dcc1d88fc0827b134409e84ee835f0b941708af0835302048228ae681b303644b54145a08a2f7a09fc3ad1a3903663448322815b13443a1403b809213a41128007015a03640ae82c9035a0ba401d8093052e074a06cc1af027e0364112800709a212cc27787b5058a1b2c112830d09a212cc27787b520421ecc8d0868705d20b0c0c08b490f822eac53785930b1e17dc0a286bd175d0516405901d05ca44647ab90f30f5e069c07f855506460c943a8413f81b21b2c056813f04321af41398145040e28fa0a2c4b3058a02b48c684cf046904fe36580ad0d7a04fc6e181a90301036635e80d90d8e0894003820504e6134425a84ef0f661ed4844870d0289081606c86c70489036636380ad01b21af452040d9815a12d426780d909dd06be0568348816306cc05883a9011a01ea0bcc16107bd058e0b08178827f12d43c38a2e827b40943da40b9899e20d2056c0490832089400380b7017206bc178813d015a04fc33b81fb05460a5414e8073216a0a9c126413f827e01cc85a87570cbd04fe01b8035027d02b609e81af0832089400380b705e201c4037803d02c607ec0bb81ff044a001c33b86830b8a083c056866b0445058e1128007083202dc05c82f10472089400381af027a01c40378579083202dc05c86cb0d7e0bc42fa860b0c0a05fc03b852f0392178414a851f0b16091c0738155099212d434a84ef02c61ed415a9024827b06bc14f8681044a001c0d78419053e19dc13a80b7019e024401e828303da13a423c80b90d961ad4335813d0a5e178415182950b3e40fc7a382671f360814135413d835e0a7c2e7866b027908161a182cb03360812130c37106ce3ff209ec225000e06bc20c829f0cee02dc0678091007a0a0c0f6807d096a02e432d82f103f60a8c14a826107ca0934073908302aa132409e426189d211e47cd849902aa420c72d8260853f089400382f1017202dc20c8239044a001c20c80b7019e024401e81af050619cc1584283883202dc0678091007a02e41788579059a0a0c341839b07320f941ec85e103f606941518295053d0a0e05b82cd083202e4178823983f60a8c14a8d11050621c41f28238859b182c30281aa85973a3471e844b1cf90ac627482b0857312447c142b188f23f72153c0c711110a7e85a824c853b00dc7ad413d89de1ed4386813c807b02dc1788dcb022e04442e0816100790a6e15182951ebd0a0e7af8f6084c3098477b426b9792068460d4267801a420c0bf824c84c33ecc7e2829f1f8d08e624c815480470bc409881ad19620b2411c8022849700dc502417782ee07ea0d7c1af009106d60da8200835f089400380b709d2089400381af067a18ea123c87d1ec106e619e86ce835f0b2c6ef860d0c0e06ae03b81fe827f147c0fd411d834a07f2069c1ad059214c201ec1b30fd9001e01e80190102001c36580d3058a1b1c0dc91150f6a1af408e821904e608b4520837b1479047609f8a2f023a27a209fc4cb0e7a108c3d9880b0f4604fc51f81af13e503663da870d145a14644db40d3896a1ae2003c081003200f400380d30d8e1af402486cb075e0362069c6c714661af48c18181144d001e00383af01a505160d58c7c800f020401e80070d7a092a06cc2e109a2091c259881f09de468405287b520420efc5d18ba7119203643e085231f6a178c2d985b70289091e25a82e109a2207c27791a1014a091c3d9424b8d8e12d4170881f014a134427787b50f6646841258247077e2e7a125c4d109de1ed438687b323421fe4123cba5061e31a2122c4d1096a13bc3da870d23422eb428c8a7284830b8428e40d985820362003c03d0d96001a11ad14109dd001e01e80810032001a10fc02509e9001e36386bd000e28fc51e8207899e060451540078d7a001c36384b5040e1d0c27787b5043e08d41718fb50a46187430c85b3028908d64dc85a709fd087e3a184ef0f6a408438687b31016462c2fa821f221610bc18c89e6843f1d0c1608581145d081e5208679144506a62678a3e81b306a434382e109a213bc68a910b0de23d8c37287b30c3a18642d985930ea2) (ReplayFast.packedGroup 6 0x1c51c412f800e307a095c007180104960038a3a81f7001c62240f9800e3232079c007191503c60038b248173001c55b40b1800e3082056c007183902560038b4480f3001c57b4043800e2a32018c2d90eed002600380b1000e02e44ff8bff0d76301c172800917f22f9c03c8bcf0de6041c38d87a5012a2fc2004c00717fe137c03c8bcf00862fc4077800917b60c8478590b50062420c8bc846921c211aa018c079179e2fc45ed8321006a01b473b4009800e02b45ff8bf10976010c0ac89ff09be01e4261841707ba0e742508be709b603cc00480310e16407412e907f2102301c5778b8701e21934832846680632fc403c803081e7001c5ff84170086130c05683dd075212845f880ef00f205644ff80f3006314640188a8481e71c2c387846501e502b60038bff17e203bc03c8bcf097605644ff807d018e032c2a8870b0e1e11943cf80ad01220234079842122f210f4787836d1c7103ce0038bff09be325460380f302562e1a079c64d02e502b65f8807d0aa21c443c08bdb04a22f9a021cbf1000e01e45e78bff09be03bc05680f9005a010c063890f007e0f3419a81db0a76425c78a8f0f06e238e2021c079179e02b422b80f30a820f2c0218e931de23bdc0e08257150903e603c8457019615fc079c1d303ae2a12078c6490b9101ee03d8068816314045ff4079800e2ffc0588bf1000e03cc60382e50d122f9c26d8bff097603bc0788bf909be11cc3648c0301f2227487880fd0c2e11ac210843f00f21e6a07cc00718061dc45c3840f15de03bc5ff841b0c0203e430b87af1942203c40880990e1a11942a88701025d03e626d80ef05ca227407e82190df501e680e880b0f2201e437140f1800e2ffc07d80f081e7001c35d8bfe81e31b2460140b9800e05645ff40ad800e2ffc261880d063e2f6c1ae8331121e41bc2a0803903ae2a14043841f1d7238b41b880ac816305644ff40ad9fda243c75b40a98d1e1a4400e40a79e463c940ca8e3a81430ad417c8d9e813f0a44249409589a6108c19d844c810324940e181c51d3501e61f990f280a30f6c66340498d5606dc0b4403b815200ec801836d1fe900ee1b8916c803f001c6c0401998c6001e01d809502ae001c024801f099e02840c0809500f2027c25a801913ae2d4c52f88ad01021b2c5b0401f8142006400f89e109a20142050c0070092025403c86c70032277c53284d1057e07dc5b14095809210640038349016e025416180a1014e00f404880cf0066162c37240a78142133c04a8181013e00645ae40a1812a001c1a480b70092106404f8019003e2db45a1803d1056024459980cf05a632a42c58032812b001c02483490cca02dc20c809f096a006400f8095014200f44158091019e00cc2d18b41024a46dc59840a1813e068459d4095816e10645bb8b6d0b4600f40488033019d020616082e5099e1a241e88f630b021bc468a881f0dca1ecc2da85b10c3203fc1f985930f2e1d143c84079812609a200cc8750032007c25a82a90e1a1d6c3da84ef099a2e9c3ee807902ae02b203cc01f0945006643a80188097202c80e868905ca1b8c7ab90f30f5e05940504019857612d4003801f055203b4386813d0f6a13bc26680191056289200cc01f0171001e0408007003201e402590ff0f761d6a025c079099e012c003801905521c343da888715cd01e602580070032007c58882a9099a1c343da80788097001c0ab804b000e025400c409b8e46178204ac4cf0e12221c17184b50a8a02545ef408182ae001a025c00702ae007c003801905521c343ad87b5050a2fcc2518886800f007c02580070102273426782a90e1a1ed4053409581360aa2003c095099e012c00380b1028e03c482d870b101610bc50d40b1812a012c00384e9096a02c40dd89de81630b8c26782a90a8a1c343da888713ee1b1c51640958096007c0568a2f0096001c00f89e1095e221c86f87b48097012c3aa808080f3221c58c404b89a201e40258181081e134400389ab16a501e6025840f000e007c03c86c703e203cc5ac407984a613445ef80b1110d012e003804b014a0902025c01f18aa03cc5ad401f8076012c00f833d0031007e025809f0d6203e404a801f13be27644ea867d099a050c4e7401f813e1ac407c809509a20b5c00f804b00f1025602586bd13a22d0459d84b30cfa025207cc04b0102060c35889df01f20b5400f84cd13a9060e12980f882e7046c23540f98d62012c35e89d1168212cc170804b0d7a207c0528b36812b4684596407984a6277a025c6b50d62012c25980f100f2025407c81730cfa23ec5d54173812a03c4259872d162903e603c81a31355025607886bd17dd01e6833804b82e612d4025822501f201240c18853030e05cc03c81a9044e044c06284fb0b36025203cc22501f21af4024818310a6061c0b982cf00f206a2025c0b707aa03f4025407985ea04c411384e30226031403c80c109f616643e585c30b9e0cb400e41a9896a15144d584cd1109061e11489aa83071af44d584cd17cd05ce35e834882e3009420983e082931a243438c8e80ab030c02a41458d8607ba06bc20d192205c4144823281631ed4058870d028a2cda058c7b30f6a4074386907f0351027e04f86b502e6214c05884cb01ae12cc27787b52042027c358803b02921dec14086970d7a18020a4c6b10586)))) (q (q (ReplayFast.packedGroup 6 0x1f0429a852d0bee00ac0c5810301fe01d430e857d0db90ab60ac8064842b03b410a42a985522de4180815913c60b5c4478b8a8553056c18042a5979a2f1c6e18bce836b0eb42c281b48543223c173429b82ae0d0a109c173068610bc09241e98c420b7c3448213101607a43a886a50686069c87c42938bc615f431687d2816b01840d2408f811e1a341798d1f016a424a13dc4dd0d3d0106020828084c30b0c3eb425b856e0b040e2424985760ad41224243835a031406585d1013e07ea057c065015d054e21781a0815f02bc0a9806502ae04f211cc2330ee209020a9c23900ca00241778153064a1ad407c82b51e39054e11c806500120bbc32d86cf02a60cfc16982b5121606da0a9c2430566054c03f424380ca171c26d81b684731af436386cb01f20bbc3b883248393428417c41998bf61fca0c4c199218d01268a38261031239f201ac30b0d961af401a815b00ca012408fc0f920ce03ca024c15702b6019436586bd006a0124844870b208a416c15f403582b601940ab803504720a3c11984c1210a422412980dd0e161ff418e811f230e37dc5a4410b810e03ea040c0811c3d037611c82530682094201ac4fd0486055c1398219058a14ac1758d7901ba072401a810b0a16092435586cb0ca214440bf403585d635e42e98d93018600d40fd81b3023503762b2864f1d2a0372121c2c5043213f4331827302b6019412141c982b6019413982c50d96072412184fc8393056c032821904e63a540ab82c505d6072406e811b1ebe00d427e85391b25090e10c85ec845708ac0c182e3025508ae16c82d501e108560778246840f091416890eb0501075644781a8836303bc16840a181420afa0a7c14f018644e20c8c06505020cfc053c2d5014d012e26e804a831b27f40ea8aec83130d947434179849a086413e412382461e34156818c82d328545ec851b186505166e18008828319c461a41238f1a048c1b6835f1cfd048e73c83671fd5037e76985fb10061e7c09140b385b234ea057c2ef05020b4c053c88f057d029612980b90552428411440838172094c45581c480ff01940fb4049827a419c141404385220294187404184d60d040e2403785ea13940ab86b50082055407e804319b61bd42eb8037009201ae13e831a8093019413e8d9300ce031c444812d08ca1d741de80df00d500de272804319b6175c2df85c30dea218c17a804102aa044408b81570d6a01944708823019e00dc426820703b2128414982c904f6012400e86130be501262a382a51f5a3e4c0cb8fe280871ad40ab86ab0086166c411804911a6178406683c68093010c411859b11c20bd402086b502ae01242e08037019e177c1e3404382ae1ad417a84e50082055408b81110d5611741ad80fd008602cc30b80651a7a020c03f81610832115c8da81c3028a06a203fc0651a7a01fc0ed408380ca34f430b80af014e01fe0358323060a09ac3ac84c10fd61d3c169874b1f12013412d81ff00fe020c2c783190bee17e410a81890329029e3248643004a0ca419580a68167055c35a861700ca34f406f80af83ee070469181c2814f012400b404380ca029c2ef8419083a03348ae80af060209a42af8042814f19243218065014e02bc03280df077a02cc3ad40df897e0d04043828112560bba059d0210e1a34f43fd84bf03ee05045a483ed08ed02be69e91b505c1029e012817880d70c8c182856104d5010635a83c10dea430c17a84e51ae202dc059814f018a030406180af02ae019435585d9076e029c1e980410a7605a42bd83870a7211a4250842d0b12005c3f4829b054a0642020c8770c2e15b434682a107be3cec1e883b5024e01ac2bb8231077e05a478291a7036208ac12180df00810f4e43b87cd219611641ae82a107a201ac1188fde87a3395c7158e71086a39ba1e3c27d1b250f0606186b52186364a1dfc0650cc21fdc37683bd077e00241a0826a877f0d5415a8610877b07dc0e2856104510ede13382f70d4206021d8cd8907610ed613480790d420c021d9c183030a0be21d8c67106450eae00c907f01e10e1604985a708320f7a118c36d0709001e003823080cb001c03242a5800e0a921d2c007078d0e1600387bc8703001c88f437b800e42ea1aac00719f10d46003886c8693001c5274343800e271a19fc00716450cb60038894864b001c6444323800e310a18fc007184d0c660038c40862f001c4944313800e1032188c00718d50c3e0038ada861b001c5974305800e2e5a180c007171d0be60038b8285ef001c5dc42ef800e2eea174c00717790b9e0038c1085c3001c61842dd800e28a216dc00717510b460038bec859b001c58942cb800e31ca15fc00718e90ac60038c768553001c555429f800e2fd214ec007140d0a5e0038a128523001c4f6428f800e276a144c00713f50a0e0038a368503001c5ff426b800e2f5a134c0071795099e0038bfc84bb001c45a4253800e2982128c0071699091e0038b5e848b001c59e4241800e2dba11cc00716e108ce0038b728453001c53841f7800e2ad20f7c007136507ae0038a9e83b7001c54941c5800e2a020e1c007154d07060038ab28377001c20541b7800e31820d4c007189d068e0038ba08343001c5f14195800e2bfa0c3c0071615060e0038aea8303001c5904173800e287a0a3c00716ad050e0038c5e827b) (q (ReplayFast.packedGroup 6 0x2ce0b38a2f05ba056c4fb81b3041a02ca0dac15b13ed06ce36282dc82cf1aec16e4031819228b416c81b3016628b428988091692162c018807d0c6a082c4e140b3945a059c4d784c1056e0b643448831115637cc81788b90c661d6c296858f10161c346c48535143603a40df84d90ea202cc35386a90bd61cbc2da879482cf28b415b82d902ce270c4198a1a82cf28b411a8a0f09820b644558167117234b44eb41b39146275a0a9c153025506b605c834101f506ae166842f035106960438595078905ee16481d882ef0d74189416d86ba0d1203cc36f00f105861b6807882bf0dac03c415586d201e20a8c36700f104fe1b28078825f0d8c03c411d86c201e208bc35f00f104561b880788223107c0e2403782b200da014c029046101560668054821f14ec193410d85ca0a1a008c0a9002103de48891930075036e26d80da8197083410583488017002c06580f6812b0254241810d0d2d042e16184c102160a0c1488125051e1d94086c1e90ff9042e08580f320ce08ca085c4dd02160bdc833830c8217036c11c40f58442191c2f791010752046a02fc05f109903763bf8f2881af01e47fb900506be3ffa065c01b002a02f201dc03b073601e2064c6c500c902de250842d1196005a052c33b00f1026e833833e812f130425f86c70645020e860809a807b167c01280a9225500ce46680248047324c0768da28043419c0a3400d85e202dc0ac806502ae00341138dcb006e045c08880210832058401e80cf004606248d780390066167c36780831b0a06aa041c279042a3bfc7488efd1df608ec75e4021801a02dc1788dcb0222045c07a802100f2107423a8579004609540bb404184520d041824021816e056400682f11b96045c11380af0982044401b815700ca008405b8041019e175c0fe408181720d440f5822900db13640594041819a02dc00682f11b96045c1ae80f50222089c0ab81fb02ee46bc0fe824b0ba60c6c33b914304f1008e20e80cf00e205da010c07d004201041bd8f88801b0cf40ac800d083210740f68079019603340ab8065016e0bc407a806d0bbe175c3c2820100820a8c14a802320d2020c06e808103ee035c191408384ea1f7a040c4c100820374041820d19fd01b62ef8419083a07b403c85d70bba1e1410082a3052a008c834806d01021f7c052406d80f201b434181dc8047057c32e400d82ae056403280b7001a0f5401186ce809301b403c402385e202dc006815509920f540ab8159009202bc04b86830d02008c063801303da07f44988255034a0a8c14a81ad0192005407b816c8047056402480af05e202dc006815509920f540ab8065021a008c12d81fd0b5e173c69584c100820dec7528f89021602e2086c159015e0bc405b815509920f540ab80c880270e64009409782b2012405782f1016e00340aa84c907aa055c03281fd126216bc2e985cf035a096c6c980c71a5601041bd8ea50172324407d4049801a02dc178893102720a8c33590a28027012403c400d82b2003423d84790cb61ad42bc812f022a04740098159001a11ec08784790af202dc178812300d206cc0fd401382b2003423d80b70d82043c08a86b50cb611e40ab806505e204c423183890026033c10a802102c200fc167809703661a0c69482ae801b055c0ac8065067a1b3c006810f022a056419e810d181e01e40ab8065016e196c0a880cf216e0584009890f027d05460ac865b067a04340ab806500ce46bc0098249042a081c1d282d90da50036086800d04de04346078079016e01242e981fe827f0854356410d81ea196c35a8579021a04be006908302ae056403280b705e207ec00981ad042a09e40bd8ef51dd60674781410d81ea15e417881fd126217140d98d09021903d60ab815900ca06e2064c4c101920dec2a2825d046602cc18640c9848a0a7c0e4812a80270bc405b90d921ae04bc05b82f10262363c06481fb0556004a064c27501ea41ca009c13105e20abc0d981511b1e008c05b800d1c1e04fc05b82f103f60aac14a800d21b2004c0118c0f04b2032420c81b5083201e40988151047e0934834850902bf1a0c8ae40c980f2033c064815f049a19ec02440c98192340c091413f883a09a404b80cf1ab2038c09f4269883a05b4067888922ad05b62bc841d018e19d433b8cfb073504be192826701e60b6415b812f0046070410682fb0eb61c346cf82ca825f099c455824082470e54091807881630c8403c40ad88a6122c228409585be43c203cc079012a02b4152809500f21b1413440ad812a01e43648268812b056c36586bd0d8e02b4058812f20ce02540b6870d204236243e080e70bea15c41548771052505b6363812f0d9602b483380950d7a02c40b6829382ae0a720b6c771062a0aa203cc0790d760a4c0b682d7111e305a0b6c293054205b403c42a18d7601e2149c2930d8a01e2149c293054201e415d86c901590aee16c888f122a040a150c2d9111e3052149c07902b20b644478a0280f30b9c15080b100f2019409786b5053a0b5c75380ac80f30a84058833d00f20b5435a80ad00ca0aec09740b385b20adc451888f009a222c29080b305263a9215dcea705cd0a8616c82a0815b02b415d815b17990aee15d8c130a36282215dc1590159040e15b82d905fa1d6440590f309ba4074663869f0eb640843868d891692) (ReplayFast.packedGroup 6 0x96c00c8419083a0ffc02c804300da013c1354043883e106420e83ff0062010c14b406d87b6171a02cc2db00860c1200cc0190342068c78e817280ab107c05680650832001c20e83ff00da01540088059097a01fc2ca90ed0ffa2014405878102aa02c47bb81870396068203fc0b903d60d2420781ee80ab107c0038065015a01b420c841d07fe025c02a80810221015602a90ed016201fa04bc0fb032a076c135831f0412037a02ac4bd0b2a015203fd04102a901b607c81b703ee0a0419f807f03f204f202cc0fb032a076c135831f03f20a5a02ac25b0d32201440487810dda3ddc0c3814f0341014601a80cb083e01943678419006a107c03280cb001a001c20e805500a2070c0f781f70172096c29f825304ea0432028c41f083a10640328007001a032c01a805507fe0acc2eb805900a200c414b8173008702c40214051801a0acc1c082fd0eb24074764805080b303e440e813c80ab0ffc08881a104d60a04027c0a1008712f42ca839f03cd001e066800680470c3c0c080f10ee20d0a003c3ff083e107420c8065048601b40118049000e010c0278e4a808710740248419083e0ffc0c2830503460e7c06281570522010c0d781e31c61013e1858007883e090c20e8419009201b41ff8065004602bc062804f0416392472b818504fa068c35a80df000d013e20e8049076638bc72481e50bae394a011c0110046013c0ae827311b5013e0088251028e0a3c1cf81af0b76042411940238092013c04b8022809f0044027822b00aa0162036c41f0832090c032806d00ae088c06d86cb009e060c115805481b7090c20f8223030e019419f830f020a036c1a141058486107c11180650832055c0c1835500a901b620f8243030e1074024806d10de09cc187829b09b60414325908080db107c0958243083e060c196818700ca0cfc4378275061e1ad403680f0825721bc13e801102b903b60d1840f05d1032e20f80ac80b3060c09581a104d60844144405581da0ec438685148023055c00881770d26081c056800d045600440bb84c10d261a1c2a283a5048e088c0b78054802302b40ab800d045605dc161801104ea05ac1688dc304cd00460568157001a08ac10c817705861a4c17681310d9e016431f8639002219a40bc819101960bfa0bcc7590eb6202c386817880230a340084191838a080c0c141798ff205520bbc2ad02ae0a0415f80ad045e03e203fc07f02ae0ab415f800d067e02b407c82e3050208248978d9e82df12ec217880f20423504896852d102e1bb438684d9056a18dc6c4853505fe00ac21b877d07420e8c1cf85970df222320b5c2fd0eb2202c447815583560ac20a7c8e303d5042635e804e815b1af40ae8037801a055c35a804f015e00dc161847b029e0d5444782fd06220b2c16d87590eba189430881090f461194056856d025a0ce40aa8067083a004a0a7c2d104ce0be414f8625033104be1eb81bc824f15f40f185590b79048e7f68e83025e3fe208cc1b314f104560bc827e81df37fc08a8e1481bf0adc38940bf9d7240241dd900281773a0c1638e88814f00ec37f819281430b44058826a80ab013c00c82d903a9013e02a804e8137337c7dc404f83221ad4027809b048a419c133409b8d6a026c82d90670e1a06043ad828481371ad4027822304820b547538246809f1ad404d80bb02ba0284027834903820b5475381c2809f028435a80a705aa072c05f804f063102fe471875b0e1a14d403e8d8901ce082416a816b083211ec0a7804d019e222410240a180ca07dc19f820905aa028205dc15d01361ad403282811a7a05ac133829f01be0b4204dc6b500ca026c14082670d0e1304183828902d602ec14f825705a209ac077879b0516068204dc6b500ca026c19f80a78302370c166409b81360194053409b85aa057415a80bb10b1025631085fd057a0252010c143004206da047c503002501e67708edf027e3b8a02bc1810136088a014cf4900f2107403c80291e8a0dfc0474055801a0572014c11900520ce40918055023200a419c812308863d0c3938f4b00ae3b140298347018e3a6202bc44300523d2c05f8e99068e015c796411980f20e24047c0291b3501e60148f4b024e38fc0aa8f45011e049c0148f4b1c7e045439380791e8605547a287791a9e04641e483cf08aa1fba08cc0291e96049c71f80791e8641d408c4127819a00a47a5872702be04fc7a18ed51e89023e22d8f188053023c7a280291c7e0e3c0938727022e043c7a141278052033471f402980521c9c1c680488053023c7a28151070e3d0c01481271e9a155c13b412782a200a47a685cd1e9e0fa40bb8db51001023e1ab85df0e4e1f6c78c837d011d04660938ee8811f38fc0b081271e8642e4774404f809e00340ca8209037102266e18030809f06d4027830505a63a9c170404f836a06fc044804f04a102260d981b5011e065410582c9044a13040df824f056e1a1c18b87ff205e22e43ac875b0ebe17e42fb858b0e6e1c3439582611f1236240b7807d01d603a40ec81a70ea2046410b872f0dee1e54044857d00ea07d2047c317011e003407d8103052d06fe16b82d5052e00340ca41b9841e0b820dac0c9064506ce0ed81b30d762a620d9c2d9111e2a420b3cf291faa112c7f040ef81de07ca059c043034500c616e8167145e02cc4d780310369))) (q (q (ReplayFast.packedGroup 6 0x324040803718d20b6447c4037810200dc0148a2505ae3a9c62a403780520adc16c82fd0eb21a1c01b8165020500de16c803680e71f0c4474063990a28c45fb82e5111d018606380c300f5016e16b86d4809f075c31a90ac8093223c01840439a060f941c140398046008600380210072031201fcc05066627f201cc039005200fc06180410086244400381ff009202940278edb15c90126003803f0086244402480af00f2016c0ff8edb1611016e1f783f51ff1013e01f80c303fe010c4888007014a3b6c45789c0807300fc010803900e616bc01f80c70082015c0218911004200e4003805b0102173c03f80c907c20e9c027827d0caa059c3b5823509f234f40e98060809f001c01f80c700ae173c1f083a70102008401c80c30092018c3b4804e80c701fc2e780810b5e00fc06380410052010c0108f6f08de08d427c81d31a7a01840318a831352374c54340638c82345c4dc4061953a29fc3f38ab080a309fc138827c80930084087803e8087008401f8039000e20940638335207e143415c826f218e003201fc00700920084067803f0eea004c19a850d20ca018c79a80c50a1e0d4c1e6804300a200b422f8007008201fc040804f078d0126010800700920184009906f0ba617641d7808280c301840248e5f00421c8c22b80a68107001c7418e5f1d123a2c73e83e903761e243ec81271ca1014602b890e804300840638051015a02aa010c0ad0042001c04140ad800e008405c80c7070a340c8aa4051800e008405c8050810701440594021800e00ec056805d017e001c0108082817f001c056803b0186031c03380290082020406480a107be03dc74b81890942126c2c5846b01fa04b4381846520421d7405f8b49001102fe051908a80a3001c03f80410042158c2bd853d00a2031c8aa40a79c8a06747434021814e176401040bb80122a0c1a08bd8814f176400380230a8200ec02e80a68043001c01180ad10f20082055c0070046010405580b3002641a43c785d9007e074c0eb8119009202ea055c041000e008c06380ab019a02b483480390fc6074c0eb8119017e04fc75a83bb1ffd033605580c3018e001c01187c50ba61b0c2ec83b903fe3b6c57c40ab8186031c00380231f7a3fe475b8ee100a601d406687c50ba63fb447e900707ea02ac37e87d11dde176406b40cd9f7a02b480190690e51032e0cb8f96814b1b0c05240c5a0de0cbc41283310a1a127c00940a5814a3fe205cc5d907bd02ce09180b31cee045c73e40b3824605440b08fe880a3075c02840b180ae04d481c40afa016401c09f9000815b02b47f68fe9027e3fd2056c0ad1ff2047480140ad822e057c7fe400d88fe0032050d0550019025e080800c812b417c006408f89be0032043c4730019020635d800c80ff1b24006406d89c20032032c4110019016627b800c80af130c0064055801a046c02a4005801a105c2618005003a161409783e08083056c00640358a0e0032014c1590019008e280800c80430034280808f001900460c7891e801b0044365800c803f0c6c8558d9280330adc13d400d815a00840068019024a0ba4079801f0e3204ea00fc011015e001c810903504660c2405c8029035900660038021015e004400f800d052205cc1418ed1101e008c14783090e1a14d400681ef00520062011c00d0129007e01080af003e00340858010803f008405780070046007c0208029101e1c6448d80348053130438690210a6a2d2403e858b07be209c0e383e5005101060e08771045100d638c86e31a920034059401f804202bc0118011000e169c0498385057234ac18588f7101e1c6487987af1eae16bc30b801f01fa0d648658470804700440068035210a008c02c840f0ee2050a01ac0410ee20c641a081c08043003403280ad002200d40408011004209cc16280ad043200d4006822d101e015c18a821280af00440108219058a09cc056822d0e3200d400683ab024900860108065015a047c01080ad001a0194008803500ae04f4141806d2069015e032807f002100860328011006a015c056800d051e00841194081827a03e419f840f036d01fe01a80570043103c010406da082084a01bcea7006100460ae800d82ae00dc006822b00fe020400880af058601b2040c00d02a6060a03fc011015e0b0c01b800d0456203c40b870d0dda362417e81b080db00dc006816a80b303b41484055885a11fa028c1d307720462027c5e10272172a021c0ef196900660f78087052d001e20f8419000e10741ff80ad003201b4057804f00a203ec0ed831f09b20b0402a8195029a055c021405585c200343b7829680a30ffc20e8007083e01b4057805500a2003420f806d015e0ffc20e80070832013c05680590172070c0f784d90edd01661cf841f00da02bc25e83ff21da20143c081a480a300640ab805080ab06a402a81ea80a3107c03680af07fe10740038419015a0164028406d8032107c056806508320ffc01a801100da03e40db8323067e084409e406d8832107c0568019006a004403680fb063e0a5c207819480db0ffc0038419083e02b400c80350022014420e8059a1da1ff4405815500ab02c404383c280a302e40ed81eb03de08441a4404f834601641144019883e02b40038055001a0144057825b00320444114806d03dd006620f80ad00aa00340288007015e) (ReplayFast.packedGroup 6 0x2dfc207834115ce129c53e400380520032000c0070002010400280090006162c5a4880706061ff480e8d3306e600ac16184c10ff203a45ef907f009602045f940078002010400280090006162c5a48807060600a43fc89f680030004002c5a3000500060408001056a0104014807f003a0032000c0010072021c04780030bb20012000c08f0006162c0138057000e0f2c01e85170001001e01c80870006169c2cf8a8b0bb201fc038808f0b16009c02b8041000e440c01280f500d50016001858b004e00e4003803b1e2e00b401940038192000c0028041003600e41c1807d00fe0204014800d003a00ba001c007000a14cc02080390706024406380970952126403f8057010e00ec00b804301ea09f4001400580ae00a401c80070652002c2f085af00b20324006803100260ce42b38379015200541a680370106001426d842b095643341ce80cf01320ff200ac029001a00c403f80810082001c05a80cf00fa00bc00d88af05fa01cc3ad8d6d18dd004e00580c90052008c00680070bc216bc0098067006e136c00f803100fe02040208029002a00d200fc0070016008c009803900ae031c857806900de011c02c85e106520cac03f8081008200fc07a846f04fa13e418d40158082041c65c854f025240740ef82b52095002e01b800b0072024c1f280c100fa00a400684db06ee003c194857501520e2c020800700b203242e9801f00360f8c8668021002a0fac740819b1f750086014800d0062052c80e875905fa01fc0408041005200bc2158000801700a401c8387001a00dc26d838b0ada0cac03f808100ae010400380cf215e032404c803102961c6c38f86e7102a008404f804f08fa002c06e80510c2e026c330826c804300a401c8387001a032401880070716033c04c83e5004100c603f808100820b9416b8c05028a2fca010c0c90082006c014800d029640743ac802105fa0022010c7190192010400d802120421c340208ce31692081453e4021a03a1d6401489470019007668b8034801f00840188023001e00e40038e831f7a030c0638ee11d6e014c03a8f970aba0072007c0230062001c024801300f20154003807f008209f4022800f117e08f43c54055800e39a2024c0210046030c0038fbd1dc20fd480385d30196400a022c00704fe39a2018c0230062001c7958049000e019c009868100f23a7c033800f84ca098c003853b0f16407c022800f07ca016c25280e300aa08dc02f80ce80b70874000833680ab07346814049800e0122018c007006201260118fd8806300c400380231f7900c6011800703361c9c07e806700261f1c45f40218046001c7fc401f8ba61f2401b401d82da078486e401587de00da008cb8517de27f414c8008801b03240208011001a0022008c01105b20122008c08114820036044807f010201044fe805b0091000e008831b021e031c05c400180460084011807f001a000400380130aea01e429d8003079a0cac00a80c9228a007401280570ba601642c480a50f5645e48a14015801a000403f8023000e01e41958397008209fc008400d80520054033807f010203240068041003e00c406981070c961bca00fc01f028a0632006c00d00fe03240208081006b00d4039814500c500d60188beb18de31c44a9810318d9007e051888e801b001c006810f0046008400bc5750aee0282006c0230042010403f8001000e0e444548329018e030c037801707ca0034250842d22f20ae40308583003a007c2e7856a803f1a6c8a1801e801b003401a90d50635005e04a80b7006a15941ac4015802a005c1c48038802f00540108329002d00fe047842d00aa445c01a843b2085007e13f801e805f0024017803117d62fbc6e98bf2805f15446e1870b17ee407401f401b85860ad4004401580720004003801500460e4200ac007021e005400bc077018607fa00ac53723490006017803900ca00041bb80b8800300bc01c807b0652000c1a580008007015c00e83a702e1000601c807b00ba00040e88329005e01940018d2b01aa0052001c03900fe010403d805d0002067c13f800303a20ca4064860f065600942b4834f002e006c218825f00da022c02890971fdd005e0cf800303a2005c046805904bd023613e80e301c2034408a407b80720004032807b004600ea03dc37f032500be063802f000200e40328057011a0244011803b06520f341ec807b0bc201642b381d10029028602b821f003900be01c800106fa0d5c8aa4003800600ba03dc08f1e2e0d3405488ce800301ec1f2809300f60f9401c832900ca02541a5834f0001025602b801d0b3a46b2000c07b007202ac053832b06ea0174830817d07ca152480f8001012a006c2188059016102560328029019e02f481481211cb644e203dc0390156029c03280a10a1a0d2c32c807b0b1604dc013809509420ea4011803b151601a48558029043603940e78263024101ee032807a814300e403280a1015600742a1807b8706008c03d40a180ae0282055c06500ae158c1bb853d003a02861d384f5026e0282053c03900ca008c0538d9306f20e12053c3e5054e00ea052c01d084a05fa02ec05d219d020e0998162805b02a4194802c80f7031c01d4079872602ca00ac0570152418400e8015074e359a01bc07f006e0204633804118a208bc5f24037806e0324020849c806f)) (q (ReplayFast.packedGroup 3 0x1416b807f010200040208029000e03240a48169111e3ee425f88a518f231ec4af87590baa021426e890703160064074809b013a00da003c0c90002000c0028fb90eb240740038f5701fe0b5c44782b501021d6c06c81030e1a050461a80eb097e22940f8804a800f000c00280011f721d6c810870d056a345c16b888f007201fc040804118e230dc0648c91114a16b43388c7d155201f46a38b6501ce013444b885d001e044c2c58175069a21340bd400580fe02040018001008200a40648009000a301405d8bef006e06343fc89010021001602080c9001202046e18bf30002000c02080c90012370c3b8849d17a6) (ReplayFast.packedGroup 0 0x6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26428 : (runProg 6 (evenMask 217) (s26428,get4 s26428 0) p26428).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1.H4 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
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
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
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
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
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
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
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
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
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
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4225 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4441 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4477 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4481 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4609 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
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
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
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
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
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
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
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
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  intro h12 h14 h20 h28 h44 h56 h64 h72 h76 h80 h83 h88 h103 h106 h120 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s26428 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3875,(R Z7778 u44 44),(R u1 Z3 1)⟩,⟨(R Z1198 u88 88),Z5267,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2031,Z5746,Z2031,Z2031⟩,⟨Z2965,(R Z6604 u44 44),Z2965,Z2965⟩⟩,⟨⟨(R u14 Z256 14),Z4373,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨(R u29 Z1468 29),Z5459,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R Z2294 u76 76) u106 106),Z5856,(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨(R u128 Z3096 128),Z6852,(R u128 Z3096 128),(R u128 Z3096 128)⟩⟩,⟨⟨(R u12 Z516 12),Z4548,(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z5556,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u128 (R u80 Z2480 80) 128),(R Z6124 u88 88),(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩,⟨Z3390,(R (R Z7241 u28 28) u44 44),Z3390,Z3390⟩⟩,⟨⟨(R Z933 u84 84),Z4698,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1854,Z5657,Z1854,Z1854⟩,⟨(R u113 Z2708 113),(R Z6426 u83 83),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3675,(R (R (R Z7571 u44 44) u83 83) u88 88),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4202,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u93 Z1293 93),(R Z5289 u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2083,Z5782,Z2083,Z2083⟩,⟨Z3006,(R Z6648 u44 44),Z3006,Z3006⟩⟩,⟨⟨Z318,Z4418,Z318,Z318⟩,⟨(R u93 Z1492 93),(R Z5485 u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2322 109),(R Z5982 u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3211,(R Z6952 u44 44),Z3211,Z3211⟩⟩,⟨⟨(R Z561 u76 76),(R Z4589 u103 103),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1723,Z5578,Z1723,Z1723⟩,⟨(R u113 Z2517 113),(R Z6184 u83 83),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3495,Z7314,Z3495,Z3495⟩⟩,⟨⟨(R u20 Z1008 20),Z4732,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨(R u45 Z1885 45),(R Z5682 u103 103),(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨(R u120 Z2773 120),(R (R Z6468 u44 44) u88 88),(R u120 Z2773 120),(R u120 Z2773 120)⟩,⟨Z3715,(R (R Z7634 u28 28) u88 88),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4247,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1349,Z5312,Z1349,Z1349⟩,⟨(R Z2162 u44 44),Z5808,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3035,(R Z6795 u28 28),Z3035,Z3035⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z4466,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u29 Z1509 29),Z5512,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z6016,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨(R u128 Z3302 128),Z7054,(R u128 Z3302 128),(R u128 Z3302 128)⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),(R Z4626 u103 103),(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨Z1784,Z5606,Z1784,Z1784⟩,⟨(R u113 Z2554 113),Z6258,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3559,(R (R Z7501 u28 28) u88 88),Z3559,Z3559⟩⟩,⟨⟨Z1107,(R Z5227 u103 103),Z1107,Z1107⟩,⟨Z1946,Z5707,Z1946,Z1946⟩,⟨(R u120 Z2817 120),(R Z6504 u28 28),(R u120 Z2817 120),(R u120 Z2817 120)⟩,⟨Z3765,(R (R Z7668 u44 44) u88 88),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4336,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1390,Z5438,Z1390,Z1390⟩,⟨Z2231,(R Z5830 u103 103),Z2231,Z2231⟩,⟨(R (R (R Z3077 u28 28) u44 44) u64 64),(R Z6823 u88 88),(R (R (R Z3077 u28 28) u44 44) u64 64),(R (R (R Z3077 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4523 u103 103),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1567 29),Z5531,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2412 109),Z6064,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3327,(R Z7145 u44 44),Z3327,Z3327⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4662 u106 106),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1821,(R Z5635 u106 106),Z1821,Z1821⟩,⟨(R u113 Z2603 113),Z6380,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3618,(R Z7524 u44 44),Z3618,Z3618⟩⟩,⟨⟨Z1154,Z5246,Z1154,Z1154⟩,⟨Z1974,(R Z5726 u103 103),Z1974,Z1974⟩,⟨(R u120 (R Z2889 u88 88) 120),Z6548,(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩,⟨Z3824,(R (R Z7716 u28 28) u44 44),Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3879,(R Z7818 u44 44),(R u65 Z19 65)⟩,⟨Z1203,Z5274,Z1203,Z1203⟩,⟨(R (R Z2053 u8 8) u56 56),(R Z5753 u103 103),(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨Z2985,Z6612,Z2985,Z2985⟩⟩,⟨⟨(R Z270 u8 8),Z4382,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u29 Z1474 29),Z5464,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2300 45),Z5866,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6864 u44 44),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u12 Z522 12),Z4552,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u128 (R u80 Z1648 80) 128),(R Z5560 u103 103),(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,⟨(R u49 Z2498 49),Z6134,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3439,Z7249,Z3439,Z3439⟩⟩,⟨⟨Z953,Z4703,Z953,Z953⟩,⟨Z1859,Z5662,Z1859,Z1859⟩,⟨Z2731,(R Z6434 u83 83),Z2731,Z2731⟩,⟨Z3689,(R (R Z7578 u28 28) u83 83),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4218,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1317,(R Z5293 u106 106),Z1317,Z1317⟩,⟨Z2107,(R Z5793 u103 103),Z2107,Z2107⟩,⟨Z3012,Z6676,Z3012,Z3012⟩⟩,⟨⟨(R Z322 u8 8),Z4426,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u93 Z1496 93),(R Z5493 u106 106),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2326 109),Z5990,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3235 u64 64),(R Z6976 u88 88),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),Z4601,(R (R (R u12 Z587 12) u16 16) u44 44),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨Z1750,Z5585,Z1750,Z1750⟩,⟨(R u49 Z2524 49),(R Z6192 u28 28),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3506,(R (R Z7346 u28 28) u44 44),Z3506,Z3506⟩⟩,⟨⟨(R u29 Z1044 29),Z5211,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u109 Z1906 109),(R Z5688 u106 106),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2779,(R Z6476 u88 88),Z2779,Z2779⟩,⟨Z3733,(R (R Z7638 u28 28) u88 88),Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z88,Z4313,Z88,Z88⟩,⟨Z1355,(R Z5423 u103 103),Z1355,Z1355⟩,⟨Z2205,Z5815,Z2205,Z2205⟩,⟨Z3042,(R (R Z6806 u83 83) u88 88),Z3042,Z3042⟩⟩,⟨⟨(R u72 Z392 72),(R Z4481 u103 103),(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R u93 Z1531 93),Z5516,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2382,Z6032,Z2382,Z2382⟩,⟨(R u128 (R u120 Z3307 120) 128),Z7085,(R u128 (R u120 Z3307 120) 128),(R u128 (R u120 Z3307 120) 128)⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R Z4640 u103 103),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨Z1791,(R Z5618 u106 106),Z1791,Z1791⟩,⟨(R u113 Z2558 113),Z6282,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3566,(R (R Z7505 u44 44) u88 88),Z3566,Z3566⟩⟩,⟨⟨Z1116,Z5232,Z1116,Z1116⟩,⟨Z1951,Z5711,Z1951,Z1951⟩,⟨Z2831,(R Z6512 u28 28),Z2831,Z2831⟩,⟨Z3773,(R Z7673 u88 88),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z149 12) 20),Z4345,(R u20 (R u12 Z149 12) 20),(R u20 (R u12 Z149 12) 20)⟩,⟨(R Z1408 u83 83),Z5443,(R Z1408 u83 83),(R Z1408 u83 83)⟩,⟨Z2237,(R Z5837 u103 103),Z2237,Z2237⟩,⟨(R u128 Z3084 128),(R Z6831 u28 28),(R u128 Z3084 128),(R u128 Z3084 128)⟩⟩,⟨⟨(R u14 (R u12 Z460 12) 14),(R Z4528 u106 106),(R u14 (R u12 Z460 12) 14),(R u14 (R u12 Z460 12) 14)⟩,⟨(R u93 Z1581 93),Z5536,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2435,(R Z6074 u44 44),Z2435,Z2435⟩,⟨Z3335,(R Z7203 u88 88),Z3335,Z3335⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4668 u106 106),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1828,Z5640,Z1828,Z1828⟩,⟨(R u113 Z2615 113),(R (R Z6402 u83 83) u88 88),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3633,Z7533,Z3633,Z3633⟩⟩,⟨⟨Z1161,(R Z5251 u106 106),Z1161,Z1161⟩,⟨Z1983,(R Z5731 u103 103),Z1983,Z1983⟩,⟨(R u49 Z2907 49),Z6572,(R u49 Z2907 49),(R u49 Z2907 49)⟩,⟨Z3848,(R Z7734 u44 44),Z3848,Z3848⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3883,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1254,Z5279,Z1254,Z1254⟩,⟨Z2067,(R Z5769 u106 106),Z2067,Z2067⟩,⟨Z2994,Z6620,Z2994,Z2994⟩⟩,⟨⟨(R u72 Z286 72),(R Z4395 u106 106),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R u93 Z1484 93),(R Z5474 u106 106),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2314 109),Z5875,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6906 u28 28),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z551,(R Z4559 u103 103),Z551,Z551⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5565 u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2508 113),Z6146,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3455,Z7268,Z3455,Z3455⟩⟩,⟨⟨(R u20 Z992 20),Z4722,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1865,(R Z5672 u103 103),Z1865,Z1865⟩,⟨Z2751,(R (R Z6452 u28 28) u88 88),Z2751,Z2751⟩,⟨Z3697,(R (R Z7583 u28 28) u83 83),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4225 u106 106),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1333 u28 28),Z5300,(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R Z2133 u106 106),(R Z5797 u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3019,(R Z6736 u88 88),Z3019,Z3019⟩⟩,⟨⟨(R u72 Z329 72),Z4445,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R u29 Z1501 29),Z5498,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2331 45),Z5998,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u128 (R u120 Z3292 120) 128),(R Z6989 u28 28),(R u128 (R u120 Z3292 120) 128),(R u128 (R u120 Z3292 120) 128)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4612,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1760 u106 106),Z5596,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u49 Z2529 49),(R Z6206 u44 44),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3524,(R Z7491 u83 83),Z3524,Z3524⟩⟩,⟨⟨(R u93 Z1077 93),Z5216,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1930,Z5693,Z1930,Z1930⟩,⟨Z2801,(R Z6484 u88 88),Z2801,Z2801⟩,⟨Z3756,(R Z7644 u88 88),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4320,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1374,Z5428,Z1374,Z1374⟩,⟨(R Z2213 u44 44),(R (R Z5820 u103 103) u106 106),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3046,(R (R Z6811 u44 44) u83 83),Z3046,Z3046⟩⟩,⟨⟨Z406,Z4502,Z406,Z406⟩,⟨Z1553,Z5521,Z1553,Z1553⟩,⟨(R u45 Z2386 45),Z6048,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3317,Z7089,Z3317,Z3317⟩⟩,⟨⟨(R u80 Z757 80),(R Z4648 u103 103),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨Z1811,Z5624,Z1811,Z1811⟩,⟨(R u49 Z2578 49),(R Z6356 u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3589,(R Z7509 u88 88),Z3589,Z3589⟩⟩,⟨⟨Z1140,Z5236,Z1140,Z1140⟩,⟨Z1962,(R Z5717 u103 103),Z1962,Z1962⟩,⟨(R u120 Z2869 120),(R Z6524 u28 28),(R u120 Z2869 120),(R u120 Z2869 120)⟩,⟨Z3811,(R Z7691 u28 28),Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R u72 Z180 72),Z4352,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R Z1412 u83 83),Z5449,(R Z1412 u83 83),(R Z1412 u83 83)⟩,⟨Z2241,(R Z5842 u106 106),Z2241,Z2241⟩,⟨Z3088,(R Z6835 u28 28),Z3088,Z3088⟩⟩,⟨⟨(R u12 Z475 12),Z4534,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u93 Z1593 93),Z5541,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6082,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3372,(R Z7208 u44 44),Z3372,Z3372⟩⟩,⟨⟨(R u20 Z894 20),(R Z4672 u106 106),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1837,Z5645,Z1837,Z1837⟩,⟨(R Z2649 u56 56),(R Z6410 u83 83),(R Z2649 u56 56),(R Z2649 u56 56)⟩,⟨Z3644,(R Z7546 u44 44),Z3644,Z3644⟩⟩,⟨⟨Z1169,Z5256,Z1169,Z1169⟩,⟨Z1990,(R Z5736 u106 106),Z1990,Z1990⟩,⟨(R u113 Z2933 113),Z6580,(R u113 Z2933 113),(R u113 Z2933 113)⟩,⟨Z3858,Z7745,Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3946 u106 106),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u93 Z1281 93),Z5284,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u120 (R u72 Z2072 72) 120),Z5776,(R u120 (R u72 Z2072 72) 120),(R u120 (R u72 Z2072 72) 120)⟩,⟨Z3000,(R Z6634 u44 44),Z3000,Z3000⟩⟩,⟨⟨Z300,Z4404,Z300,Z300⟩,⟨(R u93 Z1488 93),Z5480,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2318 109),Z5968,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3182 u64 64),(R Z6947 u88 88),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z557,Z4565,Z557,Z557⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5571 u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2513 113),Z6156,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3462,(R Z7308 u88 88),Z3462,Z3462⟩⟩,⟨⟨(R u20 Z999 20),Z4727,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1869,Z5677,Z1869,Z1869⟩,⟨(R u120 Z2763 120),(R Z6460 u88 88),(R u120 Z2763 120),(R u120 Z2763 120)⟩,⟨Z3706,(R (R Z7612 u44 44) u83 83),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4235,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1345,Z5305,Z1345,Z1345⟩,⟨Z2156,Z5802,Z2156,Z2156⟩,⟨Z3029,(R Z6757 u44 44),Z3029,Z3029⟩⟩,⟨⟨Z340,Z4452,Z340,Z340⟩,⟨(R u29 Z1505 29),Z5506,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2335 45),Z6006,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u128 Z3297 128),(R Z7016 u44 44),(R u128 Z3297 128),(R u128 Z3297 128)⟩⟩,⟨⟨(R u14 Z689 14),Z4620,(R u14 Z689 14),(R u14 Z689 14)⟩,⟨Z1765,(R Z5601 u106 106),Z1765,Z1765⟩,⟨(R u113 Z2550 113),(R Z6242 u83 83),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3540,(R Z7495 u83 83),Z3540,Z3540⟩⟩,⟨⟨Z1091,Z5221,Z1091,Z1091⟩,⟨Z1937,Z5699,Z1937,Z1937⟩,⟨Z2806,(R Z6496 u28 28),Z2806,Z2806⟩,⟨Z3761,(R Z7654 u88 88),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4328,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1382 u28 28),Z5432,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2223,(R Z5825 u103 103),Z2223,Z2223⟩,⟨Z3051,(R Z6819 u88 88),Z3051,Z3051⟩⟩,⟨⟨(R u1 Z420 1),Z4510,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u29 Z1557 29),Z5526,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2396 45),(R Z6056 u88 88),(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3321,Z7093,Z3321,Z3321⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),(R Z4654 u106 106),(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨Z1815,(R Z5630 u103 103),Z1815,Z1815⟩,⟨(R u49 Z2588 49),Z6367,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3614,(R (R Z7515 u28 28) u44 44),Z3614,Z3614⟩⟩,⟨⟨(R Z1145 u88 88),Z5241,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1969,Z5722,Z1969,Z1969⟩,⟨(R u128 (R u120 Z2877 120) 128),Z6540,(R u128 (R u120 Z2877 120) 128),(R u128 (R u120 Z2877 120) 128)⟩,⟨Z3818,(R (R Z7705 u28 28) u44 44),Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4364,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1460 u76 76) u84 84),Z5455,(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R (R Z2290 u76 76) u106 106),(R Z5850 u106 106),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨Z3092,Z6842,Z3092,Z3092⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u106 106),Z4543,(R (R (R Z508 u76 76) u78 78) u106 106),(R (R (R Z508 u76 76) u78 78) u106 106)⟩,⟨(R (R Z1627 u16 16) u28 28),(R Z5551 u103 103),(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨(R u80 Z2474 80),Z6114,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3380,(R Z7232 u88 88),Z3380,Z3380⟩⟩,⟨⟨Z929,Z4686,Z929,Z929⟩,⟨Z1848,Z5653,Z1848,Z1848⟩,⟨(R u120 Z2671 120),(R Z6418 u83 83),(R u120 Z2671 120),(R u120 Z2671 120)⟩,⟨Z3651,Z7552,Z3651,Z3651⟩⟩,⟨⟨Z1190,Z5262,Z1190,Z1190⟩,⟨Z1999,Z5741,Z1999,Z1999⟩,⟨Z2957,Z6588,Z2957,Z2957⟩,⟨Z3866,(R Z7769 u44 44),Z3866,Z3866⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3876,(R Z7797 u44 44),(R u1 Z4 1)⟩,⟨(R (R Z1199 u83 83) u88 88),(R Z5270 u106 106),(R (R Z1199 u83 83) u88 88),(R (R Z1199 u83 83) u88 88)⟩,⟨Z2032,Z5750,Z2032,Z2032⟩,⟨Z2970,Z6606,Z2970,Z2970⟩⟩,⟨⟨(R u14 Z264 14),Z4377,(R u14 Z264 14),(R u14 Z264 14)⟩,⟨(R u29 Z1469 29),Z5461,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2297 45),Z5860,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u128 Z3097 128),(R Z6856 u44 44),(R u128 Z3097 128),(R u128 Z3097 128)⟩⟩,⟨⟨(R u12 Z517 12),Z4549,(R u12 Z517 12),(R u12 Z517 12)⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),Z5557,(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨(R u128 (R u80 Z2481 80) 128),(R Z6126 u28 28),(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩,⟨Z3433,(R Z7242 u28 28),Z3433,Z3433⟩⟩,⟨⟨Z934,Z4699,Z934,Z934⟩,⟨Z1855,Z5658,Z1855,Z1855⟩,⟨(R u113 Z2714 113),(R Z6428 u83 83),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3677,(R (R Z7572 u83 83) u88 88),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4210,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u93 Z1299 93),(R Z5290 u103 103),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u45 Z2084 45),(R (R Z5789 u103 103) u106 106),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z3007,Z6656,Z3007,Z3007⟩⟩,⟨⟨Z319,Z4420,Z319,Z319⟩,⟨(R u93 Z1493 93),(R Z5486 u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2323 109),(R Z5984 u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3232 u64 64),Z6953,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4590 u103 103),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1735,Z5579,Z1735,Z1735⟩,⟨(R u113 Z2518 113),(R Z6186 u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3496,(R (R Z7321 u28 28) u83 83),Z3496,Z3496⟩⟩,⟨⟨(R (R u20 Z1011 20) u28 28),Z5208,(R (R u20 Z1011 20) u28 28),(R (R u20 Z1011 20) u28 28)⟩,⟨(R u45 Z1886 45),(R Z5684 u103 103),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u120 Z2774 120),(R Z6470 u88 88),(R u120 Z2774 120),(R u120 Z2774 120)⟩,⟨Z3716,(R (R Z7635 u28 28) u88 88),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4248,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1350,Z5418,Z1350,Z1350⟩,⟨Z2189,Z5809,Z2189,Z2189⟩,⟨Z3037,Z6798,Z3037,Z3037⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z4470,(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u29 (R u14 Z1510 14) 29),(R Z5513 u103 103),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u109 Z2357 109),Z6020,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u128 Z3303 128),(R Z7082 u83 83),(R u128 Z3303 128),(R u128 Z3303 128)⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),(R Z4628 u103 103),(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨Z1787,Z5607,Z1787,Z1787⟩,⟨(R u113 Z2555 113),Z6260,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3560,(R Z7502 u88 88),Z3560,Z3560⟩⟩,⟨⟨Z1108,(R Z5228 u106 106),Z1108,Z1108⟩,⟨Z1947,Z5708,Z1947,Z1947⟩,⟨(R u120 Z2818 120),(R (R Z6506 u28 28) u44 44),(R u120 Z2818 120),(R u120 Z2818 120)⟩,⟨Z3767,(R (R Z7669 u44 44) u88 88),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4338 u103 103),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1392,Z5440,Z1392,Z1392⟩,⟨Z2232,(R Z5831 u103 103),Z2232,Z2232⟩,⟨(R u128 Z3079 128),(R Z6826 u88 88),(R u128 Z3079 128),(R u128 Z3079 128)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4524 u103 103),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1568 29),Z5533,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2420 109),Z6066,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3328,(R Z7152 u44 44),Z3328,Z3328⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4663 u106 106),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1822,(R Z5636 u106 106),Z1822,Z1822⟩,⟨(R u113 Z2604 113),Z6382,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3619,Z7525,Z3619,Z3619⟩⟩,⟨⟨Z1155,Z5248,Z1155,Z1155⟩,⟨Z1975,(R Z5727 u103 103),Z1975,Z1975⟩,⟨(R u49 Z2895 49),Z6552,(R u49 Z2895 49),(R u49 Z2895 49)⟩,⟨Z3830,(R Z7720 u28 28),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3880,(R Z7819 u44 44),(R u65 Z20 65)⟩,⟨(R u20 Z1206 20),Z5276,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨(R (R Z2054 u8 8) u56 56),(R Z5754 u106 106),(R (R Z2054 u8 8) u56 56),(R (R Z2054 u8 8) u56 56)⟩,⟨Z2987,Z6614,Z2987,Z2987⟩⟩,⟨⟨(R u72 Z276 72),Z4386,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R u29 Z1476 29),Z5467,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2302 45),Z5867,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6865 u44 44),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z525,Z4553,Z525,Z525⟩,⟨(R u128 (R u80 Z1651 80) 128),(R Z5561 u103 103),(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,⟨(R u49 Z2505 49),Z6136,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3451,(R Z7250 u44 44),Z3451,Z3451⟩⟩,⟨⟨Z954,Z4704,Z954,Z954⟩,⟨Z1860,(R Z5665 u106 106),Z1860,Z1860⟩,⟨Z2734,(R Z6436 u83 83),Z2734,Z2734⟩,⟨Z3690,(R (R Z7580 u28 28) u83 83),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4220,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1327,(R Z5295 u106 106),Z1327,Z1327⟩,⟨(R u109 Z2121 109),(R Z5794 u103 103),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3016,(R Z6720 u28 28),Z3016,Z3016⟩⟩,⟨⟨(R Z323 u8 8),Z4436,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u93 Z1497 93),Z5494,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2328 109),Z5992,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u128 Z3242 128),(R Z6977 u88 88),(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),Z4602,(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44)⟩,⟨Z1751,Z5586,Z1751,Z1751⟩,⟨(R u49 Z2525 49),Z6194,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3512,(R Z7370 u44 44),Z3512,Z3512⟩⟩,⟨⟨Z1065,Z5213,Z1065,Z1065⟩,⟨(R u109 Z1917 109),(R Z5690 u106 106),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2780,(R Z6478 u88 88),Z2780,Z2780⟩,⟨Z3735,(R (R Z7639 u28 28) u88 88),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4314,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1356,(R Z5424 u106 106),Z1356,Z1356⟩,⟨Z2209,Z5816,Z2209,Z2209⟩,⟨Z3043,(R (R Z6807 u28 28) u83 83),Z3043,Z3043⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),(R Z4486 u106 106),(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,⟨(R u93 Z1533 93),Z5518,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2383 45),Z6034,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u128 (R u120 Z3308 120) 128),Z7086,(R u128 (R u120 Z3308 120) 128),(R u128 (R u120 Z3308 120) 128)⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R Z4642 u103 103),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨Z1799,Z5619,Z1799,Z1799⟩,⟨Z2575,(R Z6350 u83 83),Z2575,Z2575⟩,⟨Z3572,(R Z7506 u88 88),Z3572,Z3572⟩⟩,⟨⟨Z1119,Z5233,Z1119,Z1119⟩,⟨Z1956,Z5712,Z1956,Z1956⟩,⟨(R Z2839 u103 103),(R Z6514 u28 28),(R Z2839 u103 103),(R Z2839 u103 103)⟩,⟨Z3774,(R Z7675 u88 88),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z155 12) 20),Z4346,(R u20 (R u12 Z155 12) 20),(R u20 (R u12 Z155 12) 20)⟩,⟨Z1409,Z5445,Z1409,Z1409⟩,⟨Z2238,(R Z5838 u106 106),Z2238,Z2238⟩,⟨(R u128 Z3085 128),(R (R Z6832 u28 28) u44 44),(R u128 Z3085 128),(R u128 Z3085 128)⟩⟩,⟨⟨(R u14 (R u12 Z470 12) 14),Z4529,(R u14 (R u12 Z470 12) 14),(R u14 (R u12 Z470 12) 14)⟩,⟨(R u93 Z1590 93),Z5537,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R Z2456 u44 44) u64 64),(R Z6076 u44 44),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨Z3337,(R Z7204 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4669 u106 106),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1830,Z5641,Z1830,Z1830⟩,⟨(R Z2626 u83 83),(R (R Z6404 u83 83) u88 88),(R Z2626 u83 83),(R Z2626 u83 83)⟩,⟨Z3635,Z7535,Z3635,Z3635⟩⟩,⟨⟨Z1164,Z5252,Z1164,Z1164⟩,⟨Z1984,(R Z5732 u106 106),Z1984,Z1984⟩,⟨(R u49 Z2908 49),(R Z6574 u44 44),(R u49 Z2908 49),(R u49 Z2908 49)⟩,⟨Z3850,Z7735,Z3850,Z3850⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3884,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u29 Z1255 29),Z5280,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u120 Z2068 120),(R Z5771 u106 106),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R Z2995 u106 106),Z6624,(R Z2995 u106 106),(R Z2995 u106 106)⟩⟩,⟨⟨(R u72 Z289 72),(R Z4396 u106 106),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u93 Z1485 93),Z5476,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2315 109),Z5954,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3158,(R Z6910 u44 44),Z3158,Z3158⟩⟩,⟨⟨Z554,(R Z4560 u103 103),Z554,Z554⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5567 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2509 113),Z6148,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3456,Z7269,Z3456,Z3456⟩⟩,⟨⟨(R u20 Z993 20),Z4723,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1866,(R Z5673 u106 106),Z1866,Z1866⟩,⟨Z2752,(R Z6454 u88 88),Z2752,Z2752⟩,⟨Z3701,(R (R Z7585 u28 28) u83 83),Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4226 u106 106),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1335,Z5301,Z1335,Z1335⟩,⟨Z2144,(R Z5799 u106 106),Z2144,Z2144⟩,⟨Z3021,Z6754,Z3021,Z3021⟩⟩,⟨⟨(R u72 Z331 72),Z4446,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u29 Z1502 29),Z5500,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2332 45),Z6000,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u128 Z3294 128),(R Z6994 u44 44),(R u128 Z3294 128),(R u128 Z3294 128)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4614,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1761,Z5597,Z1761,Z1761⟩,⟨(R u49 Z2530 49),Z6210,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3528,(R Z7492 u83 83),Z3528,Z3528⟩⟩,⟨⟨(R u93 Z1082 93),Z5217,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1931,Z5695,Z1931,Z1931⟩,⟨Z2802,(R Z6486 u88 88),Z2802,Z2802⟩,⟨Z3758,(R (R Z7645 u44 44) u88 88),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4322,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1376,Z5429,Z1376,Z1376⟩,⟨(R Z2214 u44 44),(R (R Z5821 u103 103) u106 106),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3047,(R Z6814 u83 83),Z3047,Z3047⟩⟩,⟨⟨(R u1 Z408 1),Z4506,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1554 29),Z5523,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2393 45),(R Z6050 u83 83),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3318,Z7090,Z3318,Z3318⟩⟩,⟨⟨(R u80 Z759 80),(R Z4649 u106 106),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R Z1812 u103 103),(R (R Z5625 u103 103) u106 106),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2579 49),(R Z6360 u28 28),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3591,(R Z7510 u88 88),Z3591,Z3591⟩⟩,⟨⟨(R Z1142 u88 88),Z5238,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1963,(R Z5718 u106 106),Z1963,Z1963⟩,⟨(R u128 (R u120 Z2871 120) 128),Z6534,(R u128 (R u120 Z2871 120) 128),(R u128 (R u120 Z2871 120) 128)⟩,⟨Z3813,(R Z7694 u28 28),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z4358,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1440,Z5452,Z1440,Z1440⟩,⟨Z2273,(R Z5844 u106 106),Z2273,Z2273⟩,⟨(R u128 Z3089 128),Z6839,(R u128 Z3089 128),(R u128 Z3089 128)⟩⟩,⟨⟨(R u14 Z478 14),Z4535,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u93 Z1594 93),Z5542,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),Z6084,(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,⟨Z3373,(R (R Z7215 u83 83) u88 88),Z3373,Z3373⟩⟩,⟨⟨Z908,Z4676,Z908,Z908⟩,⟨(R Z1844 u44 44),Z5646,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u120 Z2659 120),(R Z6412 u83 83),(R u120 Z2659 120),(R u120 Z2659 120)⟩,⟨Z3645,(R Z7547 u44 44),Z3645,Z3645⟩⟩,⟨⟨Z1170,Z5257,Z1170,Z1170⟩,⟨Z1993,(R Z5737 u106 106),Z1993,Z1993⟩,⟨Z2942,Z6582,Z2942,Z2942⟩,⟨Z3860,Z7746,Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3963,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u93 Z1286 93),(R (R Z5285 u103 103) u106 106),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u72 Z2074 72),Z5778,(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨Z3002,(R Z6636 u44 44),Z3002,Z3002⟩⟩,⟨⟨Z314,Z4414,Z314,Z314⟩,⟨(R u93 Z1489 93),(R (R Z5481 u103 103) u106 106),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2319 109),Z5974,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u128 Z3195 128),(R Z6948 u28 28),(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩,⟨⟨Z558,Z4572,Z558,Z558⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5574,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2514 113),Z6170,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3463,Z7311,Z3463,Z3463⟩⟩,⟨⟨(R u20 Z1001 20),Z4728,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1870,Z5678,Z1870,Z1870⟩,⟨(R u120 Z2764 120),(R Z6462 u88 88),(R u120 Z2764 120),(R u120 Z2764 120)⟩,⟨Z3707,(R (R Z7614 u44 44) u83 83),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4236,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1346,Z5306,Z1346,Z1346⟩,⟨(R Z2157 u44 44),Z5804,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z3031,(R Z6768 u28 28),Z3031,Z3031⟩⟩,⟨⟨Z343,Z4458,Z343,Z343⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5507,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z6008,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨(R u128 (R u120 Z3298 120) 128),(R Z7017 u44 44),(R u128 (R u120 Z3298 120) 128),(R u128 (R u120 Z3298 120) 128)⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R Z4622 u103 103) u106 106),(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨Z1770,Z5602,Z1770,Z1770⟩,⟨(R u113 Z2551 113),(R Z6246 u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3542,(R Z7496 u83 83),Z3542,Z3542⟩⟩,⟨⟨Z1095,Z5222,Z1095,Z1095⟩,⟨Z1940,Z5700,Z1940,Z1940⟩,⟨Z2807,(R Z6498 u28 28),Z2807,Z2807⟩,⟨Z3762,(R Z7656 u88 88),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4332,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1383 u28 28),Z5434,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2224,(R Z5826 u103 103),Z2224,Z2224⟩,⟨Z3052,(R Z6820 u88 88),Z3052,Z3052⟩⟩,⟨⟨(R u1 Z421 1),Z4516,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u29 Z1564 29),Z5527,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2397 45),(R Z6058 u28 28),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3323,(R (R Z7100 u44 44) u83 83),Z3323,Z3323⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),(R Z4655 u106 106),(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R Z1817 u103 103),(R Z5631 u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2589 49),Z6368,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3615,(R Z7516 u28 28),Z3615,Z3615⟩⟩,⟨⟨Z1146,Z5242,Z1146,Z1146⟩,⟨Z1971,Z5723,Z1971,Z1971⟩,⟨(R u120 Z2878 120),(R Z6542 u44 44),(R u120 Z2878 120),(R u120 Z2878 120)⟩,⟨Z3820,(R Z7707 u28 28),Z3820,Z3820⟩⟩⟩,⟨⟨⟨Z244,Z4366,Z244,Z244⟩,⟨(R Z1462 u76 76),(R Z5456 u103 103),(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R (R Z2291 u76 76) u106 106),(R Z5851 u106 106),(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨Z3093,Z6848,Z3093,Z3093⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u106 106),Z4544,(R (R (R Z511 u76 76) u78 78) u106 106),(R (R (R Z511 u76 76) u78 78) u106 106)⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z5552 u106 106),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u128 (R u80 Z2477 80) 128),(R Z6118 u83 83),(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩,⟨Z3382,(R Z7238 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R Z930 u84 84),Z4687,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1851,Z5654,Z1851,Z1851⟩,⟨(R Z2678 u84 84),(R Z6420 u83 83),(R Z2678 u84 84),(R Z2678 u84 84)⟩,⟨Z3656,Z7555,Z3656,Z3656⟩⟩,⟨⟨(R (R Z1195 u83 83) u88 88),Z5263,(R (R Z1195 u83 83) u88 88),(R (R Z1195 u83 83) u88 88)⟩,⟨Z2001,Z5742,Z2001,Z2001⟩,⟨Z2958,Z6592,Z2958,Z2958⟩,⟨Z3868,Z7770,Z3868,Z3868⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3877,(R Z7798 u44 44),(R u1 Z8 1)⟩,⟨(R Z1200 u83 83),Z5271,(R Z1200 u83 83),(R Z1200 u83 83)⟩,⟨Z2035,Z5751,Z2035,Z2035⟩,⟨Z2976,Z6608,Z2976,Z2976⟩⟩,⟨⟨(R u14 Z265 14),Z4378,(R u14 Z265 14),(R u14 Z265 14)⟩,⟨(R u29 Z1472 29),Z5462,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2298 45),Z5861,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3098,Z6857,Z3098,Z3098⟩⟩,⟨⟨(R u12 Z518 12),Z4550,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u128 (R u80 Z1642 80) 128),Z5558,(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,⟨(R u49 Z2490 49),Z6130,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3434,(R Z7243 u28 28),Z3434,Z3434⟩⟩,⟨⟨(R u20 Z941 20),Z4700,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1857,Z5660,Z1857,Z1857⟩,⟨(R u113 Z2719 113),(R Z6430 u83 83),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3680,(R (R Z7573 u83 83) u88 88),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4212,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1307,(R Z5291 u103 103),Z1307,Z1307⟩,⟨(R u45 Z2090 45),(R Z5790 u103 103),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z3009,Z6660,Z3009,Z3009⟩⟩,⟨⟨Z320,Z4422,Z320,Z320⟩,⟨(R u93 Z1494 93),(R Z5487 u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2324 109),(R Z5986 u28 28),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3233 u64 64),(R (R Z6971 u28 28) u88 88),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R Z563 u76 76),(R Z4592 u103 103),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1736,Z5580,Z1736,Z1736⟩,⟨(R u113 Z2519 113),(R Z6190 u28 28),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3498,(R (R Z7332 u28 28) u88 88),Z3498,Z3498⟩⟩,⟨⟨(R (R u20 Z1013 20) u28 28),Z5209,(R (R u20 Z1013 20) u28 28),(R (R u20 Z1013 20) u28 28)⟩,⟨Z1894,(R Z5685 u103 103),Z1894,Z1894⟩,⟨(R u120 Z2775 120),(R Z6472 u88 88),(R u120 Z2775 120),(R u120 Z2775 120)⟩,⟨Z3719,(R (R (R Z7636 u28 28) u44 44) u88 88),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4250,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1353,Z5420,Z1353,Z1353⟩,⟨Z2203,Z5810,Z2203,Z2203⟩,⟨Z3038,(R Z6799 u44 44),Z3038,Z3038⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z4472,(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨(R u93 Z1527 93),(R Z5514 u106 106),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2363 109),Z6024,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u128 (R u120 Z3304 120) 128),(R Z7083 u88 88),(R u128 (R u120 Z3304 120) 128),(R u128 (R u120 Z3304 120) 128)⟩⟩,⟨⟨Z724,(R Z4631 u103 103),Z724,Z724⟩,⟨Z1788,Z5612,Z1788,Z1788⟩,⟨(R u113 Z2556 113),Z6270,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3561,(R Z7503 u88 88),Z3561,Z3561⟩⟩,⟨⟨Z1111,Z5229,Z1111,Z1111⟩,⟨Z1948,(R Z5709 u103 103),Z1948,Z1948⟩,⟨(R u120 Z2820 120),(R (R Z6508 u28 28) u44 44),(R u120 Z2820 120),(R u120 Z2820 120)⟩,⟨Z3769,(R (R Z7670 u44 44) u88 88),Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R Z139 u83 83),(R Z4340 u103 103),(R Z139 u83 83),(R Z139 u83 83)⟩,⟨Z1396,Z5441,Z1396,Z1396⟩,⟨Z2235,(R Z5835 u103 103),Z2235,Z2235⟩,⟨Z3080,(R Z6829 u28 28),Z3080,Z3080⟩⟩,⟨⟨Z455,(R Z4526 u106 106),Z455,Z455⟩,⟨(R u29 Z1569 29),(R Z5534 u103 103),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2421 109),Z6070,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3331,(R Z7154 u44 44),Z3331,Z3331⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4664 u106 106),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1824,(R Z5637 u106 106),Z1824,Z1824⟩,⟨(R u113 Z2612 113),Z6384,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3620,Z7531,Z3620,Z3620⟩⟩,⟨⟨Z1158,Z5249,Z1158,Z1158⟩,⟨Z1976,(R Z5729 u103 103),Z1976,Z1976⟩,⟨(R u49 Z2901 49),Z6556,(R u49 Z2901 49),(R u49 Z2901 49)⟩,⟨Z3842,(R Z7724 u28 28),Z3842,Z3842⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3881,(R Z7823 u44 44),(R u65 Z21 65)⟩,⟨(R u20 Z1212 20),(R Z5277 u103 103),(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨(R (R Z2055 u8 8) u56 56),Z5760,(R (R Z2055 u8 8) u56 56),(R (R Z2055 u8 8) u56 56)⟩,⟨Z2990,Z6616,Z2990,Z2990⟩⟩,⟨⟨(R u72 Z277 72),Z4388,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R u29 Z1477 29),Z5468,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 (R Z2312 u13 13) 45),Z5868,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6867 u44 44),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z531,Z4556,Z531,Z531⟩,⟨Z1659,(R Z5563 u103 103),Z1659,Z1659⟩,⟨(R u113 Z2506 113),Z6138,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3452,Z7257,Z3452,Z3452⟩⟩,⟨⟨Z962,Z4707,Z962,Z962⟩,⟨Z1861,Z5666,Z1861,Z1861⟩,⟨Z2742,(R Z6440 u83 83),Z2742,Z2742⟩,⟨Z3691,(R (R (R Z7581 u28 28) u44 44) u83 83),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4223 u103 103),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1328 u28 28),(R Z5296 u106 106),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R u109 Z2122 109),(R Z5795 u103 103),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3017,(R Z6724 u44 44),Z3017,Z3017⟩⟩,⟨⟨(R Z325 u8 8),(R Z4441 u106 106),(R Z325 u8 8),(R Z325 u8 8)⟩,⟨(R u93 Z1498 93),Z5496,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2329,Z5994,Z2329,Z2329⟩,⟨Z3263,(R Z6980 u88 88),Z3263,Z3263⟩⟩,⟨⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),Z4604,(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44)⟩,⟨Z1757,Z5587,Z1757,Z1757⟩,⟨(R u49 Z2527 49),Z6202,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3514,(R (R Z7489 u83 83) u88 88),Z3514,Z3514⟩⟩,⟨⟨(R u93 Z1070 93),(R Z5214 u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1920 u103 103),(R Z5691 u106 106),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2785,(R Z6480 u88 88),Z2785,Z2785⟩,⟨Z3737,(R (R Z7640 u28 28) u88 88),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4316,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1358,Z5425,Z1358,Z1358⟩,⟨(R Z2211 u44 44),(R (R Z5817 u103 103) u106 106),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3044,(R Z6808 u83 83),Z3044,Z3044⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),(R Z4487 u106 106),(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨(R u93 Z1535 93),Z5519,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2384 45),Z6036,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨(R u128 (R u120 Z3310 120) 128),Z7087,(R u128 (R u120 Z3310 120) 128),(R u128 (R u120 Z3310 120) 128)⟩⟩,⟨⟨(R Z750 u13 13),(R Z4643 u103 103),(R Z750 u13 13),(R Z750 u13 13)⟩,⟨Z1800,Z5620,Z1800,Z1800⟩,⟨(R u49 Z2576 49),(R Z6352 u83 83),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3574,(R Z7507 u88 88),Z3574,Z3574⟩⟩,⟨⟨Z1127,Z5234,Z1127,Z1127⟩,⟨Z1957,Z5714,Z1957,Z1957⟩,⟨(R u120 Z2867 120),(R Z6516 u28 28),(R u120 Z2867 120),(R u120 Z2867 120)⟩,⟨Z3793,(R Z7688 u28 28),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),Z4349,(R u20 (R u12 Z161 12) 20),(R u20 (R u12 Z161 12) 20)⟩,⟨(R Z1410 u83 83),(R Z5446 u103 103),(R Z1410 u83 83),(R Z1410 u83 83)⟩,⟨Z2239,(R Z5840 u106 106),Z2239,Z2239⟩,⟨Z3086,(R Z6833 u28 28),Z3086,Z3086⟩⟩,⟨⟨(R u14 (R u12 Z471 12) 14),Z4530,(R u14 (R u12 Z471 12) 14),(R u14 (R u12 Z471 12) 14)⟩,⟨(R u93 Z1591 93),Z5539,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R (R Z2457 u16 16) u44 44),Z6078,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨Z3339,Z7206,Z3339,Z3339⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4670 u106 106),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1831,Z5642,Z1831,Z1831⟩,⟨Z2628,(R (R Z6406 u28 28) u83 83),Z2628,Z2628⟩,⟨Z3639,(R Z7539 u44 44),Z3639,Z3639⟩⟩,⟨⟨Z1165,Z5253,Z1165,Z1165⟩,⟨Z1986,(R Z5733 u106 106),Z1986,Z1986⟩,⟨(R u113 Z2921 113),(R Z6576 u44 44),(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z3854,(R Z7741 u44 44),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3885,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u29 Z1266 29),Z5282,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u72 Z2069 72),(R Z5772 u106 106),(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨(R Z2998 u106 106),(R Z6630 u44 44),(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨Z292,Z4401,Z292,Z292⟩,⟨(R u93 Z1486 93),Z5478,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2316 109),Z5958,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3179 u64 64),Z6918,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z555,(R Z4561 u106 106),Z555,Z555⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5569 u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2510 113),Z6150,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3458,(R Z7272 u44 44),Z3458,Z3458⟩⟩,⟨⟨(R u20 Z995 20),Z4724,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1867,Z5674,Z1867,Z1867⟩,⟨Z2754,(R Z6456 u88 88),Z2754,Z2754⟩,⟨Z3703,(R Z7589 u83 83),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4227 u106 106),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1342,Z5302,Z1342,Z1342⟩,⟨Z2145,(R Z5800 u106 106),Z2145,Z2145⟩,⟨Z3023,Z6755,Z3023,Z3023⟩⟩,⟨⟨(R u72 Z332 72),Z4449,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5501,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R Z6002 u44 44),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨(R u128 (R u120 Z3295 120) 128),(R Z7002 u44 44),(R u128 (R u120 Z3295 120) 128),(R u128 (R u120 Z3295 120) 128)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4616,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1762 u106 106),Z5599,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2532 49),Z6224,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3531,(R Z7493 u83 83),Z3531,Z3531⟩⟩,⟨⟨(R u93 Z1083 93),Z5219,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1934,Z5696,Z1934,Z1934⟩,⟨Z2804,(R Z6488 u88 88),Z2804,Z2804⟩,⟨Z3759,(R Z7646 u88 88),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4325,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1380,Z5430,Z1380,Z1380⟩,⟨Z2217,(R (R Z5822 u103 103) u106 106),Z2217,Z2217⟩,⟨Z3048,(R Z6815 u83 83),Z3048,Z3048⟩⟩,⟨⟨(R u1 Z414 1),Z4507,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u29 Z1555 29),(R Z5524 u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2394 45),(R Z6052 u83 83),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3319,Z7091,Z3319,Z3319⟩⟩,⟨⟨Z776,(R Z4650 u106 106),Z776,Z776⟩,⟨(R Z1813 u103 103),(R Z5626 u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2586 49),Z6362,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3595,(R Z7513 u28 28),Z3595,Z3595⟩⟩,⟨⟨(R Z1143 u88 88),(R Z5239 u103 103),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1967,Z5719,Z1967,Z1967⟩,⟨(R u120 Z2872 120),Z6536,(R u120 Z2872 120),(R u120 Z2872 120)⟩,⟨Z3816,(R (R Z7698 u28 28) u44 44),Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4360,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1443,Z5453,Z1443,Z1443⟩,⟨Z2276,(R Z5845 u106 106),Z2276,Z2276⟩,⟨(R u128 Z3090 128),Z6840,(R u128 Z3090 128),(R u128 Z3090 128)⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z4536,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R u93 Z1595 93),(R Z5543 u103 103),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),Z6090,(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,⟨Z3375,(R (R Z7227 u28 28) u88 88),Z3375,Z3375⟩⟩,⟨⟨Z926,Z4682,Z926,Z926⟩,⟨Z1846,Z5651,Z1846,Z1846⟩,⟨(R u120 Z2660 120),(R Z6414 u83 83),(R u120 Z2660 120),(R u120 Z2660 120)⟩,⟨Z3647,(R Z7548 u44 44),Z3647,Z3647⟩⟩,⟨⟨Z1172,Z5259,Z1172,Z1172⟩,⟨Z1996,Z5738,Z1996,Z1996⟩,⟨Z2946,Z6584,Z2946,Z2946⟩,⟨Z3861,(R Z7748 u44 44),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4194,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u93 Z1287 93),(R Z5286 u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u120 (R u72 Z2075 72) 120),Z5780,(R u120 (R u72 Z2075 72) 120),(R u120 (R u72 Z2075 72) 120)⟩,⟨Z3004,(R Z6644 u44 44),Z3004,Z3004⟩⟩,⟨⟨Z315,Z4416,Z315,Z315⟩,⟨(R u93 Z1490 93),(R Z5482 u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2320 109),(R Z5978 u83 83),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u128 Z3196 128),Z6950,(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩,⟨⟨(R Z559 u76 76),Z4584,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5575,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2515 113),Z6178,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3464,Z7312,Z3464,Z3464⟩⟩,⟨⟨(R u20 Z1002 20),Z4730,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1871,Z5679,Z1871,Z1871⟩,⟨Z2770,(R Z6464 u88 88),Z2770,Z2770⟩,⟨Z3708,(R Z7618 u83 83),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4243,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1347,Z5310,Z1347,Z1347⟩,⟨(R Z2158 u44 44),Z5805,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z3033,(R Z6772 u44 44),Z3033,Z3033⟩⟩,⟨⟨(R Z352 u103 103),Z4462,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u29 Z1507 29),Z5508,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2337 45),Z6010,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u128 (R u120 Z3299 120) 128),(R Z7042 u28 28),(R u128 (R u120 Z3299 120) 128),(R u128 (R u120 Z3299 120) 128)⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R Z4623 u103 103) u106 106),(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨Z1782,Z5603,Z1782,Z1782⟩,⟨(R u113 Z2552 113),(R Z6250 u28 28),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3545,(R Z7497 u83 83),Z3545,Z3545⟩⟩,⟨⟨Z1096,Z5223,Z1096,Z1096⟩,⟨Z1943,Z5701,Z1943,Z1943⟩,⟨(R Z2810 u56 56),(R Z6500 u28 28),(R Z2810 u56 56),(R Z2810 u56 56)⟩,⟨Z3763,(R (R Z7660 u44 44) u88 88),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4333,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1384 u28 28),(R Z5435 u103 103),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨Z2225,(R Z5827 u103 103),Z2225,Z2225⟩,⟨Z3054,(R Z6821 u88 88),Z3054,Z3054⟩⟩,⟨⟨(R u65 Z434 65),Z4518,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1565 29),Z5529,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2398 45),(R Z6060 u28 28),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3325,(R (R Z7111 u44 44) u88 88),Z3325,Z3325⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u78 78) 80),(R Z4656 u106 106),(R u80 (R (R Z826 u76 76) u78 78) 80),(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,⟨Z1818,(R Z5632 u106 106),Z1818,Z1818⟩,⟨(R u49 Z2591 49),(R Z6376 u44 44),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3616,(R Z7517 u28 28),Z3616,Z3616⟩⟩,⟨⟨(R Z1147 u88 88),Z5244,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1972,Z5724,Z1972,Z1972⟩,⟨(R u128 (R u120 Z2880 120) 128),(R Z6544 u44 44),(R u128 (R u120 Z2880 120) 128),(R u128 (R u120 Z2880 120) 128)⟩,⟨Z3821,(R (R Z7712 u28 28) u44 44),Z3821,Z3821⟩⟩⟩,⟨⟨⟨Z247,Z4368,Z247,Z247⟩,⟨(R (R Z1464 u76 76) u84 84),(R Z5457 u106 106),(R (R Z1464 u76 76) u84 84),(R (R Z1464 u76 76) u84 84)⟩,⟨(R (R Z2292 u76 76) u106 106),(R Z5852 u106 106),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨Z3094,(R Z6849 u44 44),Z3094,Z3094⟩⟩,⟨⟨Z512,Z4546,Z512,Z512⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z5553,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u128 Z2478 128),(R Z6120 u83 83),(R u128 Z2478 128),(R u128 Z2478 128)⟩,⟨Z3384,(R Z7239 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R Z931 u84 84),Z4688,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1852,(R Z5655 u103 103),Z1852,Z1852⟩,⟨(R u49 Z2682 49),(R (R Z6422 u44 44) u83 83),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3661,(R (R (R Z7567 u28 28) u83 83) u88 88),Z3661,Z3661⟩⟩,⟨⟨(R (R Z1196 u83 83) u88 88),Z5265,(R (R Z1196 u83 83) u88 88),(R (R Z1196 u83 83) u88 88)⟩,⟨Z2003,Z5744,Z2003,Z2003⟩,⟨Z2959,Z6596,Z2959,Z2959⟩,⟨Z3873,(R Z7776 u44 44),Z3873,Z3873⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3878,(R Z7799 u44 44),(R u1 Z18 1)⟩,⟨(R u20 Z1202 20),Z5272,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z2041,Z5752,Z2041,Z2041⟩,⟨Z2979,Z6610,Z2979,Z2979⟩⟩,⟨⟨(R u14 Z267 14),Z4380,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u29 Z1473 29),Z5463,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2299 45),Z5862,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6863 u44 44),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u12 Z519 12),Z4551,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u128 Z1645 128),(R (R Z5559 u103 103) u106 106),(R u128 Z1645 128),(R u128 Z1645 128)⟩,⟨(R u49 Z2495 49),Z6132,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3437,Z7248,Z3437,Z3437⟩⟩,⟨⟨(R u20 Z943 20),Z4702,(R u20 Z943 20),(R u20 Z943 20)⟩,⟨Z1858,Z5661,Z1858,Z1858⟩,⟨(R u113 Z2720 113),(R Z6432 u83 83),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3684,(R (R Z7575 u83 83) u88 88),Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z35,Z4216,Z35,Z35⟩,⟨Z1315,(R Z5292 u106 106),Z1315,Z1315⟩,⟨(R u45 Z2095 45),(R Z5791 u103 103),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z3011,Z6668,Z3011,Z3011⟩⟩,⟨⟨(R Z321 u8 8),Z4425,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u93 Z1495 93),(R Z5489 u106 106),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2325 109),(R Z5988 u28 28),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3234 u64 64),(R (R Z6975 u44 44) u88 88),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u12 Z567 12),(R Z4596 u106 106),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1737,Z5584,Z1737,Z1737⟩,⟨(R u113 Z2521 113),(R Z6191 u28 28),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3505,(R (R Z7336 u44 44) u88 88),Z3505,Z3505⟩⟩,⟨⟨Z1042,Z5210,Z1042,Z1042⟩,⟨(R u109 Z1905 109),(R Z5686 u103 103),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u120 Z2776 120),(R Z6474 u88 88),(R u120 Z2776 120),(R u120 Z2776 120)⟩,⟨Z3722,(R (R Z7637 u28 28) u88 88),Z3722,Z3722⟩⟩⟩,⟨⟨⟨Z87,Z4251,Z87,Z87⟩,⟨Z1354,Z5422,Z1354,Z1354⟩,⟨Z2204,Z5814,Z2204,Z2204⟩,⟨Z3041,Z6803,Z3041,Z3041⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z4477,(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u93 Z1528 93),Z5515,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R Z2381 u78 78) u106 106),Z6030,(R (R Z2381 u78 78) u106 106),(R (R Z2381 u78 78) u106 106)⟩,⟨(R u128 (R u120 Z3305 120) 128),(R Z7084 u28 28),(R u128 (R u120 Z3305 120) 128),(R u128 (R u120 Z3305 120) 128)⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),(R Z4632 u103 103),(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨Z1789,(R Z5617 u103 103),Z1789,Z1789⟩,⟨(R u113 Z2557 113),Z6278,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3564,(R Z7504 u88 88),Z3564,Z3564⟩⟩,⟨⟨Z1114,Z5230,Z1114,Z1114⟩,⟨Z1950,(R Z5710 u106 106),Z1950,Z1950⟩,⟨(R u120 Z2822 120),(R Z6510 u28 28),(R u120 Z2822 120),(R u120 Z2822 120)⟩,⟨Z3771,(R (R Z7671 u44 44) u88 88),Z3771,Z3771⟩⟩⟩,⟨⟨⟨Z141,(R Z4344 u106 106),Z141,Z141⟩,⟨(R Z1407 u83 83),Z5442,(R Z1407 u83 83),(R Z1407 u83 83)⟩,⟨Z2236,(R Z5836 u103 103),Z2236,Z2236⟩,⟨(R u128 Z3083 128),(R Z6830 u28 28),(R u128 Z3083 128),(R u128 Z3083 128)⟩⟩,⟨⟨Z459,(R Z4527 u106 106),Z459,Z459⟩,⟨(R u93 Z1580 93),(R Z5535 u106 106),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2424 109),Z6072,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3333,(R Z7202 u83 83),Z3333,Z3333⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4666 u106 106),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1825,Z5638,Z1825,Z1825⟩,⟨(R u113 Z2613 113),Z6386,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3632,(R Z7532 u44 44),Z3632,Z3632⟩⟩,⟨⟨Z1160,(R Z5250 u103 103),Z1160,Z1160⟩,⟨Z1981,(R Z5730 u103 103),Z1981,Z1981⟩,⟨(R u49 Z2902 49),Z6570,(R u49 Z2902 49),(R u49 Z2902 49)⟩,⟨Z3847,Z7733,Z3847,Z3847⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3882,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1225 u8 8) u56 56),(R Z5278 u106 106),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R (R Z2056 u8 8) u56 56),(R Z5762 u103 103),(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨(R Z2993 u106 106),Z6618,(R Z2993 u106 106),(R Z2993 u106 106)⟩⟩,⟨⟨(R u72 Z285 72),(R Z4392 u103 103),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u29 (R Z1483 u13 13) 29),(R Z5473 u103 103),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u109 Z2313 109),Z5872,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6887,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z550,(R Z4557 u103 103),Z550,Z550⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5564 u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2507 113),Z6140,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3454,(R Z7265 u44 44),Z3454,Z3454⟩⟩,⟨⟨(R u20 Z990 20),Z4708,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1864,Z5667,Z1864,Z1864⟩,⟨Z2743,(R (R Z6450 u28 28) u88 88),Z2743,Z2743⟩,⟨Z3696,(R (R Z7582 u28 28) u83 83),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4224 u103 103),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1330 u28 28),(R Z5297 u106 106),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u109 Z2128 109),(R Z5796 u106 106),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z3018,(R Z6735 u83 83),Z3018,Z3018⟩⟩,⟨⟨(R u72 Z328 72),(R Z4442 u106 106),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R u93 Z1499 93),Z5497,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2330 45),Z5996,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u128 Z3291 128),(R Z6987 u28 28),(R u128 Z3291 128),(R u128 Z3291 128)⟩⟩,⟨⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),Z4609,(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44)⟩,⟨(R Z1759 u106 106),Z5593,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u49 Z2528 49),Z6204,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3521,(R (R Z7490 u28 28) u83 83),Z3521,Z3521⟩⟩,⟨⟨(R u93 Z1076 93),(R Z5215 u106 106),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1924,(R Z5692 u106 106),Z1924,Z1924⟩,⟨Z2787,(R Z6482 u88 88),Z2787,Z2787⟩,⟨Z3739,(R Z7643 u88 88),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4317,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1360,Z5426,Z1360,Z1360⟩,⟨(R Z2212 u44 44),(R (R Z5818 u103 103) u106 106),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3045,(R Z6810 u83 83),Z3045,Z3045⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z4490,(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨(R Z1552 u78 78),Z5520,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u45 Z2385 45),Z6046,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u128 Z3313 128),(R Z7088 u44 44),(R u128 Z3313 128),(R u128 Z3313 128)⟩⟩,⟨⟨(R u80 Z755 80),(R Z4644 u103 103),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1801,Z5622,Z1801,Z1801⟩,⟨(R u49 Z2577 49),(R Z6354 u88 88),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3575,(R Z7508 u88 88),Z3575,Z3575⟩⟩,⟨⟨Z1128,Z5235,Z1128,Z1128⟩,⟨Z1961,Z5715,Z1961,Z1961⟩,⟨(R u128 (R u120 Z2868 120) 128),(R Z6520 u28 28),(R u128 (R u120 Z2868 120) 128),(R u128 (R u120 Z2868 120) 128)⟩,⟨Z3794,(R Z7689 u28 28),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u72 Z174 72),Z4350,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R Z1411 u83 83),(R Z5447 u106 106),(R Z1411 u83 83),(R Z1411 u83 83)⟩,⟨Z2240,(R Z5841 u106 106),Z2240,Z2240⟩,⟨Z3087,(R Z6834 u28 28),Z3087,Z3087⟩⟩,⟨⟨(R u14 (R u12 Z472 12) 14),Z4532,(R u14 (R u12 Z472 12) 14),(R u14 (R u12 Z472 12) 14)⟩,⟨(R u93 Z1592 93),Z5540,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),Z6080,(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨Z3341,Z7207,Z3341,Z3341⟩⟩,⟨⟨Z883,(R Z4671 u106 106),Z883,Z883⟩,⟨Z1834,Z5644,Z1834,Z1834⟩,⟨(R u20 Z2637 20),(R (R Z6408 u28 28) u83 83),(R u20 Z2637 20),(R u20 Z2637 20)⟩,⟨Z3642,Z7540,Z3642,Z3642⟩⟩,⟨⟨Z1167,Z5255,Z1167,Z1167⟩,⟨Z1987,(R Z5735 u106 106),Z1987,Z1987⟩,⟨(R u113 Z2927 113),Z6578,(R u113 Z2927 113),(R u113 Z2927 113)⟩,⟨Z3855,Z7742,Z3855,Z3855⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3886,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1278,Z5283,Z1278,Z1278⟩,⟨(R u72 Z2071 72),(R Z5773 u106 106),(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨Z2999,(R Z6632 u44 44),Z2999,Z2999⟩⟩,⟨⟨(R Z298 u78 78),Z4402,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u93 Z1487 93),Z5479,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2317 109),Z5960,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3181 u64 64),(R Z6946 u83 83),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z556,(R Z4564 u106 106),Z556,Z556⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5570 u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2512 113),Z6154,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3460,(R Z7307 u83 83),Z3460,Z3460⟩⟩,⟨⟨(R u20 Z996 20),Z4726,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1868,Z5675,Z1868,Z1868⟩,⟨(R Z2757 u56 56),(R Z6458 u88 88),(R Z2757 u56 56),(R Z2757 u56 56)⟩,⟨Z3704,(R (R Z7605 u44 44) u83 83),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4228 u106 106),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1344,Z5304,Z1344,Z1344⟩,⟨Z2146,(R Z5801 u106 106),Z2146,Z2146⟩,⟨Z3028,Z6756,Z3028,Z3028⟩⟩,⟨⟨(R u72 Z334 72),Z4450,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u29 Z1504 29),Z5502,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2334 45),(R Z6004 u44 44),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u128 Z3296 128),(R Z7009 u44 44),(R u128 Z3296 128),(R u128 Z3296 128)⟩⟩,⟨⟨(R u14 Z688 14),Z4618,(R u14 Z688 14),(R u14 Z688 14)⟩,⟨(R Z1763 u106 106),(R Z5600 u103 103),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2549 113),Z6238,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3536,(R (R Z7494 u44 44) u83 83),Z3536,Z3536⟩⟩,⟨⟨(R u93 Z1088 93),Z5220,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1936,Z5697,Z1936,Z1936⟩,⟨Z2805,(R Z6494 u28 28),Z2805,Z2805⟩,⟨Z3760,(R (R Z7653 u44 44) u88 88),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4326,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1381 u28 28),Z5431,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2220,(R Z5823 u103 103),Z2220,Z2220⟩,⟨Z3050,(R (R Z6818 u28 28) u88 88),Z3050,Z3050⟩⟩,⟨⟨(R u1 Z415 1),Z4508,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u29 Z1556 29),(R Z5525 u106 106),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2395 45),(R Z6054 u88 88),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3320,Z7092,Z3320,Z3320⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),(R Z4652 u106 106),(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R Z1814 u103 103),(R Z5627 u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2587 49),Z6366,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3613,(R Z7514 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R Z1144 u88 88),(R Z5240 u106 106),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1968,Z5720,Z1968,Z1968⟩,⟨(R u128 (R u120 Z2874 120) 128),Z6538,(R u128 (R u120 Z2874 120) 128),(R u128 (R u120 Z2874 120) 128)⟩,⟨Z3817,(R Z7699 u28 28),Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4362,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1452,Z5454,Z1452,Z1452⟩,⟨Z2285,(R Z5846 u106 106),Z2285,Z2285⟩,⟨(R u128 Z3091 128),(R Z6841 u44 44),(R u128 Z3091 128),(R u128 Z3091 128)⟩⟩,⟨⟨(R (R (R Z507 u76 76) u78 78) u106 106),Z4542,(R (R (R Z507 u76 76) u78 78) u106 106),(R (R (R Z507 u76 76) u78 78) u106 106)⟩,⟨Z1606,Z5546,Z1606,Z1606⟩,⟨(R u128 (R u80 Z2471 80) 128),Z6106,(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩,⟨Z3378,(R (R Z7231 u44 44) u88 88),Z3378,Z3378⟩⟩,⟨⟨Z927,Z4684,Z927,Z927⟩,⟨Z1847,Z5652,Z1847,Z1847⟩,⟨(R u120 Z2666 120),(R Z6416 u83 83),(R u120 Z2666 120),(R u120 Z2666 120)⟩,⟨Z3649,(R Z7550 u44 44),Z3649,Z3649⟩⟩,⟨⟨Z1174,(R Z5261 u106 106),Z1174,Z1174⟩,⟨Z1998,Z5740,Z1998,Z1998⟩,⟨Z2947,Z6586,Z2947,Z2947⟩,⟨Z3864,(R Z7749 u44 44),Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4196,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u93 Z1292 93),(R Z5287 u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u120 (R u72 Z2076 72) 120),Z5781,(R u120 (R u72 Z2076 72) 120),(R u120 (R u72 Z2076 72) 120)⟩,⟨Z3005,(R Z6646 u44 44),Z3005,Z3005⟩⟩,⟨⟨Z317,Z4417,Z317,Z317⟩,⟨(R u93 Z1491 93),(R Z5483 u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2321 109),(R Z5980 u83 83),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3209,Z6951,Z3209,Z3209⟩⟩,⟨⟨(R Z560 u76 76),Z4588,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1712,Z5576,Z1712,Z1712⟩,⟨(R u113 Z2516 113),(R Z6182 u83 83),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3465,(R Z7313 u44 44),Z3465,Z3465⟩⟩,⟨⟨(R u20 Z1005 20),Z4731,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R u45 Z1873 45),(R (R Z5680 u103 103) u106 106),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u120 Z2772 120),(R (R Z6466 u44 44) u88 88),(R u120 Z2772 120),(R u120 Z2772 120)⟩,⟨Z3710,(R (R Z7633 u28 28) u88 88),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4246,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1348,Z5311,Z1348,Z1348⟩,⟨(R Z2159 u44 44),Z5806,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3034,(R Z6794 u88 88),Z3034,Z3034⟩⟩,⟨⟨(R u72 Z380 72),Z4463,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5510,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z6012,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨(R u128 (R u120 Z3301 120) 128),Z7045,(R u128 (R u120 Z3301 120) 128),(R u128 (R u120 Z3301 120) 128)⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R Z4624 u103 103) u106 106),(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨Z1783,Z5605,Z1783,Z1783⟩,⟨(R u113 Z2553 113),Z6254,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3547,(R Z7498 u83 83),Z3547,Z3547⟩⟩,⟨⟨Z1105,Z5224,Z1105,Z1105⟩,⟨Z1945,Z5705,Z1945,Z1945⟩,⟨(R u120 Z2815 120),(R Z6502 u28 28),(R u120 Z2815 120),(R u120 Z2815 120)⟩,⟨Z3764,(R (R Z7667 u44 44) u88 88),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4334,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1385 u28 28),(R Z5436 u106 106),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2229,(R Z5829 u103 103),Z2229,Z2229⟩,⟨(R (R (R Z3075 u28 28) u44 44) u64 64),(R (R Z6822 u44 44) u88 88),(R (R (R Z3075 u28 28) u44 44) u64 64),(R (R (R Z3075 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u65 Z440 65),Z4520,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1566 29),Z5530,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2409 109),Z6062,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3326,(R Z7138 u44 44),Z3326,Z3326⟩⟩,⟨⟨Z830,(R Z4661 u106 106),Z830,Z830⟩,⟨Z1819,(R Z5633 u106 106),Z1819,Z1819⟩,⟨(R u113 Z2602 113),Z6378,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3617,Z7522,Z3617,Z3617⟩⟩,⟨⟨Z1148,Z5245,Z1148,Z1148⟩,⟨Z1973,(R (R Z5725 u103 103) u106 106),Z1973,Z1973⟩,⟨(R u128 (R u120 Z2883 120) 128),Z6546,(R u128 (R u120 Z2883 120) 128),(R u128 (R u120 Z2883 120) 128)⟩,⟨Z3823,(R (R Z7713 u28 28) u44 44),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u14 Z255 14),Z4369,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨(R (R Z1465 u76 76) u84 84),Z5458,(R (R Z1465 u76 76) u84 84),(R (R Z1465 u76 76) u84 84)⟩,⟨(R Z2293 u76 76),Z5854,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨(R u128 Z3095 128),Z6850,(R u128 Z3095 128),(R u128 Z3095 128)⟩⟩,⟨⟨(R u12 Z513 12),Z4547,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R (R Z1630 u16 16) u64 64),Z5554,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u80 Z2479 80),(R Z6122 u88 88),(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨Z3385,(R Z7240 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R Z932 u84 84),Z4690,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1853,(R Z5656 u106 106),Z1853,Z1853⟩,⟨(R u49 Z2687 49),(R (R Z6424 u44 44) u83 83),(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3672,(R (R Z7570 u83 83) u88 88),Z3672,Z3672⟩⟩,⟨⟨(R (R Z1197 u83 83) u88 88),Z5266,(R (R Z1197 u83 83) u88 88),(R (R Z1197 u83 83) u88 88)⟩,⟨Z2030,Z5745,Z2030,Z2030⟩,⟨Z2962,(R Z6602 u44 44),Z2962,Z2962⟩,⟨Z3874,(R Z7777 u44 44),Z3874,Z3874⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26428 ok26428)
